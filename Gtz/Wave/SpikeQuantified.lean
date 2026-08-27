/-
Copyright (c) 2026 Grigory Evko. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
# The spike, priced

`Gtz.not_orthogonal_to_all_others_of_isPrimitiveDesign_of_isTie` and its
weight-carrying twin `Gtz.sum_weight_mul_sq_dotProduct_pos_of_isTie` say that no
atom of a `(6,3)` tie is orthogonal to the five others.  Both are qualitative.
The selector lane needs a NUMBER, because the measured escape never reaches the
pure spike.  It only approaches the pure spike as one weight goes to zero.

This module prices the approach.  Every statement here is an inequality with an
explicit right side.

## The exact identity, and what it costs

The landed `Gtz.leverage_mul_one_sub_atomShare` reads

  `l_p (1 - s_p) = Σ_{d ≠ p} t_d (g_d . g_p)^2` ,   `s_p = t_p l_p` .

The share cap `Gtz.atomShare_le_one_ofAnyRank` makes the left side nonnegative,
and `Gtz.atomShare_eq_one_iff_forall_dotProduct_eq_zero` makes it zero EXACTLY at
the pure spike.  So a floor on the reading is a floor on the share defect, and
nothing else.

## The three prices

* **`Gtz.exists_mem_reading_sq_ge_of_dominates`** — a dominator carries the whole
  square of any probe, so one of its `n` members reads that probe at `1/n` of it.
  At a triple the constant is three.  No weight enters.
* **`Gtz.exists_reading_sq_ge_leverage_div_three_of_notMem`** — the probe is the
  atom itself.  At a `(6,3)` tie every label OUTSIDE a dominating triple has a
  partner inside it with `3 (g_c . g_p)^2 ≥ l_p ≥ 1`.  This is the quantitative
  no-spike law, and its constant is absolute.
* **`Gtz.weightFloor_le_one_sub_atomShare_of_notMem`** — the same domination, read
  through the identity, caps the share of every label outside a dominator:
  `s_p ≤ 1 - τ`, where `τ` is any floor on the weights INSIDE that dominator.
  The share defect of an outside label is at least the smallest inside weight.

`Gtz.exists_ne_weighted_reading_floor` covers the remaining labels with the
weight-carrying form `l_p (1 - s_p) ≤ (1 - t_p) (g_d . g_p)^2`.  It is exact and
it is empty when the share reaches one.

## The transverse price

`Gtz.anchored_outside_transverse_floor`: at an anchored pair `(y, z)` with erased
atom `x`, the outside atoms carry at least `A (1 - s_x)` of the transverse axis,
where `A = l_y + l_z - 1` is the wedge.  Cauchy-Schwarz caps the erased term of
`Gtz.kOne_transverse_parseval` at `s_x A`, and the ledger hands the rest to the
outside.  With `Gtz.atomShare_lt_one_of_isTie` this is a STRICT floor, so some
outside atom leaves the live plane by a measured amount.

## Where the field enters

Every strict conclusion of this module runs through
`Gtz.atomShare_lt_one_of_isTie`.  That theorem consumes the SHARP rank-two
constant one of `Gtz.gtz_rank_two`, which is real.  Over the complex numbers the
constant is `alpha_2 ≤ 2 - 2/sqrt 3`, and the deflation only beats the identity
for a share-one label of weight above `2 (1 - alpha_2) / (2 - alpha_2)`, a number
between `0.268` and `2/3`.

`Gtz.complexHingeSixDesign` puts its spike at index five with weight `1/25` and
squared length `25`, so its share is exactly one and its weight is `0.04`.  The
complex witness sits on the wrong side of that threshold.  So the named step at
which every statement of this module fails over the complex numbers is
`Gtz.atomShare_lt_one_of_isTie`, and `Gtz.complexHingeSixOrth` is the reason.

## Measured

[MEASURED 2026-08-26, `scratchpad/selector/sel3.c`, `sel4.c` and `sel5.c`, C with
OpenMP at 48 threads, Adam in the whitened chart `g_c = L^{-1} v_c`.  The share
run takes 1536 restarts of 12000 steps, and 1025 of its local minima pass the
near-tie filter `|maxd| ≤ 2e-2`.

THE IDENTITY.  `Σ_{d ≠ p} t_d (g_d . ghat_p)^2` against `1 - t_p l_p` agrees to a
relative deviation of `1.6e-11` at the spike, where `1 - t_p l_p` is `2.1e-4`,
and to `5e-16` at the five labels of moderate share.

THE SHARE GOES TO ONE.  The escape drives one atom to squared length `3.36e3` at
weight `2.98e-4` and share `0.999790679`.  Over the 1025 near-ties the largest
share reaches `1 - 2.1e-7`.

THE SHARE DEFECT IS LINEAR IN THE SMALLEST WEIGHT.  The ratio
`(1 - max share) / t_min` has minimum `0.150` over the 1025 near-ties.  Split by
whether the largest-share label sits in EVERY dominator, the minimum is `2.88`
when it does not and `0.150` when it does.  `Gtz.weightFloor_le_one_sub_atomShare_of_notMem`
gives the constant one for the first branch.  `Gtz.InsideShareFloorSixThree`
names the second branch, and it is discharged twice: at `5 * tau / 11` by
`Gtz.insideShareFloor_sixThree_linear` and at `5 * tau / 6` by
`Gtz.insideShareFloor_sixThree_fiveSixths`.

THE MARGIN.  Against a floor `wf` on the smallest weight, 384 restarts give a
best generic margin of `0.501` at `wf = 0.05`, `0.208` at `0.02` and `0.0916` at
`0.01`.  A least-squares power-law fit over that range gives an exponent `1.04`
and a constant `10.7`, so the law is LINEAR in the smallest weight.  Over the
same range `margin / wf` moves by a factor of `1.21` and `margin / wf^2` moves by
a factor of `4.6`.  At smaller floors the search stops before it converges, so
those points are upper bounds only.] -/
import Gtz.Wave.ShareOneForcing
import Gtz.Wave.KOneTransverse
import Gtz.Wave.KOneRealIngredient
import Gtz.Ties.TotalTieCorankOne

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

namespace Gtz

open Matrix Finset

variable {m k : ℕ}

/-! ## 1. A dominator carries every probe -/

/-- **THE GAP FORM OF A DOMINATOR.**  A weak dominator reads every probe at least
as strongly as the probe reads itself. -/
theorem dotProduct_self_le_sum_sq_reading_of_dominates (D : WeightedDesign m k)
    {C : Finset (Fin m)} (hdom : Dominates D C) (probe : Fin k → ℝ) :
    probe ⬝ᵥ probe ≤ ∑ c ∈ C, (D.atom c ⬝ᵥ probe) ^ 2 := by
  have hform := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hdom).2 probe
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec,
    dotProduct_subsetSum_mulVec_of_finset] at hform
  linarith

/-- **THE PIGEONHOLE OF A DOMINATOR.**  One member of a weak dominator reads any
probe at the fraction `1 / card` of the probe's own square.  At a triple the
constant is three. -/
theorem exists_mem_reading_sq_ge_of_dominates (D : WeightedDesign m k)
    {C : Finset (Fin m)} (hdom : Dominates D C) (hne : C.Nonempty) (probe : Fin k → ℝ) :
    ∃ c ∈ C, probe ⬝ᵥ probe ≤ (C.card : ℝ) * (D.atom c ⬝ᵥ probe) ^ 2 := by
  classical
  by_contra hcon
  push Not at hcon
  have hcard : (0 : ℝ) < (C.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hne
  have hstrict : ∑ c ∈ C, (C.card : ℝ) * (D.atom c ⬝ᵥ probe) ^ 2
      < ∑ _c ∈ C, probe ⬝ᵥ probe :=
    Finset.sum_lt_sum_of_nonempty hne fun c hc => hcon c hc
  rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hstrict
  have hdomform := dotProduct_self_le_sum_sq_reading_of_dominates D hdom probe
  nlinarith [hstrict, hdomform, hcard]

/-! ## 2. The quantitative no-spike law -/

/-- **THE NO-SPIKE LAW, PRICED.**  Take a label OUTSIDE a dominating triple.  Then
one member of that triple reads the label at `l_p / 3` or more.

The landed `Gtz.not_orthogonal_to_all_others_of_isPrimitiveDesign_of_isTie` gives
only a nonzero reading.  This gives a number, it needs no primitivity, and its
constant does not move with the weights. -/
theorem exists_reading_sq_ge_leverage_div_three_of_notMem (D : WeightedDesign m 3)
    {x y z : Fin m} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hdom : Dominates D ({x, y, z} : Finset (Fin m))) {p : Fin m}
    (hp : p ∉ ({x, y, z} : Finset (Fin m))) :
    ∃ c ∈ ({x, y, z} : Finset (Fin m)), c ≠ p
      ∧ leverageOf (D.atom p) ≤ 3 * (D.atom c ⬝ᵥ D.atom p) ^ 2 := by
  classical
  have hcard : ({x, y, z} : Finset (Fin m)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]),
      Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton]
  have hne : ({x, y, z} : Finset (Fin m)).Nonempty := ⟨x, by simp⟩
  obtain ⟨c, hc, hread⟩ := exists_mem_reading_sq_ge_of_dominates D hdom hne (D.atom p)
  rw [hcard] at hread
  refine ⟨c, hc, fun heq => hp (heq ▸ hc), ?_⟩
  rw [leverageOf_eq_dotProduct_self]
  simpa using hread

/-- **THE `(6,3)` FORM.**  At a `(6,3)` tie every squared length is at least one
(`Gtz.leverage_one_le_of_isTie_sixThree`), so the floor becomes absolute: a label
outside a dominating triple reads one of its members at `1/3` or more. -/
theorem exists_reading_sq_ge_third_of_isTie_sixThree (D : WeightedDesign 6 3)
    (htie : IsTie D) {x y z : Fin 6} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hdom : Dominates D ({x, y, z} : Finset (Fin 6))) {p : Fin 6}
    (hp : p ∉ ({x, y, z} : Finset (Fin 6))) :
    ∃ c ∈ ({x, y, z} : Finset (Fin 6)), c ≠ p
      ∧ (1 : ℝ) / 3 ≤ (D.atom c ⬝ᵥ D.atom p) ^ 2 := by
  obtain ⟨c, hc, hne, hread⟩ :=
    exists_reading_sq_ge_leverage_div_three_of_notMem D hxy hxz hyz hdom hp
  exact ⟨c, hc, hne, by linarith [leverage_one_le_of_isTie_sixThree D htie p]⟩

/-! ## 3. The share of a label outside a dominator -/

/-- **THE SHARE CAP OUTSIDE A DOMINATOR.**  Let `tau` be a floor on the weights
inside a weak dominator, and take a label OUTSIDE it with nonzero squared length.
Then the share defect of that label is at least `tau`.

This is the quantitative form of `Gtz.atomShare_lt_one_of_isTie` for the outside
labels.  The domination hands the whole squared length of the atom to the
dominator, and the exact identity `Gtz.leverage_mul_one_sub_atomShare` prices
that in weights. -/
theorem weightFloor_le_one_sub_atomShare_of_notMem (D : WeightedDesign m k)
    {C : Finset (Fin m)} (hdom : Dominates D C) {p : Fin m} (hp : p ∉ C)
    (hlev : 0 < leverageOf (D.atom p)) {tau : ℝ} (h0 : 0 ≤ tau)
    (hfloor : ∀ c ∈ C, tau ≤ D.weight c) :
    tau ≤ 1 - atomShare D p := by
  classical
  have hid := leverage_mul_one_sub_atomShare D p
  have hsubset : C ⊆ Finset.univ.erase p := by
    intro c hc
    exact Finset.mem_erase.mpr ⟨fun heq => hp (heq ▸ hc), Finset.mem_univ c⟩
  have hpart : ∑ c ∈ C, D.weight c * (D.atom c ⬝ᵥ D.atom p) ^ 2
      ≤ ∑ d ∈ Finset.univ.erase p, D.weight d * (D.atom d ⬝ᵥ D.atom p) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsubset
      fun i _ _ => mul_nonneg (D.weight_pos i).le (sq_nonneg _)
  have hlow : tau * ∑ c ∈ C, (D.atom c ⬝ᵥ D.atom p) ^ 2
      ≤ ∑ c ∈ C, D.weight c * (D.atom c ⬝ᵥ D.atom p) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun c hc =>
      mul_le_mul_of_nonneg_right (hfloor c hc) (sq_nonneg _)
  have hdomform := dotProduct_self_le_sum_sq_reading_of_dominates D hdom (D.atom p)
  rw [← leverageOf_eq_dotProduct_self] at hdomform
  nlinarith [hid, hpart, hlow, hdomform, hlev, h0]

/-- **THE READING FLOOR, WEIGHT-CARRYING.**  At every label, some other atom reads
it at `l_p (1 - s_p) / (1 - t_p)` or more.  The identity distributes its total
over weights that sum to `1 - t_p`, so one summand clears the mean.

This form covers the labels that the domination cap does not reach.  It is exact,
and it is empty exactly at the pure spike. -/
theorem exists_ne_weighted_reading_floor (D : WeightedDesign m k) (p : Fin m)
    (hne : (Finset.univ.erase p).Nonempty) :
    ∃ d, d ≠ p ∧ leverageOf (D.atom p) * (1 - atomShare D p)
      ≤ (1 - D.weight p) * (D.atom d ⬝ᵥ D.atom p) ^ 2 := by
  classical
  have hid := leverage_mul_one_sub_atomShare D p
  have hsplit := Finset.add_sum_erase Finset.univ D.weight (Finset.mem_univ p)
  rw [D.weight_sum_one] at hsplit
  have hrest : ∑ d ∈ Finset.univ.erase p, D.weight d = 1 - D.weight p := by linarith
  have hrestpos : 0 < ∑ d ∈ Finset.univ.erase p, D.weight d :=
    Finset.sum_pos (fun d _ => D.weight_pos d) hne
  by_contra hcon
  push Not at hcon
  have hstrict : ∑ d ∈ Finset.univ.erase p,
        D.weight d * ((1 - D.weight p) * (D.atom d ⬝ᵥ D.atom p) ^ 2)
      < ∑ d ∈ Finset.univ.erase p,
        D.weight d * (leverageOf (D.atom p) * (1 - atomShare D p)) := by
    refine Finset.sum_lt_sum_of_nonempty hne fun d hd => ?_
    exact mul_lt_mul_of_pos_left (hcon d (Finset.mem_erase.mp hd).1) (D.weight_pos d)
  rw [← Finset.sum_mul, hrest] at hstrict
  have hleft : ∑ d ∈ Finset.univ.erase p,
      D.weight d * ((1 - D.weight p) * (D.atom d ⬝ᵥ D.atom p) ^ 2)
      = (1 - D.weight p) * ∑ d ∈ Finset.univ.erase p,
          D.weight d * (D.atom d ⬝ᵥ D.atom p) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ => by ring
  rw [hleft, ← hid] at hstrict
  exact lt_irrefl _ hstrict

/-- **THE STRICT READING FLOOR OF A RANK-THREE TIE.**  The share cap of a tie makes
the right side of the weight-carrying floor strictly positive, so the reading is
strictly positive too. -/
theorem exists_ne_reading_floor_pos_of_isTie (D : WeightedDesign m 3) (htie : IsTie D)
    (p : Fin m) (hlev : 0 < leverageOf (D.atom p))
    (hne : (Finset.univ.erase p).Nonempty) :
    ∃ d, d ≠ p ∧ 0 < leverageOf (D.atom p) * (1 - atomShare D p)
      ∧ leverageOf (D.atom p) * (1 - atomShare D p)
        ≤ (1 - D.weight p) * (D.atom d ⬝ᵥ D.atom p) ^ 2 := by
  obtain ⟨d, hd, hfloor⟩ := exists_ne_weighted_reading_floor D p hne
  have hshare := atomShare_lt_one_of_isTie D htie p
  exact ⟨d, hd, by nlinarith [hlev, hshare], hfloor⟩

/-! ## 4. The transverse price at an anchored pair -/

/-- **THE OUTSIDE TRANSVERSE FLOOR.**  At an anchored pair `(y, z)` with erased
atom `x`, the outside atoms carry at least `A (1 - s_x)` of the transverse axis,
where `A = l_y + l_z - 1`.

`Gtz.kOne_transverse_parseval` splits the wedge between the erased bracket and the
outside readings.  Cauchy-Schwarz caps the erased term at `t_x l_x A = s_x A`,
because the axis has squared length `A` (`Gtz.pairAnchor_cross_normSq`). -/
theorem anchored_outside_transverse_floor (D : WeightedDesign m 3)
    {x y z : Fin m} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    {w : Fin 3 → ℝ} (hunit : w ⬝ᵥ w = 1)
    (hanchor : (atomMatrix (D.atom y) + atomMatrix (D.atom z)) *ᵥ w = w) :
    (leverageOf (D.atom y) + leverageOf (D.atom z) - 1) * (1 - atomShare D x)
      ≤ ∑ d ∈ (({x, y, z} : Finset (Fin m))ᶜ),
          D.weight d * (D.atom d ⬝ᵥ crossProduct (D.atom y) (D.atom z)) ^ 2 := by
  classical
  set nu : Fin 3 → ℝ := crossProduct (D.atom y) (D.atom z) with hnu
  have hledger := kOne_transverse_parseval D hxy hxz hyz hunit hanchor
  have hnorm : nu ⬝ᵥ nu = leverageOf (D.atom y) + leverageOf (D.atom z) - 1 :=
    pairAnchor_cross_normSq hanchor hunit
  have hbracket : D.atom x ⬝ᵥ nu = atomBracket D x y z := by
    rw [hnu, cross_dot_erased_eq_bracket, atomBracket]
  have hcs : (D.atom x ⬝ᵥ nu) ^ 2 ≤ leverageOf (D.atom x) * (nu ⬝ᵥ nu) := by
    rw [leverageOf_eq_dotProduct]
    exact dotProduct_sq_le_mul (D.atom x) nu
  rw [hbracket, hnorm] at hcs
  have hweight := (D.weight_pos x).le
  have hcap : D.weight x * atomBracket D x y z ^ 2
      ≤ atomShare D x * (leverageOf (D.atom y) + leverageOf (D.atom z) - 1) := by
    rw [atomShare, mul_assoc]
    exact mul_le_mul_of_nonneg_left hcs hweight
  linarith [hledger, hcap]

/-- **THE STRICT TRANSVERSE FLOOR AT A TIE.**  With a positive wedge and the share
cap of a rank-three tie, the outside readings of the transverse axis are strictly
positive.  So some atom outside the dominator leaves the live plane, and it leaves
it by the measured amount `A (1 - s_x)`. -/
theorem anchored_outside_transverse_floor_pos_of_isTie (D : WeightedDesign m 3)
    (htie : IsTie D) {x y z : Fin m} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    {w : Fin 3 → ℝ} (hunit : w ⬝ᵥ w = 1)
    (hanchor : (atomMatrix (D.atom y) + atomMatrix (D.atom z)) *ᵥ w = w)
    (hwedge : 0 < leverageOf (D.atom y) + leverageOf (D.atom z) - 1) :
    0 < ∑ d ∈ (({x, y, z} : Finset (Fin m))ᶜ),
        D.weight d * (D.atom d ⬝ᵥ crossProduct (D.atom y) (D.atom z)) ^ 2 := by
  have hfloor := anchored_outside_transverse_floor D hxy hxz hyz hunit hanchor
  have hshare := atomShare_lt_one_of_isTie D htie x
  nlinarith [hfloor, hshare, hwedge]

/-- **THE POINTWISE TRANSVERSE FLOOR.**  Some outside atom reads the transverse
axis at `A (1 - s_x)` or more.  The outside weights total less than one, so one
summand clears the whole total. -/
theorem exists_outside_transverse_reading_ge (D : WeightedDesign m 3)
    {x y z : Fin m} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    {w : Fin 3 → ℝ} (hunit : w ⬝ᵥ w = 1)
    (hanchor : (atomMatrix (D.atom y) + atomMatrix (D.atom z)) *ᵥ w = w)
    (hne : ((({x, y, z} : Finset (Fin m))ᶜ)).Nonempty) :
    ∃ d ∈ (({x, y, z} : Finset (Fin m))ᶜ),
      (leverageOf (D.atom y) + leverageOf (D.atom z) - 1) * (1 - atomShare D x)
        ≤ (D.atom d ⬝ᵥ crossProduct (D.atom y) (D.atom z)) ^ 2 := by
  classical
  set target : ℝ :=
    (leverageOf (D.atom y) + leverageOf (D.atom z) - 1) * (1 - atomShare D x) with htarget
  have hfloor := anchored_outside_transverse_floor D hxy hxz hyz hunit hanchor
  have hmass : ∑ d ∈ (({x, y, z} : Finset (Fin m))ᶜ), D.weight d ≤ 1 := by
    have hsplit := Finset.sum_add_sum_compl ({x, y, z} : Finset (Fin m)) D.weight
    rw [D.weight_sum_one] at hsplit
    have hins : 0 ≤ ∑ c ∈ ({x, y, z} : Finset (Fin m)), D.weight c :=
      Finset.sum_nonneg fun c _ => (D.weight_pos c).le
    linarith
  by_contra hcon
  push Not at hcon
  have hstrict : ∑ d ∈ (({x, y, z} : Finset (Fin m))ᶜ),
        D.weight d * (D.atom d ⬝ᵥ crossProduct (D.atom y) (D.atom z)) ^ 2
      < ∑ d ∈ (({x, y, z} : Finset (Fin m))ᶜ), D.weight d * target :=
    Finset.sum_lt_sum_of_nonempty hne fun d hd =>
      mul_lt_mul_of_pos_left (hcon d hd) (D.weight_pos d)
  rw [← Finset.sum_mul] at hstrict
  have hwedge : 0 ≤ leverageOf (D.atom y) + leverageOf (D.atom z) - 1 := by
    rw [← pairAnchor_cross_normSq hanchor hunit, ← leverageOf_eq_dotProduct]
    exact leverageOf_nonneg _
  have hnonneg : 0 ≤ target := by
    rw [htarget]
    exact mul_nonneg hwedge (by linarith [atomShare_le_one_ofAnyRank D x])
  nlinarith [hstrict, hfloor, hmass, hnonneg]


/-! ## 5. What the domination cap covers, and what it leaves -/

/-- **AT MOST THREE LABELS OF A `(6,3)` TIE CARRY A SHARE NEAR ONE.**  Let `tau` be
a floor on every weight.  The tie supplies a dominating triple, and every one of
the three labels outside it has share defect at least `tau`.

So the spike phenomenon is confined to one dominating triple.  The measured
escape agrees: its largest-share label sits inside every dominator. -/
theorem three_le_card_shareDefect_of_isTie_sixThree (D : WeightedDesign 6 3)
    (htie : IsTie D) {tau : ℝ} (h0 : 0 ≤ tau) (hfloor : ∀ c : Fin 6, tau ≤ D.weight c) :
    3 ≤ (Finset.univ.filter fun p : Fin 6 => tau ≤ 1 - atomShare D p).card := by
  classical
  obtain ⟨C, hcard, hdom⟩ := htie.1
  have hsubset : (Cᶜ : Finset (Fin 6))
      ⊆ Finset.univ.filter fun p : Fin 6 => tau ≤ 1 - atomShare D p := by
    intro p hp
    have hnot : p ∉ C := Finset.mem_compl.mp hp
    have hlev : 0 < leverageOf (D.atom p) := by
      linarith [leverage_one_le_of_isTie_sixThree D htie p]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ p,
      weightFloor_le_one_sub_atomShare_of_notMem D hdom hnot hlev h0 fun c _ => hfloor c⟩
  have hcompl : (Cᶜ : Finset (Fin 6)).card = 3 := by
    rw [Finset.card_compl, hcard]
    simp
  have := Finset.card_le_card hsubset
  omega

/-- **THE RESIDUAL OF THE LANE.**  A share floor for the labels INSIDE a dominating
triple of a primitive `(6,3)` tie.

`Gtz.weightFloor_le_one_sub_atomShare_of_notMem` already gives the identity
function as a share floor for the labels outside.  The residual is discharged
twice: at `5 * tau / 11` by `Gtz.insideShareFloor_sixThree_linear` and at
`5 * tau / 6` by `Gtz.insideShareFloor_sixThree_fiveSixths`.  The measured
escape puts its spike at the inside labels. -/
def InsideShareFloorSixThree (bound : ℝ → ℝ) : Prop :=
  ∀ D : WeightedDesign 6 3, IsTie D → IsPrimitiveDesign D →
    ∀ C : Finset (Fin 6), C.card = 3 → Dominates D C →
      ∀ p ∈ C, ∀ tau : ℝ, 0 < tau → (∀ c : Fin 6, tau ≤ D.weight c) →
        bound tau ≤ 1 - atomShare D p

/-- **THE INSIDE RESIDUAL CARRIES THE WHOLE SHARE FLOOR.**  A bound that never
passes its own argument, together with a share floor for the inside labels, caps
the share of EVERY label of a primitive `(6,3)` tie away from one.

The tie supplies one dominating triple.  Its three outside labels are already
priced at the argument itself, and the residual prices the three inside ones. -/
theorem shareFloor_of_insideShareFloor_sixThree {bound : ℝ → ℝ}
    (hself : ∀ tau : ℝ, 0 < tau → bound tau ≤ tau)
    (hinside : InsideShareFloorSixThree bound) (D : WeightedDesign 6 3)
    (htie : IsTie D) (hprimitive : IsPrimitiveDesign D) {tau : ℝ} (h0 : 0 < tau)
    (hfloor : ∀ c : Fin 6, tau ≤ D.weight c) (p : Fin 6) :
    bound tau ≤ 1 - atomShare D p := by
  classical
  obtain ⟨C, hcard, hdom⟩ := htie.1
  by_cases hmem : p ∈ C
  · exact hinside D htie hprimitive C hcard hdom p hmem tau h0 hfloor
  · have hlev : 0 < leverageOf (D.atom p) := by
      linarith [leverage_one_le_of_isTie_sixThree D htie p]
    have hout := weightFloor_le_one_sub_atomShare_of_notMem D hdom hmem hlev h0.le
      fun c _ => hfloor c
    linarith [hself tau h0]

end Gtz

