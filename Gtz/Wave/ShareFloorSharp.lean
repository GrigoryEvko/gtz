/-
Copyright (c) 2026 Grigory Evko. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
# The share floor, sharpened at the deflation

`Gtz.weightFloor_mul_weightDefect_le_shareDefect` prices the share defect of a
label of a rank-three tie against the smallest of the OTHER weights.  Write
`eps = 1 - atomShare D p`, `m = 1 - D.weight p` and `tau` for a floor on the
weights of the labels other than `p`.  That theorem reads

  `tau * m <= eps * (2 * m + tau)` ,   `eps >= tau * m / (2 * m + tau)` .

The factor two is not sharp.  This module removes it:

  `tau * m <= eps * (m + tau)` ,   `eps >= tau * m / (m + tau)` .

At a `(6,3)` tie the five other weights give `5 * tau <= m`, and the constant
moves from `5 / 11 = 0.4545...` to `5 / 6 = 0.8333...` .

## Where the factor two lived

The proof of the landed theorem deflates the in-plane restriction at the
vanishing atom with `Gtz.deflateAtZeroAtom`.  That deflation gives the label half
of its own weight and shares the rest.  The half is a free parameter.  With a
share `theta` the deflated design is still Parseval, and the covering constant is

  `deflationScaleAt design label theta = (1 - t) / (1 - theta * t)` .

Its gap is `1 - scale = t * (1 - theta) / (1 - theta * t)`, which DECREASES in
`theta`.  The landed value `theta = 1/2` gives `t / (2 - t)`.  Every `theta`
above zero is permitted, so the gap comes as near `t` as the proof wants, and the
discriminant condition becomes

  `m * eps < tau * (m - eps) * (1 - theta)` .

`Gtz.exists_posDef_triple_of_shareDefect_lt_at` is that theorem.  A `theta` small
enough exists whenever `m * eps < tau * (m - eps)`, and
`Gtz.exists_posDef_triple_of_shareDefect_lt_sharp` is the limit form.

## What the tie hypothesis costs

Nothing but its second half.  The proof contradicts a STRICT dominator, so it
never asks for the weak dominator of `Gtz.IsTie`.  Every floor below takes the
hypothesis `∀ C, C.card = 3 → ¬ (subsetSum D C - 1).PosDef` alone, and the tie
forms are corollaries.  The set of designs with no strict dominator is full
dimensional, so the floor is not a statement about a thin set.

## The wall of the route

`Gtz.sharpShareFloor_lt_weightFloor`: the bound `tau * m / (m + tau)` is below
`tau` at every `m`, so no choice of `theta` carries this route past the constant
one.  The landed route stopped at one half
(`Gtz.landedShareFloor_lt_half_weightFloor`).  The `(6,3)` value `5 / 6` is the
best constant that depends on `tau` alone, because `m >= 5 * tau` is attained
when the five other weights are each exactly `tau`.

## What the constant buys

`Gtz.genericDominatorSelectorSixThree_of_floor_of_ceiling` closes the selector
from a floor and a ceiling that stays strictly below it.
`Gtz.genericDominatorSelectorSixThree_of_ceiling_lt_fiveSixths` is that step with
the floor of this module, so the ceiling now has to beat `5 * tau / 6` and not
`5 * tau / 11`.

## Two consequences of the sharp form

* **A large share forces a light companion.**
  `Gtz.exists_weight_le_of_shareDefect_sixThree`: some label other than `p` has
  weight at most `m * eps / (m - eps)`, and
  `Gtz.exists_weight_le_two_mul_shareDefect_sixThree` reads that as `2 * eps`
  when `eps` is at most half of `m`.  So a share near one at a tie does not come
  alone.  A second weight collapses with it.
* **A weight floor caps every squared length.**
  `Gtz.leverage_le_of_noPosDefTriple_sixThree` caps the leverage at
  `(1 - 5 * tau / 6) / tau`.

## Where the field enters

The named step is `Gtz.gtz_rank_two`, whose covering constant is one and is REAL.
`Gtz.complexHingeSixDesign` carries a share of exactly one at weight `1 / 25`, so
its share defect is zero while every floor of this module is positive.  So every
statement of this module is false over the complex numbers.  The deflation is
where it fails: over `C` the rank-two constant is
`alpha_2 <= 2 - 2 / sqrt 3`, and no `theta` repairs it.

## Measured

[MEASURED 2026-08-26, `scratchpad/sharp/exact.jl`, Julia, EXACT INTEGER
ARITHMETIC with no floating point at any step.  A `(6,3)` design is drawn from
integer atoms `v_c` and integer weights `w_c`.  With `N = Σ w_c v_c v_cᵀ` the
whitened Gram is exactly rational,

  `g_a . g_b = W * (v_aᵀ adj(N) v_b) / det(N)` ,   `W = Σ w_c` ,

so no Cholesky and no square root enters.  Positive definiteness of a triple is
decided by the leading principal minors of `W * P - det(N) * 1`, which are
integers.

1280000 designs.  The landed hypothesis `2 * m * eps < tau * (m - eps)` holds in
37667 label cases and the sharp hypothesis `m * eps < tau * (m - eps)` holds in
95413, so the sharp form applies 2.5 times as often.  Every one of the 95413
cases carries a strictly dominating triple.  Zero violations.

A second run of 640000 designs tests the `(6,3)` readings directly.  The sharp
reading `eps_p < 5 * tau / 6`, with `tau` the floor on the five OTHER weights,
holds in 39673 label cases.  The landed reading `eps_p < 5 * tau / 11`, with
`tau` the floor on all six weights, holds in 16860.  Every case of each carries
a strictly dominating triple.  Zero violations.

No random design of either run is free of a strictly dominating triple, so these
runs test the implication and not the floor itself.] -/
import Gtz.Wave.InsideShareFloor
import Gtz.Wave.DegeneracyForcesSpike

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

namespace Gtz

open Finset Matrix

variable {size : ℕ}

/-! ## 1. The deflation at a vanishing atom, with a free share -/

/-- The deflation scale at share `theta`.  The label keeps the fraction `theta` of
its own weight and the rest goes to the other labels, so the atoms shrink by this
factor.  `Gtz.deflationScale` is the value at `theta = 1/2`. -/
noncomputable def deflationScaleAt (design : WeightedDesign size 2) (label : Fin size)
    (theta : ℝ) : ℝ :=
  (1 - design.weight label) / (1 - theta * design.weight label)

theorem deflationScaleAt_pos (design : WeightedDesign size 2) (hsize : 2 ≤ size)
    (label : Fin size) {theta : ℝ} (h0 : 0 < theta) (h1 : theta < 1) :
    0 < deflationScaleAt design label theta := by
  have hlt : design.weight label < 1 := weight_lt_one design hsize label
  have hpos : 0 < design.weight label := design.weight_pos label
  rw [deflationScaleAt]
  exact div_pos (by linarith) (by nlinarith)

theorem deflationScaleAt_lt_one (design : WeightedDesign size 2) (hsize : 2 ≤ size)
    (label : Fin size) {theta : ℝ} (h0 : 0 < theta) (h1 : theta < 1) :
    deflationScaleAt design label theta < 1 := by
  have hlt : design.weight label < 1 := weight_lt_one design hsize label
  have hpos : 0 < design.weight label := design.weight_pos label
  rw [deflationScaleAt, div_lt_one (by nlinarith)]
  nlinarith

/-- **THE GAP OF THE DEFLATION.**  The covering constant misses one by
`t * (1 - theta) / (1 - theta * t)`.  This identity is the whole content of the
sharpening: at `theta = 1/2` the gap is `t / (2 - t)`, and it goes to `t` as
`theta` goes to zero. -/
theorem one_sub_deflationScaleAt_mul (design : WeightedDesign size 2) (hsize : 2 ≤ size)
    (label : Fin size) {theta : ℝ} (h0 : 0 < theta) (h1 : theta < 1) :
    (1 - deflationScaleAt design label theta) * (1 - theta * design.weight label)
      = design.weight label * (1 - theta) := by
  have hlt : design.weight label < 1 := weight_lt_one design hsize label
  have hpos : 0 < design.weight label := design.weight_pos label
  have hne : (1 : ℝ) - theta * design.weight label ≠ 0 := by nlinarith
  rw [deflationScaleAt, sub_mul, one_mul, div_mul_cancel₀ _ hne]
  ring

/-- **THE DEFLATION AT A VANISHING ATOM, WITH A FREE SHARE.**  A rank-two design
with a zero atom carries a second design on the same directions.  The zero atom
keeps the fraction `theta` of its weight and the rest redistributes, so the atoms
shrink by the deflation scale.  `Gtz.deflateAtZeroAtom` is the case
`theta = 1/2`. -/
noncomputable def deflateAtZeroAtomAt (design : WeightedDesign size 2) (label : Fin size)
    (theta : ℝ) (h0 : 0 < theta) (h1 : theta < 1) (hsize : 2 ≤ size)
    (hzero : design.atom label = 0) : WeightedDesign size 2 where
  atom := fun other => Real.sqrt (deflationScaleAt design label theta) • design.atom other
  weight := fun other =>
    if other = label then theta * design.weight label
    else (1 - theta * design.weight label) * design.weight other / (1 - design.weight label)
  weight_pos := by
    intro other
    have hlt : design.weight label < 1 := weight_lt_one design hsize label
    have hpos : 0 < design.weight label := design.weight_pos label
    split_ifs with hother
    · exact mul_pos h0 hpos
    · exact div_pos (mul_pos (by nlinarith) (design.weight_pos other)) (by linarith)
  weight_sum_one := by
    have hlt : design.weight label < 1 := weight_lt_one design hsize label
    have hpos : 0 < design.weight label := design.weight_pos label
    have hne : (1 : ℝ) - design.weight label ≠ 0 := by linarith
    have hsplit := Finset.add_sum_erase Finset.univ design.weight (Finset.mem_univ label)
    rw [design.weight_sum_one] at hsplit
    have hrest : ∑ other ∈ Finset.univ.erase label, design.weight other
        = 1 - design.weight label := by linarith
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ label)]
    simp only [↓reduceIte]
    have hterm : ∀ other ∈ Finset.univ.erase label,
        (if other = label then theta * design.weight label
          else (1 - theta * design.weight label) * design.weight other
            / (1 - design.weight label))
          = (1 - theta * design.weight label) / (1 - design.weight label)
            * design.weight other := by
      intro other hother
      rw [ite_eq_right_of_eq_false _ _ (eq_false (Finset.mem_erase.mp hother).1)]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hrest, div_mul_cancel₀ _ hne]
    ring
  isParseval := by
    have hscale : Real.sqrt (deflationScaleAt design label theta) ^ 2
        = deflationScaleAt design label theta :=
      Real.sq_sqrt (deflationScaleAt_pos design hsize label h0 h1).le
    have hpos : 0 < design.weight label := design.weight_pos label
    have hlt : design.weight label < 1 := weight_lt_one design hsize label
    have hne : (1 : ℝ) - design.weight label ≠ 0 := by linarith
    have hneTheta : (1 : ℝ) - theta * design.weight label ≠ 0 := by nlinarith
    have hterm : ∀ other : Fin size,
        (if other = label then theta * design.weight label
          else (1 - theta * design.weight label) * design.weight other
            / (1 - design.weight label))
            • atomMatrix (Real.sqrt (deflationScaleAt design label theta) • design.atom other)
          = design.weight other • atomMatrix (design.atom other) := by
      intro other
      rw [atomMatrix_smul, hscale, smul_smul]
      by_cases hother : other = label
      · subst hother
        rw [hzero]
        simp [atomMatrix]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hother)]
        congr 1
        rw [deflationScaleAt]
        field_simp
    rw [Finset.sum_congr rfl fun other _ => hterm other, design.isParseval]

/-- **THE DEFLATED COVERING OVERSHOOTS, AT EVERY SHARE.**  A dominating subset of
the deflated design covers the original with the deflation scale to spare. -/
theorem dotProduct_self_le_deflationScaleAt_mul_sum (design : WeightedDesign size 2)
    (label : Fin size) {theta : ℝ} (h0 : 0 < theta) (h1 : theta < 1) (hsize : 2 ≤ size)
    (hzero : design.atom label = 0) (selected : Finset (Fin size))
    (hdom : Dominates (deflateAtZeroAtomAt design label theta h0 h1 hsize hzero) selected)
    (probe : Fin 2 → ℝ) :
    probe ⬝ᵥ probe
      ≤ deflationScaleAt design label theta
        * ∑ other ∈ selected, (design.atom other ⬝ᵥ probe) ^ 2 := by
  have hscale : Real.sqrt (deflationScaleAt design label theta) ^ 2
      = deflationScaleAt design label theta :=
    Real.sq_sqrt (deflationScaleAt_pos design hsize label h0 h1).le
  have hform := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hdom).2 probe
  rw [star_trivial, dominationGap_form] at hform
  have hreading : ∀ other : Fin size,
      ((deflateAtZeroAtomAt design label theta h0 h1 hsize hzero).atom other ⬝ᵥ probe) ^ 2
        = deflationScaleAt design label theta * (design.atom other ⬝ᵥ probe) ^ 2 := by
    intro other
    show (Real.sqrt (deflationScaleAt design label theta) • design.atom other ⬝ᵥ probe) ^ 2 = _
    rw [smul_dotProduct, smul_eq_mul, mul_pow, hscale]
  rw [Finset.sum_congr rfl fun other _ => hreading other, ← Finset.mul_sum] at hform
  linarith

/-! ## 2. The perturbed spike, at a free deflation share -/

/-- **THE PERTURBED SPIKE, SHARPENED.**  Let `p` be a label whose share defect
`eps` is small against the weight defect `m = 1 - D.weight p`, a floor `tau` on
the OTHER weights, and a deflation share `theta`.  Then the design carries a
STRICTLY dominating triple.

The hypothesis `m * eps < tau * ((m - eps) * (1 - theta))` is exactly the
condition that the perturbed covering form stays positive definite.  The landed
`Gtz.exists_posDef_triple_of_shareDefect_lt` is the case `theta = 1/2` with the
gap `t / (2 - t)` bounded by `t / 2`.

Complexity: no search.  The triple is the label together with the pair that
rank-two GTZ returns on the deflated in-plane restriction. -/
theorem exists_posDef_triple_of_shareDefect_lt_at (D : WeightedDesign size 3) (p : Fin size)
    {tau theta : ℝ} (htau : 0 < tau) (h0 : 0 < theta) (h1 : theta < 1)
    (hfloor : ∀ d : Fin size, d ≠ p → tau ≤ D.weight d)
    (hkey : (1 - D.weight p) * (1 - atomShare D p)
      < tau * (((1 - D.weight p) - (1 - atomShare D p)) * (1 - theta))) :
    ∃ triple : Finset (Fin size), triple.card = 3 ∧ (subsetSum D triple - 1).PosDef := by
  classical
  have hsize3 : 3 ≤ size := rank_le_of_design D
  have hsize : 2 ≤ size := by omega
  have hweightPos : 0 < D.weight p := D.weight_pos p
  have hweightLt : D.weight p < 1 := weight_lt_one D hsize p
  have hdefectNonneg : 0 ≤ 1 - atomShare D p := by
    linarith [atomShare_le_one_ofAnyRank D p]
  have hmassPos : 0 < 1 - D.weight p := by linarith
  have hthetaGap : 0 < 1 - theta := by linarith
  have hgapPos : 0 < (1 - D.weight p) - (1 - atomShare D p) := by
    by_contra hcon
    push Not at hcon
    have hA : (0 : ℝ) ≤ tau * (1 - theta) := (mul_pos htau hthetaGap).le
    have hneg := mul_nonneg hA (neg_nonneg.mpr hcon)
    have hprod : (0 : ℝ) ≤ (1 - D.weight p) * (1 - atomShare D p) :=
      mul_nonneg hmassPos.le hdefectNonneg
    nlinarith [hkey, hneg, hprod]
  have hshareDef : atomShare D p = D.weight p * leverageOf (D.atom p) := rfl
  have honeLt : 1 < leverageOf (D.atom p) := by
    rw [hshareDef] at hgapPos
    nlinarith [hgapPos, hweightPos]
  have hlev : 0 < leverageOf (D.atom p) := by linarith
  have hbase : D.atom p ≠ 0 := by
    intro hzero
    rw [hzero] at hlev
    simp [leverageOf] at hlev
  have hfirstUnit : planeFirst (D.atom p) ⬝ᵥ planeFirst (D.atom p) = 1 :=
    planeFirst_dotProduct_self (D.atom p)
  have hsecondUnit : planeSecond (D.atom p) ⬝ᵥ planeSecond (D.atom p) = 1 :=
    planeSecond_dotProduct_self hbase
  have hframeOrth : planeFirst (D.atom p) ⬝ᵥ planeSecond (D.atom p) = 0 :=
    planeFirst_dotProduct_planeSecond (D.atom p)
  set plane := inPlaneRestriction D (planeFirst (D.atom p)) (planeSecond (D.atom p))
    hfirstUnit hsecondUnit hframeOrth with hplaneDef
  have hplaneAtom : ∀ other : Fin size, plane.atom other
      = ![D.atom other ⬝ᵥ planeFirst (D.atom p),
          D.atom other ⬝ᵥ planeSecond (D.atom p)] := fun _ => rfl
  have hplaneWeight : ∀ other : Fin size, plane.weight other = D.weight other := fun _ => rfl
  have hplaneZero : plane.atom p = 0 := by
    rw [hplaneAtom, base_dotProduct_planeFirst, base_dotProduct_planeSecond]
    funext coord
    fin_cases coord <;> simp
  obtain ⟨pair, hcard, hdom⟩ :=
    gtz_rank_two size (deflateAtZeroAtomAt plane p theta h0 h1 hsize hplaneZero)
  obtain ⟨first, second, hne, hpairEq⟩ := Finset.card_eq_two.mp hcard
  have hcover : ∀ probe : Fin 2 → ℝ, probe ⬝ᵥ probe
      ≤ deflationScaleAt plane p theta
        * ((plane.atom first ⬝ᵥ probe) ^ 2 + (plane.atom second ⬝ᵥ probe) ^ 2) := by
    intro probe
    have hraw := dotProduct_self_le_deflationScaleAt_mul_sum plane p h0 h1 hsize hplaneZero
      pair hdom probe
    rwa [hpairEq, Finset.sum_insert (by simp [hne]), Finset.sum_singleton] at hraw
  have hscalePos : 0 < deflationScaleAt plane p theta :=
    deflationScaleAt_pos plane hsize p h0 h1
  have hscaleLt : deflationScaleAt plane p theta < 1 :=
    deflationScaleAt_lt_one plane hsize p h0 h1
  have hkill : ∀ survivor : Fin size,
      (∀ probe : Fin 2 → ℝ, probe ⬝ᵥ probe
        ≤ deflationScaleAt plane p theta * (plane.atom survivor ⬝ᵥ probe) ^ 2) → False := by
    intro survivor hbad
    have hperp := hbad ![-(plane.atom survivor 1), plane.atom survivor 0]
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hperp
    have hzeroFirst : plane.atom survivor 0 * plane.atom survivor 0 = 0 := by
      nlinarith [hperp, mul_self_nonneg (plane.atom survivor 0),
        mul_self_nonneg (plane.atom survivor 1)]
    have hzeroSecond : plane.atom survivor 1 * plane.atom survivor 1 = 0 := by
      nlinarith [hperp, mul_self_nonneg (plane.atom survivor 0),
        mul_self_nonneg (plane.atom survivor 1)]
    have hunit := hbad ![1, 0]
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hunit
    nlinarith [hunit, hzeroFirst, hzeroSecond, hscalePos,
      mul_self_eq_zero.mp hzeroFirst, mul_self_eq_zero.mp hzeroSecond]
  have hnotMem : p ∉ pair := by
    rw [hpairEq]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (hleft | hright)
    · refine hkill second fun probe => ?_
      have hraw := hcover probe
      rw [← hleft, hplaneZero] at hraw
      simp only [zero_dotProduct] at hraw
      nlinarith [hraw]
    · refine hkill first fun probe => ?_
      have hraw := hcover probe
      rw [← hright, hplaneZero] at hraw
      simp only [zero_dotProduct] at hraw
      nlinarith [hraw]
  have hfirstNe : first ≠ p := by
    intro heq
    exact hnotMem (by rw [hpairEq, ← heq]; exact Finset.mem_insert_self _ _)
  have hsecondNe : second ≠ p := by
    intro heq
    exact hnotMem (by rw [hpairEq, ← heq]; simp)
  have hleak : tau * ((D.atom first ⬝ᵥ D.atom p) ^ 2 + (D.atom second ⬝ᵥ D.atom p) ^ 2)
      ≤ leverageOf (D.atom p) * (1 - atomShare D p) := by
    have hid := leverage_mul_one_sub_atomShare D p
    have hsubset : pair ⊆ Finset.univ.erase p := by
      intro c hc
      exact Finset.mem_erase.mpr ⟨fun heq => hnotMem (heq ▸ hc), Finset.mem_univ c⟩
    have hpart : ∑ c ∈ pair, D.weight c * (D.atom c ⬝ᵥ D.atom p) ^ 2
        ≤ ∑ d ∈ Finset.univ.erase p, D.weight d * (D.atom d ⬝ᵥ D.atom p) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubset
        fun i _ _ => mul_nonneg (D.weight_pos i).le (sq_nonneg _)
    rw [hpairEq, Finset.sum_insert (by simp [hne]), Finset.sum_singleton] at hpart
    have hfirstFloor := hfloor first hfirstNe
    have hsecondFloor := hfloor second hsecondNe
    nlinarith [hid, hpart, hfirstFloor, hsecondFloor, sq_nonneg (D.atom first ⬝ᵥ D.atom p),
      sq_nonneg (D.atom second ⬝ᵥ D.atom p)]
  have hscaleValue : (1 - deflationScaleAt plane p theta) * (1 - theta * D.weight p)
      = D.weight p * (1 - theta) := by
    have hraw := one_sub_deflationScaleAt_mul plane hsize p h0 h1
    rwa [hplaneWeight p] at hraw
  have hdenPos : (0 : ℝ) < 1 - theta * D.weight p := by nlinarith
  have hleakBound : ((D.atom first ⬝ᵥ D.atom p) ^ 2 + (D.atom second ⬝ᵥ D.atom p) ^ 2)
        * (1 - D.weight p)
      < leverageOf (D.atom p) * ((1 - D.weight p) - (1 - atomShare D p)) * (1 - theta) := by
    have hstep1 : tau * ((D.atom first ⬝ᵥ D.atom p) ^ 2 + (D.atom second ⬝ᵥ D.atom p) ^ 2)
          * (1 - D.weight p)
        ≤ leverageOf (D.atom p) * (1 - atomShare D p) * (1 - D.weight p) :=
      mul_le_mul_of_nonneg_right hleak hmassPos.le
    have hstep2 : leverageOf (D.atom p) * ((1 - D.weight p) * (1 - atomShare D p))
        < leverageOf (D.atom p)
          * (tau * (((1 - D.weight p) - (1 - atomShare D p)) * (1 - theta))) :=
      mul_lt_mul_of_pos_left hkey hlev
    have hmul : tau * (((D.atom first ⬝ᵥ D.atom p) ^ 2 + (D.atom second ⬝ᵥ D.atom p) ^ 2)
          * (1 - D.weight p))
        < tau * (leverageOf (D.atom p) * ((1 - D.weight p) - (1 - atomShare D p))
          * (1 - theta)) := by
      nlinarith [hstep1, hstep2]
    exact lt_of_mul_lt_mul_left hmul htau.le
  have hEqTheta : (leverageOf (D.atom p) * leverageOf (D.atom p) - leverageOf (D.atom p))
        * (D.weight p * (1 - theta))
      = leverageOf (D.atom p) * ((1 - D.weight p) - (1 - atomShare D p)) * (1 - theta) := by
    rw [hshareDef]; ring
  have hdisc : (D.atom first ⬝ᵥ D.atom p) ^ 2 + (D.atom second ⬝ᵥ D.atom p) ^ 2
      < (leverageOf (D.atom p) * leverageOf (D.atom p) - leverageOf (D.atom p)
          + ((D.atom first ⬝ᵥ D.atom p) ^ 2 + (D.atom second ⬝ᵥ D.atom p) ^ 2))
        * (1 - deflationScaleAt plane p theta) := by
    have hexpand : (leverageOf (D.atom p) * leverageOf (D.atom p) - leverageOf (D.atom p)
          + ((D.atom first ⬝ᵥ D.atom p) ^ 2 + (D.atom second ⬝ᵥ D.atom p) ^ 2))
        * (1 - deflationScaleAt plane p theta) * (1 - theta * D.weight p)
        = (leverageOf (D.atom p) * leverageOf (D.atom p) - leverageOf (D.atom p)
          + ((D.atom first ⬝ᵥ D.atom p) ^ 2 + (D.atom second ⬝ᵥ D.atom p) ^ 2))
          * (D.weight p * (1 - theta)) := by
      rw [mul_assoc, hscaleValue]
    have hkeyMul : ((D.atom first ⬝ᵥ D.atom p) ^ 2 + (D.atom second ⬝ᵥ D.atom p) ^ 2)
        * (1 - theta * D.weight p)
        < (leverageOf (D.atom p) * leverageOf (D.atom p) - leverageOf (D.atom p)
          + ((D.atom first ⬝ᵥ D.atom p) ^ 2 + (D.atom second ⬝ᵥ D.atom p) ^ 2))
          * (D.weight p * (1 - theta)) := by
      nlinarith [hleakBound, hEqTheta]
    nlinarith [hkeyMul, hexpand, hdenPos]
  refine ⟨insert p pair, by rw [Finset.card_insert_of_notMem hnotMem, hcard],
    Matrix.posDef_iff_dotProduct_mulVec.mpr
      ⟨isHermitian_designGap D (insert p pair), ?_⟩⟩
  intro probe hprobe
  rw [star_trivial, dominationGap_form, Finset.sum_insert hnotMem, hpairEq,
    Finset.sum_insert (by simp [hne]), Finset.sum_singleton]
  set axisRead : ℝ := probe ⬝ᵥ D.atom p with haxisRead
  set frameFirst : ℝ := probe ⬝ᵥ planeFirst (D.atom p) with hframeFirst
  set frameSecond : ℝ := probe ⬝ᵥ planeSecond (D.atom p) with hframeSecond
  set ratio : ℝ := axisRead / leverageOf (D.atom p) with hratio
  have hlevNe : leverageOf (D.atom p) ≠ 0 := ne_of_gt hlev
  have hratioMul : leverageOf (D.atom p) * ratio = axisRead := by
    rw [hratio]; field_simp
  have hselfDot : D.atom p ⬝ᵥ D.atom p = leverageOf (D.atom p) :=
    (leverageOf_eq_dotProduct_self (D.atom p)).symm
  set planeFirstRead : ℝ := (D.atom first ⬝ᵥ planeFirst (D.atom p)) * frameFirst
    + (D.atom first ⬝ᵥ planeSecond (D.atom p)) * frameSecond with hplaneFirstRead
  set planeSecondRead : ℝ := (D.atom second ⬝ᵥ planeFirst (D.atom p)) * frameFirst
    + (D.atom second ⬝ᵥ planeSecond (D.atom p)) * frameSecond with hplaneSecondRead
  have hreadFirst : D.atom first ⬝ᵥ probe
      = ratio * (D.atom first ⬝ᵥ D.atom p) + planeFirstRead := by
    rw [dotProduct_frame_expansion hbase (D.atom first) probe, hselfDot, hplaneFirstRead,
      ← hframeFirst, ← hframeSecond, ← haxisRead, hratio]
    ring
  have hreadSecond : D.atom second ⬝ᵥ probe
      = ratio * (D.atom second ⬝ᵥ D.atom p) + planeSecondRead := by
    rw [dotProduct_frame_expansion hbase (D.atom second) probe, hselfDot, hplaneSecondRead,
      ← hframeFirst, ← hframeSecond, ← haxisRead, hratio]
    ring
  have hreadBase : D.atom p ⬝ᵥ probe = axisRead := by
    rw [haxisRead]; exact dotProduct_comm _ _
  have hparseval : probe ⬝ᵥ probe
      = leverageOf (D.atom p) * ratio ^ 2 + frameFirst ^ 2 + frameSecond ^ 2 := by
    rw [frame_parseval hbase probe, hselfDot, ← hframeFirst, ← hframeSecond, ← haxisRead,
      ← hratioMul]
    field_simp
  have hcoverFrame : frameFirst ^ 2 + frameSecond ^ 2
      ≤ deflationScaleAt plane p theta * (planeFirstRead ^ 2 + planeSecondRead ^ 2) := by
    have hraw := hcover ![frameFirst, frameSecond]
    have hleft : (![frameFirst, frameSecond] : Fin 2 → ℝ) ⬝ᵥ ![frameFirst, frameSecond]
        = frameFirst ^ 2 + frameSecond ^ 2 := by
      simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    have hfirstPlane : plane.atom first ⬝ᵥ ![frameFirst, frameSecond] = planeFirstRead := by
      rw [hplaneAtom, hplaneFirstRead]
      simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hsecondPlane : plane.atom second ⬝ᵥ ![frameFirst, frameSecond] = planeSecondRead := by
      rw [hplaneAtom, hplaneSecondRead]
      simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rwa [hleft, hfirstPlane, hsecondPlane] at hraw
  have hcauchy : ((D.atom first ⬝ᵥ D.atom p) * planeFirstRead
        + (D.atom second ⬝ᵥ D.atom p) * planeSecondRead) ^ 2
      ≤ ((D.atom first ⬝ᵥ D.atom p) ^ 2 + (D.atom second ⬝ᵥ D.atom p) ^ 2)
        * (planeFirstRead ^ 2 + planeSecondRead ^ 2) := by
    nlinarith [sq_nonneg ((D.atom first ⬝ᵥ D.atom p) * planeSecondRead
      - (D.atom second ⬝ᵥ D.atom p) * planeFirstRead)]
  have hprobePos : 0 < probe ⬝ᵥ probe := dotProduct_self_pos hprobe
  have hplaneMassNonneg : (0 : ℝ) ≤ planeFirstRead ^ 2 + planeSecondRead ^ 2 := by positivity
  have hlevGap : 0 < leverageOf (D.atom p) * (leverageOf (D.atom p) - 1) :=
    mul_pos hlev (by linarith)
  have hEpos : 0 < leverageOf (D.atom p) * leverageOf (D.atom p) - leverageOf (D.atom p)
      + ((D.atom first ⬝ᵥ D.atom p) ^ 2 + (D.atom second ⬝ᵥ D.atom p) ^ 2) := by
    linarith [hlevGap, sq_nonneg (D.atom first ⬝ᵥ D.atom p),
      sq_nonneg (D.atom second ⬝ᵥ D.atom p)]
  have hparsevalGroup : probe ⬝ᵥ probe
      = leverageOf (D.atom p) * ratio ^ 2 + (frameFirst ^ 2 + frameSecond ^ 2) := by
    rw [hparseval]; ring
  have hnz : 0 < ratio ^ 2 + (planeFirstRead ^ 2 + planeSecondRead ^ 2) :=
    ratioSq_add_mass_pos hprobePos hparsevalGroup hcoverFrame hplaneMassNonneg
  have hcore := leakyForm_pos_of_discriminant_lt hEpos hplaneMassNonneg hdisc hcauchy hnz
  rw [hreadBase, hreadFirst, hreadSecond, hparseval, ← hratioMul]
  exact gap_pos_of_leaky_covering hcoverFrame hcore

/-- **THE DEFLATION SHARE THAT HALVES THE GAP.**  When `B < A` and both are
nonnegative, the share `(A - B) / (2 * A)` lies in `(0, 1)` and moves `A` to the
midpoint of `A` and `B`.  This is the choice of `theta` that turns the strict
hypothesis of `Gtz.exists_posDef_triple_of_shareDefect_lt_at` into the limit
hypothesis. -/
theorem deflationShare_half_gap {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (hlt : B < A) :
    0 < (A - B) / (2 * A) ∧ (A - B) / (2 * A) < 1 ∧
      A * (1 - (A - B) / (2 * A)) = (A + B) / 2 := by
  refine ⟨div_pos (by linarith) (by linarith), ?_, ?_⟩
  · rw [div_lt_one (by linarith)]
    linarith
  · field_simp
    ring

/-- **THE PERTURBED SPIKE, IN THE LIMIT SHARE.**  The deflation share disappears.
A share defect below `tau * m / (m + tau)` builds a strictly dominating triple.

The witness share is `theta = (tau * (m - eps) - m * eps) / (2 * tau * (m - eps))`,
which the hypothesis makes positive and less than one. -/
theorem exists_posDef_triple_of_shareDefect_lt_sharp (D : WeightedDesign size 3) (p : Fin size)
    {tau : ℝ} (htau : 0 < tau) (hfloor : ∀ d : Fin size, d ≠ p → tau ≤ D.weight d)
    (hkey : (1 - D.weight p) * (1 - atomShare D p)
      < tau * ((1 - D.weight p) - (1 - atomShare D p))) :
    ∃ triple : Finset (Fin size), triple.card = 3 ∧ (subsetSum D triple - 1).PosDef := by
  have hsize3 : 3 ≤ size := rank_le_of_design D
  have hsize : 2 ≤ size := by omega
  have hweightLt : D.weight p < 1 := weight_lt_one D hsize p
  have hdefectNonneg : 0 ≤ 1 - atomShare D p := by
    linarith [atomShare_le_one_ofAnyRank D p]
  have hmassPos : 0 < 1 - D.weight p := by linarith
  have hprodNonneg : 0 ≤ (1 - D.weight p) * (1 - atomShare D p) :=
    mul_nonneg hmassPos.le hdefectNonneg
  obtain ⟨h0, h1, hvalue⟩ := deflationShare_half_gap
    (A := tau * ((1 - D.weight p) - (1 - atomShare D p)))
    (B := (1 - D.weight p) * (1 - atomShare D p)) (by linarith) hprodNonneg hkey
  refine exists_posDef_triple_of_shareDefect_lt_at D p htau h0 h1 hfloor ?_
  have hrw : tau * (((1 - D.weight p) - (1 - atomShare D p))
        * (1 - (tau * ((1 - D.weight p) - (1 - atomShare D p))
            - (1 - D.weight p) * (1 - atomShare D p))
          / (2 * (tau * ((1 - D.weight p) - (1 - atomShare D p))))))
      = tau * ((1 - D.weight p) - (1 - atomShare D p))
        * (1 - (tau * ((1 - D.weight p) - (1 - atomShare D p))
            - (1 - D.weight p) * (1 - atomShare D p))
          / (2 * (tau * ((1 - D.weight p) - (1 - atomShare D p))))) := by ring
  rw [hrw, hvalue]
  linarith

/-! ## 3. The sharp share floor -/

/-- **THE SHARE FLOOR, SHARPENED.**  A design with no strictly dominating triple
obeys `tau * m <= eps * (m + tau)`, where `eps = 1 - atomShare D p`,
`m = 1 - D.weight p` and `tau` is a floor on the OTHER weights.

Read as a floor, `eps >= tau * m / (m + tau)`.  Equivalently `1 / eps` is at most
`1 / m + 1 / tau`.  The landed
`Gtz.weightFloor_mul_weightDefect_le_shareDefect` has `2 * m` in place of `m`.

The weak dominator of `Gtz.IsTie` goes unused, so this holds on a full
dimensional set of designs. -/
theorem weightFloor_mul_weightDefect_le_shareDefect_sharp (D : WeightedDesign size 3)
    (hno : ∀ C : Finset (Fin size), C.card = 3 → ¬ (subsetSum D C - 1).PosDef)
    (p : Fin size) {tau : ℝ} (h0 : 0 < tau)
    (hfloor : ∀ d : Fin size, d ≠ p → tau ≤ D.weight d) :
    tau * (1 - D.weight p) ≤ (1 - atomShare D p) * ((1 - D.weight p) + tau) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨triple, hcard, hposDef⟩ :=
    exists_posDef_triple_of_shareDefect_lt_sharp D p h0 hfloor (by nlinarith [hcon])
  exact hno triple hcard hposDef

/-- **THE SHARE FLOOR OF A TIE, SHARPENED.**  The tie form of the sharp floor. -/
theorem weightFloor_mul_weightDefect_le_shareDefect_sharp_isTie (D : WeightedDesign size 3)
    (htie : IsTie D) (p : Fin size) {tau : ℝ} (h0 : 0 < tau)
    (hfloor : ∀ d : Fin size, d ≠ p → tau ≤ D.weight d) :
    tau * (1 - D.weight p) ≤ (1 - atomShare D p) * ((1 - D.weight p) + tau) :=
  weightFloor_mul_weightDefect_le_shareDefect_sharp D htie.2 p h0 hfloor

/-! ## 4. The `(6,3)` constant -/

/-- **THE FIVE OTHER WEIGHTS.**  A floor on the labels other than `p` gives
`5 * tau <= 1 - D.weight p`.  The label `p` itself carries no floor. -/
theorem five_mul_weightFloor_le_weightDefect_sixThree (D : WeightedDesign 6 3) (p : Fin 6)
    {tau : ℝ} (hfloor : ∀ d : Fin 6, d ≠ p → tau ≤ D.weight d) :
    5 * tau ≤ 1 - D.weight p := by
  classical
  have hsplit := Finset.add_sum_erase Finset.univ D.weight (Finset.mem_univ p)
  rw [D.weight_sum_one] at hsplit
  have hcard : (Finset.univ.erase p).card = 5 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ p)]
    simp
  have hlow : ∑ _c ∈ Finset.univ.erase p, tau ≤ ∑ c ∈ Finset.univ.erase p, D.weight c :=
    Finset.sum_le_sum fun c hc => hfloor c (Finset.mem_erase.mp hc).1
  rw [Finset.sum_const, hcard, nsmul_eq_mul] at hlow
  push_cast at hlow
  linarith

/-- **THE SHARE FLOOR OF A `(6,3)` DESIGN WITH NO STRICT DOMINATOR.**  The share
defect of EVERY label is at least `5 * tau / 6`, where `tau` is a floor on the
five OTHER weights.

The constant `5 / 6 = 0.8333...` replaces the landed `5 / 11 = 0.4545...`, and
the hypothesis is weaker: the landed theorem asks for a floor at `p` as well.
That matters at a spike, where `p` itself carries the smallest weight of the
design and the landed floor collapses to the weight of the spike. -/
theorem weightFloor_le_one_sub_atomShare_sixThree_sharp (D : WeightedDesign 6 3)
    (hno : ∀ C : Finset (Fin 6), C.card = 3 → ¬ (subsetSum D C - 1).PosDef)
    (p : Fin 6) {tau : ℝ} (h0 : 0 < tau) (hfloor : ∀ d : Fin 6, d ≠ p → tau ≤ D.weight d) :
    5 * tau / 6 ≤ 1 - atomShare D p := by
  have hmass := five_mul_weightFloor_le_weightDefect_sixThree D p hfloor
  have hdefectNonneg : 0 ≤ 1 - atomShare D p := by
    linarith [atomShare_le_one_ofAnyRank D p]
  by_contra hcon
  push Not at hcon
  have hkey : (1 - D.weight p) * (1 - atomShare D p)
      < tau * ((1 - D.weight p) - (1 - atomShare D p)) := by
    nlinarith [mul_pos (by linarith : (0 : ℝ) < 5 * tau / 6 - (1 - atomShare D p))
        (by linarith : (0 : ℝ) < tau + (1 - D.weight p)),
      mul_nonneg h0.le (by linarith : (0 : ℝ) ≤ (1 - D.weight p) - 5 * tau)]
  obtain ⟨triple, hcard, hposDef⟩ :=
    exists_posDef_triple_of_shareDefect_lt_sharp D p h0 hfloor hkey
  exact hno triple hcard hposDef

/-- **THE SHARE FLOOR OF A `(6,3)` TIE, SHARPENED.**  Every share defect is at
least `5 * tau / 6`. -/
theorem weightFloor_le_one_sub_atomShare_sixThree_isTie_sharp (D : WeightedDesign 6 3)
    (htie : IsTie D) {tau : ℝ} (h0 : 0 < tau) (hfloor : ∀ c : Fin 6, tau ≤ D.weight c)
    (p : Fin 6) :
    5 * tau / 6 ≤ 1 - atomShare D p :=
  weightFloor_le_one_sub_atomShare_sixThree_sharp D htie.2 p h0 (fun d _ => hfloor d)

/-- **THE SHARE CAP OF A `(6,3)` TIE, SHARPENED.**  Every share is at most
`1 - 5 * tau / 6`. -/
theorem atomShare_le_one_sub_weightFloor_sixThree_sharp (D : WeightedDesign 6 3)
    (htie : IsTie D) {tau : ℝ} (h0 : 0 < tau) (hfloor : ∀ c : Fin 6, tau ≤ D.weight c)
    (p : Fin 6) :
    atomShare D p ≤ 1 - 5 * tau / 6 := by
  linarith [weightFloor_le_one_sub_atomShare_sixThree_isTie_sharp D htie h0 hfloor p]

/-- **THE INSIDE RESIDUAL, DISCHARGED WITH THE SHARP CONSTANT.** -/
theorem insideShareFloor_sixThree_fiveSixths :
    InsideShareFloorSixThree (fun tau => 5 * tau / 6) := by
  intro D htie _ _ _ _ p _ tau h0 hfloor
  exact weightFloor_le_one_sub_atomShare_sixThree_isTie_sharp D htie h0 hfloor p

/-! ## 5. The wall of the route -/

/-- **THE ROUTE STOPS AT THE CONSTANT ONE.**  The sharp bound never passes the
weight floor itself, at any weight defect.  So no choice of the deflation share
carries this construction past `eps >= tau`. -/
theorem sharpShareFloor_lt_weightFloor {tau mass : ℝ} (htau : 0 < tau) (hmass : 0 < mass) :
    tau * mass / (mass + tau) < tau := by
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

/-- **THE LANDED ROUTE STOPPED AT ONE HALF.**  The bound of
`Gtz.weightFloor_mul_weightDefect_le_shareDefect` never passes half the weight
floor.  The sharpening of this module is what removes that ceiling. -/
theorem landedShareFloor_lt_half_weightFloor {tau mass : ℝ} (htau : 0 < tau)
    (hmass : 0 < mass) :
    tau * mass / (2 * mass + tau) < tau / 2 := by
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

/-- **THE `(6,3)` CONSTANT IS BEST POSSIBLE FOR THIS ROUTE.**  The bound
`tau * m / (m + tau)` at `m = 5 * tau` is exactly `5 * tau / 6`, so no better
constant depends on `tau` alone. -/
theorem sharpShareFloor_at_five_mul {tau : ℝ} (htau : 0 < tau) :
    tau * (5 * tau) / (5 * tau + tau) = 5 * tau / 6 := by
  field_simp
  ring

/-! ## 6. What the constant buys the selector -/

/-- **THE SELECTOR, FROM A CEILING BELOW `5 / 6`.**  The sharp floor of this
module carries `Gtz.genericDominatorSelectorSixThree_of_floor_of_ceiling`.  The
ceiling now has to stay below `5 * tau / 6` and not below `5 * tau / 11`. -/
theorem genericDominatorSelectorSixThree_of_ceiling_lt_fiveSixths {ceiling : ℝ → ℝ}
    (hstrict : ∀ tau : ℝ, 0 < tau → ceiling tau < 5 * tau / 6)
    (hceiling : BlindShareCeilingSixThree ceiling) :
    GenericDominatorSelectorSixThree :=
  genericDominatorSelectorSixThree_of_floor_of_ceiling hstrict
    insideShareFloor_sixThree_fiveSixths hceiling

/-- **THE CELL, FROM A CEILING BELOW `5 / 6` AND THE GENERIC STRATUM.** -/
theorem gtzWeighted_six_three_of_ceiling_lt_fiveSixths {ceiling : ℝ → ℝ}
    (hstrict : ∀ tau : ℝ, 0 < tau → ceiling tau < 5 * tau / 6)
    (hceiling : BlindShareCeilingSixThree ceiling)
    (hgeneric : GenericStratumClosedSixThree) :
    GtzWeighted 6 3 :=
  gtzWeighted_six_three_of_floor_of_ceiling hstrict insideShareFloor_sixThree_fiveSixths
    hceiling hgeneric

/-- **THE CELL, FROM AN OUTSIDE TRANSVERSE CEILING BELOW `5 / 6`.** -/
theorem gtzWeighted_six_three_of_outsideTransverseCeiling_lt_fiveSixths {ceiling : ℝ → ℝ}
    (hstrict : ∀ tau : ℝ, 0 < tau → ceiling tau < 5 * tau / 6)
    (houter : OutsideTransverseCeilingSixThree ceiling)
    (hgeneric : GenericStratumClosedSixThree) :
    GtzWeighted 6 3 :=
  gtzWeighted_six_three_of_floor_of_outsideTransverseCeiling hstrict
    insideShareFloor_sixThree_fiveSixths houter hgeneric

/-! ## 7. A large share forces a light companion -/

/-- **THE COMPANION OF A LARGE SHARE.**  At a `(6,3)` design with no strictly
dominating triple, a share defect `eps` below the weight defect `m` forces SOME
other label to carry weight at most `m * eps / (m - eps)`.

So a share near one does not come alone.  A second weight collapses with it, and
the sharp form is what says so.  The landed factor two gives `2 * m * eps` here. -/
theorem exists_weight_le_of_shareDefect_sixThree (D : WeightedDesign 6 3)
    (hno : ∀ C : Finset (Fin 6), C.card = 3 → ¬ (subsetSum D C - 1).PosDef) (p : Fin 6) :
    ∃ d : Fin 6, d ≠ p ∧
      D.weight d * ((1 - D.weight p) - (1 - atomShare D p))
        ≤ (1 - D.weight p) * (1 - atomShare D p) := by
  classical
  have hne : (Finset.univ.erase p).Nonempty := by
    refine Finset.card_pos.mp ?_
    rw [Finset.card_erase_of_mem (Finset.mem_univ p)]
    simp
  obtain ⟨d0, hd0, hmin⟩ := Finset.exists_min_image (Finset.univ.erase p) D.weight hne
  refine ⟨d0, (Finset.mem_erase.mp hd0).1, ?_⟩
  have hfloor : ∀ d : Fin 6, d ≠ p → D.weight d0 ≤ D.weight d := by
    intro d hd
    exact hmin d (Finset.mem_erase.mpr ⟨hd, Finset.mem_univ d⟩)
  have hsharp := weightFloor_mul_weightDefect_le_shareDefect_sharp D hno p
    (D.weight_pos d0) hfloor
  nlinarith [hsharp]

/-- **THE COMPANION, IN A CLEAN FORM.**  When the share defect is at most half of
the weight defect, some other label carries weight at most `2 * eps`. -/
theorem exists_weight_le_two_mul_shareDefect_sixThree (D : WeightedDesign 6 3)
    (hno : ∀ C : Finset (Fin 6), C.card = 3 → ¬ (subsetSum D C - 1).PosDef) (p : Fin 6)
    (hhalf : 2 * (1 - atomShare D p) ≤ 1 - D.weight p) :
    ∃ d : Fin 6, d ≠ p ∧ D.weight d ≤ 2 * (1 - atomShare D p) := by
  obtain ⟨d, hd, hbound⟩ := exists_weight_le_of_shareDefect_sixThree D hno p
  refine ⟨d, hd, ?_⟩
  have hsize : (2 : ℕ) ≤ 6 := by norm_num
  have hdefectNonneg : 0 ≤ 1 - atomShare D p := by
    linarith [atomShare_le_one_ofAnyRank D p]
  have hmassPos : 0 < 1 - D.weight p := by
    linarith [weight_lt_one D hsize p]
  nlinarith [hbound, D.weight_pos d, hdefectNonneg, hmassPos]

/-! ## 8. The leverage ceiling -/

/-- **THE LEVERAGE CEILING, SHARPENED.**  A floor on the five weights other than
`p` caps the squared length of the atom at `p` by `(1 - 5 * tau / 6) / tau`.

The cap comes FROM a weight floor, so it is not a compactification on its own:
the measured escape drives one weight to zero and the cap goes to infinity with
it.  On the stratum where the smallest weight is at least a fixed `tau`, the cap
is a genuine bound on the whole design. -/
theorem leverage_le_of_noPosDefTriple_sixThree (D : WeightedDesign 6 3)
    (hno : ∀ C : Finset (Fin 6), C.card = 3 → ¬ (subsetSum D C - 1).PosDef)
    {tau : ℝ} (h0 : 0 < tau) (hfloor : ∀ c : Fin 6, tau ≤ D.weight c) (p : Fin 6) :
    leverageOf (D.atom p) ≤ (1 - 5 * tau / 6) / tau := by
  have hshare := weightFloor_le_one_sub_atomShare_sixThree_sharp D hno p h0
    (fun d _ => hfloor d)
  have hshareDef : atomShare D p = D.weight p * leverageOf (D.atom p) := rfl
  rw [hshareDef] at hshare
  rw [le_div_iff₀ h0]
  nlinarith [hfloor p, leverageOf_nonneg (D.atom p), hshare]

/-! ## 9. The sharp floor at the landed `(6,3)` tie -/

/-- **THE SHARP FLOOR IS NOT VACUOUS, AND IT IS NOT TIGHT.**  At
`Gtz.uniformTieDesign` every weight is `1/6`, so the sharp floor reads `5/36`.
The smallest share defect there is `7/18 = 14/36`, so the tie clears the sharp
floor by a factor of `2.8`.  The landed floor read `5/66`. -/
theorem weightFloor_le_shareDefect_uniformTieDesign_sharp (p : Fin 6) :
    (5 : ℝ) / 36 ≤ 1 - atomShare uniformTieDesign p ∧ (5 : ℝ) / 36 < 7 / 18 := by
  refine ⟨?_, by norm_num⟩
  have hfloor := weightFloor_le_one_sub_atomShare_sixThree_isTie_sharp uniformTieDesign
    uniformTieDesign_isTie (tau := 1 / 6) (by norm_num)
    (fun c => by rw [uniformTieDesign_weight]) p
  linarith

/-- **THE MEASURED CEILING IS ABOVE THE SHARP FLOOR, AND THE COMPOSITION NEVER
FIRES.**  A retraction.  An earlier docstring here cited a ceiling measurement of
`0.54` times the weight floor and attributed it to the record of
`Gtz.AnchoredStratumAttack`.  **That module records no such number.**  It measures
the ceiling quantity `Sum / (tau * A)` over 1626 primitive all-heavy anchored
designs at 256 bits, and reports a range of `2.33` to `96.4`, with none below
`5 / 6`.

The two quantities are different.  The identity of
`Gtz.anchored_outside_transverse_identity` gives
`Sum / (tau * A) = (1 - atomShare D x) / tau + t_x * coupling / (tau * A)`.  The
share floor bounds the FIRST term only.  The ceiling caps the WHOLE ratio.  They
differ by the coupling energy, which is large.

The structural reason no measurement can supply a ceiling below the floor:
`Sum_out = A - t_x * (D.atom x ⬝ᵥ nu) ^ 2` is Parseval read at the wedge normal,
so a ceiling below `A * ceiling tau` says `atomShare D x > 1 - ceiling tau`.
**The ceiling is a share floor from below and the share floor is a share ceiling
from above.**  `Gtz.outsideTransverseCeiling_iff_anchoredPackageEmpty` states the
consequence, with the floor as a parameter, so a sharper floor does not break it.

The arithmetic below records the retraction: the sharp floor stays below the
measured minimum of the ceiling quantity, so the composition of this module with
that measurement is empty. -/
theorem measured_ceiling_min_above_fiveSixths :
    (5 : ℝ) / 6 < 2.33 := by norm_num

end Gtz
