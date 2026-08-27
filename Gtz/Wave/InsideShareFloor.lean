/-
Copyright (c) 2026 Grigory Evko. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
# The share floor inside a dominating triple

`Gtz.atomShare_lt_one_of_isTie` caps every share of a rank-three tie strictly
below one, and it gives no margin.  `Gtz.weightFloor_le_one_sub_atomShare_of_notMem`
gives a margin, but only for a label OUTSIDE a dominating subset.  This module
closes the remaining half.  It prices the share defect of EVERY label of a
`(6,3)` tie in terms of the smallest weight, and the price is LINEAR.

## The perturbation of the spike

`Gtz.exists_posDef_triple_of_atomShare_eq_one` builds a strict dominator from a
share of exactly one.  Every step of that construction survives a share below
one, because the frame `(planeFirst, planeSecond)` comes from the atom itself.
So the in-plane restriction still kills the atom (`plane.atom p = 0`), the
deflation still applies, and rank-two GTZ still returns a covering pair.  Only
the READING of the two partners changes.  A partner now reads the probe as
`R * B + u`, where `u` is the in-plane part and `R * B` is the leak along the
atom.  The base theorem has `B = 0`.

## What the leak costs

Write `eps = 1 - atomShare D p` for the share defect and `m = 1 - D.weight p`.
`Gtz.leverage_mul_one_sub_atomShare` prices the leak of the two partners at
`tau * (B_a ^ 2 + B_b ^ 2) <= leverageOf (D.atom p) * eps`, where `tau` is a
floor on the two partner weights.  The Cauchy-Schwarz form of the perturbed
covering is a quadratic form in the axis coordinate and the in-plane length.
That form is positive definite exactly when

  `2 * (B_a ^ 2 + B_b ^ 2) * m < leverageOf (D.atom p) * (m - eps)` ,

and the leak price turns this into `2 * m * eps < tau * (m - eps)`, which is a
statement about three scalars alone.  `Gtz.exists_posDef_triple_of_shareDefect_lt`
is that theorem.

## The floor

A tie admits no strict dominator, so the hypothesis must fail.  The failure is
`tau * m <= eps * (2 * m + tau)`, and
`Gtz.weightFloor_mul_weightDefect_le_shareDefect` is that statement.  It is the
sharp output of the route, it holds at every size, and it asks for no
primitivity.

At a `(6,3)` tie the five other weights force `5 * tau <= m`, and the sharp form
becomes `5 * tau / 11 <= eps`.  `Gtz.weightFloor_le_one_sub_atomShare_sixThree`
is that floor.  It does not care whether the label sits inside a dominating
triple or outside it, so it discharges the residual
`Gtz.InsideShareFloorSixThree` and the outside law of
`Gtz.weightFloor_le_one_sub_atomShare_of_notMem` at the same time.

The floor is LINEAR in the smallest weight.  A quadratic floor comes out of the
same construction if the two partner leaks are priced one at a time and the
cross terms are split by a fixed Young parameter.  The loss is the parameter: the
exact discriminant of the leaky form prices the cross terms at
`2 * m / D.weight p`, and the `m` there is what cancels the `m` of `5 * tau <= m`.

## Where the field enters

The construction consumes `Gtz.gtz_rank_two`, whose covering constant is one and
is REAL.  The named step is the deflation: `Gtz.deflationScale` is strictly below
one only because the rank-two constant is exactly one, and the whole margin
`1 - deflationScale = D.weight p / (2 - D.weight p)` comes from that.  Over the
complex numbers the rank-two constant is `alpha_2 <= 2 - 2 / sqrt 3`, the
deflation scale is no longer below one, and `Gtz.complexHingeSixDesign` carries a
share of exactly one at weight `1 / 25`.  Every theorem of this module reads
`0 <= 0` there and says nothing.

## The floor at the landed tie

`Gtz.uniformTieDesign` is a `(6,3)` tie with every weight `1/6`, so the floor
reads `5/66`.  Its smallest share defect is `7/18`
(`Gtz.shareDefect_uniformTieDesign`), which clears the floor by a factor above
five.  So the floor is not vacuous and it is not tight.

## Measured

[MEASURED 2026-08-26, `scratchpad/share/check.c`, C, 400000 random `(6,3)`
Parseval designs made by a Cholesky whitening of random atoms and weights.  For
each design and each label that satisfies `2 * m * eps < tau * (m - eps)`, the
run enumerates all 15 pairs, keeps the ones that dominate the deflated plane
restriction, and measures the smallest eigenvalue of `S - 1` on the triple.

26205 label cases pass the hypothesis and give 74189 dominating pairs.  Zero
pairs contain the label itself.  The smallest eigenvalue is positive at every
one of the 74189 triples, and its minimum over the run is `1.49e-2`.] -/
import Gtz.Wave.SpikeQuantified
import Gtz.Quantitative.UniformWeightTie

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

namespace Gtz

open Finset Matrix

variable {size : ℕ}

/-! ## 1. Three scalar laws of the perturbed covering form -/

/-- **THE PROBE HAS AN AXIS PART OR AN IN-PLANE PART.**  A probe of positive
squared length splits into an axis coordinate and an in-plane mass, and the two
do not vanish together. -/
theorem ratioSq_add_mass_pos {lev ratio frameMass scale mass total : ℝ}
    (htotal : 0 < total) (heq : total = lev * ratio ^ 2 + frameMass)
    (hcov : frameMass ≤ scale * mass) (hmass : 0 ≤ mass) :
    0 < ratio ^ 2 + mass := by
  rcases eq_or_lt_of_le (add_nonneg (sq_nonneg ratio) hmass) with hzero | hpos
  · exfalso
    have hratioZero : ratio ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg ratio)
    have hmassZero : mass = 0 := le_antisymm (by linarith [sq_nonneg ratio]) hmass
    rw [hmassZero, mul_zero] at hcov
    rw [heq, hratioZero, mul_zero, zero_add] at htotal
    linarith
  · exact hpos

/-- **THE LEAKY FORM IS POSITIVE DEFINITE.**  The perturbed covering contributes a
quadratic form in the axis coordinate and the in-plane length.  The form is
positive whenever its discriminant is negative, which reads
`leakSum < bigE * scaleGap`.

The proof is one completion of the square:
`bigE * form = (bigE * ratio + cross) ^ 2 + (bigE * scaleGap - leakSum) * mass
+ (leakSum * mass - cross ^ 2)`. -/
theorem leakyForm_pos_of_discriminant_lt {bigE scaleGap leakSum cross ratio mass : ℝ}
    (hE : 0 < bigE) (hmass : 0 ≤ mass) (hdisc : leakSum < bigE * scaleGap)
    (hcs : cross ^ 2 ≤ leakSum * mass) (hnz : 0 < ratio ^ 2 + mass) :
    0 < bigE * ratio ^ 2 + 2 * ratio * cross + scaleGap * mass := by
  rcases eq_or_lt_of_le hmass with hzero | hpos
  · rw [← hzero, mul_zero] at hcs
    have hcross : cross = 0 := by nlinarith [sq_nonneg cross]
    have hratioPos : 0 < ratio ^ 2 := by rw [← hzero] at hnz; linarith
    rw [hcross, ← hzero]
    nlinarith [mul_pos hE hratioPos]
  · have hposTerm : 0 < (bigE * scaleGap - leakSum) * mass := mul_pos (by linarith) hpos
    have hbig : 0 < bigE * (bigE * ratio ^ 2 + 2 * ratio * cross + scaleGap * mass) := by
      nlinarith [sq_nonneg (bigE * ratio + cross), hcs, hposTerm]
    nlinarith [hbig, hE]

/-- **THE GAP OF THE PERTURBED TRIPLE.**  The domination gap of the triple is the
leaky form plus the slack that the covering leaves.  The identity is a ring
identity, so the step needs no case split. -/
theorem gap_pos_of_leaky_covering {lev ratio leakFirst leakSecond inFirst inSecond
    frameFirst frameSecond scale : ℝ}
    (hcov : frameFirst ^ 2 + frameSecond ^ 2 ≤ scale * (inFirst ^ 2 + inSecond ^ 2))
    (hcore : 0 < (lev * lev - lev + (leakFirst ^ 2 + leakSecond ^ 2)) * ratio ^ 2
      + 2 * ratio * (leakFirst * inFirst + leakSecond * inSecond)
      + (1 - scale) * (inFirst ^ 2 + inSecond ^ 2)) :
    0 < (lev * ratio) ^ 2
      + ((ratio * leakFirst + inFirst) ^ 2 + (ratio * leakSecond + inSecond) ^ 2)
      - (lev * ratio ^ 2 + frameFirst ^ 2 + frameSecond ^ 2) := by
  nlinarith [hcov, hcore]

/-! ## 2. A small share defect builds a strict dominator -/

/-- **THE PERTURBED SPIKE.**  Let `p` be a label whose share defect `eps` is small
against the weight defect `m = 1 - D.weight p` and a floor `tau` on the other
weights.  Then the design carries a STRICTLY dominating triple, so it is not a
tie.

The hypothesis `2 * m * eps < tau * (m - eps)` is exactly the condition that the
perturbed covering form stays positive definite.  At `eps = 0` it reads `0 < tau * m`
and the theorem is `Gtz.exists_posDef_triple_of_atomShare_eq_one`.

Complexity: no search.  The triple is the label together with the pair that
rank-two GTZ returns on the deflated in-plane restriction. -/
theorem exists_posDef_triple_of_shareDefect_lt (D : WeightedDesign size 3) (p : Fin size)
    {tau : ℝ} (htau : 0 < tau) (hfloor : ∀ d : Fin size, d ≠ p → tau ≤ D.weight d)
    (hkey : 2 * (1 - D.weight p) * (1 - atomShare D p)
      < tau * ((1 - D.weight p) - (1 - atomShare D p))) :
    ∃ triple : Finset (Fin size), triple.card = 3 ∧ (subsetSum D triple - 1).PosDef := by
  classical
  have hsize3 : 3 ≤ size := rank_le_of_design D
  have hsize : 2 ≤ size := by omega
  -- the three scalars of the hypothesis
  have hweightPos : 0 < D.weight p := D.weight_pos p
  have hweightLt : D.weight p < 1 := weight_lt_one D hsize p
  have hdefectNonneg : 0 ≤ 1 - atomShare D p := by
    linarith [atomShare_le_one_ofAnyRank D p]
  have hmassPos : 0 < 1 - D.weight p := by linarith
  have hgapPos : 0 < (1 - D.weight p) - (1 - atomShare D p) := by
    nlinarith [hkey, hmassPos, hdefectNonneg, htau]
  -- the leverage is above one, so the atom is nonzero
  have hshareDef : atomShare D p = D.weight p * leverageOf (D.atom p) := rfl
  have honeLt : 1 < leverageOf (D.atom p) := by
    rw [hshareDef] at hgapPos
    nlinarith [hgapPos, hweightPos]
  have hlev : 0 < leverageOf (D.atom p) := by linarith
  have hbase : D.atom p ≠ 0 := by
    intro hzero
    rw [hzero] at hlev
    simp [leverageOf] at hlev
  -- the orthonormal frame of the plane normal to the atom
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
  -- rank-two GTZ on the deflated plane design
  obtain ⟨pair, hcard, hdom⟩ := gtz_rank_two size (deflateAtZeroAtom plane p hsize hplaneZero)
  obtain ⟨first, second, hne, hpairEq⟩ := Finset.card_eq_two.mp hcard
  have hcover : ∀ probe : Fin 2 → ℝ, probe ⬝ᵥ probe
      ≤ deflationScale plane p
        * ((plane.atom first ⬝ᵥ probe) ^ 2 + (plane.atom second ⬝ᵥ probe) ^ 2) := by
    intro probe
    have hraw := dotProduct_self_le_deflationScale_mul_sum plane p hsize hplaneZero pair
      hdom probe
    rwa [hpairEq, Finset.sum_insert (by simp [hne]), Finset.sum_singleton] at hraw
  have hscalePos : 0 < deflationScale plane p := deflationScale_pos plane hsize p
  have hscaleLt : deflationScale plane p < 1 := deflationScale_lt_one plane hsize p
  -- the covering pair misses the label
  have hkill : ∀ survivor : Fin size,
      (∀ probe : Fin 2 → ℝ, probe ⬝ᵥ probe
        ≤ deflationScale plane p * (plane.atom survivor ⬝ᵥ probe) ^ 2) → False := by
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
  -- the leak of the two partners along the atom, priced by the exact identity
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
  -- the discriminant of the perturbed covering form
  have hscaleValue : (1 - deflationScale plane p) * (2 - D.weight p) = D.weight p := by
    have hhalfNe : (1 : ℝ) - D.weight p / 2 ≠ 0 := by intro hzero; linarith
    have htwoNe : (2 : ℝ) - D.weight p ≠ 0 := by intro hzero; linarith
    rw [deflationScale, hplaneWeight p]
    field_simp
    ring
  have hleakBound : 2 * ((D.atom first ⬝ᵥ D.atom p) ^ 2 + (D.atom second ⬝ᵥ D.atom p) ^ 2)
        * (1 - D.weight p)
      < leverageOf (D.atom p) * ((1 - D.weight p) - (1 - atomShare D p)) := by
    have hmul : tau * (2 * ((D.atom first ⬝ᵥ D.atom p) ^ 2
          + (D.atom second ⬝ᵥ D.atom p) ^ 2) * (1 - D.weight p))
        < tau * (leverageOf (D.atom p) * ((1 - D.weight p) - (1 - atomShare D p))) := by
      nlinarith [hleak, hkey, hmassPos, hlev, hdefectNonneg]
    exact lt_of_mul_lt_mul_left hmul htau.le
  have hdisc : (D.atom first ⬝ᵥ D.atom p) ^ 2 + (D.atom second ⬝ᵥ D.atom p) ^ 2
      < (leverageOf (D.atom p) * leverageOf (D.atom p) - leverageOf (D.atom p)
          + ((D.atom first ⬝ᵥ D.atom p) ^ 2 + (D.atom second ⬝ᵥ D.atom p) ^ 2))
        * (1 - deflationScale plane p) := by
    have htwo : (0 : ℝ) < 2 - D.weight p := by linarith
    have hexpand : (leverageOf (D.atom p) * leverageOf (D.atom p) - leverageOf (D.atom p)
          + ((D.atom first ⬝ᵥ D.atom p) ^ 2 + (D.atom second ⬝ᵥ D.atom p) ^ 2))
        * (1 - deflationScale plane p) * (2 - D.weight p)
        = (leverageOf (D.atom p) * leverageOf (D.atom p) - leverageOf (D.atom p)
          + ((D.atom first ⬝ᵥ D.atom p) ^ 2 + (D.atom second ⬝ᵥ D.atom p) ^ 2))
          * D.weight p := by
      rw [mul_assoc, hscaleValue]
    have hkeyMul : ((D.atom first ⬝ᵥ D.atom p) ^ 2 + (D.atom second ⬝ᵥ D.atom p) ^ 2)
        * (2 - D.weight p)
        < (leverageOf (D.atom p) * leverageOf (D.atom p) - leverageOf (D.atom p)
          + ((D.atom first ⬝ᵥ D.atom p) ^ 2 + (D.atom second ⬝ᵥ D.atom p) ^ 2))
          * D.weight p := by
      have hLeq : D.weight p * leverageOf (D.atom p) = 1 - (1 - atomShare D p) := by
        rw [hshareDef]; ring
      nlinarith [hleakBound, hLeq, hlev, hweightPos]
    nlinarith [hkeyMul, hexpand, htwo]
  -- the strict dominator
  refine ⟨insert p pair, by rw [Finset.card_insert_of_notMem hnotMem, hcard],
    Matrix.posDef_iff_dotProduct_mulVec.mpr
      ⟨isHermitian_designGap D (insert p pair), ?_⟩⟩
  intro probe hprobe
  rw [star_trivial, dominationGap_form, Finset.sum_insert hnotMem, hpairEq,
    Finset.sum_insert (by simp [hne]), Finset.sum_singleton]
  -- the frame coordinates of the probe
  set axisRead : ℝ := probe ⬝ᵥ D.atom p with haxisRead
  set frameFirst : ℝ := probe ⬝ᵥ planeFirst (D.atom p) with hframeFirst
  set frameSecond : ℝ := probe ⬝ᵥ planeSecond (D.atom p) with hframeSecond
  set ratio : ℝ := axisRead / leverageOf (D.atom p) with hratio
  have hlevNe : leverageOf (D.atom p) ≠ 0 := ne_of_gt hlev
  have hratioMul : leverageOf (D.atom p) * ratio = axisRead := by
    rw [hratio]; field_simp
  have hselfDot : D.atom p ⬝ᵥ D.atom p = leverageOf (D.atom p) :=
    (leverageOf_eq_dotProduct_self (D.atom p)).symm
  -- the two partner readings split into a leak and an in-plane part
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
  -- Parseval in the frame
  have hparseval : probe ⬝ᵥ probe
      = leverageOf (D.atom p) * ratio ^ 2 + frameFirst ^ 2 + frameSecond ^ 2 := by
    rw [frame_parseval hbase probe, hselfDot, ← hframeFirst, ← hframeSecond, ← haxisRead,
      ← hratioMul]
    field_simp
  -- the covering, read in the frame coordinates
  have hcoverFrame : frameFirst ^ 2 + frameSecond ^ 2
      ≤ deflationScale plane p * (planeFirstRead ^ 2 + planeSecondRead ^ 2) := by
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
  -- Cauchy-Schwarz between the leaks and the in-plane parts
  have hcauchy : ((D.atom first ⬝ᵥ D.atom p) * planeFirstRead
        + (D.atom second ⬝ᵥ D.atom p) * planeSecondRead) ^ 2
      ≤ ((D.atom first ⬝ᵥ D.atom p) ^ 2 + (D.atom second ⬝ᵥ D.atom p) ^ 2)
        * (planeFirstRead ^ 2 + planeSecondRead ^ 2) := by
    nlinarith [sq_nonneg ((D.atom first ⬝ᵥ D.atom p) * planeSecondRead
      - (D.atom second ⬝ᵥ D.atom p) * planeFirstRead)]
  -- the perturbed covering form is positive definite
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

/-! ## 3. The sharp share floor of a rank-three tie -/

/-- **THE SHARE FLOOR, IN ITS SHARP FORM.**  At a rank-three tie, the share defect
`eps = 1 - atomShare D p`, the weight defect `m = 1 - D.weight p` and a floor
`tau` on the OTHER weights obey

  `tau * m <= eps * (2 * m + tau)` .

This is the exact negation of `Gtz.exists_posDef_triple_of_shareDefect_lt`, so it
is everything the route gives.  It holds at every size and it asks for no
primitivity.

Read as a floor, `eps >= tau * m / (2 * m + tau)`.  The floor grows with `m`, so a
label of SMALL weight is capped hardest: at `m` near one the floor is near
`tau / 2`, and the measured escape puts its spike at a weight of order `3e-4`. -/
theorem weightFloor_mul_weightDefect_le_shareDefect (D : WeightedDesign size 3)
    (htie : IsTie D) (p : Fin size) {tau : ℝ} (h0 : 0 < tau)
    (hfloor : ∀ d : Fin size, d ≠ p → tau ≤ D.weight d) :
    tau * (1 - D.weight p)
      ≤ (1 - atomShare D p) * (2 * (1 - D.weight p) + tau) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨triple, hcard, hposDef⟩ :=
    exists_posDef_triple_of_shareDefect_lt D p h0 hfloor (by nlinarith [hcon])
  exact htie.2 triple hcard hposDef

/-! ## 4. The linear share floor of a `(6,3)` tie -/

/-- **THE SHARE FLOOR OF A `(6,3)` TIE.**  Let `tau` be a floor on every weight.
Then the share defect of EVERY label is at least `5 * tau / 11`.

The floor is LINEAR in the smallest weight, it asks for no primitivity, and it
does not care whether the label sits inside a dominating triple or outside one.
`Gtz.weightFloor_le_one_sub_atomShare_of_notMem` gives the constant one for the
outside labels, so this theorem is the whole content of the inside residual
`Gtz.InsideShareFloorSixThree`.

The five weights other than `D.weight p` give `5 * tau <= 1 - D.weight p`, and
a tie refuses the strict dominator of
`Gtz.exists_posDef_triple_of_shareDefect_lt`.

RETIRED: `Gtz.weightFloor_le_one_sub_atomShare_sixThree_isTie_sharp` strictly
subsumes this theorem, because its constant `5 * tau / 6` beats `5 * tau / 11`. -/
theorem weightFloor_le_one_sub_atomShare_sixThree (D : WeightedDesign 6 3) (htie : IsTie D)
    {tau : ℝ} (h0 : 0 < tau) (hfloor : ∀ c : Fin 6, tau ≤ D.weight c) (p : Fin 6) :
    5 * tau / 11 ≤ 1 - atomShare D p := by
  classical
  by_contra hcon
  push Not at hcon
  -- the five other weights
  have hmass : 5 * tau ≤ 1 - D.weight p := by
    have hsplit := Finset.add_sum_erase Finset.univ D.weight (Finset.mem_univ p)
    rw [D.weight_sum_one] at hsplit
    have hcard : (Finset.univ.erase p).card = 5 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ p)]
      simp
    have hlow : ∑ _c ∈ Finset.univ.erase p, tau ≤ ∑ c ∈ Finset.univ.erase p, D.weight c :=
      Finset.sum_le_sum fun c _ => hfloor c
    rw [Finset.sum_const, hcard, nsmul_eq_mul] at hlow
    push_cast at hlow
    linarith
  have hdefectNonneg : 0 ≤ 1 - atomShare D p := by
    linarith [atomShare_le_one_ofAnyRank D p]
  -- the hypothesis of the perturbed spike
  have hkey : 2 * (1 - D.weight p) * (1 - atomShare D p)
      < tau * ((1 - D.weight p) - (1 - atomShare D p)) := by
    nlinarith [hcon, hmass, hdefectNonneg, h0]
  obtain ⟨triple, hcard, hposDef⟩ :=
    exists_posDef_triple_of_shareDefect_lt D p h0 (fun d _ => hfloor d) hkey
  exact htie.2 triple hcard hposDef

/-- **THE SHARE CAP OF A `(6,3)` TIE.**  Every share is at most `1 - 5 * tau / 11`.
The same statement, read from the other side.

RETIRED: `Gtz.atomShare_le_one_sub_weightFloor_sixThree_sharp` strictly subsumes
this theorem, because its cap `1 - 5 * tau / 6` is smaller. -/
theorem atomShare_le_one_sub_weightFloor_sixThree (D : WeightedDesign 6 3) (htie : IsTie D)
    {tau : ℝ} (h0 : 0 < tau) (hfloor : ∀ c : Fin 6, tau ≤ D.weight c) (p : Fin 6) :
    atomShare D p ≤ 1 - 5 * tau / 11 := by
  linarith [weightFloor_le_one_sub_atomShare_sixThree D htie h0 hfloor p]

/-! ## 5. The residual of the selector lane, discharged -/

/-- **THE INSIDE RESIDUAL, DISCHARGED.**  `Gtz.InsideShareFloorSixThree` holds with
the linear bound `5 * tau / 11`.  The primitivity, the dominating triple and the
membership of the label go unused.

RETIRED: `Gtz.insideShareFloor_sixThree_fiveSixths` strictly subsumes this
theorem, because it discharges the same residual at the slope `5 / 6`. -/
theorem insideShareFloor_sixThree_linear :
    InsideShareFloorSixThree (fun tau => 5 * tau / 11) := by
  intro D htie _ _ _ _ p _ tau h0 hfloor
  exact weightFloor_le_one_sub_atomShare_sixThree D htie h0 hfloor p

/-- **THE COMPOSED SHARE FLOOR.**  This was the statement the selector lane was
wired to consume, as the composition through
`Gtz.shareFloor_of_insideShareFloor_sixThree`.

The composed route carried a primitivity hypothesis that the conclusion does
not need: the direct proof is `Gtz.weightFloor_le_one_sub_atomShare_sixThree`,
verbatim.  The unused hypothesis is now removed.

RETIRED: `Gtz.weightFloor_le_one_sub_atomShare_sixThree_isTie_sharp` strictly
subsumes this theorem, because its constant `5 * tau / 6` beats `5 * tau / 11`. -/
theorem shareFloor_linear_of_isTie_sixThree (D : WeightedDesign 6 3) (htie : IsTie D)
    {tau : ℝ} (h0 : 0 < tau)
    (hfloor : ∀ c : Fin 6, tau ≤ D.weight c) (p : Fin 6) :
    5 * tau / 11 ≤ 1 - atomShare D p :=
  weightFloor_le_one_sub_atomShare_sixThree D htie h0 hfloor p

/-- **THE LEVERAGE CEILING OF A `(6,3)` TIE.**  The share floor caps every squared
length at `(1 - 5 * tau / 11) / tau`.  So a weight floor bounds the whole design,
and the measured escape to a squared length of `3.36e3` needs a weight of order
`3e-4`. -/
theorem leverage_le_of_isTie_sixThree (D : WeightedDesign 6 3) (htie : IsTie D)
    {tau : ℝ} (h0 : 0 < tau) (hfloor : ∀ c : Fin 6, tau ≤ D.weight c) (p : Fin 6) :
    leverageOf (D.atom p) ≤ (1 - 5 * tau / 11) / tau := by
  have hshare := atomShare_le_one_sub_weightFloor_sixThree D htie h0 hfloor p
  have hshareDef : atomShare D p = D.weight p * leverageOf (D.atom p) := rfl
  rw [hshareDef] at hshare
  rw [le_div_iff₀ h0]
  nlinarith [hfloor p, leverageOf_nonneg (D.atom p), hshare]

/-! ## 6. The floor at the landed `(6,3)` tie -/

/-- **THE SHARE DEFECT OF `Gtz.uniformTieDesign`.**  The apex class has leverage
`5/3` and the rim class has leverage `11/3`, and every weight is `1/6`.  So the
share is `5/18` or `11/18`, and the smallest share defect is `7/18`. -/
theorem shareDefect_uniformTieDesign (p : Fin 6) :
    (7 : ℝ) / 18 ≤ 1 - atomShare uniformTieDesign p := by
  have hlev : leverageOf (uniformTieDesign.atom p) ≤ 11 / 3 := by
    rw [uniformTieDesign_atom]
    rcases eq_or_ne (uniformTieClassOf p) 0 with hclass | hclass
    · rw [hclass, uniformTieParent_leverage_apex]; norm_num
    · exact le_of_eq (uniformTieParent_leverage_rim _ hclass)
  rw [atomShare, uniformTieDesign_weight]
  linarith

/-- **THE FLOOR IS NOT VACUOUS, AND IT IS NOT TIGHT.**  `Gtz.uniformTieDesign` is a
`(6,3)` tie with every weight `1/6`, so the floor reads `5/66`.  The tie clears
that floor by a factor above five. -/
theorem weightFloor_le_shareDefect_uniformTieDesign (p : Fin 6) :
    (5 : ℝ) / 66 ≤ 1 - atomShare uniformTieDesign p ∧
      (5 : ℝ) / 66 < 7 / 18 := by
  refine ⟨?_, by norm_num⟩
  have hfloor := weightFloor_le_one_sub_atomShare_sixThree uniformTieDesign
    uniformTieDesign_isTie (tau := 1 / 6) (by norm_num)
    (fun c => by rw [uniformTieDesign_weight]) p
  linarith

end Gtz
