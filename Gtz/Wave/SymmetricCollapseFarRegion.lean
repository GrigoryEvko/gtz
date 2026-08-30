/-
# The far region of the Klein-symmetric family at light weights

`SymmetricCollapseDetBranch` proved that the family has no tie in the small
tube around the singular point, and `SymmetricCollapseSwap` transported this
to the mirror tube.  This module proves the named Prop
`SymmetricCollapseLocalKill (1/100)`: EVERY member of the family with
`ta, tb <= 1/100` has a strict orbit.

The proof is a finite case tree over the shape.  By the involution we can
assume that the ghosts carry at most half of the `p`-share, `ta ap^2 <= 1/4`.

* Case R1, `bq^2 <= 1/2` (the spikes have almost no `q`-share):
  - if the heavy pair keeps more than half of the `n`-share
    (`4 ta an^2 < 1 + 2ta + 2tb`), the orbit `{w,g,b}` is strict;
  - else, if `ap^2 > 1/2`, the orbit `{w,a,e}` is strict;
  - else one of the corner orbits `{w,b,a}`, `{w,b,e}` is strict: the corner
    minor is positive, and the even part of the corner determinant is a
    positive multilinear interpolation on the box (`scEven_pos_of_edge`).
* Case R2, `bq^2 > 1/2`: if `{b,f,a}`, `{w,g,b}` or `{b,f,w}` is strict we are
  done.  Otherwise the corner-minor chain gives `R <= 0`, so
  `alpha >= -1/10`; if also `alpha <= 1/10` the windows of `k` and `zeta`
  put the member in the small tube.  If `alpha > 1/10`, the orbit `{w,g,a}`
  is strict when `an^2 <= 1/2` and the orbit `{b,a,e}` is strict when
  `an^2 > 1/2`.
-/
import Gtz.Wave.SymmetricCollapseSwap

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3200000

namespace Gtz

/-! ## Scaled certificates -/

/-- **THE CORNER EVEN PART ON THE EDGE.**  When the spikes have almost no
`q`-share and the ghosts carry more than a quarter of the `n`-share, the even
part of the corner determinant is a positive multilinear interpolation. -/
theorem scEven_pos_of_edge {ta tb α k ζ : ℝ} (hta : 0 < ta) (hta' : ta ≤ 1/100)
    (htb : 0 < tb) (htb' : tb ≤ 1/100)
    (hα0 : -2 ≤ α) (hα1 : α ≤ -(3/2)) (hk0 : -1 ≤ k) (hk1 : k ≤ 3 * tb - 1)
    (hζ0 : 1 + 2 * ta + 2 * tb ≤ 4 * ta * (1 + ζ)) (hζ1 : 2 * ta * (1 + ζ) ≤ 1) :
    0 < scEven ta tb α k ζ := by
  have ha0 : 0 ≤ -3 - 2 * α := by linarith
  have ha1 : 0 ≤ 2 * (α + 2) := by linarith
  have hq0 : 0 ≤ tb - (1 + k) / 3 := by linarith
  have hq1 : 0 ≤ (1 + k) / 3 := by linarith
  have hz0 : 0 ≤ 2 * (1 - 2 * ta * (1 + ζ)) := by linarith
  have hz1 : 0 ≤ 4 * ta * (1 + ζ) - (1 + 2 * ta + 2 * tb) := by linarith
  have hw000 : 0 ≤ (-3 - 2 * α) * (tb - (1 + k) / 3) * (2 * (1 - 2 * ta * (1 + ζ))) :=
    mul_nonneg (mul_nonneg ha0 hq0) hz0
  have hw001 : 0 ≤ (-3 - 2 * α) * (tb - (1 + k) / 3) * (4 * ta * (1 + ζ) - (1 + 2 * ta + 2 * tb)) :=
    mul_nonneg (mul_nonneg ha0 hq0) hz1
  have hw010 : 0 ≤ (-3 - 2 * α) * ((1 + k) / 3) * (2 * (1 - 2 * ta * (1 + ζ))) :=
    mul_nonneg (mul_nonneg ha0 hq1) hz0
  have hw011 : 0 ≤ (-3 - 2 * α) * ((1 + k) / 3) * (4 * ta * (1 + ζ) - (1 + 2 * ta + 2 * tb)) :=
    mul_nonneg (mul_nonneg ha0 hq1) hz1
  have hw100 : 0 ≤ (2 * (α + 2)) * (tb - (1 + k) / 3) * (2 * (1 - 2 * ta * (1 + ζ))) :=
    mul_nonneg (mul_nonneg ha1 hq0) hz0
  have hw101 : 0 ≤ (2 * (α + 2)) * (tb - (1 + k) / 3) * (4 * ta * (1 + ζ) - (1 + 2 * ta + 2 * tb)) :=
    mul_nonneg (mul_nonneg ha1 hq0) hz1
  have hw110 : 0 ≤ (2 * (α + 2)) * ((1 + k) / 3) * (2 * (1 - 2 * ta * (1 + ζ))) :=
    mul_nonneg (mul_nonneg ha1 hq1) hz0
  have hw111 : 0 ≤ (2 * (α + 2)) * ((1 + k) / 3) * (4 * ta * (1 + ζ) - (1 + 2 * ta + 2 * tb)) :=
    mul_nonneg (mul_nonneg ha1 hq1) hz1
  -- the eight vertex values are all at least `m = 2 ta tb (1 - 2ta - 2tb)`
  have hm : 0 < 2 * ta * tb * (1 - 2 * ta - 2 * tb) := by
    have : 0 < 1 - 2 * ta - 2 * tb := by linarith
    positivity
  have hV000 : 2 * ta * tb * (1 - 2 * ta - 2 * tb) ≤ tb * (1 - 2 * tb) * (1 + 2 * ta + 2 * tb) := by
    nlinarith [mul_pos hta htb, sq_nonneg ta, sq_nonneg tb]
  have hV001 : 2 * ta * tb * (1 - 2 * ta - 2 * tb) ≤ 2 * (ta + tb) * (1 - 2 * ta) * (1 - 2 * tb) := by
    nlinarith [mul_pos hta htb, sq_nonneg ta, sq_nonneg tb]
  have hV010 : 2 * ta * tb * (1 - 2 * ta - 2 * tb) ≤ 4 * ta * tb * (1 - tb) := by
    nlinarith [mul_pos hta htb]
  have hV011 : 2 * ta * tb * (1 - 2 * ta - 2 * tb) ≤ 2 * ta * (1 - 2 * ta) * (1 - tb) := by
    nlinarith [mul_pos hta htb, sq_nonneg ta]
  have hV100 : 2 * ta * tb * (1 - 2 * ta - 2 * tb)
      ≤ tb * (1 - 2 * ta - 2 * tb) * (1 + 2 * ta + 2 * tb) := by
    nlinarith [mul_pos hta htb, sq_nonneg ta, sq_nonneg tb]
  have hV101 : 2 * ta * tb * (1 - 2 * ta - 2 * tb)
      ≤ 2 * (1 - ta) * (ta + tb) * (1 - 2 * ta - 2 * tb) := by
    nlinarith [mul_pos hta htb, sq_nonneg ta, sq_nonneg tb]
  have hV110 : 2 * ta * tb * (1 - 2 * ta - 2 * tb) ≤ 2 * ta * tb * (1 - 2 * ta - 2 * tb) := le_refl _
  have hV111 : 2 * ta * tb * (1 - 2 * ta - 2 * tb) ≤ 2 * ta * (1 - ta) * (1 - 2 * ta - 2 * tb) := by
    nlinarith [mul_pos hta htb, sq_nonneg ta]
  have hid : scEven ta tb α k ζ * (2 * ta) * tb * (2 * (1/2 - ta - tb))
      = (tb * (1 - 2 * tb) * (1 + 2 * ta + 2 * tb))
          * ((-3 - 2 * α) * (tb - (1 + k) / 3) * (2 * (1 - 2 * ta * (1 + ζ))))
        + (2 * (ta + tb) * (1 - 2 * ta) * (1 - 2 * tb))
          * ((-3 - 2 * α) * (tb - (1 + k) / 3) * (4 * ta * (1 + ζ) - (1 + 2 * ta + 2 * tb)))
        + (4 * ta * tb * (1 - tb))
          * ((-3 - 2 * α) * ((1 + k) / 3) * (2 * (1 - 2 * ta * (1 + ζ))))
        + (2 * ta * (1 - 2 * ta) * (1 - tb))
          * ((-3 - 2 * α) * ((1 + k) / 3) * (4 * ta * (1 + ζ) - (1 + 2 * ta + 2 * tb)))
        + (tb * (1 - 2 * ta - 2 * tb) * (1 + 2 * ta + 2 * tb))
          * ((2 * (α + 2)) * (tb - (1 + k) / 3) * (2 * (1 - 2 * ta * (1 + ζ))))
        + (2 * (1 - ta) * (ta + tb) * (1 - 2 * ta - 2 * tb))
          * ((2 * (α + 2)) * (tb - (1 + k) / 3) * (4 * ta * (1 + ζ) - (1 + 2 * ta + 2 * tb)))
        + (2 * ta * tb * (1 - 2 * ta - 2 * tb))
          * ((2 * (α + 2)) * ((1 + k) / 3) * (2 * (1 - 2 * ta * (1 + ζ))))
        + (2 * ta * (1 - ta) * (1 - 2 * ta - 2 * tb))
          * ((2 * (α + 2)) * ((1 + k) / 3) * (4 * ta * (1 + ζ) - (1 + 2 * ta + 2 * tb))) := by
    unfold scEven
    ring
  -- the weights sum to `tb * (2 tw)`
  have hsum : (-3 - 2 * α) * (tb - (1 + k) / 3) * (2 * (1 - 2 * ta * (1 + ζ)))
      + (-3 - 2 * α) * (tb - (1 + k) / 3) * (4 * ta * (1 + ζ) - (1 + 2 * ta + 2 * tb))
      + (-3 - 2 * α) * ((1 + k) / 3) * (2 * (1 - 2 * ta * (1 + ζ)))
      + (-3 - 2 * α) * ((1 + k) / 3) * (4 * ta * (1 + ζ) - (1 + 2 * ta + 2 * tb))
      + (2 * (α + 2)) * (tb - (1 + k) / 3) * (2 * (1 - 2 * ta * (1 + ζ)))
      + (2 * (α + 2)) * (tb - (1 + k) / 3) * (4 * ta * (1 + ζ) - (1 + 2 * ta + 2 * tb))
      + (2 * (α + 2)) * ((1 + k) / 3) * (2 * (1 - 2 * ta * (1 + ζ)))
      + (2 * (α + 2)) * ((1 + k) / 3) * (4 * ta * (1 + ζ) - (1 + 2 * ta + 2 * tb))
      = tb * (2 * (1/2 - ta - tb)) := by ring
  have hlower : 2 * ta * tb * (1 - 2 * ta - 2 * tb) * (tb * (2 * (1/2 - ta - tb)))
      ≤ scEven ta tb α k ζ * (2 * ta) * tb * (2 * (1/2 - ta - tb)) := by
    rw [hid, ← hsum]
    nlinarith [mul_le_mul_of_nonneg_right hV000 hw000, mul_le_mul_of_nonneg_right hV001 hw001,
      mul_le_mul_of_nonneg_right hV010 hw010, mul_le_mul_of_nonneg_right hV011 hw011,
      mul_le_mul_of_nonneg_right hV100 hw100, mul_le_mul_of_nonneg_right hV101 hw101,
      mul_le_mul_of_nonneg_right hV110 hw110, mul_le_mul_of_nonneg_right hV111 hw111]
  have htw : 0 < tb * (2 * (1/2 - ta - tb)) := by
    have : 0 < 1/2 - ta - tb := by linarith
    positivity
  have hpos : 0 < scEven ta tb α k ζ * (2 * ta) * tb * (2 * (1/2 - ta - tb)) :=
    lt_of_lt_of_le (mul_pos hm htw) hlower
  by_contra hcon
  push Not at hcon
  have : scEven ta tb α k ζ * (2 * ta) * tb * (2 * (1/2 - ta - tb)) ≤ 0 := by
    have h1 : 0 ≤ (2 * ta) * tb * (2 * (1/2 - ta - tb)) := by
      have : 0 < 1/2 - ta - tb := by linarith
      positivity
    calc scEven ta tb α k ζ * (2 * ta) * tb * (2 * (1/2 - ta - tb))
        = scEven ta tb α k ζ * ((2 * ta) * tb * (2 * (1/2 - ta - tb))) := by ring
      _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hcon h1
  linarith

/-- **THE BLOCK RESOLVENT PINS `alpha` FROM BELOW.** -/
theorem alpha_lower_of_scR_nonpos {ta tb α : ℝ} (hta : 0 < ta) (hta' : ta ≤ 1/100)
    (htb : 0 < tb) (htb' : tb ≤ 1/100) (hR : scR ta tb α ≤ 0) : -(1/10) ≤ α := by
  by_contra hcon
  push Not at hcon
  have hval : 0 < scR ta tb (-(1/10)) := by
    unfold scR
    nlinarith [sq_nonneg (ta - 1/100), mul_pos hta htb, sq_nonneg tb]
  have hdiff : scR ta tb α - scR ta tb (-(1/10))
      = (α + 1/10) * ((8 * ta ^ 2 + 2 * ta * tb + 2 * ta) * (α - 1/10)
          + (32 * ta ^ 2 + 16 * ta * tb + tb - 1)) := by
    unfold scR
    ring
  have hneg : (8 * ta ^ 2 + 2 * ta * tb + 2 * ta) * (α - 1/10)
      + (32 * ta ^ 2 + 16 * ta * tb + tb - 1) < 0 := by
    have h1 : (8 * ta ^ 2 + 2 * ta * tb + 2 * ta) * (α - 1/10) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    nlinarith [sq_nonneg ta, mul_pos hta htb]
  have : 0 < scR ta tb α - scR ta tb (-(1/10)) := by
    rw [hdiff]
    exact mul_pos_of_neg_of_neg (by linarith) hneg
  linarith

/-! ## The case tree on the family -/

namespace SymmetricCollapseData

variable (d : SymmetricCollapseData)

/-- The spikes carry at least a quarter of the `p`-share: `bp^2 > 1`. -/
theorem bp_sq_gt_one (htb' : d.tb ≤ 1/100) (hA : d.ta * d.ap ^ 2 ≤ 1/4) : 1 < d.bp ^ 2 := by
  have htb := d.tb_pos
  have hX := d.parseval_p'
  have hmul : d.tb * 1 < d.tb * d.bp ^ 2 := by nlinarith
  exact lt_of_mul_lt_mul_left hmul htb.le

/-- Leaf R1a: `{w,g,b}` is strict. -/
theorem leaf_R1a (hta' : d.ta ≤ 1/100) (htb' : d.tb ≤ 1/100) (hA : d.ta * d.ap ^ 2 ≤ 1/4)
    (hQ : d.bq ^ 2 ≤ 1/2) (hZ : 4 * d.ta * d.an ^ 2 < 1 + 2 * d.ta + 2 * d.tb) :
    d.gapWGB.PosDef := by
  have hta := d.ta_pos
  have htb := d.tb_pos
  have htw : 0 < 1/2 - d.ta - d.tb := d.tw_pos
  have hX := d.parseval_p'
  have hY := d.parseval_q'
  have hZp := d.parseval_n'
  have hbp := d.bp_sq_gt_one htb' hA
  rw [gapWGB_posDef_iff]
  refine ⟨hbp, ?_, ?_⟩
  · -- (B-1)(2U + Q - 1) - BQ = (B-1)(2U-1) - Q, with B - 1 >= 24 and 2U - 1 > 1
    have hB : 24 ≤ d.bp ^ 2 - 1 := by
      have hmul : d.tb * 25 ≤ d.tb * d.bp ^ 2 := by nlinarith
      have := le_of_mul_le_mul_left hmul htb
      linarith
    have hU : 1 < 2 * d.wq ^ 2 - 1 := by
      have hmul : (1/2 - d.ta - d.tb) * 2 < (1/2 - d.ta - d.tb) * (2 * d.wq ^ 2) := by nlinarith
      have := lt_of_mul_lt_mul_left hmul htw.le
      linarith
    have hkey : (d.bp ^ 2 - 1) * (2 * d.wq ^ 2 + d.bq ^ 2 - 1) - d.bp ^ 2 * d.bq ^ 2
        = (d.bp ^ 2 - 1) * (2 * d.wq ^ 2 - 1) - d.bq ^ 2 := by ring
    rw [hkey]
    nlinarith [mul_le_mul hB hU.le (by norm_num) (by linarith)]
  · have hmul : (1/2 - d.ta - d.tb) * 1 < (1/2 - d.ta - d.tb) * (2 * d.wn ^ 2) := by nlinarith
    exact lt_of_mul_lt_mul_left hmul htw.le

/-- Leaf R1b: `{w,a,e}` is strict. -/
theorem leaf_R1b (hta' : d.ta ≤ 1/100) (_htb' : d.tb ≤ 1/100)
    (hQ : d.bq ^ 2 ≤ 1/2) (hZ : 1 + 2 * d.ta + 2 * d.tb ≤ 4 * d.ta * d.an ^ 2)
    (hA' : 1/2 < d.ap ^ 2) : d.gapWAE.PosDef := by
  have hta := d.ta_pos
  have htb := d.tb_pos
  have htw : 0 < 1/2 - d.ta - d.tb := d.tw_pos
  have hY := d.parseval_q'
  have hZp := d.parseval_n'
  rw [gapWAE_posDef_iff]
  refine ⟨by linarith, ?_, ?_⟩
  · have hmul : (1/2 - d.ta - d.tb) * 1 < (1/2 - d.ta - d.tb) * d.wq ^ 2 := by nlinarith
    exact lt_of_mul_lt_mul_left hmul htw.le
  · -- scaled: Z (6ta + 4tb - 4q) > 1 + 2ta + 2tb - 2q with q = tb bq^2 <= tb/2
    have hq : d.tb * d.bq ^ 2 ≤ d.tb / 2 := by nlinarith
    have hZ4 : 0 < 4 * d.ta * d.an ^ 2 := by linarith
    have hkey : (1/2 - d.ta - d.tb) ^ 2 * ((d.wq ^ 2 - 1) * (d.wn ^ 2 + 2 * d.an ^ 2 - 1) - d.wq ^ 2 * d.wn ^ 2)
        = (1/2 - d.ta - d.tb) * ((d.an ^ 2) * (6 * d.ta + 4 * d.tb - 4 * (d.tb * d.bq ^ 2))
            - (1 + 2 * d.ta + 2 * d.tb - 2 * (d.tb * d.bq ^ 2))) / 2 := by
      linear_combination ((2 * d.an ^ 2 - 1) * (1/2 - d.ta - d.tb)) * hY
        + (-(1/2 - d.ta - d.tb)) * hZp
    have hpos : 0 < (d.an ^ 2) * (6 * d.ta + 4 * d.tb - 4 * (d.tb * d.bq ^ 2))
        - (1 + 2 * d.ta + 2 * d.tb - 2 * (d.tb * d.bq ^ 2)) := by
      have h1 : d.an ^ 2 * (6 * d.ta + 2 * d.tb) ≤ d.an ^ 2 * (6 * d.ta + 4 * d.tb - 4 * (d.tb * d.bq ^ 2)) :=
        mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      nlinarith [hZ, h1, mul_nonneg (sq_nonneg d.an) htb.le]
    have hsq : 0 < (1/2 - d.ta - d.tb) ^ 2 := by positivity
    have : 0 < (1/2 - d.ta - d.tb) ^ 2 * ((d.wq ^ 2 - 1) * (d.wn ^ 2 + 2 * d.an ^ 2 - 1) - d.wq ^ 2 * d.wn ^ 2) := by
      rw [hkey]
      positivity
    exact pos_of_mul_pos_right this hsq.le

/-- Leaf R1c: one of the corner orbits is strict. -/
theorem leaf_R1c (hta' : d.ta ≤ 1/100) (htb' : d.tb ≤ 1/100) (hA : d.ta * d.ap ^ 2 ≤ 1/4)
    (hQ : d.bq ^ 2 ≤ 1/2) (hZ : 1 + 2 * d.ta + 2 * d.tb ≤ 4 * d.ta * d.an ^ 2)
    (hA' : d.ap ^ 2 ≤ 1/2) : d.gapWBA.PosDef ∨ d.gapWBE.PosDef := by
  have hta := d.ta_pos
  have htb := d.tb_pos
  have htw : 0 < 1/2 - d.ta - d.tb := d.tw_pos
  have hX := d.parseval_p'
  have hY := d.parseval_q'
  have hZp := d.parseval_n'
  have hbp := d.bp_sq_gt_one htb' hA
  have hfirst : 1 < d.bp ^ 2 + d.ap ^ 2 := by nlinarith [sq_nonneg d.ap]
  -- the corner minor
  have hminor : 0 < (d.bp ^ 2 + d.ap ^ 2 - 1) * (d.bq ^ 2 + d.wq ^ 2 - 1) - d.bp ^ 2 * d.bq ^ 2 := by
    have hkey : d.tb * (1/2 - d.ta - d.tb)
          * ((d.bp ^ 2 + d.ap ^ 2 - 1) * (d.bq ^ 2 + d.wq ^ 2 - 1) - d.bp ^ 2 * d.bq ^ 2)
        = (1/2 - d.ta * d.ap ^ 2 + d.tb * d.ap ^ 2 - d.tb) * (d.ta + d.tb - d.tb * d.bq ^ 2)
          + (d.ap ^ 2 - 1) * (d.tb * d.bq ^ 2) * (1/2 - d.ta - d.tb) := by
      linear_combination ((1/2 - d.ta - d.tb) * d.wq ^ 2 - (1/2 - d.ta - d.tb)) * hX
        + (1/2 - d.ta * d.ap ^ 2 + d.tb * d.ap ^ 2 - d.tb) * hY
    have hq0 : 0 ≤ d.tb * d.bq ^ 2 := by positivity
    have hq1 : d.tb * d.bq ^ 2 ≤ d.tb / 2 := by nlinarith
    have hpos : 0 < (1/2 - d.ta * d.ap ^ 2 + d.tb * d.ap ^ 2 - d.tb) * (d.ta + d.tb - d.tb * d.bq ^ 2)
        + (d.ap ^ 2 - 1) * (d.tb * d.bq ^ 2) * (1/2 - d.ta - d.tb) := by
      have hap0 : 0 ≤ d.ap ^ 2 := sq_nonneg _
      nlinarith [mul_nonneg hap0 hq0, mul_nonneg hap0 htb.le, mul_pos hta htb, mul_nonneg hq0 hta.le,
        mul_nonneg hq0 htb.le, mul_nonneg (mul_nonneg hap0 hq0) hta.le,
        mul_nonneg (mul_nonneg hap0 hq0) htb.le, mul_nonneg (mul_nonneg hap0 htb.le) hta.le]
    have hf : 0 < d.tb * (1/2 - d.ta - d.tb) := by positivity
    rw [← hkey] at hpos
    exact pos_of_mul_pos_right hpos hf.le
  -- the even part of the corner determinant
  have heven : 0 < scEven d.ta d.tb d.devA d.devK d.devZ := by
    apply scEven_pos_of_edge hta hta' htb htb'
    · unfold devA; nlinarith [sq_nonneg d.ap]
    · unfold devA; linarith
    · unfold devK; nlinarith [sq_nonneg d.bq]
    · unfold devK; nlinarith
    · unfold devZ; linarith
    · unfold devZ; nlinarith [hZp, sq_nonneg d.wn, mul_nonneg htw.le (sq_nonneg d.wn)]
  have hsum : 0 < d.detWBA + d.detWBE := by
    have hA := d.bridge_detWBA
    have hB := d.bridge_detWBE
    have hf : 0 < 4 * d.tb * (1/2 - d.ta - d.tb) := by positivity
    have : 0 < 4 * d.tb * (1/2 - d.ta - d.tb) * (d.detWBA + d.detWBE) := by
      nlinarith [hA, hB, heven]
    exact pos_of_mul_pos_right this hf.le
  rcases lt_or_ge 0 d.detWBA with h | h
  · exact Or.inl (d.gapWBA_posDef_iff.mpr ⟨hfirst, hminor, h⟩)
  · exact Or.inr (d.gapWBE_posDef_iff.mpr ⟨hfirst, hminor, by linarith⟩)

/-- In case R2 the three block failures transport to the scaled chart, and the
ghost normal leverage stays small. -/
theorem blocks_fail_scaled_of_light (hta' : d.ta ≤ 1/100) (htb' : d.tb ≤ 1/100)
    (hA : d.ta * d.ap ^ 2 ≤ 1/4) (hQ : 1/2 < d.bq ^ 2)
    (h1 : ¬ d.gapWGB.PosDef) (h3 : ¬ d.gapBFW.PosDef) (h4 : ¬ d.gapBFA.PosDef) :
    scN1 d.ta d.tb d.devA d.devK ≤ 0 ∧ scN3 d.ta d.tb d.devK d.devZ ≤ 0
      ∧ scN4 d.ta d.tb d.devA d.devZ ≤ 0 := by
  have hta := d.ta_pos
  have htb := d.tb_pos
  have htw : 0 < 1/2 - d.ta - d.tb := d.tw_pos
  have hX := d.parseval_p'
  have hY := d.parseval_q'
  have hZp := d.parseval_n'
  have hbp := d.bp_sq_gt_one htb' hA
  have hbq : 1 < 2 * d.bq ^ 2 := by linarith
  have hap : 0 ≤ d.ap ^ 2 := sq_nonneg _
  have hwq : 0 ≤ d.wq ^ 2 := sq_nonneg _
  have hm4 : (2 * d.bp ^ 2 + d.ap ^ 2 - 1) * (d.an ^ 2 - 1) - d.ap ^ 2 * d.an ^ 2 ≤ 0 := by
    by_contra hpos
    push Not at hpos
    exact h4 (d.gapBFA_posDef_iff.mpr ⟨by linarith, hbq, hpos⟩)
  have hN4 : scN4 d.ta d.tb d.devA d.devZ ≤ 0 := by
    rw [← d.bridge_bfa]
    exact mul_nonpos_of_nonneg_of_nonpos htb.le hm4
  have hwn : 1 < 2 * d.wn ^ 2 := by
    have hZ : 4 * d.ta * d.an ^ 2 < 1 + 2 * d.ta + 2 * d.tb := by
      have h4' : (d.an ^ 2 - 1) * (1 - d.tb - 2 * d.ta * d.ap ^ 2) ≤ d.ap ^ 2 * d.tb := by
        unfold scN4 devA devZ at hN4
        nlinarith [hN4]
      rcases le_or_gt (d.an ^ 2) 1 with hle | hlt
      · nlinarith
      · have hden : 1/2 - d.tb ≤ 1 - d.tb - 2 * d.ta * d.ap ^ 2 := by linarith
        have hstep := mul_le_mul_of_nonneg_left hden (by linarith : (0:ℝ) ≤ d.an ^ 2 - 1)
        have hAtb : 4 * d.ta * (d.ap ^ 2 * d.tb) ≤ d.tb := by nlinarith
        by_contra hcon
        push Not at hcon
        have hbig : (1 + 2 * d.ta + 2 * d.tb) * (1/2 - d.tb) ≤ 4 * d.ta * d.an ^ 2 * (1/2 - d.tb) :=
          mul_le_mul_of_nonneg_right hcon (by linarith)
        nlinarith [mul_le_mul_of_nonneg_left (hstep.trans h4') (by linarith : (0:ℝ) ≤ 4 * d.ta)]
    have hmul : (1/2 - d.ta - d.tb) * 1 < (1/2 - d.ta - d.tb) * (2 * d.wn ^ 2) := by nlinarith
    exact lt_of_mul_lt_mul_left hmul htw.le
  have hm1 : (d.bp ^ 2 - 1) * (2 * d.wq ^ 2 + d.bq ^ 2 - 1) - d.bp ^ 2 * d.bq ^ 2 ≤ 0 := by
    by_contra hpos
    push Not at hpos
    exact h1 (d.gapWGB_posDef_iff.mpr ⟨hbp, hpos, hwn⟩)
  have hm3 : (2 * d.bq ^ 2 + d.wq ^ 2 - 1) * (d.wn ^ 2 - 1) - d.wq ^ 2 * d.wn ^ 2 ≤ 0 := by
    by_contra hpos
    push Not at hpos
    exact h3 (d.gapBFW_posDef_iff.mpr ⟨by linarith, by linarith, hpos⟩)
  refine ⟨?_, ?_, hN4⟩
  · rw [← d.bridge_wgb]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hm1
  · have hle : (1/2 - d.ta - d.tb) * scN3 d.ta d.tb d.devK d.devZ ≤ 0 := by
      rw [← d.bridge_bfw]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hm3
    by_contra hcon
    push Not at hcon
    nlinarith [mul_pos htw hcon]

/-- Leaf R2, low ghost normal leverage: `{w,g,a}` is strict. -/
theorem leaf_R2_WGA (hta' : d.ta ≤ 1/100) (htb' : d.tb ≤ 1/100)
    (hA21 : 21/10 ≤ d.ap ^ 2) (hZ : d.an ^ 2 ≤ 1/2) (hQ : 1/2 < d.bq ^ 2)
    (hN3 : scN3 d.ta d.tb d.devK d.devZ ≤ 0) : d.gapWGA.PosDef := by
  have hta := d.ta_pos
  have htb := d.tb_pos
  have htw : 0 < 1/2 - d.ta - d.tb := d.tw_pos
  have hY := d.parseval_q'
  have hZp := d.parseval_n'
  have hZ0 : 0 ≤ d.an ^ 2 := sq_nonneg _
  -- from the failed `{b,f,w}` with low normal leverage: `q (2ta + 6tb) <= tb (1 + ta + 2tb)`
  have hq : (d.tb * d.bq ^ 2) * (2 * d.ta + 6 * d.tb) ≤ d.tb * (1 + d.ta + 2 * d.tb) := by
    unfold scN3 devK devZ at hN3
    have hpos : 0 ≤ 2 * (d.tb * d.bq ^ 2) - d.tb := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hZ hpos, mul_nonneg hta.le hpos]
  rw [gapWGA_posDef_iff]
  refine ⟨by linarith, ?_, ?_⟩
  · have h2q : 2 * (d.tb * d.bq ^ 2) < 1/2 + d.ta + d.tb := by
      by_contra hcon
      push Not at hcon
      nlinarith [mul_le_mul_of_nonneg_right hcon (by linarith : (0:ℝ) ≤ 2 * d.ta + 6 * d.tb),
        mul_pos hta htb, sq_nonneg d.tb]
    have hmul : (1/2 - d.ta - d.tb) * 1 < (1/2 - d.ta - d.tb) * (2 * d.wq ^ 2) := by nlinarith
    exact lt_of_mul_lt_mul_left hmul htw.le
  · have hkey : 2 * (1/2 - d.ta - d.tb) * ((d.ap ^ 2 - 1) * (2 * d.wn ^ 2 + d.an ^ 2 - 1) - d.ap ^ 2 * d.an ^ 2)
        = d.ap ^ 2 * (1 + 2 * d.ta + 2 * d.tb - 4 * d.an ^ 2 * d.ta)
          + d.an ^ 2 * (6 * d.ta + 2 * d.tb - 1) - (1 + 2 * d.ta + 2 * d.tb) := by
      linear_combination (4 * (d.ap ^ 2 - 1)) * hZp
    have hpos : 0 < d.ap ^ 2 * (1 + 2 * d.ta + 2 * d.tb - 4 * d.an ^ 2 * d.ta)
        + d.an ^ 2 * (6 * d.ta + 2 * d.tb - 1) - (1 + 2 * d.ta + 2 * d.tb) := by
      have hc : 0 ≤ 1 + 2 * d.ta + 2 * d.tb - 4 * d.an ^ 2 * d.ta := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right hA21 hc, mul_le_mul_of_nonneg_left hZ (by linarith : (0:ℝ) ≤ 1 - 6 * d.ta - 2 * d.tb)]
    have h2 : 0 < 2 * (1/2 - d.ta - d.tb) := by linarith
    rw [← hkey] at hpos
    exact pos_of_mul_pos_right hpos h2.le

/-- Leaf R2, high ghost normal leverage: `{b,a,e}` is strict. -/
theorem leaf_R2_BAE (hta' : d.ta ≤ 1/100) (htb' : d.tb ≤ 1/100)
    (hA : d.ta * d.ap ^ 2 ≤ 1/4) (hA21 : 21/10 ≤ d.ap ^ 2) (hZ : 1/2 < d.an ^ 2)
    (hN1 : scN1 d.ta d.tb d.devA d.devK ≤ 0) : d.gapBAE.PosDef := by
  have hta := d.ta_pos
  have htb := d.tb_pos
  have hX := d.parseval_p'
  have hbp := d.bp_sq_gt_one htb' hA
  rw [gapBAE_posDef_iff]
  refine ⟨by nlinarith [sq_nonneg d.ap], ?_, by linarith⟩
  have hkey : 2 * d.tb * ((d.bp ^ 2 + 2 * d.ap ^ 2 - 1) * (d.bq ^ 2 - 1) - d.bp ^ 2 * d.bq ^ 2)
      = 4 * d.ap ^ 2 * (d.tb * d.bq ^ 2) + 2 * d.ap ^ 2 * d.ta - 4 * d.ap ^ 2 * d.tb
        - 2 * (d.tb * d.bq ^ 2) + 2 * d.tb - 1 := by
    linear_combination (-2 : ℝ) * hX
  -- the certificate: `(4A - 2)(-c1 + r1) > 6 (-c1)(1 - 2tb - 2 A ta + 4 A tb)` for `A >= 21/10`
  have hα : 1/10 ≤ d.ap ^ 2 - 2 := by linarith
  have hαta : d.ta * (d.ap ^ 2 - 2) ≤ 1/4 := by nlinarith
  have hC1 : 0 < scMinusC1 d.ta d.tb (d.ap ^ 2 - 2) := by
    unfold scMinusC1
    nlinarith
  have hk : scMinusC1 d.ta d.tb (d.ap ^ 2 - 2) * (6 * d.tb * d.bq ^ 2 - 1)
      ≥ scR1 d.ta d.tb (d.ap ^ 2 - 2) := by
    have := neg_scN1_eq d.ta d.tb (d.ap ^ 2 - 2) (6 * d.tb * d.bq ^ 2 - 1)
    unfold devA devK at hN1
    linarith
  have hcert : 6 * scMinusC1 d.ta d.tb (d.ap ^ 2 - 2) * (1 - 2 * d.tb - 2 * d.ap ^ 2 * d.ta + 4 * d.ap ^ 2 * d.tb)
      < (4 * d.ap ^ 2 - 2) * (scMinusC1 d.ta d.tb (d.ap ^ 2 - 2) + scR1 d.ta d.tb (d.ap ^ 2 - 2)) := by
    unfold scMinusC1 scR1
    have h1 : (d.ap ^ 2 - 2) * (d.ta * (d.ap ^ 2 - 2)) ≤ (d.ap ^ 2 - 2) * (1/4) :=
      mul_le_mul_of_nonneg_left hαta (by linarith)
    have h2 : d.ta * ((d.ap ^ 2 - 2) * (d.ta * (d.ap ^ 2 - 2))) ≤ d.ta * ((d.ap ^ 2 - 2) * (1/4)) :=
      mul_le_mul_of_nonneg_left h1 hta.le
    have h3 : d.tb * ((d.ap ^ 2 - 2) * (d.ta * (d.ap ^ 2 - 2))) ≤ d.tb * ((d.ap ^ 2 - 2) * (1/4)) :=
      mul_le_mul_of_nonneg_left h1 htb.le
    nlinarith [mul_pos hta htb, mul_nonneg hta.le (by linarith : (0:ℝ) ≤ d.ap ^ 2 - 2),
      mul_nonneg htb.le (by linarith : (0:ℝ) ≤ d.ap ^ 2 - 2), sq_nonneg d.tb, sq_nonneg d.ta,
      mul_nonneg (mul_nonneg hta.le htb.le) (by linarith : (0:ℝ) ≤ d.ap ^ 2 - 2),
      mul_nonneg (mul_nonneg htb.le htb.le) (by linarith : (0:ℝ) ≤ d.ap ^ 2 - 2)]
  have hpos : 0 < 4 * d.ap ^ 2 * (d.tb * d.bq ^ 2) + 2 * d.ap ^ 2 * d.ta - 4 * d.ap ^ 2 * d.tb
      - 2 * (d.tb * d.bq ^ 2) + 2 * d.tb - 1 := by
    have hmain : 6 * scMinusC1 d.ta d.tb (d.ap ^ 2 - 2) * (1 - 2 * d.tb - 2 * d.ap ^ 2 * d.ta + 4 * d.ap ^ 2 * d.tb)
        < scMinusC1 d.ta d.tb (d.ap ^ 2 - 2) * ((4 * d.ap ^ 2 - 2) * (6 * d.tb * d.bq ^ 2)) := by
      have h4A : 0 ≤ 4 * d.ap ^ 2 - 2 := by linarith
      nlinarith [mul_le_mul_of_nonneg_left hk h4A]
    have hdiv : 6 * (1 - 2 * d.tb - 2 * d.ap ^ 2 * d.ta + 4 * d.ap ^ 2 * d.tb)
        < (4 * d.ap ^ 2 - 2) * (6 * d.tb * d.bq ^ 2) := by
      by_contra hcon
      push Not at hcon
      nlinarith [mul_le_mul_of_nonneg_left hcon hC1.le]
    nlinarith
  have h2tb : 0 < 2 * d.tb := by linarith
  rw [← hkey] at hpos
  exact pos_of_mul_pos_right hpos h2tb.le

/-- Case R2: the spikes carry `q`-share. -/
theorem orbitStrict_R2 (hta' : d.ta ≤ 1/100) (htb' : d.tb ≤ 1/100)
    (hA : d.ta * d.ap ^ 2 ≤ 1/4) (hQ : 1/2 < d.bq ^ 2) : d.OrbitStrict := by
  by_contra hcon
  have hall := hcon
  unfold OrbitStrict at hall
  push Not at hall
  obtain ⟨h1, h2, h3, h4, -, -, -, h8⟩ := hall
  have hta := d.ta_pos
  have htb := d.tb_pos
  obtain ⟨hN1, hN3, hN4⟩ := d.blocks_fail_scaled_of_light hta' htb' hA hQ h1 h3 h4
  have hαA : d.devA = d.ap ^ 2 - 2 := rfl
  have hkdef : d.devK = 6 * d.tb * d.bq ^ 2 - 1 := rfl
  have hζdef : d.devZ = d.an ^ 2 - 1 := rfl
  -- the chain: `P >= 0`, `R <= 0`
  have hC1 : 0 < scMinusC1 d.ta d.tb d.devA := by
    unfold scMinusC1 devA
    nlinarith
  have hC3 : 0 < scMinusC3 d.ta d.tb d.devK := by
    unfold scMinusC3 devK
    nlinarith [mul_pos hta htb, mul_pos hta (by linarith : (0:ℝ) < 2 * d.bq ^ 2 - 1)]
  have hC4 : 0 < scC4 d.ta d.tb d.devA := by
    unfold scC4 devA
    nlinarith
  have hPk : 0 < scMinusPk d.ta d.tb d.devA := by
    have hfac : scMinusPk d.ta d.tb d.devA = d.tb * (1 - 16 * d.ta / 3 - d.tb - 8 * d.ta * d.devA / 3) := by
      unfold scMinusPk
      ring
    rw [hfac]
    exact mul_pos htb (by unfold devA; nlinarith)
  have hP : 0 ≤ scP d.ta d.tb d.devA d.devK := by
    rw [scP_eq d.ta d.tb d.devA d.devK d.devZ]
    exact add_nonneg (mul_nonneg hC3.le (by linarith)) (mul_nonneg hC4.le (by linarith))
  have hR : scR d.ta d.tb d.devA ≤ 0 := by
    have hpos : 0 ≤ -(4/3 : ℝ) * d.ta * d.tb * scR d.ta d.tb d.devA := by
      rw [scR_eq d.ta d.tb d.devA d.devK]
      exact add_nonneg (mul_nonneg hPk.le (by linarith)) (mul_nonneg hC1.le hP)
    by_contra hc
    push Not at hc
    nlinarith [mul_pos (mul_pos hta htb) hc]
  have hαlo : -(1/10) ≤ d.devA := alpha_lower_of_scR_nonpos hta hta' htb htb' hR
  rcases le_or_gt d.devA (1/10) with hαhi | hαhi
  · -- the small tube
    have hk1 : scMinusC1 d.ta d.tb d.devA * d.devK ≥ scR1 d.ta d.tb d.devA := by
      have := neg_scN1_eq d.ta d.tb d.devA d.devK
      linarith
    have hklo : -(1/10) ≤ d.devK := by
      by_contra hc
      push Not at hc
      have h1' : scMinusC1 d.ta d.tb d.devA * d.devK < scMinusC1 d.ta d.tb d.devA * (-(1/10)) :=
        mul_lt_mul_of_pos_left hc hC1
      have hR1 : 0 ≤ scR1 d.ta d.tb d.devA + scMinusC1 d.ta d.tb d.devA / 10 := by
        unfold scR1 scMinusC1
        nlinarith [mul_pos hta htb, sq_nonneg d.ta, sq_nonneg d.tb]
      linarith
    have hkhi : d.devK ≤ 1/10 := by
      -- `P = -scMinusPk * k + p0`
      have hPform : scP d.ta d.tb d.devA d.devK
          = -scMinusPk d.ta d.tb d.devA * d.devK
            + d.tb * (2 * d.tb + 4 * d.ta / 3 + 2 * d.ta * d.devA / 3 - 12 * d.ta * d.tb
                - 2 * d.tb ^ 2 - 6 * d.ta * d.tb * d.devA) := by
        unfold scP scMinusPk
        ring
      by_contra hc
      push Not at hc
      have hp0 : d.tb * (2 * d.tb + 4 * d.ta / 3 + 2 * d.ta * d.devA / 3 - 12 * d.ta * d.tb
          - 2 * d.tb ^ 2 - 6 * d.ta * d.tb * d.devA) < scMinusPk d.ta d.tb d.devA / 10 := by
        unfold scMinusPk
        nlinarith [mul_pos hta htb, sq_nonneg d.tb, mul_pos (mul_pos hta htb) htb]
      have h1' : scMinusPk d.ta d.tb d.devA * (1/10) < scMinusPk d.ta d.tb d.devA * d.devK :=
        mul_lt_mul_of_pos_left hc hPk
      linarith
    have hζhi : d.devZ ≤ 1/10 := by
      have h4' : scC4 d.ta d.tb d.devA * d.devZ + scR4 d.ta d.tb d.devA ≤ 0 := by
        have := neg_scN4_eq d.ta d.tb d.devA d.devZ
        linarith
      by_contra hc
      push Not at hc
      have h1' : scC4 d.ta d.tb d.devA * (1/10) < scC4 d.ta d.tb d.devA * d.devZ :=
        mul_lt_mul_of_pos_left hc hC4
      have hR4 : 0 ≤ scC4 d.ta d.tb d.devA / 10 + scR4 d.ta d.tb d.devA := by
        unfold scC4 scR4
        nlinarith [mul_pos hta htb]
      linarith
    have hk2tb : 2 * d.tb ≤ d.devK := by
      have hgap : 2 * d.tb * scMinusC1 d.ta d.tb d.devA ≤ scR1 d.ta d.tb d.devA := by
        unfold scMinusC1 scR1
        nlinarith [mul_pos hta htb, mul_nonneg (mul_nonneg hta.le htb.le) (by linarith : (0:ℝ) ≤ 2 - d.devA),
          mul_nonneg hta.le (by linarith : (0:ℝ) ≤ 2 - d.devA), sq_nonneg d.ta, sq_nonneg d.tb,
          mul_nonneg (mul_nonneg hta.le hta.le) (by linarith : (0:ℝ) ≤ 2 - d.devA)]
      by_contra hc
      push Not at hc
      have h1' : scMinusC1 d.ta d.tb d.devA * d.devK < scMinusC1 d.ta d.tb d.devA * (2 * d.tb) :=
        mul_lt_mul_of_pos_left hc hC1
      linarith
    have hζlo : -(1/10) ≤ d.devZ := by
      have h3' : scN3 d.ta d.tb d.devK d.devZ
          = -scMinusC3 d.ta d.tb d.devK * d.devZ + d.tb * (d.devK - 2 * d.tb) := by
        unfold scN3 scMinusC3
        ring
      have hr3 : 0 ≤ d.tb * (d.devK - 2 * d.tb) := mul_nonneg htb.le (by linarith)
      by_contra hc
      push Not at hc
      have h1' : scMinusC3 d.ta d.tb d.devK * d.devZ < scMinusC3 d.ta d.tb d.devK * (-(1/10)) :=
        mul_lt_mul_of_pos_left hc hC3
      nlinarith [h3', hN3, hr3, hC3]
    have htube : d.InTubeSmall :=
      ⟨hta', htb', abs_le.mpr ⟨hαlo, hαhi⟩, abs_le.mpr ⟨hklo, hkhi⟩, abs_le.mpr ⟨hζlo, hζhi⟩⟩
    exact hcon (d.orbitStrict_of_inTubeSmall htube)
  · -- the ghost is heavy in `p`: `A > 21/10`
    have hA21 : 21/10 ≤ d.ap ^ 2 := by
      unfold devA at hαhi
      linarith
    rcases le_or_gt (d.an ^ 2) (1/2) with hZ | hZ
    · exact h2 (d.leaf_R2_WGA hta' htb' hA21 hZ hQ hN3)
    · exact h8 (d.leaf_R2_BAE hta' htb' hA hA21 hZ hN1)

/-- Every light member whose ghosts carry at most half of the `p`-share has a strict orbit. -/
theorem orbitStrict_of_light_aux (hta' : d.ta ≤ 1/100) (htb' : d.tb ≤ 1/100)
    (hA : d.ta * d.ap ^ 2 ≤ 1/4) : d.OrbitStrict := by
  rcases le_or_gt (d.bq ^ 2) (1/2) with hQ | hQ
  · rcases lt_or_ge (4 * d.ta * d.an ^ 2) (1 + 2 * d.ta + 2 * d.tb) with hZ | hZ
    · exact Or.inl (d.leaf_R1a hta' htb' hA hQ hZ)
    · rcases lt_or_ge (1/2) (d.ap ^ 2) with hA' | hA'
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (d.leaf_R1b hta' htb' hQ hZ hA')))))))
      · rcases d.leaf_R1c hta' htb' hA hQ hZ hA' with h | h
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact d.orbitStrict_R2 hta' htb' hA hQ

/-- **THE FAMILY IS TIE-FREE AT LIGHT WEIGHTS.**  Every member with
`ta, tb <= 1/100` has a strict orbit. -/
theorem orbitStrict_of_light (hta' : d.ta ≤ 1/100) (htb' : d.tb ≤ 1/100) : d.OrbitStrict := by
  rcases le_or_gt (d.ta * d.ap ^ 2) (1/4) with hA | hA
  · exact d.orbitStrict_of_light_aux hta' htb' hA
  · have hswap : d.swap.OrbitStrict := by
      apply d.swap.orbitStrict_of_light_aux htb' hta'
      show d.tb * d.bp ^ 2 ≤ 1/4
      have := d.parseval_p'
      linarith
    exact (d.orbitStrict_swap_iff).mp hswap

theorem not_isTie_of_light (hta' : d.ta ≤ 1/100) (htb' : d.tb ≤ 1/100) : ¬ IsTie d.design :=
  d.not_isTie_of_orbitStrict (d.orbitStrict_of_light hta' htb')

end SymmetricCollapseData

/-- **THE LOCAL KILL OF THE SYMMETRIC FAMILY IS A THEOREM.** -/
theorem symmetricCollapseLocalKill_holds : SymmetricCollapseLocalKill (1/100) :=
  fun d hta htb => d.orbitStrict_of_light hta htb

end Gtz
