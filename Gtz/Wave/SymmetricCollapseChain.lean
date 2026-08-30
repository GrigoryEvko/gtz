/-
# The corner-minor chain at the singular point

The fourth-order law (ledger entry eighty-nine) says that the Klein-symmetric
family has no tie near the singular point.  This module lands the first exact
half of that statement.  In the scaled chart

```
  alpha = ap^2 - 2,   k = 6 tb bq^2 - 1,   zeta = an^2 - 1,
```

the three block orbits `{w,g,b}`, `{b,f,w}`, `{b,f,a}` and the corner
`(p,q)` minor of `{w,b,a}` become four polynomials `scN1, scN3, scN4, scN5`
(the family's Parseval equations make them polynomial).  The chain

```
  scP   = (-c3) (-scN4) + c4 (-scN3)              (zeta eliminated)
  -(4/3) ta tb scR = (-pk) (-scN1) + (-c1) scP    (k eliminated)
  tb scGt = (-pk) (6 scN5) + ck scP               (k eliminated again)
  (-a1) scGt + g1 scR = scW + scC2 alpha^2        (alpha eliminated)
```

ends in the exact certificate

```
  scW = 8 tb (2ta + tb) (1 - tb) (32 ta^2 + 8 ta tb - 10 ta + tb^2 - 2 tb + 1),
```

which is positive, while every left side is nonpositive when the four
quantities fail.  So the four cannot fail together in the tube
`ta, tb <= 1/40`, `|alpha|, |k|, |zeta| <= 1/4`.  The measured enemy sits at
`alpha = -8 ta - 2 tb + ...`, where the three block bounds force
`alpha >= -8ta - 2tb + 32ta^2 + 16 ta tb` and the corner minor forces
`alpha <= -8ta - 2tb + 32ta^2 - 8tb^2`.  The gap `8 tb (2ta + tb)` is `scW`.

For the design this means: in the tube, when the three block orbits fail, the
corner minor is strictly positive, so the corner orbits `{w,b,a}` and
`{w,b,e}` can fail only through their determinants.  That determinant branch
is the named residual `SymmetricCollapseDetResidual`; with it, the tube is
tie-free (`orbitStrict_of_inTube_of_detResidual`).
-/
import Gtz.Wave.SymmetricCollapseFamily

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

/-! ## The scaled chain polynomials -/

/-- The scaled `{w,g,b}` block minor (`4 tb tw` times the `(p,q)` minor). -/
noncomputable def scN1 (ta tb α k : ℝ) : ℝ :=
  4*k*ta*α/3 + 10*k*ta/3 + 2*k*tb - k - 4*ta^2*α - 8*ta^2 - 4*ta*tb*α - 12*ta*tb
    - 2*ta*α/3 + 4*ta/3 - 4*tb^2 + 2*tb

/-- The scaled `{b,f,w}` block minor (`2 tb tw` times the `(q,n)` minor). -/
noncomputable def scN3 (ta tb k ζ : ℝ) : ℝ :=
  -2*k*ta*ζ/3 + k*tb + 2*ta*tb*ζ - 2*ta*ζ/3 - 2*tb^2

/-- The scaled `{b,f,a}` block minor (`tb` times the `(p,n)` minor). -/
noncomputable def scN4 (ta tb α ζ : ℝ) : ℝ :=
  -2*ta*α*ζ - 4*ta*ζ - tb*α - tb*ζ - 2*tb + ζ

/-- The scaled corner `(p,q)` minor of `{w,b,a}` (`2 tb tw` times the minor). -/
noncomputable def scN5 (ta tb α k : ℝ) : ℝ :=
  k*ta/3 - 2*k*tb*α/3 - 2*k*tb/3 + k*α/6 - 2*ta^2*α - 4*ta^2 - 2*ta*tb + 4*ta/3
    + 2*tb^2*α + 2*tb^2 - 2*tb*α/3 + tb/3 + α/6

/-- The `zeta`-eliminated combination of `scN3` and `scN4`. -/
noncomputable def scP (ta tb α k : ℝ) : ℝ :=
  8*k*ta*tb*α/3 + 16*k*ta*tb/3 + k*tb^2 - k*tb - 6*ta*tb^2*α - 12*ta*tb^2
    + 2*ta*tb*α/3 + 4*ta*tb/3 - 2*tb^3 + 2*tb^2

/-- The `k`-eliminated resolvent of the three block minors. -/
noncomputable def scR (ta tb α : ℝ) : ℝ :=
  8*ta^2*α^2 + 32*ta^2*α + 32*ta^2 + 2*ta*tb*α^2 + 16*ta*tb*α + 24*ta*tb
    + 2*ta*α^2 - 8*ta + 2*tb^2 + tb*α - 2*tb - α

/-- The `k`-eliminated corner minor, divided by `tb`. -/
noncomputable def scGt (ta tb α : ℝ) : ℝ :=
  32*ta^3*α^2 + 128*ta^3*α + 128*ta^3 + 32*ta^2*tb*α + 64*ta^2*tb - 32*ta^2*α
    - 64*ta^2 - 8*ta*tb^2*α^2 - 24*ta*tb^2*α - 8*ta*tb^2 + 2*ta*tb*α^2 - 4*ta*tb*α
    - 32*ta*tb - 2*ta*α^2 - 4*ta*α + 8*ta - 4*tb^3*α - 4*tb^3 + 6*tb^2*α + 2*tb^2
    - 3*tb*α + 2*tb + α

/-- Minus the `k`-coefficient of `scN1`. -/
noncomputable def scMinusC1 (ta tb α : ℝ) : ℝ := -4*ta*α/3 - 10*ta/3 - 2*tb + 1

/-- Minus the `zeta`-coefficient of `scN3`. -/
noncomputable def scMinusC3 (ta tb k : ℝ) : ℝ := 2*k*ta/3 - 2*ta*tb + 2*ta/3

/-- The `zeta`-coefficient of `scN4`. -/
noncomputable def scC4 (ta tb α : ℝ) : ℝ := -2*ta*α - 4*ta - tb + 1

/-- Minus the `k`-coefficient of `scP`. -/
noncomputable def scMinusPk (ta tb α : ℝ) : ℝ := -8*ta*tb*α/3 - 16*ta*tb/3 - tb^2 + tb

/-- The `k`-coefficient of `6 scN5`. -/
noncomputable def scCk (ta tb α : ℝ) : ℝ := 2*ta - 4*tb*α - 4*tb + α

/-- Minus the `alpha`-coefficient of `scR`. -/
noncomputable def scMinusA1 (ta tb : ℝ) : ℝ := -32*ta^2 - 16*ta*tb - tb + 1

/-- The `alpha`-coefficient of `scGt`. -/
noncomputable def scG1 (ta tb : ℝ) : ℝ :=
  128*ta^3 + 32*ta^2*tb - 32*ta^2 - 24*ta*tb^2 - 4*ta*tb - 4*ta - 4*tb^3 + 6*tb^2 - 3*tb + 1

/-- The certificate: the constant term of `(-a1) scGt + g1 scR`. -/
noncomputable def scW (ta tb : ℝ) : ℝ :=
  8*tb*(2*ta + tb)*(1 - tb)*(32*ta^2 + 8*ta*tb - 10*ta + tb^2 - 2*tb + 1)

/-- The `alpha^2`-coefficient of `(-a1) scGt + g1 scR`. -/
noncomputable def scC2 (ta tb : ℝ) : ℝ :=
  -(4*ta*tb*(2*ta + tb)*(1 - tb)*(16*ta - 2*tb + 1))

/-! ## The four exact identities -/

theorem scP_eq (ta tb α k ζ : ℝ) :
    scP ta tb α k = scMinusC3 ta tb k * (-scN4 ta tb α ζ) + scC4 ta tb α * (-scN3 ta tb k ζ) := by
  unfold scP scMinusC3 scN4 scC4 scN3
  ring

theorem scR_eq (ta tb α k : ℝ) :
    -(4/3 : ℝ) * ta * tb * scR ta tb α
      = scMinusPk ta tb α * (-scN1 ta tb α k) + scMinusC1 ta tb α * scP ta tb α k := by
  unfold scR scMinusPk scN1 scMinusC1 scP
  ring

theorem scGt_eq (ta tb α k : ℝ) :
    tb * scGt ta tb α = scMinusPk ta tb α * (6 * scN5 ta tb α k) + scCk ta tb α * scP ta tb α k := by
  unfold scGt scMinusPk scN5 scCk scP
  ring

theorem scW_eq (ta tb α : ℝ) :
    scMinusA1 ta tb * scGt ta tb α + scG1 ta tb * scR ta tb α = scW ta tb + scC2 ta tb * α ^ 2 := by
  unfold scMinusA1 scGt scG1 scR scW scC2
  ring

/-! ## The chain is empty in the tube -/

/-- **THE CORNER-MINOR CHAIN IS EMPTY.**  In the tube, the three scaled block
minors and the scaled corner minor cannot all be nonpositive. -/
theorem scChain_empty {ta tb α k ζ : ℝ}
    (hta : 0 < ta) (hta' : ta ≤ 1/40) (htb : 0 < tb) (htb' : tb ≤ 1/40)
    (hα : |α| ≤ 1/4) (hk : |k| ≤ 1/4) (hζ : |ζ| ≤ 1/4)
    (h1 : scN1 ta tb α k ≤ 0) (h3 : scN3 ta tb k ζ ≤ 0)
    (h4 : scN4 ta tb α ζ ≤ 0) (h5 : scN5 ta tb α k ≤ 0) : False := by
  obtain ⟨hαl, hαu⟩ := abs_le.mp hα
  obtain ⟨hkl, hku⟩ := abs_le.mp hk
  obtain ⟨hζl, hζu⟩ := abs_le.mp hζ
  have hprod : 0 < ta * tb := mul_pos hta htb
  have htaα_lo : -(1/4) * ta ≤ ta * α := by nlinarith
  have htaα_hi : ta * α ≤ (1/4) * ta := by nlinarith
  have hkta_lo : -(1/4) * ta ≤ k * ta := by nlinarith
  have hktb_lo : -(1/4) * tb ≤ k * tb := by nlinarith
  have hktb_hi : k * tb ≤ (1/4) * tb := by nlinarith
  have hta2 : ta ^ 2 ≤ ta / 40 := by nlinarith
  have htb2 : tb ^ 2 ≤ tb / 40 := by nlinarith
  have htatb : ta * tb ≤ ta / 40 := by nlinarith
  have htatb' : ta * tb ≤ tb / 40 := by nlinarith
  have hta3 : ta ^ 3 ≤ ta / 1600 := by nlinarith [sq_nonneg ta]
  have htb3 : tb ^ 3 ≤ tb / 1600 := by nlinarith [sq_nonneg tb]
  have hta2tb : ta ^ 2 * tb ≤ ta / 1600 := by nlinarith [sq_nonneg ta]
  have htatb2 : ta * tb ^ 2 ≤ ta / 1600 := by nlinarith [sq_nonneg tb]
  -- the sign facts of the multipliers
  have hC1 : 0 < scMinusC1 ta tb α := by unfold scMinusC1; nlinarith
  have hC3 : 0 < scMinusC3 ta tb k := by unfold scMinusC3; nlinarith
  have hC4 : 0 < scC4 ta tb α := by unfold scC4; nlinarith
  have hPk : 0 < scMinusPk ta tb α := by
    have hfac : scMinusPk ta tb α = tb * (1 - 16*ta/3 - tb - 8*ta*α/3) := by
      unfold scMinusPk; ring
    rw [hfac]
    exact mul_pos htb (by nlinarith)
  have hA1 : 0 < scMinusA1 ta tb := by unfold scMinusA1; nlinarith
  have hG1 : 0 < scG1 ta tb := by
    unfold scG1
    nlinarith [pow_nonneg hta.le 3, mul_nonneg (sq_nonneg ta) htb.le, sq_nonneg tb]
  -- the corner minor pushes the ghost below its singular position
  have hαneg : α ≤ -4 * ta - tb / 2 := by
    have hlin : α * (1 + k - 4*k*tb - 12*ta^2 + 12*tb^2 - 4*tb)
        ≤ -2*k*ta + 4*k*tb + 24*ta^2 + 12*ta*tb - 8*ta - 12*tb^2 - 2*tb := by
      unfold scN5 at h5; nlinarith
    have hClo : 3/5 ≤ 1 + k - 4*k*tb - 12*ta^2 + 12*tb^2 - 4*tb := by nlinarith
    have hChi : 1 + k - 4*k*tb - 12*ta^2 + 12*tb^2 - 4*tb ≤ 13/10 := by nlinarith
    have hRhs : -2*k*ta + 4*k*tb + 24*ta^2 + 12*ta*tb - 8*ta - 12*tb^2 - 2*tb ≤ -6*ta - tb := by
      nlinarith [sq_nonneg tb]
    have hα0 : α ≤ 0 := by
      by_contra hpos
      push Not at hpos
      nlinarith [mul_pos hpos (by linarith : (0:ℝ) < 1 + k - 4*k*tb - 12*ta^2 + 12*tb^2 - 4*tb)]
    nlinarith [mul_nonneg (neg_nonneg.mpr hα0)
      (by linarith : (0:ℝ) ≤ 13/10 - (1 + k - 4*k*tb - 12*ta^2 + 12*tb^2 - 4*tb))]
  have hCk : scCk ta tb α < 0 := by unfold scCk; nlinarith
  -- the chain
  have hP : 0 ≤ scP ta tb α k := by
    rw [scP_eq ta tb α k ζ]
    exact add_nonneg (mul_nonneg hC3.le (by linarith)) (mul_nonneg hC4.le (by linarith))
  have hR : scR ta tb α ≤ 0 := by
    have hpos : 0 ≤ -(4/3 : ℝ) * ta * tb * scR ta tb α := by
      rw [scR_eq ta tb α k]
      exact add_nonneg (mul_nonneg hPk.le (by linarith)) (mul_nonneg hC1.le hP)
    by_contra hcon
    push Not at hcon
    nlinarith [mul_pos hprod hcon]
  have hGt : scGt ta tb α ≤ 0 := by
    have hle : tb * scGt ta tb α ≤ 0 := by
      rw [scGt_eq ta tb α k]
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hPk.le (by linarith))
        (mul_nonpos_of_nonpos_of_nonneg hCk.le hP)
    by_contra hcon
    push Not at hcon
    nlinarith [mul_pos htb hcon]
  have hleft : scMinusA1 ta tb * scGt ta tb α + scG1 ta tb * scR ta tb α ≤ 0 :=
    add_nonpos (mul_nonpos_of_nonneg_of_nonpos hA1.le hGt)
      (mul_nonpos_of_nonneg_of_nonpos hG1.le hR)
  have hright : 0 < scW ta tb + scC2 ta tb * α ^ 2 := by
    have hfac : scW ta tb + scC2 ta tb * α ^ 2
        = 4 * tb * (2*ta + tb) * (1 - tb)
          * (2 * (32*ta^2 + 8*ta*tb - 10*ta + tb^2 - 2*tb + 1) - ta * (16*ta - 2*tb + 1) * α^2) := by
      unfold scW scC2; ring
    rw [hfac]
    have hα2 : α ^ 2 ≤ 1/16 := by nlinarith
    have hterm : ta * (16*ta - 2*tb + 1) * α ^ 2 ≤ 3/1280 := by
      have h16 : 16*ta - 2*tb + 1 ≤ 3/2 := by linarith
      have hstep : ta * (16*ta - 2*tb + 1) ≤ (1/40) * (3/2) :=
        mul_le_mul hta' h16 (by linarith) (by norm_num)
      have := mul_le_mul hstep hα2 (sq_nonneg α) (by norm_num)
      linarith
    have hbr : 0 < 2 * (32*ta^2 + 8*ta*tb - 10*ta + tb^2 - 2*tb + 1)
        - ta * (16*ta - 2*tb + 1) * α^2 := by
      nlinarith [sq_nonneg ta, sq_nonneg tb, hprod]
    exact mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) hbr
  rw [scW_eq ta tb α] at hleft
  linarith

/-! ## The bridge to the family -/

namespace SymmetricCollapseData

variable (d : SymmetricCollapseData)

/-- The ghost deviation `ap^2 - 2`. -/
noncomputable def devA : ℝ := d.ap ^ 2 - 2

/-- The spike deviation `6 tb bq^2 - 1`. -/
noncomputable def devK : ℝ := 6 * d.tb * d.bq ^ 2 - 1

/-- The ghost normal deviation `an^2 - 1`. -/
noncomputable def devZ : ℝ := d.an ^ 2 - 1

/-- The tube around the singular point: light weights and small deviations. -/
structure InTube (d : SymmetricCollapseData) : Prop where
  ta_le : d.ta ≤ 1/40
  tb_le : d.tb ≤ 1/40
  devA_le : |d.devA| ≤ 1/4
  devK_le : |d.devK| ≤ 1/4
  devZ_le : |d.devZ| ≤ 1/4

theorem parseval_p' : d.tb * d.bp ^ 2 = 1/2 - d.ta * d.ap ^ 2 := by
  linarith [d.parseval_p]

theorem parseval_q' : (1/2 - d.ta - d.tb) * d.wq ^ 2 = 1/2 - d.tb * d.bq ^ 2 := by
  linarith [d.parseval_q]

theorem parseval_n' : (1/2 - d.ta - d.tb) * d.wn ^ 2 = 1/2 - d.ta * d.an ^ 2 := by
  linarith [d.parseval_n]

/-- The `{w,g,b}` block minor in the scaled chart. -/
theorem bridge_wgb :
    4 * d.tb * (1/2 - d.ta - d.tb)
        * ((d.bp ^ 2 - 1) * (2 * d.wq ^ 2 + d.bq ^ 2 - 1) - d.bp ^ 2 * d.bq ^ 2)
      = scN1 d.ta d.tb d.devA d.devK := by
  have hX := d.parseval_p'
  have hY := d.parseval_q'
  unfold scN1 devA devK
  linear_combination (-8*d.ta*d.wq^2 + 4*d.ta - 8*d.tb*d.wq^2 + 4*d.tb + 4*d.wq^2 - 2) * hX
    + (-8*d.ap^2*d.ta - 8*d.tb + 4) * hY

/-- The `{b,f,w}` block minor in the scaled chart. -/
theorem bridge_bfw :
    2 * d.tb * (1/2 - d.ta - d.tb) ^ 2
        * ((2 * d.bq ^ 2 + d.wq ^ 2 - 1) * (d.wn ^ 2 - 1) - d.wq ^ 2 * d.wn ^ 2)
      = (1/2 - d.ta - d.tb) * scN3 d.ta d.tb d.devK d.devZ := by
  have hY := d.parseval_q'
  have hZ := d.parseval_n'
  unfold scN3 devK devZ
  linear_combination (2*d.ta*d.tb + 2*d.tb^2 - d.tb) * hY
    + (-4*d.bq^2*d.ta*d.tb - 4*d.bq^2*d.tb^2 + 2*d.bq^2*d.tb + 2*d.ta*d.tb + 2*d.tb^2 - d.tb) * hZ

/-- The `{b,f,a}` block minor in the scaled chart. -/
theorem bridge_bfa :
    d.tb * ((2 * d.bp ^ 2 + d.ap ^ 2 - 1) * (d.an ^ 2 - 1) - d.ap ^ 2 * d.an ^ 2)
      = scN4 d.ta d.tb d.devA d.devZ := by
  have hX := d.parseval_p'
  unfold scN4 devA devZ
  linear_combination (2*d.an^2 - 2) * hX

/-- The corner `(p,q)` minor of `{w,b,a}` in the scaled chart. -/
theorem bridge_wba :
    2 * d.tb ^ 2 * (1/2 - d.ta - d.tb)
        * ((d.bp ^ 2 + d.ap ^ 2 - 1) * (d.bq ^ 2 + d.wq ^ 2 - 1) - d.bp ^ 2 * d.bq ^ 2)
      = d.tb * scN5 d.ta d.tb d.devA d.devK := by
  have hX := d.parseval_p'
  have hY := d.parseval_q'
  unfold scN5 devA devK
  linear_combination (-2*d.ta*d.tb*d.wq^2 + 2*d.ta*d.tb - 2*d.tb^2*d.wq^2 + 2*d.tb^2
      + d.tb*d.wq^2 - d.tb) * hX
    + (-2*d.ap^2*d.ta*d.tb + 2*d.ap^2*d.tb^2 - 2*d.tb^2 + d.tb) * hY

/-- **IN THE TUBE, THREE FAILED BLOCK ORBITS FORCE A POSITIVE CORNER MINOR.** -/
theorem cornerMinor_pos_of_blocks_fail (h : d.InTube)
    (h1 : ¬ d.gapWGB.PosDef) (h3 : ¬ d.gapBFW.PosDef) (h4 : ¬ d.gapBFA.PosDef) :
    0 < (d.bp ^ 2 + d.ap ^ 2 - 1) * (d.bq ^ 2 + d.wq ^ 2 - 1) - d.bp ^ 2 * d.bq ^ 2 := by
  by_contra h5
  push Not at h5
  have hta := d.ta_pos
  have htb := d.tb_pos
  have htw : 0 < 1/2 - d.ta - d.tb := d.tw_pos
  have hX := d.parseval_p'
  have hY := d.parseval_q'
  have hZ := d.parseval_n'
  obtain ⟨hαl, hαu⟩ := abs_le.mp h.devA_le
  obtain ⟨hkl, hku⟩ := abs_le.mp h.devK_le
  obtain ⟨hζl, hζu⟩ := abs_le.mp h.devZ_le
  unfold devA at hαl hαu
  unfold devK at hkl hku
  unfold devZ at hζl hζu
  have hta' := h.ta_le
  have htb' := h.tb_le
  -- the loose conjuncts of the four criteria hold in the tube
  have hbp : 1 < d.bp ^ 2 := by
    have hmul : d.tb * 1 < d.tb * d.bp ^ 2 := by nlinarith
    exact lt_of_mul_lt_mul_left hmul htb.le
  have hwn : 1 < 2 * d.wn ^ 2 := by
    have hmul : (1/2 - d.ta - d.tb) * 1 < (1/2 - d.ta - d.tb) * (2 * d.wn ^ 2) := by nlinarith
    exact lt_of_mul_lt_mul_left hmul htw.le
  have hbq : 1 < 2 * d.bq ^ 2 := by
    have hmul : d.tb * 1 < d.tb * (2 * d.bq ^ 2) := by nlinarith
    exact lt_of_mul_lt_mul_left hmul htb.le
  have hap : 0 ≤ d.ap ^ 2 := sq_nonneg _
  have hwq : 0 ≤ d.wq ^ 2 := sq_nonneg _
  -- so the tight conjuncts fail
  have hm1 : (d.bp ^ 2 - 1) * (2 * d.wq ^ 2 + d.bq ^ 2 - 1) - d.bp ^ 2 * d.bq ^ 2 ≤ 0 := by
    by_contra hpos
    push Not at hpos
    exact h1 (d.gapWGB_posDef_iff.mpr ⟨hbp, hpos, hwn⟩)
  have hm3 : (2 * d.bq ^ 2 + d.wq ^ 2 - 1) * (d.wn ^ 2 - 1) - d.wq ^ 2 * d.wn ^ 2 ≤ 0 := by
    by_contra hpos
    push Not at hpos
    exact h3 (d.gapBFW_posDef_iff.mpr ⟨by linarith, by linarith, hpos⟩)
  have hm4 : (2 * d.bp ^ 2 + d.ap ^ 2 - 1) * (d.an ^ 2 - 1) - d.ap ^ 2 * d.an ^ 2 ≤ 0 := by
    by_contra hpos
    push Not at hpos
    exact h4 (d.gapBFA_posDef_iff.mpr ⟨by linarith, hbq, hpos⟩)
  -- transport to the scaled chart
  have hN1 : scN1 d.ta d.tb d.devA d.devK ≤ 0 := by
    rw [← d.bridge_wgb]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hm1
  have hN3 : scN3 d.ta d.tb d.devK d.devZ ≤ 0 := by
    have hle : (1/2 - d.ta - d.tb) * scN3 d.ta d.tb d.devK d.devZ ≤ 0 := by
      rw [← d.bridge_bfw]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hm3
    by_contra hcon
    push Not at hcon
    nlinarith [mul_pos htw hcon]
  have hN4 : scN4 d.ta d.tb d.devA d.devZ ≤ 0 := by
    rw [← d.bridge_bfa]
    exact mul_nonpos_of_nonneg_of_nonpos htb.le hm4
  have hN5 : scN5 d.ta d.tb d.devA d.devK ≤ 0 := by
    have hle : d.tb * scN5 d.ta d.tb d.devA d.devK ≤ 0 := by
      rw [← d.bridge_wba]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) h5
    by_contra hcon
    push Not at hcon
    nlinarith [mul_pos htb hcon]
  exact scChain_empty hta hta' htb htb' h.devA_le h.devK_le h.devZ_le hN1 hN3 hN4 hN5

/-- In the tube, after three block failures the corner orbit `{w,b,a}` fails
only through its determinant. -/
theorem detWBA_nonpos_of_blocks_fail (h : d.InTube)
    (h1 : ¬ d.gapWGB.PosDef) (h3 : ¬ d.gapBFW.PosDef) (h4 : ¬ d.gapBFA.PosDef)
    (h5 : ¬ d.gapWBA.PosDef) : d.detWBA ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have hminor := d.cornerMinor_pos_of_blocks_fail h h1 h3 h4
  have hbp : 1 < d.bp ^ 2 + d.ap ^ 2 := by
    have htb := d.tb_pos
    have hX := d.parseval_p'
    obtain ⟨hαl, hαu⟩ := abs_le.mp h.devA_le
    unfold devA at hαl hαu
    have hmul : d.tb * 1 < d.tb * d.bp ^ 2 := by nlinarith [h.ta_le, h.tb_le, d.ta_pos]
    have := lt_of_mul_lt_mul_left hmul htb.le
    nlinarith [sq_nonneg d.ap]
  exact h5 (d.gapWBA_posDef_iff.mpr ⟨hbp, hminor, hpos⟩)

/-- The mirror statement for `{w,b,e}`. -/
theorem detWBE_nonpos_of_blocks_fail (h : d.InTube)
    (h1 : ¬ d.gapWGB.PosDef) (h3 : ¬ d.gapBFW.PosDef) (h4 : ¬ d.gapBFA.PosDef)
    (h6 : ¬ d.gapWBE.PosDef) : d.detWBE ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have hminor := d.cornerMinor_pos_of_blocks_fail h h1 h3 h4
  have hbp : 1 < d.bp ^ 2 + d.ap ^ 2 := by
    have htb := d.tb_pos
    have hX := d.parseval_p'
    obtain ⟨hαl, hαu⟩ := abs_le.mp h.devA_le
    unfold devA at hαl hαu
    have hmul : d.tb * 1 < d.tb * d.bp ^ 2 := by nlinarith [h.ta_le, h.tb_le, d.ta_pos]
    have := lt_of_mul_lt_mul_left hmul htb.le
    nlinarith [sq_nonneg d.ap]
  exact h6 (d.gapWBE_posDef_iff.mpr ⟨hbp, hminor, hpos⟩)

/-! ## The two corner signs as one safe-square inequality -/

/-- The sign-even part common to the two mirror corner determinants. -/
noncomputable def cornerDetEven : ℝ :=
  d.an ^ 2 * d.bp ^ 2 * d.wq ^ 2 - d.an ^ 2 * d.bp ^ 2
    - d.an ^ 2 * d.bq ^ 2 - d.an ^ 2 * d.wq ^ 2 + d.an ^ 2
    + d.ap ^ 2 * d.bq ^ 2 * d.wn ^ 2 - d.ap ^ 2 * d.bq ^ 2
    - d.ap ^ 2 * d.wn ^ 2 - d.ap ^ 2 * d.wq ^ 2 + d.ap ^ 2
    - d.bp ^ 2 * d.wn ^ 2 - d.bp ^ 2 * d.wq ^ 2 + d.bp ^ 2
    - d.bq ^ 2 * d.wn ^ 2 + d.bq ^ 2 + d.wn ^ 2 + d.wq ^ 2 - 1

/-- The sign-odd part exchanged by the two ghost mirrors. -/
noncomputable def cornerDetOdd : ℝ :=
  2 * d.an * d.ap * d.bp * d.bq * d.wn * d.wq

theorem detWBA_eq_cornerDetEven_add_odd :
    d.detWBA = d.cornerDetEven + d.cornerDetOdd := by
  unfold detWBA cornerDetEven cornerDetOdd
  ring

theorem detWBE_eq_cornerDetEven_sub_odd :
    d.detWBE = d.cornerDetEven - d.cornerDetOdd := by
  unfold detWBE cornerDetEven cornerDetOdd
  ring

/-- **THE TWO CORNER SIGNS ARE ONE ABSOLUTE-VALUE INEQUALITY.** -/
theorem both_cornerDet_nonpos_iff_even_add_abs_nonpos :
    d.detWBA ≤ 0 ∧ d.detWBE ≤ 0
      ↔ d.cornerDetEven + |d.cornerDetOdd| ≤ 0 := by
  rw [d.detWBA_eq_cornerDetEven_add_odd,
    d.detWBE_eq_cornerDetEven_sub_odd]
  by_cases hodd : 0 ≤ d.cornerDetOdd
  · rw [abs_of_nonneg hodd]
    constructor
    · exact fun h => h.1
    · intro h
      exact ⟨h, by linarith⟩
  · have hodd' : d.cornerDetOdd < 0 := lt_of_not_ge hodd
    rw [abs_of_neg hodd']
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨by linarith, h⟩

theorem cornerDetEven_nonpos_of_both_nonpos
    (hWBA : d.detWBA ≤ 0) (hWBE : d.detWBE ≤ 0) :
    d.cornerDetEven ≤ 0 := by
  have h := d.both_cornerDet_nonpos_iff_even_add_abs_nonpos.mp ⟨hWBA, hWBE⟩
  linarith [abs_nonneg d.cornerDetOdd]

/-- **SAFE SQUARING OF THE TWO CORNER SIGNS.**  No sign of a coordinate is
chosen: simultaneous nonpositivity forces the square of the odd product below
the square of the even part. -/
theorem cornerDetOdd_sq_le_cornerDetEven_sq_of_both_nonpos
    (hWBA : d.detWBA ≤ 0) (hWBE : d.detWBE ≤ 0) :
    d.cornerDetOdd ^ 2 ≤ d.cornerDetEven ^ 2 := by
  have h := d.both_cornerDet_nonpos_iff_even_add_abs_nonpos.mp ⟨hWBA, hWBE⟩
  have heven : d.cornerDetEven ≤ 0 :=
    d.cornerDetEven_nonpos_of_both_nonpos hWBA hWBE
  have habs : |d.cornerDetOdd| ≤ -d.cornerDetEven := by linarith
  have hsq := (sq_le_sq₀ (abs_nonneg d.cornerDetOdd) (neg_nonneg.mpr heven)).mpr habs
  rw [sq_abs] at hsq
  nlinarith

end SymmetricCollapseData

/-! ## The determinant residual -/

/-- **THE DETERMINANT RESIDUAL.**  In the tube, the three block orbits cannot
fail together with both corner determinants.  This is the second half of the
local kill at the singular point; the first half is `scChain_empty`. -/
def SymmetricCollapseDetResidual : Prop :=
  ∀ d : SymmetricCollapseData, d.InTube → ¬ d.gapWGB.PosDef → ¬ d.gapBFW.PosDef
    → ¬ d.gapBFA.PosDef → d.detWBA ≤ 0 → d.detWBE ≤ 0 → False

/-- **THE TUBE IS TIE-FREE UNDER THE DETERMINANT RESIDUAL.** -/
theorem orbitStrict_of_inTube_of_detResidual (hres : SymmetricCollapseDetResidual)
    (d : SymmetricCollapseData) (h : d.InTube) : d.OrbitStrict := by
  by_contra hcon
  unfold SymmetricCollapseData.OrbitStrict at hcon
  push Not at hcon
  obtain ⟨h1, -, h3, h4, h5, h6, -, -⟩ := hcon
  exact hres d h h1 h3 h4 (d.detWBA_nonpos_of_blocks_fail h h1 h3 h4 h5)
    (d.detWBE_nonpos_of_blocks_fail h h1 h3 h4 h6)

end Gtz
