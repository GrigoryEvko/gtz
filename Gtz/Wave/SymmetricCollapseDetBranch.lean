/-
# The determinant branch of the local kill at the singular point

`SymmetricCollapseChain` closed the corner-minor branch of the local kill.
This module closes the determinant branch, so the Klein-symmetric family has
no tie in the tube `ta, tb <= 1/100`, `|alpha|, |k|, |zeta| <= 1/10`
(`orbitStrict_of_inTubeSmall`, `not_isTie_of_inTubeSmall`).

Two failed corner orbits give `E := even^2 - Theta >= 0` in the scaled chart
(`4 tb tw det = even ± Omega`, `Omega^2 = Theta`).  `E` is quadratic in `k` and
in `zeta`.  Its value `T0` at the window anchor `(k_lo, zeta_hi)` and the block
resolvent `R` split exactly along the two face tie curves:

```
  R  = u v + tb rho = w Rw + ta Rt,      u = (1+4ta) alpha + 8ta,  w = alpha + 2tb,
  T0 = u tau1 + tb tau0 = w S + ta Tp,
  Delta := tau0 v - rho tau1 = -w G + ta H.
```

The window terms are at most `K (-R)` with `K = 4ta/3 + 2tb`, and they cancel
in the two eliminations

```
  (-tau1 + K v)(-R) + (-v)(T0 - K R) = -tb Delta,
  ta (Fin + K (H Rw + G Rt)) = (-S + K Rw) Delta + G (-(T0 - K R)),
```

where `Fin = H (-S) - Tp G` is at least `7` on the tube and `K (H Rw + G Rt)`
is at least `-6/5`.  The polynomials and their box bounds are in
`SymmetricCollapseDetBounds`.
-/
import Gtz.Wave.SymmetricCollapseDetBounds

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4000000

namespace Gtz

/-! ## The coefficient identities -/

theorem scE_eq (ta tb α k ζ : ℝ) :
    scE ta tb α k ζ = scEven ta tb α k ζ ^ 2 - scTheta ta tb α k ζ := by
  unfold scE scEven scTheta
  ring

theorem scE_quadratic (ta tb α k ζ : ℝ) :
    scE ta tb α k ζ = scE2 ta tb α ζ * k ^ 2 + scE1 ta tb α ζ * k + scE0 ta tb α ζ := by
  unfold scE scE2 scE1 scE0
  ring

theorem neg_scN1_eq (ta tb α k : ℝ) :
    -scN1 ta tb α k = scMinusC1 ta tb α * k - scR1 ta tb α := by
  unfold scN1 scMinusC1 scR1
  ring

theorem neg_scN4_eq (ta tb α ζ : ℝ) :
    -scN4 ta tb α ζ = -(scC4 ta tb α * ζ) - scR4 ta tb α := by
  unfold scN4 scC4 scR4
  ring

/-- The anchor value `(-c1)^2 E(k_lo)` is quadratic in `zeta`. -/
theorem scA0_quadratic (ta tb α ζ : ℝ) :
    scE2 ta tb α ζ * scR1 ta tb α ^ 2 + scE1 ta tb α ζ * scR1 ta tb α * scMinusC1 ta tb α
        + scE0 ta tb α ζ * scMinusC1 ta tb α ^ 2
      = scF2 ta tb α * ζ ^ 2 + scF1 ta tb α * ζ + scF0 ta tb α := by
  unfold scE2 scE1 scE0 scR1 scMinusC1 scF2 scF1 scF0
  ring

theorem scPsi1_eq (ta tb α ζ n1 : ℝ) :
    scPsi1 ta tb α ζ n1
      = scE2 ta tb α ζ * (2 * scR1 ta tb α + n1) + scE1 ta tb α ζ * scMinusC1 ta tb α := by
  unfold scPsi1 scPsi1_c1 scPsi1_c2 scPsi1_c3 scPsi1_c4 scPsi1_c5 scE2 scR1 scE1 scMinusC1
  ring

theorem scPsi4_eq (ta tb α n4 : ℝ) :
    scPsi4 ta tb α n4 = scF2 ta tb α * (2 * scR4 ta tb α + n4) - scF1 ta tb α * scC4 ta tb α := by
  unfold scPsi4 scPsi4_c1 scPsi4_c2 scPsi4_c3 scPsi4_c4 scPsi4_c5 scPsi4_c6 scF2 scR4 scF1 scC4
  ring

/-- The anchor value of `E` at `(k_lo, zeta_hi)`, times `(-c1)^2 c4^2`. -/
noncomputable def scT0 (ta tb α : ℝ) : ℝ :=
  scF2 ta tb α * scR4 ta tb α ^ 2 - scF1 ta tb α * scR4 ta tb α * scC4 ta tb α
    + scF0 ta tb α * scC4 ta tb α ^ 2

/-- **THE ANCHOR EXPANSION.** -/
theorem scE_anchor_expansion (ta tb α k ζ : ℝ) :
    scC4 ta tb α ^ 2 * scMinusC1 ta tb α ^ 2 * scE ta tb α k ζ
      = scT0 ta tb α + (-scN4 ta tb α ζ) * scPsi4 ta tb α (-scN4 ta tb α ζ)
        + (-scN1 ta tb α k) * scC4 ta tb α ^ 2 * scPsi1 ta tb α ζ (-scN1 ta tb α k) := by
  have hk' : scMinusC1 ta tb α * k = scR1 ta tb α + (-scN1 ta tb α k) := by
    rw [neg_scN1_eq]
    ring
  have hζ' : scC4 ta tb α * ζ = -scR4 ta tb α - (-scN4 ta tb α ζ) := by
    rw [neg_scN4_eq]
    ring
  have hA0 := scA0_quadratic ta tb α ζ
  have hP1 := scPsi1_eq ta tb α ζ (-scN1 ta tb α k)
  have hP4 := scPsi4_eq ta tb α (-scN4 ta tb α ζ)
  rw [scE_quadratic]
  unfold scT0
  linear_combination
    (scC4 ta tb α ^ 2 * (scE2 ta tb α ζ * (scMinusC1 ta tb α * k + scR1 ta tb α
        + (-scN1 ta tb α k)) + scE1 ta tb α ζ * scMinusC1 ta tb α)) * hk'
    + (scF2 ta tb α * (scC4 ta tb α * ζ - scR4 ta tb α - (-scN4 ta tb α ζ))
        + scF1 ta tb α * scC4 ta tb α) * hζ'
    + scC4 ta tb α ^ 2 * hA0
    - scC4 ta tb α ^ 2 * (-scN1 ta tb α k) * hP1
    - (-scN4 ta tb α ζ) * hP4

/-! ## The two face decompositions -/

theorem scT0_eq_u (ta tb α : ℝ) :
    scT0 ta tb α = scU ta α * scTau1 ta tb α + tb * scTau0 ta tb α := by
  unfold scT0 scF2 scF1 scF0 scR4 scC4 scU scTau1 scTau1_c1 scTau0
  ring

theorem scT0_eq_w (ta tb α : ℝ) :
    scT0 ta tb α = (α + 2 * tb) * scS ta tb α + ta * scTp ta tb α := by
  unfold scT0 scF2 scF1 scF0 scR4 scC4 scS scS_c1 scTp scTp_c1 scTp_c2 scTp_c3 scTp_c4 scTp_c5 scTp_c6
  ring

theorem scR_eq_uv (ta tb α : ℝ) :
    scR ta tb α = scU ta α * scV ta α + tb * scRho ta tb α := by
  unfold scR scU scV scRho
  ring

theorem scR_eq_w (ta tb α : ℝ) :
    scR ta tb α = (α + 2 * tb) * scRw tb + ta * scRt ta tb α := by
  unfold scR scRw scRt scRt_c1
  ring

/-- The `u`-eliminant of the anchor value and the block resolvent. -/
noncomputable def scDelta (ta tb α : ℝ) : ℝ :=
  scTau0 ta tb α * scV ta α - scRho ta tb α * scTau1 ta tb α

theorem scDelta_eq_w (ta tb α : ℝ) :
    scDelta ta tb α = -((α + 2 * tb) * scG ta tb α) + ta * scH ta tb α := by
  unfold scDelta scTau0 scV scRho scTau1 scTau1_c1 scG scG_c1 scH scH_c1 scH_c2 scH_c3 scH_c4 scH_c5 scH_c6
  ring

theorem scFin_eq (ta tb α : ℝ) :
    scH ta tb α * (-scS ta tb α) - scTp ta tb α * scG ta tb α = scFin ta tb α := by
  unfold scH scH_c1 scH_c2 scH_c3 scH_c4 scH_c5 scH_c6 scS scS_c1 scTp scTp_c1 scTp_c2 scTp_c3 scTp_c4 scTp_c5 scTp_c6 scG scG_c1 scFin scFin_c1 scFin_c2 scFin_c3 scFin_c4 scFin_c5 scFin_c6 scFin_c7 scFin_c8 scFin_c9 scFin_c10 scFin_c11 scFin_c12 scFin_c13 scFin_c14 scFin_c15
  ring

/-! ## The determinant branch is empty -/

/-- **THE DETERMINANT BRANCH IS EMPTY.**  In the small tube, the three scaled
block minors cannot be nonpositive while the squared corner determinant
condition `E` is nonnegative. -/
theorem scDet_empty {ta tb α k ζ : ℝ}
    (hta : 0 < ta) (hta' : ta ≤ 1/100) (htb : 0 < tb) (htb' : tb ≤ 1/100)
    (hα : |α| ≤ 1/10) (hk : |k| ≤ 1/10) (hζ : |ζ| ≤ 1/10)
    (h1 : scN1 ta tb α k ≤ 0) (h3 : scN3 ta tb k ζ ≤ 0) (h4 : scN4 ta tb α ζ ≤ 0)
    (hE : 0 ≤ scE ta tb α k ζ) : False := by
  obtain ⟨hαl, hαu⟩ := abs_le.mp hα
  obtain ⟨hkl, hku⟩ := abs_le.mp hk
  obtain ⟨hζl, hζu⟩ := abs_le.mp hζ
  have hprod : 0 < ta * tb := mul_pos hta htb
  have htaα_lo : -(1/10) * ta ≤ ta * α := by nlinarith
  have htaα_hi : ta * α ≤ (1/10) * ta := by nlinarith
  have hkta_lo : -(1/10) * ta ≤ k * ta := by nlinarith
  have hta2 : ta * ta ≤ 1/10000 := by nlinarith
  have htb2 : tb * tb ≤ 1/10000 := by nlinarith
  have htatb : ta * tb ≤ 1/10000 := by nlinarith
  -- the multipliers of the block chain
  have hC1 : 9/10 ≤ scMinusC1 ta tb α := by
    unfold scMinusC1
    nlinarith
  have hC3 : (2/3) * ta * (17/20) ≤ scMinusC3 ta tb k := by
    unfold scMinusC3
    nlinarith
  have hC4 : 0 < scC4 ta tb α := by
    unfold scC4
    nlinarith
  have hC4' : scC4 ta tb α ≤ 1 := by
    unfold scC4
    nlinarith
  have hPk : tb / 2 ≤ scMinusPk ta tb α := by
    unfold scMinusPk
    nlinarith [mul_le_mul_of_nonneg_left htaα_lo htb.le]
  have hC13 : ta / 3 ≤ scMinusC1 ta tb α * scMinusC3 ta tb k := by
    calc ta / 3 ≤ (9/10) * ((2/3) * ta * (17/20)) := by nlinarith
      _ ≤ scMinusC1 ta tb α * scMinusC3 ta tb k :=
          mul_le_mul hC1 hC3 (by nlinarith) (by linarith)
  have hn1 : 0 ≤ -scN1 ta tb α k := by linarith
  have hn4 : 0 ≤ -scN4 ta tb α ζ := by linarith
  have hn3 : 0 ≤ -scN3 ta tb k ζ := by linarith
  have hP : 0 ≤ scP ta tb α k := by
    rw [scP_eq ta tb α k ζ]
    exact add_nonneg (mul_nonneg (by nlinarith) hn4) (mul_nonneg hC4.le hn3)
  have hQ : scMinusPk ta tb α * (-scN1 ta tb α k) + scMinusC1 ta tb α * scP ta tb α k
      = -(4/3 : ℝ) * ta * tb * scR ta tb α := (scR_eq ta tb α k).symm
  have hR : scR ta tb α ≤ 0 := by
    have hpos : 0 ≤ -(4/3 : ℝ) * ta * tb * scR ta tb α := by
      rw [← hQ]
      exact add_nonneg (mul_nonneg (by linarith) hn1) (mul_nonneg (by linarith) hP)
    by_contra hcon
    push Not at hcon
    nlinarith [mul_pos hprod hcon]
  have hR' : -1 ≤ scR ta tb α := by
    unfold scR
    nlinarith [mul_nonneg (mul_nonneg hta.le hta.le) (sq_nonneg α), mul_nonneg hprod.le (sq_nonneg α),
      mul_nonneg hta.le (sq_nonneg α), sq_nonneg ta, sq_nonneg tb,
      mul_le_mul_of_nonneg_left hαl (mul_nonneg hta.le hta.le),
      mul_le_mul_of_nonneg_left hαl hprod.le, mul_le_mul_of_nonneg_left hαl htb.le]
  have hRn : 0 ≤ -scR ta tb α := by linarith
  -- the window widths are proportional to `-R`
  have hn1_le : -scN1 ta tb α k ≤ (8/3) * ta * (-scR ta tb α) := by
    have hstep : tb / 2 * (-scN1 ta tb α k) ≤ -(4/3 : ℝ) * ta * tb * scR ta tb α := by
      have hmid : scMinusPk ta tb α * (-scN1 ta tb α k) ≤ -(4/3 : ℝ) * ta * tb * scR ta tb α := by
        rw [← hQ]
        nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ scMinusC1 ta tb α) hP]
      calc tb / 2 * (-scN1 ta tb α k) ≤ scMinusPk ta tb α * (-scN1 ta tb α k) :=
            mul_le_mul_of_nonneg_right hPk hn1
        _ ≤ _ := hmid
    have htb2' : 0 < tb / 2 := by linarith
    have hfin : tb / 2 * (-scN1 ta tb α k) ≤ tb / 2 * ((8/3) * ta * (-scR ta tb α)) := by
      calc tb / 2 * (-scN1 ta tb α k) ≤ -(4/3 : ℝ) * ta * tb * scR ta tb α := hstep
        _ = tb / 2 * ((8/3) * ta * (-scR ta tb α)) := by ring
    exact le_of_mul_le_mul_left hfin htb2'
  have hn4_le : -scN4 ta tb α ζ ≤ 4 * tb * (-scR ta tb α) := by
    have hPn4 : scMinusC3 ta tb k * (-scN4 ta tb α ζ) ≤ scP ta tb α k := by
      rw [scP_eq ta tb α k ζ]
      nlinarith [mul_nonneg hC4.le hn3]
    have hPQ : scMinusC1 ta tb α * scP ta tb α k ≤ -(4/3 : ℝ) * ta * tb * scR ta tb α := by
      rw [← hQ]
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ scMinusPk ta tb α) hn1]
    have hstep : ta / 3 * (-scN4 ta tb α ζ) ≤ -(4/3 : ℝ) * ta * tb * scR ta tb α := by
      calc ta / 3 * (-scN4 ta tb α ζ)
          ≤ scMinusC1 ta tb α * scMinusC3 ta tb k * (-scN4 ta tb α ζ) :=
            mul_le_mul_of_nonneg_right hC13 hn4
        _ = scMinusC1 ta tb α * (scMinusC3 ta tb k * (-scN4 ta tb α ζ)) := by ring
        _ ≤ scMinusC1 ta tb α * scP ta tb α k :=
            mul_le_mul_of_nonneg_left hPn4 (by linarith)
        _ ≤ _ := hPQ
    have hta3 : 0 < ta / 3 := by linarith
    have hfin : ta / 3 * (-scN4 ta tb α ζ) ≤ ta / 3 * (4 * tb * (-scR ta tb α)) := by
      calc ta / 3 * (-scN4 ta tb α ζ) ≤ -(4/3 : ℝ) * ta * tb * scR ta tb α := hstep
        _ = ta / 3 * (4 * tb * (-scR ta tb α)) := by ring
    exact le_of_mul_le_mul_left hfin hta3
  have hn1' : -scN1 ta tb α k ≤ 1/10 := by
    nlinarith [mul_le_mul hta' (by linarith : -scR ta tb α ≤ 1) hRn (by norm_num)]
  have hn4' : -scN4 ta tb α ζ ≤ 1/10 := by
    nlinarith [mul_le_mul htb' (by linarith : -scR ta tb α ≤ 1) hRn (by norm_num)]
  -- the anchor expansion and the window bound
  have hexp := scE_anchor_expansion ta tb α k ζ
  have hD : 0 ≤ scC4 ta tb α ^ 2 * scMinusC1 ta tb α ^ 2 := by positivity
  have hanchor : 0 ≤ scT0 ta tb α + (-scN4 ta tb α ζ) * scPsi4 ta tb α (-scN4 ta tb α ζ)
      + (-scN1 ta tb α k) * scC4 ta tb α ^ 2 * scPsi1 ta tb α ζ (-scN1 ta tb α k) := by
    rw [← hexp]
    exact mul_nonneg hD hE
  have hΨ1 := scPsi1_abs_sub_le hα hta.le hta' htb.le htb' hζ hn1 hn1'
  have hΨ4 := scPsi4_abs_sub_le hα hta.le hta' htb.le htb' hn4 hn4'
  rw [sub_zero] at hΨ1 hΨ4
  obtain ⟨hΨ1l, hΨ1u⟩ := abs_le.mp hΨ1
  obtain ⟨hΨ4l, hΨ4u⟩ := abs_le.mp hΨ4
  have hK0 : 0 ≤ (4/3) * ta + 2 * tb := by linarith
  have hK1 : (4/3) * ta + 2 * tb ≤ 1/30 := by linarith
  have hwin : (-scN4 ta tb α ζ) * scPsi4 ta tb α (-scN4 ta tb α ζ)
      + (-scN1 ta tb α k) * scC4 ta tb α ^ 2 * scPsi1 ta tb α ζ (-scN1 ta tb α k)
      ≤ ((4/3) * ta + 2 * tb) * (-scR ta tb α) := by
    have hc4sq : scC4 ta tb α ^ 2 ≤ 1 := by nlinarith
    have hA : (-scN4 ta tb α ζ) * scPsi4 ta tb α (-scN4 ta tb α ζ) ≤ (-scN4 ta tb α ζ) * (1/2) :=
      mul_le_mul_of_nonneg_left (by linarith) hn4
    have hB : (-scN1 ta tb α k) * scC4 ta tb α ^ 2 * scPsi1 ta tb α ζ (-scN1 ta tb α k)
        ≤ (-scN1 ta tb α k) * (1/2) := by
      have h0 : 0 ≤ (-scN1 ta tb α k) * scC4 ta tb α ^ 2 := mul_nonneg hn1 (sq_nonneg _)
      calc (-scN1 ta tb α k) * scC4 ta tb α ^ 2 * scPsi1 ta tb α ζ (-scN1 ta tb α k)
          ≤ (-scN1 ta tb α k) * scC4 ta tb α ^ 2 * (1/2) :=
            mul_le_mul_of_nonneg_left (by linarith) h0
        _ ≤ (-scN1 ta tb α k) * 1 * (1/2) := by
            have := mul_le_mul_of_nonneg_left hc4sq hn1
            nlinarith
        _ = (-scN1 ta tb α k) * (1/2) := by ring
    nlinarith [hA, hB, hn1_le, hn4_le]
  have hTt : 0 ≤ scT0 ta tb α - ((4/3) * ta + 2 * tb) * scR ta tb α := by linarith
  -- the first elimination: `Delta <= 0`
  have hid1 : (-scTau1 ta tb α + ((4/3) * ta + 2 * tb) * scV ta α) * (-scR ta tb α)
      + (-scV ta α) * (scT0 ta tb α - ((4/3) * ta + 2 * tb) * scR ta tb α)
      = -tb * scDelta ta tb α := by
    rw [scR_eq_uv ta tb α, scT0_eq_u ta tb α]
    unfold scDelta
    ring
  have hτ1 := scTau1_abs_sub_le hα hta.le hta' htb.le htb'
  obtain ⟨hτ1l, hτ1u⟩ := abs_le.mp hτ1
  have hv1 : scV ta α ≤ -(9/10) := by
    unfold scV
    nlinarith
  have hv2 : -(11/10) ≤ scV ta α := by
    unfold scV
    nlinarith
  have hcoef : 0 < -scTau1 ta tb α + ((4/3) * ta + 2 * tb) * scV ta α := by
    nlinarith [mul_le_mul_of_nonneg_left hv2 hK0]
  have hΔ : scDelta ta tb α ≤ 0 := by
    have hlhs : 0 ≤ (-scTau1 ta tb α + ((4/3) * ta + 2 * tb) * scV ta α) * (-scR ta tb α)
        + (-scV ta α) * (scT0 ta tb α - ((4/3) * ta + 2 * tb) * scR ta tb α) :=
      add_nonneg (mul_nonneg hcoef.le hRn) (mul_nonneg (by linarith) hTt)
    rw [hid1] at hlhs
    by_contra hcon
    push Not at hcon
    nlinarith [mul_pos htb hcon]
  -- the second elimination: the `O(1)` obstruction
  have hid2 : ta * (scFin ta tb α + ((4/3) * ta + 2 * tb) * (scH ta tb α * scRw tb
        + scG ta tb α * scRt ta tb α))
      = (-scS ta tb α + ((4/3) * ta + 2 * tb) * scRw tb) * scDelta ta tb α
        + scG ta tb α * (-(scT0 ta tb α - ((4/3) * ta + 2 * tb) * scR ta tb α)) := by
    rw [← scFin_eq ta tb α, scDelta_eq_w ta tb α, scT0_eq_w ta tb α, scR_eq_w ta tb α]
    ring
  have hS := scS_abs_sub_le hα hta.le hta' htb.le htb'
  obtain ⟨hSl, hSu⟩ := abs_le.mp hS
  have hRw1 : scRw tb = tb - 1 := by
    unfold scRw
    ring
  have hcw : 0 < -scS ta tb α + ((4/3) * ta + 2 * tb) * scRw tb := by
    rw [hRw1]
    nlinarith [mul_le_mul_of_nonneg_left (by linarith : (-1 : ℝ) ≤ tb - 1) hK0]
  have hG := scG_abs_sub_le hα hta.le hta' htb.le htb'
  obtain ⟨hGl, hGu⟩ := abs_le.mp hG
  have hGpos : 0 < scG ta tb α := by linarith
  have hrhs : (-scS ta tb α + ((4/3) * ta + 2 * tb) * scRw tb) * scDelta ta tb α
      + scG ta tb α * (-(scT0 ta tb α - ((4/3) * ta + 2 * tb) * scR ta tb α)) ≤ 0 :=
    add_nonpos (mul_nonpos_of_nonneg_of_nonpos hcw.le hΔ)
      (mul_nonpos_of_nonneg_of_nonpos hGpos.le (by linarith))
  have hFinK : scFin ta tb α + ((4/3) * ta + 2 * tb) * (scH ta tb α * scRw tb
      + scG ta tb α * scRt ta tb α) ≤ 0 := by
    have hmul : ta * (scFin ta tb α + ((4/3) * ta + 2 * tb) * (scH ta tb α * scRw tb
        + scG ta tb α * scRt ta tb α)) ≤ 0 := by
      rw [hid2]
      exact hrhs
    by_contra hcon
    push Not at hcon
    nlinarith [mul_pos hta hcon]
  have hH := scH_abs_sub_le hα hta.le hta' htb.le htb'
  obtain ⟨hHl, hHu⟩ := abs_le.mp hH
  have hRt := scRt_abs_sub_le hα hta.le hta' htb.le htb'
  obtain ⟨hRtl, hRtu⟩ := abs_le.mp hRt
  have hFin := scFin_abs_sub_le hα hta.le hta' htb.le htb'
  obtain ⟨hFinl, hFinu⟩ := abs_le.mp hFin
  have hHRw : 0 ≤ scH ta tb α * scRw tb := by
    rw [hRw1]
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  have hGRt : -36 ≤ scG ta tb α * scRt ta tb α := by
    nlinarith [mul_le_mul_of_nonneg_left (by linarith : (-9 : ℝ) ≤ scRt ta tb α) hGpos.le]
  have hKHR : 0 ≤ ((4/3) * ta + 2 * tb) * (scH ta tb α * scRw tb) := mul_nonneg hK0 hHRw
  have hKGR : -(36/30) ≤ ((4/3) * ta + 2 * tb) * (scG ta tb α * scRt ta tb α) := by
    nlinarith [mul_le_mul_of_nonneg_left hGRt hK0]
  nlinarith [hFinK, hKHR, hKGR, hFinl]

/-! ## The bridge to the family -/

namespace SymmetricCollapseData

variable (d : SymmetricCollapseData)

/-- The small tube around the singular point. -/
structure InTubeSmall (d : SymmetricCollapseData) : Prop where
  ta_le : d.ta ≤ 1/100
  tb_le : d.tb ≤ 1/100
  devA_le : |d.devA| ≤ 1/10
  devK_le : |d.devK| ≤ 1/10
  devZ_le : |d.devZ| ≤ 1/10

theorem InTubeSmall.inTube {d : SymmetricCollapseData} (h : d.InTubeSmall) : d.InTube :=
  ⟨by linarith [h.ta_le], by linarith [h.tb_le], by linarith [h.devA_le],
    by linarith [h.devK_le], by linarith [h.devZ_le]⟩

/-- Three failed block orbits in the scaled chart. -/
theorem blocks_fail_scaled (h : d.InTube)
    (h1 : ¬ d.gapWGB.PosDef) (h3 : ¬ d.gapBFW.PosDef) (h4 : ¬ d.gapBFA.PosDef) :
    scN1 d.ta d.tb d.devA d.devK ≤ 0 ∧ scN3 d.ta d.tb d.devK d.devZ ≤ 0
      ∧ scN4 d.ta d.tb d.devA d.devZ ≤ 0 := by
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
  refine ⟨?_, ?_, ?_⟩
  · rw [← d.bridge_wgb]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hm1
  · have hle : (1/2 - d.ta - d.tb) * scN3 d.ta d.tb d.devK d.devZ ≤ 0 := by
      rw [← d.bridge_bfw]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hm3
    by_contra hcon
    push Not at hcon
    nlinarith [mul_pos htw hcon]
  · rw [← d.bridge_bfa]
    exact mul_nonpos_of_nonneg_of_nonpos htb.le hm4

/-- The corner determinant `{w,b,a}` in the scaled chart. -/
theorem bridge_detWBA :
    4 * d.tb * (1/2 - d.ta - d.tb) * d.detWBA
      = scEven d.ta d.tb d.devA d.devK d.devZ
        + 8 * d.tb * (1/2 - d.ta - d.tb) * (d.an * d.ap * d.bp * d.bq * d.wn * d.wq) := by
  have hX := d.parseval_p'
  have hY := d.parseval_q'
  have hZ := d.parseval_n'
  unfold detWBA scEven devA devK devZ
  linear_combination (-4*d.an^2*d.ta*d.wq^2 + 4*d.an^2*d.ta - 4*d.an^2*d.tb*d.wq^2 + 4*d.an^2*d.tb
      + 2*d.an^2*d.wq^2 - 2*d.an^2 + 4*d.ta*d.wn^2 + 4*d.ta*d.wq^2 - 4*d.ta + 4*d.tb*d.wn^2
      + 4*d.tb*d.wq^2 - 4*d.tb - 2*d.wn^2 - 2*d.wq^2 + 2) * hX
    + (-4*d.an^2*d.ap^2*d.ta - 4*d.an^2*d.tb + 2*d.an^2 + 4*d.ap^2*d.ta - 4*d.ap^2*d.tb
      + 4*d.tb - 2) * hY
    + (4*d.ap^2*d.bq^2*d.tb + 4*d.ap^2*d.ta - 4*d.ap^2*d.tb - 4*d.bq^2*d.tb + 4*d.tb - 2) * hZ

/-- The corner determinant `{w,b,e}` in the scaled chart. -/
theorem bridge_detWBE :
    4 * d.tb * (1/2 - d.ta - d.tb) * d.detWBE
      = scEven d.ta d.tb d.devA d.devK d.devZ
        - 8 * d.tb * (1/2 - d.ta - d.tb) * (d.an * d.ap * d.bp * d.bq * d.wn * d.wq) := by
  have hX := d.parseval_p'
  have hY := d.parseval_q'
  have hZ := d.parseval_n'
  unfold detWBE scEven devA devK devZ
  linear_combination (-4*d.an^2*d.ta*d.wq^2 + 4*d.an^2*d.ta - 4*d.an^2*d.tb*d.wq^2 + 4*d.an^2*d.tb
      + 2*d.an^2*d.wq^2 - 2*d.an^2 + 4*d.ta*d.wn^2 + 4*d.ta*d.wq^2 - 4*d.ta + 4*d.tb*d.wn^2
      + 4*d.tb*d.wq^2 - 4*d.tb - 2*d.wn^2 - 2*d.wq^2 + 2) * hX
    + (-4*d.an^2*d.ap^2*d.ta - 4*d.an^2*d.tb + 2*d.an^2 + 4*d.ap^2*d.ta - 4*d.ap^2*d.tb
      + 4*d.tb - 2) * hY
    + (4*d.ap^2*d.bq^2*d.tb + 4*d.ap^2*d.ta - 4*d.ap^2*d.tb - 4*d.bq^2*d.tb + 4*d.tb - 2) * hZ

/-- The square of the odd term in the scaled chart. -/
theorem bridge_omega_sq :
    (8 * d.tb * (1/2 - d.ta - d.tb) * (d.an * d.ap * d.bp * d.bq * d.wn * d.wq)) ^ 2
      = scTheta d.ta d.tb d.devA d.devK d.devZ := by
  have hX := d.parseval_p'
  have hY := d.parseval_q'
  have hZ := d.parseval_n'
  unfold scTheta devA devK devZ
  linear_combination (64*d.an^2*d.ap^2*d.bq^2*d.ta^2*d.tb*d.wn^2*d.wq^2
      + 128*d.an^2*d.ap^2*d.bq^2*d.ta*d.tb^2*d.wn^2*d.wq^2
      - 64*d.an^2*d.ap^2*d.bq^2*d.ta*d.tb*d.wn^2*d.wq^2
      + 64*d.an^2*d.ap^2*d.bq^2*d.tb^3*d.wn^2*d.wq^2
      - 64*d.an^2*d.ap^2*d.bq^2*d.tb^2*d.wn^2*d.wq^2
      + 16*d.an^2*d.ap^2*d.bq^2*d.tb*d.wn^2*d.wq^2) * hX
    + (64*d.an^2*d.ap^4*d.bq^2*d.ta^2*d.tb*d.wn^2 + 64*d.an^2*d.ap^4*d.bq^2*d.ta*d.tb^2*d.wn^2
      - 32*d.an^2*d.ap^4*d.bq^2*d.ta*d.tb*d.wn^2 - 32*d.an^2*d.ap^2*d.bq^2*d.ta*d.tb*d.wn^2
      - 32*d.an^2*d.ap^2*d.bq^2*d.tb^2*d.wn^2 + 16*d.an^2*d.ap^2*d.bq^2*d.tb*d.wn^2) * hY
    + (64*d.an^2*d.ap^4*d.bq^4*d.ta*d.tb^2 - 32*d.an^2*d.ap^4*d.bq^2*d.ta*d.tb
      - 32*d.an^2*d.ap^2*d.bq^4*d.tb^2 + 16*d.an^2*d.ap^2*d.bq^2*d.tb) * hZ

/-- **THE DETERMINANT BRANCH OF THE LOCAL KILL.**  In the small tube, the three
block orbits and the two corner determinants cannot all fail. -/
theorem detBranch_empty (h : d.InTubeSmall)
    (h1 : ¬ d.gapWGB.PosDef) (h3 : ¬ d.gapBFW.PosDef) (h4 : ¬ d.gapBFA.PosDef)
    (h5 : d.detWBA ≤ 0) (h6 : d.detWBE ≤ 0) : False := by
  have hta := d.ta_pos
  have htb := d.tb_pos
  have htw : 0 < 1/2 - d.ta - d.tb := d.tw_pos
  obtain ⟨hN1, hN3, hN4⟩ := d.blocks_fail_scaled h.inTube h1 h3 h4
  have hE : 0 ≤ scE d.ta d.tb d.devA d.devK d.devZ := by
    rw [scE_eq]
    have hfac : 0 ≤ 4 * d.tb * (1/2 - d.ta - d.tb) := by positivity
    have hA : scEven d.ta d.tb d.devA d.devK d.devZ
        + 8 * d.tb * (1/2 - d.ta - d.tb) * (d.an * d.ap * d.bp * d.bq * d.wn * d.wq) ≤ 0 := by
      rw [← d.bridge_detWBA]
      exact mul_nonpos_of_nonneg_of_nonpos hfac h5
    have hB : scEven d.ta d.tb d.devA d.devK d.devZ
        - 8 * d.tb * (1/2 - d.ta - d.tb) * (d.an * d.ap * d.bp * d.bq * d.wn * d.wq) ≤ 0 := by
      rw [← d.bridge_detWBE]
      exact mul_nonpos_of_nonneg_of_nonpos hfac h6
    have hprod := mul_nonneg_of_nonpos_of_nonpos hA hB
    have hsq := d.bridge_omega_sq
    nlinarith [hprod, hsq]
  exact scDet_empty hta h.ta_le htb h.tb_le h.devA_le h.devK_le h.devZ_le hN1 hN3 hN4 hE

/-- **THE SMALL TUBE IS TIE-FREE.**  Every member of the Klein-symmetric family
with `ta, tb <= 1/100` and deviations at most `1/10` has a strict orbit. -/
theorem orbitStrict_of_inTubeSmall (h : d.InTubeSmall) : d.OrbitStrict := by
  by_contra hcon
  unfold OrbitStrict at hcon
  push Not at hcon
  obtain ⟨h1, -, h3, h4, h5, h6, -, -⟩ := hcon
  exact d.detBranch_empty h h1 h3 h4 (d.detWBA_nonpos_of_blocks_fail h.inTube h1 h3 h4 h5)
    (d.detWBE_nonpos_of_blocks_fail h.inTube h1 h3 h4 h6)

/-- The small tube has no tie. -/
theorem not_isTie_of_inTubeSmall (h : d.InTubeSmall) : ¬ IsTie d.design :=
  d.not_isTie_of_orbitStrict (d.orbitStrict_of_inTubeSmall h)

end SymmetricCollapseData

end Gtz
