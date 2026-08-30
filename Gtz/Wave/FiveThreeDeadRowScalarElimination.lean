/-
# Pure scalar elimination for the first dead moving row

With `nu0 = nu1 = 0`, the raw `(0,1)` commutator entry is linear in
`nu2,...,nu7`.  The five cleared diagonal equations determine that linear
functional even though one multiplier direction remains free.  This module
replays an exact polynomial linear-combination certificate for the resulting
closed form.
-/
import Gtz.Wave.FiveThreeRawStationaryReindex
import Gtz.Wave.FiveThreeDeadRowCommSquare

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 30000

namespace Gtz

/-- The raw canonical `(0,1)` commutator expression when `nu0=nu1=0`. -/
noncomputable def fiveThreeDeadRowLinearComm
    (a b g c0 c1 nu2 nu3 nu4 nu5 nu6 : ℝ) : ℝ :=
  b * (2*a^2*c1^2*g^2*(nu2+nu3)
      - 2*c0^2*g^2*(nu4+nu5) + c0^2*nu6) / (a*c0*c1)

/-- The common nonzero clearing factor of the elimination certificate. -/
noncomputable def fiveThreeDeadRowEliminationScale
    (a b g c0 c1 : ℝ) : ℝ :=
  10*a^3*b*c0*c1*(8*b^2*g^2-1)*(8*b^2*g^2+1)

/-- The numerator left after eliminating the multiplier fiber. -/
noncomputable def fiveThreeDeadRowEliminatedNumerator
    (a b g c0 c1 c2 c3 c4 : ℝ) : ℝ :=
  c0^2*(2*b^2+1)
    * (32*a^2*b^4*c1^2*g^4 - 32*a^2*b^4*c2^2*g^4
      + 4*a^2*b^2*c3^2*g^2 + 4*a^2*b^2*c4^2*g^2
      - a^2*c1^2 + 8*b^2*c0^2*g^4 - b^2*c0^2)

noncomputable def fiveThreeDeadRowEliminatedComm
    (a b g c0 c1 c2 c3 c4 : ℝ) : ℝ :=
  fiveThreeDeadRowEliminatedNumerator a b g c0 c1 c2 c3 c4
    / fiveThreeDeadRowEliminationScale a b g c0 c1

/-- **THE FIVE DIAGONAL ROWS ELIMINATE THE DEAD-ROW COMMUTATOR.** -/
theorem fiveThreeDeadRowLinearComm_eq_eliminated
    {a b g c0 c1 c2 c3 c4 nu2 nu3 nu4 nu5 nu6 nu7 : ℝ}
    (hc0 : c0 ≠ 0) (hc1 : c1 ≠ 0)
    (hscale : fiveThreeDeadRowEliminationScale a b g c0 c1 ≠ 0)
    (h0 : 20*a^2*b^2*g^2*(nu2+nu3) = c0^2)
    (h1 : 20*b^2*g^2*(nu4+nu5)+5*nu6 = c1^2)
    (h2 : 20*b^2*g^2*(nu4+nu5)+5*g^2*(nu2+nu3)+5*nu7 = c2^2)
    (h3 : 20*b^2*g^2*(nu6+nu7)+5*b^2*nu2+5*nu4 = c3^2)
    (h4 : 20*b^2*g^2*(nu6+nu7)+5*b^2*nu3+5*nu5 = c4^2) :
    fiveThreeDeadRowLinearComm a b g c0 c1 nu2 nu3 nu4 nu5 nu6
      = fiveThreeDeadRowEliminatedComm a b g c0 c1 c2 c3 c4 := by
  let k0 := 64*a^2*b^4*c1^2*g^4 - a^2*c1^2
    + 16*b^4*c0^2*g^4 - 2*b^4*c0^2 + 8*b^2*c0^2*g^4 - b^2*c0^2
  let k1 := 2*a^2*b^2*c0^2*(32*b^4*g^4-16*b^2*g^4-1)
  let k2 := -(32*a^2*b^4*c0^2*g^4*(2*b^2+1))
  let k3 := 4*a^2*b^2*c0^2*g^2*(2*b^2+1)
  let k4 := 4*a^2*b^2*c0^2*g^2*(2*b^2+1)
  have hproduct : fiveThreeDeadRowEliminationScale a b g c0 c1
        * fiveThreeDeadRowLinearComm a b g c0 c1 nu2 nu3 nu4 nu5 nu6
      = fiveThreeDeadRowEliminatedNumerator a b g c0 c1 c2 c3 c4 := by
    dsimp only [fiveThreeDeadRowEliminationScale, fiveThreeDeadRowLinearComm,
      fiveThreeDeadRowEliminatedNumerator]
    field_simp [hc0, hc1]
    linear_combination k0*h0 + k1*h1 + k2*h2 + k3*h3 + k4*h4
  apply mul_left_cancel₀ hscale
  rw [fiveThreeDeadRowEliminatedComm]
  calc
    fiveThreeDeadRowEliminationScale a b g c0 c1
          * fiveThreeDeadRowLinearComm a b g c0 c1 nu2 nu3 nu4 nu5 nu6
        = fiveThreeDeadRowEliminatedNumerator a b g c0 c1 c2 c3 c4 := hproduct
    _ = fiveThreeDeadRowEliminationScale a b g c0 c1
          * (fiveThreeDeadRowEliminatedNumerator a b g c0 c1 c2 c3 c4
            / fiveThreeDeadRowEliminationScale a b g c0 c1) := by
          field_simp

/-- The elimination scale is positive on the classified open surface. -/
theorem fiveThreeDeadRowEliminationScale_pos
    {a b g c0 c1 : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hg : 0 < g) (hc0 : 0 < c0) (hc1 : 0 < c1)
    (hchart : a^2+b^2+g^2+1 = 4*a^2*b^2*g^2) :
    0 < fiveThreeDeadRowEliminationScale a b g c0 c1 := by
  have haSq : 0 < a^2 := sq_pos_of_pos ha
  have hfactor : 0 < 8*b^2*g^2-1 := by
    have hidentity : a^2*(8*b^2*g^2-2) = 2*b^2+2*g^2+2 := by
      nlinarith
    by_contra hnot
    push Not at hnot
    have hnonpos : a^2*(8*b^2*g^2-2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos haSq.le (by linarith)
    nlinarith [sq_nonneg b, sq_nonneg g]
  have hplus : 0 < 8*b^2*g^2+1 := by positivity
  rw [fiveThreeDeadRowEliminationScale]
  positivity

/-- The inner polynomial of the eliminated numerator. -/
noncomputable def fiveThreeDeadRowQ
    (A B G C0 C1 C2 C34 : ℝ) : ℝ :=
  32*A*B^2*C1*G^2 - 32*A*B^2*C2*G^2
    + 4*A*B*C34*G - A*C1 + 8*B*C0*G^2 - B*C0

/-- The squared clearing denominator in squared variables. -/
noncomputable def fiveThreeDeadRowSqDen
    (A B G C0 C1 : ℝ) : ℝ :=
  100*A^3*B*C0*C1*(8*B*G-1)^2*(8*B*G+1)^2

/-- The eliminated commutator square written only in squared variables. -/
noncomputable def fiveThreeDeadRowEliminatedCommSq
    (A B G C0 C1 C2 C3 C4 : ℝ) : ℝ :=
  (C0*(2*B+1)*fiveThreeDeadRowQ A B G C0 C1 C2 (C3+C4))^2 /
    fiveThreeDeadRowSqDen A B G C0 C1

/-- Squaring the eliminated expression gives the squared-variable form. -/
theorem fiveThreeDeadRowEliminatedComm_sq
    (a b g c0 c1 c2 c3 c4 : ℝ) :
    fiveThreeDeadRowEliminatedComm a b g c0 c1 c2 c3 c4 ^ 2
      = fiveThreeDeadRowEliminatedCommSq
          (a^2) (b^2) (g^2) (c0^2) (c1^2) (c2^2) (c3^2) (c4^2) := by
  rw [fiveThreeDeadRowEliminatedComm, div_pow]
  simp only [fiveThreeDeadRowEliminatedNumerator,
    fiveThreeDeadRowEliminationScale, fiveThreeDeadRowEliminatedCommSq,
    fiveThreeDeadRowQ, fiveThreeDeadRowSqDen, mul_pow]
  ring

/-- The inner numerator polynomial after substituting the three class-weight
laws and `t0 + beta + gamma = 1`. -/
theorem fiveThreeDeadRowQ_weight_factor
    {t0 beta t1 : ℝ}
    (ht0 : t0 ≠ 0) (hbeta : beta ≠ 0)
    (hgamma : 1-t0-beta ≠ 0) :
    fiveThreeDeadRowQ
      ((1-t0)/(2*t0)) ((1-beta)/(2*beta))
      ((t0+beta)/(2*(1-t0-beta)))
      (1-t0) (1-t1) (1-beta+t1) (1+t0+beta)
      = (t0-1)*(t1-beta)
          *(t0*beta-2*t0+beta^2-beta)
          *(3*t0*beta-2*t0+3*beta^2-3*beta)
        / (2*t0*beta^2*(t0+beta-1)^2) := by
  have hgammaFlip : t0+beta-1 ≠ 0 := by
    intro hzero
    apply hgamma
    linarith
  rw [fiveThreeDeadRowQ]
  field_simp [ht0, hbeta, hgamma, hgammaFlip]
  ring

/-- The squared clearing denominator under the same substitution. -/
theorem fiveThreeDeadRowSqDen_weight_factor
    {t0 beta t1 : ℝ}
    (ht0 : t0 ≠ 0) (hbeta : beta ≠ 0)
    (hgamma : 1-t0-beta ≠ 0) :
    fiveThreeDeadRowSqDen
      ((1-t0)/(2*t0)) ((1-beta)/(2*beta))
      ((t0+beta)/(2*(1-t0-beta))) (1-t0) (1-t1)
      = 25*(t0-1)^4*(beta-1)*(t1-1)
          *(t0*beta-2*t0+beta^2-beta)^2
          *(3*t0*beta-2*t0+3*beta^2-3*beta)^2
        / (4*t0^3*beta^5*(t0+beta-1)^4) := by
  have hgammaFlip : t0+beta-1 ≠ 0 := by
    intro hzero
    apply hgamma
    linarith
  rw [fiveThreeDeadRowSqDen]
  field_simp [ht0, hbeta, hgamma, hgammaFlip]
  ring

/-- The two factored polynomials cancel before any expansion. -/
theorem fiveThreeDeadRow_factored_cancel
    {t0 beta t1 p q : ℝ}
    (ht0 : t0 ≠ 0) (hbeta : beta ≠ 0)
    (ht0one : t0-1 ≠ 0) (hbetaone : beta-1 ≠ 0)
    (ht1one : t1-1 ≠ 0) (hgamma : t0+beta-1 ≠ 0)
    (hp : p ≠ 0) (hq : q ≠ 0) :
    (((1-t0)*(1/beta)
        * ((t0-1)*(t1-beta)*p*q
          / (2*t0*beta^2*(t0+beta-1)^2)))^2
      / (25*(t0-1)^4*(beta-1)*(t1-1)*p^2*q^2
        / (4*t0^3*beta^5*(t0+beta-1)^4)))
      = t0*(beta-t1)^2 / (25*beta*(beta-1)*(t1-1)) := by
  field_simp [ht0, hbeta, ht0one, hbetaone, ht1one, hgamma, hp, hq]
  ring

/-- **THE CLASS-WEIGHT LAWS REDUCE THE ELIMINATED SQUARE TO THE CANONICAL
WEIGHT FORMULA.** -/
theorem fiveThreeDeadRowEliminatedCommSq_eq_weight
    {A B G C0 C1 C2 C3 C4 t0 t1 t2 t3 t4 : ℝ}
    (ht0 : 0 < t0) (ht1 : 0 < t1) (ht2 : 0 < t2)
    (ht3 : 0 < t3) (ht4 : 0 < t4)
    (hsum : t0+t1+t2+t3+t4 = 1)
    (hA : (2*A+1)*t0 = 1)
    (hB : (2*B+1)*(t1+t2) = 1)
    (hG : (2*G+1)*(t3+t4) = 1)
    (hC0 : C0 = 1-t0) (hC1 : C1 = 1-t1)
    (hC2 : C2 = 1-t2) (hC3 : C3 = 1-t3) (hC4 : C4 = 1-t4) :
    fiveThreeDeadRowEliminatedCommSq A B G C0 C1 C2 C3 C4
      = fiveThreeDeadRowCommSquare t0 t1 t2 := by
  have ht12 : 0 < t1+t2 := add_pos ht1 ht2
  have ht34 : 0 < t3+t4 := add_pos ht3 ht4
  have hgammaTotal : t3+t4 = 1-t0-(t1+t2) := by linarith
  have hgammaPos : 0 < 1-t0-(t1+t2) := by linarith
  have hA' : A = (1-t0)/(2*t0) := by
    rw [eq_div_iff (by positivity : 2*t0 ≠ 0)]
    nlinarith [hA]
  have hB' : B = (1-(t1+t2))/(2*(t1+t2)) := by
    rw [eq_div_iff (by positivity : 2*(t1+t2) ≠ 0)]
    nlinarith [hB]
  have hG' : G = (t0+(t1+t2))/(2*(1-t0-(t1+t2))) := by
    rw [eq_div_iff (by positivity : 2*(1-t0-(t1+t2)) ≠ 0)]
    nlinarith [hG]
  have hC34 : C3+C4 = 1+t0+(t1+t2) := by
    rw [hC3, hC4]
    linarith
  have hQ : fiveThreeDeadRowQ A B G C0 C1 C2 (C3+C4)
      = (t0-1)*(t1-(t1+t2))
          *(t0*(t1+t2)-2*t0+(t1+t2)^2-(t1+t2))
          *(3*t0*(t1+t2)-2*t0+3*(t1+t2)^2-3*(t1+t2))
        / (2*t0*(t1+t2)^2*(t0+(t1+t2)-1)^2) := by
    rw [hA', hB', hG', hC0, hC1, hC2, hC34]
    convert fiveThreeDeadRowQ_weight_factor
      (t0 := t0) (beta := t1+t2) (t1 := t1)
      ht0.ne' ht12.ne' hgammaPos.ne' using 1 <;> ring_nf
  have hDen : fiveThreeDeadRowSqDen A B G C0 C1
      = 25*(t0-1)^4*((t1+t2)-1)*(t1-1)
          *(t0*(t1+t2)-2*t0+(t1+t2)^2-(t1+t2))^2
          *(3*t0*(t1+t2)-2*t0+3*(t1+t2)^2-3*(t1+t2))^2
        / (4*t0^3*(t1+t2)^5*(t0+(t1+t2)-1)^4) := by
    rw [hA', hB', hG', hC0, hC1]
    exact fiveThreeDeadRowSqDen_weight_factor
      (t0 := t0) (beta := t1+t2) (t1 := t1)
      ht0.ne' ht12.ne' hgammaPos.ne'
  have ht1lt : t1 < 1 := by linarith
  have ht12lt : t1+t2 < 1 := by linarith
  have ht0lt : t0 < 1 := by linarith
  have hBfactor : 2*B+1 = 1/(t1+t2) := by
    rw [eq_div_iff ht12.ne']
    nlinarith [hB]
  have hp : t0*(t1+t2)-2*t0+(t1+t2)^2-(t1+t2) ≠ 0 := by
    have hpneg : t0*(t1+t2)-2*t0+(t1+t2)^2-(t1+t2) < 0 := by
      nlinarith [mul_pos ht12 hgammaPos]
    exact hpneg.ne
  have hq : 3*t0*(t1+t2)-2*t0+3*(t1+t2)^2-3*(t1+t2) ≠ 0 := by
    have hqneg : 3*t0*(t1+t2)-2*t0+3*(t1+t2)^2-3*(t1+t2) < 0 := by
      nlinarith [mul_pos ht12 hgammaPos]
    exact hqneg.ne
  rw [fiveThreeDeadRowEliminatedCommSq, hQ, hDen, hC0, hBfactor]
  calc
    (((1 - t0) * (1 / (t1 + t2)) *
          ((t0 - 1) * (t1 - (t1 + t2)) *
              (t0 * (t1 + t2) - 2 * t0 + (t1 + t2) ^ 2 - (t1 + t2)) *
              (3 * t0 * (t1 + t2) - 2 * t0 + 3 * (t1 + t2) ^ 2 - 3 * (t1 + t2)) /
            (2 * t0 * (t1 + t2) ^ 2 * (t0 + (t1 + t2) - 1) ^ 2))) ^ 2 /
        (25 * (t0 - 1) ^ 4 * (t1 + t2 - 1) * (t1 - 1) *
              (t0 * (t1 + t2) - 2 * t0 + (t1 + t2) ^ 2 - (t1 + t2)) ^ 2 *
              (3 * t0 * (t1 + t2) - 2 * t0 + 3 * (t1 + t2) ^ 2 - 3 * (t1 + t2)) ^ 2 /
            (4 * t0 ^ 3 * (t1 + t2) ^ 5 * (t0 + (t1 + t2) - 1) ^ 4)))
        = t0*((t1+t2)-t1)^2 /
            (25*(t1+t2)*((t1+t2)-1)*(t1-1)) := by
          exact fiveThreeDeadRow_factored_cancel ht0.ne' ht12.ne'
            (by linarith : t0-1 ≠ 0) (by linarith : (t1+t2)-1 ≠ 0)
            (by linarith : t1-1 ≠ 0) (by linarith : t0+(t1+t2)-1 ≠ 0)
            hp hq
    _ = fiveThreeDeadRowCommSquare t0 t1 t2 := by
      rw [fiveThreeDeadRowCommSquare]
      congr 1 <;> ring

end Gtz
