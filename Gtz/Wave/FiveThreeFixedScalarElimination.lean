/-
# Scalar elimination of the four fixed five-three multipliers

The five cleared diagonal rows and two canonical commutator rows form a
rank-seven linear system.  Its one-dimensional kernel is the moving
checkerboard direction, so the four fixed coefficients are uniquely
determined.  This module eliminates the first fixed coefficient; the other
three are its member/class transports.
-/
import Gtz.Wave.FiveThreeMovingLiveness

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 30000

namespace Gtz

/-- Common clearing scale for the first fixed coefficient. -/
noncomputable def fiveThreeFixedEliminationScale
    (A B G C0 : ℝ) : ℝ :=
  10*A*C0*G*(2*A+1)*(8*B*G-1)*(8*B*G+1)

/-- The Cramer numerator for the fixed coefficient `nu4`. -/
noncomputable def fiveThreeFixedEliminatedNumerator
    (A B G C0 C1 C2 C3 C4 : ℝ) : ℝ :=
  C0*(4*A*G-1)
    *(32*A*B^2*C3*G^2 - 32*A*B^2*C4*G^2
      + 4*A*B*C1*G + 4*A*B*C2*G - A*C3
      + 8*B^2*C0*G - C0*G)

noncomputable def fiveThreeFixedEliminated
    (A B G C0 C1 C2 C3 C4 : ℝ) : ℝ :=
  fiveThreeFixedEliminatedNumerator A B G C0 C1 C2 C3 C4
    / fiveThreeFixedEliminationScale A B G C0

/-- **FIVE DIAGONALS PLUS TWO COMMUTATOR ROWS DETERMINE `nu4`.** -/
theorem fiveThreeFixed_eq_eliminated
    {A B G C0 C1 C2 C3 C4 : ℝ}
    {S R K U V P Q : ℝ}
    (hscale : fiveThreeFixedEliminationScale A B G C0 ≠ 0)
    (h0 : 20*A*B*G*S = C0)
    (h1 : 5*G*R+20*B*G*(U+V)+5*P = C1)
    (h2 : 5*G*(S-R)+20*B*G*(U+V)+5*Q = C2)
    (h3 : 5*B*K+5*U+20*B*G*(P+Q) = C3)
    (h4 : 5*B*(S-K)+5*V+20*B*G*(P+Q) = C4)
    (h03 : -2*A*B*C0*K+2*A*B*C3*S-2*B*C0*(P+Q)+C0*U = 0) :
    U = fiveThreeFixedEliminated A B G C0 C1 C2 C3 C4 := by
  let k0 := 32*A*B^2*C0*G^2 - 64*A*B^2*C3*G^2
    - 4*A*C0*G^2 + A*C3 - 8*B^2*C0*G + C0*G
  let k1 := 4*A*B*C0*G*(4*A*G-1)
  let k2 := 4*A*B*C0*G*(4*A*G-1)
  let k3 := 4*A*C0*G*(32*A*B^2*G^2-A+8*B^2*G)
  let k4 := -(32*A*B^2*C0*G^2*(4*A*G-1))
  let k03 := 10*A*G*(8*B*G-1)*(8*B*G+1)
  have hproduct : fiveThreeFixedEliminationScale A B G C0 * U
      = fiveThreeFixedEliminatedNumerator A B G C0 C1 C2 C3 C4 := by
    dsimp only [fiveThreeFixedEliminationScale,
      fiveThreeFixedEliminatedNumerator]
    linear_combination k0*h0+k1*h1+k2*h2+k3*h3+k4*h4+k03*h03
  apply mul_left_cancel₀ hscale
  rw [fiveThreeFixedEliminated]
  calc
    fiveThreeFixedEliminationScale A B G C0 * U
        = fiveThreeFixedEliminatedNumerator A B G C0 C1 C2 C3 C4 := hproduct
    _ = fiveThreeFixedEliminationScale A B G C0
          * (fiveThreeFixedEliminatedNumerator A B G C0 C1 C2 C3 C4
            / fiveThreeFixedEliminationScale A B G C0) := by field_simp

/-- The elimination scale is positive on the open class surface. -/
theorem fiveThreeFixedEliminationScale_pos
    {A B G C0 : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hG : 0 < G) (hC0 : 0 < C0)
    (hclass : A+B+G+1 = 4*A*B*G) :
    0 < fiveThreeFixedEliminationScale A B G C0 := by
  have hfactor : 0 < 8*B*G-1 := by
    have hidentity : A*(8*B*G-2) = 2*B+2*G+2 := by nlinarith
    by_contra hnot
    push Not at hnot
    have hnonpos : A*(8*B*G-2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hA.le (by linarith)
    nlinarith
  have hplus : 0 < 8*B*G+1 := by positivity
  rw [fiveThreeFixedEliminationScale]
  positivity

/-- The fixed numerator after substituting class weights and the total-weight
law.  The two nontrivial factors are the same strictly negative `p,q` that
occur in the moving dead-row calculation. -/
theorem fiveThreeFixedEliminatedNumerator_weight_factor
    {t0 beta t1 t4 : ℝ}
    (ht0 : t0 ≠ 0) (hbeta : beta ≠ 0)
    (hgamma : 1-t0-beta ≠ 0) :
    fiveThreeFixedEliminatedNumerator
      ((1-t0)/(2*t0)) ((1-beta)/(2*beta))
      ((t0+beta)/(2*(1-t0-beta)))
      (1-t0) (1-t1) (1-beta+t1) (t0+beta+t4) (1-t4)
      = -(t4*(t0-1)^2
          *(t0*beta-2*t0+beta^2-beta)
          *(3*t0*beta-2*t0+3*beta^2-3*beta))
        / (2*beta*t0^2*(t0+beta-1)^3) := by
  have hgammaFlip : t0+beta-1 ≠ 0 := by
    intro hzero
    apply hgamma
    linarith
  rw [fiveThreeFixedEliminatedNumerator]
  field_simp [ht0, hbeta, hgamma, hgammaFlip]
  ring

/-- The fixed elimination scale under the same substitution. -/
theorem fiveThreeFixedEliminationScale_weight_factor
    {t0 beta : ℝ}
    (ht0 : t0 ≠ 0) (hbeta : beta ≠ 0)
    (hgamma : 1-t0-beta ≠ 0) :
    fiveThreeFixedEliminationScale
      ((1-t0)/(2*t0)) ((1-beta)/(2*beta))
      ((t0+beta)/(2*(1-t0-beta))) (1-t0)
      = -(5*(t0+beta)*(t0-1)^2
          *(t0*beta-2*t0+beta^2-beta)
          *(3*t0*beta-2*t0+3*beta^2-3*beta))
        / (2*beta^2*t0^2*(t0+beta-1)^3) := by
  have hgammaFlip : t0+beta-1 ≠ 0 := by
    intro hzero
    apply hgamma
    linarith
  rw [fiveThreeFixedEliminationScale]
  field_simp [ht0, hbeta, hgamma, hgammaFlip]
  ring

/-- Cancellation of the common fixed-elimination factors. -/
theorem fiveThreeFixed_factored_cancel
    {t0 beta t4 p q : ℝ}
    (ht0 : t0 ≠ 0) (hbeta : beta ≠ 0)
    (ht0one : t0-1 ≠ 0) (hsum : t0+beta ≠ 0)
    (hgamma : t0+beta-1 ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0) :
    ((-(t4*(t0-1)^2*p*q)/(2*beta*t0^2*(t0+beta-1)^3))
      / (-(5*(t0+beta)*(t0-1)^2*p*q)
          /(2*beta^2*t0^2*(t0+beta-1)^3)))
      = beta*t4/(5*(t0+beta)) := by
  field_simp [ht0, hbeta, ht0one, hsum, hgamma, hp, hq]

/-- **THE CLASS-WEIGHT LAWS GIVE THE CLOSED POSITIVE FORMULA FOR `nu4`.** -/
theorem fiveThreeFixedEliminated_eq_weight
    {A B G C0 C1 C2 C3 C4 t0 t1 t2 t3 t4 : ℝ}
    (ht0 : 0 < t0) (ht1 : 0 < t1) (ht2 : 0 < t2)
    (ht3 : 0 < t3) (ht4 : 0 < t4)
    (hsum : t0+t1+t2+t3+t4 = 1)
    (hA : (2*A+1)*t0 = 1)
    (hB : (2*B+1)*(t1+t2) = 1)
    (hG : (2*G+1)*(t3+t4) = 1)
    (hC0 : C0 = 1-t0) (hC1 : C1 = 1-t1)
    (hC2 : C2 = 1-t2) (hC3 : C3 = 1-t3) (hC4 : C4 = 1-t4) :
    fiveThreeFixedEliminated A B G C0 C1 C2 C3 C4
      = t4*(t1+t2)/(5*(t0+t1+t2)) := by
  have ht12 : 0 < t1+t2 := add_pos ht1 ht2
  have ht34 : 0 < t3+t4 := add_pos ht3 ht4
  have ht012 : 0 < t0+t1+t2 := by positivity
  have hgamma : t3+t4 = 1-t0-(t1+t2) := by linarith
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
  have hC2' : C2 = 1-(t1+t2)+t1 := by rw [hC2]; ring
  have hC3' : C3 = t0+(t1+t2)+t4 := by rw [hC3]; linarith
  have hNum : fiveThreeFixedEliminatedNumerator A B G C0 C1 C2 C3 C4
      = -(t4*(t0-1)^2
          *(t0*(t1+t2)-2*t0+(t1+t2)^2-(t1+t2))
          *(3*t0*(t1+t2)-2*t0+3*(t1+t2)^2-3*(t1+t2)))
        / (2*(t1+t2)*t0^2*(t0+(t1+t2)-1)^3) := by
    rw [hA', hB', hG', hC0, hC1, hC2', hC3', hC4]
    exact fiveThreeFixedEliminatedNumerator_weight_factor
      ht0.ne' ht12.ne' hgammaPos.ne'
  have hDen : fiveThreeFixedEliminationScale A B G C0
      = -(5*(t0+(t1+t2))*(t0-1)^2
          *(t0*(t1+t2)-2*t0+(t1+t2)^2-(t1+t2))
          *(3*t0*(t1+t2)-2*t0+3*(t1+t2)^2-3*(t1+t2)))
        / (2*(t1+t2)^2*t0^2*(t0+(t1+t2)-1)^3) := by
    rw [hA', hB', hG', hC0]
    exact fiveThreeFixedEliminationScale_weight_factor
      ht0.ne' ht12.ne' hgammaPos.ne'
  have ht0lt : t0 < 1 := by linarith
  have hp : t0*(t1+t2)-2*t0+(t1+t2)^2-(t1+t2) ≠ 0 := by
    have hpneg : t0*(t1+t2)-2*t0+(t1+t2)^2-(t1+t2) < 0 := by
      nlinarith [mul_pos ht12 hgammaPos]
    exact hpneg.ne
  have hq : 3*t0*(t1+t2)-2*t0+3*(t1+t2)^2-3*(t1+t2) ≠ 0 := by
    have hqneg : 3*t0*(t1+t2)-2*t0+3*(t1+t2)^2-3*(t1+t2) < 0 := by
      nlinarith [mul_pos ht12 hgammaPos]
    exact hqneg.ne
  rw [fiveThreeFixedEliminated, hNum, hDen]
  convert fiveThreeFixed_factored_cancel ht0.ne' ht12.ne'
    (by linarith : t0-1 ≠ 0) (by positivity : t0+(t1+t2) ≠ 0)
    (by linarith : t0+(t1+t2)-1 ≠ 0) hp hq using 1 <;> ring

/-- The closed formula is strictly positive at every interior weight point. -/
theorem fiveThreeFixed_weight_formula_pos
    {t0 t1 t2 t4 : ℝ}
    (ht0 : 0 < t0) (ht1 : 0 < t1) (ht2 : 0 < t2) (ht4 : 0 < t4) :
    0 < t4*(t1+t2)/(5*(t0+t1+t2)) := by positivity

/-- One-shot scalar composition from the seven linear rows to the positive
weight formula. -/
theorem fiveThreeFixed_eq_weight_of_system
    {A B G C0 C1 C2 C3 C4 : ℝ}
    {S R K U V P Q : ℝ} {t0 t1 t2 t3 t4 : ℝ}
    (hApos : 0 < A) (hBpos : 0 < B) (hGpos : 0 < G) (hC0pos : 0 < C0)
    (hclass : A+B+G+1 = 4*A*B*G)
    (ht0 : 0 < t0) (ht1 : 0 < t1) (ht2 : 0 < t2)
    (ht3 : 0 < t3) (ht4 : 0 < t4)
    (hsum : t0+t1+t2+t3+t4 = 1)
    (hA : (2*A+1)*t0 = 1) (hB : (2*B+1)*(t1+t2) = 1)
    (hG : (2*G+1)*(t3+t4) = 1)
    (hC0 : C0 = 1-t0) (hC1 : C1 = 1-t1)
    (hC2 : C2 = 1-t2) (hC3 : C3 = 1-t3) (hC4 : C4 = 1-t4)
    (h0 : 20*A*B*G*S = C0)
    (h1 : 5*G*R+20*B*G*(U+V)+5*P = C1)
    (h2 : 5*G*(S-R)+20*B*G*(U+V)+5*Q = C2)
    (h3 : 5*B*K+5*U+20*B*G*(P+Q) = C3)
    (h4 : 5*B*(S-K)+5*V+20*B*G*(P+Q) = C4)
    (h03 : -2*A*B*C0*K+2*A*B*C3*S-2*B*C0*(P+Q)+C0*U = 0) :
    U = t4*(t1+t2)/(5*(t0+t1+t2)) := by
  have hscale := fiveThreeFixedEliminationScale_pos
    hApos hBpos hGpos hC0pos hclass
  exact (fiveThreeFixed_eq_eliminated hscale.ne'
    h0 h1 h2 h3 h4 h03).trans
      (fiveThreeFixedEliminated_eq_weight ht0 ht1 ht2 ht3 ht4 hsum
        hA hB hG hC0 hC1 hC2 hC3 hC4)

end Gtz
