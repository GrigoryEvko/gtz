/-
# The sharp five-three hat in canonical rank-two class coordinates

The `(1,2,2)` class orientation is carried by two signs.  Instead of
reorienting the vectors, insert those signs into the scalar Cramer parameters
`b` and `g`.  Their squares leave the diagonal Gram data unchanged and their
product gives the required negative beta-gamma pairing.  The landed inverse
readings then transport entrywise through `totalGapHat_apply`.

All formulas below are division-free.  In particular, they introduce no
choice of orientation into the eventual squared commutator identity.
-/
import Gtz.Wave.FiveThreeSharpTotalGapClass
import Gtz.Wave.ChartPairDualityExchange

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4096

namespace Gtz

open Matrix

/-- A cleared inverse reading transports through the co-weighted hat without
division. -/
theorem scale_mul_totalGapHat_of_scale_mul_reading_eq
    {m k : ℕ} (design : WeightedDesign m k) (left right : Fin m)
    (scale rhs : ℝ)
    (hreading : scale *
        (design.atom left ⬝ᵥ ((totalGap design)⁻¹ *ᵥ design.atom right)) = rhs) :
    scale * totalGapHat design left right
      = coRoot design left * coRoot design right * rhs := by
  rw [totalGapHat_apply]
  calc
    scale * (coRoot design left * coRoot design right
        * (design.atom left ⬝ᵥ ((totalGap design)⁻¹ *ᵥ design.atom right)))
        = coRoot design left * coRoot design right
            * (scale * (design.atom left ⬝ᵥ
                ((totalGap design)⁻¹ *ᵥ design.atom right))) := by ring
    _ = coRoot design left * coRoot design right * rhs := by rw [hreading]

/-- **THE SIX SHARP-HAT CLASS READINGS, DIVISION-FREE.**

The two signs are the canonical orientation signs.  Writing them into the
scalar parameters `signBeta*b` and `signGamma*g` makes the actual three class
representatives satisfy the canonical Gram hypotheses.  Consequently every
entry of the co-weighted hat on the three representatives has the displayed
cleared formula. -/
theorem totalGapHat_classRepresentative_readings
    (design : WeightedDesign 5 2) (htie : IsTie design)
    (relabel : Equiv.Perm (Fin 5))
    (hbeta : tieClass design (relabel 1) = {relabel 1, relabel 2})
    (hgamma : tieClass design (relabel 3) = {relabel 3, relabel 4})
    (a b g signBeta signGamma : ℝ)
    (ha2 : a^2 = selectionAlphaClassExcess design relabel)
    (hb2 : b^2 = selectionBetaClassExcess design relabel)
    (hg2 : g^2 = selectionGammaClassExcess design relabel)
    (hsBeta : signBeta^2 = 1) (hsGamma : signGamma^2 = 1)
    (hAB : signBeta * selectionAlphaBetaPairing design relabel = a*b)
    (hAG : signGamma * selectionAlphaGammaPairing design relabel = a*g)
    (hBG : signBeta*signGamma*selectionBetaGammaPairing design relabel = -(b*g)) :
    let alpha := relabel 0
    let beta := relabel 1
    let gamma := relabel 3
    let scale := a^2*(16*b^2*g^2-1)
    scale * totalGapHat design alpha alpha
        = coRoot design alpha * coRoot design alpha
            * (16*a^2*b^2*g^2-a^2-2*b^2-2*g^2-1)
      ∧ scale * totalGapHat design alpha beta
        = coRoot design alpha * coRoot design beta
            * (a*(signBeta*b)*(4*g^2+1))
      ∧ scale * totalGapHat design alpha gamma
        = coRoot design alpha * coRoot design gamma
            * (a*(signGamma*g)*(4*b^2+1))
      ∧ scale * totalGapHat design beta beta
        = coRoot design beta * coRoot design beta
            * (a^2*(8*b^2*g^2-1))
      ∧ scale * totalGapHat design beta gamma
        = coRoot design beta * coRoot design gamma
            * (-(2*a^2*(signBeta*b)*(signGamma*g)))
      ∧ scale * totalGapHat design gamma gamma
        = coRoot design gamma * coRoot design gamma
            * (a^2*(8*b^2*g^2-1)) := by
  dsimp only
  let alphaVec := design.atom (relabel 0)
  let betaVec := design.atom (relabel 1)
  let gammaVec := design.atom (relabel 3)
  have hAA : alphaVec ⬝ᵥ alphaVec = 1 + a^2 := by
    dsimp only [alphaVec]
    rw [← leverageOf_eq_dotProduct]
    dsimp only [selectionAlphaClassExcess] at ha2
    linarith
  have hBBraw : betaVec ⬝ᵥ betaVec = 1 + b^2 := by
    dsimp only [betaVec]
    rw [← leverageOf_eq_dotProduct]
    dsimp only [selectionBetaClassExcess] at hb2
    linarith
  have hGGraw : gammaVec ⬝ᵥ gammaVec = 1 + g^2 := by
    dsimp only [gammaVec]
    rw [← leverageOf_eq_dotProduct]
    dsimp only [selectionGammaClassExcess] at hg2
    linarith
  have hBB : betaVec ⬝ᵥ betaVec = 1 + (signBeta*b)^2 := by
    rw [hBBraw, mul_pow, hsBeta, one_mul]
  have hGG : gammaVec ⬝ᵥ gammaVec = 1 + (signGamma*g)^2 := by
    rw [hGGraw, mul_pow, hsGamma, one_mul]
  have hABraw : alphaVec ⬝ᵥ betaVec = a*(signBeta*b) := by
    have hpair : signBeta * (alphaVec ⬝ᵥ betaVec) = a*b := by
      simpa only [alphaVec, betaVec, selectionAlphaBetaPairing] using hAB
    calc
      alphaVec ⬝ᵥ betaVec = signBeta^2 * (alphaVec ⬝ᵥ betaVec) := by rw [hsBeta, one_mul]
      _ = signBeta * (signBeta * (alphaVec ⬝ᵥ betaVec)) := by ring
      _ = signBeta * (a*b) := by rw [hpair]
      _ = a*(signBeta*b) := by ring
  have hAGraw : alphaVec ⬝ᵥ gammaVec = a*(signGamma*g) := by
    have hpair : signGamma * (alphaVec ⬝ᵥ gammaVec) = a*g := by
      simpa only [alphaVec, gammaVec, selectionAlphaGammaPairing] using hAG
    calc
      alphaVec ⬝ᵥ gammaVec = signGamma^2 * (alphaVec ⬝ᵥ gammaVec) := by
        rw [hsGamma, one_mul]
      _ = signGamma * (signGamma * (alphaVec ⬝ᵥ gammaVec)) := by ring
      _ = signGamma * (a*g) := by rw [hpair]
      _ = a*(signGamma*g) := by ring
  have hBGraw : betaVec ⬝ᵥ gammaVec = -((signBeta*b)*(signGamma*g)) := by
    have hpair : signBeta*signGamma*(betaVec ⬝ᵥ gammaVec) = -(b*g) := by
      simpa only [betaVec, gammaVec, selectionBetaGammaPairing] using hBG
    calc
      betaVec ⬝ᵥ gammaVec
          = (signBeta*signGamma)^2 * (betaVec ⬝ᵥ gammaVec) := by
              rw [mul_pow, hsBeta, hsGamma, one_mul]
              ring
      _ = (signBeta*signGamma)
          * (signBeta*signGamma*(betaVec ⬝ᵥ gammaVec)) := by ring
      _ = (signBeta*signGamma) * (-(b*g)) := by rw [hpair]
      _ = -((signBeta*b)*(signGamma*g)) := by ring
  have hunit := isUnit_det_selectionClassTotalGap_of_twoTwoOne
    design htie relabel hbeta hgamma
  have hread := selectionClassTotalGap_inverse_readings
    alphaVec betaVec gammaVec a (signBeta*b) (signGamma*g)
    hAA hBB hGG hABraw hAGraw hBGraw hunit
  dsimp only at hread
  rw [← totalGap_eq_selectionClassTotalGap_of_twoTwoOne
    design htie relabel hbeta hgamma] at hread
  simp only [mul_pow, hsBeta, hsGamma, one_mul] at hread
  obtain ⟨haa, hab, hag, hbb, hbg, hgg⟩ := hread
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact scale_mul_totalGapHat_of_scale_mul_reading_eq
      design (relabel 0) (relabel 0) _ _ haa
  · apply scale_mul_totalGapHat_of_scale_mul_reading_eq
      design (relabel 0) (relabel 1)
    exact hab
  · apply scale_mul_totalGapHat_of_scale_mul_reading_eq
      design (relabel 0) (relabel 3)
    exact hag
  · apply scale_mul_totalGapHat_of_scale_mul_reading_eq
      design (relabel 1) (relabel 1)
    exact hbb
  · apply scale_mul_totalGapHat_of_scale_mul_reading_eq
      design (relabel 1) (relabel 3)
    exact hbg
  · apply scale_mul_totalGapHat_of_scale_mul_reading_eq
      design (relabel 3) (relabel 3)
    exact hgg

/-- **THE THREE OFF-DIAGONAL SHARP-HAT SQUARES HAVE NO ORIENTATION DEBT.**

Squaring the previous formulas spends only `signBeta^2 = signGamma^2 = 1`
and `coRoot^2 = 1-t`.  These are the entries used by the squared dead-row
commutator obstruction. -/
theorem totalGapHat_classRepresentative_offdiag_sq
    (design : WeightedDesign 5 2) (htie : IsTie design)
    (relabel : Equiv.Perm (Fin 5))
    (hbeta : tieClass design (relabel 1) = {relabel 1, relabel 2})
    (hgamma : tieClass design (relabel 3) = {relabel 3, relabel 4})
    (a b g signBeta signGamma : ℝ)
    (ha2 : a^2 = selectionAlphaClassExcess design relabel)
    (hb2 : b^2 = selectionBetaClassExcess design relabel)
    (hg2 : g^2 = selectionGammaClassExcess design relabel)
    (hsBeta : signBeta^2 = 1) (hsGamma : signGamma^2 = 1)
    (hAB : signBeta * selectionAlphaBetaPairing design relabel = a*b)
    (hAG : signGamma * selectionAlphaGammaPairing design relabel = a*g)
    (hBG : signBeta*signGamma*selectionBetaGammaPairing design relabel = -(b*g)) :
    let alpha := relabel 0
    let beta := relabel 1
    let gamma := relabel 3
    let scale := a^2*(16*b^2*g^2-1)
    (scale * totalGapHat design alpha beta)^2
        = (1-design.weight alpha)*(1-design.weight beta)
            * (a*b*(4*g^2+1))^2
      ∧ (scale * totalGapHat design alpha gamma)^2
        = (1-design.weight alpha)*(1-design.weight gamma)
            * (a*g*(4*b^2+1))^2
      ∧ (scale * totalGapHat design beta gamma)^2
        = (1-design.weight beta)*(1-design.weight gamma)
            * (2*a^2*b*g)^2 := by
  dsimp only
  obtain ⟨_haa, hab, hag, _hbb, hbg, _hgg⟩ :=
    totalGapHat_classRepresentative_readings design htie relabel hbeta hgamma
      a b g signBeta signGamma ha2 hb2 hg2 hsBeta hsGamma hAB hAG hBG
  have habSq := congrArg (fun value : ℝ => value^2) hab
  have hagSq := congrArg (fun value : ℝ => value^2) hag
  have hbgSq := congrArg (fun value : ℝ => value^2) hbg
  refine ⟨?_, ?_, ?_⟩
  · calc
      (a^2*(16*b^2*g^2-1) * totalGapHat design (relabel 0) (relabel 1))^2
          = (coRoot design (relabel 0) * coRoot design (relabel 1)
              * (a*(signBeta*b)*(4*g^2+1)))^2 := habSq
      _ = (1-design.weight (relabel 0))*(1-design.weight (relabel 1))
            * (a*b*(4*g^2+1))^2 := by
          simp only [mul_pow, coRoot_sq design (by norm_num), hsBeta, one_mul]
  · calc
      (a^2*(16*b^2*g^2-1) * totalGapHat design (relabel 0) (relabel 3))^2
          = (coRoot design (relabel 0) * coRoot design (relabel 3)
              * (a*(signGamma*g)*(4*b^2+1)))^2 := hagSq
      _ = (1-design.weight (relabel 0))*(1-design.weight (relabel 3))
            * (a*g*(4*b^2+1))^2 := by
          simp only [mul_pow, coRoot_sq design (by norm_num), hsGamma, one_mul]
  · calc
      (a^2*(16*b^2*g^2-1) * totalGapHat design (relabel 1) (relabel 3))^2
          = (coRoot design (relabel 1) * coRoot design (relabel 3)
              * (-(2*a^2*(signBeta*b)*(signGamma*g))))^2 := hbgSq
      _ = (1-design.weight (relabel 1))*(1-design.weight (relabel 3))
            * (2*a^2*b*g)^2 := by
          simp only [mul_pow, neg_sq, coRoot_sq design (by norm_num), hsBeta,
            hsGamma, one_mul]

/-- Every canonical `(1,2,2)` rank-two tie therefore admits positive class
coordinates in which the three off-diagonal square formulas hold.  The signs
have disappeared from the conclusion. -/
theorem exists_totalGapHat_classRepresentative_offdiag_sq
    (design : WeightedDesign 5 2) (htie : IsTie design)
    (relabel : Equiv.Perm (Fin 5))
    (halpha : tieClass design (relabel 0) = {relabel 0})
    (hbeta : tieClass design (relabel 1) = {relabel 1, relabel 2})
    (hgamma : tieClass design (relabel 3) = {relabel 3, relabel 4}) :
    ∃ a b g : ℝ,
      0 < a ∧ 0 < b ∧ 0 < g
        ∧ a^2+b^2+g^2+1 = 4*a^2*b^2*g^2
        ∧ (let alpha := relabel 0
           let beta := relabel 1
           let gamma := relabel 3
           let scale := a^2*(16*b^2*g^2-1)
           (scale * totalGapHat design alpha beta)^2
                = (1-design.weight alpha)*(1-design.weight beta)
                    * (a*b*(4*g^2+1))^2
             ∧ (scale * totalGapHat design alpha gamma)^2
                = (1-design.weight alpha)*(1-design.weight gamma)
                    * (a*g*(4*b^2+1))^2
             ∧ (scale * totalGapHat design beta gamma)^2
                = (1-design.weight beta)*(1-design.weight gamma)
                    * (2*a^2*b*g)^2) := by
  obtain ⟨a, b, g, signBeta, signGamma, ha, hb, hg, ha2, hb2, hg2,
      hchart, hsBeta, hsGamma, hAB, hAG, hBG⟩ :=
    exists_selectionCanonicalClass_orientation
      design htie relabel halpha hbeta hgamma
  refine ⟨a, b, g, ha, hb, hg, hchart, ?_⟩
  exact totalGapHat_classRepresentative_offdiag_sq
    design htie relabel hbeta hgamma a b g signBeta signGamma
      ha2 hb2 hg2 hsBeta hsGamma hAB hAG hBG

end Gtz
