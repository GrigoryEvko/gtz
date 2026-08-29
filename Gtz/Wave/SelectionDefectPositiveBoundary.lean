/-
# Closing the positive classified defect boundary up to zero moment

This module composes the extraction stack into one statement about an actual
raw five-atom defect object.  If its genuine plane shadow is a classified
rank-two tie, all five raw weights are positive, the full raw atoms are
primitive, and all distinct-label triple gap determinants are nonpositive, then the canonical
product amplitude is strictly below the spike share margin.  The zero-moment
case is included: there the two doubled-class refusals and the reciprocal
class-weight sum give the strict margin directly.
-/
import Gtz.Wave.SelectionAxisSignSymmetry
import Gtz.Wave.DefectBoundaryVacuity

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3200000

namespace Gtz

open Matrix

/-- Axis energy of the canonical singleton class. -/
noncomputable def selectionRawAlphaEnergy
    (atom : Fin 5 → (Fin 3 → ℝ)) (weight : Fin 5 → ℝ)
    (frame : AxisFrame) (relabel : Equiv.Perm (Fin 5)) : ℝ :=
  weight (relabel 0)*(atom (relabel 0) ⬝ᵥ frame.axis)^2

/-- Axis energy of the canonical beta pair class. -/
noncomputable def selectionRawBetaEnergy
    (atom : Fin 5 → (Fin 3 → ℝ)) (weight : Fin 5 → ℝ)
    (frame : AxisFrame) (relabel : Equiv.Perm (Fin 5)) : ℝ :=
  weight (relabel 1)*(atom (relabel 1) ⬝ᵥ frame.axis)^2
    + weight (relabel 2)*(atom (relabel 2) ⬝ᵥ frame.axis)^2

/-- Axis energy of the canonical gamma pair class. -/
noncomputable def selectionRawGammaEnergy
    (atom : Fin 5 → (Fin 3 → ℝ)) (weight : Fin 5 → ℝ)
    (frame : AxisFrame) (relabel : Equiv.Perm (Fin 5)) : ℝ :=
  weight (relabel 3)*(atom (relabel 3) ⬝ᵥ frame.axis)^2
    + weight (relabel 4)*(atom (relabel 4) ⬝ᵥ frame.axis)^2

/-- **THE POSITIVE CLASSIFIED DEFECT BOUNDARY FIRES STRICTLY.** -/
theorem exists_selectionDefect_momentMargin
    (atom : Fin 5 → (Fin 3 → ℝ)) (weight : Fin 5 → ℝ)
    (frame : AxisFrame) (sigma : ℝ)
    (hweightPos : ∀ label, 0 < weight label)
    (hweightSum : ∑ label, weight label = 1)
    (hparseval : ∑ label, weight label • atomMatrix (atom label)
      = 1 - sigma • atomMatrix frame.axis)
    (hprimitive : ∀ (keptLabel dropLabel : Fin 5) (ratio : ℝ),
      keptLabel ≠ dropLabel → atom dropLabel ≠ ratio • atom keptLabel)
    (hshadowTie : IsTie (selectionDefectShadowDesign atom weight frame sigma
      hweightPos hweightSum hparseval))
    (hclassCap : ∀ pivot : Fin 5,
      (tieClass (selectionDefectShadowDesign atom weight frame sigma
        hweightPos hweightSum hparseval) pivot).card ≤ 2)
    (hrefusal : DistinctTripleRefusal atom) :
    ∃ relabel : Equiv.Perm (Fin 5),
      ∃ a b g betaMemberSign gammaMemberSign betaClassSign gammaClassSign k : ℝ,
        0 < a ∧ 0 < b ∧ 0 < g
          ∧ betaMemberSign^2 = 1 ∧ gammaMemberSign^2 = 1
          ∧ betaClassSign^2 = 1 ∧ gammaClassSign^2 = 1
          ∧ selectionRawAlphaMoment weight
              (fun label => atom label ⬝ᵥ frame.axis) relabel
                / weight (relabel 0) = k*a
          ∧ selectionRawBetaMoment weight
              (fun label => atom label ⬝ᵥ frame.axis) relabel
                betaMemberSign betaClassSign
                / (weight (relabel 1)+weight (relabel 2)) = -(k*b)
          ∧ selectionRawGammaMoment weight
              (fun label => atom label ⬝ᵥ frame.axis) relabel
                gammaMemberSign gammaClassSign
                / (weight (relabel 3)+weight (relabel 4)) = -(k*g)
          ∧ k^2/2 < sigma-1/2
          ∧ spikeProductCrossCost
              (selectionRawAlphaEnergy atom weight frame relabel)
              (selectionRawBetaEnergy atom weight frame relabel)
              (selectionRawGammaEnergy atom weight frame relabel)
              (weight (relabel 0))
              (weight (relabel 1)+weight (relabel 2))
              (weight (relabel 3)+weight (relabel 4))
              (a^2) (b^2) (g^2) (a*b) (a*g) (-(b*g))
              (selectionRawAlphaMoment weight
                (fun label => atom label ⬝ᵥ frame.axis) relabel)
              (selectionRawBetaMoment weight
                (fun label => atom label ⬝ᵥ frame.axis) relabel
                betaMemberSign betaClassSign)
              (selectionRawGammaMoment weight
                (fun label => atom label ⬝ᵥ frame.axis) relabel
                gammaMemberSign gammaClassSign) < sigma := by
  obtain ⟨relabel, a, b, g, betaMemberSign, gammaMemberSign,
      betaClassSign, gammaClassSign, ha, hb, hg, hexcess,
      hbetaMemberSq, hgammaMemberSq, hbetaClassSq, hgammaClassSq,
      hbetaMember, hgammaMember, hclassAlpha, hclassBeta, hclassGamma,
      hclassSum, hgram⟩ :=
    exists_selectionDefectCanonicalShadowData atom weight frame sigma
      hweightPos hweightSum hparseval hshadowTie hclassCap
  have halphaNorm : selectionRawShadow atom frame (relabel 0)
      ⬝ᵥ selectionRawShadow atom frame (relabel 0) = 1+a^2 := by
    simpa [selectionRawOrientedShadow, selectionRawOrientationSign,
      selectionStratumPlaneGram, selectionStratumClass, Matrix.of_apply]
      using hgram 0 0
  have hbetaNorm : (betaClassSign • selectionRawShadow atom frame (relabel 1))
      ⬝ᵥ (betaClassSign • selectionRawShadow atom frame (relabel 1)) = 1+b^2 := by
    simpa [selectionRawOrientedShadow, selectionRawOrientationSign,
      selectionStratumPlaneGram, selectionStratumClass, Matrix.of_apply]
      using hgram 1 1
  have hgammaNorm : (gammaClassSign • selectionRawShadow atom frame (relabel 3))
      ⬝ᵥ (gammaClassSign • selectionRawShadow atom frame (relabel 3)) = 1+g^2 := by
    simpa [selectionRawOrientedShadow, selectionRawOrientationSign,
      selectionStratumPlaneGram, selectionStratumClass, Matrix.of_apply]
      using hgram 3 3
  have halphaBeta : selectionRawShadow atom frame (relabel 0)
      ⬝ᵥ (betaClassSign • selectionRawShadow atom frame (relabel 1)) = a*b := by
    simpa [selectionRawOrientedShadow, selectionRawOrientationSign,
      selectionStratumPlaneGram, selectionStratumClass, Matrix.of_apply]
      using hgram 0 1
  have halphaGamma : selectionRawShadow atom frame (relabel 0)
      ⬝ᵥ (gammaClassSign • selectionRawShadow atom frame (relabel 3)) = a*g := by
    simpa [selectionRawOrientedShadow, selectionRawOrientationSign,
      selectionStratumPlaneGram, selectionStratumClass, Matrix.of_apply]
      using hgram 0 3
  have hbetaGamma : (betaClassSign • selectionRawShadow atom frame (relabel 1))
      ⬝ᵥ (gammaClassSign • selectionRawShadow atom frame (relabel 3)) = -(b*g) := by
    simpa [selectionRawOrientedShadow, selectionRawOrientationSign,
      selectionStratumPlaneGram, selectionStratumClass, Matrix.of_apply]
      using hgram 1 3
  obtain ⟨hkernelAlpha, hkernelBeta, hkernelGamma⟩ :=
    selectionDefect_oriented_classMoment_kernel atom weight frame relabel
      betaMemberSign gammaMemberSign betaClassSign gammaClassSign a b g sigma
      hbetaClassSq hgammaClassSq hbetaMember hgammaMember hparseval
      halphaNorm hbetaNorm hgammaNorm halphaBeta halphaGamma hbetaGamma
  have hfirstWeightPos : 0 < weight (relabel 0) := hweightPos (relabel 0)
  have hsecondWeightPos : 0 < weight (relabel 1)+weight (relabel 2) :=
    add_pos (hweightPos (relabel 1)) (hweightPos (relabel 2))
  have hthirdWeightPos : 0 < weight (relabel 3)+weight (relabel 4) :=
    add_pos (hweightPos (relabel 3)) (hweightPos (relabel 4))
  obtain ⟨k, hmeanAlpha, hmeanBeta, hmeanGamma⟩ :=
    exists_selectionOrientedMomentScale ha hb hg
      hfirstWeightPos hsecondWeightPos hthirdWeightPos
      hclassAlpha hclassBeta hclassGamma hexcess
      hkernelAlpha hkernelBeta hkernelGamma
  refine ⟨relabel, a, b, g, betaMemberSign, gammaMemberSign,
    betaClassSign, gammaClassSign, k, ha, hb, hg,
    hbetaMemberSq, hgammaMemberSq, hbetaClassSq, hgammaClassSq,
    hmeanAlpha, hmeanBeta, hmeanGamma, ?_⟩
  have hAlphaCleared :=
    (div_eq_iff (ne_of_gt hfirstWeightPos)).mp hmeanAlpha
  have hAlphaReading : atom (relabel 0) ⬝ᵥ frame.axis = k*a := by
    dsimp [selectionRawAlphaMoment] at hAlphaCleared
    have hcancel : weight (relabel 0)*(atom (relabel 0) ⬝ᵥ frame.axis)
        = weight (relabel 0)*(k*a) := by
      calc
        _ = (k*a)*weight (relabel 0) := hAlphaCleared
        _ = _ := by ring
    exact mul_left_cancel₀ (ne_of_gt hfirstWeightPos) hcancel
  have hBetaCleared :=
    (div_eq_iff (ne_of_gt hsecondWeightPos)).mp hmeanBeta
  have hBetaMean : weight (relabel 1)
        * (betaClassSign*(atom (relabel 1) ⬝ᵥ frame.axis))
      + weight (relabel 2)
        * (betaClassSign*betaMemberSign*(atom (relabel 2) ⬝ᵥ frame.axis))
      = (weight (relabel 1)+weight (relabel 2))*(-(k*b)) := by
    exact hBetaCleared.trans (by ring)
  have hGammaCleared :=
    (div_eq_iff (ne_of_gt hthirdWeightPos)).mp hmeanGamma
  have hGammaMean : weight (relabel 3)
        * (gammaClassSign*(atom (relabel 3) ⬝ᵥ frame.axis))
      + weight (relabel 4)
        * (gammaClassSign*gammaMemberSign*(atom (relabel 4) ⬝ᵥ frame.axis))
      = (weight (relabel 3)+weight (relabel 4))*(-(k*g)) := by
    exact hGammaCleared.trans (by ring)
  have hbetaDistinct : relabel 1 ≠ relabel 2 := by
    intro heq
    have := relabel.injective heq
    omega
  have hgammaDistinct : relabel 3 ≠ relabel 4 := by
    intro heq
    have := relabel.injective heq
    omega
  obtain ⟨r1, dl, hr1zero, hr1one, hdl,
      hbetaWeightFirst, hbetaWeightSecond, hbetaReadingFirst,
      hbetaReadingSecond⟩ :=
    exists_twoWeight_selectionOrientedSplit_of_raw_shadowClass
      atom weight frame hweightPos hprimitive hbetaDistinct
      betaMemberSign betaClassSign
      (weight (relabel 1)+weight (relabel 2)) (-(k*b))
      hbetaMemberSq hbetaClassSq hbetaMember rfl hBetaMean
  obtain ⟨r3, et, hr3zero, hr3one, het,
      hgammaWeightFirst, hgammaWeightSecond, hgammaReadingFirst,
      hgammaReadingSecond⟩ :=
    exists_twoWeight_selectionOrientedSplit_of_raw_shadowClass
      atom weight frame hweightPos hprimitive hgammaDistinct
      gammaMemberSign gammaClassSign
      (weight (relabel 3)+weight (relabel 4)) (-(k*g))
      hgammaMemberSq hgammaClassSq hgammaMember rfl hGammaMean
  have hreading : ∀ index : Fin 5,
      selectionRawOrientationSign betaMemberSign gammaMemberSign
          betaClassSign gammaClassSign index
        * (atom (relabel index) ⬝ᵥ frame.axis)
      = selectionStratumReading a b g k dl et r1 r3 index := by
    intro index
    fin_cases index
    · simpa [selectionRawOrientationSign, selectionStratumReading]
        using hAlphaReading
    · simpa [selectionRawOrientationSign, selectionStratumReading]
        using hbetaReadingFirst
    · simpa [selectionRawOrientationSign, selectionStratumReading]
        using hbetaReadingSecond
    · simpa [selectionRawOrientationSign, selectionStratumReading]
        using hgammaReadingFirst
    · simpa [selectionRawOrientationSign, selectionStratumReading]
        using hgammaReadingSecond
  have htransport := tripleGapDet_eq_selectionStratumTripleDet atom frame relabel
    betaMemberSign gammaMemberSign betaClassSign gammaClassSign
    a b g k dl et r1 r3 hbetaMemberSq hgammaMemberSq
    hbetaClassSq hgammaClassSq hgram hreading
  have hrelabelNe : ∀ {first second : Fin 5}, first ≠ second →
      relabel first ≠ relabel second := fun hne => relabel.injective.ne hne
  have hbetaChart : selectionStratumTripleDet a b g k dl et r1 r3 0 1 2 ≤ 0 := by
    rw [← htransport 0 1 2]
    exact hrefusal (relabel 0) (relabel 1) (relabel 2)
      (hrelabelNe (by decide)) (hrelabelNe (by decide)) (hrelabelNe (by decide))
  have hgammaChart : selectionStratumTripleDet a b g k dl et r1 r3 0 3 4 ≤ 0 := by
    rw [← htransport 0 3 4]
    exact hrefusal (relabel 0) (relabel 3) (relabel 4)
      (hrelabelNe (by decide)) (hrelabelNe (by decide)) (hrelabelNe (by decide))
  have h11Chart : selectionStratumTripleDet a b g k dl et r1 r3 0 1 3 ≤ 0 := by
    rw [← htransport 0 1 3]
    exact hrefusal (relabel 0) (relabel 1) (relabel 3)
      (hrelabelNe (by decide)) (hrelabelNe (by decide)) (hrelabelNe (by decide))
  have h12Chart : selectionStratumTripleDet a b g k dl et r1 r3 0 1 4 ≤ 0 := by
    rw [← htransport 0 1 4]
    exact hrefusal (relabel 0) (relabel 1) (relabel 4)
      (hrelabelNe (by decide)) (hrelabelNe (by decide)) (hrelabelNe (by decide))
  have h21Chart : selectionStratumTripleDet a b g k dl et r1 r3 0 2 3 ≤ 0 := by
    rw [← htransport 0 2 3]
    exact hrefusal (relabel 0) (relabel 2) (relabel 3)
      (hrelabelNe (by decide)) (hrelabelNe (by decide)) (hrelabelNe (by decide))
  have h22Chart : selectionStratumTripleDet a b g k dl et r1 r3 0 2 4 ≤ 0 := by
    rw [← htransport 0 2 4]
    exact hrefusal (relabel 0) (relabel 2) (relabel 4)
      (hrelabelNe (by decide)) (hrelabelNe (by decide)) (hrelabelNe (by decide))
  have hcertificate := selectionStratum_sixJaw_certificate_lt_one_all_k
    ha hb hg hdl het hr1zero hr1one hr3zero hr3one hexcess
    hbetaChart hgammaChart h11Chart h12Chart h21Chart h22Chart
  have hbetaFirstSq : (atom (relabel 1) ⬝ᵥ frame.axis)^2
      = (-(k*b)+(1-r1)*dl)^2 := by
    have hsquare := congrArg (fun value : ℝ => value^2) hbetaReadingFirst
    simpa [mul_pow, hbetaClassSq] using hsquare
  have hbetaSecondSq : (atom (relabel 2) ⬝ᵥ frame.axis)^2
      = (-(k*b)-r1*dl)^2 := by
    have hsquare := congrArg (fun value : ℝ => value^2) hbetaReadingSecond
    simpa [mul_pow, hbetaClassSq, hbetaMemberSq] using hsquare
  have hgammaFirstSq : (atom (relabel 3) ⬝ᵥ frame.axis)^2
      = (-(k*g)+(1-r3)*et)^2 := by
    have hsquare := congrArg (fun value : ℝ => value^2) hgammaReadingFirst
    simpa [mul_pow, hgammaClassSq] using hsquare
  have hgammaSecondSq : (atom (relabel 4) ⬝ᵥ frame.axis)^2
      = (-(k*g)-r3*et)^2 := by
    have hsquare := congrArg (fun value : ℝ => value^2) hgammaReadingSecond
    simpa [mul_pow, hgammaClassSq, hgammaMemberSq] using hsquare
  have henergyRaw := defectParseval_axisEnergy atom weight frame.axisAxis sigma hparseval
  have henergyRelabel : ∑ index : Fin 5,
      weight (relabel index)*(atom (relabel index) ⬝ᵥ frame.axis)^2 = 1-sigma := by
    calc
      _ = ∑ label : Fin 5, weight label*(atom label ⬝ᵥ frame.axis)^2 :=
        Equiv.sum_comp relabel
          (fun label => weight label*(atom label ⬝ᵥ frame.axis)^2)
      _ = 1-sigma := henergyRaw
  rw [Fin.sum_univ_five, hAlphaReading, hbetaFirstSq, hbetaSecondSq,
    hgammaFirstSq, hgammaSecondSq] at henergyRelabel
  have hchartEnergyRaw :
      weight (relabel 0)*(k*a)^2
        + r1*(weight (relabel 1)+weight (relabel 2))
            * (-(k*b)+(1-r1)*dl)^2
        + (1-r1)*(weight (relabel 1)+weight (relabel 2))
            * (-(k*b)-r1*dl)^2
        + r3*(weight (relabel 3)+weight (relabel 4))
            * (-(k*g)+(1-r3)*et)^2
        + (1-r3)*(weight (relabel 3)+weight (relabel 4))
            * (-(k*g)-r3*et)^2 = 1-sigma := by
    calc
      _ = weight (relabel 0)*(k*a)^2
          + weight (relabel 1)*(-(k*b)+(1-r1)*dl)^2
          + weight (relabel 2)*(-(k*b)-r1*dl)^2
          + weight (relabel 3)*(-(k*g)+(1-r3)*et)^2
          + weight (relabel 4)*(-(k*g)-r3*et)^2 := by
            rw [← hbetaWeightFirst, ← hbetaWeightSecond,
              ← hgammaWeightFirst, ← hgammaWeightSecond]
      _ = 1-sigma := henergyRelabel
  have haxisEnergy := selectionStratum_axisEnergy_eq hclassAlpha hclassBeta
    hclassGamma hclassSum (k := k) (dl := dl) (et := et) (r1 := r1) (r3 := r3)
  have henergy : k^2
      + (weight (relabel 1)+weight (relabel 2))*r1*(1-r1)*dl^2
      + (weight (relabel 3)+weight (relabel 4))*r3*(1-r3)*et^2
      = 1-sigma := by
    calc
      _ = weight (relabel 0)*(k*a)^2
          + r1*(weight (relabel 1)+weight (relabel 2))
              * (-(k*b)+(1-r1)*dl)^2
          + (1-r1)*(weight (relabel 1)+weight (relabel 2))
              * (-(k*b)-r1*dl)^2
          + r3*(weight (relabel 3)+weight (relabel 4))
              * (-(k*g)+(1-r3)*et)^2
          + (1-r3)*(weight (relabel 3)+weight (relabel 4))
              * (-(k*g)-r3*et)^2 := haxisEnergy.symm
      _ = 1-sigma := hchartEnergyRaw
  have hbetaDenom : 0 < 2*b^2+1 := by positivity
  have hgammaDenom : 0 < 2*g^2+1 := by positivity
  have hbetaWeightEq : weight (relabel 1)+weight (relabel 2)
      = 1/(2*b^2+1) := by
    rw [eq_div_iff (ne_of_gt hbetaDenom)]
    calc
      (weight (relabel 1)+weight (relabel 2))*(2*b^2+1)
          = (2*b^2+1)*(weight (relabel 1)+weight (relabel 2)) := by ring
      _ = 1 := hclassBeta
  have hgammaWeightEq : weight (relabel 3)+weight (relabel 4)
      = 1/(2*g^2+1) := by
    rw [eq_div_iff (ne_of_gt hgammaDenom)]
    calc
      (weight (relabel 3)+weight (relabel 4))*(2*g^2+1)
          = (2*g^2+1)*(weight (relabel 3)+weight (relabel 4)) := by ring
      _ = 1 := hclassGamma
  rw [hbetaWeightEq, hgammaWeightEq] at henergy
  have hweightedCertificate : 3*k^2
      + 2*((1/(2*b^2+1))*r1*(1-r1)*dl^2)
      + 2*((1/(2*g^2+1))*r3*(1-r3)*et^2) < 1 := by
    convert hcertificate using 1 <;> ring
  let betaVariance : ℝ := (1/(2*b^2+1))*r1*(1-r1)*dl^2
  let gammaVariance : ℝ := (1/(2*g^2+1))*r3*(1-r3)*et^2
  have henergyShort : k^2+betaVariance+gammaVariance = 1-sigma := by
    simpa [betaVariance, gammaVariance] using henergy
  have hcertificateShort : 3*k^2+2*betaVariance+2*gammaVariance < 1 := by
    simpa [betaVariance, gammaVariance] using hweightedCertificate
  have hmargin : k^2/2 < sigma-1/2 := by
    linarith
  refine ⟨hmargin, ?_⟩
  have hclassEnergy :
      selectionRawAlphaEnergy atom weight frame relabel
        + selectionRawBetaEnergy atom weight frame relabel
        + selectionRawGammaEnergy atom weight frame relabel = 1-sigma := by
    have hraw := defectParseval_axisEnergy atom weight frame.axisAxis sigma hparseval
    have hrelabel : ∑ index : Fin 5,
        weight (relabel index)*(atom (relabel index) ⬝ᵥ frame.axis)^2
          = 1-sigma := by
      calc
        _ = ∑ label : Fin 5, weight label*(atom label ⬝ᵥ frame.axis)^2 :=
          Equiv.sum_comp relabel
            (fun label => weight label*(atom label ⬝ᵥ frame.axis)^2)
        _ = 1-sigma := hraw
    simpa [selectionRawAlphaEnergy, selectionRawBetaEnergy,
      selectionRawGammaEnergy, Fin.sum_univ_five, add_assoc] using hrelabel
  have hmomentAlphaBeta :
      selectionRawAlphaMoment weight
          (fun label => atom label ⬝ᵥ frame.axis) relabel
        * selectionRawBetaMoment weight
          (fun label => atom label ⬝ᵥ frame.axis) relabel
          betaMemberSign betaClassSign
      = -2*(k^2/2)*weight (relabel 0)
          *(weight (relabel 1)+weight (relabel 2))*(a*b) := by
    rw [hAlphaCleared, hBetaCleared]
    ring
  have hmomentAlphaGamma :
      selectionRawAlphaMoment weight
          (fun label => atom label ⬝ᵥ frame.axis) relabel
        * selectionRawGammaMoment weight
          (fun label => atom label ⬝ᵥ frame.axis) relabel
          gammaMemberSign gammaClassSign
      = -2*(k^2/2)*weight (relabel 0)
          *(weight (relabel 3)+weight (relabel 4))*(a*g) := by
    rw [hAlphaCleared, hGammaCleared]
    ring
  have hmomentBetaGamma :
      selectionRawBetaMoment weight
          (fun label => atom label ⬝ᵥ frame.axis) relabel
          betaMemberSign betaClassSign
        * selectionRawGammaMoment weight
          (fun label => atom label ⬝ᵥ frame.axis) relabel
          gammaMemberSign gammaClassSign
      = -2*(k^2/2)*(weight (relabel 1)+weight (relabel 2))
          *(weight (relabel 3)+weight (relabel 4))*(-(b*g)) := by
    rw [hBetaCleared, hGammaCleared]
    ring
  have hcorrection := spikeProductCrossCorrection_eq_two_mul_amplitude
    hfirstWeightPos hsecondWeightPos hthirdWeightPos
    (sq_pos_of_pos ha) (sq_pos_of_pos hb) (sq_pos_of_pos hg)
    hclassSum (by ring) (by ring) (by ring)
    hmomentAlphaBeta hmomentAlphaGamma hmomentBetaGamma
  have hcost := spikeProductCrossCost_eq_one_sub_sigma_add_two_mul_amplitude
    hclassEnergy hcorrection
  exact spikeProductCrossCost_lt_sigma_of_amplitude_lt hcost hmargin

end Gtz
