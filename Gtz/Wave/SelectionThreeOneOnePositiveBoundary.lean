/-
# The positive raw `(3,1,1)` defect boundary

This module composes the class permutation, canonical rank-two geometry,
defect moments, primitive reading separation, determinant transport, and the
strict three-point jaw.  Its conclusion concerns an actual raw five-atom
defect object: a three-member shadow class and all raw triple refusals force
the intrinsic `(3,1,1)` certificate strictly below one.
-/
import Gtz.Wave.SelectionThreeOneOneDeterminantTransport

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3200000

namespace Gtz

open Matrix

noncomputable def threeOneOneRawCertificate
    (atom : Fin 5 → (Fin 3 → ℝ)) (weight : Fin 5 → ℝ) (frame : AxisFrame)
    (relabel : Equiv.Perm (Fin 5))
    (alphaOneSign alphaTwoSign a k : ℝ) : ℝ :=
  3*k^2 + 2*(∑ index,
    threeOneOneAlphaInternalWeight weight relabel index
      * (threeOneOneAlphaShiftedValue atom frame relabel
          alphaOneSign alphaTwoSign a k index-2*a*k)^2)/(2*a^2+1)

/-- **THE POSITIVE RAW `(3,1,1)` FACE FIRES THE STRICT CERTIFICATE.** -/
theorem exists_threeOneOneDefect_certificate_lt_one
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
    (pivot : Fin 5)
    (hclassCard : (tieClass (selectionDefectShadowDesign atom weight frame sigma
      hweightPos hweightSum hparseval) pivot).card = 3)
    (hrefusal : ∀ first second third : Fin 5,
      tripleGapDet (atom first) (atom second) (atom third) ≤ 0) :
    ∃ relabel : Equiv.Perm (Fin 5),
      ∃ a b g alphaOneSign alphaTwoSign betaClassSign gammaClassSign k : ℝ,
        0 < a ∧ 0 < b ∧ 0 < g
          ∧ alphaOneSign^2 = 1 ∧ alphaTwoSign^2 = 1
          ∧ betaClassSign^2 = 1 ∧ gammaClassSign^2 = 1
          ∧ threeOneOneRawCertificate atom weight frame relabel
              alphaOneSign alphaTwoSign a k < 1 := by
  let shadow := selectionDefectShadowDesign atom weight frame sigma
    hweightPos hweightSum hparseval
  have hshadowHeavy := heavy_of_isTie shadow hshadowTie
  have hshadowNoStrict := noStrictPair_of_isTie shadow hshadowTie
  obtain ⟨relabel, halphaZero, _halphaOneClass, _halphaTwoClass,
      hbetaClass, hgammaClass⟩ :=
    exists_three_one_one_tieClassPermutation shadow hshadowHeavy hshadowNoStrict
      pivot hclassCard
  obtain ⟨a, b, g, betaClassSign, gammaClassSign, ha, hb, hg,
      haSq, hbSq, hgSq, hexcess, hbetaClassSignSq, hgammaClassSignSq,
      halphaBetaRaw, halphaGammaRaw, hbetaGammaRaw⟩ :=
    exists_threeOneOneCanonicalClass_orientation shadow hshadowTie relabel
      halphaZero hbetaClass hgammaClass
  obtain ⟨alphaOneSign, alphaTwoSign, halphaOneSignSq, halphaTwoSignSq,
      halphaOneRaw, halphaTwoRaw⟩ :=
    exists_threeOneOneAlpha_memberSigns shadow hshadowTie relabel halphaZero
  have halphaOne : selectionRawShadow atom frame (relabel 1)
      = alphaOneSign • selectionRawShadow atom frame (relabel 0) := by
    simpa [shadow] using halphaOneRaw
  have halphaTwo : selectionRawShadow atom frame (relabel 2)
      = alphaTwoSign • selectionRawShadow atom frame (relabel 0) := by
    simpa [shadow] using halphaTwoRaw
  have halphaNorm : selectionRawShadow atom frame (relabel 0)
      ⬝ᵥ selectionRawShadow atom frame (relabel 0) = 1+a^2 := by
    have h := haSq
    dsimp [threeOneOneAlphaClassExcess, shadow] at h
    rw [leverageOf_eq_dotProduct] at h
    nlinarith
  have hbetaNormRaw : selectionRawShadow atom frame (relabel 3)
      ⬝ᵥ selectionRawShadow atom frame (relabel 3) = 1+b^2 := by
    have h := hbSq
    dsimp [threeOneOneBetaClassExcess, shadow] at h
    rw [leverageOf_eq_dotProduct] at h
    nlinarith
  have hgammaNormRaw : selectionRawShadow atom frame (relabel 4)
      ⬝ᵥ selectionRawShadow atom frame (relabel 4) = 1+g^2 := by
    have h := hgSq
    dsimp [threeOneOneGammaClassExcess, shadow] at h
    rw [leverageOf_eq_dotProduct] at h
    nlinarith
  have hbetaNorm : (betaClassSign • selectionRawShadow atom frame (relabel 3))
      ⬝ᵥ (betaClassSign • selectionRawShadow atom frame (relabel 3))
        = 1+b^2 := by
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
    nlinarith [hbetaClassSignSq, hbetaNormRaw]
  have hgammaNorm : (gammaClassSign • selectionRawShadow atom frame (relabel 4))
      ⬝ᵥ (gammaClassSign • selectionRawShadow atom frame (relabel 4))
        = 1+g^2 := by
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
    nlinarith [hgammaClassSignSq, hgammaNormRaw]
  have halphaBeta : selectionRawShadow atom frame (relabel 0)
      ⬝ᵥ (betaClassSign • selectionRawShadow atom frame (relabel 3)) = a*b := by
    have h := halphaBetaRaw
    dsimp [threeOneOneAlphaBetaPairing, shadow] at h
    simpa only [dotProduct_smul, smul_eq_mul] using h
  have halphaGamma : selectionRawShadow atom frame (relabel 0)
      ⬝ᵥ (gammaClassSign • selectionRawShadow atom frame (relabel 4)) = a*g := by
    have h := halphaGammaRaw
    dsimp [threeOneOneAlphaGammaPairing, shadow] at h
    simpa only [dotProduct_smul, smul_eq_mul] using h
  have hbetaGamma : (betaClassSign • selectionRawShadow atom frame (relabel 3))
      ⬝ᵥ (gammaClassSign • selectionRawShadow atom frame (relabel 4))
        = -(b*g) := by
    have h := hbetaGammaRaw
    dsimp [threeOneOneBetaGammaPairing, shadow] at h
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
    nlinarith [h]
  have hshadowGram := threeOneOneRawOrientedShadow_gram_of_classData
    atom frame relabel alphaOneSign alphaTwoSign betaClassSign gammaClassSign
    a b g halphaOneSignSq halphaTwoSignSq halphaOne halphaTwo halphaNorm
    hbetaNorm hgammaNorm halphaBeta halphaGamma hbetaGamma
  obtain ⟨hclassAlphaRaw, hclassBetaRaw, hclassGammaRaw⟩ :=
    threeOneOneClass_leverage_laws shadow hshadowTie relabel
      halphaZero hbetaClass hgammaClass
  have hclassAlpha : (2*a^2+1)
      * (weight (relabel 0)+weight (relabel 1)+weight (relabel 2)) = 1 := by
    rw [haSq]
    simpa [threeOneOneAlphaClassWeight, shadow] using hclassAlphaRaw
  have hclassBeta : (2*b^2+1)*weight (relabel 3) = 1 := by
    rw [hbSq]
    simpa [threeOneOneBetaClassWeight, shadow] using hclassBetaRaw
  have hclassGamma : (2*g^2+1)*weight (relabel 4) = 1 := by
    rw [hgSq]
    simpa [threeOneOneGammaClassWeight, shadow] using hclassGammaRaw
  obtain ⟨hkernelAlpha, hkernelBeta, hkernelGamma⟩ :=
    threeOneOneDefect_oriented_classMoment_kernel atom weight frame relabel
      alphaOneSign alphaTwoSign betaClassSign gammaClassSign a b g sigma
      hbetaClassSignSq hgammaClassSignSq halphaOne halphaTwo hparseval
      halphaNorm hbetaNorm hgammaNorm halphaBeta halphaGamma hbetaGamma
  have hAlphaWeightPos :
      0 < weight (relabel 0)+weight (relabel 1)+weight (relabel 2) :=
    add_pos (add_pos (hweightPos (relabel 0)) (hweightPos (relabel 1)))
      (hweightPos (relabel 2))
  have hBetaWeightPos : 0 < weight (relabel 3) := hweightPos (relabel 3)
  have hGammaWeightPos : 0 < weight (relabel 4) := hweightPos (relabel 4)
  obtain ⟨k, hmeanAlpha, hmeanBeta, hmeanGamma⟩ :=
    exists_selectionOrientedMomentScale ha hb hg hAlphaWeightPos
      hBetaWeightPos hGammaWeightPos hclassAlpha hclassBeta hclassGamma
      hexcess hkernelAlpha hkernelBeta hkernelGamma
  have hbetaReading : betaClassSign*(atom (relabel 3) ⬝ᵥ frame.axis)
      = -(k*b) := by
    have hcleared := (div_eq_iff (ne_of_gt hBetaWeightPos)).mp hmeanBeta
    dsimp [threeOneOneRawBetaMoment] at hcleared
    have hcancel : weight (relabel 3)
        * (betaClassSign*(atom (relabel 3) ⬝ᵥ frame.axis))
      = weight (relabel 3)*(-(k*b)) := by
      nlinarith [hcleared]
    exact mul_left_cancel₀ (ne_of_gt hBetaWeightPos) hcancel
  have hgammaReading : gammaClassSign*(atom (relabel 4) ⬝ᵥ frame.axis)
      = -(k*g) := by
    have hcleared := (div_eq_iff (ne_of_gt hGammaWeightPos)).mp hmeanGamma
    dsimp [threeOneOneRawGammaMoment] at hcleared
    have hcancel : weight (relabel 4)
        * (gammaClassSign*(atom (relabel 4) ⬝ᵥ frame.axis))
      = weight (relabel 4)*(-(k*g)) := by
      nlinarith [hcleared]
    exact mul_left_cancel₀ (ne_of_gt hGammaWeightPos) hcancel
  let internalWeight : Fin 3 → ℝ :=
    threeOneOneAlphaInternalWeight weight relabel
  let value : Fin 3 → ℝ :=
    threeOneOneAlphaShiftedValue atom frame relabel
      alphaOneSign alphaTwoSign a k
  have hinternalPos : ∀ index, 0 < internalWeight index :=
    fun index => threeOneOneAlphaInternalWeight_pos
      weight relabel hweightPos index
  have hinternalSum : ∑ index, internalWeight index = 1 :=
    threeOneOneAlphaInternalWeight_sum_one weight relabel hweightPos
  have hmeanValue : ∑ index, internalWeight index*value index = 2*a*k :=
    threeOneOneAlphaShiftedValue_mean atom weight frame relabel
      alphaOneSign alphaTwoSign a k hweightPos hmeanAlpha
  have hvalueDistinct : ∀ first second, first ≠ second →
      value first ≠ value second :=
    threeOneOneAlphaShiftedValue_pairwise_ne atom frame relabel
      alphaOneSign alphaTwoSign a k halphaOneSignSq halphaTwoSignSq
      halphaOne halphaTwo hprimitive
  have hreading : ∀ index : Fin 5,
      threeOneOneRawOrientationSign alphaOneSign alphaTwoSign
          betaClassSign gammaClassSign index
        * (atom (relabel index) ⬝ᵥ frame.axis)
      = threeOneOneReading a b g k value index := by
    intro index
    fin_cases index
    · simp [value, threeOneOneAlphaShiftedValue, threeOneOneReading,
        threeOneOneRawOrientationSign, threeOneOneAlphaLabel]
    · simp [value, threeOneOneAlphaShiftedValue, threeOneOneReading,
        threeOneOneRawOrientationSign, threeOneOneAlphaLabel]
    · simp [value, threeOneOneAlphaShiftedValue, threeOneOneReading,
        threeOneOneRawOrientationSign, threeOneOneAlphaLabel]
    · simpa [threeOneOneReading, threeOneOneRawOrientationSign, mul_comm]
        using hbetaReading
    · simpa [threeOneOneReading, threeOneOneRawOrientationSign, mul_comm]
        using hgammaReading
  have htransport := tripleGapDet_eq_threeOneOneTripleDet atom frame relabel
    alphaOneSign alphaTwoSign betaClassSign gammaClassSign a b g k value
    halphaOneSignSq halphaTwoSignSq hbetaClassSignSq hgammaClassSignSq
    hshadowGram hreading
  have hdoubled : ∀ first second, first ≠ second →
      threeOneOneTripleDet a b g k value
        (threeOneOneAlphaLabel first) (threeOneOneAlphaLabel second) 3 ≤ 0 := by
    intro first second _hne
    rw [← htransport (threeOneOneAlphaLabel first)
      (threeOneOneAlphaLabel second) 3]
    exact hrefusal _ _ _
  have honeEach : ∀ index,
      threeOneOneTripleDet a b g k value
        (threeOneOneAlphaLabel index) 3 4 ≤ 0 := by
    intro index
    rw [← htransport (threeOneOneAlphaLabel index) 3 4]
    exact hrefusal _ _ _
  have hcertificate := threeOneOne_semantic_certificate_lt_one_all_k
    internalWeight value ha hb hg hinternalPos hinternalSum hmeanValue
    hvalueDistinct hdoubled honeEach
  refine ⟨relabel, a, b, g, alphaOneSign, alphaTwoSign, betaClassSign,
    gammaClassSign, k, ha, hb, hg, halphaOneSignSq, halphaTwoSignSq,
    hbetaClassSignSq, hgammaClassSignSq, ?_⟩
  exact hcertificate

end Gtz
