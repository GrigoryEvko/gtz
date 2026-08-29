/-
# The positive raw `(3,1,1)` defect boundary

This module composes the class permutation, canonical rank-two geometry,
defect moments, primitive reading separation, determinant transport, and the
strict three-point jaw.  Its conclusion concerns an actual raw five-atom
defect object: a three-member shadow class and all distinct-label raw triple refusals force
the intrinsic `(3,1,1)` certificate strictly below one.
-/
import Gtz.Wave.SelectionThreeOneOneDeterminantTransport
import Gtz.Wave.DefectBoundaryVacuity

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

noncomputable def threeOneOneRawAlphaEnergy
    (atom : Fin 5 → (Fin 3 → ℝ)) (weight : Fin 5 → ℝ) (frame : AxisFrame)
    (relabel : Equiv.Perm (Fin 5)) : ℝ :=
  ∑ index : Fin 3, weight (relabel (threeOneOneAlphaLabel index))
    * (atom (relabel (threeOneOneAlphaLabel index)) ⬝ᵥ frame.axis)^2

noncomputable def threeOneOneRawBetaEnergy
    (atom : Fin 5 → (Fin 3 → ℝ)) (weight : Fin 5 → ℝ) (frame : AxisFrame)
    (relabel : Equiv.Perm (Fin 5)) : ℝ :=
  weight (relabel 3)*(atom (relabel 3) ⬝ᵥ frame.axis)^2

noncomputable def threeOneOneRawGammaEnergy
    (atom : Fin 5 → (Fin 3 → ℝ)) (weight : Fin 5 → ℝ) (frame : AxisFrame)
    (relabel : Equiv.Perm (Fin 5)) : ℝ :=
  weight (relabel 4)*(atom (relabel 4) ⬝ᵥ frame.axis)^2

noncomputable def threeOneOneRawProductCost
    (atom : Fin 5 → (Fin 3 → ℝ)) (weight : Fin 5 → ℝ) (frame : AxisFrame)
    (relabel : Equiv.Perm (Fin 5))
    (alphaOneSign alphaTwoSign betaClassSign gammaClassSign a b g : ℝ) : ℝ :=
  spikeProductCrossCost
    (threeOneOneRawAlphaEnergy atom weight frame relabel)
    (threeOneOneRawBetaEnergy atom weight frame relabel)
    (threeOneOneRawGammaEnergy atom weight frame relabel)
    (weight (relabel 0)+weight (relabel 1)+weight (relabel 2))
    (weight (relabel 3)) (weight (relabel 4))
    (a^2) (b^2) (g^2) (a*b) (a*g) (-(b*g))
    (threeOneOneRawAlphaMoment weight
      (fun label => atom label ⬝ᵥ frame.axis) relabel alphaOneSign alphaTwoSign)
    (threeOneOneRawBetaMoment weight
      (fun label => atom label ⬝ᵥ frame.axis) relabel betaClassSign)
    (threeOneOneRawGammaMoment weight
      (fun label => atom label ⬝ᵥ frame.axis) relabel gammaClassSign)

/-- Energy decomposition for a three-member first class and two singleton
classes. -/
theorem threeOneOne_axisEnergy_eq
    {firstWeight secondWeight thirdWeight a b g k : ℝ}
    (weight value : Fin 3 → ℝ)
    (hweightSum : ∑ index, weight index = 1)
    (hmean : ∑ index, weight index*value index = 2*a*k)
    (hfirstClass : (2*a^2+1)*firstWeight = 1)
    (hsecondClass : (2*b^2+1)*secondWeight = 1)
    (hthirdClass : (2*g^2+1)*thirdWeight = 1)
    (hclassSum : firstWeight+secondWeight+thirdWeight = 1) :
    firstWeight*(∑ index, weight index*(value index-a*k)^2)
        + secondWeight*(-(b*k))^2 + thirdWeight*(-(g*k))^2
      = k^2 + firstWeight*(∑ index, weight index*(value index-2*a*k)^2) := by
  have hmeanCoefficient :
      firstWeight*a^2 + secondWeight*b^2 + thirdWeight*g^2 = 1 := by
    nlinarith [hfirstClass, hsecondClass, hthirdClass, hclassSum]
  have hshift :
      ∑ index, weight index*(value index-a*k)^2
        = (∑ index, weight index*(value index-2*a*k)^2) + (a*k)^2 := by
    have hm := congrArg (fun scalar : ℝ => 2*a*k*scalar) hmean
    have hw := congrArg (fun scalar : ℝ => 3*a^2*k^2*scalar) hweightSum
    simp only [Fin.sum_univ_three] at hm hw ⊢
    ring_nf at hm hw ⊢
    nlinarith
  rw [hshift]
  have hc := congrArg (fun scalar : ℝ => k^2*scalar) hmeanCoefficient
  ring_nf at hc ⊢
  nlinarith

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
    (hrefusal : DistinctTripleRefusal atom) :
    ∃ relabel : Equiv.Perm (Fin 5),
      ∃ a b g alphaOneSign alphaTwoSign betaClassSign gammaClassSign k : ℝ,
        0 < a ∧ 0 < b ∧ 0 < g
          ∧ alphaOneSign^2 = 1 ∧ alphaTwoSign^2 = 1
          ∧ betaClassSign^2 = 1 ∧ gammaClassSign^2 = 1
          ∧ threeOneOneRawCertificate atom weight frame relabel
              alphaOneSign alphaTwoSign a k < 1
          ∧ k^2/2 < sigma-1/2
          ∧ threeOneOneRawProductCost atom weight frame relabel
              alphaOneSign alphaTwoSign betaClassSign gammaClassSign a b g
                < sigma := by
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
  have hAlphaLabelInjective : Function.Injective threeOneOneAlphaLabel := by
    intro first second heq
    apply Fin.ext
    simpa [threeOneOneAlphaLabel] using congrArg Fin.val heq
  have hAlphaNeThree : ∀ index : Fin 3,
      threeOneOneAlphaLabel index ≠ (3 : Fin 5) := by
    intro index heq
    have hval := congrArg Fin.val heq
    simp [threeOneOneAlphaLabel] at hval
    omega
  have hAlphaNeFour : ∀ index : Fin 3,
      threeOneOneAlphaLabel index ≠ (4 : Fin 5) := by
    intro index heq
    have hval := congrArg Fin.val heq
    simp [threeOneOneAlphaLabel] at hval
    omega
  have hrelabelNe : ∀ {first second : Fin 5}, first ≠ second →
      relabel first ≠ relabel second := fun hne => relabel.injective.ne hne
  have hdoubled : ∀ first second, first ≠ second →
      threeOneOneTripleDet a b g k value
        (threeOneOneAlphaLabel first) (threeOneOneAlphaLabel second) 3 ≤ 0 := by
    intro first second hne
    rw [← htransport (threeOneOneAlphaLabel first)
      (threeOneOneAlphaLabel second) 3]
    exact hrefusal _ _ _
      (hrelabelNe (hAlphaLabelInjective.ne hne))
      (hrelabelNe (hAlphaNeThree first))
      (hrelabelNe (hAlphaNeThree second))
  have honeEach : ∀ index,
      threeOneOneTripleDet a b g k value
        (threeOneOneAlphaLabel index) 3 4 ≤ 0 := by
    intro index
    rw [← htransport (threeOneOneAlphaLabel index) 3 4]
    exact hrefusal _ _ _
      (hrelabelNe (hAlphaNeThree index))
      (hrelabelNe (hAlphaNeFour index))
      (hrelabelNe (by decide))
  have hcertificate := threeOneOne_semantic_certificate_lt_one_all_k
    internalWeight value ha hb hg hinternalPos hinternalSum hmeanValue
    hvalueDistinct hdoubled honeEach
  have hclassSum :
      (weight (relabel 0)+weight (relabel 1)+weight (relabel 2))
        + weight (relabel 3) + weight (relabel 4) = 1 := by
    have h := threeOneOneClassWeights_sum_one shadow relabel
    simpa [threeOneOneAlphaClassWeight, threeOneOneBetaClassWeight,
      threeOneOneGammaClassWeight, shadow] using h
  have hreadingSq : ∀ index : Fin 5,
      (atom (relabel index) ⬝ᵥ frame.axis)^2
        = (threeOneOneReading a b g k value index)^2 := by
    intro index
    have hsign := threeOneOneRawOrientationSign_sq
      halphaOneSignSq halphaTwoSignSq hbetaClassSignSq hgammaClassSignSq index
    have hsquare := congrArg (fun scalar : ℝ => scalar^2) (hreading index)
    simpa only [mul_pow, hsign, one_mul] using hsquare
  have hAlphaLabelZero : threeOneOneAlphaLabel 0 = (0 : Fin 5) := by rfl
  have hAlphaLabelOne : threeOneOneAlphaLabel 1 = (1 : Fin 5) := by rfl
  have hAlphaLabelTwo : threeOneOneAlphaLabel 2 = (2 : Fin 5) := by rfl
  have hclassEnergyChart :
      threeOneOneRawAlphaEnergy atom weight frame relabel
          + threeOneOneRawBetaEnergy atom weight frame relabel
          + threeOneOneRawGammaEnergy atom weight frame relabel
        = (weight (relabel 0)+weight (relabel 1)+weight (relabel 2))
            * (∑ index, internalWeight index*(value index-a*k)^2)
          + weight (relabel 3)*(-(b*k))^2
          + weight (relabel 4)*(-(g*k))^2 := by
    rw [threeOneOneRawAlphaEnergy, threeOneOneRawBetaEnergy,
      threeOneOneRawGammaEnergy, Fin.sum_univ_three]
    rw [hAlphaLabelZero, hAlphaLabelOne, hAlphaLabelTwo,
      hreadingSq 0, hreadingSq 1, hreadingSq 2, hreadingSq 3, hreadingSq 4]
    simp [threeOneOneReading]
    dsimp [internalWeight, threeOneOneAlphaInternalWeight]
    simp only [Fin.sum_univ_three]
    rw [hAlphaLabelZero, hAlphaLabelOne, hAlphaLabelTwo]
    field_simp [ne_of_gt hAlphaWeightPos]
  have hclassEnergy :
      threeOneOneRawAlphaEnergy atom weight frame relabel
          + threeOneOneRawBetaEnergy atom weight frame relabel
          + threeOneOneRawGammaEnergy atom weight frame relabel = 1-sigma := by
    have hraw := defectParseval_axisEnergy atom weight frame.axisAxis sigma hparseval
    have hrelabel : ∑ index : Fin 5,
        weight (relabel index)*(atom (relabel index) ⬝ᵥ frame.axis)^2
          = 1-sigma := by
      calc
        _ = ∑ label : Fin 5, weight label*(atom label ⬝ᵥ frame.axis)^2 :=
          Equiv.sum_comp relabel
            (fun label => weight label*(atom label ⬝ᵥ frame.axis)^2)
        _ = 1-sigma := hraw
    simpa [threeOneOneRawAlphaEnergy, threeOneOneRawBetaEnergy,
      threeOneOneRawGammaEnergy, Fin.sum_univ_three,
      threeOneOneAlphaLabel, Fin.sum_univ_five, add_assoc] using hrelabel
  have haxisEnergy := threeOneOne_axisEnergy_eq internalWeight value
    hinternalSum hmeanValue hclassAlpha hclassBeta hclassGamma hclassSum
  let variance : ℝ := ∑ index, internalWeight index*(value index-2*a*k)^2
  have henergyShort : k^2
      + (weight (relabel 0)+weight (relabel 1)+weight (relabel 2))*variance
        = 1-sigma := by
    calc
      _ = (weight (relabel 0)+weight (relabel 1)+weight (relabel 2))
            * (∑ index, internalWeight index*(value index-a*k)^2)
          + weight (relabel 3)*(-(b*k))^2
          + weight (relabel 4)*(-(g*k))^2 := by
            simpa [variance] using haxisEnergy.symm
      _ = threeOneOneRawAlphaEnergy atom weight frame relabel
          + threeOneOneRawBetaEnergy atom weight frame relabel
          + threeOneOneRawGammaEnergy atom weight frame relabel :=
            hclassEnergyChart.symm
      _ = 1-sigma := hclassEnergy
  have hdenom : 0 < 2*a^2+1 := by positivity
  have hAlphaWeightEq :
      weight (relabel 0)+weight (relabel 1)+weight (relabel 2)
        = 1/(2*a^2+1) := by
    rw [eq_div_iff (ne_of_gt hdenom)]
    calc
      (weight (relabel 0)+weight (relabel 1)+weight (relabel 2))*(2*a^2+1)
          = (2*a^2+1)
              *(weight (relabel 0)+weight (relabel 1)+weight (relabel 2)) := by ring
      _ = 1 := hclassAlpha
  have hcertificateShort :
      3*k^2
        + 2*(weight (relabel 0)+weight (relabel 1)+weight (relabel 2))*variance
          < 1 := by
    rw [hAlphaWeightEq]
    simpa [variance, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
      using hcertificate
  have hmargin : k^2/2 < sigma-1/2 := by
    linarith
  have hAlphaCleared := (div_eq_iff (ne_of_gt hAlphaWeightPos)).mp hmeanAlpha
  have hBetaCleared := (div_eq_iff (ne_of_gt hBetaWeightPos)).mp hmeanBeta
  have hGammaCleared := (div_eq_iff (ne_of_gt hGammaWeightPos)).mp hmeanGamma
  have hmomentAlphaBeta :
      threeOneOneRawAlphaMoment weight
          (fun label => atom label ⬝ᵥ frame.axis) relabel
          alphaOneSign alphaTwoSign
        * threeOneOneRawBetaMoment weight
          (fun label => atom label ⬝ᵥ frame.axis) relabel betaClassSign
      = -2*(k^2/2)
          *(weight (relabel 0)+weight (relabel 1)+weight (relabel 2))
          * weight (relabel 3)*(a*b) := by
    rw [hAlphaCleared, hBetaCleared]
    ring
  have hmomentAlphaGamma :
      threeOneOneRawAlphaMoment weight
          (fun label => atom label ⬝ᵥ frame.axis) relabel
          alphaOneSign alphaTwoSign
        * threeOneOneRawGammaMoment weight
          (fun label => atom label ⬝ᵥ frame.axis) relabel gammaClassSign
      = -2*(k^2/2)
          *(weight (relabel 0)+weight (relabel 1)+weight (relabel 2))
          * weight (relabel 4)*(a*g) := by
    rw [hAlphaCleared, hGammaCleared]
    ring
  have hmomentBetaGamma :
      threeOneOneRawBetaMoment weight
          (fun label => atom label ⬝ᵥ frame.axis) relabel betaClassSign
        * threeOneOneRawGammaMoment weight
          (fun label => atom label ⬝ᵥ frame.axis) relabel gammaClassSign
      = -2*(k^2/2)*weight (relabel 3)*weight (relabel 4)*(-(b*g)) := by
    rw [hBetaCleared, hGammaCleared]
    ring
  have hcorrection := spikeProductCrossCorrection_eq_two_mul_amplitude
    hAlphaWeightPos hBetaWeightPos hGammaWeightPos
    (sq_pos_of_pos ha) (sq_pos_of_pos hb) (sq_pos_of_pos hg)
    hclassSum (by ring) (by ring) (by ring)
    hmomentAlphaBeta hmomentAlphaGamma hmomentBetaGamma
  have hcost := spikeProductCrossCost_eq_one_sub_sigma_add_two_mul_amplitude
    hclassEnergy hcorrection
  have hcostLt : threeOneOneRawProductCost atom weight frame relabel
      alphaOneSign alphaTwoSign betaClassSign gammaClassSign a b g < sigma := by
    exact spikeProductCrossCost_lt_sigma_of_amplitude_lt hcost hmargin
  refine ⟨relabel, a, b, g, alphaOneSign, alphaTwoSign, betaClassSign,
    gammaClassSign, k, ha, hb, hg, halphaOneSignSq, halphaTwoSignSq,
    hbetaClassSignSq, hgammaClassSignSq, ?_, hmargin, ?_⟩
  · exact hcertificate
  · exact hcostLt

end Gtz
