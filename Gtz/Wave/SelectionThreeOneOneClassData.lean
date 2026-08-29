/-
# Canonical scalar data of a relabeled `(3,1,1)` rank-two tie

The class permutation is fixed as `(alpha alpha alpha)(beta)(gamma)`.  This
module extracts the same three-class scalar geometry used by the selection
chart, but with the alpha class carrying three positive weights and the other
two classes singletons.  It also extracts the two square-one member signs in
the alpha class.
-/
import Gtz.Wave.SelectionThreeOneOneClassRelabel
import Gtz.Wave.SelectionCanonicalClassData

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

open Matrix Finset

noncomputable def threeOneOneAlphaClassWeight
    (design : WeightedDesign 5 2) (relabel : Equiv.Perm (Fin 5)) : ℝ :=
  design.weight (relabel 0) + design.weight (relabel 1)
    + design.weight (relabel 2)

noncomputable def threeOneOneBetaClassWeight
    (design : WeightedDesign 5 2) (relabel : Equiv.Perm (Fin 5)) : ℝ :=
  design.weight (relabel 3)

noncomputable def threeOneOneGammaClassWeight
    (design : WeightedDesign 5 2) (relabel : Equiv.Perm (Fin 5)) : ℝ :=
  design.weight (relabel 4)

noncomputable def threeOneOneAlphaClassExcess
    (design : WeightedDesign 5 2) (relabel : Equiv.Perm (Fin 5)) : ℝ :=
  leverageOf (design.atom (relabel 0)) - 1

noncomputable def threeOneOneBetaClassExcess
    (design : WeightedDesign 5 2) (relabel : Equiv.Perm (Fin 5)) : ℝ :=
  leverageOf (design.atom (relabel 3)) - 1

noncomputable def threeOneOneGammaClassExcess
    (design : WeightedDesign 5 2) (relabel : Equiv.Perm (Fin 5)) : ℝ :=
  leverageOf (design.atom (relabel 4)) - 1

noncomputable def threeOneOneAlphaBetaPairing
    (design : WeightedDesign 5 2) (relabel : Equiv.Perm (Fin 5)) : ℝ :=
  design.atom (relabel 0) ⬝ᵥ design.atom (relabel 3)

noncomputable def threeOneOneAlphaGammaPairing
    (design : WeightedDesign 5 2) (relabel : Equiv.Perm (Fin 5)) : ℝ :=
  design.atom (relabel 0) ⬝ᵥ design.atom (relabel 4)

noncomputable def threeOneOneBetaGammaPairing
    (design : WeightedDesign 5 2) (relabel : Equiv.Perm (Fin 5)) : ℝ :=
  design.atom (relabel 3) ⬝ᵥ design.atom (relabel 4)

/-- The five weights regroup into the three `(3,1,1)` class totals. -/
theorem threeOneOneClassWeights_sum_one
    (design : WeightedDesign 5 2) (relabel : Equiv.Perm (Fin 5)) :
    threeOneOneAlphaClassWeight design relabel
        + threeOneOneBetaClassWeight design relabel
        + threeOneOneGammaClassWeight design relabel = 1 := by
  have hsum : ∑ label : Fin 5, design.weight (relabel label) = 1 := by
    rw [Equiv.sum_comp relabel]
    exact design.weight_sum_one
  simpa [threeOneOneAlphaClassWeight, threeOneOneBetaClassWeight,
    threeOneOneGammaClassWeight, Fin.sum_univ_five, add_assoc] using hsum

/-- All three class totals are positive. -/
theorem threeOneOneClassWeights_pos
    (design : WeightedDesign 5 2) (relabel : Equiv.Perm (Fin 5)) :
    0 < threeOneOneAlphaClassWeight design relabel
      ∧ 0 < threeOneOneBetaClassWeight design relabel
      ∧ 0 < threeOneOneGammaClassWeight design relabel := by
  exact ⟨add_pos (add_pos (design.weight_pos (relabel 0))
      (design.weight_pos (relabel 1))) (design.weight_pos (relabel 2)),
    design.weight_pos (relabel 3), design.weight_pos (relabel 4)⟩

/-- The three leverage laws with the three-member alpha class expanded. -/
theorem threeOneOneClass_leverage_laws
    (design : WeightedDesign 5 2) (htie : IsTie design)
    (relabel : Equiv.Perm (Fin 5))
    (halpha : tieClass design (relabel 0)
      = {relabel 0, relabel 1, relabel 2})
    (hbeta : tieClass design (relabel 3) = {relabel 3})
    (hgamma : tieClass design (relabel 4) = {relabel 4}) :
    (2*threeOneOneAlphaClassExcess design relabel+1)
          * threeOneOneAlphaClassWeight design relabel = 1
      ∧ (2*threeOneOneBetaClassExcess design relabel+1)
          * threeOneOneBetaClassWeight design relabel = 1
      ∧ (2*threeOneOneGammaClassExcess design relabel+1)
          * threeOneOneGammaClassWeight design relabel = 1 := by
  have hheavy := heavy_of_isTie design htie
  have hnostrict := noStrictPair_of_isTie design htie
  have hAlpha := two_leverage_sub_one_mul_classWeight design hheavy hnostrict
    (relabel 0) (self_mem_tieClass design hheavy (relabel 0))
  have hBeta := two_leverage_sub_one_mul_classWeight design hheavy hnostrict
    (relabel 3) (self_mem_tieClass design hheavy (relabel 3))
  have hGamma := two_leverage_sub_one_mul_classWeight design hheavy hnostrict
    (relabel 4) (self_mem_tieClass design hheavy (relabel 4))
  have h01 : relabel 0 ≠ relabel 1 := by
    intro h
    have := relabel.injective h
    omega
  have h02 : relabel 0 ≠ relabel 2 := by
    intro h
    have := relabel.injective h
    omega
  have h12 : relabel 1 ≠ relabel 2 := by
    intro h
    have := relabel.injective h
    omega
  rw [halpha, Finset.sum_insert (by simp [h01, h02]),
    Finset.sum_pair h12] at hAlpha
  rw [hbeta, Finset.sum_singleton] at hBeta
  rw [hgamma, Finset.sum_singleton] at hGamma
  dsimp [threeOneOneAlphaClassExcess, threeOneOneBetaClassExcess,
    threeOneOneGammaClassExcess, threeOneOneAlphaClassWeight,
    threeOneOneBetaClassWeight, threeOneOneGammaClassWeight]
  constructor
  · nlinarith [hAlpha]
  constructor
  · nlinarith [hBeta]
  · nlinarith [hGamma]

/-- The three representative leverage excesses are strictly positive. -/
theorem threeOneOneClassExcesses_pos
    (design : WeightedDesign 5 2) (htie : IsTie design)
    (relabel : Equiv.Perm (Fin 5))
    (halpha : tieClass design (relabel 0)
      = {relabel 0, relabel 1, relabel 2})
    (hbeta : tieClass design (relabel 3) = {relabel 3})
    (hgamma : tieClass design (relabel 4) = {relabel 4}) :
    0 < threeOneOneAlphaClassExcess design relabel
      ∧ 0 < threeOneOneBetaClassExcess design relabel
      ∧ 0 < threeOneOneGammaClassExcess design relabel := by
  obtain ⟨hTa, hTb, hTg⟩ := threeOneOneClassWeights_pos design relabel
  have hsum := threeOneOneClassWeights_sum_one design relabel
  obtain ⟨hLa, hLb, hLg⟩ :=
    threeOneOneClass_leverage_laws design htie relabel halpha hbeta hgamma
  have hTaLt : threeOneOneAlphaClassWeight design relabel < 1 := by nlinarith
  have hTbLt : threeOneOneBetaClassWeight design relabel < 1 := by nlinarith
  have hTgLt : threeOneOneGammaClassWeight design relabel < 1 := by nlinarith
  constructor
  · by_contra hnot
    push Not at hnot
    have hprod := mul_nonpos_of_nonpos_of_nonneg hnot hTa.le
    nlinarith [hLa, hprod]
  constructor
  · by_contra hnot
    push Not at hnot
    have hprod := mul_nonpos_of_nonpos_of_nonneg hnot hTb.le
    nlinarith [hLb, hprod]
  · by_contra hnot
    push Not at hnot
    have hprod := mul_nonpos_of_nonpos_of_nonneg hnot hTg.le
    nlinarith [hLg, hprod]

/-- The representative cross-pairing squares equal products of excesses. -/
theorem threeOneOneClass_pairing_squares
    (design : WeightedDesign 5 2) (htie : IsTie design)
    (relabel : Equiv.Perm (Fin 5))
    (halpha : tieClass design (relabel 0)
      = {relabel 0, relabel 1, relabel 2})
    (hbeta : tieClass design (relabel 3) = {relabel 3}) :
    threeOneOneAlphaBetaPairing design relabel^2
        = threeOneOneAlphaClassExcess design relabel
          * threeOneOneBetaClassExcess design relabel
      ∧ threeOneOneAlphaGammaPairing design relabel^2
        = threeOneOneAlphaClassExcess design relabel
          * threeOneOneGammaClassExcess design relabel
      ∧ threeOneOneBetaGammaPairing design relabel^2
        = threeOneOneBetaClassExcess design relabel
          * threeOneOneGammaClassExcess design relabel := by
  have h03 : relabel 3 ∉ tieClass design (relabel 0) := by
    rw [halpha]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor
    · intro h
      have := relabel.injective h.symm
      omega
    constructor
    · intro h
      have := relabel.injective h.symm
      omega
    · intro h
      have := relabel.injective h.symm
      omega
  have h04 : relabel 4 ∉ tieClass design (relabel 0) := by
    rw [halpha]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor
    · intro h
      have := relabel.injective h.symm
      omega
    constructor
    · intro h
      have := relabel.injective h.symm
      omega
    · intro h
      have := relabel.injective h.symm
      omega
  have h34 : relabel 4 ∉ tieClass design (relabel 3) := by
    rw [hbeta]
    simp only [Finset.mem_singleton]
    intro h
    have := relabel.injective h.symm
    omega
  exact ⟨sq_pairing_eq_excess_mul_excess_of_not_mem_tieClass
      design htie (relabel 0) (relabel 3) h03,
    sq_pairing_eq_excess_mul_excess_of_not_mem_tieClass
      design htie (relabel 0) (relabel 4) h04,
    sq_pairing_eq_excess_mul_excess_of_not_mem_tieClass
      design htie (relabel 3) (relabel 4) h34⟩

/-- The three positive excesses obey the universal three-class cubic. -/
theorem threeOneOneClass_excess_relation
    (design : WeightedDesign 5 2) (htie : IsTie design)
    (relabel : Equiv.Perm (Fin 5))
    (halpha : tieClass design (relabel 0)
      = {relabel 0, relabel 1, relabel 2})
    (hbeta : tieClass design (relabel 3) = {relabel 3})
    (hgamma : tieClass design (relabel 4) = {relabel 4}) :
    4*threeOneOneAlphaClassExcess design relabel
        * threeOneOneBetaClassExcess design relabel
        * threeOneOneGammaClassExcess design relabel
      = threeOneOneAlphaClassExcess design relabel
        + threeOneOneBetaClassExcess design relabel
        + threeOneOneGammaClassExcess design relabel + 1 := by
  obtain ⟨hea, heb, heg⟩ :=
    threeOneOneClassExcesses_pos design htie relabel halpha hbeta hgamma
  obtain ⟨hLa, hLb, hLg⟩ :=
    threeOneOneClass_leverage_laws design htie relabel halpha hbeta hgamma
  exact rankTwoClass_excess_relation hea heb heg hLa hLb hLg
    (threeOneOneClassWeights_sum_one design relabel)

/-- The oriented product of the three representative pairings is negative. -/
theorem threeOneOneClass_pairing_product
    (design : WeightedDesign 5 2) (htie : IsTie design)
    (relabel : Equiv.Perm (Fin 5))
    (halpha : tieClass design (relabel 0)
      = {relabel 0, relabel 1, relabel 2})
    (hbeta : tieClass design (relabel 3) = {relabel 3})
    (hgamma : tieClass design (relabel 4) = {relabel 4}) :
    threeOneOneAlphaBetaPairing design relabel
        * threeOneOneAlphaGammaPairing design relabel
        * threeOneOneBetaGammaPairing design relabel
      = -(threeOneOneAlphaClassExcess design relabel
        * threeOneOneBetaClassExcess design relabel
        * threeOneOneGammaClassExcess design relabel) := by
  obtain ⟨h12, h13, h23⟩ :=
    threeOneOneClass_pairing_squares design htie relabel halpha hbeta
  have hexcess := threeOneOneClass_excess_relation
    design htie relabel halpha hbeta hgamma
  have hgramRaw := gram_three_fin_two_identity
    (design.atom (relabel 0)) (design.atom (relabel 3)) (design.atom (relabel 4))
  have hgram :
      (threeOneOneAlphaClassExcess design relabel+1)
          * (threeOneOneBetaClassExcess design relabel+1)
          * (threeOneOneGammaClassExcess design relabel+1)
        + 2*threeOneOneAlphaBetaPairing design relabel
          * threeOneOneAlphaGammaPairing design relabel
          * threeOneOneBetaGammaPairing design relabel
        - (threeOneOneAlphaClassExcess design relabel+1)
          * threeOneOneBetaGammaPairing design relabel^2
        - (threeOneOneBetaClassExcess design relabel+1)
          * threeOneOneAlphaGammaPairing design relabel^2
        - (threeOneOneGammaClassExcess design relabel+1)
          * threeOneOneAlphaBetaPairing design relabel^2 = 0 := by
    simpa [threeOneOneAlphaClassExcess, threeOneOneBetaClassExcess,
      threeOneOneGammaClassExcess, threeOneOneAlphaBetaPairing,
      threeOneOneAlphaGammaPairing, threeOneOneBetaGammaPairing,
      leverageOf_eq_dotProduct] using hgramRaw
  exact rankTwoClass_pairing_product hexcess h12 h13 h23 hgram

/-- The three class representatives enter the fixed `(ab,ag,-bg)` gauge. -/
theorem exists_threeOneOneCanonicalClass_orientation
    (design : WeightedDesign 5 2) (htie : IsTie design)
    (relabel : Equiv.Perm (Fin 5))
    (halpha : tieClass design (relabel 0)
      = {relabel 0, relabel 1, relabel 2})
    (hbeta : tieClass design (relabel 3) = {relabel 3})
    (hgamma : tieClass design (relabel 4) = {relabel 4}) :
    ∃ a b g signBeta signGamma : ℝ,
      0 < a ∧ 0 < b ∧ 0 < g
        ∧ a^2 = threeOneOneAlphaClassExcess design relabel
        ∧ b^2 = threeOneOneBetaClassExcess design relabel
        ∧ g^2 = threeOneOneGammaClassExcess design relabel
        ∧ a^2+b^2+g^2+1 = 4*a^2*b^2*g^2
        ∧ signBeta^2 = 1 ∧ signGamma^2 = 1
        ∧ signBeta*threeOneOneAlphaBetaPairing design relabel = a*b
        ∧ signGamma*threeOneOneAlphaGammaPairing design relabel = a*g
        ∧ signBeta*signGamma*threeOneOneBetaGammaPairing design relabel
            = -(b*g) := by
  obtain ⟨hea, heb, heg⟩ :=
    threeOneOneClassExcesses_pos design htie relabel halpha hbeta hgamma
  have hexcess := threeOneOneClass_excess_relation
    design htie relabel halpha hbeta hgamma
  obtain ⟨a, b, g, ha, hb, hg, ha2, hb2, hg2, hchart⟩ :=
    exists_selectionSqrtExcesses hea heb heg hexcess
  obtain ⟨h12, h13, h23⟩ :=
    threeOneOneClass_pairing_squares design htie relabel halpha hbeta
  have hproduct := threeOneOneClass_pairing_product
    design htie relabel halpha hbeta hgamma
  have h12Chart : threeOneOneAlphaBetaPairing design relabel^2 = a^2*b^2 := by
    rw [ha2, hb2]
    exact h12
  have h13Chart : threeOneOneAlphaGammaPairing design relabel^2 = a^2*g^2 := by
    rw [ha2, hg2]
    exact h13
  have hproductChart :
      threeOneOneAlphaBetaPairing design relabel
          * threeOneOneAlphaGammaPairing design relabel
          * threeOneOneBetaGammaPairing design relabel
        = -(a^2*b^2*g^2) := by
    rw [ha2, hb2, hg2]
    exact hproduct
  obtain ⟨signBeta, signGamma, hsBeta, hsGamma, hAB, hAG, hBG⟩ :=
    exists_selectionClass_orientation ha hb hg h12Chart h13Chart hproductChart
  exact ⟨a, b, g, signBeta, signGamma, ha, hb, hg, ha2, hb2, hg2,
    hchart, hsBeta, hsGamma, hAB, hAG, hBG⟩

/-- The second and third alpha members are square-one multiples of the first. -/
theorem exists_threeOneOneAlpha_memberSigns
    (design : WeightedDesign 5 2) (htie : IsTie design)
    (relabel : Equiv.Perm (Fin 5))
    (halpha : tieClass design (relabel 0)
      = {relabel 0, relabel 1, relabel 2}) :
    ∃ signOne signTwo : ℝ,
      signOne^2 = 1 ∧ signTwo^2 = 1
        ∧ design.atom (relabel 1) = signOne • design.atom (relabel 0)
        ∧ design.atom (relabel 2) = signTwo • design.atom (relabel 0) := by
  have honeMem : relabel 1 ∈ tieClass design (relabel 0) := by
    rw [halpha]
    simp
  have htwoMem : relabel 2 ∈ tieClass design (relabel 0) := by
    rw [halpha]
    simp
  obtain ⟨signOne, hsignOneSq, hsignOne⟩ :=
    exists_sq_eq_one_smul_of_mem_tieClass design htie honeMem
  obtain ⟨signTwo, hsignTwoSq, hsignTwo⟩ :=
    exists_sq_eq_one_smul_of_mem_tieClass design htie htwoMem
  exact ⟨signOne, signTwo, hsignOneSq, hsignTwoSq, hsignOne, hsignTwo⟩

/-- The five scalar signs putting the `(3,1,1)` shadows in one orientation. -/
def threeOneOneRawOrientationSign
    (alphaOneSign alphaTwoSign betaClassSign gammaClassSign : ℝ) : Fin 5 → ℝ :=
  ![1, alphaOneSign, alphaTwoSign, betaClassSign, gammaClassSign]

/-- A raw defect shadow after the canonical `(3,1,1)` relabeling and signs. -/
noncomputable def threeOneOneRawOrientedShadow
    (atom : Fin 5 → (Fin 3 → ℝ)) (frame : AxisFrame)
    (relabel : Equiv.Perm (Fin 5))
    (alphaOneSign alphaTwoSign betaClassSign gammaClassSign : ℝ)
    (label : Fin 5) : Fin 2 → ℝ :=
  threeOneOneRawOrientationSign alphaOneSign alphaTwoSign
      betaClassSign gammaClassSign label
    • selectionRawShadow atom frame (relabel label)

/-- Every canonical orientation sign has square one. -/
theorem threeOneOneRawOrientationSign_sq
    {alphaOneSign alphaTwoSign betaClassSign gammaClassSign : ℝ}
    (halphaOneSq : alphaOneSign^2 = 1)
    (halphaTwoSq : alphaTwoSign^2 = 1)
    (hbetaSq : betaClassSign^2 = 1)
    (hgammaSq : gammaClassSign^2 = 1) (label : Fin 5) :
    threeOneOneRawOrientationSign alphaOneSign alphaTwoSign
        betaClassSign gammaClassSign label ^ 2 = 1 := by
  fin_cases label <;>
    simp [threeOneOneRawOrientationSign, halphaOneSq, halphaTwoSq,
      hbetaSq, hgammaSq]

/-- Representative class data determine all twenty-five oriented shadow
Gram entries in the `(3,1,1)` order. -/
theorem threeOneOneRawOrientedShadow_gram_of_classData
    (atom : Fin 5 → (Fin 3 → ℝ)) (frame : AxisFrame)
    (relabel : Equiv.Perm (Fin 5))
    (alphaOneSign alphaTwoSign betaClassSign gammaClassSign a b g : ℝ)
    (halphaOneSq : alphaOneSign^2 = 1)
    (halphaTwoSq : alphaTwoSign^2 = 1)
    (halphaOne : selectionRawShadow atom frame (relabel 1)
      = alphaOneSign • selectionRawShadow atom frame (relabel 0))
    (halphaTwo : selectionRawShadow atom frame (relabel 2)
      = alphaTwoSign • selectionRawShadow atom frame (relabel 0))
    (halphaNorm : selectionRawShadow atom frame (relabel 0)
        ⬝ᵥ selectionRawShadow atom frame (relabel 0) = 1+a^2)
    (hbetaNorm : (betaClassSign • selectionRawShadow atom frame (relabel 3))
        ⬝ᵥ (betaClassSign • selectionRawShadow atom frame (relabel 3)) = 1+b^2)
    (hgammaNorm : (gammaClassSign • selectionRawShadow atom frame (relabel 4))
        ⬝ᵥ (gammaClassSign • selectionRawShadow atom frame (relabel 4)) = 1+g^2)
    (halphaBeta : selectionRawShadow atom frame (relabel 0)
        ⬝ᵥ (betaClassSign • selectionRawShadow atom frame (relabel 3)) = a*b)
    (halphaGamma : selectionRawShadow atom frame (relabel 0)
        ⬝ᵥ (gammaClassSign • selectionRawShadow atom frame (relabel 4)) = a*g)
    (hbetaGamma : (betaClassSign • selectionRawShadow atom frame (relabel 3))
        ⬝ᵥ (gammaClassSign • selectionRawShadow atom frame (relabel 4)) = -(b*g)) :
    ∀ left right : Fin 5,
      threeOneOneRawOrientedShadow atom frame relabel alphaOneSign alphaTwoSign
          betaClassSign gammaClassSign left
        ⬝ᵥ threeOneOneRawOrientedShadow atom frame relabel
          alphaOneSign alphaTwoSign betaClassSign gammaClassSign right
      = selectionStratumPlaneGram a b g
          (threeOneOneClass left) (threeOneOneClass right) := by
  have halphaOneOriented :
      alphaOneSign • selectionRawShadow atom frame (relabel 1)
        = selectionRawShadow atom frame (relabel 0) := by
    rw [halphaOne, smul_smul]
    rw [← pow_two, halphaOneSq, one_smul]
  have halphaTwoOriented :
      alphaTwoSign • selectionRawShadow atom frame (relabel 2)
        = selectionRawShadow atom frame (relabel 0) := by
    rw [halphaTwo, smul_smul]
    rw [← pow_two, halphaTwoSq, one_smul]
  let alphaShadow := selectionRawShadow atom frame (relabel 0)
  let betaShadow := betaClassSign • selectionRawShadow atom frame (relabel 3)
  let gammaShadow := gammaClassSign • selectionRawShadow atom frame (relabel 4)
  have horiented : ∀ label : Fin 5,
      threeOneOneRawOrientedShadow atom frame relabel alphaOneSign alphaTwoSign
          betaClassSign gammaClassSign label
        = ![alphaShadow, alphaShadow, alphaShadow, betaShadow, gammaShadow] label := by
    intro label
    fin_cases label
    · simp [threeOneOneRawOrientedShadow, threeOneOneRawOrientationSign,
        alphaShadow]
    · simpa [threeOneOneRawOrientedShadow, threeOneOneRawOrientationSign,
        alphaShadow] using halphaOneOriented
    · simpa [threeOneOneRawOrientedShadow, threeOneOneRawOrientationSign,
        alphaShadow] using halphaTwoOriented
    · simp [threeOneOneRawOrientedShadow, threeOneOneRawOrientationSign,
        betaShadow]
    · simp [threeOneOneRawOrientedShadow, threeOneOneRawOrientationSign,
        gammaShadow]
  have hAA : alphaShadow ⬝ᵥ alphaShadow = 1+a^2 := halphaNorm
  have hBB : betaShadow ⬝ᵥ betaShadow = 1+b^2 := hbetaNorm
  have hGG : gammaShadow ⬝ᵥ gammaShadow = 1+g^2 := hgammaNorm
  have hAB : alphaShadow ⬝ᵥ betaShadow = a*b := halphaBeta
  have hAG : alphaShadow ⬝ᵥ gammaShadow = a*g := halphaGamma
  have hBG : betaShadow ⬝ᵥ gammaShadow = -(b*g) := hbetaGamma
  have hBA : betaShadow ⬝ᵥ alphaShadow = a*b := by
    rw [dotProduct_comm]
    exact hAB
  have hGA : gammaShadow ⬝ᵥ alphaShadow = a*g := by
    rw [dotProduct_comm]
    exact hAG
  have hGB : gammaShadow ⬝ᵥ betaShadow = -(b*g) := by
    rw [dotProduct_comm]
    exact hBG
  intro left right
  rw [horiented left, horiented right]
  fin_cases left <;> fin_cases right <;>
    simp only [selectionStratumPlaneGram, threeOneOneClass, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four]
  all_goals assumption

end Gtz
