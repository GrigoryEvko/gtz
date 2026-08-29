/-
# Raw defect moments on the `(3,1,1)` shadow face

After the canonical class orientation, the defect cross moment regroups into
one three-member alpha moment and two singleton moments.  The rank-two Gram
kernel puts their class means on the usual ray `(ka,-kb,-kg)`.  Normalizing
the three alpha weights and shifting their oriented heights by `a*k` produces
exactly the probability vector and mean used by the strict three-point jaw.
-/
import Gtz.Wave.SelectionThreeOneOneClassData

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

open Matrix

noncomputable def threeOneOneRawAlphaMoment
    (weight height : Fin 5 → ℝ) (relabel : Equiv.Perm (Fin 5))
    (alphaOneSign alphaTwoSign : ℝ) : ℝ :=
  ∑ index : Fin 3,
    weight (relabel (threeOneOneAlphaLabel index))
      * (threeOneOneRawOrientationSign alphaOneSign alphaTwoSign 1 1
          (threeOneOneAlphaLabel index)
        * height (relabel (threeOneOneAlphaLabel index)))

noncomputable def threeOneOneRawBetaMoment
    (weight height : Fin 5 → ℝ) (relabel : Equiv.Perm (Fin 5))
    (betaClassSign : ℝ) : ℝ :=
  weight (relabel 3) * (betaClassSign * height (relabel 3))

noncomputable def threeOneOneRawGammaMoment
    (weight height : Fin 5 → ℝ) (relabel : Equiv.Perm (Fin 5))
    (gammaClassSign : ℝ) : ℝ :=
  weight (relabel 4) * (gammaClassSign * height (relabel 4))

/-- The raw cross moment regroups into the three oriented `(3,1,1)` classes. -/
theorem threeOneOneRaw_oriented_classMoment_vector_eq_zero
    (weight height : Fin 5 → ℝ) (shadow : Fin 5 → (Fin 2 → ℝ))
    (relabel : Equiv.Perm (Fin 5))
    (alphaOneSign alphaTwoSign betaClassSign gammaClassSign : ℝ)
    (hbetaSq : betaClassSign^2 = 1)
    (hgammaSq : gammaClassSign^2 = 1)
    (halphaOne : shadow (relabel 1) = alphaOneSign • shadow (relabel 0))
    (halphaTwo : shadow (relabel 2) = alphaTwoSign • shadow (relabel 0))
    (hcross : ∑ label, (weight label*height label) • shadow label = 0) :
    threeOneOneRawAlphaMoment weight height relabel alphaOneSign alphaTwoSign
          • shadow (relabel 0)
      + threeOneOneRawBetaMoment weight height relabel betaClassSign
          • (betaClassSign • shadow (relabel 3))
      + threeOneOneRawGammaMoment weight height relabel gammaClassSign
          • (gammaClassSign • shadow (relabel 4)) = 0 := by
  have hcrossRelabel : ∑ label, (weight (relabel label)*height (relabel label))
      • shadow (relabel label) = 0 := by
    exact (Equiv.sum_comp relabel
      (fun label => (weight label*height label) • shadow label)).trans hcross
  rw [Fin.sum_univ_five, halphaOne, halphaTwo] at hcrossRelabel
  have halphaCollapse :
      threeOneOneRawAlphaMoment weight height relabel alphaOneSign alphaTwoSign
          • shadow (relabel 0)
        = (weight (relabel 0)*height (relabel 0)) • shadow (relabel 0)
          + (weight (relabel 1)*height (relabel 1))
            • (alphaOneSign • shadow (relabel 0))
          + (weight (relabel 2)*height (relabel 2))
            • (alphaTwoSign • shadow (relabel 0)) := by
    funext coordinate
    simp [threeOneOneRawAlphaMoment, threeOneOneRawOrientationSign,
      threeOneOneAlphaLabel, Fin.sum_univ_three]
    ring
  have hbetaCollapse :
      threeOneOneRawBetaMoment weight height relabel betaClassSign
          • (betaClassSign • shadow (relabel 3))
        = (weight (relabel 3)*height (relabel 3)) • shadow (relabel 3) := by
    funext coordinate
    simp only [threeOneOneRawBetaMoment, Pi.smul_apply, smul_eq_mul]
    calc
      _ = betaClassSign^2
          * (weight (relabel 3)*height (relabel 3)*shadow (relabel 3) coordinate) := by
            ring
      _ = _ := by rw [hbetaSq]; ring
  have hgammaCollapse :
      threeOneOneRawGammaMoment weight height relabel gammaClassSign
          • (gammaClassSign • shadow (relabel 4))
        = (weight (relabel 4)*height (relabel 4)) • shadow (relabel 4) := by
    funext coordinate
    simp only [threeOneOneRawGammaMoment, Pi.smul_apply, smul_eq_mul]
    calc
      _ = gammaClassSign^2
          * (weight (relabel 4)*height (relabel 4)*shadow (relabel 4) coordinate) := by
            ring
      _ = _ := by rw [hgammaSq]; ring
  rw [halphaCollapse, hbetaCollapse, hgammaCollapse]
  simpa only [add_assoc] using hcrossRelabel

/-- Defect Parseval supplies the actual three-class oriented moment vector. -/
theorem threeOneOneDefect_oriented_classMoment_vector_eq_zero
    (atom : Fin 5 → (Fin 3 → ℝ)) (weight : Fin 5 → ℝ) (frame : AxisFrame)
    (relabel : Equiv.Perm (Fin 5))
    (alphaOneSign alphaTwoSign betaClassSign gammaClassSign sigma : ℝ)
    (hbetaSq : betaClassSign^2 = 1)
    (hgammaSq : gammaClassSign^2 = 1)
    (halphaOne : selectionRawShadow atom frame (relabel 1)
      = alphaOneSign • selectionRawShadow atom frame (relabel 0))
    (halphaTwo : selectionRawShadow atom frame (relabel 2)
      = alphaTwoSign • selectionRawShadow atom frame (relabel 0))
    (hparseval : ∑ label, weight label • atomMatrix (atom label)
      = 1 - sigma • atomMatrix frame.axis) :
    threeOneOneRawAlphaMoment weight
          (fun label => atom label ⬝ᵥ frame.axis) relabel alphaOneSign alphaTwoSign
          • selectionRawShadow atom frame (relabel 0)
      + threeOneOneRawBetaMoment weight
          (fun label => atom label ⬝ᵥ frame.axis) relabel betaClassSign
          • (betaClassSign • selectionRawShadow atom frame (relabel 3))
      + threeOneOneRawGammaMoment weight
          (fun label => atom label ⬝ᵥ frame.axis) relabel gammaClassSign
          • (gammaClassSign • selectionRawShadow atom frame (relabel 4)) = 0 := by
  exact threeOneOneRaw_oriented_classMoment_vector_eq_zero
    weight (fun label => atom label ⬝ᵥ frame.axis) (selectionRawShadow atom frame)
    relabel alphaOneSign alphaTwoSign betaClassSign gammaClassSign
    hbetaSq hgammaSq halphaOne halphaTwo
    (defectParseval_shadowCross_vector atom weight frame sigma hparseval)

/-- The oriented moments obey the three scalar equations of the fixed Gram. -/
theorem threeOneOneRaw_oriented_classMoment_kernel
    (weight height : Fin 5 → ℝ) (shadow : Fin 5 → (Fin 2 → ℝ))
    (relabel : Equiv.Perm (Fin 5))
    (alphaOneSign alphaTwoSign betaClassSign gammaClassSign a b g : ℝ)
    (hbetaSq : betaClassSign^2 = 1)
    (hgammaSq : gammaClassSign^2 = 1)
    (halphaOne : shadow (relabel 1) = alphaOneSign • shadow (relabel 0))
    (halphaTwo : shadow (relabel 2) = alphaTwoSign • shadow (relabel 0))
    (hcross : ∑ label, (weight label*height label) • shadow label = 0)
    (halphaNorm : shadow (relabel 0) ⬝ᵥ shadow (relabel 0) = 1+a^2)
    (hbetaNorm : (betaClassSign • shadow (relabel 3))
        ⬝ᵥ (betaClassSign • shadow (relabel 3)) = 1+b^2)
    (hgammaNorm : (gammaClassSign • shadow (relabel 4))
        ⬝ᵥ (gammaClassSign • shadow (relabel 4)) = 1+g^2)
    (halphaBeta : shadow (relabel 0)
        ⬝ᵥ (betaClassSign • shadow (relabel 3)) = a*b)
    (halphaGamma : shadow (relabel 0)
        ⬝ᵥ (gammaClassSign • shadow (relabel 4)) = a*g)
    (hbetaGamma : (betaClassSign • shadow (relabel 3))
        ⬝ᵥ (gammaClassSign • shadow (relabel 4)) = -(b*g)) :
    (1+a^2)*threeOneOneRawAlphaMoment weight height relabel
          alphaOneSign alphaTwoSign
        + a*b*threeOneOneRawBetaMoment weight height relabel betaClassSign
        + a*g*threeOneOneRawGammaMoment weight height relabel gammaClassSign = 0
      ∧ a*b*threeOneOneRawAlphaMoment weight height relabel
          alphaOneSign alphaTwoSign
        + (1+b^2)*threeOneOneRawBetaMoment weight height relabel betaClassSign
        - b*g*threeOneOneRawGammaMoment weight height relabel gammaClassSign = 0
      ∧ a*g*threeOneOneRawAlphaMoment weight height relabel
          alphaOneSign alphaTwoSign
        - b*g*threeOneOneRawBetaMoment weight height relabel betaClassSign
        + (1+g^2)*threeOneOneRawGammaMoment weight height relabel gammaClassSign = 0 := by
  have hvector := threeOneOneRaw_oriented_classMoment_vector_eq_zero
    weight height shadow relabel alphaOneSign alphaTwoSign betaClassSign
      gammaClassSign hbetaSq hgammaSq halphaOne halphaTwo hcross
  have hfirst := congrArg (fun vec => shadow (relabel 0) ⬝ᵥ vec) hvector
  have hsecond := congrArg
    (fun vec => (betaClassSign • shadow (relabel 3)) ⬝ᵥ vec) hvector
  have hthird := congrArg
    (fun vec => (gammaClassSign • shadow (relabel 4)) ⬝ᵥ vec) hvector
  simp only [dotProduct_add, dotProduct_smul, smul_dotProduct,
    smul_eq_mul, dotProduct_zero] at hfirst hsecond hthird
  have hBA : betaClassSign * (shadow (relabel 3) ⬝ᵥ shadow (relabel 0))
      = a*b := by
    rw [dotProduct_comm]
    simpa only [dotProduct_smul, smul_eq_mul] using halphaBeta
  have hGA : gammaClassSign * (shadow (relabel 4) ⬝ᵥ shadow (relabel 0))
      = a*g := by
    rw [dotProduct_comm]
    simpa only [dotProduct_smul, smul_eq_mul] using halphaGamma
  have hBBraw := hbetaNorm
  have hGGraw := hgammaNorm
  have hBGraw := hbetaGamma
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
    at hBBraw hGGraw hBGraw
  have hGB : betaClassSign *
      (gammaClassSign * (shadow (relabel 4) ⬝ᵥ shadow (relabel 3))) = -(b*g) := by
    rw [dotProduct_comm]
    nlinarith [hBGraw]
  rw [halphaNorm] at hfirst
  have hAB : betaClassSign * (shadow (relabel 0) ⬝ᵥ shadow (relabel 3))
      = a*b := by simpa only [dotProduct_smul, smul_eq_mul] using halphaBeta
  have hAG : gammaClassSign * (shadow (relabel 0) ⬝ᵥ shadow (relabel 4))
      = a*g := by simpa only [dotProduct_smul, smul_eq_mul] using halphaGamma
  rw [hAB, hAG] at hfirst
  rw [hBA, hBBraw, hBGraw] at hsecond
  rw [hGA, hGB, hGGraw] at hthird
  exact ⟨by nlinarith [hfirst], by nlinarith [hsecond], by nlinarith [hthird]⟩

/-- The true defect system supplies the three canonical moment equations. -/
theorem threeOneOneDefect_oriented_classMoment_kernel
    (atom : Fin 5 → (Fin 3 → ℝ)) (weight : Fin 5 → ℝ) (frame : AxisFrame)
    (relabel : Equiv.Perm (Fin 5))
    (alphaOneSign alphaTwoSign betaClassSign gammaClassSign a b g sigma : ℝ)
    (hbetaSq : betaClassSign^2 = 1)
    (hgammaSq : gammaClassSign^2 = 1)
    (halphaOne : selectionRawShadow atom frame (relabel 1)
      = alphaOneSign • selectionRawShadow atom frame (relabel 0))
    (halphaTwo : selectionRawShadow atom frame (relabel 2)
      = alphaTwoSign • selectionRawShadow atom frame (relabel 0))
    (hparseval : ∑ label, weight label • atomMatrix (atom label)
      = 1 - sigma • atomMatrix frame.axis)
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
    (1+a^2)*threeOneOneRawAlphaMoment weight
          (fun label => atom label ⬝ᵥ frame.axis) relabel alphaOneSign alphaTwoSign
        + a*b*threeOneOneRawBetaMoment weight
          (fun label => atom label ⬝ᵥ frame.axis) relabel betaClassSign
        + a*g*threeOneOneRawGammaMoment weight
          (fun label => atom label ⬝ᵥ frame.axis) relabel gammaClassSign = 0
      ∧ a*b*threeOneOneRawAlphaMoment weight
          (fun label => atom label ⬝ᵥ frame.axis) relabel alphaOneSign alphaTwoSign
        + (1+b^2)*threeOneOneRawBetaMoment weight
          (fun label => atom label ⬝ᵥ frame.axis) relabel betaClassSign
        - b*g*threeOneOneRawGammaMoment weight
          (fun label => atom label ⬝ᵥ frame.axis) relabel gammaClassSign = 0
      ∧ a*g*threeOneOneRawAlphaMoment weight
          (fun label => atom label ⬝ᵥ frame.axis) relabel alphaOneSign alphaTwoSign
        - b*g*threeOneOneRawBetaMoment weight
          (fun label => atom label ⬝ᵥ frame.axis) relabel betaClassSign
        + (1+g^2)*threeOneOneRawGammaMoment weight
          (fun label => atom label ⬝ᵥ frame.axis) relabel gammaClassSign = 0 := by
  exact threeOneOneRaw_oriented_classMoment_kernel
    weight (fun label => atom label ⬝ᵥ frame.axis) (selectionRawShadow atom frame)
    relabel alphaOneSign alphaTwoSign betaClassSign gammaClassSign a b g
    hbetaSq hgammaSq halphaOne halphaTwo
    (defectParseval_shadowCross_vector atom weight frame sigma hparseval)
    halphaNorm hbetaNorm hgammaNorm halphaBeta halphaGamma hbetaGamma

/-- Normalized positive weights on the three alpha members. -/
noncomputable def threeOneOneAlphaInternalWeight
    (weight : Fin 5 → ℝ) (relabel : Equiv.Perm (Fin 5)) (index : Fin 3) : ℝ :=
  weight (relabel (threeOneOneAlphaLabel index))
    / (weight (relabel 0)+weight (relabel 1)+weight (relabel 2))

/-- Shifted oriented alpha readings consumed by the strict jaw. -/
noncomputable def threeOneOneAlphaShiftedValue
    (atom : Fin 5 → (Fin 3 → ℝ)) (frame : AxisFrame)
    (relabel : Equiv.Perm (Fin 5)) (alphaOneSign alphaTwoSign a k : ℝ)
    (index : Fin 3) : ℝ :=
  threeOneOneRawOrientationSign alphaOneSign alphaTwoSign 1 1
      (threeOneOneAlphaLabel index)
    * (atom (relabel (threeOneOneAlphaLabel index)) ⬝ᵥ frame.axis) + a*k

theorem threeOneOneAlphaInternalWeight_pos
    (weight : Fin 5 → ℝ) (relabel : Equiv.Perm (Fin 5))
    (hweightPos : ∀ label, 0 < weight label) (index : Fin 3) :
    0 < threeOneOneAlphaInternalWeight weight relabel index := by
  apply div_pos (hweightPos _)
  exact add_pos (add_pos (hweightPos (relabel 0)) (hweightPos (relabel 1)))
    (hweightPos (relabel 2))

theorem threeOneOneAlphaInternalWeight_sum_one
    (weight : Fin 5 → ℝ) (relabel : Equiv.Perm (Fin 5))
    (hweightPos : ∀ label, 0 < weight label) :
    ∑ index, threeOneOneAlphaInternalWeight weight relabel index = 1 := by
  have hden : weight (relabel 0)+weight (relabel 1)+weight (relabel 2) ≠ 0 :=
    ne_of_gt (add_pos (add_pos (hweightPos (relabel 0)) (hweightPos (relabel 1)))
      (hweightPos (relabel 2)))
  simp [threeOneOneAlphaInternalWeight, threeOneOneAlphaLabel,
    Fin.sum_univ_three]
  field_simp

/-- The normalized shifted alpha readings have mean `2*a*k`. -/
theorem threeOneOneAlphaShiftedValue_mean
    (atom : Fin 5 → (Fin 3 → ℝ)) (weight : Fin 5 → ℝ) (frame : AxisFrame)
    (relabel : Equiv.Perm (Fin 5)) (alphaOneSign alphaTwoSign a k : ℝ)
    (hweightPos : ∀ label, 0 < weight label)
    (hmean : threeOneOneRawAlphaMoment weight
        (fun label => atom label ⬝ᵥ frame.axis) relabel alphaOneSign alphaTwoSign
          / (weight (relabel 0)+weight (relabel 1)+weight (relabel 2)) = k*a) :
    ∑ index, threeOneOneAlphaInternalWeight weight relabel index
        * threeOneOneAlphaShiftedValue atom frame relabel
            alphaOneSign alphaTwoSign a k index = 2*a*k := by
  have hden : 0 < weight (relabel 0)+weight (relabel 1)+weight (relabel 2) :=
    add_pos (add_pos (hweightPos (relabel 0)) (hweightPos (relabel 1)))
      (hweightPos (relabel 2))
  have hcleared := (div_eq_iff (ne_of_gt hden)).mp hmean
  simp [threeOneOneRawAlphaMoment, threeOneOneRawOrientationSign,
    threeOneOneAlphaInternalWeight, threeOneOneAlphaShiftedValue,
    threeOneOneAlphaLabel, Fin.sum_univ_three] at hcleared ⊢
  field_simp [ne_of_gt hden]
  nlinarith [hcleared]

/-- Equal oriented shadows but distinct raw labels force distinct oriented
axis readings under raw primitivity. -/
theorem orientedAxisReading_ne_of_orientedRawShadow_eq
    {size : ℕ} (atom : Fin size → (Fin 3 → ℝ)) (frame : AxisFrame)
    (hprimitive : ∀ (keptLabel dropLabel : Fin size) (ratio : ℝ),
      keptLabel ≠ dropLabel → atom dropLabel ≠ ratio • atom keptLabel)
    {firstLabel secondLabel : Fin size} (hdistinct : firstLabel ≠ secondLabel)
    {firstSign secondSign : ℝ}
    (hfirstSq : firstSign^2 = 1) (hsecondSq : secondSign^2 = 1)
    (hshadow : firstSign • ![atom firstLabel ⬝ᵥ frame.pOne,
          atom firstLabel ⬝ᵥ frame.pTwo]
      = secondSign • ![atom secondLabel ⬝ᵥ frame.pOne,
          atom secondLabel ⬝ᵥ frame.pTwo]) :
    firstSign*(atom firstLabel ⬝ᵥ frame.axis)
      ≠ secondSign*(atom secondLabel ⬝ᵥ frame.axis) := by
  have hrawShadow : ![atom secondLabel ⬝ᵥ frame.pOne,
        atom secondLabel ⬝ᵥ frame.pTwo]
      = (secondSign*firstSign) • ![atom firstLabel ⬝ᵥ frame.pOne,
          atom firstLabel ⬝ᵥ frame.pTwo] := by
    funext coordinate
    have hentry := congrFun hshadow coordinate
    simp only [Pi.smul_apply, smul_eq_mul] at hentry ⊢
    calc
      _ = secondSign^2 * ![atom secondLabel ⬝ᵥ frame.pOne,
          atom secondLabel ⬝ᵥ frame.pTwo] coordinate := by rw [hsecondSq]; ring
      _ = secondSign * (secondSign * ![atom secondLabel ⬝ᵥ frame.pOne,
          atom secondLabel ⬝ᵥ frame.pTwo] coordinate) := by ring
      _ = secondSign * (firstSign * ![atom firstLabel ⬝ᵥ frame.pOne,
          atom firstLabel ⬝ᵥ frame.pTwo] coordinate) := by rw [← hentry]
      _ = _ := by ring
  have hne := axisReading_ne_smul_of_rawShadow_smul_of_noParallel
    atom frame hprimitive hdistinct (secondSign*firstSign) hrawShadow
  intro heq
  apply hne
  calc
    atom secondLabel ⬝ᵥ frame.axis
        = secondSign^2*(atom secondLabel ⬝ᵥ frame.axis) := by
            rw [hsecondSq]; ring
    _ = secondSign*(secondSign*(atom secondLabel ⬝ᵥ frame.axis)) := by ring
    _ = secondSign*(firstSign*(atom firstLabel ⬝ᵥ frame.axis)) := by rw [← heq]
    _ = secondSign*firstSign*(atom firstLabel ⬝ᵥ frame.axis) := by ring

/-- Raw primitivity makes the three shifted alpha readings pairwise distinct. -/
theorem threeOneOneAlphaShiftedValue_pairwise_ne
    (atom : Fin 5 → (Fin 3 → ℝ)) (frame : AxisFrame)
    (relabel : Equiv.Perm (Fin 5)) (alphaOneSign alphaTwoSign a k : ℝ)
    (halphaOneSq : alphaOneSign^2 = 1)
    (halphaTwoSq : alphaTwoSign^2 = 1)
    (halphaOne : selectionRawShadow atom frame (relabel 1)
      = alphaOneSign • selectionRawShadow atom frame (relabel 0))
    (halphaTwo : selectionRawShadow atom frame (relabel 2)
      = alphaTwoSign • selectionRawShadow atom frame (relabel 0))
    (hprimitive : ∀ (keptLabel dropLabel : Fin 5) (ratio : ℝ),
      keptLabel ≠ dropLabel → atom dropLabel ≠ ratio • atom keptLabel) :
    ∀ first second, first ≠ second →
      threeOneOneAlphaShiftedValue atom frame relabel
          alphaOneSign alphaTwoSign a k first
        ≠ threeOneOneAlphaShiftedValue atom frame relabel
          alphaOneSign alphaTwoSign a k second := by
  have horiented : ∀ index : Fin 3,
      threeOneOneRawOrientationSign alphaOneSign alphaTwoSign 1 1
          (threeOneOneAlphaLabel index)
        • selectionRawShadow atom frame (relabel (threeOneOneAlphaLabel index))
      = selectionRawShadow atom frame (relabel 0) := by
    intro index
    fin_cases index
    · simp [threeOneOneRawOrientationSign, threeOneOneAlphaLabel]
    · simp [threeOneOneRawOrientationSign, threeOneOneAlphaLabel, halphaOne,
        smul_smul, ← pow_two, halphaOneSq]
    · simp [threeOneOneRawOrientationSign, threeOneOneAlphaLabel, halphaTwo,
        smul_smul, ← pow_two, halphaTwoSq]
  intro first second hne heq
  have hlabelNe : threeOneOneAlphaLabel first ≠ threeOneOneAlphaLabel second := by
    intro h
    apply hne
    apply Fin.ext
    simpa [threeOneOneAlphaLabel] using congrArg Fin.val h
  have hrelabelNe : relabel (threeOneOneAlphaLabel first)
      ≠ relabel (threeOneOneAlphaLabel second) :=
    fun h => hlabelNe (relabel.injective h)
  have hfirstSignSq := threeOneOneRawOrientationSign_sq
    (alphaOneSign := alphaOneSign) (alphaTwoSign := alphaTwoSign)
    (betaClassSign := (1 : ℝ)) (gammaClassSign := (1 : ℝ))
    halphaOneSq halphaTwoSq (by norm_num) (by norm_num)
    (threeOneOneAlphaLabel first)
  have hsecondSignSq := threeOneOneRawOrientationSign_sq
    (alphaOneSign := alphaOneSign) (alphaTwoSign := alphaTwoSign)
    (betaClassSign := (1 : ℝ)) (gammaClassSign := (1 : ℝ))
    halphaOneSq halphaTwoSq (by norm_num) (by norm_num)
    (threeOneOneAlphaLabel second)
  have hheightNe := orientedAxisReading_ne_of_orientedRawShadow_eq
    atom frame hprimitive hrelabelNe
    hfirstSignSq hsecondSignSq ((horiented first).trans (horiented second).symm)
  apply hheightNe
  dsimp [threeOneOneAlphaShiftedValue] at heq
  linarith

end Gtz
