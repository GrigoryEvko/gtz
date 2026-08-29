/-
# Regrouping raw defect-Parseval data into canonical class moments

This is the raw counterpart of `SelectionAxisMomentData`.  It takes arbitrary
five-atom functions satisfying the rank-one defect equation, builds their two
coordinate plane shadows, and regroups the resulting cross-moment vector by the
canonical permutation and square-one signs.  No `WeightedDesign` structure is
assumed for the five surviving atoms.
-/
import Gtz.Wave.SelectionDefectParseval

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

open Matrix

noncomputable def selectionRawShadow
    (atom : Fin 5 → (Fin 3 → ℝ)) (frame : AxisFrame) (label : Fin 5) : Fin 2 → ℝ :=
  ![atom label ⬝ᵥ frame.pOne, atom label ⬝ᵥ frame.pTwo]

noncomputable def selectionRawAlphaMoment
    (weight height : Fin 5 → ℝ) (relabel : Equiv.Perm (Fin 5)) : ℝ :=
  weight (relabel 0) * height (relabel 0)

noncomputable def selectionRawBetaMoment
    (weight height : Fin 5 → ℝ) (relabel : Equiv.Perm (Fin 5))
    (memberSign classSign : ℝ) : ℝ :=
  weight (relabel 1) * (classSign*height (relabel 1))
    + weight (relabel 2) * (classSign*memberSign*height (relabel 2))

noncomputable def selectionRawGammaMoment
    (weight height : Fin 5 → ℝ) (relabel : Equiv.Perm (Fin 5))
    (memberSign classSign : ℝ) : ℝ :=
  weight (relabel 3) * (classSign*height (relabel 3))
    + weight (relabel 4) * (classSign*memberSign*height (relabel 4))

/-- The raw rank-one defect equation gives a zero vector of weighted
height-times-shadow readings. -/
theorem defectParseval_shadowCross_vector
    (atom : Fin 5 → (Fin 3 → ℝ)) (weight : Fin 5 → ℝ) (frame : AxisFrame)
    (sigma : ℝ)
    (hparseval : ∑ label, weight label • atomMatrix (atom label)
      = 1 - sigma • atomMatrix frame.axis) :
    ∑ label, (weight label * (atom label ⬝ᵥ frame.axis))
      • selectionRawShadow atom frame label = 0 := by
  have hperpOne : frame.axis ⬝ᵥ frame.pOne = 0 := by
    rw [dotProduct_comm]
    exact frame.oneAxis
  have hperpTwo : frame.axis ⬝ᵥ frame.pTwo = 0 := by
    rw [dotProduct_comm]
    exact frame.twoAxis
  have hcrossOne := defectParseval_axisCross atom weight hperpOne sigma hparseval
  have hcrossTwo := defectParseval_axisCross atom weight hperpTwo sigma hparseval
  funext coordinate
  fin_cases coordinate
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      selectionRawShadow, Matrix.cons_val_zero, Pi.zero_apply]
    simpa [mul_assoc] using hcrossOne
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      selectionRawShadow, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.zero_apply]
    simpa [mul_assoc] using hcrossTwo

/-- **THE RAW CROSS-MOMENT VECTOR REGROUPS INTO THREE ORIENTED CLASSES.** -/
theorem selectionRaw_oriented_classMoment_vector_eq_zero
    (weight height : Fin 5 → ℝ) (shadow : Fin 5 → (Fin 2 → ℝ))
    (relabel : Equiv.Perm (Fin 5))
    (betaMemberSign gammaMemberSign betaClassSign gammaClassSign : ℝ)
    (hbetaClassSq : betaClassSign^2 = 1)
    (hgammaClassSq : gammaClassSign^2 = 1)
    (hbetaMember : shadow (relabel 2)
      = betaMemberSign • shadow (relabel 1))
    (hgammaMember : shadow (relabel 4)
      = gammaMemberSign • shadow (relabel 3))
    (hcross : ∑ label, (weight label*height label) • shadow label = 0) :
    selectionRawAlphaMoment weight height relabel • shadow (relabel 0)
      + selectionRawBetaMoment weight height relabel betaMemberSign betaClassSign
          • (betaClassSign • shadow (relabel 1))
      + selectionRawGammaMoment weight height relabel gammaMemberSign gammaClassSign
          • (gammaClassSign • shadow (relabel 3)) = 0 := by
  have hcrossRelabel : ∑ label, (weight (relabel label)*height (relabel label))
      • shadow (relabel label) = 0 := by
    exact (Equiv.sum_comp relabel
      (fun label => (weight label*height label) • shadow label)).trans hcross
  rw [Fin.sum_univ_five, hbetaMember, hgammaMember] at hcrossRelabel
  have hbetaCollapse :
      selectionRawBetaMoment weight height relabel betaMemberSign betaClassSign
          • (betaClassSign • shadow (relabel 1))
        = (weight (relabel 1)*height (relabel 1)) • shadow (relabel 1)
          + (weight (relabel 2)*height (relabel 2))
            • (betaMemberSign • shadow (relabel 1)) := by
    funext coordinate
    simp only [selectionRawBetaMoment, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc
      _ = betaClassSign^2 *
          (weight (relabel 1)*height (relabel 1)*shadow (relabel 1) coordinate
            + weight (relabel 2)*height (relabel 2)*betaMemberSign
              * shadow (relabel 1) coordinate) := by ring
      _ = _ := by rw [hbetaClassSq]; ring
  have hgammaCollapse :
      selectionRawGammaMoment weight height relabel gammaMemberSign gammaClassSign
          • (gammaClassSign • shadow (relabel 3))
        = (weight (relabel 3)*height (relabel 3)) • shadow (relabel 3)
          + (weight (relabel 4)*height (relabel 4))
            • (gammaMemberSign • shadow (relabel 3)) := by
    funext coordinate
    simp only [selectionRawGammaMoment, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc
      _ = gammaClassSign^2 *
          (weight (relabel 3)*height (relabel 3)*shadow (relabel 3) coordinate
            + weight (relabel 4)*height (relabel 4)*gammaMemberSign
              * shadow (relabel 3) coordinate) := by ring
      _ = _ := by rw [hgammaClassSq]; ring
  rw [hbetaCollapse, hgammaCollapse]
  dsimp [selectionRawAlphaMoment]
  simpa only [add_assoc] using hcrossRelabel

/-- **THE TRUE DEFECT SYSTEM REGROUPS INTO THE CANONICAL CLASS MOMENTS.** -/
theorem selectionDefect_oriented_classMoment_vector_eq_zero
    (atom : Fin 5 → (Fin 3 → ℝ)) (weight : Fin 5 → ℝ) (frame : AxisFrame)
    (relabel : Equiv.Perm (Fin 5))
    (betaMemberSign gammaMemberSign betaClassSign gammaClassSign sigma : ℝ)
    (hbetaClassSq : betaClassSign^2 = 1)
    (hgammaClassSq : gammaClassSign^2 = 1)
    (hbetaMember : selectionRawShadow atom frame (relabel 2)
      = betaMemberSign • selectionRawShadow atom frame (relabel 1))
    (hgammaMember : selectionRawShadow atom frame (relabel 4)
      = gammaMemberSign • selectionRawShadow atom frame (relabel 3))
    (hparseval : ∑ label, weight label • atomMatrix (atom label)
      = 1 - sigma • atomMatrix frame.axis) :
    selectionRawAlphaMoment weight (fun label => atom label ⬝ᵥ frame.axis) relabel
          • selectionRawShadow atom frame (relabel 0)
      + selectionRawBetaMoment weight (fun label => atom label ⬝ᵥ frame.axis)
          relabel betaMemberSign betaClassSign
          • (betaClassSign • selectionRawShadow atom frame (relabel 1))
      + selectionRawGammaMoment weight (fun label => atom label ⬝ᵥ frame.axis)
          relabel gammaMemberSign gammaClassSign
          • (gammaClassSign • selectionRawShadow atom frame (relabel 3)) = 0 := by
  exact selectionRaw_oriented_classMoment_vector_eq_zero
    weight (fun label => atom label ⬝ᵥ frame.axis) (selectionRawShadow atom frame)
    relabel betaMemberSign gammaMemberSign betaClassSign gammaClassSign
    hbetaClassSq hgammaClassSq hbetaMember hgammaMember
    (defectParseval_shadowCross_vector atom weight frame sigma hparseval)

/-- The raw oriented class moments obey the three scalar equations of the fixed
selection Gram. -/
theorem selectionRaw_oriented_classMoment_kernel
    (weight height : Fin 5 → ℝ) (shadow : Fin 5 → (Fin 2 → ℝ))
    (relabel : Equiv.Perm (Fin 5))
    (betaMemberSign gammaMemberSign betaClassSign gammaClassSign a b g : ℝ)
    (hbetaClassSq : betaClassSign^2 = 1)
    (hgammaClassSq : gammaClassSign^2 = 1)
    (hbetaMember : shadow (relabel 2)
      = betaMemberSign • shadow (relabel 1))
    (hgammaMember : shadow (relabel 4)
      = gammaMemberSign • shadow (relabel 3))
    (hcross : ∑ label, (weight label*height label) • shadow label = 0)
    (halphaNorm : shadow (relabel 0) ⬝ᵥ shadow (relabel 0) = 1+a^2)
    (hbetaNorm : (betaClassSign • shadow (relabel 1))
        ⬝ᵥ (betaClassSign • shadow (relabel 1)) = 1+b^2)
    (hgammaNorm : (gammaClassSign • shadow (relabel 3))
        ⬝ᵥ (gammaClassSign • shadow (relabel 3)) = 1+g^2)
    (halphaBeta : shadow (relabel 0)
        ⬝ᵥ (betaClassSign • shadow (relabel 1)) = a*b)
    (halphaGamma : shadow (relabel 0)
        ⬝ᵥ (gammaClassSign • shadow (relabel 3)) = a*g)
    (hbetaGamma : (betaClassSign • shadow (relabel 1))
        ⬝ᵥ (gammaClassSign • shadow (relabel 3)) = -(b*g)) :
    (1+a^2)*selectionRawAlphaMoment weight height relabel
        + a*b*selectionRawBetaMoment weight height relabel
          betaMemberSign betaClassSign
        + a*g*selectionRawGammaMoment weight height relabel
          gammaMemberSign gammaClassSign = 0
      ∧ a*b*selectionRawAlphaMoment weight height relabel
        + (1+b^2)*selectionRawBetaMoment weight height relabel
          betaMemberSign betaClassSign
        - b*g*selectionRawGammaMoment weight height relabel
          gammaMemberSign gammaClassSign = 0
      ∧ a*g*selectionRawAlphaMoment weight height relabel
        - b*g*selectionRawBetaMoment weight height relabel
          betaMemberSign betaClassSign
        + (1+g^2)*selectionRawGammaMoment weight height relabel
          gammaMemberSign gammaClassSign = 0 := by
  have hvector := selectionRaw_oriented_classMoment_vector_eq_zero
    weight height shadow relabel betaMemberSign gammaMemberSign
      betaClassSign gammaClassSign hbetaClassSq hgammaClassSq
      hbetaMember hgammaMember hcross
  have hfirst := congrArg (fun vec => shadow (relabel 0) ⬝ᵥ vec) hvector
  have hsecond := congrArg
    (fun vec => (betaClassSign • shadow (relabel 1)) ⬝ᵥ vec) hvector
  have hthird := congrArg
    (fun vec => (gammaClassSign • shadow (relabel 3)) ⬝ᵥ vec) hvector
  simp only [dotProduct_add, dotProduct_smul, smul_dotProduct,
    smul_eq_mul, dotProduct_zero]
    at hfirst hsecond hthird
  have hAB : betaClassSign * (shadow (relabel 0) ⬝ᵥ shadow (relabel 1)) = a*b := by
    simpa only [dotProduct_smul, smul_eq_mul] using halphaBeta
  have hAG : gammaClassSign * (shadow (relabel 0) ⬝ᵥ shadow (relabel 3)) = a*g := by
    simpa only [dotProduct_smul, smul_eq_mul] using halphaGamma
  have hBA : betaClassSign * (shadow (relabel 1) ⬝ᵥ shadow (relabel 0)) = a*b := by
    rw [dotProduct_comm]
    exact hAB
  have hGA : gammaClassSign * (shadow (relabel 3) ⬝ᵥ shadow (relabel 0)) = a*g := by
    rw [dotProduct_comm]
    exact hAG
  have hBBraw := hbetaNorm
  have hGGraw := hgammaNorm
  have hBGraw := hbetaGamma
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
    at hBBraw hGGraw hBGraw
  have hGB : betaClassSign*gammaClassSign
      * (shadow (relabel 3) ⬝ᵥ shadow (relabel 1)) = -(b*g) := by
    rw [dotProduct_comm]
    nlinarith [hBGraw]
  have hGBnested : betaClassSign
      * (gammaClassSign * (shadow (relabel 3) ⬝ᵥ shadow (relabel 1)))
        = -(b*g) := by
    calc
      _ = betaClassSign*gammaClassSign
          * (shadow (relabel 3) ⬝ᵥ shadow (relabel 1)) := by ring
      _ = _ := hGB
  rw [halphaNorm, hAB, hAG] at hfirst
  rw [hBA, hBBraw, hBGraw] at hsecond
  rw [hGA, hGBnested, hGGraw] at hthird
  constructor
  · nlinarith [hfirst]
  constructor
  · nlinarith [hsecond]
  · nlinarith [hthird]

/-- **THE TRUE DEFECT SYSTEM SUPPLIES THE THREE CANONICAL MOMENT-KERNEL
EQUATIONS.** -/
theorem selectionDefect_oriented_classMoment_kernel
    (atom : Fin 5 → (Fin 3 → ℝ)) (weight : Fin 5 → ℝ) (frame : AxisFrame)
    (relabel : Equiv.Perm (Fin 5))
    (betaMemberSign gammaMemberSign betaClassSign gammaClassSign a b g sigma : ℝ)
    (hbetaClassSq : betaClassSign^2 = 1)
    (hgammaClassSq : gammaClassSign^2 = 1)
    (hbetaMember : selectionRawShadow atom frame (relabel 2)
      = betaMemberSign • selectionRawShadow atom frame (relabel 1))
    (hgammaMember : selectionRawShadow atom frame (relabel 4)
      = gammaMemberSign • selectionRawShadow atom frame (relabel 3))
    (hparseval : ∑ label, weight label • atomMatrix (atom label)
      = 1 - sigma • atomMatrix frame.axis)
    (halphaNorm : selectionRawShadow atom frame (relabel 0)
        ⬝ᵥ selectionRawShadow atom frame (relabel 0) = 1+a^2)
    (hbetaNorm : (betaClassSign • selectionRawShadow atom frame (relabel 1))
        ⬝ᵥ (betaClassSign • selectionRawShadow atom frame (relabel 1)) = 1+b^2)
    (hgammaNorm : (gammaClassSign • selectionRawShadow atom frame (relabel 3))
        ⬝ᵥ (gammaClassSign • selectionRawShadow atom frame (relabel 3)) = 1+g^2)
    (halphaBeta : selectionRawShadow atom frame (relabel 0)
        ⬝ᵥ (betaClassSign • selectionRawShadow atom frame (relabel 1)) = a*b)
    (halphaGamma : selectionRawShadow atom frame (relabel 0)
        ⬝ᵥ (gammaClassSign • selectionRawShadow atom frame (relabel 3)) = a*g)
    (hbetaGamma : (betaClassSign • selectionRawShadow atom frame (relabel 1))
        ⬝ᵥ (gammaClassSign • selectionRawShadow atom frame (relabel 3)) = -(b*g)) :
    (1+a^2)*selectionRawAlphaMoment weight
          (fun label => atom label ⬝ᵥ frame.axis) relabel
        + a*b*selectionRawBetaMoment weight
          (fun label => atom label ⬝ᵥ frame.axis) relabel
          betaMemberSign betaClassSign
        + a*g*selectionRawGammaMoment weight
          (fun label => atom label ⬝ᵥ frame.axis) relabel
          gammaMemberSign gammaClassSign = 0
      ∧ a*b*selectionRawAlphaMoment weight
          (fun label => atom label ⬝ᵥ frame.axis) relabel
        + (1+b^2)*selectionRawBetaMoment weight
          (fun label => atom label ⬝ᵥ frame.axis) relabel
          betaMemberSign betaClassSign
        - b*g*selectionRawGammaMoment weight
          (fun label => atom label ⬝ᵥ frame.axis) relabel
          gammaMemberSign gammaClassSign = 0
      ∧ a*g*selectionRawAlphaMoment weight
          (fun label => atom label ⬝ᵥ frame.axis) relabel
        - b*g*selectionRawBetaMoment weight
          (fun label => atom label ⬝ᵥ frame.axis) relabel
          betaMemberSign betaClassSign
        + (1+g^2)*selectionRawGammaMoment weight
          (fun label => atom label ⬝ᵥ frame.axis) relabel
          gammaMemberSign gammaClassSign = 0 := by
  exact selectionRaw_oriented_classMoment_kernel
    weight (fun label => atom label ⬝ᵥ frame.axis) (selectionRawShadow atom frame)
      relabel betaMemberSign gammaMemberSign betaClassSign gammaClassSign
      a b g hbetaClassSq hgammaClassSq hbetaMember hgammaMember
      (defectParseval_shadowCross_vector atom weight frame sigma hparseval)
      halphaNorm hbetaNorm hgammaNorm halphaBeta halphaGamma hbetaGamma

end Gtz
