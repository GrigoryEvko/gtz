/-
# The actual axis moments lie in the canonical Gram kernel

Polarized Parseval at the defect axis says

```
  sum_i t_i height_i * shadow_i = 0.
```

After the canonical relabeling, the square-one member signs regroup this sum
into three class moments.  The square-one global class signs then put both the
moments and representative shadows in the `(ab,ag,-bg)` gauge without changing
their products.  This module lands that vector equation and its three scalar
Gram-kernel readings.
-/
import Gtz.Wave.SelectionClassMemberSigns
import Gtz.Design.ChartlessKill

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

open Matrix

noncomputable def selectionAxisReading
    (design : WeightedDesign 5 3) (frame : AxisFrame) (label : Fin 5) : ℝ :=
  design.atom label ⬝ᵥ frame.axis

noncomputable def selectionAlphaAxisMoment
    (design : WeightedDesign 5 3) (frame : AxisFrame)
    (relabel : Equiv.Perm (Fin 5)) : ℝ :=
  design.weight (relabel 0) * selectionAxisReading design frame (relabel 0)

noncomputable def selectionBetaAxisMoment
    (design : WeightedDesign 5 3) (frame : AxisFrame)
    (relabel : Equiv.Perm (Fin 5)) (memberSign classSign : ℝ) : ℝ :=
  design.weight (relabel 1)
      * (classSign * selectionAxisReading design frame (relabel 1))
    + design.weight (relabel 2)
      * (classSign * memberSign * selectionAxisReading design frame (relabel 2))

noncomputable def selectionGammaAxisMoment
    (design : WeightedDesign 5 3) (frame : AxisFrame)
    (relabel : Equiv.Perm (Fin 5)) (memberSign classSign : ℝ) : ℝ :=
  design.weight (relabel 3)
      * (classSign * selectionAxisReading design frame (relabel 3))
    + design.weight (relabel 4)
      * (classSign * memberSign * selectionAxisReading design frame (relabel 4))

noncomputable def selectionAlphaShadow
    (design : WeightedDesign 5 3) (frame : AxisFrame)
    (relabel : Equiv.Perm (Fin 5)) : Fin 2 → ℝ :=
  (frameShadow design frame).atom (relabel 0)

noncomputable def selectionBetaShadow
    (design : WeightedDesign 5 3) (frame : AxisFrame)
    (relabel : Equiv.Perm (Fin 5)) (classSign : ℝ) : Fin 2 → ℝ :=
  classSign • (frameShadow design frame).atom (relabel 1)

noncomputable def selectionGammaShadow
    (design : WeightedDesign 5 3) (frame : AxisFrame)
    (relabel : Equiv.Perm (Fin 5)) (classSign : ℝ) : Fin 2 → ℝ :=
  classSign • (frameShadow design frame).atom (relabel 3)

/-- **POLARIZED PARSEVAL REGROUPS INTO THE THREE ORIENTED CLASS MOMENTS.** -/
theorem selection_oriented_classMoment_vector_eq_zero
    (design : WeightedDesign 5 3) (frame : AxisFrame)
    (relabel : Equiv.Perm (Fin 5))
    (betaMemberSign gammaMemberSign betaClassSign gammaClassSign : ℝ)
    (hbetaClassSq : betaClassSign^2 = 1)
    (hgammaClassSq : gammaClassSign^2 = 1)
    (hbetaMember : (frameShadow design frame).atom (relabel 2)
      = betaMemberSign • (frameShadow design frame).atom (relabel 1))
    (hgammaMember : (frameShadow design frame).atom (relabel 4)
      = gammaMemberSign • (frameShadow design frame).atom (relabel 3)) :
    selectionAlphaAxisMoment design frame relabel
          • selectionAlphaShadow design frame relabel
      + selectionBetaAxisMoment design frame relabel betaMemberSign betaClassSign
          • selectionBetaShadow design frame relabel betaClassSign
      + selectionGammaAxisMoment design frame relabel gammaMemberSign gammaClassSign
          • selectionGammaShadow design frame relabel gammaClassSign
      = 0 := by
  have horthOne : frame.axis ⬝ᵥ frame.pOne = 0 := by
    rw [dotProduct_comm]
    exact frame.oneAxis
  have horthTwo : frame.axis ⬝ᵥ frame.pTwo = 0 := by
    rw [dotProduct_comm]
    exact frame.twoAxis
  have hsumOneRaw :=
    sum_weight_mul_normalReading_mul_reading_eq_zero
      design frame.axis frame.pOne horthOne
  have hsumTwoRaw :=
    sum_weight_mul_normalReading_mul_reading_eq_zero
      design frame.axis frame.pTwo horthTwo
  have hsumOne : ∑ label : Fin 5, design.weight (relabel label)
      * ((design.atom (relabel label) ⬝ᵥ frame.axis)
        * (design.atom (relabel label) ⬝ᵥ frame.pOne)) = 0 := by
    exact (Equiv.sum_comp relabel (fun label => design.weight label
      * ((design.atom label ⬝ᵥ frame.axis)
        * (design.atom label ⬝ᵥ frame.pOne)))).trans hsumOneRaw
  have hsumTwo : ∑ label : Fin 5, design.weight (relabel label)
      * ((design.atom (relabel label) ⬝ᵥ frame.axis)
        * (design.atom (relabel label) ⬝ᵥ frame.pTwo)) = 0 := by
    exact (Equiv.sum_comp relabel (fun label => design.weight label
      * ((design.atom label ⬝ᵥ frame.axis)
        * (design.atom label ⬝ᵥ frame.pTwo)))).trans hsumTwoRaw
  rw [Fin.sum_univ_five] at hsumOne hsumTwo
  have hbetaOne : design.atom (relabel 2) ⬝ᵥ frame.pOne
      = betaMemberSign * (design.atom (relabel 1) ⬝ᵥ frame.pOne) := by
    have hentry := congrFun hbetaMember 0
    simpa [frameShadow_atom] using hentry
  have hbetaTwo : design.atom (relabel 2) ⬝ᵥ frame.pTwo
      = betaMemberSign * (design.atom (relabel 1) ⬝ᵥ frame.pTwo) := by
    have hentry := congrFun hbetaMember 1
    simpa [frameShadow_atom] using hentry
  have hgammaOne : design.atom (relabel 4) ⬝ᵥ frame.pOne
      = gammaMemberSign * (design.atom (relabel 3) ⬝ᵥ frame.pOne) := by
    have hentry := congrFun hgammaMember 0
    simpa [frameShadow_atom] using hentry
  have hgammaTwo : design.atom (relabel 4) ⬝ᵥ frame.pTwo
      = gammaMemberSign * (design.atom (relabel 3) ⬝ᵥ frame.pTwo) := by
    have hentry := congrFun hgammaMember 1
    simpa [frameShadow_atom] using hentry
  rw [hbetaOne, hgammaOne] at hsumOne
  rw [hbetaTwo, hgammaTwo] at hsumTwo
  funext coordinate
  fin_cases coordinate
  · dsimp [selectionAlphaAxisMoment, selectionBetaAxisMoment,
      selectionGammaAxisMoment, selectionAlphaShadow, selectionBetaShadow,
      selectionGammaShadow, selectionAxisReading]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, frameShadow_atom,
      Matrix.cons_val_zero]
    have hbetaCollapse :
        (design.weight (relabel 1)
              * (betaClassSign * (design.atom (relabel 1) ⬝ᵥ frame.axis))
            + design.weight (relabel 2)
              * (betaClassSign * betaMemberSign
                * (design.atom (relabel 2) ⬝ᵥ frame.axis)))
            * (betaClassSign * (design.atom (relabel 1) ⬝ᵥ frame.pOne))
          = design.weight (relabel 1)
              * ((design.atom (relabel 1) ⬝ᵥ frame.axis)
                * (design.atom (relabel 1) ⬝ᵥ frame.pOne))
            + design.weight (relabel 2)
              * ((design.atom (relabel 2) ⬝ᵥ frame.axis)
                * (betaMemberSign
                  * (design.atom (relabel 1) ⬝ᵥ frame.pOne))) := by
      calc
        _ = betaClassSign^2 *
            (design.weight (relabel 1)
                * ((design.atom (relabel 1) ⬝ᵥ frame.axis)
                  * (design.atom (relabel 1) ⬝ᵥ frame.pOne))
              + design.weight (relabel 2)
                * ((design.atom (relabel 2) ⬝ᵥ frame.axis)
                  * (betaMemberSign
                    * (design.atom (relabel 1) ⬝ᵥ frame.pOne)))) := by ring
        _ = _ := by rw [hbetaClassSq]; ring
    have hgammaCollapse :
        (design.weight (relabel 3)
              * (gammaClassSign * (design.atom (relabel 3) ⬝ᵥ frame.axis))
            + design.weight (relabel 4)
              * (gammaClassSign * gammaMemberSign
                * (design.atom (relabel 4) ⬝ᵥ frame.axis)))
            * (gammaClassSign * (design.atom (relabel 3) ⬝ᵥ frame.pOne))
          = design.weight (relabel 3)
              * ((design.atom (relabel 3) ⬝ᵥ frame.axis)
                * (design.atom (relabel 3) ⬝ᵥ frame.pOne))
            + design.weight (relabel 4)
              * ((design.atom (relabel 4) ⬝ᵥ frame.axis)
                * (gammaMemberSign
                  * (design.atom (relabel 3) ⬝ᵥ frame.pOne))) := by
      calc
        _ = gammaClassSign^2 *
            (design.weight (relabel 3)
                * ((design.atom (relabel 3) ⬝ᵥ frame.axis)
                  * (design.atom (relabel 3) ⬝ᵥ frame.pOne))
              + design.weight (relabel 4)
                * ((design.atom (relabel 4) ⬝ᵥ frame.axis)
                  * (gammaMemberSign
                    * (design.atom (relabel 3) ⬝ᵥ frame.pOne)))) := by ring
        _ = _ := by rw [hgammaClassSq]; ring
    rw [hbetaCollapse, hgammaCollapse]
    nlinarith [hsumOne]
  · dsimp [selectionAlphaAxisMoment, selectionBetaAxisMoment,
      selectionGammaAxisMoment, selectionAlphaShadow, selectionBetaShadow,
      selectionGammaShadow, selectionAxisReading]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, frameShadow_atom,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    have hbetaCollapse :
        (design.weight (relabel 1)
              * (betaClassSign * (design.atom (relabel 1) ⬝ᵥ frame.axis))
            + design.weight (relabel 2)
              * (betaClassSign * betaMemberSign
                * (design.atom (relabel 2) ⬝ᵥ frame.axis)))
            * (betaClassSign * (design.atom (relabel 1) ⬝ᵥ frame.pTwo))
          = design.weight (relabel 1)
              * ((design.atom (relabel 1) ⬝ᵥ frame.axis)
                * (design.atom (relabel 1) ⬝ᵥ frame.pTwo))
            + design.weight (relabel 2)
              * ((design.atom (relabel 2) ⬝ᵥ frame.axis)
                * (betaMemberSign
                  * (design.atom (relabel 1) ⬝ᵥ frame.pTwo))) := by
      calc
        _ = betaClassSign^2 *
            (design.weight (relabel 1)
                * ((design.atom (relabel 1) ⬝ᵥ frame.axis)
                  * (design.atom (relabel 1) ⬝ᵥ frame.pTwo))
              + design.weight (relabel 2)
                * ((design.atom (relabel 2) ⬝ᵥ frame.axis)
                  * (betaMemberSign
                    * (design.atom (relabel 1) ⬝ᵥ frame.pTwo)))) := by ring
        _ = _ := by rw [hbetaClassSq]; ring
    have hgammaCollapse :
        (design.weight (relabel 3)
              * (gammaClassSign * (design.atom (relabel 3) ⬝ᵥ frame.axis))
            + design.weight (relabel 4)
              * (gammaClassSign * gammaMemberSign
                * (design.atom (relabel 4) ⬝ᵥ frame.axis)))
            * (gammaClassSign * (design.atom (relabel 3) ⬝ᵥ frame.pTwo))
          = design.weight (relabel 3)
              * ((design.atom (relabel 3) ⬝ᵥ frame.axis)
                * (design.atom (relabel 3) ⬝ᵥ frame.pTwo))
            + design.weight (relabel 4)
              * ((design.atom (relabel 4) ⬝ᵥ frame.axis)
                * (gammaMemberSign
                  * (design.atom (relabel 3) ⬝ᵥ frame.pTwo))) := by
      calc
        _ = gammaClassSign^2 *
            (design.weight (relabel 3)
                * ((design.atom (relabel 3) ⬝ᵥ frame.axis)
                  * (design.atom (relabel 3) ⬝ᵥ frame.pTwo))
              + design.weight (relabel 4)
                * ((design.atom (relabel 4) ⬝ᵥ frame.axis)
                  * (gammaMemberSign
                    * (design.atom (relabel 3) ⬝ᵥ frame.pTwo)))) := by ring
        _ = _ := by rw [hgammaClassSq]; ring
    rw [hbetaCollapse, hgammaCollapse]
    nlinarith [hsumTwo]

/-- The oriented class moments satisfy the three scalar equations of the fixed
selection Gram kernel. -/
theorem selection_oriented_classMoment_kernel
    (design : WeightedDesign 5 3) (frame : AxisFrame)
    (relabel : Equiv.Perm (Fin 5))
    (betaMemberSign gammaMemberSign betaClassSign gammaClassSign a b g : ℝ)
    (hbetaClassSq : betaClassSign^2 = 1)
    (hgammaClassSq : gammaClassSign^2 = 1)
    (hbetaMember : (frameShadow design frame).atom (relabel 2)
      = betaMemberSign • (frameShadow design frame).atom (relabel 1))
    (hgammaMember : (frameShadow design frame).atom (relabel 4)
      = gammaMemberSign • (frameShadow design frame).atom (relabel 3))
    (halphaNorm : selectionAlphaShadow design frame relabel
        ⬝ᵥ selectionAlphaShadow design frame relabel = 1+a^2)
    (hbetaNorm : selectionBetaShadow design frame relabel betaClassSign
        ⬝ᵥ selectionBetaShadow design frame relabel betaClassSign = 1+b^2)
    (hgammaNorm : selectionGammaShadow design frame relabel gammaClassSign
        ⬝ᵥ selectionGammaShadow design frame relabel gammaClassSign = 1+g^2)
    (halphaBeta : selectionAlphaShadow design frame relabel
        ⬝ᵥ selectionBetaShadow design frame relabel betaClassSign = a*b)
    (halphaGamma : selectionAlphaShadow design frame relabel
        ⬝ᵥ selectionGammaShadow design frame relabel gammaClassSign = a*g)
    (hbetaGamma : selectionBetaShadow design frame relabel betaClassSign
        ⬝ᵥ selectionGammaShadow design frame relabel gammaClassSign = -(b*g)) :
    (1+a^2)*selectionAlphaAxisMoment design frame relabel
        + a*b*selectionBetaAxisMoment design frame relabel
          betaMemberSign betaClassSign
        + a*g*selectionGammaAxisMoment design frame relabel
          gammaMemberSign gammaClassSign = 0
      ∧ a*b*selectionAlphaAxisMoment design frame relabel
        + (1+b^2)*selectionBetaAxisMoment design frame relabel
          betaMemberSign betaClassSign
        - b*g*selectionGammaAxisMoment design frame relabel
          gammaMemberSign gammaClassSign = 0
      ∧ a*g*selectionAlphaAxisMoment design frame relabel
        - b*g*selectionBetaAxisMoment design frame relabel
          betaMemberSign betaClassSign
        + (1+g^2)*selectionGammaAxisMoment design frame relabel
          gammaMemberSign gammaClassSign = 0 := by
  have hvector := selection_oriented_classMoment_vector_eq_zero
    design frame relabel betaMemberSign gammaMemberSign betaClassSign gammaClassSign
      hbetaClassSq hgammaClassSq hbetaMember hgammaMember
  have hfirst := congrArg
    (fun vec => selectionAlphaShadow design frame relabel ⬝ᵥ vec) hvector
  have hsecond := congrArg
    (fun vec => selectionBetaShadow design frame relabel betaClassSign ⬝ᵥ vec) hvector
  have hthird := congrArg
    (fun vec => selectionGammaShadow design frame relabel gammaClassSign ⬝ᵥ vec) hvector
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_zero]
    at hfirst hsecond hthird
  rw [halphaNorm, halphaBeta, halphaGamma] at hfirst
  rw [dotProduct_comm (selectionBetaShadow design frame relabel betaClassSign)
      (selectionAlphaShadow design frame relabel), halphaBeta,
    hbetaNorm, hbetaGamma] at hsecond
  rw [dotProduct_comm (selectionGammaShadow design frame relabel gammaClassSign)
      (selectionAlphaShadow design frame relabel), halphaGamma,
    dotProduct_comm (selectionGammaShadow design frame relabel gammaClassSign)
      (selectionBetaShadow design frame relabel betaClassSign), hbetaGamma,
    hgammaNorm] at hthird
  constructor
  · nlinarith [hfirst]
  constructor
  · nlinarith [hsecond]
  · nlinarith [hthird]

/-- **THE ACTUAL ORIENTED CLASS MEANS LIE ON THE ONE-DIMENSIONAL CHART RAY.** -/
theorem exists_selectionOrientedMomentScale
    {a b g firstWeight secondWeight thirdWeight
      firstMoment secondMoment thirdMoment : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hg : 0 < g)
    (hfirstWeight : 0 < firstWeight) (hsecondWeight : 0 < secondWeight)
    (hthirdWeight : 0 < thirdWeight)
    (hfirstClass : (2*a^2+1)*firstWeight = 1)
    (hsecondClass : (2*b^2+1)*secondWeight = 1)
    (hthirdClass : (2*g^2+1)*thirdWeight = 1)
    (hexcess : a^2+b^2+g^2+1 = 4*a^2*b^2*g^2)
    (hkernelFirst : (1+a^2)*firstMoment + a*b*secondMoment
      + a*g*thirdMoment = 0)
    (hkernelSecond : a*b*firstMoment + (1+b^2)*secondMoment
      - b*g*thirdMoment = 0)
    (hkernelThird : a*g*firstMoment - b*g*secondMoment
      + (1+g^2)*thirdMoment = 0) :
    ∃ k : ℝ, firstMoment/firstWeight = k*a
      ∧ secondMoment/secondWeight = -(k*b)
      ∧ thirdMoment/thirdWeight = -(k*g) := by
  have hratios := rankTwoClass_kernelMoment_ratios
    (firstExcess := a^2) (secondExcess := b^2) (thirdExcess := g^2)
    (pairFirstSecond := a*b) (pairFirstThird := a*g)
    (pairSecondThird := -(b*g))
    (firstMoment := firstMoment) (secondMoment := secondMoment)
    (thirdMoment := thirdMoment)
    (by positivity) (by positivity) (by positivity)
    (by nlinarith [hexcess]) (by ring) (by ring) (by ring) (by ring)
    (by nlinarith [hkernelFirst]) (by nlinarith [hkernelSecond])
    (by nlinarith [hkernelThird])
  obtain ⟨hratioAB, hratioAG, -⟩ := hratios
  have hmeanAB := selectionMomentRatio_to_meanRatio
    hfirstWeight hsecondWeight ha hfirstClass hsecondClass hratioAB
  have hmeanAG := selectionMomentRatio_to_meanRatio
    hfirstWeight hthirdWeight ha hfirstClass hthirdClass hratioAG
  exact exists_selectionMomentScale ha hmeanAB hmeanAG

end Gtz
