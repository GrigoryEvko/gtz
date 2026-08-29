/-
# Exhausting the two positive shadow class patterns

A five-atom rank-two tie has three nonempty classes and no class has more than
three labels.  Hence either every class has size at most two, giving the
canonical `(2,2,1)` capstone, or one class has size exactly three, giving the
canonical `(3,1,1)` capstone.  This module removes that class-pattern choice
from the caller and returns the corresponding actual product cost below the
spike share.
-/
import Gtz.Wave.SelectionDefectPositiveBoundary
import Gtz.Wave.SelectionThreeOneOnePositiveBoundary

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3200000

namespace Gtz

open Matrix

/-- The class-size dichotomy of a five-atom rank-two tie. -/
theorem tieClassCap_or_exists_card_three
    (design : WeightedDesign 5 2) (htie : IsTie design) :
    (∀ pivot : Fin 5, (tieClass design pivot).card ≤ 2)
      ∨ ∃ pivot : Fin 5, (tieClass design pivot).card = 3 := by
  have hheavy := heavy_of_isTie design htie
  have hnostrict := noStrictPair_of_isTie design htie
  by_cases hcap : ∀ pivot : Fin 5, (tieClass design pivot).card ≤ 2
  · exact Or.inl hcap
  · right
    push Not at hcap
    obtain ⟨pivot, hlower⟩ := hcap
    refine ⟨pivot, ?_⟩
    have hupper := card_tieClass_le design hheavy hnostrict pivot
    omega

/-- **EVERY POSITIVE PRIMITIVE DEFECT FACE HAS ONE OF THE TWO CANONICAL
PRODUCT COSTS STRICTLY BELOW THE SHARE.** -/
theorem exists_selectionDefect_productCost_lt_sigma_by_classPattern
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
    (hrefusal : DistinctTripleRefusal atom) :
    (∃ relabel : Equiv.Perm (Fin 5),
      ∃ a b g betaMemberSign gammaMemberSign betaClassSign gammaClassSign : ℝ,
        0 < a ∧ 0 < b ∧ 0 < g
          ∧ betaMemberSign^2 = 1 ∧ gammaMemberSign^2 = 1
          ∧ betaClassSign^2 = 1 ∧ gammaClassSign^2 = 1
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
                gammaMemberSign gammaClassSign) < sigma)
      ∨ (∃ relabel : Equiv.Perm (Fin 5),
        ∃ a b g alphaOneSign alphaTwoSign betaClassSign gammaClassSign : ℝ,
          0 < a ∧ 0 < b ∧ 0 < g
            ∧ alphaOneSign^2 = 1 ∧ alphaTwoSign^2 = 1
            ∧ betaClassSign^2 = 1 ∧ gammaClassSign^2 = 1
            ∧ threeOneOneRawProductCost atom weight frame relabel
                alphaOneSign alphaTwoSign betaClassSign gammaClassSign a b g
                  < sigma) := by
  let shadow := selectionDefectShadowDesign atom weight frame sigma
    hweightPos hweightSum hparseval
  rcases tieClassCap_or_exists_card_three shadow hshadowTie with hcap | hthree
  · obtain ⟨relabel, a, b, g, betaMemberSign, gammaMemberSign,
        betaClassSign, gammaClassSign, k, ha, hb, hg, hbetaMemberSq,
        hgammaMemberSq, hbetaClassSq, hgammaClassSq, _hmeanAlpha,
        _hmeanBeta, _hmeanGamma, _hmargin, hcost⟩ :=
      exists_selectionDefect_momentMargin atom weight frame sigma
        hweightPos hweightSum hparseval hprimitive hshadowTie hcap hrefusal
    exact Or.inl ⟨relabel, a, b, g, betaMemberSign, gammaMemberSign,
      betaClassSign, gammaClassSign, ha, hb, hg, hbetaMemberSq,
      hgammaMemberSq, hbetaClassSq, hgammaClassSq, hcost⟩
  · obtain ⟨pivot, hpivot⟩ := hthree
    obtain ⟨relabel, a, b, g, alphaOneSign, alphaTwoSign,
        betaClassSign, gammaClassSign, k, ha, hb, hg, halphaOneSq,
        halphaTwoSq, hbetaSq, hgammaSq, _hcertificate, _hmargin, hcost⟩ :=
      exists_threeOneOneDefect_certificate_lt_one atom weight frame sigma
        hweightPos hweightSum hparseval hprimitive hshadowTie pivot hpivot hrefusal
    exact Or.inr ⟨relabel, a, b, g, alphaOneSign, alphaTwoSign,
      betaClassSign, gammaClassSign, ha, hb, hg, halphaOneSq, halphaTwoSq,
      hbetaSq, hgammaSq, hcost⟩

/-- Both positive class patterns force the spike share above one half. -/
theorem selectionDefect_share_gt_half_by_classPattern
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
    (hrefusal : DistinctTripleRefusal atom) :
    1/2 < sigma := by
  let shadow := selectionDefectShadowDesign atom weight frame sigma
    hweightPos hweightSum hparseval
  rcases tieClassCap_or_exists_card_three shadow hshadowTie with hcap | hthree
  · obtain ⟨-, -, -, -, -, -, -, -, k, -, -, -, -, -, -, -, -, -, -, hmargin, -⟩ :=
      exists_selectionDefect_momentMargin atom weight frame sigma
        hweightPos hweightSum hparseval hprimitive hshadowTie hcap hrefusal
    nlinarith [sq_nonneg k]
  · obtain ⟨pivot, hpivot⟩ := hthree
    obtain ⟨-, -, -, -, -, -, -, -, k, -, -, -, -, -, -, -, -, hmargin, -⟩ :=
      exists_threeOneOneDefect_certificate_lt_one atom weight frame sigma
        hweightPos hweightSum hparseval hprimitive hshadowTie pivot hpivot hrefusal
    nlinarith [sq_nonneg k]

end Gtz
