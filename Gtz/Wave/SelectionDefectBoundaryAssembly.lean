/-
# Assembling the positive defect boundary from raw pair refusals

`SelectionDefectPositiveBoundary` consumed a classified rank-two shadow.
`SelectionDefectShadowTie` produces exactly that classification input from
the raw perpendicular pair refusals and the exclusion of a three-member
parallel shadow class.  This module composes the two results: the positive
defect boundary now has no abstract tie/class-cap hypotheses.
-/
import Gtz.Wave.SelectionDefectPositiveBoundary
import Gtz.Wave.SelectionDefectShadowTie

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

/-- **RAW PERPENDICULAR REFUSALS FORCE THE STRICT DEFECT MOMENT MARGIN.** -/
theorem exists_selectionDefect_momentMargin_of_perpRefusals
    (atom : Fin 5 → (Fin 3 → ℝ)) (weight : Fin 5 → ℝ)
    (frame : AxisFrame) (sigma : ℝ)
    (hweightPos : ∀ label, 0 < weight label)
    (hweightSum : ∑ label, weight label = 1)
    (hparseval : ∑ label, weight label • atomMatrix (atom label)
      = 1 - sigma • atomMatrix frame.axis)
    (hprimitive : ∀ (keptLabel dropLabel : Fin 5) (ratio : ℝ),
      keptLabel ≠ dropLabel → atom dropLabel ≠ ratio • atom keptLabel)
    (hperpRefusal : ∀ i j : Fin 5, i ≠ j → ∃ x : Fin 3 → ℝ, x ≠ 0
      ∧ x ⬝ᵥ frame.axis = 0
      ∧ x ⬝ᵥ ((atomMatrix (atom i) + atomMatrix (atom j) - 1) *ᵥ x) ≤ 0)
    (hnoParallelShadowTriple : ∀ pivot first second : Fin 5,
      pivot ≠ first → pivot ≠ second → first ≠ second →
      ∀ firstSign secondSign : ℝ,
        selectionRawShadow atom frame first
            = firstSign • selectionRawShadow atom frame pivot →
        selectionRawShadow atom frame second
            = secondSign • selectionRawShadow atom frame pivot → False)
    (hrefusal : ∀ first second third : Fin 5,
      tripleGapDet (atom first) (atom second) (atom third) ≤ 0) :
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
  let shadow := selectionDefectShadowDesign atom weight frame sigma
    hweightPos hweightSum hparseval
  have hshadowAtoms : ∀ label : Fin 5,
      shadow.atom label = selectionRawShadow atom frame label := by
    intro label
    rfl
  have hshadowTie : IsTie shadow :=
    isTie_of_perpRefusals atom frame shadow hshadowAtoms hperpRefusal
  have hnoTriple : ∀ pivot first second : Fin 5,
      pivot ≠ first → pivot ≠ second → first ≠ second →
      ∀ firstSign secondSign : ℝ,
        shadow.atom first = firstSign • shadow.atom pivot →
        shadow.atom second = secondSign • shadow.atom pivot → False := by
    intro pivot first second hpFirst hpSecond hFirstSecond
      firstSign secondSign hfirst hsecond
    exact hnoParallelShadowTriple pivot first second hpFirst hpSecond hFirstSecond
      firstSign secondSign hfirst hsecond
  have hclassCap : ∀ pivot : Fin 5, (tieClass shadow pivot).card ≤ 2 :=
    tieClass_card_le_two_of_no_parallel_triple shadow hshadowTie hnoTriple
  exact exists_selectionDefect_momentMargin atom weight frame sigma
    hweightPos hweightSum hparseval hprimitive hshadowTie hclassCap hrefusal

end Gtz
