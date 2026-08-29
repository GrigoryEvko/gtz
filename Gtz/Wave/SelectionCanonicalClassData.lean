/-
# Canonical scalar data of the relabeled `(2,2,1)` rank-two tie

After `SelectionClassRelabel`, the three classes are fixed at labels
`0`, `{1,2}`, and `{3,4}` through a permutation `relabel`.  This module
transports the rank-two classification into the exact scalar data consumed by
the selection chart:

* the three positive class totals sum to one;
* the three positive leverage excesses obey `(2e+1)T=1` and the cubic law;
* members of each pair class have the same atom matrix;
* the three cross pairings have squares `e_i e_j` and negative oriented
  product `-e_0e_1e_2`.

Every statement is a direct consumer of the landed rank-two classification.
-/
import Gtz.Wave.SelectionClassRelabel
import Gtz.Wave.SelectionChartExtraction
import Gtz.Wave.FiveThreeTieClassGram
import Gtz.Wave.RankTwoClassForceCompatibility

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

open Matrix Finset

noncomputable def selectionAlphaClassWeight
    (design : WeightedDesign 5 2) (relabel : Equiv.Perm (Fin 5)) : ℝ :=
  design.weight (relabel 0)

noncomputable def selectionBetaClassWeight
    (design : WeightedDesign 5 2) (relabel : Equiv.Perm (Fin 5)) : ℝ :=
  design.weight (relabel 1) + design.weight (relabel 2)

noncomputable def selectionGammaClassWeight
    (design : WeightedDesign 5 2) (relabel : Equiv.Perm (Fin 5)) : ℝ :=
  design.weight (relabel 3) + design.weight (relabel 4)

noncomputable def selectionAlphaClassExcess
    (design : WeightedDesign 5 2) (relabel : Equiv.Perm (Fin 5)) : ℝ :=
  leverageOf (design.atom (relabel 0)) - 1

noncomputable def selectionBetaClassExcess
    (design : WeightedDesign 5 2) (relabel : Equiv.Perm (Fin 5)) : ℝ :=
  leverageOf (design.atom (relabel 1)) - 1

noncomputable def selectionGammaClassExcess
    (design : WeightedDesign 5 2) (relabel : Equiv.Perm (Fin 5)) : ℝ :=
  leverageOf (design.atom (relabel 3)) - 1

noncomputable def selectionAlphaBetaPairing
    (design : WeightedDesign 5 2) (relabel : Equiv.Perm (Fin 5)) : ℝ :=
  design.atom (relabel 0) ⬝ᵥ design.atom (relabel 1)

noncomputable def selectionAlphaGammaPairing
    (design : WeightedDesign 5 2) (relabel : Equiv.Perm (Fin 5)) : ℝ :=
  design.atom (relabel 0) ⬝ᵥ design.atom (relabel 3)

noncomputable def selectionBetaGammaPairing
    (design : WeightedDesign 5 2) (relabel : Equiv.Perm (Fin 5)) : ℝ :=
  design.atom (relabel 1) ⬝ᵥ design.atom (relabel 3)

/-- The five actual weights regroup into the three canonical class totals. -/
theorem selectionClassWeights_sum_one
    (design : WeightedDesign 5 2) (relabel : Equiv.Perm (Fin 5)) :
    selectionAlphaClassWeight design relabel
        + selectionBetaClassWeight design relabel
        + selectionGammaClassWeight design relabel = 1 := by
  have hsum : ∑ label : Fin 5, design.weight (relabel label) = 1 := by
    rw [Equiv.sum_comp relabel]
    exact design.weight_sum_one
  simpa [selectionAlphaClassWeight, selectionBetaClassWeight,
    selectionGammaClassWeight, Fin.sum_univ_five, add_assoc] using hsum

/-- All three canonical class totals are positive. -/
theorem selectionClassWeights_pos
    (design : WeightedDesign 5 2) (relabel : Equiv.Perm (Fin 5)) :
    0 < selectionAlphaClassWeight design relabel
      ∧ 0 < selectionBetaClassWeight design relabel
      ∧ 0 < selectionGammaClassWeight design relabel := by
  refine ⟨?_, ?_, ?_⟩
  · exact design.weight_pos (relabel 0)
  · exact add_pos (design.weight_pos (relabel 1)) (design.weight_pos (relabel 2))
  · exact add_pos (design.weight_pos (relabel 3)) (design.weight_pos (relabel 4))

/-- The three per-class leverage laws in canonical coordinates. -/
theorem selectionClass_leverage_laws
    (design : WeightedDesign 5 2) (htie : IsTie design)
    (relabel : Equiv.Perm (Fin 5))
    (halpha : tieClass design (relabel 0) = {relabel 0})
    (hbeta : tieClass design (relabel 1) = {relabel 1, relabel 2})
    (hgamma : tieClass design (relabel 3) = {relabel 3, relabel 4}) :
    (2*selectionAlphaClassExcess design relabel+1)
          * selectionAlphaClassWeight design relabel = 1
      ∧ (2*selectionBetaClassExcess design relabel+1)
          * selectionBetaClassWeight design relabel = 1
      ∧ (2*selectionGammaClassExcess design relabel+1)
          * selectionGammaClassWeight design relabel = 1 := by
  have hheavy := heavy_of_isTie design htie
  have hnostrict := noStrictPair_of_isTie design htie
  have hselfAlpha := self_mem_tieClass design hheavy (relabel 0)
  have hselfBeta := self_mem_tieClass design hheavy (relabel 1)
  have hselfGamma := self_mem_tieClass design hheavy (relabel 3)
  have hAlpha := two_leverage_sub_one_mul_classWeight design hheavy hnostrict
    (relabel 0) hselfAlpha
  have hBeta := two_leverage_sub_one_mul_classWeight design hheavy hnostrict
    (relabel 1) hselfBeta
  have hGamma := two_leverage_sub_one_mul_classWeight design hheavy hnostrict
    (relabel 3) hselfGamma
  have h12 : relabel 1 ≠ relabel 2 := by
    intro h
    have hval := congrArg Fin.val (relabel.injective h)
    norm_num at hval
  have h34 : relabel 3 ≠ relabel 4 := by
    intro h
    have hval := congrArg Fin.val (relabel.injective h)
    norm_num at hval
  rw [halpha, Finset.sum_singleton] at hAlpha
  rw [hbeta, Finset.sum_pair h12] at hBeta
  rw [hgamma, Finset.sum_pair h34] at hGamma
  dsimp [selectionAlphaClassExcess, selectionBetaClassExcess,
    selectionGammaClassExcess, selectionAlphaClassWeight,
    selectionBetaClassWeight, selectionGammaClassWeight]
  constructor
  · nlinarith [hAlpha]
  constructor
  · nlinarith [hBeta]
  · nlinarith [hGamma]

/-- The canonical leverage excesses are strictly positive. -/
theorem selectionClassExcesses_pos
    (design : WeightedDesign 5 2) (htie : IsTie design)
    (relabel : Equiv.Perm (Fin 5))
    (halpha : tieClass design (relabel 0) = {relabel 0})
    (hbeta : tieClass design (relabel 1) = {relabel 1, relabel 2})
    (hgamma : tieClass design (relabel 3) = {relabel 3, relabel 4}) :
    0 < selectionAlphaClassExcess design relabel
      ∧ 0 < selectionBetaClassExcess design relabel
      ∧ 0 < selectionGammaClassExcess design relabel := by
  obtain ⟨hTa, hTb, hTg⟩ := selectionClassWeights_pos design relabel
  have hsum := selectionClassWeights_sum_one design relabel
  obtain ⟨hLa, hLb, hLg⟩ :=
    selectionClass_leverage_laws design htie relabel halpha hbeta hgamma
  have hTaLt : selectionAlphaClassWeight design relabel < 1 := by nlinarith
  have hTbLt : selectionBetaClassWeight design relabel < 1 := by nlinarith
  have hTgLt : selectionGammaClassWeight design relabel < 1 := by nlinarith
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

/-- Members of each canonical pair class carry the same rank-one atom matrix. -/
theorem selectionPairClasses_atomMatrix_eq
    (design : WeightedDesign 5 2) (htie : IsTie design)
    (relabel : Equiv.Perm (Fin 5))
    (hbeta : tieClass design (relabel 1) = {relabel 1, relabel 2})
    (hgamma : tieClass design (relabel 3) = {relabel 3, relabel 4}) :
    atomMatrix (design.atom (relabel 2)) = atomMatrix (design.atom (relabel 1))
      ∧ atomMatrix (design.atom (relabel 4)) = atomMatrix (design.atom (relabel 3)) := by
  have hbetaMem : relabel 2 ∈ tieClass design (relabel 1) := by
    rw [hbeta]
    simp
  have hgammaMem : relabel 4 ∈ tieClass design (relabel 3) := by
    rw [hgamma]
    simp
  exact ⟨atomMatrix_eq_of_mem_tieClass design htie hbetaMem,
    atomMatrix_eq_of_mem_tieClass design htie hgammaMem⟩

/-- The three cross-class pairing squares in canonical coordinates. -/
theorem selectionClass_pairing_squares
    (design : WeightedDesign 5 2) (htie : IsTie design)
    (relabel : Equiv.Perm (Fin 5))
    (halpha : tieClass design (relabel 0) = {relabel 0})
    (hbeta : tieClass design (relabel 1) = {relabel 1, relabel 2}) :
    selectionAlphaBetaPairing design relabel^2
        = selectionAlphaClassExcess design relabel
          * selectionBetaClassExcess design relabel
      ∧ selectionAlphaGammaPairing design relabel^2
        = selectionAlphaClassExcess design relabel
          * selectionGammaClassExcess design relabel
      ∧ selectionBetaGammaPairing design relabel^2
        = selectionBetaClassExcess design relabel
          * selectionGammaClassExcess design relabel := by
  have h01 : relabel 1 ∉ tieClass design (relabel 0) := by
    rw [halpha]
    simp only [Finset.mem_singleton]
    intro h
    have hval := congrArg Fin.val (relabel.injective h.symm)
    norm_num at hval
  have h03 : relabel 3 ∉ tieClass design (relabel 0) := by
    rw [halpha]
    simp only [Finset.mem_singleton]
    intro h
    have hval := congrArg Fin.val (relabel.injective h.symm)
    norm_num at hval
  have h13 : relabel 3 ∉ tieClass design (relabel 1) := by
    rw [hbeta]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor
    · intro h
      have hval := congrArg Fin.val (relabel.injective h.symm)
      norm_num at hval
    · intro h
      have hval := congrArg Fin.val (relabel.injective h.symm)
      norm_num at hval
  exact ⟨sq_pairing_eq_excess_mul_excess_of_not_mem_tieClass
      design htie (relabel 0) (relabel 1) h01,
    sq_pairing_eq_excess_mul_excess_of_not_mem_tieClass
      design htie (relabel 0) (relabel 3) h03,
    sq_pairing_eq_excess_mul_excess_of_not_mem_tieClass
      design htie (relabel 1) (relabel 3) h13⟩

/-- The determinant of the Gram matrix of three planar vectors vanishes. -/
theorem gram_three_fin_two_identity (first second third : Fin 2 → ℝ) :
    (first ⬝ᵥ first)*(second ⬝ᵥ second)*(third ⬝ᵥ third)
        + 2*(first ⬝ᵥ second)*(first ⬝ᵥ third)*(second ⬝ᵥ third)
        - (first ⬝ᵥ first)*(second ⬝ᵥ third)^2
        - (second ⬝ᵥ second)*(first ⬝ᵥ third)^2
        - (third ⬝ᵥ third)*(first ⬝ᵥ second)^2 = 0 := by
  simp only [dotProduct, Fin.sum_univ_two]
  ring

/-- The three positive excesses satisfy the classified cubic law. -/
theorem selectionClass_excess_relation
    (design : WeightedDesign 5 2) (htie : IsTie design)
    (relabel : Equiv.Perm (Fin 5))
    (halpha : tieClass design (relabel 0) = {relabel 0})
    (hbeta : tieClass design (relabel 1) = {relabel 1, relabel 2})
    (hgamma : tieClass design (relabel 3) = {relabel 3, relabel 4}) :
    4*selectionAlphaClassExcess design relabel
        * selectionBetaClassExcess design relabel
        * selectionGammaClassExcess design relabel
      = selectionAlphaClassExcess design relabel
        + selectionBetaClassExcess design relabel
        + selectionGammaClassExcess design relabel + 1 := by
  obtain ⟨hea, heb, heg⟩ :=
    selectionClassExcesses_pos design htie relabel halpha hbeta hgamma
  obtain ⟨hLa, hLb, hLg⟩ :=
    selectionClass_leverage_laws design htie relabel halpha hbeta hgamma
  exact rankTwoClass_excess_relation hea heb heg hLa hLb hLg
    (selectionClassWeights_sum_one design relabel)

/-- The oriented product of the three canonical cross pairings is negative. -/
theorem selectionClass_pairing_product
    (design : WeightedDesign 5 2) (htie : IsTie design)
    (relabel : Equiv.Perm (Fin 5))
    (halpha : tieClass design (relabel 0) = {relabel 0})
    (hbeta : tieClass design (relabel 1) = {relabel 1, relabel 2})
    (hgamma : tieClass design (relabel 3) = {relabel 3, relabel 4}) :
    selectionAlphaBetaPairing design relabel
        * selectionAlphaGammaPairing design relabel
        * selectionBetaGammaPairing design relabel
      = -(selectionAlphaClassExcess design relabel
        * selectionBetaClassExcess design relabel
        * selectionGammaClassExcess design relabel) := by
  obtain ⟨h12, h13, h23⟩ :=
    selectionClass_pairing_squares design htie relabel halpha hbeta
  have hexcess := selectionClass_excess_relation
    design htie relabel halpha hbeta hgamma
  have hgramRaw := gram_three_fin_two_identity
    (design.atom (relabel 0)) (design.atom (relabel 1)) (design.atom (relabel 3))
  have hgram :
      (selectionAlphaClassExcess design relabel+1)
          * (selectionBetaClassExcess design relabel+1)
          * (selectionGammaClassExcess design relabel+1)
        + 2*selectionAlphaBetaPairing design relabel
          * selectionAlphaGammaPairing design relabel
          * selectionBetaGammaPairing design relabel
        - (selectionAlphaClassExcess design relabel+1)
          * selectionBetaGammaPairing design relabel^2
        - (selectionBetaClassExcess design relabel+1)
          * selectionAlphaGammaPairing design relabel^2
        - (selectionGammaClassExcess design relabel+1)
          * selectionAlphaBetaPairing design relabel^2 = 0 := by
    simpa [selectionAlphaClassExcess, selectionBetaClassExcess,
      selectionGammaClassExcess, selectionAlphaBetaPairing,
      selectionAlphaGammaPairing, selectionBetaGammaPairing,
      leverageOf_eq_dotProduct] using hgramRaw
  exact rankTwoClass_pairing_product hexcess h12 h13 h23 hgram

/-- **THE CANONICAL RANK-TWO TIE ENTERS THE SELECTION PLANE GRAM GAUGE.**

The positive square roots and the two explicit class signs identify the three
representative norms and pairings with the fixed chart Gram
`(ab,ag,-bg)`. -/
theorem exists_selectionCanonicalClass_orientation
    (design : WeightedDesign 5 2) (htie : IsTie design)
    (relabel : Equiv.Perm (Fin 5))
    (halpha : tieClass design (relabel 0) = {relabel 0})
    (hbeta : tieClass design (relabel 1) = {relabel 1, relabel 2})
    (hgamma : tieClass design (relabel 3) = {relabel 3, relabel 4}) :
    ∃ a b g signBeta signGamma : ℝ,
      0 < a ∧ 0 < b ∧ 0 < g
        ∧ a^2 = selectionAlphaClassExcess design relabel
        ∧ b^2 = selectionBetaClassExcess design relabel
        ∧ g^2 = selectionGammaClassExcess design relabel
        ∧ a^2+b^2+g^2+1 = 4*a^2*b^2*g^2
        ∧ signBeta^2 = 1 ∧ signGamma^2 = 1
        ∧ signBeta*selectionAlphaBetaPairing design relabel = a*b
        ∧ signGamma*selectionAlphaGammaPairing design relabel = a*g
        ∧ signBeta*signGamma*selectionBetaGammaPairing design relabel = -(b*g) := by
  obtain ⟨hea, heb, heg⟩ :=
    selectionClassExcesses_pos design htie relabel halpha hbeta hgamma
  have hexcess := selectionClass_excess_relation
    design htie relabel halpha hbeta hgamma
  obtain ⟨a, b, g, ha, hb, hg, ha2, hb2, hg2, hchart⟩ :=
    exists_selectionSqrtExcesses hea heb heg hexcess
  obtain ⟨h12, h13, h23⟩ :=
    selectionClass_pairing_squares design htie relabel halpha hbeta
  have hproduct := selectionClass_pairing_product
    design htie relabel halpha hbeta hgamma
  have h12Chart : selectionAlphaBetaPairing design relabel^2 = a^2*b^2 := by
    rw [ha2, hb2]
    exact h12
  have h13Chart : selectionAlphaGammaPairing design relabel^2 = a^2*g^2 := by
    rw [ha2, hg2]
    exact h13
  have hproductChart :
      selectionAlphaBetaPairing design relabel
          * selectionAlphaGammaPairing design relabel
          * selectionBetaGammaPairing design relabel
        = -(a^2*b^2*g^2) := by
    rw [ha2, hb2, hg2]
    exact hproduct
  obtain ⟨signBeta, signGamma, hsBeta, hsGamma, hAB, hAG, hBG⟩ :=
    exists_selectionClass_orientation ha hb hg h12Chart h13Chart hproductChart
  exact ⟨a, b, g, signBeta, signGamma, ha, hb, hg, ha2, hb2, hg2,
    hchart, hsBeta, hsGamma, hAB, hAG, hBG⟩

end Gtz
