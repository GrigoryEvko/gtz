/-
# Canonical relabeling of a `(2,2,1)` tie-class partition

`exists_tieClasses_two_two_one` returns three anonymous Finsets.  The selection
chart needs actual labels in the order

```
  singleton, pair-one-first, pair-one-second, pair-two-first, pair-two-second.
```

This module extracts those labels, proves their distinctness from the class
identities, and packages the enumeration as a permutation of `Fin 5`.  It is
the combinatorial relabeling bridge from the classified rank-two shadow to the
fixed class pattern used by `SelectionStratumSemantic`.
-/
import Gtz.Wave.FiveThreeTieClassPattern
import Gtz.Wave.SelectionPrimitiveSplit

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 10000

namespace Gtz

open Finset

/-- Labels lying in unequal tie classes are distinct. -/
theorem ne_of_tieClass_eq_of_tieClass_eq_of_ne
    {size : ℕ} (design : WeightedDesign size 2)
    {firstLabel secondLabel : Fin size} {firstClass secondClass : Finset (Fin size)}
    (hfirst : tieClass design firstLabel = firstClass)
    (hsecond : tieClass design secondLabel = secondClass)
    (hne : firstClass ≠ secondClass) :
    firstLabel ≠ secondLabel := by
  intro heq
  apply hne
  calc
    firstClass = tieClass design firstLabel := hfirst.symm
    _ = tieClass design secondLabel := by rw [heq]
    _ = secondClass := hsecond

/-- **THE `(2,2,1)` CLASSES HAVE THE CANONICAL FIVE-LABEL PERMUTATION.** -/
theorem exists_two_two_one_tieClassPermutation
    (design : WeightedDesign 5 2)
    (hheavy : ∀ label : Fin 5, 1 ≤ leverageOf (design.atom label))
    (hnostrict : NoStrictPair design)
    (hcap : ∀ pivot : Fin 5, (tieClass design pivot).card ≤ 2) :
    ∃ relabel : Equiv.Perm (Fin 5),
      tieClass design (relabel 0) = {relabel 0}
        ∧ tieClass design (relabel 1) = {relabel 1, relabel 2}
        ∧ tieClass design (relabel 2) = {relabel 1, relabel 2}
        ∧ tieClass design (relabel 3) = {relabel 3, relabel 4}
        ∧ tieClass design (relabel 4) = {relabel 3, relabel 4} := by
  classical
  obtain ⟨pairOne, pairTwo, singleton, hnePair, hnePairSingleton,
      hnePairTwoSingleton, himage, hcardOne, hcardTwo, hcardSingleton⟩ :=
    exists_tieClasses_two_two_one design hheavy hnostrict hcap
  obtain ⟨betaFirst, betaSecond, hbetaNe, hpairOne⟩ :=
    Finset.card_eq_two.mp hcardOne
  obtain ⟨gammaFirst, gammaSecond, hgammaNe, hpairTwo⟩ :=
    Finset.card_eq_two.mp hcardTwo
  obtain ⟨alpha, hsingleton⟩ := Finset.card_eq_one.mp hcardSingleton
  have hmemPairOne : pairOne ∈ Finset.univ.image (tieClass design) := by
    rw [himage]
    simp
  have hmemPairTwo : pairTwo ∈ Finset.univ.image (tieClass design) := by
    rw [himage]
    simp
  have hmemSingleton : singleton ∈ Finset.univ.image (tieClass design) := by
    rw [himage]
    simp
  obtain ⟨pivotOne, -, hpivotOne⟩ := Finset.mem_image.mp hmemPairOne
  obtain ⟨pivotTwo, -, hpivotTwo⟩ := Finset.mem_image.mp hmemPairTwo
  obtain ⟨pivotSingleton, -, hpivotSingleton⟩ :=
    Finset.mem_image.mp hmemSingleton
  have hbetaFirstMem : betaFirst ∈ tieClass design pivotOne := by
    rw [hpivotOne, hpairOne]
    simp
  have hbetaSecondMem : betaSecond ∈ tieClass design pivotOne := by
    rw [hpivotOne, hpairOne]
    simp
  have hgammaFirstMem : gammaFirst ∈ tieClass design pivotTwo := by
    rw [hpivotTwo, hpairTwo]
    simp
  have hgammaSecondMem : gammaSecond ∈ tieClass design pivotTwo := by
    rw [hpivotTwo, hpairTwo]
    simp
  have halphaMem : alpha ∈ tieClass design pivotSingleton := by
    rw [hpivotSingleton, hsingleton]
    simp
  have hclassBetaFirst : tieClass design betaFirst = pairOne := by
    rw [tieClass_eq_of_mem design hheavy hnostrict hbetaFirstMem, hpivotOne]
  have hclassBetaSecond : tieClass design betaSecond = pairOne := by
    rw [tieClass_eq_of_mem design hheavy hnostrict hbetaSecondMem, hpivotOne]
  have hclassGammaFirst : tieClass design gammaFirst = pairTwo := by
    rw [tieClass_eq_of_mem design hheavy hnostrict hgammaFirstMem, hpivotTwo]
  have hclassGammaSecond : tieClass design gammaSecond = pairTwo := by
    rw [tieClass_eq_of_mem design hheavy hnostrict hgammaSecondMem, hpivotTwo]
  have hclassAlpha : tieClass design alpha = singleton := by
    rw [tieClass_eq_of_mem design hheavy hnostrict halphaMem, hpivotSingleton]
  have halphaBetaFirst : alpha ≠ betaFirst :=
    ne_of_tieClass_eq_of_tieClass_eq_of_ne design hclassAlpha hclassBetaFirst
      hnePairSingleton.symm
  have halphaBetaSecond : alpha ≠ betaSecond :=
    ne_of_tieClass_eq_of_tieClass_eq_of_ne design hclassAlpha hclassBetaSecond
      hnePairSingleton.symm
  have halphaGammaFirst : alpha ≠ gammaFirst :=
    ne_of_tieClass_eq_of_tieClass_eq_of_ne design hclassAlpha hclassGammaFirst
      hnePairTwoSingleton.symm
  have halphaGammaSecond : alpha ≠ gammaSecond :=
    ne_of_tieClass_eq_of_tieClass_eq_of_ne design hclassAlpha hclassGammaSecond
      hnePairTwoSingleton.symm
  have hbetaFirstGammaFirst : betaFirst ≠ gammaFirst :=
    ne_of_tieClass_eq_of_tieClass_eq_of_ne design hclassBetaFirst hclassGammaFirst
      hnePair
  have hbetaFirstGammaSecond : betaFirst ≠ gammaSecond :=
    ne_of_tieClass_eq_of_tieClass_eq_of_ne design hclassBetaFirst hclassGammaSecond
      hnePair
  have hbetaSecondGammaFirst : betaSecond ≠ gammaFirst :=
    ne_of_tieClass_eq_of_tieClass_eq_of_ne design hclassBetaSecond hclassGammaFirst
      hnePair
  have hbetaSecondGammaSecond : betaSecond ≠ gammaSecond :=
    ne_of_tieClass_eq_of_tieClass_eq_of_ne design hclassBetaSecond hclassGammaSecond
      hnePair
  have hinjective : Function.Injective
      ![alpha, betaFirst, betaSecond, gammaFirst, gammaSecond] := by
    intro first second heq
    fin_cases first <;> fin_cases second
    all_goals first
      | rfl
      | exact (halphaBetaFirst heq).elim
      | exact (halphaBetaFirst heq.symm).elim
      | exact (halphaBetaSecond heq).elim
      | exact (halphaBetaSecond heq.symm).elim
      | exact (halphaGammaFirst heq).elim
      | exact (halphaGammaFirst heq.symm).elim
      | exact (halphaGammaSecond heq).elim
      | exact (halphaGammaSecond heq.symm).elim
      | exact (hbetaNe heq).elim
      | exact (hbetaNe heq.symm).elim
      | exact (hgammaNe heq).elim
      | exact (hgammaNe heq.symm).elim
      | exact (hbetaFirstGammaFirst heq).elim
      | exact (hbetaFirstGammaFirst heq.symm).elim
      | exact (hbetaFirstGammaSecond heq).elim
      | exact (hbetaFirstGammaSecond heq.symm).elim
      | exact (hbetaSecondGammaFirst heq).elim
      | exact (hbetaSecondGammaFirst heq.symm).elim
      | exact (hbetaSecondGammaSecond heq).elim
      | exact (hbetaSecondGammaSecond heq.symm).elim
  let relabel : Equiv.Perm (Fin 5) :=
    Equiv.ofBijective ![alpha, betaFirst, betaSecond, gammaFirst, gammaSecond]
      (Finite.injective_iff_bijective.mp hinjective)
  refine ⟨relabel, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [relabel, hsingleton] using hclassAlpha
  · simpa [relabel, hpairOne] using hclassBetaFirst
  · simpa [relabel, hpairOne] using hclassBetaSecond
  · simpa [relabel, hpairTwo] using hclassGammaFirst
  · simpa [relabel, hpairTwo] using hclassGammaSecond

/-- Canonical relabeling for the sharp rank-two dual of a primitive five-three
tie. -/
theorem exists_two_two_one_tieClassPermutation_naimarkSharp
    (design : WeightedDesign 5 3) (htie : IsTie design)
    (hprim : IsPrimitiveDesign design) (dual : NaimarkDual design 2)
    (frame : SharpFrame dual) (hm : 2 ≤ 5) :
    ∃ relabel : Equiv.Perm (Fin 5),
      tieClass (naimarkSharpDesign frame hm) (relabel 0) = {relabel 0}
        ∧ tieClass (naimarkSharpDesign frame hm) (relabel 1)
            = {relabel 1, relabel 2}
        ∧ tieClass (naimarkSharpDesign frame hm) (relabel 2)
            = {relabel 1, relabel 2}
        ∧ tieClass (naimarkSharpDesign frame hm) (relabel 3)
            = {relabel 3, relabel 4}
        ∧ tieClass (naimarkSharpDesign frame hm) (relabel 4)
            = {relabel 3, relabel 4} := by
  let sharp := naimarkSharpDesign frame hm
  have htieSharp : IsTie sharp := isTie_naimarkSharpDesign_of_isTie frame hm htie
  exact exists_two_two_one_tieClassPermutation sharp
    (heavy_of_isTie sharp htieSharp) (noStrictPair_of_isTie sharp htieSharp)
    (card_tieClass_naimarkSharp_le_two design htie hprim dual frame hm)

end Gtz
