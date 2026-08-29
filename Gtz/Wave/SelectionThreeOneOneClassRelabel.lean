/-
# Canonical relabeling of a `(3,1,1)` tie-class partition

A five-atom rank-two tie has exactly three nonempty parallel classes.  If one
class has three members, the other two classes are forced to be singletons.
This module extracts the five labels and packages them as the canonical
permutation `(alpha alpha alpha)(beta)(gamma)` used by
`SelectionThreeOneOneSemantic`.
-/
import Gtz.Wave.SelectionThreeOneOneSemantic
import Gtz.Wave.SelectionClassRelabel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

open Finset

/-- A specified three-member tie class forces the remaining class sizes to be
`(1,1)`. -/
theorem exists_two_singleton_tieClasses_of_card_three
    (design : WeightedDesign 5 2)
    (hheavy : ∀ label : Fin 5, 1 ≤ leverageOf (design.atom label))
    (hnostrict : NoStrictPair design)
    (pivot : Fin 5) (htripleCard : (tieClass design pivot).card = 3) :
    ∃ singletonOne singletonTwo : Finset (Fin 5),
      tieClass design pivot ≠ singletonOne
        ∧ tieClass design pivot ≠ singletonTwo
        ∧ singletonOne ≠ singletonTwo
        ∧ Finset.univ.image (tieClass design)
            = {tieClass design pivot, singletonOne, singletonTwo}
        ∧ singletonOne.card = 1 ∧ singletonTwo.card = 1 := by
  classical
  let classes := Finset.univ.image (tieClass design)
  have hcount : classes.card = 3 :=
    card_image_tieClass_eq_three design hheavy hnostrict
  have hpivotMem : tieClass design pivot ∈ classes := by
    exact Finset.mem_image_of_mem _ (Finset.mem_univ pivot)
  have heraseCard : (classes.erase (tieClass design pivot)).card = 2 := by
    rw [Finset.card_erase_of_mem hpivotMem, hcount]
  obtain ⟨singletonOne, singletonTwo, hsingletonNe, herase⟩ :=
    Finset.card_eq_two.mp heraseCard
  have honeErase : singletonOne ∈ classes.erase (tieClass design pivot) := by
    rw [herase]
    simp
  have htwoErase : singletonTwo ∈ classes.erase (tieClass design pivot) := by
    rw [herase]
    simp
  have hpivotOne : tieClass design pivot ≠ singletonOne := by
    exact (Finset.mem_erase.mp honeErase).1.symm
  have hpivotTwo : tieClass design pivot ≠ singletonTwo := by
    exact (Finset.mem_erase.mp htwoErase).1.symm
  have himage : classes = {tieClass design pivot, singletonOne, singletonTwo} := by
    rw [show classes = insert (tieClass design pivot)
        (classes.erase (tieClass design pivot)) from (Finset.insert_erase hpivotMem).symm,
      herase]
  have hpositive : ∀ classSet ∈ classes, 1 ≤ classSet.card := by
    intro classSet hclass
    obtain ⟨representative, -, hrepresentative⟩ := Finset.mem_image.mp hclass
    subst hrepresentative
    exact Finset.card_pos.mpr
      ⟨representative, self_mem_tieClass design hheavy representative⟩
  have honeMem : singletonOne ∈ classes := Finset.mem_of_mem_erase honeErase
  have htwoMem : singletonTwo ∈ classes := Finset.mem_of_mem_erase htwoErase
  have honePos := hpositive singletonOne honeMem
  have htwoPos := hpositive singletonTwo htwoMem
  have hsum := sum_card_tieClasses_eq_size design hheavy hnostrict
  change ∑ classSet ∈ classes, classSet.card = 5 at hsum
  rw [himage, Finset.sum_insert (by simp [hpivotOne, hpivotTwo]),
    Finset.sum_insert (by simp [hsingletonNe]), Finset.sum_singleton,
    htripleCard] at hsum
  have honeCard : singletonOne.card = 1 := by omega
  have htwoCard : singletonTwo.card = 1 := by omega
  exact ⟨singletonOne, singletonTwo, hpivotOne, hpivotTwo,
    hsingletonNe, himage, honeCard, htwoCard⟩

/-- **THE `(3,1,1)` CLASSES HAVE THE CANONICAL FIVE-LABEL PERMUTATION.** -/
theorem exists_three_one_one_tieClassPermutation
    (design : WeightedDesign 5 2)
    (hheavy : ∀ label : Fin 5, 1 ≤ leverageOf (design.atom label))
    (hnostrict : NoStrictPair design)
    (pivot : Fin 5) (htripleCard : (tieClass design pivot).card = 3) :
    ∃ relabel : Equiv.Perm (Fin 5),
      tieClass design (relabel 0) = {relabel 0, relabel 1, relabel 2}
        ∧ tieClass design (relabel 1) = {relabel 0, relabel 1, relabel 2}
        ∧ tieClass design (relabel 2) = {relabel 0, relabel 1, relabel 2}
        ∧ tieClass design (relabel 3) = {relabel 3}
        ∧ tieClass design (relabel 4) = {relabel 4} := by
  classical
  obtain ⟨singletonOne, singletonTwo, hpivotOne, hpivotTwo, hsingletonNe,
      himage, honeCard, htwoCard⟩ :=
    exists_two_singleton_tieClasses_of_card_three
      design hheavy hnostrict pivot htripleCard
  obtain ⟨alphaZero, alphaOne, alphaTwo, hAlphaZeroOne, hAlphaZeroTwo,
      hAlphaOneTwo, htripleClass⟩ := Finset.card_eq_three.mp htripleCard
  obtain ⟨beta, hbetaClass⟩ := Finset.card_eq_one.mp honeCard
  obtain ⟨gamma, hgammaClass⟩ := Finset.card_eq_one.mp htwoCard
  have hbetaMemImage : singletonOne ∈ Finset.univ.image (tieClass design) := by
    rw [himage]
    simp
  have hgammaMemImage : singletonTwo ∈ Finset.univ.image (tieClass design) := by
    rw [himage]
    simp
  obtain ⟨betaPivot, -, hbetaPivot⟩ := Finset.mem_image.mp hbetaMemImage
  obtain ⟨gammaPivot, -, hgammaPivot⟩ := Finset.mem_image.mp hgammaMemImage
  have hbetaMem : beta ∈ tieClass design betaPivot := by
    rw [hbetaPivot, hbetaClass]
    simp
  have hgammaMem : gamma ∈ tieClass design gammaPivot := by
    rw [hgammaPivot, hgammaClass]
    simp
  have hclassBeta : tieClass design beta = singletonOne := by
    rw [tieClass_eq_of_mem design hheavy hnostrict hbetaMem, hbetaPivot]
  have hclassGamma : tieClass design gamma = singletonTwo := by
    rw [tieClass_eq_of_mem design hheavy hnostrict hgammaMem, hgammaPivot]
  have hclassAlphaZero : tieClass design alphaZero = tieClass design pivot := by
    exact tieClass_eq_of_mem design hheavy hnostrict
      (by rw [htripleClass]; simp)
  have hclassAlphaOne : tieClass design alphaOne = tieClass design pivot := by
    exact tieClass_eq_of_mem design hheavy hnostrict
      (by rw [htripleClass]; simp)
  have hclassAlphaTwo : tieClass design alphaTwo = tieClass design pivot := by
    exact tieClass_eq_of_mem design hheavy hnostrict
      (by rw [htripleClass]; simp)
  have hAlphaBeta : ∀ alpha ∈ tieClass design pivot, alpha ≠ beta := by
    intro alpha halpha heq
    have hbetaMemPivot : beta ∈ tieClass design pivot := by
      simpa [heq] using halpha
    have hbetaEq : tieClass design beta = tieClass design pivot :=
      tieClass_eq_of_mem design hheavy hnostrict hbetaMemPivot
    exact hpivotOne (hbetaEq.symm.trans hclassBeta)
  have hAlphaGamma : ∀ alpha ∈ tieClass design pivot, alpha ≠ gamma := by
    intro alpha halpha heq
    have hgammaMemPivot : gamma ∈ tieClass design pivot := by
      simpa [heq] using halpha
    have hgammaEq : tieClass design gamma = tieClass design pivot :=
      tieClass_eq_of_mem design hheavy hnostrict hgammaMemPivot
    exact hpivotTwo (hgammaEq.symm.trans hclassGamma)
  have hBetaGamma : beta ≠ gamma := by
    intro heq
    subst heq
    exact hsingletonNe (hclassBeta.symm.trans hclassGamma)
  have hAZmem : alphaZero ∈ tieClass design pivot := by rw [htripleClass]; simp
  have hAOmem : alphaOne ∈ tieClass design pivot := by rw [htripleClass]; simp
  have hATmem : alphaTwo ∈ tieClass design pivot := by rw [htripleClass]; simp
  have hinjective : Function.Injective
      ![alphaZero, alphaOne, alphaTwo, beta, gamma] := by
    intro first second heq
    fin_cases first <;> fin_cases second
    all_goals first
      | rfl
      | exact (hAlphaZeroOne heq).elim
      | exact (hAlphaZeroOne heq.symm).elim
      | exact (hAlphaZeroTwo heq).elim
      | exact (hAlphaZeroTwo heq.symm).elim
      | exact (hAlphaOneTwo heq).elim
      | exact (hAlphaOneTwo heq.symm).elim
      | exact (hAlphaBeta alphaZero hAZmem heq).elim
      | exact (hAlphaBeta alphaZero hAZmem heq.symm).elim
      | exact (hAlphaBeta alphaOne hAOmem heq).elim
      | exact (hAlphaBeta alphaOne hAOmem heq.symm).elim
      | exact (hAlphaBeta alphaTwo hATmem heq).elim
      | exact (hAlphaBeta alphaTwo hATmem heq.symm).elim
      | exact (hAlphaGamma alphaZero hAZmem heq).elim
      | exact (hAlphaGamma alphaZero hAZmem heq.symm).elim
      | exact (hAlphaGamma alphaOne hAOmem heq).elim
      | exact (hAlphaGamma alphaOne hAOmem heq.symm).elim
      | exact (hAlphaGamma alphaTwo hATmem heq).elim
      | exact (hAlphaGamma alphaTwo hATmem heq.symm).elim
      | exact (hBetaGamma heq).elim
      | exact (hBetaGamma heq.symm).elim
  let relabel : Equiv.Perm (Fin 5) :=
    Equiv.ofBijective ![alphaZero, alphaOne, alphaTwo, beta, gamma]
      (Finite.injective_iff_bijective.mp hinjective)
  refine ⟨relabel, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [relabel, htripleClass] using hclassAlphaZero
  · simpa [relabel, htripleClass] using hclassAlphaOne
  · simpa [relabel, htripleClass] using hclassAlphaTwo
  · simpa [relabel, hbetaClass] using hclassBeta
  · simpa [relabel, hgammaClass] using hclassGamma

end Gtz
