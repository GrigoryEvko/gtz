/-
# Canonical class data of a four-atom rank-two tie

A rank-two tie has exactly three nonempty parallel classes.  On four labels
their sizes are therefore `(2,1,1)`.  This module fixes the canonical order

```
  (alpha) (beta beta) (gamma)
```

and packages the class geometry used by the four-atom raw-defect jaw.
-/
import Gtz.Wave.SelectionCanonicalClassData
import Gtz.Wave.SelectionClassMemberSigns
import Gtz.Wave.SelectionDefectRawMergeShadow

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

open Matrix Finset

/-- Some tie class of a four-atom rank-two tie has two members. -/
theorem exists_tieClass_card_two_four
    (design : WeightedDesign 4 2) (htie : IsTie design) :
    ∃ pivot : Fin 4, (tieClass design pivot).card = 2 := by
  classical
  have hheavy := heavy_of_isTie design htie
  have hnostrict := noStrictPair_of_isTie design htie
  let classes := Finset.univ.image (tieClass design)
  have hcount : classes.card = 3 :=
    card_image_tieClass_eq_three design hheavy hnostrict
  have hsum := sum_card_tieClasses_eq_size design hheavy hnostrict
  change ∑ classSet ∈ classes, classSet.card = 4 at hsum
  by_contra hnone
  push Not at hnone
  have hone : ∀ classSet ∈ classes, classSet.card = 1 := by
    intro classSet hclass
    obtain ⟨pivot, -, rfl⟩ := Finset.mem_image.mp hclass
    have hpos : 1 ≤ (tieClass design pivot).card :=
      Finset.card_pos.mpr
        ⟨pivot, self_mem_tieClass design hheavy pivot⟩
    have hupper := card_tieClass_le design hheavy hnostrict pivot
    have hne : (tieClass design pivot).card ≠ 2 := hnone pivot
    omega
  have hcollapse : ∑ classSet ∈ classes, classSet.card = 3 := by
    rw [Finset.sum_congr rfl hone, Finset.sum_const, hcount,
      nsmul_eq_mul, mul_one]
    norm_num
  omega

/-- Removing a two-member class leaves two singleton classes. -/
theorem exists_two_singleton_tieClasses_of_card_two_four
    (design : WeightedDesign 4 2) (htie : IsTie design)
    (pivot : Fin 4) (hpairCard : (tieClass design pivot).card = 2) :
    ∃ singletonOne singletonTwo : Finset (Fin 4),
      tieClass design pivot ≠ singletonOne
        ∧ tieClass design pivot ≠ singletonTwo
        ∧ singletonOne ≠ singletonTwo
        ∧ Finset.univ.image (tieClass design)
            = {tieClass design pivot, singletonOne, singletonTwo}
        ∧ singletonOne.card = 1 ∧ singletonTwo.card = 1 := by
  classical
  have hheavy := heavy_of_isTie design htie
  have hnostrict := noStrictPair_of_isTie design htie
  let classes := Finset.univ.image (tieClass design)
  have hcount : classes.card = 3 :=
    card_image_tieClass_eq_three design hheavy hnostrict
  have hpivotMem : tieClass design pivot ∈ classes :=
    Finset.mem_image_of_mem _ (Finset.mem_univ pivot)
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
  have hpivotOne : tieClass design pivot ≠ singletonOne :=
    (Finset.mem_erase.mp honeErase).1.symm
  have hpivotTwo : tieClass design pivot ≠ singletonTwo :=
    (Finset.mem_erase.mp htwoErase).1.symm
  have himage : classes = {tieClass design pivot, singletonOne, singletonTwo} := by
    rw [show classes = insert (tieClass design pivot)
        (classes.erase (tieClass design pivot)) from
      (Finset.insert_erase hpivotMem).symm, herase]
  have hpositive : ∀ classSet ∈ classes, 1 ≤ classSet.card := by
    intro classSet hclass
    obtain ⟨representative, -, rfl⟩ := Finset.mem_image.mp hclass
    exact Finset.card_pos.mpr
      ⟨representative, self_mem_tieClass design hheavy representative⟩
  have honePos := hpositive singletonOne (Finset.mem_of_mem_erase honeErase)
  have htwoPos := hpositive singletonTwo (Finset.mem_of_mem_erase htwoErase)
  have hsum := sum_card_tieClasses_eq_size design hheavy hnostrict
  change ∑ classSet ∈ classes, classSet.card = 4 at hsum
  rw [himage, Finset.sum_insert (by simp [hpivotOne, hpivotTwo]),
    Finset.sum_insert (by simp [hsingletonNe]), Finset.sum_singleton,
    hpairCard] at hsum
  have honeCard : singletonOne.card = 1 := by omega
  have htwoCard : singletonTwo.card = 1 := by omega
  exact ⟨singletonOne, singletonTwo, hpivotOne, hpivotTwo,
    hsingletonNe, himage, honeCard, htwoCard⟩

/-- **THE CANONICAL `(1,2,1)` RELABELING.** -/
theorem exists_one_two_one_tieClassPermutation
    (design : WeightedDesign 4 2) (htie : IsTie design) :
    ∃ relabel : Equiv.Perm (Fin 4),
      tieClass design (relabel 0) = {relabel 0}
        ∧ tieClass design (relabel 1) = {relabel 1, relabel 2}
        ∧ tieClass design (relabel 2) = {relabel 1, relabel 2}
        ∧ tieClass design (relabel 3) = {relabel 3} := by
  classical
  have hheavy := heavy_of_isTie design htie
  have hnostrict := noStrictPair_of_isTie design htie
  obtain ⟨pivot, hpairCard⟩ := exists_tieClass_card_two_four design htie
  obtain ⟨singletonOne, singletonTwo, hpivotOne, hpivotTwo, hsingletonNe,
      himage, honeCard, htwoCard⟩ :=
    exists_two_singleton_tieClasses_of_card_two_four design htie pivot hpairCard
  obtain ⟨betaFirst, betaSecond, hbetaNe, hpair⟩ :=
    Finset.card_eq_two.mp hpairCard
  obtain ⟨alpha, halphaSet⟩ := Finset.card_eq_one.mp honeCard
  obtain ⟨gamma, hgammaSet⟩ := Finset.card_eq_one.mp htwoCard
  have halphaImage : singletonOne ∈ Finset.univ.image (tieClass design) := by
    rw [himage]
    simp
  have hgammaImage : singletonTwo ∈ Finset.univ.image (tieClass design) := by
    rw [himage]
    simp
  obtain ⟨alphaPivot, -, halphaPivot⟩ := Finset.mem_image.mp halphaImage
  obtain ⟨gammaPivot, -, hgammaPivot⟩ := Finset.mem_image.mp hgammaImage
  have halphaMem : alpha ∈ tieClass design alphaPivot := by
    rw [halphaPivot, halphaSet]
    simp
  have hgammaMem : gamma ∈ tieClass design gammaPivot := by
    rw [hgammaPivot, hgammaSet]
    simp
  have hclassAlpha : tieClass design alpha = singletonOne := by
    rw [tieClass_eq_of_mem design hheavy hnostrict halphaMem, halphaPivot]
  have hclassGamma : tieClass design gamma = singletonTwo := by
    rw [tieClass_eq_of_mem design hheavy hnostrict hgammaMem, hgammaPivot]
  have hclassBetaFirst : tieClass design betaFirst = tieClass design pivot :=
    tieClass_eq_of_mem design hheavy hnostrict (by rw [hpair]; simp)
  have hclassBetaSecond : tieClass design betaSecond = tieClass design pivot :=
    tieClass_eq_of_mem design hheavy hnostrict (by rw [hpair]; simp)
  have halphaBetaFirst : alpha ≠ betaFirst :=
    ne_of_tieClass_eq_of_tieClass_eq_of_ne design hclassAlpha hclassBetaFirst
      hpivotOne.symm
  have halphaBetaSecond : alpha ≠ betaSecond :=
    ne_of_tieClass_eq_of_tieClass_eq_of_ne design hclassAlpha hclassBetaSecond
      hpivotOne.symm
  have halphaGamma : alpha ≠ gamma :=
    ne_of_tieClass_eq_of_tieClass_eq_of_ne design hclassAlpha hclassGamma
      hsingletonNe
  have hbetaFirstGamma : betaFirst ≠ gamma :=
    ne_of_tieClass_eq_of_tieClass_eq_of_ne design hclassBetaFirst hclassGamma
      hpivotTwo
  have hbetaSecondGamma : betaSecond ≠ gamma :=
    ne_of_tieClass_eq_of_tieClass_eq_of_ne design hclassBetaSecond hclassGamma
      hpivotTwo
  have hinjective : Function.Injective ![alpha, betaFirst, betaSecond, gamma] := by
    intro first second heq
    fin_cases first <;> fin_cases second
    all_goals first
      | rfl
      | exact (halphaBetaFirst heq).elim
      | exact (halphaBetaFirst heq.symm).elim
      | exact (halphaBetaSecond heq).elim
      | exact (halphaBetaSecond heq.symm).elim
      | exact (halphaGamma heq).elim
      | exact (halphaGamma heq.symm).elim
      | exact (hbetaNe heq).elim
      | exact (hbetaNe heq.symm).elim
      | exact (hbetaFirstGamma heq).elim
      | exact (hbetaFirstGamma heq.symm).elim
      | exact (hbetaSecondGamma heq).elim
      | exact (hbetaSecondGamma heq.symm).elim
  let relabel : Equiv.Perm (Fin 4) :=
    Equiv.ofBijective ![alpha, betaFirst, betaSecond, gamma]
      (Finite.injective_iff_bijective.mp hinjective)
  refine ⟨relabel, ?_, ?_, ?_, ?_⟩
  · simpa [relabel, halphaSet] using hclassAlpha
  · simpa [relabel, hpair] using hclassBetaFirst
  · simpa [relabel, hpair] using hclassBetaSecond
  · simpa [relabel, hgammaSet] using hclassGamma

end Gtz
