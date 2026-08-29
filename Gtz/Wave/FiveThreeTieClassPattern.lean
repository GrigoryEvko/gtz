/-
# The `(2,2,1)` class pattern of a primitive five-three tie

The landed rank-two classification gives exactly three parallel classes in
every `(5,2)` tie.  Primitivity of the sharp `(5,3)` partner forbids a
three-element class.  Three nonempty classes of size at most two partitioning
five labels therefore have sizes `(2,2,1)`.

This module packages that argument as the exact combinatorial normal-form
interface consumed by the finite-deflation program.  It adds no coordinate
classification: the class directions are still carried by the existing sharp
design.
-/
import Gtz.Wave.FiniteDeflationCriterion
import Gtz.Wave.RankTwoTieClassification
import Gtz.Ties.FiveThreeRankTwoDescent

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

open Matrix Finset

/-! ## Generic class combinatorics -/

theorem sum_card_tieClasses_eq_size {size : ℕ} (design : WeightedDesign size 2)
    (hheavy : ∀ label : Fin size, 1 ≤ leverageOf (design.atom label))
    (hnostrict : NoStrictPair design) :
    ∑ classSet ∈ Finset.univ.image (tieClass design), classSet.card = size := by
  classical
  have hfiber := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Fin size)))
    (t := Finset.univ.image (tieClass design))
    (f := tieClass design)
    (fun label _ => Finset.mem_image_of_mem _ (Finset.mem_univ label))
  rw [Finset.card_univ, Fintype.card_fin] at hfiber
  have hclasses :
      ∑ classSet ∈ Finset.univ.image (tieClass design), classSet.card
        = ∑ classSet ∈ Finset.univ.image (tieClass design),
            (Finset.univ.filter fun label => tieClass design label = classSet).card := by
    refine Finset.sum_congr rfl fun classSet hclass => ?_
    obtain ⟨pivot, -, hpivot⟩ := Finset.mem_image.mp hclass
    subst hpivot
    rw [filter_tieClass_eq design hheavy hnostrict pivot]
  exact hclasses.trans hfiber.symm

/-- Three nonempty classes, each of size at most two, partitioning five labels
can be ordered as `(2,2,1)`. -/
theorem exists_tieClasses_two_two_one
    (design : WeightedDesign 5 2)
    (hheavy : ∀ label : Fin 5, 1 ≤ leverageOf (design.atom label))
    (hnostrict : NoStrictPair design)
    (hcap : ∀ pivot : Fin 5, (tieClass design pivot).card ≤ 2) :
    ∃ pairClassOne pairClassTwo singletonClass : Finset (Fin 5),
      pairClassOne ≠ pairClassTwo ∧ pairClassOne ≠ singletonClass
        ∧ pairClassTwo ≠ singletonClass
        ∧ Finset.univ.image (tieClass design)
            = {pairClassOne, pairClassTwo, singletonClass}
        ∧ pairClassOne.card = 2 ∧ pairClassTwo.card = 2
        ∧ singletonClass.card = 1 := by
  classical
  have hcount := card_image_tieClass_eq_three design hheavy hnostrict
  obtain ⟨classOne, classTwo, classThree, hne12, hne13, hne23, himage⟩ :=
    Finset.card_eq_three.mp hcount
  have hmemOne : classOne ∈ Finset.univ.image (tieClass design) := by
    rw [himage]
    simp
  have hmemTwo : classTwo ∈ Finset.univ.image (tieClass design) := by
    rw [himage]
    simp
  have hmemThree : classThree ∈ Finset.univ.image (tieClass design) := by
    rw [himage]
    simp
  have hpos : ∀ classSet ∈ Finset.univ.image (tieClass design), 1 ≤ classSet.card := by
    intro classSet hclass
    obtain ⟨pivot, -, hpivot⟩ := Finset.mem_image.mp hclass
    subst hpivot
    exact Finset.card_pos.mpr ⟨pivot, self_mem_tieClass design hheavy pivot⟩
  have hcapImage : ∀ classSet ∈ Finset.univ.image (tieClass design), classSet.card ≤ 2 := by
    intro classSet hclass
    obtain ⟨pivot, -, hpivot⟩ := Finset.mem_image.mp hclass
    subst hpivot
    exact hcap pivot
  have hsum := sum_card_tieClasses_eq_size design hheavy hnostrict
  rw [himage, Finset.sum_insert (by simp [hne12, hne13]),
    Finset.sum_insert (by simp [hne23]), Finset.sum_singleton] at hsum
  have hposOne := hpos classOne hmemOne
  have hposTwo := hpos classTwo hmemTwo
  have hposThree := hpos classThree hmemThree
  have hcapOne := hcapImage classOne hmemOne
  have hcapTwo := hcapImage classTwo hmemTwo
  have hcapThree := hcapImage classThree hmemThree
  by_cases hone : classOne.card = 1
  · refine ⟨classTwo, classThree, classOne, hne23, hne12.symm, hne13.symm,
      ?_, ?_, ?_, hone⟩
    · rw [himage]
      ext classSet
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    · omega
    · omega
  · have htwoOne : classOne.card = 2 := by omega
    by_cases htwo : classTwo.card = 1
    · refine ⟨classOne, classThree, classTwo, hne13, hne12, hne23.symm,
        ?_, htwoOne, ?_, htwo⟩
      · rw [himage]
        ext classSet
        simp only [Finset.mem_insert, Finset.mem_singleton]
        tauto
      · omega
    · have htwoTwo : classTwo.card = 2 := by omega
      refine ⟨classOne, classTwo, classThree, hne12, hne13, hne23,
        himage, htwoOne, htwoTwo, ?_⟩
      omega

/-! ## Primitivity supplies the class cap -/

/-- Every class of the sharp rank-two tie of a primitive five-three design has
at most two members.  This is the arbitrary-class wrapper around
`naimarkSharp_no_parallel_triple_of_isPrimitiveDesign`. -/
theorem card_tieClass_naimarkSharp_le_two
    (design : WeightedDesign 5 3) (htie : IsTie design)
    (hprim : IsPrimitiveDesign design) (dual : NaimarkDual design 2)
    (frame : SharpFrame dual) (hm : 2 ≤ 5) (pivot : Fin 5) :
    (tieClass (naimarkSharpDesign frame hm) pivot).card ≤ 2 := by
  let sharp := naimarkSharpDesign frame hm
  have htieSharp : IsTie sharp := isTie_naimarkSharpDesign_of_isTie frame hm htie
  have hheavy := heavy_of_isTie sharp htieSharp
  have hnostrict := noStrictPair_of_isTie sharp htieSharp
  change (tieClass sharp pivot).card ≤ 2
  by_contra hcard
  have hthree : 2 < (tieClass sharp pivot).card := by omega
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ :=
    Finset.two_lt_card_iff.mp hthree
  have hclassA : tieClass sharp a = tieClass sharp pivot :=
    tieClass_eq_of_mem sharp hheavy hnostrict ha
  have hbA : b ∈ tieClass sharp a := by rwa [hclassA]
  have hcA : c ∈ tieClass sharp a := by rwa [hclassA]
  have hclassB : tieClass sharp b = tieClass sharp pivot :=
    tieClass_eq_of_mem sharp hheavy hnostrict hb
  have hcB : c ∈ tieClass sharp b := by rwa [hclassB]
  have hwab : planeWedge (sharp.atom a) (sharp.atom b) = 0 :=
    (mem_tieClass_iff_planeWedge_eq_zero sharp hheavy hnostrict a b).mp hbA
  have hwac : planeWedge (sharp.atom a) (sharp.atom c) = 0 :=
    (mem_tieClass_iff_planeWedge_eq_zero sharp hheavy hnostrict a c).mp hcA
  have hwbc : planeWedge (sharp.atom b) (sharp.atom c) = 0 :=
    (mem_tieClass_iff_planeWedge_eq_zero sharp hheavy hnostrict b c).mp hcB
  have hzab : pairBracket sharp a b = 0 := by
    simpa [pairBracket, planeWedge] using hwab
  have hzac : pairBracket sharp a c = 0 := by
    simpa [pairBracket, planeWedge] using hwac
  have hzbc : pairBracket sharp b c = 0 := by
    simpa [pairBracket, planeWedge] using hwbc
  have htripleCard : ({a, b, c} : Finset (Fin 5)).card = 3 := card_triple_eq hab hac hbc
  have hcomplCard : (({a, b, c} : Finset (Fin 5))ᶜ).card = 2 := by
    rw [Finset.card_compl, htripleCard, Fintype.card_fin]
  obtain ⟨y, z, hyz, hcompl⟩ := Finset.card_eq_two.mp hcomplCard
  have hT : ({y, z} : Finset (Fin 5))ᶜ = {a, b, c} := by
    rw [← hcompl]
    simp
  exact (naimarkSharp_no_parallel_triple_of_isPrimitiveDesign
    design hprim dual frame hm hyz hT hab hac hbc) ⟨hzab, hzac, hzbc⟩

/-- **THE PRIMITIVE FIVE-THREE NORMAL-FORM INTERFACE.**  Every chosen sharp
rank-two dual of a primitive five-three tie has class pattern `(2,2,1)`. -/
theorem exists_two_two_one_tieClasses_naimarkSharp
    (design : WeightedDesign 5 3) (htie : IsTie design)
    (hprim : IsPrimitiveDesign design) (dual : NaimarkDual design 2)
    (frame : SharpFrame dual) (hm : 2 ≤ 5) :
    ∃ pairClassOne pairClassTwo singletonClass : Finset (Fin 5),
      pairClassOne ≠ pairClassTwo ∧ pairClassOne ≠ singletonClass
        ∧ pairClassTwo ≠ singletonClass
        ∧ Finset.univ.image (tieClass (naimarkSharpDesign frame hm))
            = {pairClassOne, pairClassTwo, singletonClass}
        ∧ pairClassOne.card = 2 ∧ pairClassTwo.card = 2
        ∧ singletonClass.card = 1 := by
  let sharp := naimarkSharpDesign frame hm
  have htieSharp : IsTie sharp := isTie_naimarkSharpDesign_of_isTie frame hm htie
  exact exists_tieClasses_two_two_one sharp (heavy_of_isTie sharp htieSharp)
    (noStrictPair_of_isTie sharp htieSharp)
    (card_tieClass_naimarkSharp_le_two design htie hprim dual frame hm)

end Gtz
