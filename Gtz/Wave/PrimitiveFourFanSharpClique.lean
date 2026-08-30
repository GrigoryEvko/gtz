/-
# A primitive four-fan becomes a strict clique in the sharp design

For a positive fan pair `{a,b}`, every dominated completion lies on the unit
shell of the Lorentz form `S_{ab} - I`.  At a primitive design two distinct
completion atoms are not parallel.  The landed reverse Cauchy inequality
`sq_pairGapMinor_lt_sq_adjugate_cross_reading` therefore makes every fan
adjugate cross-reading strictly larger in square than `m_ab^2`.

Combined with the exact fan identity, this gives the quantitative four-set
floor

```
  m_ab < det(S_{abcd} - I)
```

for every two distinct completions.  Sharp complement transport then upgrades
the nonnegative outside block of `FourFanSharpBlock` to a complete strict
`K4`: all six pair minors on the four outside labels are positive.

Primitivity is essential.  `uniformTieDesign_positivePair_twoThree_fourFan`
is an exact nonprimitive fan control, with a split parallel class among its
completions.
-/
import Gtz.Wave.FourFanSharpBlock
import Gtz.Wave.FourSetPsdLayer

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix Finset

/-! ## 1. Reverse Cauchy makes every fan four-set quantitative -/

/-- **THE PRIMITIVE FAN FLOOR.**  The determinant of a four-set through two
distinct fan completions is strictly larger than the original positive pair
minor. -/
theorem pairGapMinor_lt_fourSetGapDet_of_primitive_fourFanPair
    (D : WeightedDesign 6 3) (htie : IsTie D)
    (hprimitive : IsPrimitiveDesign D)
    {first second third fourth : Fin 6}
    (hfirstSecond : first ≠ second)
    (hfirstThird : first ≠ third) (hsecondThird : second ≠ third)
    (hfirstFourth : first ≠ fourth) (hsecondFourth : second ≠ fourth)
    (hthirdFourth : third ≠ fourth)
    (hminor : 0 < pairGapMinor (D.atom first) (D.atom second))
    (hdomThird : Dominates D {first, second, third})
    (hdomFourth : Dominates D {first, second, fourth}) :
    pairGapMinor (D.atom first) (D.atom second)
      < (subsetSum D {first, second, third, fourth} - 1).det := by
  have hidentity :=
    pairGapMinor_mul_fourSetGapDet_eq_sq_adjugateCross_of_two_dominates
      D htie hfirstSecond hfirstThird hsecondThird hfirstFourth
      hsecondFourth hthirdFourth hdomThird hdomFourth
  have hcrossFloor :=
    sq_pairGapMinor_lt_sq_adjugate_cross_reading
      D htie hprimitive hfirstSecond
      (Ne.symm hfirstThird) (Ne.symm hsecondThird)
      (Ne.symm hfirstFourth) (Ne.symm hsecondFourth) hthirdFourth
      hminor hdomThird hdomFourth
  nlinarith

/-- Every pair of distinct outside completions of a primitive positive fan
clears the same strict four-set floor. -/
theorem forall_pairGapMinor_lt_fourSetGapDet_of_primitive_fourFan
    (D : WeightedDesign 6 3) (htie : IsTie D)
    (hprimitive : IsPrimitiveDesign D)
    {first second : Fin 6} (hfirstSecond : first ≠ second)
    (hminor : 0 < pairGapMinor (D.atom first) (D.atom second))
    (hfan : ∀ third : Fin 6, third ≠ first → third ≠ second →
      Dominates D {first, second, third}) :
    ∀ third fourth : Fin 6,
      third ≠ first → third ≠ second → fourth ≠ first → fourth ≠ second →
      third ≠ fourth →
      pairGapMinor (D.atom first) (D.atom second)
        < (subsetSum D {first, second, third, fourth} - 1).det := by
  intro third fourth hthirdFirst hthirdSecond hfourthFirst hfourthSecond
    hthirdFourth
  exact pairGapMinor_lt_fourSetGapDet_of_primitive_fourFanPair
    D htie hprimitive hfirstSecond
    (Ne.symm hthirdFirst) (Ne.symm hthirdSecond)
    (Ne.symm hfourthFirst) (Ne.symm hfourthSecond) hthirdFourth hminor
    (hfan third hthirdFirst hthirdSecond)
    (hfan fourth hfourthFirst hfourthSecond)

/-! ## 2. The local strict sharp edge -/

/-- **A PRIMITIVE FAN FOUR-SET GIVES A STRICT COMPLEMENTARY SHARP PAIR.** -/
theorem naimarkSharp_pairGapMinor_pos_of_primitive_fourFan_compl
    (D : WeightedDesign 6 3) (htie : IsTie D)
    (hprimitive : IsPrimitiveDesign D)
    (N : NaimarkDual D 3) (F : SharpFrame N) (hm : 2 ≤ 6)
    (congruence : Matrix (Fin 3) (Fin 3) ℝ)
    (hunit : IsUnit congruence.det)
    (hcongr : congruenceᵀ * totalGap D * congruence = 1)
    {fanFirst fanSecond completionFirst completionSecond sharpFirst sharpSecond : Fin 6}
    (hfanPair : fanFirst ≠ fanSecond)
    (hfanFirstCompletionFirst : fanFirst ≠ completionFirst)
    (hfanSecondCompletionFirst : fanSecond ≠ completionFirst)
    (hfanFirstCompletionSecond : fanFirst ≠ completionSecond)
    (hfanSecondCompletionSecond : fanSecond ≠ completionSecond)
    (hcompletion : completionFirst ≠ completionSecond)
    (hsharp : sharpFirst ≠ sharpSecond)
    (hcompl : (({sharpFirst, sharpSecond} : Finset (Fin 6))ᶜ)
      = {fanFirst, fanSecond, completionFirst, completionSecond})
    (hminor : 0 < pairGapMinor (D.atom fanFirst) (D.atom fanSecond))
    (hdomFirst : Dominates D {fanFirst, fanSecond, completionFirst})
    (hdomSecond : Dominates D {fanFirst, fanSecond, completionSecond}) :
    0 < pairGapMinor ((naimarkSharpDesign F hm).atom sharpFirst)
      ((naimarkSharpDesign F hm).atom sharpSecond) := by
  have hfourFloor :=
    pairGapMinor_lt_fourSetGapDet_of_primitive_fourFanPair
      D htie hprimitive hfanPair
      hfanFirstCompletionFirst hfanSecondCompletionFirst
      hfanFirstCompletionSecond hfanSecondCompletionSecond hcompletion
      hminor hdomFirst hdomSecond
  have hdet : 0 <
      (subsetSum D (({sharpFirst, sharpSecond} : Finset (Fin 6))ᶜ) - 1).det := by
    rw [hcompl]
    linarith
  exact naimarkSharp_pairGapMinor_pos_of_complGapDet_pos
    N F hm congruence hunit hcongr hsharp hdet

/-! ## 3. The whole outside block is strict -/

/-- **A PRIMITIVE POSITIVE FOUR-FAN TRANSPORTS TO A STRICT `K4` IN THE SHARP
DESIGN.**  Every pair of labels outside the fan pair has positive sharp pair
minor. -/
theorem naimarkSharp_pairGapMinor_pos_on_outside_of_primitive_fourFan
    (D : WeightedDesign 6 3) (htie : IsTie D)
    (hprimitive : IsPrimitiveDesign D)
    (N : NaimarkDual D 3) (F : SharpFrame N) (hm : 2 ≤ 6)
    (congruence : Matrix (Fin 3) (Fin 3) ℝ)
    (hunit : IsUnit congruence.det)
    (hcongr : congruenceᵀ * totalGap D * congruence = 1)
    {fanFirst fanSecond : Fin 6} (hfanPair : fanFirst ≠ fanSecond)
    (hminor : 0 < pairGapMinor (D.atom fanFirst) (D.atom fanSecond))
    (hfan : ∀ completion : Fin 6,
      completion ≠ fanFirst → completion ≠ fanSecond →
        Dominates D {fanFirst, fanSecond, completion}) :
    ∀ sharpFirst sharpSecond : Fin 6,
      sharpFirst ≠ fanFirst → sharpFirst ≠ fanSecond →
      sharpSecond ≠ fanFirst → sharpSecond ≠ fanSecond →
      sharpFirst ≠ sharpSecond →
      0 < pairGapMinor ((naimarkSharpDesign F hm).atom sharpFirst)
        ((naimarkSharpDesign F hm).atom sharpSecond) := by
  classical
  intro sharpFirst sharpSecond hsharpFirstFanFirst hsharpFirstFanSecond
    hsharpSecondFanFirst hsharpSecondFanSecond hsharpPair
  let fourSet : Finset (Fin 6) := ({sharpFirst, sharpSecond} : Finset (Fin 6))ᶜ
  let fanSet : Finset (Fin 6) := {fanFirst, fanSecond}
  let remaining : Finset (Fin 6) := fourSet \ fanSet
  have hsharpCard : ({sharpFirst, sharpSecond} : Finset (Fin 6)).card = 2 :=
    Finset.card_pair hsharpPair
  have hfourCard : fourSet.card = 4 := by
    dsimp only [fourSet]
    rw [Finset.card_compl, hsharpCard]
    norm_num
  have hfanCard : fanSet.card = 2 := by
    dsimp only [fanSet]
    exact Finset.card_pair hfanPair
  have hfanSubset : fanSet ⊆ fourSet := by
    intro label hlabel
    have hnotSharp : label ≠ sharpFirst ∧ label ≠ sharpSecond := by
      simp only [fanSet, Finset.mem_insert, Finset.mem_singleton] at hlabel
      rcases hlabel with rfl | rfl
      · exact ⟨Ne.symm hsharpFirstFanFirst, Ne.symm hsharpSecondFanFirst⟩
      · exact ⟨Ne.symm hsharpFirstFanSecond, Ne.symm hsharpSecondFanSecond⟩
    change label ∈ (({sharpFirst, sharpSecond} : Finset (Fin 6))ᶜ)
    rw [Finset.mem_compl]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    push Not
    exact hnotSharp
  have hremainingCard : remaining.card = 2 := by
    dsimp only [remaining]
    rw [Finset.card_sdiff_of_subset hfanSubset, hfourCard, hfanCard]
  obtain ⟨completionFirst, completionSecond, hcompletion, hremaining⟩ :=
    Finset.card_eq_two.mp hremainingCard
  have hcompletionFirstMem : completionFirst ∈ remaining := by
    rw [hremaining]
    exact Finset.mem_insert_self _ _
  have hcompletionSecondMem : completionSecond ∈ remaining := by
    rw [hremaining]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hcompletionFirstNot : completionFirst ∉ fanSet :=
    (Finset.mem_sdiff.mp hcompletionFirstMem).2
  have hcompletionSecondNot : completionSecond ∉ fanSet :=
    (Finset.mem_sdiff.mp hcompletionSecondMem).2
  have hcompletionFirstNe : completionFirst ≠ fanFirst ∧ completionFirst ≠ fanSecond := by
    simpa only [fanSet, Finset.mem_insert, Finset.mem_singleton, not_or]
      using hcompletionFirstNot
  have hcompletionSecondNe : completionSecond ≠ fanFirst ∧ completionSecond ≠ fanSecond := by
    simpa only [fanSet, Finset.mem_insert, Finset.mem_singleton, not_or]
      using hcompletionSecondNot
  have hcompl : (({sharpFirst, sharpSecond} : Finset (Fin 6))ᶜ)
      = {fanFirst, fanSecond, completionFirst, completionSecond} := by
    change fourSet = {fanFirst, fanSecond, completionFirst, completionSecond}
    ext label
    have hdecomp : label ∈ fourSet ↔ label ∈ remaining ∨ label ∈ fanSet := by
      constructor
      · intro hlabel
        by_cases hfanLabel : label ∈ fanSet
        · exact Or.inr hfanLabel
        · exact Or.inl (Finset.mem_sdiff.mpr ⟨hlabel, hfanLabel⟩)
      · rintro (hlabel | hlabel)
        · exact (Finset.mem_sdiff.mp hlabel).1
        · exact hfanSubset hlabel
    rw [hdecomp, hremaining]
    simp only [fanSet, Finset.mem_insert, Finset.mem_singleton]
    tauto
  exact naimarkSharp_pairGapMinor_pos_of_primitive_fourFan_compl
    D htie hprimitive N F hm congruence hunit hcongr hfanPair
    (Ne.symm hcompletionFirstNe.1) (Ne.symm hcompletionFirstNe.2)
    (Ne.symm hcompletionSecondNe.1) (Ne.symm hcompletionSecondNe.2)
    hcompletion hsharpPair hcompl hminor
    (hfan completionFirst hcompletionFirstNe.1 hcompletionFirstNe.2)
    (hfan completionSecond hcompletionSecondNe.1 hcompletionSecondNe.2)

end Gtz
