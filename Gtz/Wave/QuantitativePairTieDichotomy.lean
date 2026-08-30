/-
# The quantitative pair has an enemy or one unique circuit

The unconditional `1/25` pair theorem originally had three outcomes: an
independent negative completion, a dependent negative completion, or a full
four-fan.  The primitive four-fan is now impossible.  Primitivity supplies
one further rigidity: two different dependent completions of the same pair
would put four atoms in one plane, which a primitive `(6,3)` tie forbids.

Consequently every primitive tie has a quantitative pair in exactly one of
two useful configurations:

* an independent enemy completion; or
* one unique dependent negative completion, while all other three
  completions are independent weak dominators.

This is a genuine reduction of the primitive-tie microstructure.  The second
branch is the three-fan/circuit residual transported to a positive four-block
in the sharp design.
-/
import Gtz.Wave.PrimitiveFourFanKill
import Gtz.Wave.PrimitiveTiePackage
import Gtz.Wave.QuantitativePairTieFan

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3200000

namespace Gtz

open Matrix Finset

/-- **THE PRIMITIVE FOUR-FAN IS ABSENT WITHOUT CHOOSING DUAL DATA.** -/
theorem not_fourFan_of_primitiveTie_positivePair
    (D : WeightedDesign 6 3) (htie : IsTie D)
    (hprimitive : IsPrimitiveDesign D)
    {first second : Fin 6} (hfirstSecond : first ≠ second)
    (hminor : 0 < pairGapMinor (D.atom first) (D.atom second)) :
    ¬ (∀ completion : Fin 6, completion ≠ first → completion ≠ second →
      Dominates D {first, second, completion}) := by
  intro hfan
  obtain ⟨N⟩ : Nonempty (NaimarkDual D 3) := exists_naimarkDual D (by norm_num)
  obtain ⟨sharpFrame⟩ : Nonempty (SharpFrame N) := exists_sharpFrame N (by norm_num)
  exact false_of_primitive_fourFan D htie hprimitive N sharpFrame (by norm_num)
    hfirstSecond hminor hfan

/-- **A PAIR OF A PRIMITIVE TIE HAS AT MOST ONE DEPENDENT COMPLETION.**
Two such completions and the pair itself would be four coplanar atoms. -/
theorem eq_of_two_circuitCompletions_of_primitiveTie
    (D : WeightedDesign 6 3) (htie : IsTie D)
    (hprimitive : IsPrimitiveDesign D)
    {first second third fourth : Fin 6}
    (hfirstSecond : first ≠ second)
    (hthirdFirst : third ≠ first) (hthirdSecond : third ≠ second)
    (hfourthFirst : fourth ≠ first) (hfourthSecond : fourth ≠ second)
    (hthird : tripleBracket (D.atom first) (D.atom second) (D.atom third) = 0)
    (hfourth : tripleBracket (D.atom first) (D.atom second) (D.atom fourth) = 0) :
    third = fourth := by
  by_contra hthirdFourth
  let normalVec := bracketNormal (D.atom first) (D.atom second)
  have hnormalNe : normalVec ≠ 0 :=
    bracketNormal_atom_ne_zero_of_isPrimitiveDesign (by norm_num) D hprimitive
      first second hfirstSecond
  have hcoplanar : ∀ label ∈ ({first, second, third, fourth} : Finset (Fin 6)),
      D.atom label ⬝ᵥ normalVec = 0 := by
    intro label hlabel
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlabel
    rcases hlabel with rfl | rfl | rfl | rfl
    · rw [dotProduct_comm]
      exact bracketNormal_dotProduct_left _ _
    · rw [dotProduct_comm]
      exact bracketNormal_dotProduct_right _ _
    · rw [dotProduct_comm, ← tripleBracket_eq_bracketNormal_dotProduct]
      exact hthird
    · rw [dotProduct_comm, ← tripleBracket_eq_bracketNormal_dotProduct]
      exact hfourth
  have hcard : ({first, second, third, fourth} : Finset (Fin 6)).card = 4 := by
    rw [Finset.card_insert_of_notMem
          (by simp [hfirstSecond, Ne.symm hthirdFirst, Ne.symm hfourthFirst]),
      Finset.card_insert_of_notMem
          (by simp [Ne.symm hthirdSecond, Ne.symm hfourthSecond]),
      Finset.card_insert_of_notMem (by simp [hthirdFourth]),
      Finset.card_singleton]
  have hbound := card_coplanar_le_three_of_isPrimitiveDesign_of_isTie
    D hprimitive htie ({first, second, third, fourth} : Finset (Fin 6))
      hnormalNe hcoplanar
  omega

/-- **THE FAN-FREE QUANTITATIVE MICROSTRUCTURE.**  Every primitive `(6,3)`
tie has a pair of minor at least `1/25` and either an independent enemy, or a
unique dependent negative completion whose other three completions are
independent weak dominators. -/
theorem exists_oneTwentyFivePair_enemy_or_uniqueCircuit_threeFan
    (D : WeightedDesign 6 3) (htie : IsTie D)
    (hprimitive : IsPrimitiveDesign D) :
    ∃ excluded first second : Fin 6,
      excluded ≠ first ∧ excluded ≠ second ∧ first ≠ second
        ∧ (1 / 6 : ℝ) ≤ D.weight excluded
        ∧ (1 / 25 : ℝ) ≤ pairGapMinor (D.atom first) (D.atom second)
        ∧ ((∃ enemy : Fin 6, enemy ≠ first ∧ enemy ≠ second
              ∧ tripleBracket (D.atom first) (D.atom second) (D.atom enemy) ≠ 0
              ∧ (subsetSum D {first, second, enemy} - 1).det < 0)
          ∨ ∃ circuit : Fin 6, circuit ≠ first ∧ circuit ≠ second
              ∧ tripleBracket (D.atom first) (D.atom second) (D.atom circuit) = 0
              ∧ (subsetSum D {first, second, circuit} - 1).det < 0
              ∧ ∀ other : Fin 6, other ≠ first → other ≠ second →
                  other ≠ circuit →
                    tripleBracket (D.atom first) (D.atom second) (D.atom other) ≠ 0
                      ∧ Dominates D {first, second, other}) := by
  obtain ⟨excluded, first, second, hexcludedFirst, hexcludedSecond,
      hfirstSecond, hweight, hminorFloor, hbranch⟩ :=
    exists_oneTwentyFivePair_negativeCompletion_or_fourFan D htie hprimitive
  have hminor : 0 < pairGapMinor (D.atom first) (D.atom second) := by
    norm_num at hminorFloor ⊢
    linarith
  have hnegative : ∃ third : Fin 6, third ≠ first ∧ third ≠ second
      ∧ (subsetSum D {first, second, third} - 1).det < 0 := by
    rcases hbranch with hnegative | hfan
    · exact hnegative
    · exact False.elim
        (not_fourFan_of_primitiveTie_positivePair D htie hprimitive
          hfirstSecond hminor hfan)
  refine ⟨excluded, first, second, hexcludedFirst, hexcludedSecond,
    hfirstSecond, hweight, hminorFloor, ?_⟩
  by_cases henemy : ∃ enemy : Fin 6, enemy ≠ first ∧ enemy ≠ second
      ∧ tripleBracket (D.atom first) (D.atom second) (D.atom enemy) ≠ 0
      ∧ (subsetSum D {first, second, enemy} - 1).det < 0
  · exact Or.inl henemy
  · right
    obtain ⟨circuit, hcircuitFirst, hcircuitSecond, hcircuitNegative⟩ := hnegative
    have hcircuitBracket :
        tripleBracket (D.atom first) (D.atom second) (D.atom circuit) = 0 := by
      by_contra hcircuitBracket
      exact henemy ⟨circuit, hcircuitFirst, hcircuitSecond,
        hcircuitBracket, hcircuitNegative⟩
    refine ⟨circuit, hcircuitFirst, hcircuitSecond, hcircuitBracket,
      hcircuitNegative, ?_⟩
    intro other hotherFirst hotherSecond hotherCircuit
    have hotherBracket :
        tripleBracket (D.atom first) (D.atom second) (D.atom other) ≠ 0 := by
      intro hzero
      have heq := eq_of_two_circuitCompletions_of_primitiveTie D htie hprimitive
        hfirstSecond hcircuitFirst hcircuitSecond hotherFirst hotherSecond
        hcircuitBracket hzero
      exact hotherCircuit heq.symm
    have hheavy : AllHeavy D :=
      allHeavy_of_isPrimitiveDesign_of_isTie_sixThree D hprimitive htie
    have hnonposTriple := tripleGapDet_nonpos_of_isTie D htie hfirstSecond
      (Ne.symm hotherFirst) (Ne.symm hotherSecond) (hheavy first) hminor
    have hnonpos : (subsetSum D {first, second, other} - 1).det ≤ 0 := by
      rw [subsetSum_gapDet_eq_tripleGapDet D first second other hfirstSecond
        (Ne.symm hotherFirst) (Ne.symm hotherSecond)]
      exact hnonposTriple
    have hnonneg : 0 ≤ (subsetSum D {first, second, other} - 1).det := by
      exact le_of_not_gt fun hnegativeOther =>
        henemy ⟨other, hotherFirst, hotherSecond, hotherBracket, hnegativeOther⟩
    have hzero : (subsetSum D {first, second, other} - 1).det = 0 :=
      le_antisymm hnonpos hnonneg
    refine ⟨hotherBracket, ?_⟩
    exact dominates_of_gapDet_eq_zero_of_pairGapMinor_pos D hfirstSecond
      (Ne.symm hotherFirst) (Ne.symm hotherSecond) hminor (hheavy first) hzero

end Gtz
