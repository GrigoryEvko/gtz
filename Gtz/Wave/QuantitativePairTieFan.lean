/-
# The quantitative pair at a primitive tie: enemy, circuit, or four-fan

Every `(6,3)` design has a weight-`1/6` atom whose complement contains a pair
with minor at least `1/25`.  At a primitive tie all atoms are heavy.  The tie
sign law therefore makes every genuine completion of that pair nonpositive.

There are only three possible outcomes:

* one negative completion has nonzero bracket: an independent enemy;
* one negative completion has zero bracket: a dependent circuit;
* no completion is negative, so all four determinants vanish and the exact
  tie criterion makes all four triples weak dominators.

The last branch is not vacuous.  The shipped uniform `(6,3)` tie has a split
parallel class, and its pair `{2,3}` has all four completions dominating.  The
fixture is included as an exact negative control: any future kill of the
four-fan must use primitivity, not the tie and pair inequalities alone.
-/
import Gtz.Wave.ComplementPairMinorFloor
import Gtz.Wave.TieSignLaw
import Gtz.Wave.PlaneShadowPairBridge
import Gtz.Wave.TieCorpusCensus
import Gtz.Quantitative.ExtremalBasisActivity

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix Finset

/-! ## 1. One heavy admissible pair at a tie -/

/-- **A HEAVY ADMISSIBLE PAIR HAS A NEGATIVE COMPLETION OR A FULL WEAK FAN.** -/
theorem negativeCompletion_or_all_dominates_of_isTie_of_heavy_admissiblePair
    (D : WeightedDesign 6 3) (htie : IsTie D) (hheavy : AllHeavy D)
    {first second : Fin 6} (hne : first ≠ second)
    (hminor : 0 < pairGapMinor (D.atom first) (D.atom second)) :
    (∃ third : Fin 6, third ≠ first ∧ third ≠ second
      ∧ (subsetSum D {first, second, third} - 1).det < 0)
      ∨ ∀ third : Fin 6, third ≠ first → third ≠ second →
        Dominates D {first, second, third} := by
  classical
  by_cases hnegative : ∃ third : Fin 6, third ≠ first ∧ third ≠ second
      ∧ (subsetSum D {first, second, third} - 1).det < 0
  · exact Or.inl hnegative
  · right
    push Not at hnegative
    intro third hthirdFirst hthirdSecond
    have hnonposTriple := tripleGapDet_nonpos_of_isTie D htie hne
      (Ne.symm hthirdFirst) (Ne.symm hthirdSecond) (hheavy first) hminor
    have hnonpos : (subsetSum D {first, second, third} - 1).det ≤ 0 := by
      rw [subsetSum_gapDet_eq_tripleGapDet D first second third hne
        (Ne.symm hthirdFirst) (Ne.symm hthirdSecond)]
      exact hnonposTriple
    have hnonneg : 0 ≤ (subsetSum D {first, second, third} - 1).det :=
      hnegative third hthirdFirst hthirdSecond
    have hzero : (subsetSum D {first, second, third} - 1).det = 0 :=
      le_antisymm hnonpos hnonneg
    exact dominates_of_gapDet_eq_zero_of_pairGapMinor_pos D hne
      (Ne.symm hthirdFirst) (Ne.symm hthirdSecond) hminor (hheavy first) hzero

/-! ## 2. The forced quantitative pair at a primitive tie -/

/-- **A PRIMITIVE TIE HAS A `1/25` PAIR WITH A NEGATIVE COMPLETION OR FOUR
WEAK DOMINATORS.** -/
theorem exists_oneTwentyFivePair_negativeCompletion_or_fourFan
    (D : WeightedDesign 6 3) (htie : IsTie D) (hprimitive : IsPrimitiveDesign D) :
    ∃ excluded first second : Fin 6,
      excluded ≠ first ∧ excluded ≠ second ∧ first ≠ second
        ∧ (1 / 6 : ℝ) ≤ D.weight excluded
        ∧ (1 / 25 : ℝ) ≤ pairGapMinor (D.atom first) (D.atom second)
        ∧ ((∃ third : Fin 6, third ≠ first ∧ third ≠ second
              ∧ (subsetSum D {first, second, third} - 1).det < 0)
          ∨ ∀ third : Fin 6, third ≠ first → third ≠ second →
              Dominates D {first, second, third}) := by
  obtain ⟨excluded, first, second, hexFirst, hexSecond, hfirstSecond,
      hweight, hminorFloor⟩ :=
    exists_heavyLabel_complement_pairGapMinor_ge_oneTwentyFive D
  have hheavy : AllHeavy D :=
    allHeavy_of_isPrimitiveDesign_of_isTie_sixThree D hprimitive htie
  have hminor : 0 < pairGapMinor (D.atom first) (D.atom second) := by
    linarith
  exact ⟨excluded, first, second, hexFirst, hexSecond, hfirstSecond,
    hweight, hminorFloor,
    negativeCompletion_or_all_dominates_of_isTie_of_heavy_admissiblePair
      D htie hheavy hfirstSecond hminor⟩

/-- **THE MICROSTRUCTURE TRICHOTOMY.**  A negative completion is split by its
bracket into an independent enemy or a dependent circuit; otherwise the
quantitative pair carries all four weak dominators. -/
theorem exists_oneTwentyFivePair_enemy_or_circuit_or_fourFan
    (D : WeightedDesign 6 3) (htie : IsTie D) (hprimitive : IsPrimitiveDesign D) :
    ∃ excluded first second : Fin 6,
      excluded ≠ first ∧ excluded ≠ second ∧ first ≠ second
        ∧ (1 / 6 : ℝ) ≤ D.weight excluded
        ∧ (1 / 25 : ℝ) ≤ pairGapMinor (D.atom first) (D.atom second)
        ∧ ((∃ third : Fin 6, third ≠ first ∧ third ≠ second
              ∧ tripleBracket (D.atom first) (D.atom second) (D.atom third) ≠ 0
              ∧ (subsetSum D {first, second, third} - 1).det < 0)
          ∨ (∃ third : Fin 6, third ≠ first ∧ third ≠ second
              ∧ tripleBracket (D.atom first) (D.atom second) (D.atom third) = 0
              ∧ (subsetSum D {first, second, third} - 1).det < 0)
          ∨ ∀ third : Fin 6, third ≠ first → third ≠ second →
              Dominates D {first, second, third}) := by
  obtain ⟨excluded, first, second, hexFirst, hexSecond, hfirstSecond,
      hweight, hminor, hbranch⟩ :=
    exists_oneTwentyFivePair_negativeCompletion_or_fourFan D htie hprimitive
  refine ⟨excluded, first, second, hexFirst, hexSecond, hfirstSecond,
    hweight, hminor, ?_⟩
  rcases hbranch with ⟨third, hthirdFirst, hthirdSecond, hnegative⟩ | hfan
  · by_cases hbr : tripleBracket (D.atom first) (D.atom second) (D.atom third) = 0
    · exact Or.inr (Or.inl ⟨third, hthirdFirst, hthirdSecond, hbr, hnegative⟩)
    · exact Or.inl ⟨third, hthirdFirst, hthirdSecond, hbr, hnegative⟩
  · exact Or.inr (Or.inr hfan)

/-! ## 3. Exact nonprimitive four-fan control -/

private theorem uniformTieDesign_dominates_twoThreeZero :
    Dominates uniformTieDesign ({2, 3, 0} : Finset (Fin 6)) := by
  apply (dominates_parallelSplitDesign_iff uniformTieParentDesign uniformTieClassOf
    uniformTieWeight uniformTie_isParallelSplitting
      (C := ({2, 3, 0} : Finset (Fin 6))) (by decide)).mpr
  refine ⟨by decide, ?_⟩
  have heq : ({2, 3, 0} : Finset (Fin 6)).image uniformTieClassOf = {0, 1, 2} := by
    decide
  rw [heq]
  exact uniformTieParentDesign_dominates_zeroOneTwo

private theorem uniformTieDesign_dominates_twoThreeOne :
    Dominates uniformTieDesign ({2, 3, 1} : Finset (Fin 6)) := by
  apply (dominates_parallelSplitDesign_iff uniformTieParentDesign uniformTieClassOf
    uniformTieWeight uniformTie_isParallelSplitting
      (C := ({2, 3, 1} : Finset (Fin 6))) (by decide)).mpr
  refine ⟨by decide, ?_⟩
  have heq : ({2, 3, 1} : Finset (Fin 6)).image uniformTieClassOf = {0, 1, 2} := by
    decide
  rw [heq]
  exact uniformTieParentDesign_dominates_zeroOneTwo

private theorem uniformTieDesign_dominates_twoThreeFour :
    Dominates uniformTieDesign ({2, 3, 4} : Finset (Fin 6)) := by
  apply (dominates_parallelSplitDesign_iff uniformTieParentDesign uniformTieClassOf
    uniformTieWeight uniformTie_isParallelSplitting
      (C := ({2, 3, 4} : Finset (Fin 6))) (by decide)).mpr
  refine ⟨by decide, ?_⟩
  have heq : ({2, 3, 4} : Finset (Fin 6)).image uniformTieClassOf = {1, 2, 3} := by
    decide
  rw [heq]
  exact uniformTieParentDesign_dominates_oneTwoThree

private theorem uniformTieDesign_dominates_twoThreeFive :
    Dominates uniformTieDesign ({2, 3, 5} : Finset (Fin 6)) := by
  apply (dominates_parallelSplitDesign_iff uniformTieParentDesign uniformTieClassOf
    uniformTieWeight uniformTie_isParallelSplitting
      (C := ({2, 3, 5} : Finset (Fin 6))) (by decide)).mpr
  refine ⟨by decide, ?_⟩
  have heq : ({2, 3, 5} : Finset (Fin 6)).image uniformTieClassOf = {1, 2, 4} := by
    decide
  rw [heq]
  exact uniformTieParentDesign_dominates_oneTwoFour

/-- **THE UNIFORM TIE HAS AN EXACT FOUR-FAN THROUGH A POSITIVE PAIR.**

The pair `{2,3}` is positive and every one of its four genuine completions
dominates.  Since the design has the parallel pair `{0,1}`, this is the exact
control showing why the future four-fan kill must consume primitivity. -/
theorem uniformTieDesign_positivePair_twoThree_fourFan :
    0 < pairGapMinor (uniformTieDesign.atom 2) (uniformTieDesign.atom 3)
      ∧ ∀ third : Fin 6, third ≠ 2 → third ≠ 3 →
          Dominates uniformTieDesign {2, 3, third} := by
  have hpairNonneg : 0 ≤ pairGapMinor
      (uniformTieDesign.atom 2) (uniformTieDesign.atom 3) :=
    pairGapMinor_nonneg_of_dominates_triple uniformTieDesign 2 3 0
      (by decide) (by decide) (by decide) uniformTieDesign_dominates_twoThreeZero
  have hpairNe := uniformTieDesign_pairGapMinor_ne_zero 2 3
  refine ⟨lt_of_le_of_ne hpairNonneg (Ne.symm hpairNe), ?_⟩
  intro third hthirdTwo hthirdThree
  fin_cases third
  · exact uniformTieDesign_dominates_twoThreeZero
  · exact uniformTieDesign_dominates_twoThreeOne
  · exact absurd rfl hthirdTwo
  · exact absurd rfl hthirdThree
  · exact uniformTieDesign_dominates_twoThreeFour
  · exact uniformTieDesign_dominates_twoThreeFive

end Gtz
