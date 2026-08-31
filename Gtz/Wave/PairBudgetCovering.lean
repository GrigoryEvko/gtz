import Gtz.Wave.PairCoveringReduction
import Gtz.Wave.WeightedDetCapture
import Gtz.Wave.FourSetPsdLayer

/-!
# The pair budget decides the covering

A pair with a strictly positive minor and two heavy atoms dominates through a
completion exactly when that completion's gap determinant is nonnegative.  The
landed pair-row law sums those determinants against the outside weights and
names the total the pair budget.  So a nonnegative budget produces a dominating
completion, because a sum of weighted terms cannot be nonnegative with every
term negative.

Read the other way: an uncovered pair has a strictly negative budget, which is
an inequality between its minor, the two leverages and the two weights.
-/

namespace Gtz

open Matrix Finset

/-- **A NONNEGATIVE BUDGET COVERS THE PAIR.** -/
theorem exists_dominating_completion_of_pairBudget_nonneg (D : WeightedDesign 6 3)
    {left right : Fin 6} (hne : left ≠ right)
    (hleftHeavy : 1 < leverageOf (D.atom left))
    (hrightHeavy : 1 < leverageOf (D.atom right))
    (hminor : 0 < pairGapMinor (D.atom left) (D.atom right))
    (hbudget : 0 ≤ 2 * pairGapMinor (D.atom left) (D.atom right)
        * (D.weight left + D.weight right)
      - (leverageOf (D.atom left) - 1) * (1 - D.weight right)
      - (leverageOf (D.atom right) - 1) * (1 - D.weight left)) :
    ∃ third : Fin 6, third ≠ left ∧ third ≠ right
      ∧ Dominates D {left, right, third} := by
  classical
  have hrow := pairCompl_weight_mul_gapDet_eq_pairBudget D hne
  rw [← hrow] at hbudget
  -- some outside completion has a nonnegative gap determinant
  by_contra hnone
  push Not at hnone
  have hneg : ∀ third ∈ (insert left ({right} : Finset (Fin 6)))ᶜ,
      D.weight third * (subsetSum D (insert third (insert left {right})) - 1).det < 0 := by
    intro third hthird
    have hmem : third ∉ (insert left ({right} : Finset (Fin 6))) := Finset.mem_compl.mp hthird
    have hthirdLeft : third ≠ left := fun h => hmem (by rw [h]; exact Finset.mem_insert_self _ _)
    have hthirdRight : third ≠ right := fun h =>
      hmem (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hset : insert third (insert left ({right} : Finset (Fin 6)))
        = {left, right, third} := by
      ext label
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    have hdetNeg : (subsetSum D (insert third (insert left {right})) - 1).det < 0 := by
      rw [hset]
      by_contra hdet
      push Not at hdet
      refine hnone third hthirdLeft hthirdRight ?_
      exact dominates_of_pairGapMinor_pos_of_gapDet_nonneg D hne
        (by simp) (by simp) hleftHeavy hrightHeavy hminor hdet
    exact mul_neg_of_pos_of_neg (D.weight_pos third) hdetNeg
  have hnonempty : ((insert left ({right} : Finset (Fin 6)))ᶜ).Nonempty := by
    rw [← Finset.card_pos, Finset.card_compl, Finset.card_insert_of_notMem (by simp [hne]),
      Finset.card_singleton, Fintype.card_fin]
    omega
  have hsum : ∑ third ∈ (insert left ({right} : Finset (Fin 6)))ᶜ,
      D.weight third * (subsetSum D (insert third (insert left {right})) - 1).det < 0 := by
    calc ∑ third ∈ (insert left ({right} : Finset (Fin 6)))ᶜ,
          D.weight third * (subsetSum D (insert third (insert left {right})) - 1).det
        < ∑ _third ∈ (insert left ({right} : Finset (Fin 6)))ᶜ, (0 : ℝ) :=
          Finset.sum_lt_sum_of_nonempty hnonempty hneg
      _ = 0 := Finset.sum_const_zero
  linarith

/-- **AN UNCOVERED PAIR HAS A STRICTLY NEGATIVE BUDGET.**  The contrapositive,
written as the inequality it is. -/
theorem pairBudget_neg_of_no_dominating_completion (D : WeightedDesign 6 3)
    {left right : Fin 6} (hne : left ≠ right)
    (hleftHeavy : 1 < leverageOf (D.atom left))
    (hrightHeavy : 1 < leverageOf (D.atom right))
    (hminor : 0 < pairGapMinor (D.atom left) (D.atom right))
    (huncovered : ∀ third : Fin 6, third ≠ left → third ≠ right →
      ¬ Dominates D {left, right, third}) :
    2 * pairGapMinor (D.atom left) (D.atom right)
        * (D.weight left + D.weight right)
      < (leverageOf (D.atom left) - 1) * (1 - D.weight right)
        + (leverageOf (D.atom right) - 1) * (1 - D.weight left) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨third, hleft, hright, hdom⟩ :=
    exists_dominating_completion_of_pairBudget_nonneg D hne hleftHeavy hrightHeavy
      hminor (by linarith)
  exact huncovered third hleft hright hdom

/-- **THE COVERING FROM A NONNEGATIVE BUDGET EVERYWHERE.**  If every pair of a
design has heavy atoms, a strictly positive minor and a nonnegative budget, the
design covers all of its pairs by weak dominators. -/
theorem pairCoveredByDominators_of_budgets (D : WeightedDesign 6 3)
    (hheavy : ∀ label : Fin 6, 1 < leverageOf (D.atom label))
    (hminor : ∀ first second : Fin 6, first ≠ second →
      0 < pairGapMinor (D.atom first) (D.atom second))
    (hbudget : ∀ first second : Fin 6, first ≠ second →
      0 ≤ 2 * pairGapMinor (D.atom first) (D.atom second)
          * (D.weight first + D.weight second)
        - (leverageOf (D.atom first) - 1) * (1 - D.weight second)
        - (leverageOf (D.atom second) - 1) * (1 - D.weight first)) :
    PairCoveredByDominators D := by
  intro first second hne
  exact exists_dominating_completion_of_pairBudget_nonneg D hne (hheavy first)
    (hheavy second) (hminor first second hne) (hbudget first second hne)

end Gtz
