/-
Copyright (c) 2026 Grigory Evko. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Gtz.Wave.HChartSynthesis
import Gtz.Wave.KernelChartLaws

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000

/-!
# The three smallest co-readings of a tie

`Gtz.one_le_sum_totalGapReading_triple_of_isTie` quantifies over EVERY triple of
labels, so the three smallest co-readings are one instance of it.  The selection
machinery is in a different import subtree, and this module is the one place that
imports both.

`Gtz.exists_isLowerFor` supplies a set of any requested cardinality that no outside
label undercuts.  At cardinality three that set is the triple of least co-readings,
and the tie floors its total at one.  The Frobenius companion floors the same
triple's squared co-pairings.

The two floors are the per-block inputs a second moment clause would sum over the
twenty triples.  Neither needs the selection to be least, and that is the point:
the least selection is where the floor is hardest to meet.
-/

namespace Gtz

open Finset

/-- **THE THREE SMALLEST CO-READINGS OF A TIE TOTAL AT LEAST ONE.**

The selection is least for the co-reading, so no outside label reads smaller than
any selected one.  The tie floors its total at one all the same. -/
theorem exists_lowestReading_triple_one_le_sum_of_isTie (D : WeightedDesign 6 3)
    (htie : IsTie D) :
    ∃ triple : Finset (Fin 6), triple.card = 3
      ∧ IsLowerFor (totalGapReading D) triple
      ∧ 1 ≤ ∑ label ∈ triple, totalGapReading D label := by
  obtain ⟨triple, hcard, hlower⟩ := exists_isLowerFor (totalGapReading D) 3 (by norm_num)
  exact ⟨triple, hcard, hlower,
    one_le_sum_totalGapReading_triple_of_isTie D htie triple hcard⟩

/-- **THE SAME TRIPLE FLOORS ITS SQUARED CO-PAIRINGS.**  The Frobenius companion,
read at the least-reading selection. -/
theorem exists_lowestReading_triple_one_le_sum_sq_coPairing_of_isTie (D : WeightedDesign 6 3)
    (htie : IsTie D) :
    ∃ triple : Finset (Fin 6), triple.card = 3
      ∧ IsLowerFor (totalGapReading D) triple
      ∧ 1 ≤ ∑ leftLabel ∈ triple, ∑ rightLabel ∈ triple,
          coPairing D leftLabel rightLabel ^ 2 := by
  obtain ⟨triple, hcard, hlower⟩ := exists_isLowerFor (totalGapReading D) 3 (by norm_num)
  exact ⟨triple, hcard, hlower,
    one_le_sum_sq_coPairing_triple_of_isTie D htie triple hcard⟩

/-- **BOTH FLOORS AT ONE LEAST SELECTION.**  One triple carries the reading floor
and the Frobenius floor together. -/
theorem exists_lowestReading_triple_both_floors_of_isTie (D : WeightedDesign 6 3)
    (htie : IsTie D) :
    ∃ triple : Finset (Fin 6), triple.card = 3
      ∧ IsLowerFor (totalGapReading D) triple
      ∧ 1 ≤ ∑ label ∈ triple, totalGapReading D label
      ∧ 1 ≤ ∑ leftLabel ∈ triple, ∑ rightLabel ∈ triple,
          coPairing D leftLabel rightLabel ^ 2 := by
  obtain ⟨triple, hcard, hlower⟩ := exists_isLowerFor (totalGapReading D) 3 (by norm_num)
  exact ⟨triple, hcard, hlower,
    one_le_sum_totalGapReading_triple_of_isTie D htie triple hcard,
    one_le_sum_sq_coPairing_triple_of_isTie D htie triple hcard⟩

end Gtz
