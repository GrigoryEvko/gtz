/-
# Positive-pair circuits and the K4 incidence skeleton

The quantitative atlas selected one positive pair.  This module removes that
selection: every positive pair of a primitive tie has either an independent
negative completion or one unique dependent negative completion, with all
three other completions weakly dominating.

Applied to a positive triangle, the three circuit completions have only two
incidence patterns.  Either the triangle itself is the dependent negative
circuit, or the triangle is an independent weak dominator and the three
circuit completions are distinct and exhaust the complementary three labels.
The latter is the exact `K4` incidence skeleton seen at the common collapse.
-/
import Gtz.Wave.QuantitativePairTieDichotomy
import Gtz.Wave.ComplementAdmissiblePair
import Gtz.Wave.UniqueCircuitThreeFanBudget
import Gtz.Design.StarSignRigidity
import Gtz.Design.ChartlessKill
import Gtz.Wave.FourBlockPartialShellBalance

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3200000

namespace Gtz

open Matrix Finset

/-- **EVERY POSITIVE PAIR HAS AN ENEMY OR ONE UNIQUE CIRCUIT THREE-FAN.** -/
theorem enemy_or_uniqueCircuit_threeFan_of_positivePair
    (D : WeightedDesign 6 3) (htie : IsTie D)
    (hprimitive : IsPrimitiveDesign D)
    {first second : Fin 6} (hfirstSecond : first ≠ second)
    (hminor : 0 < pairGapMinor (D.atom first) (D.atom second)) :
    (∃ enemy : Fin 6, enemy ≠ first ∧ enemy ≠ second
        ∧ tripleBracket (D.atom first) (D.atom second) (D.atom enemy) ≠ 0
        ∧ (subsetSum D {first, second, enemy} - 1).det < 0)
      ∨ ∃ circuit : Fin 6, circuit ≠ first ∧ circuit ≠ second
        ∧ tripleBracket (D.atom first) (D.atom second) (D.atom circuit) = 0
        ∧ (subsetSum D {first, second, circuit} - 1).det < 0
        ∧ ∀ other : Fin 6, other ≠ first → other ≠ second → other ≠ circuit →
          tripleBracket (D.atom first) (D.atom second) (D.atom other) ≠ 0
            ∧ Dominates D {first, second, other} := by
  have hheavy : AllHeavy D :=
    allHeavy_of_isPrimitiveDesign_of_isTie_sixThree D hprimitive htie
  have hnegative : ∃ third : Fin 6, third ≠ first ∧ third ≠ second
      ∧ (subsetSum D {first, second, third} - 1).det < 0 := by
    rcases negativeCompletion_or_all_dominates_of_isTie_of_heavy_admissiblePair
      D htie hheavy hfirstSecond hminor with hnegative | hfan
    · exact hnegative
    · exact False.elim
        (not_fourFan_of_primitiveTie_positivePair D htie hprimitive
          hfirstSecond hminor hfan)
  by_cases henemy : ∃ enemy : Fin 6, enemy ≠ first ∧ enemy ≠ second
      ∧ tripleBracket (D.atom first) (D.atom second) (D.atom enemy) ≠ 0
      ∧ (subsetSum D {first, second, enemy} - 1).det < 0
  · exact Or.inl henemy
  · right
    obtain ⟨circuit, hcircuitFirst, hcircuitSecond, hcircuitNegative⟩ := hnegative
    have hcircuitBracket :
        tripleBracket (D.atom first) (D.atom second) (D.atom circuit) = 0 := by
      by_contra hbracket
      exact henemy ⟨circuit, hcircuitFirst, hcircuitSecond,
        hbracket, hcircuitNegative⟩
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

/-- For two disjoint pairs, the two circuit completions cannot both be
endpoints of the opposite pair.  Otherwise the two circuits share another
pair and force two distinct labels to be the same completion. -/
theorem not_both_matchingCircuits_cross
    (D : WeightedDesign 6 3) (htie : IsTie D)
    (hprimitive : IsPrimitiveDesign D)
    {a b c d circuitAB circuitCD : Fin 6}
    (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d)
    (hbrAB : tripleBracket (D.atom a) (D.atom b) (D.atom circuitAB) = 0)
    (hbrCD : tripleBracket (D.atom c) (D.atom d) (D.atom circuitCD) = 0) :
    ¬ ((circuitAB = c ∨ circuitAB = d) ∧
      (circuitCD = a ∨ circuitCD = b)) := by
  rintro ⟨hAB, hCD⟩
  rcases hAB with hABc | hABd
  · rcases hCD with hCDa | hCDb
    · rw [hABc] at hbrAB
      rw [hCDa] at hbrCD
      have hACB : tripleBracket (D.atom a) (D.atom c) (D.atom b) = 0 := by
        rw [← neg_eq_zero, ← tripleBracket_swapRight]
        exact hbrAB
      have hACD : tripleBracket (D.atom a) (D.atom c) (D.atom d) = 0 := by
        have hcycle : tripleBracket (D.atom c) (D.atom d) (D.atom a)
            = tripleBracket (D.atom a) (D.atom c) (D.atom d) := by
          simp only [tripleBracket_eq]
          ring
        rwa [hcycle] at hbrCD
      have heq := eq_of_two_circuitCompletions_of_primitiveTie D htie hprimitive
        hac (Ne.symm hab) hbc (Ne.symm had) (Ne.symm hcd) hACB hACD
      exact hbd heq
    · rw [hABc] at hbrAB
      rw [hCDb] at hbrCD
      have hBCA : tripleBracket (D.atom b) (D.atom c) (D.atom a) = 0 := by
        have hcycle : tripleBracket (D.atom b) (D.atom c) (D.atom a)
            = tripleBracket (D.atom a) (D.atom b) (D.atom c) := by
          simp only [tripleBracket_eq]
          ring
        rw [hcycle]
        exact hbrAB
      have hBCD : tripleBracket (D.atom b) (D.atom c) (D.atom d) = 0 := by
        have hcycle : tripleBracket (D.atom c) (D.atom d) (D.atom b)
            = tripleBracket (D.atom b) (D.atom c) (D.atom d) := by
          simp only [tripleBracket_eq]
          ring
        rwa [hcycle] at hbrCD
      have heq := eq_of_two_circuitCompletions_of_primitiveTie D htie hprimitive
        hbc hab hac (Ne.symm hbd) (Ne.symm hcd) hBCA hBCD
      exact had heq
  · rcases hCD with hCDa | hCDb
    · rw [hABd] at hbrAB
      rw [hCDa] at hbrCD
      have hADB : tripleBracket (D.atom a) (D.atom d) (D.atom b) = 0 := by
        rw [← neg_eq_zero, ← tripleBracket_swapRight]
        exact hbrAB
      have hADC : tripleBracket (D.atom a) (D.atom d) (D.atom c) = 0 := by
        have hcycle : tripleBracket (D.atom c) (D.atom d) (D.atom a)
            = -tripleBracket (D.atom a) (D.atom d) (D.atom c) := by
          simp only [tripleBracket_eq]
          ring
        rw [hcycle] at hbrCD
        linarith
      have heq := eq_of_two_circuitCompletions_of_primitiveTie D htie hprimitive
        had (Ne.symm hab) hbd (Ne.symm hac) hcd hADB hADC
      exact hbc heq
    · rw [hABd] at hbrAB
      rw [hCDb] at hbrCD
      have hBDA : tripleBracket (D.atom b) (D.atom d) (D.atom a) = 0 := by
        have hcycle : tripleBracket (D.atom a) (D.atom b) (D.atom d)
            = tripleBracket (D.atom b) (D.atom d) (D.atom a) := by
          simp only [tripleBracket_eq]
          ring
        rw [← hcycle]
        exact hbrAB
      have hBDC : tripleBracket (D.atom b) (D.atom d) (D.atom c) = 0 := by
        have hperm : tripleBracket (D.atom c) (D.atom d) (D.atom b)
            = -tripleBracket (D.atom b) (D.atom d) (D.atom c) := by
          simp only [tripleBracket_eq]
          ring
        rw [hperm] at hbrCD
        linarith
      have heq := eq_of_two_circuitCompletions_of_primitiveTie D htie hprimitive
        hbd hab had (Ne.symm hbc) hcd hBDA hBDC
      exact hac heq

/-- The opposite extreme is impossible too: if neither circuit crosses, all
four endpoint triples dominate and form the forbidden primitive total
four-block. -/
theorem matchingCircuits_at_least_one_cross
    (D : WeightedDesign 6 3) (htie : IsTie D)
    (hprimitive : IsPrimitiveDesign D)
    {a b c d circuitAB circuitCD : Fin 6}
    (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d)
    (hminorAB : 0 < pairGapMinor (D.atom a) (D.atom b))
    (hfanAB : ∀ other : Fin 6, other ≠ a → other ≠ b → other ≠ circuitAB →
      tripleBracket (D.atom a) (D.atom b) (D.atom other) ≠ 0
        ∧ Dominates D {a, b, other})
    (hfanCD : ∀ other : Fin 6, other ≠ c → other ≠ d → other ≠ circuitCD →
      tripleBracket (D.atom c) (D.atom d) (D.atom other) ≠ 0
        ∧ Dominates D {c, d, other}) :
    (circuitAB = c ∨ circuitAB = d) ∨
      (circuitCD = a ∨ circuitCD = b) := by
  by_contra hnone
  push Not at hnone
  have hABc : circuitAB ≠ c := hnone.1.1
  have hABd : circuitAB ≠ d := hnone.1.2
  have hCDa : circuitCD ≠ a := hnone.2.1
  have hCDb : circuitCD ≠ b := hnone.2.2
  have hdomABC := (hfanAB c (Ne.symm hac) (Ne.symm hbc) (Ne.symm hABc)).2
  have hdomABD := (hfanAB d (Ne.symm had) (Ne.symm hbd) (Ne.symm hABd)).2
  have hdomACD := (hfanCD a hac had (Ne.symm hCDa)).2
  have hdomBCD := (hfanCD b hbc hbd (Ne.symm hCDb)).2
  let block : Finset (Fin 6) := {a, b, c, d}
  have hcard : block.card = 4 := by
    dsimp only [block]
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd]),
      Finset.card_insert_of_notMem (by simp [hcd]), Finset.card_singleton]
  have hgap : (subsetSum D block - 1).PosDef := by
    dsimp only [block]
    exact posDef_fourSetGap_of_primitive_fourFanPair
      D htie hprimitive hab hac hbc had hbd hcd hminorAB hdomABC hdomABD
  have heraseA : block.erase a = {b, c, d} := by
    ext label
    simp only [block, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    aesop
  have heraseB : block.erase b = {a, c, d} := by
    ext label
    simp only [block, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    aesop
  have heraseC : block.erase c = {a, b, d} := by
    ext label
    simp only [block, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    aesop
  have heraseD : block.erase d = {a, b, c} := by
    ext label
    simp only [block, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    aesop
  have hall : ∀ label ∈ block, Dominates D (block.erase label) := by
    intro label hlabel
    simp only [block, Finset.mem_insert, Finset.mem_singleton] at hlabel
    rcases hlabel with rfl | rfl | rfl | rfl
    · rw [heraseA]
      have hset : ({b, c, d} : Finset (Fin 6)) = {c, d, b} := by
        ext item
        simp only [Finset.mem_insert, Finset.mem_singleton]
        aesop
      rw [hset]
      exact hdomBCD
    · rw [heraseB]
      have hset : ({a, c, d} : Finset (Fin 6)) = {c, d, a} := by
        ext item
        simp only [Finset.mem_insert, Finset.mem_singleton]
        aesop
      rw [hset]
      exact hdomACD
    · rw [heraseC]
      exact hdomABD
    · rw [heraseD]
      exact hdomABC
  have hcomplCard : blockᶜ.card = 2 := by
    rw [Finset.card_compl, hcard, Fintype.card_fin]
  obtain ⟨outsideFirst, outsideSecond, houtsideNe, hcompl⟩ :=
    Finset.card_eq_two.mp hcomplCard
  exact false_of_primitiveTie_fourBlock D htie hprimitive block hcard hgap hall
    hcompl houtsideNe

/-- **EXACTLY ONE MATCHING CIRCUIT CROSSES.** -/
theorem matchingCircuits_exactly_one_cross
    (D : WeightedDesign 6 3) (htie : IsTie D)
    (hprimitive : IsPrimitiveDesign D)
    {a b c d circuitAB circuitCD : Fin 6}
    (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d)
    (hminorAB : 0 < pairGapMinor (D.atom a) (D.atom b))
    (hbrAB : tripleBracket (D.atom a) (D.atom b) (D.atom circuitAB) = 0)
    (hbrCD : tripleBracket (D.atom c) (D.atom d) (D.atom circuitCD) = 0)
    (hfanAB : ∀ other : Fin 6, other ≠ a → other ≠ b → other ≠ circuitAB →
      tripleBracket (D.atom a) (D.atom b) (D.atom other) ≠ 0
        ∧ Dominates D {a, b, other})
    (hfanCD : ∀ other : Fin 6, other ≠ c → other ≠ d → other ≠ circuitCD →
      tripleBracket (D.atom c) (D.atom d) (D.atom other) ≠ 0
        ∧ Dominates D {c, d, other}) :
    ((circuitAB = c ∨ circuitAB = d) ∧
        ¬ (circuitCD = a ∨ circuitCD = b))
      ∨ (¬ (circuitAB = c ∨ circuitAB = d) ∧
        (circuitCD = a ∨ circuitCD = b)) := by
  have hatLeast := matchingCircuits_at_least_one_cross D htie hprimitive
    hab hcd hac had hbc hbd hminorAB hfanAB hfanCD
  have hnotBoth := not_both_matchingCircuits_cross D htie hprimitive
    hab hcd hac had hbc hbd hbrAB hbrCD
  rcases hatLeast with hAB | hCD
  · exact Or.inl ⟨hAB, fun h => hnotBoth ⟨hAB, h⟩⟩
  · exact Or.inr ⟨fun h => hnotBoth ⟨h, hCD⟩, hCD⟩

/-- **TWO DISJOINT POSITIVE EDGES GIVE AN ENEMY OR TWO CIRCUIT FANS.** -/
theorem positivePairMatching_enemy_or_two_uniqueCircuitFans
    (D : WeightedDesign 6 3) (htie : IsTie D)
    (hprimitive : IsPrimitiveDesign D)
    {a b c d : Fin 6}
    (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d)
    (hminorAB : 0 < pairGapMinor (D.atom a) (D.atom b))
    (hminorCD : 0 < pairGapMinor (D.atom c) (D.atom d)) :
    (∃ first second enemy : Fin 6, first ≠ second
        ∧ 0 < pairGapMinor (D.atom first) (D.atom second)
        ∧ enemy ≠ first ∧ enemy ≠ second
        ∧ tripleBracket (D.atom first) (D.atom second) (D.atom enemy) ≠ 0
        ∧ (subsetSum D {first, second, enemy} - 1).det < 0)
      ∨ ∃ circuitAB circuitCD : Fin 6,
        circuitAB ≠ a ∧ circuitAB ≠ b
          ∧ tripleBracket (D.atom a) (D.atom b) (D.atom circuitAB) = 0
          ∧ (subsetSum D {a, b, circuitAB} - 1).det < 0
          ∧ (∀ other : Fin 6, other ≠ a → other ≠ b → other ≠ circuitAB →
              tripleBracket (D.atom a) (D.atom b) (D.atom other) ≠ 0
                ∧ Dominates D {a, b, other})
          ∧ circuitCD ≠ c ∧ circuitCD ≠ d
          ∧ tripleBracket (D.atom c) (D.atom d) (D.atom circuitCD) = 0
          ∧ (subsetSum D {c, d, circuitCD} - 1).det < 0
          ∧ (∀ other : Fin 6, other ≠ c → other ≠ d → other ≠ circuitCD →
              tripleBracket (D.atom c) (D.atom d) (D.atom other) ≠ 0
                ∧ Dominates D {c, d, other})
          ∧ (((circuitAB = c ∨ circuitAB = d) ∧
                ¬ (circuitCD = a ∨ circuitCD = b))
            ∨ (¬ (circuitAB = c ∨ circuitAB = d) ∧
                (circuitCD = a ∨ circuitCD = b))) := by
  rcases enemy_or_uniqueCircuit_threeFan_of_positivePair
    D htie hprimitive hab hminorAB with henemy | hfanAB
  · exact Or.inl ⟨a, b, henemy.choose, hab, hminorAB,
      henemy.choose_spec.1, henemy.choose_spec.2.1,
      henemy.choose_spec.2.2.1, henemy.choose_spec.2.2.2⟩
  rcases enemy_or_uniqueCircuit_threeFan_of_positivePair
    D htie hprimitive hcd hminorCD with henemy | hfanCD
  · exact Or.inl ⟨c, d, henemy.choose, hcd, hminorCD,
      henemy.choose_spec.1, henemy.choose_spec.2.1,
      henemy.choose_spec.2.2.1, henemy.choose_spec.2.2.2⟩
  obtain ⟨circuitAB, hABa, hABb, hbrAB, hnegAB, hAB⟩ := hfanAB
  obtain ⟨circuitCD, hCDc, hCDd, hbrCD, hnegCD, hCD⟩ := hfanCD
  exact Or.inr ⟨circuitAB, circuitCD, hABa, hABb, hbrAB, hnegAB, hAB,
    hCDc, hCDd, hbrCD, hnegCD, hCD,
    matchingCircuits_exactly_one_cross D htie hprimitive hab hcd hac had hbc hbd
      hminorAB hbrAB hbrCD hAB hCD⟩

/-- **THE GLOBAL POSITIVE-GRAPH CIRCUIT ATLAS.**  Every primitive tie has an
independent enemy, a positive triangle, or two disjoint positive edges with
two unique circuit fans whose circuits cannot both point across the matching. -/
theorem primitiveTie_enemy_or_twoCircuitFans_or_positiveTriangle
    (D : WeightedDesign 6 3) (htie : IsTie D)
    (hprimitive : IsPrimitiveDesign D) :
    (∃ first second enemy : Fin 6, first ≠ second
        ∧ 0 < pairGapMinor (D.atom first) (D.atom second)
        ∧ enemy ≠ first ∧ enemy ≠ second
        ∧ tripleBracket (D.atom first) (D.atom second) (D.atom enemy) ≠ 0
        ∧ (subsetSum D {first, second, enemy} - 1).det < 0)
      ∨ (∃ a b c d circuitAB circuitCD : Fin 6,
        a ≠ b ∧ c ≠ d ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d
          ∧ 0 < pairGapMinor (D.atom a) (D.atom b)
          ∧ 0 < pairGapMinor (D.atom c) (D.atom d)
          ∧ circuitAB ≠ a ∧ circuitAB ≠ b
          ∧ tripleBracket (D.atom a) (D.atom b) (D.atom circuitAB) = 0
          ∧ (subsetSum D {a, b, circuitAB} - 1).det < 0
          ∧ (∀ other : Fin 6, other ≠ a → other ≠ b → other ≠ circuitAB →
              tripleBracket (D.atom a) (D.atom b) (D.atom other) ≠ 0
                ∧ Dominates D {a, b, other})
          ∧ circuitCD ≠ c ∧ circuitCD ≠ d
          ∧ tripleBracket (D.atom c) (D.atom d) (D.atom circuitCD) = 0
          ∧ (subsetSum D {c, d, circuitCD} - 1).det < 0
          ∧ (∀ other : Fin 6, other ≠ c → other ≠ d → other ≠ circuitCD →
              tripleBracket (D.atom c) (D.atom d) (D.atom other) ≠ 0
                ∧ Dominates D {c, d, other})
          ∧ (((circuitAB = c ∨ circuitAB = d) ∧
                ¬ (circuitCD = a ∨ circuitCD = b))
            ∨ (¬ (circuitAB = c ∨ circuitAB = d) ∧
                (circuitCD = a ∨ circuitCD = b))))
      ∨ ∃ a b c : Fin 6, a ≠ b ∧ a ≠ c ∧ b ≠ c
        ∧ 0 < pairGapMinor (D.atom a) (D.atom b)
        ∧ 0 < pairGapMinor (D.atom a) (D.atom c)
        ∧ 0 < pairGapMinor (D.atom b) (D.atom c) := by
  rcases exists_pairGapMinorPositive_matching_or_triangle D with hmatching | htriangle
  · obtain ⟨a, b, c, d, hab, hcd, hac, had, hbc, hbd,
      hminorAB, hminorCD⟩ := hmatching
    rcases positivePairMatching_enemy_or_two_uniqueCircuitFans
      D htie hprimitive hab hcd hac had hbc hbd hminorAB hminorCD with
        henemy | hfans
    · exact Or.inl henemy
    · obtain ⟨circuitAB, circuitCD, hABa, hABb, hbrAB, hnegAB, hfanAB,
        hCDc, hCDd, hbrCD, hnegCD, hfanCD, hcross⟩ := hfans
      exact Or.inr (Or.inl ⟨a, b, c, d, circuitAB, circuitCD,
        hab, hcd, hac, had, hbc, hbd, hminorAB, hminorCD,
        hABa, hABb, hbrAB, hnegAB, hfanAB,
        hCDc, hCDd, hbrCD, hnegCD, hfanCD, hcross⟩)
  · exact Or.inr (Or.inr htriangle)

/-- Two dependent completions attached to two sides of an independent
triangle cannot coincide: otherwise four atoms lie in one plane. -/
theorem circuitCompletions_ne_of_shared_of_primitiveTie
    (D : WeightedDesign 6 3) (htie : IsTie D)
    (hprimitive : IsPrimitiveDesign D)
    {shared left right completionLeft completionRight : Fin 6}
    (hsharedLeft : shared ≠ left) (hsharedRight : shared ≠ right)
    (hleftRight : left ≠ right)
    (hcompletionLeftShared : completionLeft ≠ shared)
    (hcompletionLeftLeft : completionLeft ≠ left)
    (hcompletionRightShared : completionRight ≠ shared)
    (hcompletionRightRight : completionRight ≠ right)
    (hbase : tripleBracket (D.atom shared) (D.atom left) (D.atom right) ≠ 0)
    (hleftCircuit :
      tripleBracket (D.atom shared) (D.atom left) (D.atom completionLeft) = 0)
    (hrightCircuit :
      tripleBracket (D.atom shared) (D.atom right) (D.atom completionRight) = 0) :
    completionLeft ≠ completionRight := by
  intro heq
  subst completionRight
  have hcompletionRightLeft : completionLeft ≠ right := by
    intro hright
    rw [hright] at hleftCircuit
    exact hbase hleftCircuit
  let normalVec := bracketNormal (D.atom shared) (D.atom completionLeft)
  have hnormalNe : normalVec ≠ 0 :=
    bracketNormal_atom_ne_zero_of_isPrimitiveDesign (by norm_num) D hprimitive
      shared completionLeft (Ne.symm hcompletionLeftShared)
  have hleftPerm :
      tripleBracket (D.atom shared) (D.atom completionLeft) (D.atom left) = 0 := by
    rw [tripleBracket_swapRight] at hleftCircuit
    linarith
  have hrightPerm :
      tripleBracket (D.atom shared) (D.atom completionLeft) (D.atom right) = 0 := by
    rw [tripleBracket_swapRight] at hrightCircuit
    linarith
  have hcoplanar :
      ∀ label ∈ ({shared, left, right, completionLeft} : Finset (Fin 6)),
        D.atom label ⬝ᵥ normalVec = 0 := by
    intro label hlabel
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlabel
    rcases hlabel with rfl | rfl | rfl | rfl
    · rw [dotProduct_comm]
      exact bracketNormal_dotProduct_left _ _
    · rw [dotProduct_comm, ← tripleBracket_eq_bracketNormal_dotProduct]
      exact hleftPerm
    · rw [dotProduct_comm, ← tripleBracket_eq_bracketNormal_dotProduct]
      exact hrightPerm
    · rw [dotProduct_comm]
      exact bracketNormal_dotProduct_right _ _
  have hcard :
      ({shared, left, right, completionLeft} : Finset (Fin 6)).card = 4 := by
    rw [Finset.card_insert_of_notMem
          (by simp [hsharedLeft, hsharedRight, Ne.symm hcompletionLeftShared]),
      Finset.card_insert_of_notMem
          (by simp [hleftRight, Ne.symm hcompletionLeftLeft]),
      Finset.card_insert_of_notMem (by simp [Ne.symm hcompletionRightLeft]),
      Finset.card_singleton]
  have hbound := card_coplanar_le_three_of_isPrimitiveDesign_of_isTie
    D hprimitive htie ({shared, left, right, completionLeft} : Finset (Fin 6))
      hnormalNe hcoplanar
  omega

/-- If three erase-one triples of a four-block dominate but the four-block is
not positive definite, the fourth atom is orthogonal to the first two. -/
theorem outside_orthogonal_pair_of_threeDominators_of_fourBlock_not_posDef
    (D : WeightedDesign 6 3)
    {a b c outside : Fin 6}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (houtsideA : outside ≠ a) (houtsideB : outside ≠ b)
    (houtsideC : outside ≠ c)
    (hdomAB : Dominates D {a, b, outside})
    (hdomAC : Dominates D {a, c, outside})
    (hdomBC : Dominates D {b, c, outside})
    (hnot : ¬ (subsetSum D {a, b, c, outside} - 1).PosDef) :
    D.atom outside ⬝ᵥ D.atom a = 0
      ∧ D.atom outside ⬝ᵥ D.atom b = 0
      ∧ leverageOf (D.atom outside) = 1 := by
  let block := subsetSum D {a, b, c, outside} - 1
  have hblockPsd : block.PosSemidef := by
    dsimp only [block]
    exact hdomAB.mono (by
      intro label hlabel
      simp only [Finset.mem_insert, Finset.mem_singleton] at hlabel ⊢
      aesop)
  have hblockSymm : blockᵀ = block := hblockPsd.1
  obtain ⟨probe, hprobeNe, hprobeKernel⟩ :=
    exists_kernelVec_of_posSemidef_not_posDef hblockSymm hblockPsd hnot
  have hsumFull := subsetSum_four D hab hac (Ne.symm houtsideA) hbc
    (Ne.symm houtsideB) (Ne.symm houtsideC)
  have hsumBCD := subsetSum_triple_of_ne D hbc (Ne.symm houtsideB)
    (Ne.symm houtsideC)
  have hsumACD := subsetSum_triple_of_ne D hac (Ne.symm houtsideA)
    (Ne.symm houtsideC)
  have hsumABD := subsetSum_triple_of_ne D hab (Ne.symm houtsideA)
    (Ne.symm houtsideB)
  have hshapeA : block
      = (subsetSum D {b, c, outside} - 1) + atomMatrix (D.atom a) := by
    dsimp only [block]
    rw [hsumFull, hsumBCD]
    abel
  have hshapeB : block
      = (subsetSum D {a, c, outside} - 1) + atomMatrix (D.atom b) := by
    dsimp only [block]
    rw [hsumFull, hsumACD]
    abel
  have hshapeC : block
      = (subsetSum D {a, b, outside} - 1) + atomMatrix (D.atom c) := by
    dsimp only [block]
    rw [hsumFull, hsumABD]
    abel
  have hquadZero : probe ⬝ᵥ (block *ᵥ probe) = 0 := by
    rw [hprobeKernel]
    exact dotProduct_zero _
  have hquadA : 0 ≤ probe ⬝ᵥ
      ((subsetSum D {b, c, outside} - 1) *ᵥ probe) := by
    have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hdomBC).2 probe
    rwa [star_trivial] at h
  have hquadB : 0 ≤ probe ⬝ᵥ
      ((subsetSum D {a, c, outside} - 1) *ᵥ probe) := by
    have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hdomAC).2 probe
    rwa [star_trivial] at h
  have hquadC : 0 ≤ probe ⬝ᵥ
      ((subsetSum D {a, b, outside} - 1) *ᵥ probe) := by
    have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hdomAB).2 probe
    rwa [star_trivial] at h
  have hblindA : D.atom a ⬝ᵥ probe = 0 := by
    have hzero := hquadZero
    rw [hshapeA, Matrix.add_mulVec, dotProduct_add,
      dotProduct_atomMatrix_mulVec_eq_sq] at hzero
    nlinarith
  have hblindB : D.atom b ⬝ᵥ probe = 0 := by
    have hzero := hquadZero
    rw [hshapeB, Matrix.add_mulVec, dotProduct_add,
      dotProduct_atomMatrix_mulVec_eq_sq] at hzero
    nlinarith
  have hblindC : D.atom c ⬝ᵥ probe = 0 := by
    have hzero := hquadZero
    rw [hshapeC, Matrix.add_mulVec, dotProduct_add,
      dotProduct_atomMatrix_mulVec_eq_sq] at hzero
    nlinarith
  have hshapeFull : block = atomMatrix (D.atom a) + atomMatrix (D.atom b)
      + atomMatrix (D.atom c) + atomMatrix (D.atom outside) - 1 := by
    dsimp only [block]
    rw [hsumFull]
  have hrelation : probe
      = (D.atom outside ⬝ᵥ probe) • D.atom outside := by
    have hkernel := hprobeKernel
    rw [hshapeFull, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.add_mulVec,
      Matrix.add_mulVec, atomMatrix_mulVec_eq_dotProduct_smul,
      atomMatrix_mulVec_eq_dotProduct_smul,
      atomMatrix_mulVec_eq_dotProduct_smul,
      atomMatrix_mulVec_eq_dotProduct_smul,
      hblindA, hblindB, hblindC, zero_smul, zero_smul, zero_smul,
      zero_add, Matrix.one_mulVec] at hkernel
    simpa only [zero_add] using (sub_eq_zero.mp hkernel).symm
  have hreadingNe : D.atom outside ⬝ᵥ probe ≠ 0 := by
    intro hzero
    rw [hrelation, hzero, zero_smul] at hprobeNe
    exact hprobeNe rfl
  have haOutside : D.atom a ⬝ᵥ D.atom outside = 0 := by
    have hzero := hblindA
    rw [hrelation, dotProduct_smul, smul_eq_mul] at hzero
    exact (mul_eq_zero.mp hzero).resolve_left hreadingNe
  have hbOutside : D.atom b ⬝ᵥ D.atom outside = 0 := by
    have hzero := hblindB
    rw [hrelation, dotProduct_smul, smul_eq_mul] at hzero
    exact (mul_eq_zero.mp hzero).resolve_left hreadingNe
  have hleverage : leverageOf (D.atom outside) = 1 := by
    have hdot := congrArg (fun vec => D.atom outside ⬝ᵥ vec) hrelation
    rw [dotProduct_smul, smul_eq_mul, ← leverageOf_eq_dotProduct] at hdot
    have hmul : (D.atom outside ⬝ᵥ probe)
        * (leverageOf (D.atom outside) - 1) = 0 := by
      nlinarith
    have hzero := (mul_eq_zero.mp hmul).resolve_left hreadingNe
    linarith
  exact ⟨by rwa [dotProduct_comm], by rwa [dotProduct_comm], hleverage⟩

/-- **AT A PRIMITIVE TIE, THREE DOMINATING ERASURES MAKE THE FOUR-BLOCK
STRICT.**  Singularity would force the fourth atom's leverage to equal one,
contradicting all-heaviness. -/
theorem posDef_fourBlock_of_threeDominators_of_primitiveTie
    (D : WeightedDesign 6 3) (htie : IsTie D)
    (hprimitive : IsPrimitiveDesign D)
    {a b c outside : Fin 6}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (houtsideA : outside ≠ a) (houtsideB : outside ≠ b)
    (houtsideC : outside ≠ c)
    (hdomAB : Dominates D {a, b, outside})
    (hdomAC : Dominates D {a, c, outside})
    (hdomBC : Dominates D {b, c, outside}) :
    (subsetSum D {a, b, c, outside} - 1).PosDef := by
  by_contra hnot
  have hdeg := outside_orthogonal_pair_of_threeDominators_of_fourBlock_not_posDef
    D hab hac hbc houtsideA houtsideB houtsideC hdomAB hdomAC hdomBC hnot
  have hheavy := allHeavy_of_isPrimitiveDesign_of_isTie_sixThree
    D hprimitive htie
  nlinarith [hheavy outside, hdeg.2.2]

/-- **TWO DISTINCT THREE-TIGHT FOUR-BLOCKS CANNOT BOTH BE SINGULAR.** -/
theorem posDef_fourBlock_or_posDef_fourBlock_of_two_threeDominators
    (D : WeightedDesign 6 3) (hprimitive : IsPrimitiveDesign D)
    {a b c outsideOne outsideTwo : Fin 6}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hOneA : outsideOne ≠ a) (hOneB : outsideOne ≠ b)
    (hOneC : outsideOne ≠ c)
    (hTwoA : outsideTwo ≠ a) (hTwoB : outsideTwo ≠ b)
    (hTwoC : outsideTwo ≠ c) (hOneTwo : outsideOne ≠ outsideTwo)
    (hdomABOne : Dominates D {a, b, outsideOne})
    (hdomACOne : Dominates D {a, c, outsideOne})
    (hdomBCOne : Dominates D {b, c, outsideOne})
    (hdomABTwo : Dominates D {a, b, outsideTwo})
    (hdomACTwo : Dominates D {a, c, outsideTwo})
    (hdomBCTwo : Dominates D {b, c, outsideTwo}) :
    (subsetSum D {a, b, c, outsideOne} - 1).PosDef
      ∨ (subsetSum D {a, b, c, outsideTwo} - 1).PosDef := by
  by_contra hnone
  push Not at hnone
  have horthOne := outside_orthogonal_pair_of_threeDominators_of_fourBlock_not_posDef
    D hab hac hbc hOneA hOneB hOneC hdomABOne hdomACOne hdomBCOne hnone.1
  have horthTwo := outside_orthogonal_pair_of_threeDominators_of_fourBlock_not_posDef
    D hab hac hbc hTwoA hTwoB hTwoC hdomABTwo hdomACTwo hdomBCTwo hnone.2
  have haNe := atom_ne_zero_of_isPrimitiveDesign (by norm_num) D hprimitive a
  have hOneNe := atom_ne_zero_of_isPrimitiveDesign (by norm_num) D hprimitive outsideOne
  have hnotParallel : ∀ ratio : ℝ, D.atom b ≠ ratio • D.atom a := by
    intro ratio
    exact hprimitive a b ratio hab
  obtain ⟨scale, hscale⟩ := exists_smul_of_orthogonal_to_independent_normals
    haNe hnotParallel hOneNe horthOne.1 horthOne.2.1 horthTwo.1 horthTwo.2.1
  exact hprimitive outsideOne outsideTwo scale hOneTwo hscale

/-- A positive three-tight four-block whose missing removal is the negative
triangle forces a complementary atom strictly above its inverse shell. -/
theorem exists_aboveShell_of_dependentTriangle_threeFan_block
    (D : WeightedDesign 6 3) (htie : IsTie D)
    {a b c distinguished : Fin 6}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hdA : distinguished ≠ a) (hdB : distinguished ≠ b)
    (hdC : distinguished ≠ c)
    (hnegative : (subsetSum D {a, b, c} - 1).det < 0)
    (hdomAB : Dominates D {a, b, distinguished})
    (hdomAC : Dominates D {a, c, distinguished})
    (hdomBC : Dominates D {b, c, distinguished})
    (hgap : (subsetSum D {a, b, c, distinguished} - 1).PosDef) :
    ∃ outside ∈ ({a, b, c, distinguished} : Finset (Fin 6))ᶜ,
      1 < D.atom outside ⬝ᵥ
        ((subsetSum D {a, b, c, distinguished} - 1)⁻¹ *ᵥ D.atom outside) := by
  let block : Finset (Fin 6) := {a, b, c, distinguished}
  have hcard : block.card = 4 := by
    dsimp only [block]
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, Ne.symm hdA]),
      Finset.card_insert_of_notMem (by simp [hbc, Ne.symm hdB]),
      Finset.card_insert_of_notMem (by simp [Ne.symm hdC]),
      Finset.card_singleton]
  have hdMem : distinguished ∈ block := by simp [block]
  have heraseA : block.erase a = {b, c, distinguished} := by
    ext label
    simp only [block, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    aesop
  have heraseB : block.erase b = {a, c, distinguished} := by
    ext label
    simp only [block, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    aesop
  have heraseC : block.erase c = {a, b, distinguished} := by
    ext label
    simp only [block, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    aesop
  have heraseD : block.erase distinguished = {a, b, c} := by
    ext label
    simp only [block, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    aesop
  have heraseZero : ∀ label ∈ block, label ≠ distinguished →
      (subsetSum D (block.erase label) - 1).det = 0 := by
    intro label hlabel hlabelD
    simp only [block, Finset.mem_insert, Finset.mem_singleton] at hlabel
    rcases hlabel with rfl | rfl | rfl | rfl
    · rw [heraseA]
      exact gapDet_eq_zero_of_dominates_of_isTie D htie
        (card_triple_eq hbc (Ne.symm hdB) (Ne.symm hdC)) hdomBC
    · rw [heraseB]
      exact gapDet_eq_zero_of_dominates_of_isTie D htie
        (card_triple_eq hac (Ne.symm hdA) (Ne.symm hdC)) hdomAC
    · rw [heraseC]
      exact gapDet_eq_zero_of_dominates_of_isTie D htie
        (card_triple_eq hab (Ne.symm hdA) (Ne.symm hdB)) hdomAB
    · exact absurd rfl hlabelD
  have hnegativeErase : (subsetSum D (block.erase distinguished) - 1).det < 0 := by
    rwa [heraseD]
  exact exists_compl_invReading_gt_one_of_partialShell
    D block hcard (by simpa only [block] using hgap) hdMem heraseZero hnegativeErase

/-- At a primitive tie the positive four-block hypothesis of the preceding
partial-shell theorem is automatic from the three dominating erasures. -/
theorem exists_aboveShell_of_negativeTriangle_threeDominators_of_primitiveTie
    (D : WeightedDesign 6 3) (htie : IsTie D)
    (hprimitive : IsPrimitiveDesign D)
    {a b c distinguished : Fin 6}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hdA : distinguished ≠ a) (hdB : distinguished ≠ b)
    (hdC : distinguished ≠ c)
    (hnegative : (subsetSum D {a, b, c} - 1).det < 0)
    (hdomAB : Dominates D {a, b, distinguished})
    (hdomAC : Dominates D {a, c, distinguished})
    (hdomBC : Dominates D {b, c, distinguished}) :
    ∃ outside ∈ ({a, b, c, distinguished} : Finset (Fin 6))ᶜ,
      1 < D.atom outside ⬝ᵥ
        ((subsetSum D {a, b, c, distinguished} - 1)⁻¹ *ᵥ D.atom outside) := by
  have hgap := posDef_fourBlock_of_threeDominators_of_primitiveTie
    D htie hprimitive hab hac hbc hdA hdB hdC hdomAB hdomAC hdomBC
  exact exists_aboveShell_of_dependentTriangle_threeFan_block
    D htie hab hac hbc hdA hdB hdC hnegative hdomAB hdomAC hdomBC hgap

/-- **THE DEPENDENT POSITIVE TRIANGLE PRODUCES A PARTIAL-SHELL ESCAPE.** -/
theorem exists_partialShellEscape_of_dependentPositiveTriangle
    (D : WeightedDesign 6 3) (htie : IsTie D)
    (hprimitive : IsPrimitiveDesign D)
    {a b c : Fin 6} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hnegative : (subsetSum D {a, b, c} - 1).det < 0)
    (hfan : ∀ outside : Fin 6, outside ≠ a → outside ≠ b → outside ≠ c →
      Dominates D {a, b, outside}
        ∧ Dominates D {a, c, outside}
        ∧ Dominates D {b, c, outside}) :
    ∃ distinguished outside : Fin 6,
      distinguished ≠ a ∧ distinguished ≠ b ∧ distinguished ≠ c
        ∧ (subsetSum D {a, b, c} - 1).det < 0
        ∧ (subsetSum D {a, b, c, distinguished} - 1).PosDef
        ∧ outside ∈ ({a, b, c, distinguished} : Finset (Fin 6))ᶜ
        ∧ 1 < D.atom outside ⬝ᵥ
          ((subsetSum D {a, b, c, distinguished} - 1)⁻¹ *ᵥ D.atom outside) := by
  let flat : Finset (Fin 6) := {a, b, c}
  have hflatCard : flat.card = 3 := card_triple_eq hab hac hbc
  have hcomplCard : flatᶜ.card = 3 := by
    rw [Finset.card_compl, hflatCard, Fintype.card_fin]
  obtain ⟨outsideOne, outsideTwo, _outsideThree, hOneTwo, _hOneThree,
      _hTwoThree, hcompl⟩ := Finset.card_eq_three.mp hcomplCard
  have hOneCompl : outsideOne ∈ flatᶜ := by rw [hcompl]; simp
  have hTwoCompl : outsideTwo ∈ flatᶜ := by rw [hcompl]; simp
  have hOneNot := Finset.mem_compl.mp hOneCompl
  have hTwoNot := Finset.mem_compl.mp hTwoCompl
  simp only [flat, Finset.mem_insert, Finset.mem_singleton, not_or] at hOneNot
  simp only [flat, Finset.mem_insert, Finset.mem_singleton, not_or] at hTwoNot
  have hfanOne := hfan outsideOne hOneNot.1 hOneNot.2.1 hOneNot.2.2
  have hfanTwo := hfan outsideTwo hTwoNot.1 hTwoNot.2.1 hTwoNot.2.2
  rcases posDef_fourBlock_or_posDef_fourBlock_of_two_threeDominators
    D hprimitive hab hac hbc hOneNot.1 hOneNot.2.1 hOneNot.2.2
      hTwoNot.1 hTwoNot.2.1 hTwoNot.2.2 hOneTwo
      hfanOne.1 hfanOne.2.1 hfanOne.2.2
      hfanTwo.1 hfanTwo.2.1 hfanTwo.2.2 with hgap | hgap
  · obtain ⟨outside, houtside, habove⟩ :=
      exists_aboveShell_of_dependentTriangle_threeFan_block
        D htie hab hac hbc hOneNot.1 hOneNot.2.1 hOneNot.2.2
          hnegative hfanOne.1 hfanOne.2.1 hfanOne.2.2 hgap
    exact ⟨outsideOne, outside, hOneNot.1, hOneNot.2.1, hOneNot.2.2,
      hnegative, hgap, houtside, habove⟩
  · obtain ⟨outside, houtside, habove⟩ :=
      exists_aboveShell_of_dependentTriangle_threeFan_block
        D htie hab hac hbc hTwoNot.1 hTwoNot.2.1 hTwoNot.2.2
          hnegative hfanTwo.1 hfanTwo.2.1 hfanTwo.2.2 hgap
    exact ⟨outsideTwo, outside, hTwoNot.1, hTwoNot.2.1, hTwoNot.2.2,
      hnegative, hgap, houtside, habove⟩

/-- **A POSITIVE TRIANGLE HAS AN ENEMY, IS ITSELF A CIRCUIT, OR CARRIES THE
`K4` CIRCUIT INCIDENCE.** -/
theorem positivePairTriangle_enemy_or_dependent_or_kFourIncidence
    (D : WeightedDesign 6 3) (htie : IsTie D)
    (hprimitive : IsPrimitiveDesign D)
    {a b c : Fin 6} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hminorAB : 0 < pairGapMinor (D.atom a) (D.atom b))
    (hminorAC : 0 < pairGapMinor (D.atom a) (D.atom c))
    (hminorBC : 0 < pairGapMinor (D.atom b) (D.atom c)) :
    (∃ first second enemy : Fin 6, first ≠ second
        ∧ 0 < pairGapMinor (D.atom first) (D.atom second)
        ∧ enemy ≠ first ∧ enemy ≠ second
        ∧ tripleBracket (D.atom first) (D.atom second) (D.atom enemy) ≠ 0
        ∧ (subsetSum D {first, second, enemy} - 1).det < 0)
      ∨ (tripleBracket (D.atom a) (D.atom b) (D.atom c) = 0
        ∧ (subsetSum D {a, b, c} - 1).det < 0
        ∧ ∀ outside : Fin 6, outside ≠ a → outside ≠ b → outside ≠ c →
          Dominates D {a, b, outside}
            ∧ Dominates D {a, c, outside}
            ∧ Dominates D {b, c, outside})
      ∨ ∃ circuitAB circuitAC circuitBC : Fin 6,
        circuitAB ≠ a ∧ circuitAB ≠ b ∧ circuitAB ≠ c
          ∧ circuitAC ≠ a ∧ circuitAC ≠ b ∧ circuitAC ≠ c
          ∧ circuitBC ≠ a ∧ circuitBC ≠ b ∧ circuitBC ≠ c
          ∧ circuitAB ≠ circuitAC ∧ circuitAB ≠ circuitBC
          ∧ circuitAC ≠ circuitBC
          ∧ ({a, b, c} : Finset (Fin 6))ᶜ
              = {circuitAB, circuitAC, circuitBC}
          ∧ tripleBracket (D.atom a) (D.atom b) (D.atom circuitAB) = 0
          ∧ (subsetSum D {a, b, circuitAB} - 1).det < 0
          ∧ tripleBracket (D.atom a) (D.atom c) (D.atom circuitAC) = 0
          ∧ (subsetSum D {a, c, circuitAC} - 1).det < 0
          ∧ tripleBracket (D.atom b) (D.atom c) (D.atom circuitBC) = 0
          ∧ (subsetSum D {b, c, circuitBC} - 1).det < 0
          ∧ tripleBracket (D.atom a) (D.atom b) (D.atom c) ≠ 0
          ∧ Dominates D {a, b, c}
          ∧ (∀ other : Fin 6, other ≠ a → other ≠ b → other ≠ circuitAB →
              tripleBracket (D.atom a) (D.atom b) (D.atom other) ≠ 0
                ∧ Dominates D {a, b, other})
          ∧ (∀ other : Fin 6, other ≠ a → other ≠ c → other ≠ circuitAC →
              tripleBracket (D.atom a) (D.atom c) (D.atom other) ≠ 0
                ∧ Dominates D {a, c, other})
          ∧ (∀ other : Fin 6, other ≠ b → other ≠ c → other ≠ circuitBC →
              tripleBracket (D.atom b) (D.atom c) (D.atom other) ≠ 0
                ∧ Dominates D {b, c, other}) := by
  rcases enemy_or_uniqueCircuit_threeFan_of_positivePair
    D htie hprimitive hab hminorAB with henemy | hAB
  · exact Or.inl ⟨a, b, henemy.choose, hab, hminorAB,
      henemy.choose_spec.1, henemy.choose_spec.2.1,
      henemy.choose_spec.2.2.1, henemy.choose_spec.2.2.2⟩
  rcases enemy_or_uniqueCircuit_threeFan_of_positivePair
    D htie hprimitive hac hminorAC with henemy | hAC
  · exact Or.inl ⟨a, c, henemy.choose, hac, hminorAC,
      henemy.choose_spec.1, henemy.choose_spec.2.1,
      henemy.choose_spec.2.2.1, henemy.choose_spec.2.2.2⟩
  rcases enemy_or_uniqueCircuit_threeFan_of_positivePair
    D htie hprimitive hbc hminorBC with henemy | hBC
  · exact Or.inl ⟨b, c, henemy.choose, hbc, hminorBC,
      henemy.choose_spec.1, henemy.choose_spec.2.1,
      henemy.choose_spec.2.2.1, henemy.choose_spec.2.2.2⟩
  obtain ⟨circuitAB, hABa, hABb, hbrAB, hnegAB, hfanAB⟩ := hAB
  obtain ⟨circuitAC, hACa, hACc, hbrAC, hnegAC, hfanAC⟩ := hAC
  obtain ⟨circuitBC, hBCb, hBCc, hbrBC, hnegBC, hfanBC⟩ := hBC
  by_cases habc : tripleBracket (D.atom a) (D.atom b) (D.atom c) = 0
  · right
    left
    have hheavy := allHeavy_of_isPrimitiveDesign_of_isTie_sixThree
      D hprimitive htie
    have hdepth := pairGapMinor_le_neg_tripleGapDet_of_dependent
      (D.atom a) (D.atom b) (D.atom c)
        (hheavy a) (hheavy b) hminorAB habc
    have htripleNegative : tripleGapDet (D.atom a) (D.atom b) (D.atom c) < 0 := by
      nlinarith
    have hnegative : (subsetSum D {a, b, c} - 1).det < 0 := by
      rw [subsetSum_gapDet_eq_tripleGapDet D a b c hab hac hbc]
      exact htripleNegative
    have hacb : tripleBracket (D.atom a) (D.atom c) (D.atom b) = 0 := by
      rw [← neg_eq_zero, ← tripleBracket_swapRight]
      exact habc
    have hbca : tripleBracket (D.atom b) (D.atom c) (D.atom a) = 0 := by
      have hcycle : tripleBracket (D.atom b) (D.atom c) (D.atom a)
          = tripleBracket (D.atom a) (D.atom b) (D.atom c) := by
        simp only [tripleBracket_eq]
        ring
      rw [hcycle, habc]
    have heqAB := eq_of_two_circuitCompletions_of_primitiveTie D htie hprimitive
      hab hABa hABb (Ne.symm hac) (Ne.symm hbc) hbrAB habc
    have heqAC := eq_of_two_circuitCompletions_of_primitiveTie D htie hprimitive
      hac hACa hACc (Ne.symm hab) hbc hbrAC hacb
    have heqBC := eq_of_two_circuitCompletions_of_primitiveTie D htie hprimitive
      hbc hBCb hBCc hab hac hbrBC hbca
    subst circuitAB
    subst circuitAC
    subst circuitBC
    refine ⟨habc, hnegative, ?_⟩
    intro outside houtsideA houtsideB houtsideC
    exact ⟨(hfanAB outside houtsideA houtsideB houtsideC).2,
      (hfanAC outside houtsideA houtsideC houtsideB).2,
      (hfanBC outside houtsideB houtsideC houtsideA).2⟩
  · right
    right
    have hABc : circuitAB ≠ c := by
      intro heq
      subst circuitAB
      exact habc hbrAB
    have hACb : circuitAC ≠ b := by
      intro heq
      subst circuitAC
      rw [tripleBracket_swapRight] at hbrAC
      exact habc (by linarith)
    have hBCa : circuitBC ≠ a := by
      intro heq
      subst circuitBC
      have hcycle : tripleBracket (D.atom b) (D.atom c) (D.atom a)
          = tripleBracket (D.atom a) (D.atom b) (D.atom c) := by
        simp only [tripleBracket_eq]
        ring
      rw [hcycle] at hbrBC
      exact habc hbrBC
    have hABAC : circuitAB ≠ circuitAC :=
      circuitCompletions_ne_of_shared_of_primitiveTie D htie hprimitive
        hab hac hbc hABa hABb hACa hACc habc hbrAB hbrAC
    have hbaseBAC :
        tripleBracket (D.atom b) (D.atom a) (D.atom c) ≠ 0 := by
      rw [← neg_ne_zero, ← tripleBracket_swapLeft]
      exact habc
    have hbrBAAB :
        tripleBracket (D.atom b) (D.atom a) (D.atom circuitAB) = 0 := by
      rw [← neg_eq_zero, ← tripleBracket_swapLeft]
      exact hbrAB
    have hABBC : circuitAB ≠ circuitBC :=
      circuitCompletions_ne_of_shared_of_primitiveTie D htie hprimitive
        (Ne.symm hab) hbc hac hABb hABa hBCb hBCc hbaseBAC hbrBAAB hbrBC
    have hbaseCAB :
        tripleBracket (D.atom c) (D.atom a) (D.atom b) ≠ 0 := by
      have hcycle : tripleBracket (D.atom c) (D.atom a) (D.atom b)
          = tripleBracket (D.atom a) (D.atom b) (D.atom c) := by
        simp only [tripleBracket_eq]
        ring
      rwa [hcycle]
    have hbrCAAC :
        tripleBracket (D.atom c) (D.atom a) (D.atom circuitAC) = 0 := by
      rw [← neg_eq_zero, ← tripleBracket_swapLeft]
      exact hbrAC
    have hbrCBBC :
        tripleBracket (D.atom c) (D.atom b) (D.atom circuitBC) = 0 := by
      rw [← neg_eq_zero, ← tripleBracket_swapLeft]
      exact hbrBC
    have hACBC : circuitAC ≠ circuitBC :=
      circuitCompletions_ne_of_shared_of_primitiveTie D htie hprimitive
        (Ne.symm hac) (Ne.symm hbc) hab
        hACc hACa hBCc hBCb hbaseCAB hbrCAAC hbrCBBC
    let flat : Finset (Fin 6) := {a, b, c}
    have hABCompl : circuitAB ∈ flatᶜ := by
      rw [Finset.mem_compl]
      simp [flat, hABa, hABb, hABc]
    have hACCompl : circuitAC ∈ flatᶜ := by
      rw [Finset.mem_compl]
      simp [flat, hACa, hACb, hACc]
    have hBCCompl : circuitBC ∈ flatᶜ := by
      rw [Finset.mem_compl]
      simp [flat, hBCa, hBCb, hBCc]
    have hsubset : ({circuitAB, circuitAC, circuitBC} : Finset (Fin 6)) ⊆ flatᶜ := by
      intro label hlabel
      simp only [Finset.mem_insert, Finset.mem_singleton] at hlabel
      rcases hlabel with rfl | rfl | rfl
      · exact hABCompl
      · exact hACCompl
      · exact hBCCompl
    have hflatCard : flat.card = 3 := card_triple_eq hab hac hbc
    have hcomplCard : flatᶜ.card = 3 := by
      rw [Finset.card_compl, hflatCard, Fintype.card_fin]
    have hcircuitsCard :
        ({circuitAB, circuitAC, circuitBC} : Finset (Fin 6)).card = 3 :=
      card_triple_eq hABAC hABBC hACBC
    have hcompl : flatᶜ = {circuitAB, circuitAC, circuitBC} := by
      exact (Finset.eq_of_subset_of_card_le hsubset (by
        rw [hcircuitsCard, hcomplCard])).symm
    have hdomABC := (hfanAB c (Ne.symm hac) (Ne.symm hbc) (Ne.symm hABc)).2
    exact ⟨circuitAB, circuitAC, circuitBC,
      hABa, hABb, hABc, hACa, hACb, hACc, hBCa, hBCb, hBCc,
      hABAC, hABBC, hACBC, hcompl, hbrAB, hnegAB, hbrAC, hnegAC,
      hbrBC, hnegBC, habc, hdomABC, hfanAB, hfanAC, hfanBC⟩

/-- **THE DEPENDENT TRIANGLE IS REPLACED BY ITS PARTIAL-SHELL ESCAPE.** -/
theorem positivePairTriangle_enemy_or_partialShell_or_kFourIncidence
    (D : WeightedDesign 6 3) (htie : IsTie D)
    (hprimitive : IsPrimitiveDesign D)
    {a b c : Fin 6} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hminorAB : 0 < pairGapMinor (D.atom a) (D.atom b))
    (hminorAC : 0 < pairGapMinor (D.atom a) (D.atom c))
    (hminorBC : 0 < pairGapMinor (D.atom b) (D.atom c)) :
    (∃ first second enemy : Fin 6, first ≠ second
        ∧ 0 < pairGapMinor (D.atom first) (D.atom second)
        ∧ enemy ≠ first ∧ enemy ≠ second
        ∧ tripleBracket (D.atom first) (D.atom second) (D.atom enemy) ≠ 0
        ∧ (subsetSum D {first, second, enemy} - 1).det < 0)
      ∨ (∃ distinguished outside : Fin 6,
        distinguished ≠ a ∧ distinguished ≠ b ∧ distinguished ≠ c
          ∧ (subsetSum D {a, b, c} - 1).det < 0
          ∧ (subsetSum D {a, b, c, distinguished} - 1).PosDef
          ∧ outside ∈ ({a, b, c, distinguished} : Finset (Fin 6))ᶜ
          ∧ 1 < D.atom outside ⬝ᵥ
            ((subsetSum D {a, b, c, distinguished} - 1)⁻¹ *ᵥ D.atom outside))
      ∨ ∃ circuitAB circuitAC circuitBC : Fin 6,
        circuitAB ≠ a ∧ circuitAB ≠ b ∧ circuitAB ≠ c
          ∧ circuitAC ≠ a ∧ circuitAC ≠ b ∧ circuitAC ≠ c
          ∧ circuitBC ≠ a ∧ circuitBC ≠ b ∧ circuitBC ≠ c
          ∧ circuitAB ≠ circuitAC ∧ circuitAB ≠ circuitBC
          ∧ circuitAC ≠ circuitBC
          ∧ ({a, b, c} : Finset (Fin 6))ᶜ
              = {circuitAB, circuitAC, circuitBC}
          ∧ tripleBracket (D.atom a) (D.atom b) (D.atom circuitAB) = 0
          ∧ (subsetSum D {a, b, circuitAB} - 1).det < 0
          ∧ tripleBracket (D.atom a) (D.atom c) (D.atom circuitAC) = 0
          ∧ (subsetSum D {a, c, circuitAC} - 1).det < 0
          ∧ tripleBracket (D.atom b) (D.atom c) (D.atom circuitBC) = 0
          ∧ (subsetSum D {b, c, circuitBC} - 1).det < 0
          ∧ tripleBracket (D.atom a) (D.atom b) (D.atom c) ≠ 0
          ∧ Dominates D {a, b, c}
          ∧ (∀ other : Fin 6, other ≠ a → other ≠ b → other ≠ circuitAB →
              tripleBracket (D.atom a) (D.atom b) (D.atom other) ≠ 0
                ∧ Dominates D {a, b, other})
          ∧ (∀ other : Fin 6, other ≠ a → other ≠ c → other ≠ circuitAC →
              tripleBracket (D.atom a) (D.atom c) (D.atom other) ≠ 0
                ∧ Dominates D {a, c, other})
          ∧ (∀ other : Fin 6, other ≠ b → other ≠ c → other ≠ circuitBC →
              tripleBracket (D.atom b) (D.atom c) (D.atom other) ≠ 0
                ∧ Dominates D {b, c, other}) := by
  rcases positivePairTriangle_enemy_or_dependent_or_kFourIncidence
    D htie hprimitive hab hac hbc hminorAB hminorAC hminorBC with
      henemy | hdependent | hkFour
  · exact Or.inl henemy
  · right
    left
    exact exists_partialShellEscape_of_dependentPositiveTriangle
      D htie hprimitive hab hac hbc hdependent.2.1 hdependent.2.2
  · exact Or.inr (Or.inr hkFour)

/-- **THE EXACT-ONE-CROSS BOWTIE PRODUCES A PARTIAL-SHELL ESCAPE.**  Thus the
two-disjoint-edge horn of the positive graph has no new geometric residual:
after excluding an independent enemy it feeds the same partial-shell witness
as the dependent positive-triangle horn. -/
theorem exists_partialShellEscape_of_twoCircuitFans
    (D : WeightedDesign 6 3) (htie : IsTie D)
    (hprimitive : IsPrimitiveDesign D)
    {a b c d circuitAB circuitCD : Fin 6}
    (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d)
    (hminorAB : 0 < pairGapMinor (D.atom a) (D.atom b))
    (hbrAB : tripleBracket (D.atom a) (D.atom b) (D.atom circuitAB) = 0)
    (hnegAB : (subsetSum D {a, b, circuitAB} - 1).det < 0)
    (hfanAB : ∀ other : Fin 6, other ≠ a → other ≠ b → other ≠ circuitAB →
      tripleBracket (D.atom a) (D.atom b) (D.atom other) ≠ 0
        ∧ Dominates D {a, b, other})
    (hbrCD : tripleBracket (D.atom c) (D.atom d) (D.atom circuitCD) = 0)
    (hnegCD : (subsetSum D {c, d, circuitCD} - 1).det < 0)
    (hfanCD : ∀ other : Fin 6, other ≠ c → other ≠ d → other ≠ circuitCD →
      tripleBracket (D.atom c) (D.atom d) (D.atom other) ≠ 0
        ∧ Dominates D {c, d, other}) :
    ∃ first second third distinguished outside : Fin 6,
      first ≠ second ∧ first ≠ third ∧ second ≠ third
        ∧ distinguished ≠ first ∧ distinguished ≠ second
        ∧ distinguished ≠ third
        ∧ (subsetSum D {first, second, third} - 1).det < 0
        ∧ (subsetSum D {first, second, third, distinguished} - 1).PosDef
        ∧ outside ∈ ({first, second, third, distinguished} : Finset (Fin 6))ᶜ
        ∧ 1 < D.atom outside ⬝ᵥ
          ((subsetSum D {first, second, third, distinguished} - 1)⁻¹
            *ᵥ D.atom outside) := by
  have hcross := matchingCircuits_exactly_one_cross D htie hprimitive
    hab hcd hac had hbc hbd hminorAB hbrAB hbrCD hfanAB hfanCD
  rcases hcross with ⟨hABcross, hCDnot⟩ | ⟨hABnot, hCDcross⟩
  · have hCDa : circuitCD ≠ a := fun heq => hCDnot (Or.inl heq)
    have hCDb : circuitCD ≠ b := fun heq => hCDnot (Or.inr heq)
    rcases hABcross with hABc | hABd
    · have hnegative : (subsetSum D {a, b, c} - 1).det < 0 := by
        rwa [hABc] at hnegAB
      have hdomABD := (hfanAB d (Ne.symm had) (Ne.symm hbd) (by
        rw [hABc]; exact Ne.symm hcd)).2
      have hrawACD := (hfanCD a hac had (Ne.symm hCDa)).2
      have hdomACD : Dominates D {a, c, d} := by
        have hset : ({a, c, d} : Finset (Fin 6)) = {c, d, a} := by
          ext item
          simp only [Finset.mem_insert, Finset.mem_singleton]
          aesop
        rw [hset]
        exact hrawACD
      have hrawBCD := (hfanCD b hbc hbd (Ne.symm hCDb)).2
      have hdomBCD : Dominates D {b, c, d} := by
        have hset : ({b, c, d} : Finset (Fin 6)) = {c, d, b} := by
          ext item
          simp only [Finset.mem_insert, Finset.mem_singleton]
          aesop
        rw [hset]
        exact hrawBCD
      have hgap := posDef_fourBlock_of_threeDominators_of_primitiveTie
        D htie hprimitive hab hac hbc (Ne.symm had) (Ne.symm hbd) (Ne.symm hcd)
          hdomABD hdomACD hdomBCD
      obtain ⟨outside, houtside, habove⟩ :=
        exists_aboveShell_of_negativeTriangle_threeDominators_of_primitiveTie
          D htie hprimitive hab hac hbc (Ne.symm had) (Ne.symm hbd) (Ne.symm hcd)
            hnegative hdomABD hdomACD hdomBCD
      exact ⟨a, b, c, d, outside, hab, hac, hbc,
        Ne.symm had, Ne.symm hbd, Ne.symm hcd, hnegative, hgap, houtside, habove⟩
    · have hnegative : (subsetSum D {a, b, d} - 1).det < 0 := by
        rwa [hABd] at hnegAB
      have hdomABC := (hfanAB c (Ne.symm hac) (Ne.symm hbc) (by
        rw [hABd]; exact hcd)).2
      have hrawADC := (hfanCD a hac had (Ne.symm hCDa)).2
      have hdomADC : Dominates D {a, d, c} := by
        have hset : ({a, d, c} : Finset (Fin 6)) = {c, d, a} := by
          ext item
          simp only [Finset.mem_insert, Finset.mem_singleton]
          aesop
        rw [hset]
        exact hrawADC
      have hrawBDC := (hfanCD b hbc hbd (Ne.symm hCDb)).2
      have hdomBDC : Dominates D {b, d, c} := by
        have hset : ({b, d, c} : Finset (Fin 6)) = {c, d, b} := by
          ext item
          simp only [Finset.mem_insert, Finset.mem_singleton]
          aesop
        rw [hset]
        exact hrawBDC
      have hgap := posDef_fourBlock_of_threeDominators_of_primitiveTie
        D htie hprimitive hab had hbd (Ne.symm hac) (Ne.symm hbc) hcd
          hdomABC hdomADC hdomBDC
      obtain ⟨outside, houtside, habove⟩ :=
        exists_aboveShell_of_negativeTriangle_threeDominators_of_primitiveTie
          D htie hprimitive hab had hbd (Ne.symm hac) (Ne.symm hbc)
            hcd hnegative hdomABC hdomADC hdomBDC
      exact ⟨a, b, d, c, outside, hab, had, hbd,
        Ne.symm hac, Ne.symm hbc, hcd,
        hnegative, hgap, houtside, habove⟩
  · have hABc : circuitAB ≠ c := fun heq => hABnot (Or.inl heq)
    have hABd : circuitAB ≠ d := fun heq => hABnot (Or.inr heq)
    rcases hCDcross with hCDa | hCDb
    · have hnegative : (subsetSum D {c, d, a} - 1).det < 0 := by
        rwa [hCDa] at hnegCD
      have hdomCDB := (hfanCD b hbc hbd (by
        rw [hCDa]; exact Ne.symm hab)).2
      have hrawCAB := (hfanAB c (Ne.symm hac) (Ne.symm hbc) (Ne.symm hABc)).2
      have hdomCAB : Dominates D {c, a, b} := by
        have hset : ({c, a, b} : Finset (Fin 6)) = {a, b, c} := by
          ext item
          simp only [Finset.mem_insert, Finset.mem_singleton]
          aesop
        rw [hset]
        exact hrawCAB
      have hrawDAB := (hfanAB d (Ne.symm had) (Ne.symm hbd) (Ne.symm hABd)).2
      have hdomDAB : Dominates D {d, a, b} := by
        have hset : ({d, a, b} : Finset (Fin 6)) = {a, b, d} := by
          ext item
          simp only [Finset.mem_insert, Finset.mem_singleton]
          aesop
        rw [hset]
        exact hrawDAB
      have hgap := posDef_fourBlock_of_threeDominators_of_primitiveTie
        D htie hprimitive hcd (Ne.symm hac) (Ne.symm had)
          hbc hbd (Ne.symm hab) hdomCDB hdomCAB hdomDAB
      obtain ⟨outside, houtside, habove⟩ :=
        exists_aboveShell_of_negativeTriangle_threeDominators_of_primitiveTie
          D htie hprimitive hcd (Ne.symm hac) (Ne.symm had)
            hbc hbd (Ne.symm hab) hnegative hdomCDB hdomCAB hdomDAB
      exact ⟨c, d, a, b, outside, hcd, Ne.symm hac, Ne.symm had,
        hbc, hbd, Ne.symm hab, hnegative, hgap, houtside, habove⟩
    · have hnegative : (subsetSum D {c, d, b} - 1).det < 0 := by
        rwa [hCDb] at hnegCD
      have hdomCDA := (hfanCD a hac had (by
        rw [hCDb]; exact hab)).2
      have hrawCBA := (hfanAB c (Ne.symm hac) (Ne.symm hbc) (Ne.symm hABc)).2
      have hdomCBA : Dominates D {c, b, a} := by
        have hset : ({c, b, a} : Finset (Fin 6)) = {a, b, c} := by
          ext item
          simp only [Finset.mem_insert, Finset.mem_singleton]
          aesop
        rw [hset]
        exact hrawCBA
      have hrawDBA := (hfanAB d (Ne.symm had) (Ne.symm hbd) (Ne.symm hABd)).2
      have hdomDBA : Dominates D {d, b, a} := by
        have hset : ({d, b, a} : Finset (Fin 6)) = {a, b, d} := by
          ext item
          simp only [Finset.mem_insert, Finset.mem_singleton]
          aesop
        rw [hset]
        exact hrawDBA
      have hgap := posDef_fourBlock_of_threeDominators_of_primitiveTie
        D htie hprimitive hcd (Ne.symm hbc) (Ne.symm hbd)
          hac had hab hdomCDA hdomCBA hdomDBA
      obtain ⟨outside, houtside, habove⟩ :=
        exists_aboveShell_of_negativeTriangle_threeDominators_of_primitiveTie
          D htie hprimitive hcd (Ne.symm hbc) (Ne.symm hbd)
            hac had hab hnegative hdomCDA hdomCBA hdomDBA
      exact ⟨c, d, b, a, outside, hcd, Ne.symm hbc, Ne.symm hbd,
        hac, had, hab, hnegative, hgap, houtside, habove⟩

/-- **THE GLOBAL PRIMITIVE-TIE ATLAS HAS THREE BRANCHES.**  The entire
positive-pair graph analysis is consumed: every primitive tie has an
independent enemy, an explicit partial-shell escape, or the exact `K4`
circuit incidence. -/
theorem primitiveTie_enemy_or_partialShell_or_kFourIncidence
    (D : WeightedDesign 6 3) (htie : IsTie D)
    (hprimitive : IsPrimitiveDesign D) :
    (∃ first second enemy : Fin 6, first ≠ second
        ∧ 0 < pairGapMinor (D.atom first) (D.atom second)
        ∧ enemy ≠ first ∧ enemy ≠ second
        ∧ tripleBracket (D.atom first) (D.atom second) (D.atom enemy) ≠ 0
        ∧ (subsetSum D {first, second, enemy} - 1).det < 0)
      ∨ (∃ first second third distinguished outside : Fin 6,
        first ≠ second ∧ first ≠ third ∧ second ≠ third
          ∧ distinguished ≠ first ∧ distinguished ≠ second
          ∧ distinguished ≠ third
          ∧ (subsetSum D {first, second, third} - 1).det < 0
          ∧ (subsetSum D {first, second, third, distinguished} - 1).PosDef
          ∧ outside ∈ ({first, second, third, distinguished} : Finset (Fin 6))ᶜ
          ∧ 1 < D.atom outside ⬝ᵥ
            ((subsetSum D {first, second, third, distinguished} - 1)⁻¹
              *ᵥ D.atom outside))
      ∨ ∃ a b c circuitAB circuitAC circuitBC : Fin 6,
        circuitAB ≠ a ∧ circuitAB ≠ b ∧ circuitAB ≠ c
          ∧ circuitAC ≠ a ∧ circuitAC ≠ b ∧ circuitAC ≠ c
          ∧ circuitBC ≠ a ∧ circuitBC ≠ b ∧ circuitBC ≠ c
          ∧ circuitAB ≠ circuitAC ∧ circuitAB ≠ circuitBC
          ∧ circuitAC ≠ circuitBC
          ∧ ({a, b, c} : Finset (Fin 6))ᶜ
              = {circuitAB, circuitAC, circuitBC}
          ∧ tripleBracket (D.atom a) (D.atom b) (D.atom circuitAB) = 0
          ∧ (subsetSum D {a, b, circuitAB} - 1).det < 0
          ∧ tripleBracket (D.atom a) (D.atom c) (D.atom circuitAC) = 0
          ∧ (subsetSum D {a, c, circuitAC} - 1).det < 0
          ∧ tripleBracket (D.atom b) (D.atom c) (D.atom circuitBC) = 0
          ∧ (subsetSum D {b, c, circuitBC} - 1).det < 0
          ∧ tripleBracket (D.atom a) (D.atom b) (D.atom c) ≠ 0
          ∧ Dominates D {a, b, c}
          ∧ (∀ other : Fin 6, other ≠ a → other ≠ b → other ≠ circuitAB →
              tripleBracket (D.atom a) (D.atom b) (D.atom other) ≠ 0
                ∧ Dominates D {a, b, other})
          ∧ (∀ other : Fin 6, other ≠ a → other ≠ c → other ≠ circuitAC →
              tripleBracket (D.atom a) (D.atom c) (D.atom other) ≠ 0
                ∧ Dominates D {a, c, other})
          ∧ (∀ other : Fin 6, other ≠ b → other ≠ c → other ≠ circuitBC →
              tripleBracket (D.atom b) (D.atom c) (D.atom other) ≠ 0
                ∧ Dominates D {b, c, other}) := by
  rcases primitiveTie_enemy_or_twoCircuitFans_or_positiveTriangle
    D htie hprimitive with henemy | hfans | htriangle
  · exact Or.inl henemy
  · obtain ⟨a, b, c, d, circuitAB, circuitCD,
      hab, hcd, hac, had, hbc, hbd, hminorAB, _hminorCD,
      hABa, hABb, hbrAB, hnegAB, hfanAB,
      hCDc, hCDd, hbrCD, hnegCD, hfanCD, _hcross⟩ := hfans
    right
    left
    exact exists_partialShellEscape_of_twoCircuitFans
      D htie hprimitive hab hcd hac had hbc hbd hminorAB
        hbrAB hnegAB hfanAB hbrCD hnegCD hfanCD
  · obtain ⟨a, b, c, hab, hac, hbc, hminorAB, hminorAC, hminorBC⟩ := htriangle
    rcases positivePairTriangle_enemy_or_partialShell_or_kFourIncidence
      D htie hprimitive hab hac hbc hminorAB hminorAC hminorBC with
        henemy | hpartial | hkFour
    · exact Or.inl henemy
    · obtain ⟨distinguished, outside, hdA, hdB, hdC,
        hnegative, hgap, houtside, habove⟩ := hpartial
      exact Or.inr (Or.inl ⟨a, b, c, distinguished, outside,
        hab, hac, hbc, hdA, hdB, hdC,
        hnegative, hgap, houtside, habove⟩)
    · exact Or.inr (Or.inr ⟨a, b, c, hkFour⟩)

end Gtz
