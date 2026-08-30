/-
# The quantitative excluded label chooses the heavy completion

The forced `1/25` pair comes with a label `excluded` of weight at least `1/6`
outside the pair.  In the unique-circuit branch, if the three circuit-plane
weights total less than `1/6`, `excluded` cannot be the circuit.  It is
therefore one of the three weak completions.

This module enumerates the other two labels and removes the freely named heavy
completion from the asymmetric collar.  At every scale `tau`, either one of
the remaining two completion weights is below `tau`, or the full asymmetric
Lorentz collar fires with `excluded` in the first slot.
-/
import Gtz.Wave.CircuitThreeFanHeavyCompletionCollar

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3200000

namespace Gtz

open Matrix Finset

/-- **THE EXCLUDED `1/6` ATOM IS A COMPLETION BELOW THE PLANE-WEIGHT WALL.** -/
theorem exists_twoCompletions_light_or_asymmetricLorentzCollar
    (D : WeightedDesign 6 3) (htie : IsTie D)
    (hprimitive : IsPrimitiveDesign D)
    {excluded first second circuit : Fin 6}
    (hexcludedFirst : excluded ≠ first)
    (hexcludedSecond : excluded ≠ second)
    (hfirstSecond : first ≠ second)
    (hweightExcluded : (1 / 6 : ℝ) ≤ D.weight excluded)
    (hminor : 0 < pairGapMinor (D.atom first) (D.atom second))
    (hcircuitFirst : circuit ≠ first) (hcircuitSecond : circuit ≠ second)
    (hcircuitBracket :
      tripleBracket (D.atom first) (D.atom second) (D.atom circuit) = 0)
    (hfan : ∀ other : Fin 6, other ≠ first → other ≠ second →
      other ≠ circuit →
        tripleBracket (D.atom first) (D.atom second) (D.atom other) ≠ 0
          ∧ Dominates D {first, second, other})
    (hplaneLt : D.weight first + D.weight second + D.weight circuit < 1 / 6)
    {tau : ℝ} (htau : 0 ≤ tau) :
    ∃ completionTwo completionThree : Fin 6,
      excluded ≠ completionTwo ∧ excluded ≠ completionThree
        ∧ completionTwo ≠ completionThree
        ∧ ({first, second, circuit} : Finset (Fin 6))ᶜ
            = {excluded, completionTwo, completionThree}
        ∧ (D.weight completionTwo < tau
          ∨ D.weight completionThree < tau
          ∨ let pairGap := subsetSum D {first, second} - 1
            let qExcludedTwo := D.atom excluded ⬝ᵥ
              (pairGap⁻¹ *ᵥ D.atom completionTwo)
            let qExcludedThree := D.atom excluded ⬝ᵥ
              (pairGap⁻¹ *ᵥ D.atom completionThree)
            let qTwoThree := D.atom completionTwo ⬝ᵥ
              (pairGap⁻¹ *ᵥ D.atom completionThree)
            2 * tau ^ 3 * (qTwoThree ^ 2 - 1)
                ≤ D.weight first + D.weight second + D.weight circuit
              ∧ (tau / 36) * (qExcludedThree ^ 2 - 1)
                ≤ D.weight first + D.weight second + D.weight circuit
              ∧ (tau / 36) * (qExcludedTwo ^ 2 - 1)
                ≤ D.weight first + D.weight second + D.weight circuit
              ∧ (tau ^ 2 / 3)
                  * (-(qExcludedTwo * qExcludedThree * qTwoThree) - 1)
                ≤ D.weight first + D.weight second + D.weight circuit) := by
  classical
  let flat : Finset (Fin 6) := {first, second, circuit}
  have hflatCard : flat.card = 3 :=
    card_triple_eq hfirstSecond (Ne.symm hcircuitFirst) (Ne.symm hcircuitSecond)
  have hexcludedCircuit : excluded ≠ circuit := by
    intro heq
    have hfirstPos := D.weight_pos first
    have hsecondPos := D.weight_pos second
    rw [← heq] at hplaneLt
    linarith
  have hexcludedMem : excluded ∈ flatᶜ := by
    rw [Finset.mem_compl]
    simp only [flat, Finset.mem_insert, Finset.mem_singleton]
    push Not
    exact ⟨hexcludedFirst, hexcludedSecond, hexcludedCircuit⟩
  have hcomplCard : flatᶜ.card = 3 := by
    rw [Finset.card_compl, hflatCard, Fintype.card_fin]
  let rest : Finset (Fin 6) := flatᶜ.erase excluded
  have hrestCard : rest.card = 2 := by
    dsimp only [rest]
    rw [Finset.card_erase_of_mem hexcludedMem, hcomplCard]
  obtain ⟨completionTwo, completionThree, hTwoThree, hrest⟩ :=
    Finset.card_eq_two.mp hrestCard
  have hTwoRest : completionTwo ∈ rest := by rw [hrest]; simp
  have hThreeRest : completionThree ∈ rest := by rw [hrest]; simp
  have hTwoCompl : completionTwo ∈ flatᶜ :=
    Finset.mem_of_mem_erase hTwoRest
  have hThreeCompl : completionThree ∈ flatᶜ :=
    Finset.mem_of_mem_erase hThreeRest
  have hexcludedTwo : excluded ≠ completionTwo := by
    exact Ne.symm (Finset.ne_of_mem_erase hTwoRest)
  have hexcludedThree : excluded ≠ completionThree := by
    exact Ne.symm (Finset.ne_of_mem_erase hThreeRest)
  have hTwoNot := Finset.mem_compl.mp hTwoCompl
  have hThreeNot := Finset.mem_compl.mp hThreeCompl
  simp only [flat, Finset.mem_insert, Finset.mem_singleton, not_or] at hTwoNot
  simp only [flat, Finset.mem_insert, Finset.mem_singleton, not_or] at hThreeNot
  have hcompl : flatᶜ = {excluded, completionTwo, completionThree} := by
    rw [← Finset.insert_erase hexcludedMem, show flatᶜ.erase excluded = rest from rfl,
      hrest]
  refine ⟨completionTwo, completionThree, hexcludedTwo, hexcludedThree,
    hTwoThree, ?_, ?_⟩
  · exact hcompl
  by_cases hweightTwo : D.weight completionTwo < tau
  · exact Or.inl hweightTwo
  by_cases hweightThree : D.weight completionThree < tau
  · exact Or.inr (Or.inl hweightThree)
  · right
    right
    push Not at hweightTwo hweightThree
    have hdomExcluded :=
      (hfan excluded hexcludedFirst hexcludedSecond hexcludedCircuit).2
    have hdomTwo := (hfan completionTwo hTwoNot.1 hTwoNot.2.1 hTwoNot.2.2).2
    have hdomThree :=
      (hfan completionThree hThreeNot.1 hThreeNot.2.1 hThreeNot.2.2).2
    exact circuitPlane_lorentzExcess_caps_of_firstCompletion_ge_sixth
      D htie hprimitive hfirstSecond hcircuitFirst hcircuitSecond
      hexcludedTwo hexcludedThree hTwoThree
      (show ({first, second, circuit} : Finset (Fin 6))ᶜ
          = {excluded, completionTwo, completionThree} from hcompl)
      hminor hcircuitBracket hdomExcluded hdomTwo hdomThree htau
      hweightExcluded hweightTwo hweightThree

end Gtz
