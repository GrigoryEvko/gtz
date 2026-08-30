/-
# The unconditional quantitative enemy-or-circuit atlas

This module composes the primitive-tie microstructure with the excluded-label
bridge.  At every nonnegative scale `tau`, every primitive `(6,3)` tie has a
pair of minor at least `1/25`, an excluded atom of weight at least `1/6`, and
one of the following concrete outcomes:

1. an independent negative completion (the quantitative enemy);
2. a unique dependent circuit whose three plane weights already total at
   least `1/6`;
3. two explicitly named completion labels, one of which has weight below
   `tau`, or else the sharp asymmetric Lorentz collar fires.

This is the final finite atlas of the circuit branch before the exact singular
perturbation.  It introduces no new residual Prop and makes no compactness
claim.
-/
import Gtz.Wave.QuantitativePairTieDichotomy
import Gtz.Wave.CircuitThreeFanExcludedLabelBridge

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3200000

namespace Gtz

open Matrix Finset

/-- **EVERY PRIMITIVE TIE HAS A QUANTITATIVE ENEMY OR THE FINITE CIRCUIT
ATLAS.** -/
theorem exists_oneTwentyFivePair_enemy_or_finiteCircuitAtlas
    (D : WeightedDesign 6 3) (htie : IsTie D)
    (hprimitive : IsPrimitiveDesign D)
    {tau : ℝ} (htau : 0 ≤ tau) :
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
              ∧ (∀ other : Fin 6, other ≠ first → other ≠ second →
                  other ≠ circuit →
                    tripleBracket (D.atom first) (D.atom second) (D.atom other) ≠ 0
                      ∧ Dominates D {first, second, other})
              ∧ ((1 / 6 : ℝ)
                    ≤ D.weight first + D.weight second + D.weight circuit
                ∨ ∃ completionTwo completionThree : Fin 6,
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
                            ≤ D.weight first + D.weight second
                              + D.weight circuit))) := by
  obtain ⟨excluded, first, second, hexcludedFirst, hexcludedSecond,
      hfirstSecond, hweightExcluded, hminorFloor, hbranch⟩ :=
    exists_oneTwentyFivePair_enemy_or_uniqueCircuit_threeFan
      D htie hprimitive
  refine ⟨excluded, first, second, hexcludedFirst, hexcludedSecond,
    hfirstSecond, hweightExcluded, hminorFloor, ?_⟩
  rcases hbranch with henemy | ⟨circuit, hcircuitFirst, hcircuitSecond,
      hcircuitBracket, hcircuitNegative, hfan⟩
  · exact Or.inl henemy
  · right
    refine ⟨circuit, hcircuitFirst, hcircuitSecond, hcircuitBracket,
      hcircuitNegative, hfan, ?_⟩
    by_cases hplane : (1 / 6 : ℝ)
        ≤ D.weight first + D.weight second + D.weight circuit
    · exact Or.inl hplane
    · right
      have hplaneLt : D.weight first + D.weight second + D.weight circuit < 1 / 6 :=
        lt_of_not_ge hplane
      have hminor : 0 < pairGapMinor (D.atom first) (D.atom second) := by
        norm_num at hminorFloor ⊢
        linarith
      exact exists_twoCompletions_light_or_asymmetricLorentzCollar
        D htie hprimitive hexcludedFirst hexcludedSecond hfirstSecond
        hweightExcluded hminor hcircuitFirst hcircuitSecond hcircuitBracket
        hfan hplaneLt htau

end Gtz
