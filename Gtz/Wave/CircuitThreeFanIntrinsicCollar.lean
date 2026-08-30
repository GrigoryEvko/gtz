/-
# The intrinsic minimum-weight collar of the unique circuit

The finite circuit atlas was stated at an arbitrary scale `tau`: either one
of two named completion weights is below `tau`, or four Lorentz excesses are
priced by `tau`.  The labels themselves do not depend on a scale; they are the
two elements left after removing the quantitative `1/6` completion from the
three-element complement of the circuit plane.

This module removes the artificial scale.  Set `tau` equal to the minimum of
the two actual completion weights.  Both weight floors then hold by
definition, so the asymmetric collar fires unconditionally.  Consequently
every primitive tie has an independent enemy, a circuit plane of weight at
least `1/6`, or one fixed finite collar whose only possible degeneration is
the vanishing of an actual named completion weight.
-/
import Gtz.Wave.PrimitiveTieEnemyCircuitAtlas
import Gtz.Wave.CircuitThreeFanEuclideanCollar

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3200000

namespace Gtz

open Matrix Finset

/-- **THE UNIQUE CIRCUIT HAS AN INTRINSIC MINIMUM-WEIGHT COLLAR.** -/
theorem exists_twoCompletions_intrinsic_asymmetricLorentzCollar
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
    (hplaneLt : D.weight first + D.weight second + D.weight circuit < 1 / 6) :
    ∃ completionTwo completionThree : Fin 6,
      excluded ≠ completionTwo ∧ excluded ≠ completionThree
        ∧ completionTwo ≠ completionThree
        ∧ ({first, second, circuit} : Finset (Fin 6))ᶜ
            = {excluded, completionTwo, completionThree}
        ∧ let tau := min (D.weight completionTwo) (D.weight completionThree)
          let pairGap := subsetSum D {first, second} - 1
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
              ≤ D.weight first + D.weight second + D.weight circuit := by
  classical
  obtain ⟨completionTwo, completionThree, hexcludedTwo, hexcludedThree,
      hTwoThree, hcompl, _hzeroScale⟩ :=
    exists_twoCompletions_light_or_asymmetricLorentzCollar
      D htie hprimitive hexcludedFirst hexcludedSecond hfirstSecond
      hweightExcluded hminor hcircuitFirst hcircuitSecond hcircuitBracket
      hfan hplaneLt (tau := 0) (by norm_num)
  let flat : Finset (Fin 6) := {first, second, circuit}
  have hTwoCompl : completionTwo ∈ flatᶜ := by
    rw [show flatᶜ = {excluded, completionTwo, completionThree} from hcompl]
    simp
  have hThreeCompl : completionThree ∈ flatᶜ := by
    rw [show flatᶜ = {excluded, completionTwo, completionThree} from hcompl]
    simp
  have hTwoNot := Finset.mem_compl.mp hTwoCompl
  have hThreeNot := Finset.mem_compl.mp hThreeCompl
  simp only [flat, Finset.mem_insert, Finset.mem_singleton, not_or] at hTwoNot
  simp only [flat, Finset.mem_insert, Finset.mem_singleton, not_or] at hThreeNot
  have hexcludedCircuit : excluded ≠ circuit := by
    intro heq
    rw [← heq] at hplaneLt
    nlinarith [D.weight_pos first, D.weight_pos second]
  have hdomExcluded :=
    (hfan excluded hexcludedFirst hexcludedSecond hexcludedCircuit).2
  have hdomTwo :=
    (hfan completionTwo hTwoNot.1 hTwoNot.2.1 hTwoNot.2.2).2
  have hdomThree :=
    (hfan completionThree hThreeNot.1 hThreeNot.2.1 hThreeNot.2.2).2
  let tau := min (D.weight completionTwo) (D.weight completionThree)
  have htau : 0 ≤ tau := by
    exact le_min (D.weight_pos completionTwo).le (D.weight_pos completionThree).le
  have hweightTwo : tau ≤ D.weight completionTwo := min_le_left _ _
  have hweightThree : tau ≤ D.weight completionThree := min_le_right _ _
  refine ⟨completionTwo, completionThree, hexcludedTwo, hexcludedThree,
    hTwoThree, hcompl, ?_⟩
  dsimp only
  exact circuitPlane_lorentzExcess_caps_of_firstCompletion_ge_sixth
    D htie hprimitive hfirstSecond hcircuitFirst hcircuitSecond
    hexcludedTwo hexcludedThree hTwoThree hcompl hminor hcircuitBracket
    hdomExcluded hdomTwo hdomThree htau hweightExcluded hweightTwo hweightThree

/-- **INTRINSIC COLLAR FORCES ORDINARY EUCLIDEAN MERGE.**  The leverage cap
is chosen internally as the actual maximum of the two pair leverages and the
first light completion leverage, so this theorem has no cap hypothesis. -/
theorem exists_twoCompletions_intrinsic_lorentz_and_euclideanCollar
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
    (hplaneLt : D.weight first + D.weight second + D.weight circuit < 1 / 6) :
    ∃ completionTwo completionThree : Fin 6,
      excluded ≠ completionTwo ∧ excluded ≠ completionThree
        ∧ completionTwo ≠ completionThree
        ∧ ({first, second, circuit} : Finset (Fin 6))ᶜ
            = {excluded, completionTwo, completionThree}
        ∧ let tau := min (D.weight completionTwo) (D.weight completionThree)
          let leverageCap := max (leverageOf (D.atom first))
            (max (leverageOf (D.atom second))
              (leverageOf (D.atom completionTwo)))
          let pairGap := subsetSum D {first, second} - 1
          let qExcludedTwo := D.atom excluded ⬝ᵥ
            (pairGap⁻¹ *ᵥ D.atom completionTwo)
          let qExcludedThree := D.atom excluded ⬝ᵥ
            (pairGap⁻¹ *ᵥ D.atom completionThree)
          let qTwoThree := D.atom completionTwo ⬝ᵥ
            (pairGap⁻¹ *ᵥ D.atom completionThree)
          (2 * tau ^ 3 * (qTwoThree ^ 2 - 1)
              ≤ D.weight first + D.weight second + D.weight circuit
            ∧ (tau / 36) * (qExcludedThree ^ 2 - 1)
              ≤ D.weight first + D.weight second + D.weight circuit
            ∧ (tau / 36) * (qExcludedTwo ^ 2 - 1)
              ≤ D.weight first + D.weight second + D.weight circuit
            ∧ (tau ^ 2 / 3)
                * (-(qExcludedTwo * qExcludedThree * qTwoThree) - 1)
              ≤ D.weight first + D.weight second + D.weight circuit)
            ∧ 2 * tau ^ 3
                * crossNormSq (D.atom completionTwo) (D.atom completionThree)
              ≤ 3 * leverageCap ^ 2
                * (D.weight first + D.weight second + D.weight circuit) := by
  classical
  obtain ⟨completionTwo, completionThree, hexcludedTwo, hexcludedThree,
      hTwoThree, hcompl, hcollar⟩ :=
    exists_twoCompletions_intrinsic_asymmetricLorentzCollar
      D htie hprimitive hexcludedFirst hexcludedSecond hfirstSecond
      hweightExcluded hminor hcircuitFirst hcircuitSecond hcircuitBracket
      hfan hplaneLt
  let flat : Finset (Fin 6) := {first, second, circuit}
  have hTwoCompl : completionTwo ∈ flatᶜ := by
    rw [show flatᶜ = {excluded, completionTwo, completionThree} from hcompl]
    simp
  have hThreeCompl : completionThree ∈ flatᶜ := by
    rw [show flatᶜ = {excluded, completionTwo, completionThree} from hcompl]
    simp
  have hTwoNot := Finset.mem_compl.mp hTwoCompl
  have hThreeNot := Finset.mem_compl.mp hThreeCompl
  simp only [flat, Finset.mem_insert, Finset.mem_singleton, not_or] at hTwoNot
  simp only [flat, Finset.mem_insert, Finset.mem_singleton, not_or] at hThreeNot
  have hdomTwo :=
    (hfan completionTwo hTwoNot.1 hTwoNot.2.1 hTwoNot.2.2).2
  have hdomThree :=
    (hfan completionThree hThreeNot.1 hThreeNot.2.1 hThreeNot.2.2).2
  let tau := min (D.weight completionTwo) (D.weight completionThree)
  let leverageCap := max (leverageOf (D.atom first))
    (max (leverageOf (D.atom second)) (leverageOf (D.atom completionTwo)))
  have hcapFirst : leverageOf (D.atom first) ≤ leverageCap := le_max_left _ _
  have hcapSecond : leverageOf (D.atom second) ≤ leverageCap :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hcapTwo : leverageOf (D.atom completionTwo) ≤ leverageCap :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have hcapNonneg : 0 ≤ leverageCap := by
    have hlev : 0 ≤ leverageOf (D.atom first) := by
      rw [leverageOf_eq_dotProduct]
      exact dotProduct_self_nonneg _
    exact le_trans hlev hcapFirst
  have hwedge := completionWedge_le_three_mul_leverageCap_sq_mul_invCrossExcess
    D htie hfirstSecond hTwoNot.1 hTwoNot.2.1 hThreeNot.1 hThreeNot.2.1
    hminor hdomTwo hdomThree hcapNonneg hcapFirst hcapSecond hcapTwo
  dsimp only at hcollar hwedge
  have htau : 0 ≤ tau := by
    exact le_min (D.weight_pos completionTwo).le (D.weight_pos completionThree).le
  have hcoefficient : 0 ≤ 2 * tau ^ 3 := by positivity
  have hleft : 2 * tau ^ 3
      * crossNormSq (D.atom completionTwo) (D.atom completionThree)
      ≤ 2 * tau ^ 3 * (3 * leverageCap ^ 2
        * ((D.atom completionTwo ⬝ᵥ
          ((subsetSum D {first, second} - 1)⁻¹ *ᵥ D.atom completionThree)) ^ 2
            - 1)) :=
    mul_le_mul_of_nonneg_left hwedge hcoefficient
  have hright : 2 * tau ^ 3 * (3 * leverageCap ^ 2
        * ((D.atom completionTwo ⬝ᵥ
          ((subsetSum D {first, second} - 1)⁻¹ *ᵥ D.atom completionThree)) ^ 2
            - 1))
      ≤ 3 * leverageCap ^ 2
          * (D.weight first + D.weight second + D.weight circuit) := by
    have hfactor : 0 ≤ 3 * leverageCap ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hcollar.1 hfactor]
  refine ⟨completionTwo, completionThree, hexcludedTwo, hexcludedThree,
    hTwoThree, hcompl, ?_⟩
  dsimp only
  exact ⟨hcollar, le_trans hleft hright⟩

/-- **THE SCALE-FREE PRIMITIVE-TIE ENEMY-OR-CIRCUIT ATLAS.** -/
theorem exists_oneTwentyFivePair_enemy_or_intrinsicCircuitAtlas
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
                    ∧ let tau :=
                        min (D.weight completionTwo) (D.weight completionThree)
                      let pairGap := subsetSum D {first, second} - 1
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
                            + D.weight circuit)) := by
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
      exact exists_twoCompletions_intrinsic_asymmetricLorentzCollar
        D htie hprimitive hexcludedFirst hexcludedSecond hfirstSecond
        hweightExcluded hminor hcircuitFirst hcircuitSecond hcircuitBracket
        hfan hplaneLt

end Gtz
