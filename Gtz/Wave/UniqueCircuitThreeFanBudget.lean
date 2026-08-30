/-
# The exact budget and Lorentz certificate of the unique circuit three-fan

In the circuit branch of
`exists_oneTwentyFivePair_enemy_or_uniqueCircuit_threeFan`, the other three
completions of the quantitative pair are weak dominators.  Their gap
determinants vanish at the tie.  The pair-complement determinant row therefore
has exactly one nonzero term: the circuit itself.  Thus the circuit's weighted
negative depth is the ENTIRE pair debt, not merely bounded by it.

The same three dominators instantiate the landed Lorentz product theorem
`inv_cross_reading_product_lt_neg_one`.  This module joins those two facts and
turns a formerly producerless theorem into an unconditional consumer of the
primitive-tie dichotomy.
-/
import Gtz.Wave.QuantitativePairTieDichotomy
import Gtz.Wave.PairBudgetAggregate
import Gtz.Wave.SharedPairEnemyBudgets
import Gtz.Wave.FourSetPsdLayer

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3200000

namespace Gtz

open Matrix Finset

/-- **A DEPENDENT COMPLETION IS AT LEAST AS DEEP AS ITS POSITIVE PAIR.**
If both pair atoms are heavy and their pair minor is positive, the pair gap is
positive on their plane and equals `-1` on its normal.  A dependent third atom
lies in that plane, so its negative gap determinant has magnitude at least the
pair minor.

The proof below is denominator-free.  With `W = det Gram(a,b)`, the target
quadratic is represented by a `2 x 2` form whose leading minor is
`m_ab + (l_b-1)` and whose determinant is `W*m_ab`; one completed square and
the vanishing three-vector Gram determinant finish it. -/
theorem pairGapMinor_le_neg_tripleGapDet_of_dependent
    (a b circuit : Fin 3 → ℝ)
    (ha : 1 < leverageOf a) (hb : 1 < leverageOf b)
    (hminor : 0 < pairGapMinor a b)
    (hdependent : tripleBracket a b circuit = 0) :
    pairGapMinor a b ≤ -tripleGapDet a b circuit := by
  let la := leverageOf a
  let lb := leverageOf b
  let lc := leverageOf circuit
  let p := a ⬝ᵥ b
  let q := a ⬝ᵥ circuit
  let r := b ⬝ᵥ circuit
  let minor := (la - 1) * (lb - 1) - p ^ 2
  let gramPair := la * lb - p ^ 2
  let clearedFirst := lb * q - p * r
  let clearedSecond := la * r - p * q
  let target := (la + lb - 1) * lc - q ^ 2 - r ^ 2
  let formValue := (gramPair - la) * clearedFirst ^ 2
      - 2 * p * clearedFirst * clearedSecond
      + (gramPair - lb) * clearedSecond ^ 2
  have hminorDef : minor = pairGapMinor a b := by
    simp only [minor, la, lb, p, pairGapMinor]
  have hminorPos : 0 < minor := by rw [hminorDef]; exact hminor
  have hgramPairPos : 0 < gramPair := by
    dsimp only [gramPair, minor, la, lb, p] at hminorPos ⊢
    nlinarith
  have hleadPos : 0 < gramPair - la := by
    dsimp only [gramPair, minor, la, lb, p] at hminorPos ⊢
    nlinarith
  have hdetForm :
      (gramPair - la) * (gramPair - lb) - p ^ 2 = gramPair * minor := by
    dsimp only [gramPair, minor]
    ring
  have hdetFormPos : 0 < (gramPair - la) * (gramPair - lb) - p ^ 2 := by
    rw [hdetForm]
    positivity
  have hcompleteSquare :
      (gramPair - la) * formValue
        = ((gramPair - la) * clearedFirst - p * clearedSecond) ^ 2
          + ((gramPair - la) * (gramPair - lb) - p ^ 2)
              * clearedSecond ^ 2 := by
    dsimp only [formValue]
    ring
  have hformNonneg : 0 ≤ formValue := by
    have hproductNonneg : 0 ≤ (gramPair - la) * formValue := by
      rw [hcompleteSquare]
      positivity
    by_contra hnegative
    have hformNeg : formValue < 0 := lt_of_not_ge hnegative
    have := mul_neg_of_pos_of_neg hleadPos hformNeg
    linarith
  have hgramZero : la * lb * lc + 2 * p * q * r
      - la * r ^ 2 - lb * q ^ 2 - lc * p ^ 2 = 0 := by
    have hgram := sq_tripleBracket_eq_gramDet a b circuit
    rw [hdependent] at hgram
    norm_num at hgram
    change 0 = la * lb * lc - la * r ^ 2 - lb * q ^ 2 - lc * p ^ 2
      + 2 * p * q * r at hgram
    linarith
  have hformTarget :
      formValue - gramPair ^ 2 * target
        = -gramPair * (la + lb - 1)
            * (la * lb * lc + 2 * p * q * r
              - la * r ^ 2 - lb * q ^ 2 - lc * p ^ 2) := by
    dsimp only [formValue, target, clearedFirst, clearedSecond]
    ring
  have htargetNonneg : 0 ≤ target := by
    rw [hgramZero, mul_zero] at hformTarget
    have hgramSqPos : 0 < gramPair ^ 2 := sq_pos_of_pos hgramPairPos
    nlinarith
  have hfinalIdentity :
      tripleGapDet a b circuit + pairGapMinor a b + target
        = la * lb * lc + 2 * p * q * r
            - la * r ^ 2 - lb * q ^ 2 - lc * p ^ 2 := by
    simp only [tripleGapDet, pairGapMinor]
    dsimp only [target, la, lb, lc, p, q, r]
    ring
  rw [hgramZero] at hfinalIdentity
  nlinarith

/-- **THE UNIQUE CIRCUIT PAYS THE WHOLE PAIR ROW.**  All other completions are
weak dominators and hence contribute zero determinant at the tie. -/
theorem pairBudget_eq_weight_mul_circuitGapDet_of_threeFan
    (D : WeightedDesign 6 3) (htie : IsTie D)
    {first second circuit : Fin 6}
    (hfirstSecond : first ≠ second)
    (hcircuitFirst : circuit ≠ first) (hcircuitSecond : circuit ≠ second)
    (hfan : ∀ other : Fin 6, other ≠ first → other ≠ second →
      other ≠ circuit → Dominates D {first, second, other}) :
    pairBudget D first second
      = D.weight circuit
          * tripleGapDet (D.atom first) (D.atom second) (D.atom circuit) := by
  classical
  have hrow := weighted_tripleGapDet_pairCompl' D hfirstSecond
  calc
    pairBudget D first second
        = ∑ other ∈ ({first, second} : Finset (Fin 6))ᶜ,
            D.weight other
              * tripleGapDet (D.atom first) (D.atom second) (D.atom other) :=
          hrow.symm
    _ = D.weight circuit
          * tripleGapDet (D.atom first) (D.atom second) (D.atom circuit) := by
      rw [Finset.sum_eq_single circuit]
      · intro other hotherMem hotherCircuit
        have hotherNot := Finset.mem_compl.mp hotherMem
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hotherNot
        have hdom := hfan other hotherNot.1 hotherNot.2 hotherCircuit
        have hzeroGap := gapDet_eq_zero_of_dominates_of_isTie D htie
          (card_triple_eq hfirstSecond (Ne.symm hotherNot.1)
            (Ne.symm hotherNot.2)) hdom
        have hzeroTriple :
            tripleGapDet (D.atom first) (D.atom second) (D.atom other) = 0 := by
          rw [← subsetSum_gapDet_eq_tripleGapDet D first second other
            hfirstSecond (Ne.symm hotherNot.1) (Ne.symm hotherNot.2)]
          exact hzeroGap
        rw [hzeroTriple, mul_zero]
      · simp [hcircuitFirst, hcircuitSecond]

/-- The pair debt is the positive weighted depth of the unique negative
circuit completion. -/
theorem pairGapDetDebt_eq_weight_mul_neg_circuitGapDet_of_threeFan
    (D : WeightedDesign 6 3) (htie : IsTie D)
    {first second circuit : Fin 6}
    (hfirstSecond : first ≠ second)
    (hcircuitFirst : circuit ≠ first) (hcircuitSecond : circuit ≠ second)
    (hcircuitNegative :
      (subsetSum D {first, second, circuit} - 1).det < 0)
    (hfan : ∀ other : Fin 6, other ≠ first → other ≠ second →
      other ≠ circuit → Dominates D {first, second, other}) :
    pairGapDetDebt D first second
        = D.weight circuit
            * (-tripleGapDet (D.atom first) (D.atom second) (D.atom circuit))
      ∧ 0 < pairGapDetDebt D first second := by
  have hbudget := pairBudget_eq_weight_mul_circuitGapDet_of_threeFan
    D htie hfirstSecond hcircuitFirst hcircuitSecond hfan
  have htripleNegative :
      tripleGapDet (D.atom first) (D.atom second) (D.atom circuit) < 0 := by
    rw [← subsetSum_gapDet_eq_tripleGapDet D first second circuit
      hfirstSecond (Ne.symm hcircuitFirst) (Ne.symm hcircuitSecond)]
    exact hcircuitNegative
  have hdebtBudget : pairGapDetDebt D first second = -pairBudget D first second := by
    rw [pairGapDetDebt, pairBudget]
    ring
  constructor
  · rw [hdebtBudget, hbudget]
    ring
  · rw [hdebtBudget, hbudget]
    have hweight := D.weight_pos circuit
    nlinarith

/-- The unique circuit's pair debt dominates its weight times the pair minor. -/
theorem weight_mul_pairGapMinor_le_pairGapDetDebt_of_uniqueCircuit_threeFan
    (D : WeightedDesign 6 3) (htie : IsTie D)
    (hprimitive : IsPrimitiveDesign D)
    {first second circuit : Fin 6}
    (hfirstSecond : first ≠ second)
    (hcircuitFirst : circuit ≠ first) (hcircuitSecond : circuit ≠ second)
    (hminor : 0 < pairGapMinor (D.atom first) (D.atom second))
    (hcircuitBracket :
      tripleBracket (D.atom first) (D.atom second) (D.atom circuit) = 0)
    (hcircuitNegative :
      (subsetSum D {first, second, circuit} - 1).det < 0)
    (hfan : ∀ other : Fin 6, other ≠ first → other ≠ second →
      other ≠ circuit → Dominates D {first, second, other}) :
    D.weight circuit * pairGapMinor (D.atom first) (D.atom second)
      ≤ pairGapDetDebt D first second := by
  have hheavy := allHeavy_of_isPrimitiveDesign_of_isTie_sixThree
    D hprimitive htie
  have hdepth := pairGapMinor_le_neg_tripleGapDet_of_dependent
    (D.atom first) (D.atom second) (D.atom circuit)
      (hheavy first) (hheavy second) hminor hcircuitBracket
  have hdebt :=
    (pairGapDetDebt_eq_weight_mul_neg_circuitGapDet_of_threeFan
      D htie hfirstSecond hcircuitFirst hcircuitSecond hcircuitNegative hfan).1
  rw [hdebt]
  nlinarith [D.weight_pos circuit]

/-- At the forced quantitative pair, the circuit debt is at least one
twenty-fifth of the circuit weight. -/
theorem oneTwentyFive_mul_weight_le_pairGapDetDebt_of_uniqueCircuit_threeFan
    (D : WeightedDesign 6 3) (htie : IsTie D)
    (hprimitive : IsPrimitiveDesign D)
    {first second circuit : Fin 6}
    (hfirstSecond : first ≠ second)
    (hcircuitFirst : circuit ≠ first) (hcircuitSecond : circuit ≠ second)
    (hminorFloor : (1 / 25 : ℝ) ≤
      pairGapMinor (D.atom first) (D.atom second))
    (hcircuitBracket :
      tripleBracket (D.atom first) (D.atom second) (D.atom circuit) = 0)
    (hcircuitNegative :
      (subsetSum D {first, second, circuit} - 1).det < 0)
    (hfan : ∀ other : Fin 6, other ≠ first → other ≠ second →
      other ≠ circuit → Dominates D {first, second, other}) :
    (1 / 25 : ℝ) * D.weight circuit
      ≤ pairGapDetDebt D first second := by
  have hminor : 0 < pairGapMinor (D.atom first) (D.atom second) := by
    norm_num at hminorFloor ⊢
    linarith
  have hdebt := weight_mul_pairGapMinor_le_pairGapDetDebt_of_uniqueCircuit_threeFan
    D htie hprimitive hfirstSecond hcircuitFirst hcircuitSecond hminor
      hcircuitBracket hcircuitNegative hfan
  have hweight := D.weight_pos circuit
  nlinarith

/-- **THE THREE-FAN LORENTZ PRODUCT IS STRICT.**  The three non-circuit
completions can be named so that their inverse pair-metric cross product is
strictly below `-1`. -/
theorem exists_threeFan_invCrossProduct_lt_neg_one
    (D : WeightedDesign 6 3) (htie : IsTie D)
    (hprimitive : IsPrimitiveDesign D)
    {first second circuit : Fin 6}
    (hfirstSecond : first ≠ second)
    (hcircuitFirst : circuit ≠ first) (hcircuitSecond : circuit ≠ second)
    (hminor : 0 < pairGapMinor (D.atom first) (D.atom second))
    (hfan : ∀ other : Fin 6, other ≠ first → other ≠ second →
      other ≠ circuit → Dominates D {first, second, other}) :
    ∃ completionOne completionTwo completionThree : Fin 6,
      completionOne ≠ completionTwo ∧ completionOne ≠ completionThree
        ∧ completionTwo ≠ completionThree
        ∧ completionOne ≠ first ∧ completionOne ≠ second
        ∧ completionTwo ≠ first ∧ completionTwo ≠ second
        ∧ completionThree ≠ first ∧ completionThree ≠ second
        ∧ completionOne ≠ circuit ∧ completionTwo ≠ circuit
        ∧ completionThree ≠ circuit
        ∧ Dominates D {first, second, completionOne}
        ∧ Dominates D {first, second, completionTwo}
        ∧ Dominates D {first, second, completionThree}
        ∧ (D.atom completionOne ⬝ᵥ
              ((subsetSum D {first, second} - 1)⁻¹ *ᵥ D.atom completionTwo))
            * (D.atom completionOne ⬝ᵥ
              ((subsetSum D {first, second} - 1)⁻¹ *ᵥ D.atom completionThree))
            * (D.atom completionTwo ⬝ᵥ
              ((subsetSum D {first, second} - 1)⁻¹ *ᵥ D.atom completionThree))
          < -1 := by
  classical
  let circuitSet : Finset (Fin 6) := {first, second, circuit}
  have hcircuitCard : circuitSet.card = 3 :=
    card_triple_eq hfirstSecond (Ne.symm hcircuitFirst) (Ne.symm hcircuitSecond)
  have hcomplCard : circuitSetᶜ.card = 3 := by
    rw [Finset.card_compl, hcircuitCard, Fintype.card_fin]
  obtain ⟨completionOne, completionTwo, completionThree, hOneTwo, hOneThree,
      hTwoThree, hcompl⟩ := Finset.card_eq_three.mp hcomplCard
  have hOneMem : completionOne ∈ circuitSetᶜ := by rw [hcompl]; simp
  have hTwoMem : completionTwo ∈ circuitSetᶜ := by rw [hcompl]; simp
  have hThreeMem : completionThree ∈ circuitSetᶜ := by rw [hcompl]; simp
  have hOneNot : completionOne ≠ first ∧ completionOne ≠ second
      ∧ completionOne ≠ circuit := by
    have := Finset.mem_compl.mp hOneMem
    simp only [circuitSet, Finset.mem_insert, Finset.mem_singleton, not_or] at this
    exact this
  have hTwoNot : completionTwo ≠ first ∧ completionTwo ≠ second
      ∧ completionTwo ≠ circuit := by
    have := Finset.mem_compl.mp hTwoMem
    simp only [circuitSet, Finset.mem_insert, Finset.mem_singleton, not_or] at this
    exact this
  have hThreeNot : completionThree ≠ first ∧ completionThree ≠ second
      ∧ completionThree ≠ circuit := by
    have := Finset.mem_compl.mp hThreeMem
    simp only [circuitSet, Finset.mem_insert, Finset.mem_singleton, not_or] at this
    exact this
  have hdomOne := hfan completionOne hOneNot.1 hOneNot.2.1 hOneNot.2.2
  have hdomTwo := hfan completionTwo hTwoNot.1 hTwoNot.2.1 hTwoNot.2.2
  have hdomThree := hfan completionThree hThreeNot.1 hThreeNot.2.1 hThreeNot.2.2
  have hproduct := inv_cross_reading_product_lt_neg_one D htie hprimitive
    hfirstSecond hOneNot.1 hOneNot.2.1 hTwoNot.1 hTwoNot.2.1
      hThreeNot.1 hThreeNot.2.1 hOneTwo hOneThree hTwoThree hminor
      hdomOne hdomTwo hdomThree
  exact ⟨completionOne, completionTwo, completionThree,
    hOneTwo, hOneThree, hTwoThree,
    hOneNot.1, hOneNot.2.1, hTwoNot.1, hTwoNot.2.1,
    hThreeNot.1, hThreeNot.2.1,
    hOneNot.2.2, hTwoNot.2.2, hThreeNot.2.2,
    hdomOne, hdomTwo, hdomThree, hproduct⟩

/-- **THE FULL UNIQUE-CIRCUIT CERTIFICATE.**  The circuit pays the exact pair
debt, that debt is positive, and the other three completions carry the strict
Lorentz inverse-product obstruction. -/
theorem uniqueCircuit_threeFan_budget_and_invCrossProduct
    (D : WeightedDesign 6 3) (htie : IsTie D)
    (hprimitive : IsPrimitiveDesign D)
    {first second circuit : Fin 6}
    (hfirstSecond : first ≠ second)
    (hcircuitFirst : circuit ≠ first) (hcircuitSecond : circuit ≠ second)
    (hminor : 0 < pairGapMinor (D.atom first) (D.atom second))
    (hcircuitNegative :
      (subsetSum D {first, second, circuit} - 1).det < 0)
    (hfan : ∀ other : Fin 6, other ≠ first → other ≠ second →
      other ≠ circuit → Dominates D {first, second, other}) :
    (pairGapDetDebt D first second
        = D.weight circuit
            * (-tripleGapDet (D.atom first) (D.atom second) (D.atom circuit))
      ∧ 0 < pairGapDetDebt D first second)
      ∧ ∃ completionOne completionTwo completionThree : Fin 6,
        completionOne ≠ completionTwo ∧ completionOne ≠ completionThree
          ∧ completionTwo ≠ completionThree
          ∧ (D.atom completionOne ⬝ᵥ
                ((subsetSum D {first, second} - 1)⁻¹ *ᵥ D.atom completionTwo))
              * (D.atom completionOne ⬝ᵥ
                ((subsetSum D {first, second} - 1)⁻¹ *ᵥ D.atom completionThree))
              * (D.atom completionTwo ⬝ᵥ
                ((subsetSum D {first, second} - 1)⁻¹ *ᵥ D.atom completionThree))
            < -1 := by
  refine ⟨pairGapDetDebt_eq_weight_mul_neg_circuitGapDet_of_threeFan
    D htie hfirstSecond hcircuitFirst hcircuitSecond hcircuitNegative hfan, ?_⟩
  obtain ⟨one, two, three, honeTwo, honeThree, htwoThree, -, -, -, -, -, -, -,
      -, -, -, -, -, hproduct⟩ :=
    exists_threeFan_invCrossProduct_lt_neg_one D htie hprimitive
      hfirstSecond hcircuitFirst hcircuitSecond hminor hfan
  exact ⟨one, two, three, honeTwo, honeThree, htwoThree, hproduct⟩

end Gtz
