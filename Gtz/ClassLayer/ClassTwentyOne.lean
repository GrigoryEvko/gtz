/-
# The class `21`: the sandwich, four fences and the twin form of the hinge

The class `21` is `Delta(P4)`. In the representative word `21` the edge `{0, 5}` is the only
fully coherent edge, the TWIN EDGE. The negative pairings of the four fences of this module are
the three edges of the path `4-1-2-3`. The module `Gtz.ClassLayer.LinkClassReduction` gives the
class statement `Gtz.ClassDominatorStatement 21` and the per-class reduction. This module gives
the part that is special to the class `21`.

## The sandwich

`Gtz.classTwentyOne_sandwich` puts three results of the class layer together at `21`. The first
two results make this chain:

    `NoPrimitivePinnedTieOnClass 21 → ClassDominatorStatement 21 → NoAvoidingTieOnClass 21`.

The third result is the equivalence of the class statement and its blocked form
`Gtz.BlockedClassDominatorStatement 21`. The first arrow is the drain at a fixed chart. The second
arrow is the exit direction of an avoiding tie at a fixed chart.

The duality of `Gtz.Reduction.PinnedAvoidingDuality` interchanges the two shapes, but it does not
keep the class. The chart of the sharp dual changes with the weights. A measurement (not a proof)
agrees: at 300 of 300 random class-21 charts the class of the sharp dual changes with the weights,
and each of the eight classes occurs.

## The four fences

Each fence is an exact rational design in the blocked stratum at mass one. Each fence has the link
word `21` and fifteen nonzero pairings. Each fence makes one selector rule of the class false. No
fence is a counterexample to the conjecture, because each fence has a strict dominator.

1. `Gtz.not_blockedStrongCoherentEdgeDominatorOnClass_21`. At `Gtz.class21EdgeFenceDesign` the
   twin edge `{0, 5}` is strong: its two atoms are heavy, and its pair minor is positive
   (approximately `0.0926`). The four triples through the edge have negative gap determinants,
   and none of them dominates. The triple `{0, 3, 4}` dominates strictly. The integer directions
   are `(10,0,-29)`, `(16,18,-13)`, `(2,-18,-19)`, `(-16,27,-6)`, `(-28,-12,-10)`, `(-15,7,-10)`,
   and the design weights are `(6/25, 23/100, 3/25, 2/25, 3/25, 21/100)`.
2. `Gtz.not_blockedTopOneDominatorOnClass_21`. At `Gtz.class21TopFenceDesign` the triple
   `{0, 2, 5}` has the largest chart-unit gap determinant, but its three pair minors are
   negative. The second triple `{3, 4, 5}` dominates strictly. The integer directions are
   `(-7,-2,1)`, `(-4,5,10)`, `(-9,0,-5)`, `(2,-7,10)`, `(1,-12,-3)`, `(-8,-3,2)`, and the design
   weights are `(1/4, 1/100, 7/20, 7/100, 1/50, 3/10)`.
3. `Gtz.not_blockedTopTwoDominatorOnClass_21`. At `Gtz.class21TopTwoFenceDesign` the two largest
   chart-unit gap determinants are at `{0, 1, 5}` and `{0, 3, 5}`. The two triples contain the
   weak twin edge `{0, 5}` (pair minor approximately `-1.02`), and each other triple has a
   strictly smaller value. The dominators contain the two light atoms `2` and `4`. Their weight
   is `3/1000`, and their share is near the blocked cap `2/3`. Their small weights make their
   chart-unit values small.
4. `Gtz.not_blockedHeavyTopOneDominatorOnClass_21` and
   `Gtz.not_blockedStrongEdgeTopOneDominatorOnClass_21`. The determinant order is also false
   after the two natural gates. At `Gtz.class21HeavyFenceDesign` every atom is heavy (leverages
   from approximately `1.051` to `133.5`), and the twin edge `{0, 5}` is strong (pair minor
   approximately `1.25`). The triple `{0, 1, 3}` has the largest chart-unit gap determinant
   (approximately `0.000816`), but its three pair minors are negative. The second triple
   `{1, 2, 4}` (approximately `0.000810`) dominates strictly. The integer directions are
   `(8450,0,-15005)`, `(9433,-16651,-11245)`, `(-21145,-2189,-12207)`, `(10701,6617,-15758)`,
   `(518,23872,-5547)`, `(-13332,-2071,-10969)`, and the design weights are
   `(31339/100000, 6829/20000, 1/200, 4127/12500, 1/200, 1/200)`.

The chart-unit gap determinant `Gtz.class21TripleChartGapDet D x y z` of a triple is the product
`t_x t_y t_z` of the weights times the gap determinant in leverage units.
`Gtz.weightedTripleDet_weight_eq_class21TripleChartGapDet` shows that it is the chart determinant
`det (P - diag t)[C]` of `Gtz.Reduction.CanonicalStress`. The module
`Gtz.Wave.ClassTwentyOneBlockedKill` has one more class-21 fence: `Gtz.class21KillDesign` makes
the coherent-edge-free rule false.

## The twin form of the hinge

A triangle through a parallel pair is coherent (`Gtz.tripleParity_eq_one_of_parallel`). The only
fully coherent edge of the word `21` is `{0, 5}` (`Gtz.exists_incoherent_completion_21`). Then a
parallel pair of a class-21 design with fifteen nonzero pairings is its twin edge
(`Gtz.parallel_pair_eq_twin_of_relabel_21`). `Gtz.hingeOnClass_21_iff_twinParallelTie`: the
per-class hinge `Gtz.HingeOnClass 21` is equivalent to the statement that each such tie has
parallel twins (`Gtz.TwinParallelTieOnClassTwentyOne`).

## What is NOT claimed

Nothing here proves the class statement. The fences show that these signals do not name a
dominator in class `21`:

- The sign of the pair minor of the fully coherent edge
- The largest chart-unit gap determinant
- The two largest chart-unit gap determinants
- The largest chart-unit gap determinant of the heavy triples
- The largest chart-unit gap determinant at a strong twin edge.
-/
import Mathlib
import Gtz.ClassLayer.LinkClassReduction
import Gtz.Wave.ClassTwentyOneBlockedKill
import Gtz.Reduction.CanonicalStress
import Gtz.Design.LeverageBound

set_option maxHeartbeats 3200000

namespace Gtz

open Matrix

/-! ## 1. The sandwich -/

/-- **THE CLASS-21 SANDWICH.**  If no primitive tie of class `21` with fifteen nonzero pairings is
pinned, the class-21 statement is true.  If the class-21 statement is true, no avoiding tie of
class `21` has fifteen nonzero pairings.  The class-21 statement is equivalent to its blocked
form. -/
theorem classTwentyOne_sandwich :
    (NoPrimitivePinnedTieOnClass 21 → ClassDominatorStatement 21)
      ∧ (ClassDominatorStatement 21 → NoAvoidingTieOnClass 21)
      ∧ (ClassDominatorStatement 21 ↔ BlockedClassDominatorStatement 21) :=
  ⟨classDominatorStatement_of_noPrimitivePinnedTieOnClass 21,
    noAvoidingTieOnClass_of_classDominatorStatement 21, classDominatorStatement_iff_blocked 21⟩

/-! ## 2. The first fence: a strong fully coherent edge does not name a dominator -/

/- The local simp set reads index five of a six-entry table through `Gtz.foilCons6_5`, as in
`Gtz.Wave.ClassTwentyOneBlockedKill`. -/
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three Matrix.cons_val_four
  foilCons6_5

/-- The six integer directions of the class-21 edge fence. -/
noncomputable def class21EdgeFenceRay : Fin 6 → (Fin 3 → ℝ) :=
  ![![10, 0, -29], ![16, 18, -13], ![2, -18, -19], ![-16, 27, -6], ![-28, -12, -10],
    ![-15, 7, -10]]

/-- The frame weights of the class-21 edge fence.  They are the only solution of the six linear
equations `sum w_c h_c h_c^T = I`. -/
noncomputable def class21EdgeFenceWeight : Fin 6 → ℝ :=
  ![20930985733 / 34281211684302, 13868437343 / 22854141122868,
    8113288765 / 12465895157928, 338152601 / 519412298247,
    108521574857 / 182833128982944, 420353016 / 634837253413]

/-- The design weights of the class-21 edge fence.  Their sum is one. -/
noncomputable def class21EdgeFenceScale : Fin 6 → ℝ :=
  ![6 / 25, 23 / 100, 3 / 25, 2 / 25, 3 / 25, 21 / 100]

/-- The atom factor of a slot of the class-21 edge fence: its frame weight divided by its design
weight. -/
noncomputable def class21EdgeFenceRho (slot : Fin 6) : ℝ :=
  class21EdgeFenceWeight slot / class21EdgeFenceScale slot

/-- The fifteen pairing signs of the class-21 edge fence.  An entry is `true` where the integer
pairing is negative.  The negative pairings are `{1,2}`, `{1,4}` and `{2,3}`, the three edges of
the path `4-1-2-3`. -/
def class21EdgeFenceNeg : Fin 6 → Fin 6 → Bool :=
  ![![false, false, false, false, false, false],
    ![false, false, true, false, true, false],
    ![false, true, false, true, false, false],
    ![false, false, true, false, false, false],
    ![false, true, false, false, false, false],
    ![false, false, false, false, false, false]]

/-- Every frame weight of the class-21 edge fence is positive. -/
theorem class21EdgeFenceWeight_pos : ∀ slot, 0 < class21EdgeFenceWeight slot := by
  intro slot
  fin_cases slot <;> norm_num [class21EdgeFenceWeight]

/-- Every design weight of the class-21 edge fence is positive. -/
theorem class21EdgeFenceScale_pos : ∀ slot, 0 < class21EdgeFenceScale slot := by
  intro slot
  fin_cases slot <;> norm_num [class21EdgeFenceScale]

/-- The sum of the design weights of the class-21 edge fence is one. -/
theorem class21EdgeFenceScale_sum : (∑ slot, class21EdgeFenceScale slot) = 1 := by
  simp [class21EdgeFenceScale, Fin.sum_univ_six]
  norm_num

/-- Every atom factor of the class-21 edge fence is positive. -/
theorem class21EdgeFenceRho_pos : ∀ slot, 0 < class21EdgeFenceRho slot :=
  fun slot => div_pos (class21EdgeFenceWeight_pos slot) (class21EdgeFenceScale_pos slot)

/-- Every atom factor of the class-21 edge fence is nonnegative. -/
theorem class21EdgeFenceRho_nonneg : ∀ slot, 0 ≤ class21EdgeFenceRho slot :=
  fun slot => (class21EdgeFenceRho_pos slot).le

/-- **THE FRAME IDENTITY OF THE CLASS-21 EDGE FENCE**, in matrix form. -/
theorem class21EdgeFence_parseval :
    (∑ slot, class21EdgeFenceWeight slot • atomMatrix (class21EdgeFenceRay slot)) = 1 := by
  ext rowIndex colIndex
  simp only [Matrix.sum_apply, Matrix.smul_apply, atomMatrix, Matrix.vecMulVec_apply,
    Fin.sum_univ_six, smul_eq_mul, class21EdgeFenceRay, class21EdgeFenceWeight,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val, Matrix.tail_cons]
  fin_cases rowIndex <;> fin_cases colIndex <;> norm_num [Matrix.one_apply]

/-- **THE CLASS-21 EDGE FENCE AS A WEIGHTED DESIGN.**  Each atom is its direction times the square
root of its atom factor.  The weights are the design weights. -/
noncomputable def class21EdgeFenceDesign : WeightedDesign 6 3 where
  atom := sqrtFrame class21EdgeFenceRho class21EdgeFenceRay
  weight := class21EdgeFenceScale
  weight_pos := class21EdgeFenceScale_pos
  weight_sum_one := class21EdgeFenceScale_sum
  isParseval := by
    have hatom : ∀ slot, atomMatrix (sqrtFrame class21EdgeFenceRho class21EdgeFenceRay slot)
        = class21EdgeFenceRho slot • atomMatrix (class21EdgeFenceRay slot) :=
      fun slot => atomMatrix_sqrtFrame class21EdgeFenceRho class21EdgeFenceRay slot
        (class21EdgeFenceRho_nonneg slot)
    have hcancel : ∀ slot,
        class21EdgeFenceScale slot * class21EdgeFenceRho slot = class21EdgeFenceWeight slot :=
      fun slot => by
        rw [class21EdgeFenceRho, mul_comm]
        exact div_mul_cancel₀ _ (class21EdgeFenceScale_pos slot).ne'
    simp only [hatom, smul_smul, hcancel]
    exact class21EdgeFence_parseval

/-- The leverage of an atom of the class-21 edge fence is its atom factor times the leverage of
its direction. -/
theorem class21EdgeFenceDesign_leverage (slot : Fin 6) :
    leverageOf (class21EdgeFenceDesign.atom slot)
      = class21EdgeFenceRho slot * leverageOf (class21EdgeFenceRay slot) :=
  leverageOf_sqrtFrame class21EdgeFenceRho class21EdgeFenceRay slot
    (class21EdgeFenceRho_nonneg slot)

/-- The pairing of two atoms of the class-21 edge fence is the product of the two square roots of
the atom factors and the integer pairing. -/
theorem class21EdgeFenceDesign_dot (slotOne slotTwo : Fin 6) :
    class21EdgeFenceDesign.atom slotOne ⬝ᵥ class21EdgeFenceDesign.atom slotTwo
      = Real.sqrt (class21EdgeFenceRho slotOne) * Real.sqrt (class21EdgeFenceRho slotTwo)
        * (class21EdgeFenceRay slotOne ⬝ᵥ class21EdgeFenceRay slotTwo) :=
  sqrtFrame_dotProduct_sqrtFrame class21EdgeFenceRho class21EdgeFenceRay slotOne slotTwo

/-- The share of an atom of the class-21 edge fence is its frame weight times the leverage of its
direction. -/
theorem class21EdgeFenceDesign_atomShare (slot : Fin 6) :
    atomShare class21EdgeFenceDesign slot
      = class21EdgeFenceWeight slot * leverageOf (class21EdgeFenceRay slot) := by
  rw [atomShare, class21EdgeFenceDesign_leverage]
  show class21EdgeFenceScale slot * (class21EdgeFenceRho slot
      * leverageOf (class21EdgeFenceRay slot)) = _
  rw [class21EdgeFenceRho, div_mul_eq_mul_div, mul_div_assoc']
  exact mul_div_cancel_left₀ _ (class21EdgeFenceScale_pos slot).ne'

/-- The pair minor of two atoms of the class-21 edge fence is rational in the atom factors and the
directions. -/
theorem class21EdgeFenceDesign_pairGapMinor (slotOne slotTwo : Fin 6) :
    pairGapMinor (class21EdgeFenceDesign.atom slotOne) (class21EdgeFenceDesign.atom slotTwo)
      = (class21EdgeFenceRho slotOne * leverageOf (class21EdgeFenceRay slotOne) - 1)
          * (class21EdgeFenceRho slotTwo * leverageOf (class21EdgeFenceRay slotTwo) - 1)
        - class21EdgeFenceRho slotOne * class21EdgeFenceRho slotTwo
          * (class21EdgeFenceRay slotOne ⬝ᵥ class21EdgeFenceRay slotTwo) ^ 2 := by
  rw [pairGapMinor, class21EdgeFenceDesign_leverage, class21EdgeFenceDesign_leverage,
    class21EdgeFenceDesign_dot, mul_pow, mul_pow,
    Real.sq_sqrt (class21EdgeFenceRho_nonneg slotOne),
    Real.sq_sqrt (class21EdgeFenceRho_nonneg slotTwo)]

/-- The gap determinant of three atoms of the class-21 edge fence is rational.  The square roots of
the atom factors occur only as squares: in the squared pairings and in the triangle product. -/
theorem class21EdgeFenceDesign_tripleGapDet (first second third : Fin 6) :
    tripleGapDet (class21EdgeFenceDesign.atom first) (class21EdgeFenceDesign.atom second)
        (class21EdgeFenceDesign.atom third)
      = (class21EdgeFenceRho first * leverageOf (class21EdgeFenceRay first) - 1)
          * (class21EdgeFenceRho second * leverageOf (class21EdgeFenceRay second) - 1)
          * (class21EdgeFenceRho third * leverageOf (class21EdgeFenceRay third) - 1)
        - (class21EdgeFenceRho first * leverageOf (class21EdgeFenceRay first) - 1)
          * (class21EdgeFenceRho second * class21EdgeFenceRho third
            * (class21EdgeFenceRay second ⬝ᵥ class21EdgeFenceRay third) ^ 2)
        - (class21EdgeFenceRho second * leverageOf (class21EdgeFenceRay second) - 1)
          * (class21EdgeFenceRho first * class21EdgeFenceRho third
            * (class21EdgeFenceRay first ⬝ᵥ class21EdgeFenceRay third) ^ 2)
        - (class21EdgeFenceRho third * leverageOf (class21EdgeFenceRay third) - 1)
          * (class21EdgeFenceRho first * class21EdgeFenceRho second
            * (class21EdgeFenceRay first ⬝ᵥ class21EdgeFenceRay second) ^ 2)
        + 2 * (class21EdgeFenceRho first * class21EdgeFenceRho second
            * class21EdgeFenceRho third)
          * ((class21EdgeFenceRay first ⬝ᵥ class21EdgeFenceRay second)
            * (class21EdgeFenceRay first ⬝ᵥ class21EdgeFenceRay third)
            * (class21EdgeFenceRay second ⬝ᵥ class21EdgeFenceRay third)) := by
  rw [tripleGapDet, class21EdgeFenceDesign_leverage, class21EdgeFenceDesign_leverage,
    class21EdgeFenceDesign_leverage, class21EdgeFenceDesign_dot, class21EdgeFenceDesign_dot,
    class21EdgeFenceDesign_dot]
  have hfirst := Real.mul_self_sqrt (class21EdgeFenceRho_nonneg first)
  have hsecond := Real.mul_self_sqrt (class21EdgeFenceRho_nonneg second)
  have hthird := Real.mul_self_sqrt (class21EdgeFenceRho_nonneg third)
  set rootFirst := Real.sqrt (class21EdgeFenceRho first)
  set rootSecond := Real.sqrt (class21EdgeFenceRho second)
  set rootThird := Real.sqrt (class21EdgeFenceRho third)
  rw [← hfirst, ← hsecond, ← hthird]
  ring

/-- **THE CLASS-21 EDGE FENCE IS BLOCKED AT MASS ONE.**  Every atom has `3 s_c ≤ 2 + t_c`.  The
slacks are between approximately `0.086` and `1.47`. -/
theorem class21EdgeFenceDesign_blocked : ∀ slot,
    3 * atomShare class21EdgeFenceDesign slot ≤ 2 + class21EdgeFenceDesign.weight slot := by
  intro slot
  rw [class21EdgeFenceDesign_atomShare]
  show _ ≤ 2 + class21EdgeFenceScale slot
  fin_cases slot <;>
    norm_num [class21EdgeFenceWeight, class21EdgeFenceScale, class21EdgeFenceRay, leverageOf,
      Fin.sum_univ_three]

/-- The edge sign of two atoms of the class-21 edge fence is the sign of their integer pairing. -/
theorem class21EdgeFenceDesign_edgeSign (slotOne slotTwo : Fin 6) :
    edgeSign class21EdgeFenceDesign slotOne slotTwo
      = if class21EdgeFenceNeg slotOne slotTwo then -1 else 1 := by
  have hpos : 0 < Real.sqrt (class21EdgeFenceRho slotOne)
      * Real.sqrt (class21EdgeFenceRho slotTwo) :=
    mul_pos (Real.sqrt_pos.mpr (class21EdgeFenceRho_pos slotOne))
      (Real.sqrt_pos.mpr (class21EdgeFenceRho_pos slotTwo))
  have hiff : (0 ≤ atomPairing class21EdgeFenceDesign slotOne slotTwo)
      ↔ 0 ≤ class21EdgeFenceRay slotOne ⬝ᵥ class21EdgeFenceRay slotTwo := by
    rw [atomPairing, class21EdgeFenceDesign_dot]
    exact mul_nonneg_iff_of_pos_left hpos
  rw [edgeSign]
  by_cases hsign : 0 ≤ class21EdgeFenceRay slotOne ⬝ᵥ class21EdgeFenceRay slotTwo
  · have hpair : 0 ≤ atomPairing class21EdgeFenceDesign slotOne slotTwo := hiff.mpr hsign
    simp only [hpair, ↓reduceIte]
    revert hsign
    fin_cases slotOne <;> fin_cases slotTwo <;>
      norm_num [class21EdgeFenceRay, class21EdgeFenceNeg, dotProduct, Fin.sum_univ_three]
  · have hpair : ¬ 0 ≤ atomPairing class21EdgeFenceDesign slotOne slotTwo :=
      fun h => hsign (hiff.mp h)
    simp only [hpair, ↓reduceIte]
    revert hsign
    fin_cases slotOne <;> fin_cases slotTwo <;>
      norm_num [class21EdgeFenceRay, class21EdgeFenceNeg, dotProduct, Fin.sum_univ_three]

/-- **THE LINK WORD OF THE CLASS-21 EDGE FENCE IS THE REPRESENTATIVE `21`.** -/
theorem class21EdgeFenceDesign_linkWordOf : linkWordOf class21EdgeFenceDesign = 21 := by
  rw [linkWordOf_eq_packTenBits_of_negTable class21EdgeFenceDesign class21EdgeFenceNeg
    class21EdgeFenceDesign_edgeSign]
  decide

/-- The class-21 edge fence is in the class of `21`. -/
theorem class21EdgeFenceDesign_inLinkClass : InLinkClass 21 class21EdgeFenceDesign :=
  ⟨1, by rw [linkWordOf_relabelDesign, class21EdgeFenceDesign_linkWordOf]; decide⟩

/-- No pairing of two different atoms of the class-21 edge fence is zero. -/
theorem class21EdgeFenceDesign_atomPairing_ne_zero (slotOne slotTwo : Fin 6)
    (hne : slotOne ≠ slotTwo) : atomPairing class21EdgeFenceDesign slotOne slotTwo ≠ 0 := by
  rw [atomPairing, class21EdgeFenceDesign_dot]
  refine mul_ne_zero (mul_ne_zero (Real.sqrt_pos.mpr (class21EdgeFenceRho_pos slotOne)).ne'
    (Real.sqrt_pos.mpr (class21EdgeFenceRho_pos slotTwo)).ne') ?_
  fin_cases slotOne <;> fin_cases slotTwo <;>
    first
      | exact absurd rfl hne
      | norm_num [class21EdgeFenceRay, dotProduct, Fin.sum_univ_three]

/-- **THE EDGE `{0, 5}` OF THE CLASS-21 EDGE FENCE IS FULLY COHERENT.** -/
theorem class21EdgeFenceDesign_edge_coherent :
    ∀ other : Fin 6, other ≠ 0 → other ≠ 5 → tripleParity class21EdgeFenceDesign 0 5 other = 1 := by
  intro other hzero hfive
  simp only [tripleParity, class21EdgeFenceDesign_edgeSign]
  fin_cases other <;> first
    | exact absurd rfl hzero
    | exact absurd rfl hfive
    | norm_num [class21EdgeFenceNeg]

/-- **THE EDGE `{0, 5}` IS STRONG.**  The two atoms are heavy, and the pair minor is positive
(approximately `0.0926`). -/
theorem class21EdgeFenceDesign_edge_strong :
    1 < leverageOf (class21EdgeFenceDesign.atom 0) ∧ 1 < leverageOf (class21EdgeFenceDesign.atom 5)
      ∧ 0 < pairGapMinor (class21EdgeFenceDesign.atom 0) (class21EdgeFenceDesign.atom 5) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [class21EdgeFenceDesign_leverage]
    norm_num [class21EdgeFenceRho, class21EdgeFenceWeight, class21EdgeFenceScale,
      class21EdgeFenceRay, leverageOf, Fin.sum_univ_three]
  · rw [class21EdgeFenceDesign_leverage]
    norm_num [class21EdgeFenceRho, class21EdgeFenceWeight, class21EdgeFenceScale,
      class21EdgeFenceRay, leverageOf, Fin.sum_univ_three]
  · rw [class21EdgeFenceDesign_pairGapMinor]
    norm_num [class21EdgeFenceRho, class21EdgeFenceWeight, class21EdgeFenceScale,
      class21EdgeFenceRay, leverageOf, dotProduct, Fin.sum_univ_three]

/-- **NO TRIPLE THROUGH THE EDGE `{0, 5}` DOMINATES.**  Each of the four triples has a negative gap
determinant. -/
theorem class21EdgeFenceDesign_not_dominates_through (other : Fin 6) (hzero : other ≠ 0)
    (hfive : other ≠ 5) :
    ¬ Dominates class21EdgeFenceDesign ({0, 5, other} : Finset (Fin 6)) := by
  refine not_dominates_of_tripleGapDet_neg class21EdgeFenceDesign 0 5 other (by decide)
    (Ne.symm hzero) (Ne.symm hfive) ?_
  rw [class21EdgeFenceDesign_tripleGapDet]
  fin_cases other <;> first
    | exact absurd rfl hzero
    | exact absurd rfl hfive
    | norm_num [class21EdgeFenceRho, class21EdgeFenceWeight, class21EdgeFenceScale,
        class21EdgeFenceRay, leverageOf, dotProduct, Fin.sum_univ_three]

/-- The triple `{0, 3, 4}` of the class-21 edge fence dominates strictly.  The fence is not a
counterexample to the conjecture. -/
theorem class21EdgeFenceDesign_posDef_034 :
    (subsetSum class21EdgeFenceDesign {0, 3, 4} - 1).PosDef := by
  refine (subsetSum_posDef_iff_pairVocabulary class21EdgeFenceDesign 0 3 4 (by decide)
    (by decide) (by decide)).mpr ⟨?_, ?_, ?_⟩
  · rw [class21EdgeFenceDesign_leverage]
    norm_num [class21EdgeFenceRho, class21EdgeFenceWeight, class21EdgeFenceScale,
      class21EdgeFenceRay, leverageOf, Fin.sum_univ_three]
  · rw [class21EdgeFenceDesign_pairGapMinor]
    norm_num [class21EdgeFenceRho, class21EdgeFenceWeight, class21EdgeFenceScale,
      class21EdgeFenceRay, leverageOf, dotProduct, Fin.sum_univ_three]
  · rw [class21EdgeFenceDesign_tripleGapDet]
    norm_num [class21EdgeFenceRho, class21EdgeFenceWeight, class21EdgeFenceScale,
      class21EdgeFenceRay, leverageOf, dotProduct, Fin.sum_univ_three]

/-- **THE STRONG-EDGE RULE ON A CLASS, IN THE BLOCKED STRATUM.**  The rule is applicable to the
blocked designs of the class with fifteen nonzero pairings.  At such a design, a fully coherent
edge with two heavy atoms and a positive pair minor is in a dominating triple.  The Prop is FALSE
at `21` (`Gtz.not_blockedStrongCoherentEdgeDominatorOnClass_21`). -/
def BlockedStrongCoherentEdgeDominatorOnClass (representative : ℕ) : Prop :=
  ∀ D : WeightedDesign 6 3,
    (∀ slot, 3 * atomShare D slot ≤ 2 + D.weight slot) →
    (∀ c d : Fin 6, c ≠ d → atomPairing D c d ≠ 0) →
    InLinkClass representative D →
    ∀ first second : Fin 6, first ≠ second →
      (∀ other : Fin 6, other ≠ first → other ≠ second →
        tripleParity D first second other = 1) →
      1 < leverageOf (D.atom first) → 1 < leverageOf (D.atom second) →
      0 < pairGapMinor (D.atom first) (D.atom second) →
      ∃ other : Fin 6, other ≠ first ∧ other ≠ second
        ∧ Dominates D ({first, second, other} : Finset (Fin 6))

/-- **THE STRONG-EDGE RULE IS FALSE IN CLASS 21.**  At the class-21 edge fence the fully coherent
edge `{0, 5}` is strong, and no triple through it dominates. -/
theorem not_blockedStrongCoherentEdgeDominatorOnClass_21 :
    ¬ BlockedStrongCoherentEdgeDominatorOnClass 21 := by
  intro hrule
  obtain ⟨hlevZero, hlevFive, hminor⟩ := class21EdgeFenceDesign_edge_strong
  obtain ⟨other, hzero, hfive, hdom⟩ := hrule class21EdgeFenceDesign
    class21EdgeFenceDesign_blocked class21EdgeFenceDesign_atomPairing_ne_zero
    class21EdgeFenceDesign_inLinkClass 0 5 (by decide) class21EdgeFenceDesign_edge_coherent
    hlevZero hlevFive hminor
  exact class21EdgeFenceDesign_not_dominates_through other hzero hfive hdom

/-! ## 3. The determinant selectors: TOP1 and TOP2 are false in class 21 -/

/-- The CHART-UNIT gap determinant of a triple of a design: the product `t_x t_y t_z` of the
weights times the gap determinant in leverage units.  It is the determinant `det (P - diag t)[C]`
of the chart (`Gtz.weightedTripleDet_weight_eq_class21TripleChartGapDet`).  The selector rules of
this module read it. -/
noncomputable def class21TripleChartGapDet (D : WeightedDesign 6 3) (x y z : Fin 6) : ℝ :=
  D.weight x * D.weight y * D.weight z * tripleGapDet (D.atom x) (D.atom y) (D.atom z)

/-- **THE CHART-UNIT GAP DETERMINANT IS THE CHART DETERMINANT.**  In each term of the expansion,
the square roots of the weights occur only as squares. -/
theorem weightedTripleDet_weight_eq_class21TripleChartGapDet (D : WeightedDesign 6 3)
    {a b c : Fin 6} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    weightedTripleDet D D.weight {a, b, c} = class21TripleChartGapDet D a b c := by
  rw [weightedTripleDet_triple D D.weight hab hac hbc, Matrix.det_fin_three]
  simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.diagonal_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons, hab, hac, hbc, Ne.symm hab, Ne.symm hac, Ne.symm hbc, ite_true, ite_false,
    projectionOfDesign_apply, sub_zero]
  rw [class21TripleChartGapDet, tripleGapDet, leverageOf_eq_dotProduct, leverageOf_eq_dotProduct,
    leverageOf_eq_dotProduct, dotProduct_comm (D.atom b) (D.atom a),
    dotProduct_comm (D.atom c) (D.atom a), dotProduct_comm (D.atom c) (D.atom b)]
  have ha := Real.mul_self_sqrt (D.weight_pos a).le
  have hb := Real.mul_self_sqrt (D.weight_pos b).le
  have hc := Real.mul_self_sqrt (D.weight_pos c).le
  set rootA := Real.sqrt (D.weight a)
  set rootB := Real.sqrt (D.weight b)
  set rootC := Real.sqrt (D.weight c)
  rw [← ha, ← hb, ← hc]
  ring

/-- **TOP1 ON A CLASS, IN THE BLOCKED STRATUM.**  At each blocked design of the class with fifteen
nonzero pairings, a triple with the largest chart-unit gap determinant dominates.  The Prop is
FALSE at `21` (`Gtz.not_blockedTopOneDominatorOnClass_21`). -/
def BlockedTopOneDominatorOnClass (representative : ℕ) : Prop :=
  ∀ D : WeightedDesign 6 3,
    (∀ slot, 3 * atomShare D slot ≤ 2 + D.weight slot) →
    (∀ c d : Fin 6, c ≠ d → atomPairing D c d ≠ 0) →
    InLinkClass representative D →
    ∀ first second third : Fin 6, first < second → second < third →
      (∀ x y z : Fin 6, x < y → y < z →
        class21TripleChartGapDet D x y z ≤ class21TripleChartGapDet D first second third) →
      Dominates D ({first, second, third} : Finset (Fin 6))

/-- **TOP2 ON A CLASS, IN THE BLOCKED STRATUM, IN A FORM THAT IGNORES TIE-BREAKS.**  The rule is
applicable to the blocked designs of the class with fifteen nonzero pairings.  The triple `A` has
the largest chart-unit gap determinant.  The triple `B` has the largest chart-unit gap determinant
of the other triples.  Then a triple with a chart-unit gap determinant of at least that of `B`
dominates.

When the order of the two largest values is strict, this triple is `A` or `B`.  When some triples
have equal top values, each of them can give the conclusion.  The Prop is FALSE at `21`
(`Gtz.not_blockedTopTwoDominatorOnClass_21`). -/
def BlockedTopTwoDominatorOnClass (representative : ℕ) : Prop :=
  ∀ D : WeightedDesign 6 3,
    (∀ slot, 3 * atomShare D slot ≤ 2 + D.weight slot) →
    (∀ c d : Fin 6, c ≠ d → atomPairing D c d ≠ 0) →
    InLinkClass representative D →
    ∀ a1 a2 a3 b1 b2 b3 : Fin 6, a1 < a2 → a2 < a3 → b1 < b2 → b2 < b3 →
      (a1, a2, a3) ≠ (b1, b2, b3) →
      (∀ x y z : Fin 6, x < y → y < z →
        class21TripleChartGapDet D x y z ≤ class21TripleChartGapDet D a1 a2 a3) →
      (∀ x y z : Fin 6, x < y → y < z → (x, y, z) ≠ (a1, a2, a3) →
        class21TripleChartGapDet D x y z ≤ class21TripleChartGapDet D b1 b2 b3) →
      ∃ x y z : Fin 6, x < y ∧ y < z
        ∧ class21TripleChartGapDet D b1 b2 b3 ≤ class21TripleChartGapDet D x y z
        ∧ Dominates D ({x, y, z} : Finset (Fin 6))

/-- TOP2 is weaker than TOP1 on every class. -/
theorem blockedTopTwoDominatorOnClass_of_blockedTopOne (representative : ℕ)
    (htop : BlockedTopOneDominatorOnClass representative) :
    BlockedTopTwoDominatorOnClass representative :=
  fun D hblocked hnonzero hin a1 a2 a3 b1 b2 b3 ha12 ha23 hb12 hb23 _ hmax _ =>
    ⟨a1, a2, a3, ha12, ha23, hmax b1 b2 b3 hb12 hb23,
      htop D hblocked hnonzero hin a1 a2 a3 ha12 ha23 hmax⟩

/-- The six integer directions of the class-21 TOP1 fence. -/
noncomputable def class21TopFenceRay : Fin 6 → (Fin 3 → ℝ) :=
  ![![-7, -2, 1], ![-4, 5, 10], ![-9, 0, -5], ![2, -7, 10], ![1, -12, -3], ![-8, -3, 2]]

/-- The frame weights of the class-21 TOP1 fence. -/
noncomputable def class21TopFenceWeight : Fin 6 → ℝ :=
  ![805 / 170348, 89 / 23020, 7409 / 1703480, 375 / 85174, 16187 / 3747656, 263 / 50644]

/-- The design weights of the class-21 TOP1 fence.  Their sum is one. -/
noncomputable def class21TopFenceScale : Fin 6 → ℝ :=
  ![1 / 4, 1 / 100, 7 / 20, 7 / 100, 1 / 50, 3 / 10]

/-- The atom factor of a slot of the TOP1 fence: its frame weight divided by its design
weight. -/
noncomputable def class21TopFenceRho (slot : Fin 6) : ℝ :=
  class21TopFenceWeight slot / class21TopFenceScale slot

/-- Every frame weight of the TOP1 fence is positive. -/
theorem class21TopFenceWeight_pos : ∀ slot, 0 < class21TopFenceWeight slot := by
  intro slot
  fin_cases slot <;> norm_num [class21TopFenceWeight]

/-- Every design weight of the TOP1 fence is positive. -/
theorem class21TopFenceScale_pos : ∀ slot, 0 < class21TopFenceScale slot := by
  intro slot
  fin_cases slot <;> norm_num [class21TopFenceScale]

/-- The sum of the design weights of the TOP1 fence is one. -/
theorem class21TopFenceScale_sum : (∑ slot, class21TopFenceScale slot) = 1 := by
  simp [class21TopFenceScale, Fin.sum_univ_six]
  norm_num

/-- Every atom factor of the TOP1 fence is positive. -/
theorem class21TopFenceRho_pos : ∀ slot, 0 < class21TopFenceRho slot :=
  fun slot => div_pos (class21TopFenceWeight_pos slot) (class21TopFenceScale_pos slot)

/-- Every atom factor of the TOP1 fence is nonnegative. -/
theorem class21TopFenceRho_nonneg : ∀ slot, 0 ≤ class21TopFenceRho slot :=
  fun slot => (class21TopFenceRho_pos slot).le

/-- **THE FRAME IDENTITY OF THE CLASS-21 TOP1 FENCE.** -/
theorem class21TopFence_parseval :
    (∑ slot, class21TopFenceWeight slot • atomMatrix (class21TopFenceRay slot)) = 1 := by
  ext rowIndex colIndex
  simp only [Matrix.sum_apply, Matrix.smul_apply, atomMatrix, Matrix.vecMulVec_apply,
    Fin.sum_univ_six, smul_eq_mul, class21TopFenceRay, class21TopFenceWeight,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val, Matrix.tail_cons]
  fin_cases rowIndex <;> fin_cases colIndex <;> norm_num [Matrix.one_apply]

/-- **THE CLASS-21 TOP1 FENCE AS A WEIGHTED DESIGN.**  Each atom is its direction times the square
root of its atom factor.  The weights are the design weights. -/
noncomputable def class21TopFenceDesign : WeightedDesign 6 3 where
  atom := sqrtFrame class21TopFenceRho class21TopFenceRay
  weight := class21TopFenceScale
  weight_pos := class21TopFenceScale_pos
  weight_sum_one := class21TopFenceScale_sum
  isParseval := by
    have hatom : ∀ slot, atomMatrix (sqrtFrame class21TopFenceRho class21TopFenceRay slot)
        = class21TopFenceRho slot • atomMatrix (class21TopFenceRay slot) :=
      fun slot => atomMatrix_sqrtFrame class21TopFenceRho class21TopFenceRay slot
        (class21TopFenceRho_nonneg slot)
    have hcancel : ∀ slot,
        class21TopFenceScale slot * class21TopFenceRho slot = class21TopFenceWeight slot :=
      fun slot => by
        rw [class21TopFenceRho, mul_comm]
        exact div_mul_cancel₀ _ (class21TopFenceScale_pos slot).ne'
    simp only [hatom, smul_smul, hcancel]
    exact class21TopFence_parseval

/-- The leverage of an atom of the TOP1 fence is its atom factor times the leverage of its
direction. -/
theorem class21TopFenceDesign_leverage (slot : Fin 6) :
    leverageOf (class21TopFenceDesign.atom slot)
      = class21TopFenceRho slot * leverageOf (class21TopFenceRay slot) :=
  leverageOf_sqrtFrame class21TopFenceRho class21TopFenceRay slot
    (class21TopFenceRho_nonneg slot)

/-- The pairing of two atoms of the TOP1 fence is the product of the two square roots of the atom
factors and the integer pairing. -/
theorem class21TopFenceDesign_dot (slotOne slotTwo : Fin 6) :
    class21TopFenceDesign.atom slotOne ⬝ᵥ class21TopFenceDesign.atom slotTwo
      = Real.sqrt (class21TopFenceRho slotOne) * Real.sqrt (class21TopFenceRho slotTwo)
        * (class21TopFenceRay slotOne ⬝ᵥ class21TopFenceRay slotTwo) :=
  sqrtFrame_dotProduct_sqrtFrame class21TopFenceRho class21TopFenceRay slotOne slotTwo

/-- The share of an atom of the TOP1 fence is its frame weight times the leverage of its
direction. -/
theorem class21TopFenceDesign_atomShare (slot : Fin 6) :
    atomShare class21TopFenceDesign slot
      = class21TopFenceWeight slot * leverageOf (class21TopFenceRay slot) := by
  rw [atomShare, class21TopFenceDesign_leverage]
  show class21TopFenceScale slot * (class21TopFenceRho slot
      * leverageOf (class21TopFenceRay slot)) = _
  rw [class21TopFenceRho, div_mul_eq_mul_div, mul_div_assoc']
  exact mul_div_cancel_left₀ _ (class21TopFenceScale_pos slot).ne'

/-- The pair minor of two atoms of the TOP1 fence is rational in the atom factors and the
directions. -/
theorem class21TopFenceDesign_pairGapMinor (slotOne slotTwo : Fin 6) :
    pairGapMinor (class21TopFenceDesign.atom slotOne) (class21TopFenceDesign.atom slotTwo)
      = (class21TopFenceRho slotOne * leverageOf (class21TopFenceRay slotOne) - 1)
          * (class21TopFenceRho slotTwo * leverageOf (class21TopFenceRay slotTwo) - 1)
        - class21TopFenceRho slotOne * class21TopFenceRho slotTwo
          * (class21TopFenceRay slotOne ⬝ᵥ class21TopFenceRay slotTwo) ^ 2 := by
  rw [pairGapMinor, class21TopFenceDesign_leverage, class21TopFenceDesign_leverage,
    class21TopFenceDesign_dot, mul_pow, mul_pow,
    Real.sq_sqrt (class21TopFenceRho_nonneg slotOne),
    Real.sq_sqrt (class21TopFenceRho_nonneg slotTwo)]

/-- The chart-unit gap determinant of the TOP1 fence is rational. -/
theorem class21TopFenceDesign_tripleChartGapDet (first second third : Fin 6) :
    class21TripleChartGapDet class21TopFenceDesign first second third
      = class21TopFenceScale first * class21TopFenceScale second * class21TopFenceScale third
        * ((class21TopFenceRho first * leverageOf (class21TopFenceRay first) - 1)
          * (class21TopFenceRho second * leverageOf (class21TopFenceRay second) - 1)
          * (class21TopFenceRho third * leverageOf (class21TopFenceRay third) - 1)
        - (class21TopFenceRho first * leverageOf (class21TopFenceRay first) - 1)
          * (class21TopFenceRho second * class21TopFenceRho third
            * (class21TopFenceRay second ⬝ᵥ class21TopFenceRay third) ^ 2)
        - (class21TopFenceRho second * leverageOf (class21TopFenceRay second) - 1)
          * (class21TopFenceRho first * class21TopFenceRho third
            * (class21TopFenceRay first ⬝ᵥ class21TopFenceRay third) ^ 2)
        - (class21TopFenceRho third * leverageOf (class21TopFenceRay third) - 1)
          * (class21TopFenceRho first * class21TopFenceRho second
            * (class21TopFenceRay first ⬝ᵥ class21TopFenceRay second) ^ 2)
        + 2 * (class21TopFenceRho first * class21TopFenceRho second * class21TopFenceRho third)
          * ((class21TopFenceRay first ⬝ᵥ class21TopFenceRay second)
            * (class21TopFenceRay first ⬝ᵥ class21TopFenceRay third)
            * (class21TopFenceRay second ⬝ᵥ class21TopFenceRay third))) := by
  rw [class21TripleChartGapDet, tripleGapDet, class21TopFenceDesign_leverage,
    class21TopFenceDesign_leverage, class21TopFenceDesign_leverage, class21TopFenceDesign_dot,
    class21TopFenceDesign_dot, class21TopFenceDesign_dot]
  show class21TopFenceScale first * class21TopFenceScale second * class21TopFenceScale third
      * _ = _
  have hfirst := Real.mul_self_sqrt (class21TopFenceRho_nonneg first)
  have hsecond := Real.mul_self_sqrt (class21TopFenceRho_nonneg second)
  have hthird := Real.mul_self_sqrt (class21TopFenceRho_nonneg third)
  set rootFirst := Real.sqrt (class21TopFenceRho first)
  set rootSecond := Real.sqrt (class21TopFenceRho second)
  set rootThird := Real.sqrt (class21TopFenceRho third)
  rw [← hfirst, ← hsecond, ← hthird]
  ring

/-- The TOP1 fence is blocked at mass one.  The slacks are between approximately `0.0245` and
`1.48`. -/
theorem class21TopFenceDesign_blocked : ∀ slot,
    3 * atomShare class21TopFenceDesign slot ≤ 2 + class21TopFenceDesign.weight slot := by
  intro slot
  rw [class21TopFenceDesign_atomShare]
  show _ ≤ 2 + class21TopFenceScale slot
  fin_cases slot <;>
    norm_num [class21TopFenceWeight, class21TopFenceScale, class21TopFenceRay, leverageOf,
      Fin.sum_univ_three]

/-- The negative pairings of the TOP1 fence are the three edges of the path `4-1-2-3`.  The table
`Gtz.class21EdgeFenceNeg` records them. -/
theorem class21TopFenceDesign_edgeSign (slotOne slotTwo : Fin 6) :
    edgeSign class21TopFenceDesign slotOne slotTwo
      = if class21EdgeFenceNeg slotOne slotTwo then -1 else 1 := by
  have hpos : 0 < Real.sqrt (class21TopFenceRho slotOne)
      * Real.sqrt (class21TopFenceRho slotTwo) :=
    mul_pos (Real.sqrt_pos.mpr (class21TopFenceRho_pos slotOne))
      (Real.sqrt_pos.mpr (class21TopFenceRho_pos slotTwo))
  have hiff : (0 ≤ atomPairing class21TopFenceDesign slotOne slotTwo)
      ↔ 0 ≤ class21TopFenceRay slotOne ⬝ᵥ class21TopFenceRay slotTwo := by
    rw [atomPairing, class21TopFenceDesign_dot]
    exact mul_nonneg_iff_of_pos_left hpos
  rw [edgeSign]
  by_cases hsign : 0 ≤ class21TopFenceRay slotOne ⬝ᵥ class21TopFenceRay slotTwo
  · have hpair : 0 ≤ atomPairing class21TopFenceDesign slotOne slotTwo := hiff.mpr hsign
    simp only [hpair, ↓reduceIte]
    revert hsign
    fin_cases slotOne <;> fin_cases slotTwo <;>
      norm_num [class21TopFenceRay, class21EdgeFenceNeg, dotProduct, Fin.sum_univ_three]
  · have hpair : ¬ 0 ≤ atomPairing class21TopFenceDesign slotOne slotTwo :=
      fun h => hsign (hiff.mp h)
    simp only [hpair, ↓reduceIte]
    revert hsign
    fin_cases slotOne <;> fin_cases slotTwo <;>
      norm_num [class21TopFenceRay, class21EdgeFenceNeg, dotProduct, Fin.sum_univ_three]

/-- **THE LINK WORD OF THE TOP1 FENCE IS THE REPRESENTATIVE `21`.** -/
theorem class21TopFenceDesign_linkWordOf : linkWordOf class21TopFenceDesign = 21 := by
  rw [linkWordOf_eq_packTenBits_of_negTable class21TopFenceDesign class21EdgeFenceNeg
    class21TopFenceDesign_edgeSign]
  decide

/-- The TOP1 fence is in the class of `21`. -/
theorem class21TopFenceDesign_inLinkClass : InLinkClass 21 class21TopFenceDesign :=
  ⟨1, by rw [linkWordOf_relabelDesign, class21TopFenceDesign_linkWordOf]; decide⟩

/-- No pairing of two different atoms of the TOP1 fence is zero. -/
theorem class21TopFenceDesign_atomPairing_ne_zero (slotOne slotTwo : Fin 6)
    (hne : slotOne ≠ slotTwo) : atomPairing class21TopFenceDesign slotOne slotTwo ≠ 0 := by
  rw [atomPairing, class21TopFenceDesign_dot]
  refine mul_ne_zero (mul_ne_zero (Real.sqrt_pos.mpr (class21TopFenceRho_pos slotOne)).ne'
    (Real.sqrt_pos.mpr (class21TopFenceRho_pos slotTwo)).ne') ?_
  fin_cases slotOne <;> fin_cases slotTwo <;>
    first
      | exact absurd rfl hne
      | norm_num [class21TopFenceRay, dotProduct, Fin.sum_univ_three]

/-- **THE TRIPLE `{0, 2, 5}` HAS THE LARGEST CHART-UNIT GAP DETERMINANT OF THE TOP1 FENCE**
(approximately `0.0307`). -/
theorem class21TopFenceDesign_top (x y z : Fin 6) (hxy : x < y) (hyz : y < z) :
    class21TripleChartGapDet class21TopFenceDesign x y z
      ≤ class21TripleChartGapDet class21TopFenceDesign 0 2 5 := by
  rw [class21TopFenceDesign_tripleChartGapDet, class21TopFenceDesign_tripleChartGapDet]
  fin_cases x <;> fin_cases y <;> fin_cases z <;>
    first
      | exact absurd hxy (by decide)
      | exact absurd hyz (by decide)
      | norm_num [class21TopFenceRho, class21TopFenceWeight, class21TopFenceScale,
          class21TopFenceRay, leverageOf, dotProduct, Fin.sum_univ_three]

/-- The triple `{0, 2, 5}` of the TOP1 fence does not dominate: its pair minor at `{0, 2}` is
negative. -/
theorem class21TopFenceDesign_not_dominates_025 :
    ¬ Dominates class21TopFenceDesign ({0, 2, 5} : Finset (Fin 6)) := by
  refine not_dominates_of_pairGapMinor_neg class21TopFenceDesign 0 2 5 (by decide) (by decide)
    (by decide) ?_
  rw [class21TopFenceDesign_pairGapMinor]
  norm_num [class21TopFenceRho, class21TopFenceWeight, class21TopFenceScale, class21TopFenceRay,
    leverageOf, dotProduct, Fin.sum_univ_three]

/-- The triple `{3, 4, 5}`, second in the chart-unit gap determinant, dominates strictly. -/
theorem class21TopFenceDesign_posDef_345 :
    (subsetSum class21TopFenceDesign {3, 4, 5} - 1).PosDef := by
  refine (subsetSum_posDef_iff_pairVocabulary class21TopFenceDesign 3 4 5 (by decide)
    (by decide) (by decide)).mpr ⟨?_, ?_, ?_⟩
  · rw [class21TopFenceDesign_leverage]
    norm_num [class21TopFenceRho, class21TopFenceWeight, class21TopFenceScale,
      class21TopFenceRay, leverageOf, Fin.sum_univ_three]
  · rw [class21TopFenceDesign_pairGapMinor]
    norm_num [class21TopFenceRho, class21TopFenceWeight, class21TopFenceScale,
      class21TopFenceRay, leverageOf, dotProduct, Fin.sum_univ_three]
  · have h := class21TopFenceDesign_tripleChartGapDet 3 4 5
    rw [class21TripleChartGapDet] at h
    have hscale : 0 < class21TopFenceScale 3 * class21TopFenceScale 4 * class21TopFenceScale 5 := by
      norm_num [class21TopFenceScale]
    have hprod : 0 < class21TopFenceDesign.weight 3 * class21TopFenceDesign.weight 4
        * class21TopFenceDesign.weight 5
        * tripleGapDet (class21TopFenceDesign.atom 3) (class21TopFenceDesign.atom 4)
          (class21TopFenceDesign.atom 5) := by
      rw [h]
      norm_num [class21TopFenceRho, class21TopFenceWeight, class21TopFenceScale,
        class21TopFenceRay, leverageOf, dotProduct, Fin.sum_univ_three]
    exact pos_of_mul_pos_right hprod hscale.le

/-- **TOP1 IS FALSE ON THE BLOCKED CLASS-21 STRATUM.**  At the TOP1 fence the triple `{0, 2, 5}`
with the largest chart-unit gap determinant does not dominate. -/
theorem not_blockedTopOneDominatorOnClass_21 : ¬ BlockedTopOneDominatorOnClass 21 := by
  intro htop
  exact class21TopFenceDesign_not_dominates_025
    (htop class21TopFenceDesign class21TopFenceDesign_blocked
      class21TopFenceDesign_atomPairing_ne_zero class21TopFenceDesign_inLinkClass 0 2 5
      (by decide) (by decide) class21TopFenceDesign_top)

/-- The six integer directions of the class-21 TOP2 fence. -/
noncomputable def class21TopTwoFenceRay : Fin 6 → (Fin 3 → ℝ) :=
  ![![-34590, -7676, 10441], ![-24790, 21725, -10445], ![-12232, 4540, 38715],
    ![-19789, -19233, -26092], ![1747, -39705, 9462], ![-12030, -1442, -3567]]

/-- The frame weights of the class-21 TOP2 fence. -/
noncomputable def class21TopTwoFenceWeight : Fin 6 → ℝ :=
  ![38175100885860823581768431231421083448127 / 95432967385792575074503720112565641331469638140964,
    47718975017749437926901016864121872286003 / 119291209232240718843129650140707051664337047676205,
    152687415908912818920907964346220548849739 / 381731869543170300298014880450262565325878552563856,
    152702792636880337533587967914655849991915 / 381731869543170300298014880450262565325878552563856,
    50896539517473375429842079524177809991435 / 127243956514390100099338293483420855108626184187952,
    50853971434123374489144343264281101323039 / 127243956514390100099338293483420855108626184187952]

/-- The design weights of the class-21 TOP2 fence.  Their sum is one. -/
noncomputable def class21TopTwoFenceScale : Fin 6 → ℝ :=
  ![18841 / 50000, 1161 / 5000, 3 / 1000, 3219 / 10000, 3 / 1000, 1577 / 25000]

/-- The atom factor of a slot of the TOP2 fence: its frame weight divided by its design
weight. -/
noncomputable def class21TopTwoFenceRho (slot : Fin 6) : ℝ :=
  class21TopTwoFenceWeight slot / class21TopTwoFenceScale slot

/-- Every frame weight of the TOP2 fence is positive. -/
theorem class21TopTwoFenceWeight_pos : ∀ slot, 0 < class21TopTwoFenceWeight slot := by
  intro slot
  fin_cases slot <;> norm_num [class21TopTwoFenceWeight]

/-- Every design weight of the TOP2 fence is positive. -/
theorem class21TopTwoFenceScale_pos : ∀ slot, 0 < class21TopTwoFenceScale slot := by
  intro slot
  fin_cases slot <;> norm_num [class21TopTwoFenceScale]

/-- The sum of the design weights of the TOP2 fence is one. -/
theorem class21TopTwoFenceScale_sum : (∑ slot, class21TopTwoFenceScale slot) = 1 := by
  simp [class21TopTwoFenceScale, Fin.sum_univ_six]
  norm_num

/-- Every atom factor of the TOP2 fence is positive. -/
theorem class21TopTwoFenceRho_pos : ∀ slot, 0 < class21TopTwoFenceRho slot :=
  fun slot => div_pos (class21TopTwoFenceWeight_pos slot) (class21TopTwoFenceScale_pos slot)

/-- Every atom factor of the TOP2 fence is nonnegative. -/
theorem class21TopTwoFenceRho_nonneg : ∀ slot, 0 ≤ class21TopTwoFenceRho slot :=
  fun slot => (class21TopTwoFenceRho_pos slot).le

/-- **THE FRAME IDENTITY OF THE CLASS-21 TOP2 FENCE.** -/
theorem class21TopTwoFence_parseval :
    (∑ slot, class21TopTwoFenceWeight slot • atomMatrix (class21TopTwoFenceRay slot)) = 1 := by
  ext rowIndex colIndex
  simp only [Matrix.sum_apply, Matrix.smul_apply, atomMatrix, Matrix.vecMulVec_apply,
    Fin.sum_univ_six, smul_eq_mul, class21TopTwoFenceRay, class21TopTwoFenceWeight,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val, Matrix.tail_cons]
  fin_cases rowIndex <;> fin_cases colIndex <;> norm_num [Matrix.one_apply]

/-- **THE CLASS-21 TOP2 FENCE AS A WEIGHTED DESIGN.**  Each atom is its direction times the square
root of its atom factor.  The weights are the design weights. -/
noncomputable def class21TopTwoFenceDesign : WeightedDesign 6 3 where
  atom := sqrtFrame class21TopTwoFenceRho class21TopTwoFenceRay
  weight := class21TopTwoFenceScale
  weight_pos := class21TopTwoFenceScale_pos
  weight_sum_one := class21TopTwoFenceScale_sum
  isParseval := by
    have hatom : ∀ slot, atomMatrix (sqrtFrame class21TopTwoFenceRho class21TopTwoFenceRay slot)
        = class21TopTwoFenceRho slot • atomMatrix (class21TopTwoFenceRay slot) :=
      fun slot => atomMatrix_sqrtFrame class21TopTwoFenceRho class21TopTwoFenceRay slot
        (class21TopTwoFenceRho_nonneg slot)
    have hcancel : ∀ slot,
        class21TopTwoFenceScale slot * class21TopTwoFenceRho slot
          = class21TopTwoFenceWeight slot :=
      fun slot => by
        rw [class21TopTwoFenceRho, mul_comm]
        exact div_mul_cancel₀ _ (class21TopTwoFenceScale_pos slot).ne'
    simp only [hatom, smul_smul, hcancel]
    exact class21TopTwoFence_parseval

/-- The leverage of an atom of the TOP2 fence is its atom factor times the leverage of its
direction. -/
theorem class21TopTwoFenceDesign_leverage (slot : Fin 6) :
    leverageOf (class21TopTwoFenceDesign.atom slot)
      = class21TopTwoFenceRho slot * leverageOf (class21TopTwoFenceRay slot) :=
  leverageOf_sqrtFrame class21TopTwoFenceRho class21TopTwoFenceRay slot
    (class21TopTwoFenceRho_nonneg slot)

/-- The pairing of two atoms of the TOP2 fence is the product of the two square roots of the atom
factors and the integer pairing. -/
theorem class21TopTwoFenceDesign_dot (slotOne slotTwo : Fin 6) :
    class21TopTwoFenceDesign.atom slotOne ⬝ᵥ class21TopTwoFenceDesign.atom slotTwo
      = Real.sqrt (class21TopTwoFenceRho slotOne) * Real.sqrt (class21TopTwoFenceRho slotTwo)
        * (class21TopTwoFenceRay slotOne ⬝ᵥ class21TopTwoFenceRay slotTwo) :=
  sqrtFrame_dotProduct_sqrtFrame class21TopTwoFenceRho class21TopTwoFenceRay slotOne slotTwo

/-- The share of an atom of the TOP2 fence is its frame weight times the leverage of its
direction. -/
theorem class21TopTwoFenceDesign_atomShare (slot : Fin 6) :
    atomShare class21TopTwoFenceDesign slot
      = class21TopTwoFenceWeight slot * leverageOf (class21TopTwoFenceRay slot) := by
  rw [atomShare, class21TopTwoFenceDesign_leverage]
  show class21TopTwoFenceScale slot * (class21TopTwoFenceRho slot
      * leverageOf (class21TopTwoFenceRay slot)) = _
  rw [class21TopTwoFenceRho, div_mul_eq_mul_div, mul_div_assoc']
  exact mul_div_cancel_left₀ _ (class21TopTwoFenceScale_pos slot).ne'

/-- The pair minor of two atoms of the TOP2 fence is rational in the atom factors and the
directions. -/
theorem class21TopTwoFenceDesign_pairGapMinor (slotOne slotTwo : Fin 6) :
    pairGapMinor (class21TopTwoFenceDesign.atom slotOne) (class21TopTwoFenceDesign.atom slotTwo)
      = (class21TopTwoFenceRho slotOne * leverageOf (class21TopTwoFenceRay slotOne) - 1)
          * (class21TopTwoFenceRho slotTwo * leverageOf (class21TopTwoFenceRay slotTwo) - 1)
        - class21TopTwoFenceRho slotOne * class21TopTwoFenceRho slotTwo
          * (class21TopTwoFenceRay slotOne ⬝ᵥ class21TopTwoFenceRay slotTwo) ^ 2 := by
  rw [pairGapMinor, class21TopTwoFenceDesign_leverage, class21TopTwoFenceDesign_leverage,
    class21TopTwoFenceDesign_dot, mul_pow, mul_pow,
    Real.sq_sqrt (class21TopTwoFenceRho_nonneg slotOne),
    Real.sq_sqrt (class21TopTwoFenceRho_nonneg slotTwo)]

/-- The chart-unit gap determinant of the TOP2 fence is rational. -/
theorem class21TopTwoFenceDesign_tripleChartGapDet (first second third : Fin 6) :
    class21TripleChartGapDet class21TopTwoFenceDesign first second third
      = class21TopTwoFenceScale first * class21TopTwoFenceScale second
          * class21TopTwoFenceScale third
        * ((class21TopTwoFenceRho first * leverageOf (class21TopTwoFenceRay first) - 1)
          * (class21TopTwoFenceRho second * leverageOf (class21TopTwoFenceRay second) - 1)
          * (class21TopTwoFenceRho third * leverageOf (class21TopTwoFenceRay third) - 1)
        - (class21TopTwoFenceRho first * leverageOf (class21TopTwoFenceRay first) - 1)
          * (class21TopTwoFenceRho second * class21TopTwoFenceRho third
            * (class21TopTwoFenceRay second ⬝ᵥ class21TopTwoFenceRay third) ^ 2)
        - (class21TopTwoFenceRho second * leverageOf (class21TopTwoFenceRay second) - 1)
          * (class21TopTwoFenceRho first * class21TopTwoFenceRho third
            * (class21TopTwoFenceRay first ⬝ᵥ class21TopTwoFenceRay third) ^ 2)
        - (class21TopTwoFenceRho third * leverageOf (class21TopTwoFenceRay third) - 1)
          * (class21TopTwoFenceRho first * class21TopTwoFenceRho second
            * (class21TopTwoFenceRay first ⬝ᵥ class21TopTwoFenceRay second) ^ 2)
        + 2 * (class21TopTwoFenceRho first * class21TopTwoFenceRho second
            * class21TopTwoFenceRho third)
          * ((class21TopTwoFenceRay first ⬝ᵥ class21TopTwoFenceRay second)
            * (class21TopTwoFenceRay first ⬝ᵥ class21TopTwoFenceRay third)
            * (class21TopTwoFenceRay second ⬝ᵥ class21TopTwoFenceRay third))) := by
  rw [class21TripleChartGapDet, tripleGapDet, class21TopTwoFenceDesign_leverage,
    class21TopTwoFenceDesign_leverage, class21TopTwoFenceDesign_leverage,
    class21TopTwoFenceDesign_dot, class21TopTwoFenceDesign_dot, class21TopTwoFenceDesign_dot]
  show class21TopTwoFenceScale first * class21TopTwoFenceScale second
      * class21TopTwoFenceScale third * _ = _
  have hfirst := Real.mul_self_sqrt (class21TopTwoFenceRho_nonneg first)
  have hsecond := Real.mul_self_sqrt (class21TopTwoFenceRho_nonneg second)
  have hthird := Real.mul_self_sqrt (class21TopTwoFenceRho_nonneg third)
  set rootFirst := Real.sqrt (class21TopTwoFenceRho first)
  set rootSecond := Real.sqrt (class21TopTwoFenceRho second)
  set rootThird := Real.sqrt (class21TopTwoFenceRho third)
  rw [← hfirst, ← hsecond, ← hthird]
  ring

/-- The TOP2 fence is blocked at mass one.  The least slack is approximately `1.6e-4`. -/
theorem class21TopTwoFenceDesign_blocked : ∀ slot,
    3 * atomShare class21TopTwoFenceDesign slot ≤ 2 + class21TopTwoFenceDesign.weight slot := by
  intro slot
  rw [class21TopTwoFenceDesign_atomShare]
  show _ ≤ 2 + class21TopTwoFenceScale slot
  fin_cases slot <;>
    norm_num [class21TopTwoFenceWeight, class21TopTwoFenceScale, class21TopTwoFenceRay,
      leverageOf, Fin.sum_univ_three]

/-- The negative pairings of the TOP2 fence are the three edges of the path `4-1-2-3`.  The table
`Gtz.class21EdgeFenceNeg` records them. -/
theorem class21TopTwoFenceDesign_edgeSign (slotOne slotTwo : Fin 6) :
    edgeSign class21TopTwoFenceDesign slotOne slotTwo
      = if class21EdgeFenceNeg slotOne slotTwo then -1 else 1 := by
  have hpos : 0 < Real.sqrt (class21TopTwoFenceRho slotOne)
      * Real.sqrt (class21TopTwoFenceRho slotTwo) :=
    mul_pos (Real.sqrt_pos.mpr (class21TopTwoFenceRho_pos slotOne))
      (Real.sqrt_pos.mpr (class21TopTwoFenceRho_pos slotTwo))
  have hiff : (0 ≤ atomPairing class21TopTwoFenceDesign slotOne slotTwo)
      ↔ 0 ≤ class21TopTwoFenceRay slotOne ⬝ᵥ class21TopTwoFenceRay slotTwo := by
    rw [atomPairing, class21TopTwoFenceDesign_dot]
    exact mul_nonneg_iff_of_pos_left hpos
  rw [edgeSign]
  by_cases hsign : 0 ≤ class21TopTwoFenceRay slotOne ⬝ᵥ class21TopTwoFenceRay slotTwo
  · have hpair : 0 ≤ atomPairing class21TopTwoFenceDesign slotOne slotTwo := hiff.mpr hsign
    simp only [hpair, ↓reduceIte]
    revert hsign
    fin_cases slotOne <;> fin_cases slotTwo <;>
      norm_num [class21TopTwoFenceRay, class21EdgeFenceNeg, dotProduct, Fin.sum_univ_three]
  · have hpair : ¬ 0 ≤ atomPairing class21TopTwoFenceDesign slotOne slotTwo :=
      fun h => hsign (hiff.mp h)
    simp only [hpair, ↓reduceIte]
    revert hsign
    fin_cases slotOne <;> fin_cases slotTwo <;>
      norm_num [class21TopTwoFenceRay, class21EdgeFenceNeg, dotProduct, Fin.sum_univ_three]

/-- **THE LINK WORD OF THE TOP2 FENCE IS THE REPRESENTATIVE `21`.** -/
theorem class21TopTwoFenceDesign_linkWordOf : linkWordOf class21TopTwoFenceDesign = 21 := by
  rw [linkWordOf_eq_packTenBits_of_negTable class21TopTwoFenceDesign class21EdgeFenceNeg
    class21TopTwoFenceDesign_edgeSign]
  decide

/-- The TOP2 fence is in the class of `21`. -/
theorem class21TopTwoFenceDesign_inLinkClass : InLinkClass 21 class21TopTwoFenceDesign :=
  ⟨1, by rw [linkWordOf_relabelDesign, class21TopTwoFenceDesign_linkWordOf]; decide⟩

/-- No pairing of two different atoms of the TOP2 fence is zero. -/
theorem class21TopTwoFenceDesign_atomPairing_ne_zero (slotOne slotTwo : Fin 6)
    (hne : slotOne ≠ slotTwo) : atomPairing class21TopTwoFenceDesign slotOne slotTwo ≠ 0 := by
  rw [atomPairing, class21TopTwoFenceDesign_dot]
  refine mul_ne_zero (mul_ne_zero (Real.sqrt_pos.mpr (class21TopTwoFenceRho_pos slotOne)).ne'
    (Real.sqrt_pos.mpr (class21TopTwoFenceRho_pos slotTwo)).ne') ?_
  fin_cases slotOne <;> fin_cases slotTwo <;>
    first
      | exact absurd rfl hne
      | norm_num [class21TopTwoFenceRay, dotProduct, Fin.sum_univ_three]

/-- **THE TWIN PAIR MINOR OF THE TOP2 FENCE IS NEGATIVE** (approximately `-1.018`). -/
theorem class21TopTwoFenceDesign_pairGapMinor_zero_five :
    pairGapMinor (class21TopTwoFenceDesign.atom 0) (class21TopTwoFenceDesign.atom 5) < 0 := by
  rw [class21TopTwoFenceDesign_pairGapMinor]
  norm_num [class21TopTwoFenceRho, class21TopTwoFenceWeight, class21TopTwoFenceScale,
    class21TopTwoFenceRay, leverageOf, dotProduct, Fin.sum_univ_three]

/-- A triple through the weak twin edge `{0, 5}` of the TOP2 fence does not dominate. -/
theorem class21TopTwoFenceDesign_not_dominates_twin (other : Fin 6) (hzero : other ≠ 0)
    (hfive : other ≠ 5) :
    ¬ Dominates class21TopTwoFenceDesign ({0, 5, other} : Finset (Fin 6)) :=
  not_dominates_of_pairGapMinor_neg class21TopTwoFenceDesign 0 5 other (by decide)
    (Ne.symm hzero) (Ne.symm hfive) class21TopTwoFenceDesign_pairGapMinor_zero_five

/-- **THE TWO LARGEST CHART-UNIT GAP DETERMINANTS OF THE TOP2 FENCE.**  The triple `{0, 1, 5}`
has the largest one, and the triple `{0, 3, 5}` has the second.  Each other triple has a strictly
smaller value than `{0, 3, 5}`. -/
theorem class21TopTwoFenceDesign_top (x y z : Fin 6) (hxy : x < y) (hyz : y < z) :
    class21TripleChartGapDet class21TopTwoFenceDesign x y z
        ≤ class21TripleChartGapDet class21TopTwoFenceDesign 0 1 5
      ∧ ((x, y, z) ≠ (0, 1, 5) → class21TripleChartGapDet class21TopTwoFenceDesign x y z
        ≤ class21TripleChartGapDet class21TopTwoFenceDesign 0 3 5)
      ∧ ((x, y, z) ≠ (0, 1, 5) → (x, y, z) ≠ (0, 3, 5) →
        class21TripleChartGapDet class21TopTwoFenceDesign x y z
          < class21TripleChartGapDet class21TopTwoFenceDesign 0 3 5) := by
  rw [class21TopTwoFenceDesign_tripleChartGapDet, class21TopTwoFenceDesign_tripleChartGapDet,
    class21TopTwoFenceDesign_tripleChartGapDet]
  fin_cases x <;> fin_cases y <;> fin_cases z <;>
    first
      | exact absurd hxy (by decide)
      | exact absurd hyz (by decide)
      | refine ⟨?_, ?_, ?_⟩ <;>
          first
            | (intro h; exact absurd rfl h)
            | (intro _ h; exact absurd rfl h)
            | (try intro _); (try intro _);
              norm_num [class21TopTwoFenceRho, class21TopTwoFenceWeight, class21TopTwoFenceScale,
                class21TopTwoFenceRay, leverageOf, dotProduct, Fin.sum_univ_three]

/-- **TOP2 IS FALSE ON THE BLOCKED CLASS-21 STRATUM.**  At the TOP2 fence the two triples with the
largest chart-unit gap determinants are `{0, 1, 5}` and `{0, 3, 5}`.  The two triples contain the
weak twin edge `{0, 5}`, and the two do not dominate.  Each other triple has a strictly smaller
value. -/
theorem not_blockedTopTwoDominatorOnClass_21 : ¬ BlockedTopTwoDominatorOnClass 21 := by
  intro htop
  obtain ⟨x, y, z, hxy, hyz, hge, hdom⟩ := htop class21TopTwoFenceDesign
    class21TopTwoFenceDesign_blocked class21TopTwoFenceDesign_atomPairing_ne_zero
    class21TopTwoFenceDesign_inLinkClass 0 1 5 0 3 5 (by decide) (by decide) (by decide)
    (by decide) (by decide)
    (fun x y z hxy hyz => (class21TopTwoFenceDesign_top x y z hxy hyz).1)
    (fun x y z hxy hyz hne => (class21TopTwoFenceDesign_top x y z hxy hyz).2.1 hne)
  by_cases hfirst : (x, y, z) = (0, 1, 5)
  · simp only [Prod.mk.injEq] at hfirst
    obtain ⟨rfl, rfl, rfl⟩ := hfirst
    refine class21TopTwoFenceDesign_not_dominates_twin 1 (by decide) (by decide) ?_
    rwa [show ({0, 5, 1} : Finset (Fin 6)) = {0, 1, 5} by decide]
  · by_cases hsecond : (x, y, z) = (0, 3, 5)
    · simp only [Prod.mk.injEq] at hsecond
      obtain ⟨rfl, rfl, rfl⟩ := hsecond
      refine class21TopTwoFenceDesign_not_dominates_twin 3 (by decide) (by decide) ?_
      rwa [show ({0, 5, 3} : Finset (Fin 6)) = {0, 3, 5} by decide]
    · exact absurd hge
        (not_le.mpr ((class21TopTwoFenceDesign_top x y z hxy hyz).2.2 hfirst hsecond))

/-! ## 4. The fourth fence: the determinant order is false after the two gates -/

/-- **TOP1 ON THE HEAVY TRIPLES, ON A CLASS, IN THE BLOCKED STRATUM.**  The rule is applicable to
the blocked designs of the class with fifteen nonzero pairings.  Of the triples of three HEAVY
atoms (leverage more than one), a triple with the largest chart-unit gap determinant dominates.  A
triple with a light atom cannot dominate, and this gate removes only such triples.  The Prop is
FALSE at `21` (`Gtz.not_blockedHeavyTopOneDominatorOnClass_21`). -/
def BlockedHeavyTopOneDominatorOnClass (representative : ℕ) : Prop :=
  ∀ D : WeightedDesign 6 3,
    (∀ slot, 3 * atomShare D slot ≤ 2 + D.weight slot) →
    (∀ c d : Fin 6, c ≠ d → atomPairing D c d ≠ 0) →
    InLinkClass representative D →
    ∀ first second third : Fin 6, first < second → second < third →
      1 < leverageOf (D.atom first) → 1 < leverageOf (D.atom second) →
      1 < leverageOf (D.atom third) →
      (∀ x y z : Fin 6, x < y → y < z →
        1 < leverageOf (D.atom x) → 1 < leverageOf (D.atom y) → 1 < leverageOf (D.atom z) →
        class21TripleChartGapDet D x y z ≤ class21TripleChartGapDet D first second third) →
      Dominates D ({first, second, third} : Finset (Fin 6))

/-- **TOP1 AT A STRONG FULLY COHERENT EDGE, ON A CLASS, IN THE BLOCKED STRATUM.**  The rule is
applicable to the blocked designs of the class with fifteen nonzero pairings and a strong fully
coherent edge (two heavy atoms, positive pair minor).  At such a design, a triple with the largest
chart-unit gap determinant dominates.  This is the strong branch of the twin-gated rule.  The Prop
is FALSE at `21` (`Gtz.not_blockedStrongEdgeTopOneDominatorOnClass_21`). -/
def BlockedStrongEdgeTopOneDominatorOnClass (representative : ℕ) : Prop :=
  ∀ D : WeightedDesign 6 3,
    (∀ slot, 3 * atomShare D slot ≤ 2 + D.weight slot) →
    (∀ c d : Fin 6, c ≠ d → atomPairing D c d ≠ 0) →
    InLinkClass representative D →
    ∀ edgeOne edgeTwo : Fin 6, edgeOne ≠ edgeTwo →
      (∀ other : Fin 6, other ≠ edgeOne → other ≠ edgeTwo →
        tripleParity D edgeOne edgeTwo other = 1) →
      1 < leverageOf (D.atom edgeOne) → 1 < leverageOf (D.atom edgeTwo) →
      0 < pairGapMinor (D.atom edgeOne) (D.atom edgeTwo) →
      ∀ first second third : Fin 6, first < second → second < third →
        (∀ x y z : Fin 6, x < y → y < z →
          class21TripleChartGapDet D x y z ≤ class21TripleChartGapDet D first second third) →
        Dominates D ({first, second, third} : Finset (Fin 6))

/-- The six integer directions of the class-21 heavy fence. -/
noncomputable def class21HeavyFenceRay : Fin 6 → (Fin 3 → ℝ) :=
  ![![8450, 0, -15005], ![9433, -16651, -11245], ![-21145, -2189, -12207],
    ![10701, 6617, -15758], ![518, 23872, -5547], ![-13332, -2071, -10969]]

/-- The frame weights of the class-21 heavy fence. -/
noncomputable def class21HeavyFenceWeight : Fin 6 → ℝ :=
  ![44441828249738851155674758171727308817 / 40013617472254357201200458337235003728199024100,
    2433837085031213182954255386362549519 / 2190219061639185867855182982669705467227736056,
    2433110624570943781283548305779374797 / 2190219061639185867855182982669705467227736056,
    2753457448975036506135669375260247 / 2477623372895006637845229618404644193696534,
    93593753996168180651027926483772975 / 84239194678430225686737807025757902585682156,
    26162270017741602321132193602740164 / 23537422042502563059529681374844119840117073]

/-- The design weights of the class-21 heavy fence.  Their sum is one. -/
noncomputable def class21HeavyFenceScale : Fin 6 → ℝ :=
  ![31339 / 100000, 6829 / 20000, 1 / 200, 4127 / 12500, 1 / 200, 1 / 200]

/-- The atom factor of a slot of the heavy fence: its frame weight divided by its design
weight. -/
noncomputable def class21HeavyFenceRho (slot : Fin 6) : ℝ :=
  class21HeavyFenceWeight slot / class21HeavyFenceScale slot

/-- Every frame weight of the heavy fence is positive. -/
theorem class21HeavyFenceWeight_pos : ∀ slot, 0 < class21HeavyFenceWeight slot := by
  intro slot
  fin_cases slot <;> norm_num [class21HeavyFenceWeight]

/-- Every design weight of the heavy fence is positive. -/
theorem class21HeavyFenceScale_pos : ∀ slot, 0 < class21HeavyFenceScale slot := by
  intro slot
  fin_cases slot <;> norm_num [class21HeavyFenceScale]

/-- The sum of the design weights of the heavy fence is one. -/
theorem class21HeavyFenceScale_sum : (∑ slot, class21HeavyFenceScale slot) = 1 := by
  simp [class21HeavyFenceScale, Fin.sum_univ_six]
  norm_num

/-- Every atom factor of the heavy fence is positive. -/
theorem class21HeavyFenceRho_pos : ∀ slot, 0 < class21HeavyFenceRho slot :=
  fun slot => div_pos (class21HeavyFenceWeight_pos slot) (class21HeavyFenceScale_pos slot)

/-- Every atom factor of the heavy fence is nonnegative. -/
theorem class21HeavyFenceRho_nonneg : ∀ slot, 0 ≤ class21HeavyFenceRho slot :=
  fun slot => (class21HeavyFenceRho_pos slot).le

/-- **THE FRAME IDENTITY OF THE CLASS-21 HEAVY FENCE.** -/
theorem class21HeavyFence_parseval :
    (∑ slot, class21HeavyFenceWeight slot • atomMatrix (class21HeavyFenceRay slot)) = 1 := by
  ext rowIndex colIndex
  simp only [Matrix.sum_apply, Matrix.smul_apply, atomMatrix, Matrix.vecMulVec_apply,
    Fin.sum_univ_six, smul_eq_mul, class21HeavyFenceRay, class21HeavyFenceWeight,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val, Matrix.tail_cons]
  fin_cases rowIndex <;> fin_cases colIndex <;> norm_num [Matrix.one_apply]

/-- **THE CLASS-21 HEAVY FENCE AS A WEIGHTED DESIGN.**  Each atom is its direction times the
square root of its atom factor.  The weights are the design weights. -/
noncomputable def class21HeavyFenceDesign : WeightedDesign 6 3 where
  atom := sqrtFrame class21HeavyFenceRho class21HeavyFenceRay
  weight := class21HeavyFenceScale
  weight_pos := class21HeavyFenceScale_pos
  weight_sum_one := class21HeavyFenceScale_sum
  isParseval := by
    have hatom : ∀ slot, atomMatrix (sqrtFrame class21HeavyFenceRho class21HeavyFenceRay slot)
        = class21HeavyFenceRho slot • atomMatrix (class21HeavyFenceRay slot) :=
      fun slot => atomMatrix_sqrtFrame class21HeavyFenceRho class21HeavyFenceRay slot
        (class21HeavyFenceRho_nonneg slot)
    have hcancel : ∀ slot,
        class21HeavyFenceScale slot * class21HeavyFenceRho slot = class21HeavyFenceWeight slot :=
      fun slot => by
        rw [class21HeavyFenceRho, mul_comm]
        exact div_mul_cancel₀ _ (class21HeavyFenceScale_pos slot).ne'
    simp only [hatom, smul_smul, hcancel]
    exact class21HeavyFence_parseval

/-- The leverage of an atom of the heavy fence is its atom factor times the leverage of its
direction. -/
theorem class21HeavyFenceDesign_leverage (slot : Fin 6) :
    leverageOf (class21HeavyFenceDesign.atom slot)
      = class21HeavyFenceRho slot * leverageOf (class21HeavyFenceRay slot) :=
  leverageOf_sqrtFrame class21HeavyFenceRho class21HeavyFenceRay slot
    (class21HeavyFenceRho_nonneg slot)

/-- The pairing of two atoms of the heavy fence is the product of the two square roots of the
atom factors and the integer pairing. -/
theorem class21HeavyFenceDesign_dot (slotOne slotTwo : Fin 6) :
    class21HeavyFenceDesign.atom slotOne ⬝ᵥ class21HeavyFenceDesign.atom slotTwo
      = Real.sqrt (class21HeavyFenceRho slotOne) * Real.sqrt (class21HeavyFenceRho slotTwo)
        * (class21HeavyFenceRay slotOne ⬝ᵥ class21HeavyFenceRay slotTwo) :=
  sqrtFrame_dotProduct_sqrtFrame class21HeavyFenceRho class21HeavyFenceRay slotOne slotTwo

/-- The share of an atom of the heavy fence is its frame weight times the leverage of its
direction. -/
theorem class21HeavyFenceDesign_atomShare (slot : Fin 6) :
    atomShare class21HeavyFenceDesign slot
      = class21HeavyFenceWeight slot * leverageOf (class21HeavyFenceRay slot) := by
  rw [atomShare, class21HeavyFenceDesign_leverage]
  show class21HeavyFenceScale slot * (class21HeavyFenceRho slot
      * leverageOf (class21HeavyFenceRay slot)) = _
  rw [class21HeavyFenceRho, div_mul_eq_mul_div, mul_div_assoc']
  exact mul_div_cancel_left₀ _ (class21HeavyFenceScale_pos slot).ne'

/-- The pair minor of two atoms of the heavy fence is rational in the atom factors and the
directions. -/
theorem class21HeavyFenceDesign_pairGapMinor (slotOne slotTwo : Fin 6) :
    pairGapMinor (class21HeavyFenceDesign.atom slotOne) (class21HeavyFenceDesign.atom slotTwo)
      = (class21HeavyFenceRho slotOne * leverageOf (class21HeavyFenceRay slotOne) - 1)
          * (class21HeavyFenceRho slotTwo * leverageOf (class21HeavyFenceRay slotTwo) - 1)
        - class21HeavyFenceRho slotOne * class21HeavyFenceRho slotTwo
          * (class21HeavyFenceRay slotOne ⬝ᵥ class21HeavyFenceRay slotTwo) ^ 2 := by
  rw [pairGapMinor, class21HeavyFenceDesign_leverage, class21HeavyFenceDesign_leverage,
    class21HeavyFenceDesign_dot, mul_pow, mul_pow,
    Real.sq_sqrt (class21HeavyFenceRho_nonneg slotOne),
    Real.sq_sqrt (class21HeavyFenceRho_nonneg slotTwo)]

/-- The chart-unit gap determinant of the heavy fence is rational. -/
theorem class21HeavyFenceDesign_tripleChartGapDet (first second third : Fin 6) :
    class21TripleChartGapDet class21HeavyFenceDesign first second third
      = class21HeavyFenceScale first * class21HeavyFenceScale second
          * class21HeavyFenceScale third
        * ((class21HeavyFenceRho first * leverageOf (class21HeavyFenceRay first) - 1)
          * (class21HeavyFenceRho second * leverageOf (class21HeavyFenceRay second) - 1)
          * (class21HeavyFenceRho third * leverageOf (class21HeavyFenceRay third) - 1)
        - (class21HeavyFenceRho first * leverageOf (class21HeavyFenceRay first) - 1)
          * (class21HeavyFenceRho second * class21HeavyFenceRho third
            * (class21HeavyFenceRay second ⬝ᵥ class21HeavyFenceRay third) ^ 2)
        - (class21HeavyFenceRho second * leverageOf (class21HeavyFenceRay second) - 1)
          * (class21HeavyFenceRho first * class21HeavyFenceRho third
            * (class21HeavyFenceRay first ⬝ᵥ class21HeavyFenceRay third) ^ 2)
        - (class21HeavyFenceRho third * leverageOf (class21HeavyFenceRay third) - 1)
          * (class21HeavyFenceRho first * class21HeavyFenceRho second
            * (class21HeavyFenceRay first ⬝ᵥ class21HeavyFenceRay second) ^ 2)
        + 2 * (class21HeavyFenceRho first * class21HeavyFenceRho second
            * class21HeavyFenceRho third)
          * ((class21HeavyFenceRay first ⬝ᵥ class21HeavyFenceRay second)
            * (class21HeavyFenceRay first ⬝ᵥ class21HeavyFenceRay third)
            * (class21HeavyFenceRay second ⬝ᵥ class21HeavyFenceRay third))) := by
  rw [class21TripleChartGapDet, tripleGapDet, class21HeavyFenceDesign_leverage,
    class21HeavyFenceDesign_leverage, class21HeavyFenceDesign_leverage,
    class21HeavyFenceDesign_dot, class21HeavyFenceDesign_dot, class21HeavyFenceDesign_dot]
  show class21HeavyFenceScale first * class21HeavyFenceScale second
      * class21HeavyFenceScale third * _ = _
  have hfirst := Real.mul_self_sqrt (class21HeavyFenceRho_nonneg first)
  have hsecond := Real.mul_self_sqrt (class21HeavyFenceRho_nonneg second)
  have hthird := Real.mul_self_sqrt (class21HeavyFenceRho_nonneg third)
  set rootFirst := Real.sqrt (class21HeavyFenceRho first)
  set rootSecond := Real.sqrt (class21HeavyFenceRho second)
  set rootThird := Real.sqrt (class21HeavyFenceRho third)
  rw [← hfirst, ← hsecond, ← hthird]
  ring

/-- The heavy fence is blocked at mass one.  The slacks are between approximately `0.00208` and
`1.33`. -/
theorem class21HeavyFenceDesign_blocked : ∀ slot,
    3 * atomShare class21HeavyFenceDesign slot ≤ 2 + class21HeavyFenceDesign.weight slot := by
  intro slot
  rw [class21HeavyFenceDesign_atomShare]
  show _ ≤ 2 + class21HeavyFenceScale slot
  fin_cases slot <;>
    norm_num [class21HeavyFenceWeight, class21HeavyFenceScale, class21HeavyFenceRay, leverageOf,
      Fin.sum_univ_three]

/-- The negative pairings of the heavy fence are the three edges of the path `4-1-2-3`.  The
table `Gtz.class21EdgeFenceNeg` records them. -/
theorem class21HeavyFenceDesign_edgeSign (slotOne slotTwo : Fin 6) :
    edgeSign class21HeavyFenceDesign slotOne slotTwo
      = if class21EdgeFenceNeg slotOne slotTwo then -1 else 1 := by
  have hpos : 0 < Real.sqrt (class21HeavyFenceRho slotOne)
      * Real.sqrt (class21HeavyFenceRho slotTwo) :=
    mul_pos (Real.sqrt_pos.mpr (class21HeavyFenceRho_pos slotOne))
      (Real.sqrt_pos.mpr (class21HeavyFenceRho_pos slotTwo))
  have hiff : (0 ≤ atomPairing class21HeavyFenceDesign slotOne slotTwo)
      ↔ 0 ≤ class21HeavyFenceRay slotOne ⬝ᵥ class21HeavyFenceRay slotTwo := by
    rw [atomPairing, class21HeavyFenceDesign_dot]
    exact mul_nonneg_iff_of_pos_left hpos
  rw [edgeSign]
  by_cases hsign : 0 ≤ class21HeavyFenceRay slotOne ⬝ᵥ class21HeavyFenceRay slotTwo
  · have hpair : 0 ≤ atomPairing class21HeavyFenceDesign slotOne slotTwo := hiff.mpr hsign
    simp only [hpair, ↓reduceIte]
    revert hsign
    fin_cases slotOne <;> fin_cases slotTwo <;>
      norm_num [class21HeavyFenceRay, class21EdgeFenceNeg, dotProduct, Fin.sum_univ_three]
  · have hpair : ¬ 0 ≤ atomPairing class21HeavyFenceDesign slotOne slotTwo :=
      fun h => hsign (hiff.mp h)
    simp only [hpair, ↓reduceIte]
    revert hsign
    fin_cases slotOne <;> fin_cases slotTwo <;>
      norm_num [class21HeavyFenceRay, class21EdgeFenceNeg, dotProduct, Fin.sum_univ_three]

/-- **THE LINK WORD OF THE HEAVY FENCE IS THE REPRESENTATIVE `21`.** -/
theorem class21HeavyFenceDesign_linkWordOf : linkWordOf class21HeavyFenceDesign = 21 := by
  rw [linkWordOf_eq_packTenBits_of_negTable class21HeavyFenceDesign class21EdgeFenceNeg
    class21HeavyFenceDesign_edgeSign]
  decide

/-- The heavy fence is in the class of `21`. -/
theorem class21HeavyFenceDesign_inLinkClass : InLinkClass 21 class21HeavyFenceDesign :=
  ⟨1, by rw [linkWordOf_relabelDesign, class21HeavyFenceDesign_linkWordOf]; decide⟩

/-- No pairing of two different atoms of the heavy fence is zero. -/
theorem class21HeavyFenceDesign_atomPairing_ne_zero (slotOne slotTwo : Fin 6)
    (hne : slotOne ≠ slotTwo) : atomPairing class21HeavyFenceDesign slotOne slotTwo ≠ 0 := by
  rw [atomPairing, class21HeavyFenceDesign_dot]
  refine mul_ne_zero (mul_ne_zero (Real.sqrt_pos.mpr (class21HeavyFenceRho_pos slotOne)).ne'
    (Real.sqrt_pos.mpr (class21HeavyFenceRho_pos slotTwo)).ne') ?_
  fin_cases slotOne <;> fin_cases slotTwo <;>
    first
      | exact absurd rfl hne
      | norm_num [class21HeavyFenceRay, dotProduct, Fin.sum_univ_three]

/-- **EVERY ATOM OF THE HEAVY FENCE IS HEAVY.**  The leverages are between approximately `1.051`
(atom `0`) and `133.5`. -/
theorem class21HeavyFenceDesign_heavy (slot : Fin 6) :
    1 < leverageOf (class21HeavyFenceDesign.atom slot) := by
  rw [class21HeavyFenceDesign_leverage]
  fin_cases slot <;>
    norm_num [class21HeavyFenceRho, class21HeavyFenceWeight, class21HeavyFenceScale,
      class21HeavyFenceRay, leverageOf, Fin.sum_univ_three]

/-- **THE TWIN EDGE `{0, 5}` OF THE HEAVY FENCE IS FULLY COHERENT.** -/
theorem class21HeavyFenceDesign_edge_coherent :
    ∀ other : Fin 6, other ≠ 0 → other ≠ 5 →
      tripleParity class21HeavyFenceDesign 0 5 other = 1 := by
  intro other hzero hfive
  simp only [tripleParity, class21HeavyFenceDesign_edgeSign]
  fin_cases other <;> first
    | exact absurd rfl hzero
    | exact absurd rfl hfive
    | norm_num [class21EdgeFenceNeg]

/-- **THE TWIN EDGE `{0, 5}` OF THE HEAVY FENCE IS STRONG.**  The pair minor is approximately
`1.25`. -/
theorem class21HeavyFenceDesign_edge_strong :
    0 < pairGapMinor (class21HeavyFenceDesign.atom 0) (class21HeavyFenceDesign.atom 5) := by
  rw [class21HeavyFenceDesign_pairGapMinor]
  norm_num [class21HeavyFenceRho, class21HeavyFenceWeight, class21HeavyFenceScale,
    class21HeavyFenceRay, leverageOf, dotProduct, Fin.sum_univ_three]

/-- **THE TRIPLE `{0, 1, 3}` HAS THE LARGEST CHART-UNIT GAP DETERMINANT OF THE HEAVY FENCE**
(approximately `0.000816`).  The second value is at `{1, 2, 4}` (approximately `0.000810`). -/
theorem class21HeavyFenceDesign_top (x y z : Fin 6) (hxy : x < y) (hyz : y < z) :
    class21TripleChartGapDet class21HeavyFenceDesign x y z
      ≤ class21TripleChartGapDet class21HeavyFenceDesign 0 1 3 := by
  rw [class21HeavyFenceDesign_tripleChartGapDet, class21HeavyFenceDesign_tripleChartGapDet]
  fin_cases x <;> fin_cases y <;> fin_cases z <;>
    first
      | exact absurd hxy (by decide)
      | exact absurd hyz (by decide)
      | norm_num [class21HeavyFenceRho, class21HeavyFenceWeight, class21HeavyFenceScale,
          class21HeavyFenceRay, leverageOf, dotProduct, Fin.sum_univ_three]

/-- The triple `{0, 1, 3}` of the heavy fence does not dominate: its pair minor at `{0, 1}` is
negative (approximately `-0.681`).  Its three pair minors are negative.  It has two negative gap
eigenvalues and a positive gap determinant. -/
theorem class21HeavyFenceDesign_not_dominates_013 :
    ¬ Dominates class21HeavyFenceDesign ({0, 1, 3} : Finset (Fin 6)) := by
  refine not_dominates_of_pairGapMinor_neg class21HeavyFenceDesign 0 1 3 (by decide) (by decide)
    (by decide) ?_
  rw [class21HeavyFenceDesign_pairGapMinor]
  norm_num [class21HeavyFenceRho, class21HeavyFenceWeight, class21HeavyFenceScale,
    class21HeavyFenceRay, leverageOf, dotProduct, Fin.sum_univ_three]

/-- The triple `{1, 2, 4}`, second in the chart-unit gap determinant, dominates strictly.  The
heavy fence is not a counterexample to the conjecture. -/
theorem class21HeavyFenceDesign_posDef_124 :
    (subsetSum class21HeavyFenceDesign {1, 2, 4} - 1).PosDef := by
  refine (subsetSum_posDef_iff_pairVocabulary class21HeavyFenceDesign 1 2 4 (by decide)
    (by decide) (by decide)).mpr ⟨?_, ?_, ?_⟩
  · rw [class21HeavyFenceDesign_leverage]
    norm_num [class21HeavyFenceRho, class21HeavyFenceWeight, class21HeavyFenceScale,
      class21HeavyFenceRay, leverageOf, Fin.sum_univ_three]
  · rw [class21HeavyFenceDesign_pairGapMinor]
    norm_num [class21HeavyFenceRho, class21HeavyFenceWeight, class21HeavyFenceScale,
      class21HeavyFenceRay, leverageOf, dotProduct, Fin.sum_univ_three]
  · have h := class21HeavyFenceDesign_tripleChartGapDet 1 2 4
    rw [class21TripleChartGapDet] at h
    have hscale : 0 < class21HeavyFenceScale 1 * class21HeavyFenceScale 2
        * class21HeavyFenceScale 4 := by
      norm_num [class21HeavyFenceScale]
    have hprod : 0 < class21HeavyFenceDesign.weight 1 * class21HeavyFenceDesign.weight 2
        * class21HeavyFenceDesign.weight 4
        * tripleGapDet (class21HeavyFenceDesign.atom 1) (class21HeavyFenceDesign.atom 2)
          (class21HeavyFenceDesign.atom 4) := by
      rw [h]
      norm_num [class21HeavyFenceRho, class21HeavyFenceWeight, class21HeavyFenceScale,
        class21HeavyFenceRay, leverageOf, dotProduct, Fin.sum_univ_three]
    exact pos_of_mul_pos_right hprod hscale.le

/-- **TOP1 ON THE HEAVY TRIPLES IS FALSE ON THE BLOCKED CLASS-21 STRATUM.**  Every atom of the
heavy fence is heavy, and the triple `{0, 1, 3}` with the largest chart-unit gap determinant does
not dominate. -/
theorem not_blockedHeavyTopOneDominatorOnClass_21 : ¬ BlockedHeavyTopOneDominatorOnClass 21 := by
  intro htop
  exact class21HeavyFenceDesign_not_dominates_013
    (htop class21HeavyFenceDesign class21HeavyFenceDesign_blocked
      class21HeavyFenceDesign_atomPairing_ne_zero class21HeavyFenceDesign_inLinkClass 0 1 3
      (by decide) (by decide) (class21HeavyFenceDesign_heavy 0) (class21HeavyFenceDesign_heavy 1)
      (class21HeavyFenceDesign_heavy 3)
      (fun x y z hxy hyz _ _ _ => class21HeavyFenceDesign_top x y z hxy hyz))

/-- **TOP1 AT A STRONG TWIN EDGE IS FALSE ON THE BLOCKED CLASS-21 STRATUM.**  At the heavy fence
the fully coherent edge `{0, 5}` is strong, and the triple `{0, 1, 3}` with the largest chart-unit
gap determinant does not dominate.  The strong branch of the twin-gated rule is false. -/
theorem not_blockedStrongEdgeTopOneDominatorOnClass_21 :
    ¬ BlockedStrongEdgeTopOneDominatorOnClass 21 := by
  intro hrule
  exact class21HeavyFenceDesign_not_dominates_013
    (hrule class21HeavyFenceDesign class21HeavyFenceDesign_blocked
      class21HeavyFenceDesign_atomPairing_ne_zero class21HeavyFenceDesign_inLinkClass 0 5
      (by decide) class21HeavyFenceDesign_edge_coherent (class21HeavyFenceDesign_heavy 0)
      (class21HeavyFenceDesign_heavy 5) class21HeavyFenceDesign_edge_strong 0 1 3 (by decide)
      (by decide) class21HeavyFenceDesign_top)

/-! ## 5. The twin form of the hinge: a parallel pair of a class-21 design is its twin edge -/

/-- **THE TWIN EDGE IS THE ONLY FULLY COHERENT EDGE OF THE WORD `21`.**  Each edge other than
`{0, 5}` is in an incoherent triangle of the word. -/
theorem exists_incoherent_completion_21 :
    ∀ a b : Fin 6, a ≠ b → ¬ (a = 0 ∧ b = 5) → ¬ (a = 5 ∧ b = 0) →
      ∃ x : Fin 6, x ≠ a ∧ x ≠ b ∧ sectorIncoherent 21 a b x = true := by
  decide

/-- **A PARALLEL PAIR OF A DESIGN WITH LINK WORD `21` AND FIFTEEN NONZERO PAIRINGS IS THE TWIN EDGE
`{0, 5}`.**  A triangle through a parallel pair is coherent, and each edge other than `{0, 5}` is
in an incoherent triangle of the word. -/
theorem parallel_pair_eq_twin_of_linkWordOf_21 (D : WeightedDesign 6 3)
    (hword : linkWordOf D = 21)
    (hnonzero : ∀ c d : Fin 6, c ≠ d → atomPairing D c d ≠ 0)
    {keptLabel dropLabel : Fin 6} {ratio : ℝ} (hne : keptLabel ≠ dropLabel)
    (hparallel : D.atom dropLabel = ratio • D.atom keptLabel) :
    (keptLabel = 0 ∧ dropLabel = 5) ∨ (keptLabel = 5 ∧ dropLabel = 0) := by
  by_contra hnot
  obtain ⟨x, hxk, hxd, hinc⟩ := exists_incoherent_completion_21 keptLabel dropLabel hne
    (fun h => hnot (Or.inl h)) (fun h => hnot (Or.inr h))
  have hread := sectorIncoherent_linkWordOf D keptLabel dropLabel x
  rw [hword, hinc] at hread
  have hpar : tripleParity D keptLabel dropLabel x = -1 := of_decide_eq_true hread.symm
  rw [tripleParity_eq_one_of_parallel D hparallel (hnonzero _ _ hne)
    (hnonzero _ _ (Ne.symm hxk))] at hpar
  norm_num at hpar

/-- **A PARALLEL PAIR OF A CLASS-21 DESIGN WITH FIFTEEN NONZERO PAIRINGS IS ITS TWIN EDGE.**  If a
relabelling sends the link word to `21`, a parallel pair is the image of `{0, 5}`. -/
theorem parallel_pair_eq_twin_of_relabel_21 (D : WeightedDesign 6 3)
    (relabel : Equiv.Perm (Fin 6)) (hword : linkWordOf (relabelDesign D relabel) = 21)
    (hnonzero : ∀ c d : Fin 6, c ≠ d → atomPairing D c d ≠ 0)
    {keptLabel dropLabel : Fin 6} {ratio : ℝ} (hne : keptLabel ≠ dropLabel)
    (hparallel : D.atom dropLabel = ratio • D.atom keptLabel) :
    (keptLabel = relabel 0 ∧ dropLabel = relabel 5)
      ∨ (keptLabel = relabel 5 ∧ dropLabel = relabel 0) := by
  have hnonzeroE : ∀ c d : Fin 6, c ≠ d → atomPairing (relabelDesign D relabel) c d ≠ 0 :=
    fun c d hcd => hnonzero (relabel c) (relabel d) (fun h => hcd (relabel.injective h))
  have hparE : (relabelDesign D relabel).atom (relabel.symm dropLabel)
      = ratio • (relabelDesign D relabel).atom (relabel.symm keptLabel) := by
    show D.atom (relabel (relabel.symm dropLabel))
      = ratio • D.atom (relabel (relabel.symm keptLabel))
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hparallel
  have hneE : relabel.symm keptLabel ≠ relabel.symm dropLabel :=
    fun h => hne (relabel.symm.injective h)
  rcases parallel_pair_eq_twin_of_linkWordOf_21 (relabelDesign D relabel) hword hnonzeroE hneE
      hparE with ⟨hkept, hdrop⟩ | ⟨hkept, hdrop⟩
  · left
    exact ⟨by rw [← hkept, Equiv.apply_symm_apply], by rw [← hdrop, Equiv.apply_symm_apply]⟩
  · right
    exact ⟨by rw [← hkept, Equiv.apply_symm_apply], by rw [← hdrop, Equiv.apply_symm_apply]⟩

/-- **THE TWIN FORM OF THE CLASS-21 HINGE.**  If a relabelling sends the link word of a tie with
fifteen nonzero pairings to `21`, then the two twins of the tie are parallel. -/
def TwinParallelTieOnClassTwentyOne : Prop :=
  ∀ D : WeightedDesign 6 3, IsTie D → (∀ c d : Fin 6, c ≠ d → atomPairing D c d ≠ 0) →
    ∀ relabel : Equiv.Perm (Fin 6), linkWordOf (relabelDesign D relabel) = 21 →
      ∃ ratio : ℝ, D.atom (relabel 5) = ratio • D.atom (relabel 0)
        ∨ D.atom (relabel 0) = ratio • D.atom (relabel 5)

/-- **THE CLASS-21 HINGE IS THE TWIN FORM.**  A parallel pair of a class-21 design with fifteen
nonzero pairings can only be its twin edge.  The per-class hinge at `21` is then the statement
that each such class-21 tie has parallel twins. -/
theorem hingeOnClass_21_iff_twinParallelTie :
    HingeOnClass 21 ↔ TwinParallelTieOnClassTwentyOne := by
  constructor
  · intro hhinge D htie hnonzero relabel hword
    obtain ⟨keptLabel, dropLabel, ratio, hne, hparallel⟩ :=
      exists_parallel_of_not_isPrimitiveDesign (hhinge D htie hnonzero ⟨relabel, hword⟩)
    rcases parallel_pair_eq_twin_of_relabel_21 D relabel hword hnonzero hne hparallel with
      ⟨hkept, hdrop⟩ | ⟨hkept, hdrop⟩
    · subst hkept hdrop
      exact ⟨ratio, Or.inl hparallel⟩
    · subst hkept hdrop
      exact ⟨ratio, Or.inr hparallel⟩
  · intro htwin D htie hnonzero hin hprim
    obtain ⟨relabel, hword⟩ := hin
    have hdistinct : relabel 0 ≠ relabel 5 := fun h => absurd (relabel.injective h) (by decide)
    obtain ⟨ratio, hpar | hpar⟩ := htwin D htie hnonzero relabel hword
    · exact hprim (relabel 0) (relabel 5) ratio hdistinct hpar
    · exact hprim (relabel 5) (relabel 0) ratio (Ne.symm hdistinct) hpar

end Gtz
