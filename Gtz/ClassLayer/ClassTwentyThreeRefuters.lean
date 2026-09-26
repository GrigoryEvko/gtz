/-
# Class 23: two family rules that are false

Two rules for the dominating triples of class-23 designs are false. For each rule, a rational
design is a refuter: a blocked class-23 design at mass one with fifteen nonzero pairings. The
atoms of each refuter are `sqrt(w_c / t_c) h_c`, with six integer directions `h_c`, the rational
frame weights `w_c` (the solution of `sum w_c h_c h_c^T = I`) and the design weights `t_c`. The
sum of the design weights is one.

## The pair-minor sign rule

At tie A the fully coherent edge is a parallel pair with a negative pair minor. No dominating
triple of tie A contains this edge. At the class-21 blocked kill (`Gtz.class21KillDesign`) the
fully coherent edge has a positive pair minor. Each dominating triple of that design contains this
edge. A rule on the sign of the pair minor agrees with the two designs. Its negative half is
always true: if the pair minor of an edge is negative, no triple through the edge dominates.

The positive half is `Gtz.CoherentEdgePositiveMinorStarRuleOnClass`: at each blocked design of the
class with fifteen nonzero pairings, a fully coherent edge with a positive pair minor is in a
dominating triple. `Gtz.not_coherentEdgePositiveMinorStarRuleOnClass_23` shows that the positive
half is false in the class `23`. The refuter `Gtz.class23PairMinorDesign` has the design weights
`t = (143/2500, 5501/10000, 939/10000, 1141/10000, 103/2500, 287/2000)`.

* The link word is `823` at base `0`. The relabelling `[3, 0, 1, 2, 5, 4]` sends it to the
  representative `23`. No pairing is zero.
* The design is blocked at mass one.
* The edge `{3, 4}` is fully coherent. Its pair minor is positive (approximately `6.37`).
* No triple through `{3, 4}` dominates: each of the four triples has a negative gap determinant.
* A measurement gives the dominating triples `{0, 2, 4}`, `{0, 2, 5}` and `{2, 4, 5}`. This
  module does not prove that list.

## The refined family rule

In the class `23` the word has one fully coherent edge `e` and one fully incoherent edge `f`. No
atom of `e` is an atom of `f`. The measurements of blocked class-23 designs found a dominating
triple in the fourteen triples that contain an atom of `f` and do not contain `e`, at each
sample. The Prop `Gtz.IncoherentEdgeMeetingFamilyRuleOnClass` is this refined family rule.
`Gtz.not_incoherentEdgeMeetingFamilyRuleOnClass_23` shows that it is false in the class `23`. The
refuter `Gtz.class23FamilyFourteenDesign` has the design weights
`t = (3/2000, 3379/10000, 394/625, 137/5000, 3/2000, 13/10000)`.

* The link word is `165`, in the class `23`. The fully coherent edge is `e = {0, 5}`. The fully
  incoherent edge is `f = {1, 2}`.
* The design is blocked at mass one. No pairing is zero.
* Each of the fourteen triples that contain an atom of `f` and do not contain `e` has a negative
  gap determinant.
* A measurement gives the dominating triples `{0, 3, 4}`, `{0, 4, 5}` and `{3, 4, 5}`. All of them
  are in the four-set `e ∪ g = {0, 3, 4, 5}`, with `g = {3, 4}` the third edge of the matching
  `{e, f, g}`. This module does not prove that list.

The family of the sixteen triples that do not contain `e` has no refuter in the measurements of
the record. It has two more triples than the refined family: `{e_1} ∪ g` and `{e_2} ∪ g`. At the
refuter these two triples are `{0, 3, 4}` and `{3, 4, 5}`.
-/
import Mathlib
import Gtz.ClassLayer.LinkClassReduction
import Gtz.Wave.ClassTwentyOneBlockedKill

set_option maxHeartbeats 3200000

namespace Gtz

open Matrix

/- The local simp set reads the six-entry tables of this module at index five with
`Gtz.foilCons6_5`, as in the module `Gtz.Wave.IntegerRefuterWitnesses`. -/
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three Matrix.cons_val_four
  foilCons6_5

/-! ## 1. The pair-minor refuter: the data -/

/-- The six integer directions of the class-23 pair-minor refuter. -/
noncomputable def class23PairMinorRay : Fin 6 → (Fin 3 → ℝ) :=
  ![![-917, 91, 389], ![275, 773, 572], ![184, 894, -409], ![-343, 539, -769], ![-944, 235, -233],
    ![66, -297, -953]]

/-- The frame weights of the class-23 pair-minor refuter: the only solution of the six linear
equations `sum w_c h_c h_c^T = I`. -/
noncomputable def class23PairMinorWeight : Fin 6 → ℝ :=
  ![11035686987880472289703 / 19645932409324758564344401700,
    42124852041375734591 / 76542593802563994406536630,
    4865063487668132896781 / 7679773578190587438789175210,
    1731042264847549852111 / 5357981566179479608457564100,
    2300032869583588723811 / 4827286249148369247238910132,
    162055969287109592819 / 357198771078631973897170940]

/-- The design weights of the class-23 pair-minor refuter.  Their sum is one. -/
noncomputable def class23PairMinorScale : Fin 6 → ℝ :=
  ![143 / 2500, 5501 / 10000, 939 / 10000, 1141 / 10000, 103 / 2500, 287 / 2000]

/-- The atom factor of a slot: the quotient of the frame weight and the design weight. -/
noncomputable def class23PairMinorRho (slot : Fin 6) : ℝ :=
  class23PairMinorWeight slot / class23PairMinorScale slot

/-- The fifteen pairing signs of the pair-minor refuter.  An entry is `true` where the integer
pairing is negative. -/
def class23PairMinorNeg : Fin 6 → Fin 6 → Bool :=
  ![![false, false, true, false, false, true],
    ![false, false, false, true, true, true],
    ![true, false, false, false, false, false],
    ![false, true, false, false, false, false],
    ![false, true, false, false, false, false],
    ![true, true, false, false, false, false]]

/-- The relabelling that sends the link word `823` to the representative `23`. -/
def class23PairMinorRelabel : Equiv.Perm (Fin 6) :=
  ⟨![3, 0, 1, 2, 5, 4], ![1, 2, 3, 0, 5, 4], by decide, by decide⟩

/-- Each frame weight of the pair-minor refuter is positive. -/
theorem class23PairMinorWeight_pos : ∀ slot, 0 < class23PairMinorWeight slot := by
  intro slot
  fin_cases slot <;> norm_num [class23PairMinorWeight]

/-- Each design weight of the pair-minor refuter is positive. -/
theorem class23PairMinorScale_pos : ∀ slot, 0 < class23PairMinorScale slot := by
  intro slot
  fin_cases slot <;> norm_num [class23PairMinorScale]

/-- The sum of the design weights of the pair-minor refuter is one. -/
theorem class23PairMinorScale_sum : (∑ slot, class23PairMinorScale slot) = 1 := by
  simp [class23PairMinorScale, Fin.sum_univ_six]
  norm_num

/-- Each atom factor of the pair-minor refuter is positive. -/
theorem class23PairMinorRho_pos : ∀ slot, 0 < class23PairMinorRho slot :=
  fun slot => div_pos (class23PairMinorWeight_pos slot) (class23PairMinorScale_pos slot)

/-- The atom factors of the pair-minor refuter are not negative. -/
theorem class23PairMinorRho_nonneg : ∀ slot, 0 ≤ class23PairMinorRho slot :=
  fun slot => (class23PairMinorRho_pos slot).le

/-- **THE FRAME IDENTITY OF THE PAIR-MINOR REFUTER**, in matrix form. -/
theorem class23PairMinor_parseval :
    (∑ slot, class23PairMinorWeight slot • atomMatrix (class23PairMinorRay slot)) = 1 := by
  ext rowIndex colIndex
  simp only [Matrix.sum_apply, Matrix.smul_apply, atomMatrix, Matrix.vecMulVec_apply,
    Fin.sum_univ_six, smul_eq_mul, class23PairMinorRay, class23PairMinorWeight, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.cons_val, Matrix.tail_cons]
  fin_cases rowIndex <;> fin_cases colIndex <;> norm_num [Matrix.one_apply]

/-! ## 2. The pair-minor refuter: the design and its dictionary -/

/-- **THE CLASS-23 PAIR-MINOR REFUTER AS A WEIGHTED DESIGN.**  The atoms are the directions
times the square roots of the atom factors.  The weights are the design weights. -/
noncomputable def class23PairMinorDesign : WeightedDesign 6 3 where
  atom := sqrtFrame class23PairMinorRho class23PairMinorRay
  weight := class23PairMinorScale
  weight_pos := class23PairMinorScale_pos
  weight_sum_one := class23PairMinorScale_sum
  isParseval := by
    have hatom : ∀ slot, atomMatrix (sqrtFrame class23PairMinorRho class23PairMinorRay slot)
        = class23PairMinorRho slot • atomMatrix (class23PairMinorRay slot) :=
      fun slot => atomMatrix_sqrtFrame class23PairMinorRho class23PairMinorRay slot
        (class23PairMinorRho_nonneg slot)
    have hcancel : ∀ slot, class23PairMinorScale slot * class23PairMinorRho slot
        = class23PairMinorWeight slot := fun slot => by
      rw [class23PairMinorRho, mul_comm]
      exact div_mul_cancel₀ _ (class23PairMinorScale_pos slot).ne'
    simp only [hatom, smul_smul, hcancel]
    exact class23PairMinor_parseval

/-- The weights of the pair-minor refuter are its design weights. -/
theorem class23PairMinorDesign_weight (slot : Fin 6) :
    class23PairMinorDesign.weight slot = class23PairMinorScale slot := rfl

/-- The leverage of an atom of the pair-minor refuter is rational. -/
theorem class23PairMinorDesign_leverage (slot : Fin 6) :
    leverageOf (class23PairMinorDesign.atom slot)
      = class23PairMinorRho slot * leverageOf (class23PairMinorRay slot) :=
  leverageOf_sqrtFrame class23PairMinorRho class23PairMinorRay slot (class23PairMinorRho_nonneg slot)

/-- A pairing of two atoms of the pair-minor refuter has the two square roots as factors. -/
theorem class23PairMinorDesign_dot (slotOne slotTwo : Fin 6) :
    class23PairMinorDesign.atom slotOne ⬝ᵥ class23PairMinorDesign.atom slotTwo
      = Real.sqrt (class23PairMinorRho slotOne) * Real.sqrt (class23PairMinorRho slotTwo)
        * (class23PairMinorRay slotOne ⬝ᵥ class23PairMinorRay slotTwo) :=
  sqrtFrame_dotProduct_sqrtFrame class23PairMinorRho class23PairMinorRay slotOne slotTwo

/-- The share of an atom of the pair-minor refuter is its frame weight times its integer
leverage. -/
theorem class23PairMinorDesign_atomShare (slot : Fin 6) :
    atomShare class23PairMinorDesign slot
      = class23PairMinorWeight slot * leverageOf (class23PairMinorRay slot) := by
  rw [atomShare, class23PairMinorDesign_leverage, class23PairMinorDesign_weight, class23PairMinorRho,
    div_mul_eq_mul_div, mul_div_assoc']
  exact mul_div_cancel_left₀ _ (class23PairMinorScale_pos slot).ne'

/-- The pair minor of the pair-minor refuter is rational. -/
theorem class23PairMinorDesign_pairGapMinor (slotOne slotTwo : Fin 6) :
    pairGapMinor (class23PairMinorDesign.atom slotOne) (class23PairMinorDesign.atom slotTwo)
      = (class23PairMinorRho slotOne * leverageOf (class23PairMinorRay slotOne) - 1)
          * (class23PairMinorRho slotTwo * leverageOf (class23PairMinorRay slotTwo) - 1)
        - class23PairMinorRho slotOne * class23PairMinorRho slotTwo
          * (class23PairMinorRay slotOne ⬝ᵥ class23PairMinorRay slotTwo) ^ 2 := by
  rw [pairGapMinor, class23PairMinorDesign_leverage, class23PairMinorDesign_leverage,
    class23PairMinorDesign_dot, mul_pow, mul_pow, Real.sq_sqrt (class23PairMinorRho_nonneg slotOne),
    Real.sq_sqrt (class23PairMinorRho_nonneg slotTwo)]

/-- The gap determinant of the pair-minor refuter is rational.  The three square roots of a
triangle occur in pairs in the squared pairings and in the triangle product. -/
theorem class23PairMinorDesign_tripleGapDet (first second third : Fin 6) :
    tripleGapDet (class23PairMinorDesign.atom first) (class23PairMinorDesign.atom second)
        (class23PairMinorDesign.atom third)
      = (class23PairMinorRho first * leverageOf (class23PairMinorRay first) - 1)
          * (class23PairMinorRho second * leverageOf (class23PairMinorRay second) - 1)
          * (class23PairMinorRho third * leverageOf (class23PairMinorRay third) - 1)
        - (class23PairMinorRho first * leverageOf (class23PairMinorRay first) - 1)
          * (class23PairMinorRho second * class23PairMinorRho third
            * (class23PairMinorRay second ⬝ᵥ class23PairMinorRay third) ^ 2)
        - (class23PairMinorRho second * leverageOf (class23PairMinorRay second) - 1)
          * (class23PairMinorRho first * class23PairMinorRho third
            * (class23PairMinorRay first ⬝ᵥ class23PairMinorRay third) ^ 2)
        - (class23PairMinorRho third * leverageOf (class23PairMinorRay third) - 1)
          * (class23PairMinorRho first * class23PairMinorRho second
            * (class23PairMinorRay first ⬝ᵥ class23PairMinorRay second) ^ 2)
        + 2 * (class23PairMinorRho first * class23PairMinorRho second * class23PairMinorRho third)
          * ((class23PairMinorRay first ⬝ᵥ class23PairMinorRay second)
            * (class23PairMinorRay first ⬝ᵥ class23PairMinorRay third)
            * (class23PairMinorRay second ⬝ᵥ class23PairMinorRay third)) := by
  rw [tripleGapDet, class23PairMinorDesign_leverage, class23PairMinorDesign_leverage,
    class23PairMinorDesign_leverage, class23PairMinorDesign_dot, class23PairMinorDesign_dot,
    class23PairMinorDesign_dot]
  have hfirst := Real.mul_self_sqrt (class23PairMinorRho_nonneg first)
  have hsecond := Real.mul_self_sqrt (class23PairMinorRho_nonneg second)
  have hthird := Real.mul_self_sqrt (class23PairMinorRho_nonneg third)
  set rootFirst := Real.sqrt (class23PairMinorRho first)
  set rootSecond := Real.sqrt (class23PairMinorRho second)
  set rootThird := Real.sqrt (class23PairMinorRho third)
  rw [← hfirst, ← hsecond, ← hthird]
  ring

/-! ## 3. The pair-minor refuter: blocked, nonzero pairings, and the class -/

/-- **THE PAIR-MINOR REFUTER IS BLOCKED AT MASS ONE.**  Each atom has `3 s_c ≤ 2 + t_c`. -/
theorem class23PairMinorDesign_blocked : ∀ slot,
    3 * atomShare class23PairMinorDesign slot ≤ 2 + class23PairMinorDesign.weight slot := by
  intro slot
  rw [class23PairMinorDesign_atomShare, class23PairMinorDesign_weight]
  fin_cases slot <;>
    norm_num [class23PairMinorWeight, class23PairMinorScale, class23PairMinorRay, leverageOf,
      Fin.sum_univ_three]

/-- The edge sign of the pair-minor refuter is the sign of the integer pairing, because the two
square roots are positive. -/
theorem class23PairMinorDesign_edgeSign_eq (slotOne slotTwo : Fin 6) :
    edgeSign class23PairMinorDesign slotOne slotTwo
      = if 0 ≤ class23PairMinorRay slotOne ⬝ᵥ class23PairMinorRay slotTwo then 1 else -1 := by
  rw [edgeSign, atomPairing, class23PairMinorDesign_dot]
  have hpos : 0 < Real.sqrt (class23PairMinorRho slotOne) * Real.sqrt (class23PairMinorRho slotTwo) :=
    mul_pos (Real.sqrt_pos.mpr (class23PairMinorRho_pos slotOne))
      (Real.sqrt_pos.mpr (class23PairMinorRho_pos slotTwo))
  by_cases hsign : 0 ≤ class23PairMinorRay slotOne ⬝ᵥ class23PairMinorRay slotTwo
  · have hprod : 0 ≤ Real.sqrt (class23PairMinorRho slotOne) * Real.sqrt (class23PairMinorRho slotTwo)
        * (class23PairMinorRay slotOne ⬝ᵥ class23PairMinorRay slotTwo) := mul_nonneg hpos.le hsign
    simp only [hsign, hprod, ↓reduceIte]
  · have hprod : ¬ 0 ≤ Real.sqrt (class23PairMinorRho slotOne)
        * Real.sqrt (class23PairMinorRho slotTwo)
        * (class23PairMinorRay slotOne ⬝ᵥ class23PairMinorRay slotTwo) :=
      not_le.mpr (mul_neg_of_pos_of_neg hpos (not_le.mp hsign))
    simp only [hsign, hprod, ↓reduceIte]

/-- The fifteen edge signs of the pair-minor refuter agree with the table of the integer pairing
signs. -/
theorem class23PairMinorDesign_edgeSign (slotOne slotTwo : Fin 6) :
    edgeSign class23PairMinorDesign slotOne slotTwo
      = if class23PairMinorNeg slotOne slotTwo then -1 else 1 := by
  rw [class23PairMinorDesign_edgeSign_eq]
  fin_cases slotOne <;> fin_cases slotTwo <;>
    norm_num [class23PairMinorRay, class23PairMinorNeg, dotProduct, Fin.sum_univ_three]

/-- **THE LINK WORD OF THE PAIR-MINOR REFUTER IS `823`.** -/
theorem class23PairMinorDesign_linkWordOf : linkWordOf class23PairMinorDesign = 823 := by
  rw [linkWordOf_eq_packTenBits_of_negTable class23PairMinorDesign class23PairMinorNeg
    class23PairMinorDesign_edgeSign]
  decide

/-- The relabelling `Gtz.class23PairMinorRelabel` sends the link word `823` to the representative
`23`. -/
theorem class23PairMinorRelabel_linkWord : relabelLinkWord class23PairMinorRelabel 823 = 23 := by
  decide

/-- **THE PAIR-MINOR REFUTER IS IN THE CLASS OF THE REPRESENTATIVE `23`.** -/
theorem class23PairMinorDesign_relabel_linkWordOf :
    linkWordOf (relabelDesign class23PairMinorDesign class23PairMinorRelabel) = 23 := by
  rw [linkWordOf_relabelDesign, class23PairMinorDesign_linkWordOf]
  exact class23PairMinorRelabel_linkWord

/-- No pairing of the pair-minor refuter is zero. -/
theorem class23PairMinorDesign_atomPairing_ne_zero (slotOne slotTwo : Fin 6)
    (hne : slotOne ≠ slotTwo) : atomPairing class23PairMinorDesign slotOne slotTwo ≠ 0 := by
  rw [atomPairing, class23PairMinorDesign_dot]
  refine mul_ne_zero (mul_ne_zero (Real.sqrt_pos.mpr (class23PairMinorRho_pos slotOne)).ne'
    (Real.sqrt_pos.mpr (class23PairMinorRho_pos slotTwo)).ne') ?_
  fin_cases slotOne <;> fin_cases slotTwo <;>
    first
      | exact absurd rfl hne
      | norm_num [class23PairMinorRay, dotProduct, Fin.sum_univ_three]

/-! ## 4. The pair-minor refuter: the fully coherent edge and the four triples through it -/

/-- **THE EDGE `{3, 4}` OF THE PAIR-MINOR REFUTER IS FULLY COHERENT.** -/
theorem class23PairMinorDesign_edge_coherent :
    ∀ other : Fin 6, other ≠ 3 → other ≠ 4 → tripleParity class23PairMinorDesign 3 4 other = 1 := by
  intro other hthree hfour
  fin_cases other <;>
    first
      | exact absurd rfl hthree
      | exact absurd rfl hfour
      | (simp only [tripleParity, class23PairMinorDesign_edgeSign]; norm_num [class23PairMinorNeg])

/-- **THE PAIR MINOR OF THE FULLY COHERENT EDGE IS POSITIVE.** -/
theorem class23PairMinorDesign_pairGapMinor_pos :
    0 < pairGapMinor (class23PairMinorDesign.atom 3) (class23PairMinorDesign.atom 4) := by
  rw [class23PairMinorDesign_pairGapMinor]
  norm_num [class23PairMinorRho, class23PairMinorWeight, class23PairMinorScale, class23PairMinorRay,
    leverageOf, dotProduct, Fin.sum_univ_three]

/-- **NO TRIPLE THROUGH THE FULLY COHERENT EDGE DOMINATES.**  Each of the four triples has a
negative gap determinant. -/
theorem class23PairMinorDesign_not_dominates_edge (other : Fin 6) (hthree : other ≠ 3)
    (hfour : other ≠ 4) : ¬ Dominates class23PairMinorDesign {3, 4, other} := by
  fin_cases other
  all_goals first
    | exact absurd rfl hthree
    | exact absurd rfl hfour
    | exact not_dominates_of_tripleGapDet_neg class23PairMinorDesign _ _ _ (by decide) (by decide)
        (by decide) (by
          rw [class23PairMinorDesign_tripleGapDet]
          norm_num [class23PairMinorRho, class23PairMinorWeight, class23PairMinorScale, class23PairMinorRay,
            leverageOf, dotProduct, Fin.sum_univ_three])

/-! ## 5. The pair-minor sign rule is false in the class `23` -/

/-- **THE POSITIVE HALF OF THE PAIR-MINOR SIGN RULE ON A CLASS.**  At each blocked design of the
class with fifteen nonzero pairings, a fully coherent edge with a positive pair minor is in a
dominating triple.  The Prop is false at `23`. -/
def CoherentEdgePositiveMinorStarRuleOnClass (representative : ℕ) : Prop :=
  ∀ D : WeightedDesign 6 3,
    (∀ slot, 3 * atomShare D slot ≤ 2 + D.weight slot) →
    (∀ slotOne slotTwo : Fin 6, slotOne ≠ slotTwo → atomPairing D slotOne slotTwo ≠ 0) →
    InLinkClass representative D →
    ∀ first second : Fin 6, first ≠ second →
      (∀ other : Fin 6, other ≠ first → other ≠ second → tripleParity D first second other = 1) →
      0 < pairGapMinor (D.atom first) (D.atom second) →
      ∃ other : Fin 6, other ≠ first ∧ other ≠ second ∧ Dominates D {first, second, other}

/-- **THE PAIR-MINOR SIGN RULE IS FALSE IN THE CLASS `23`.**  At the pair-minor refuter the
fully coherent edge `{3, 4}` has a positive pair minor.  No triple through this edge dominates. -/
theorem not_coherentEdgePositiveMinorStarRuleOnClass_23 :
    ¬ CoherentEdgePositiveMinorStarRuleOnClass 23 := by
  intro hrule
  obtain ⟨other, hthree, hfour, hdom⟩ :=
    hrule class23PairMinorDesign class23PairMinorDesign_blocked class23PairMinorDesign_atomPairing_ne_zero
      ⟨class23PairMinorRelabel, class23PairMinorDesign_relabel_linkWordOf⟩ 3 4 (by decide)
      class23PairMinorDesign_edge_coherent class23PairMinorDesign_pairGapMinor_pos
  exact class23PairMinorDesign_not_dominates_edge other hthree hfour hdom

/-! ## 6. The refined-family refuter: the data and the design -/

/-- The six integer directions of the refined-family refuter. -/
noncomputable def class23FamilyFourteenRay : Fin 6 → (Fin 3 → ℝ) :=
  ![![420, 313, -851], ![632, 573, 522], ![242, -766, -596], ![-968, -145, -205],
    ![-331, 777, -536], ![939, 220, -262]]

/-- The frame weights of the refined-family refuter: the only solution of the six linear
equations `sum w_c h_c h_c^T = I`. -/
noncomputable def class23FamilyFourteenWeight : Fin 6 → ℝ :=
  ![509595368117730220813211 / 845619779824927348008931635388,
    15195347136336784414445213 / 46720492835327235977493472855187,
    12536018530182687992432872839 / 17566905306083040727537545793550312,
    23796984315779348038165767 / 39744129651771585356419786863236,
    1871474987479868361667005 / 2838866403697970382601413347374,
    142828204979084363458318 / 1419433201848985191300706673687]

/-- The design weights of the refined-family refuter.  Their sum is one. -/
noncomputable def class23FamilyFourteenScale : Fin 6 → ℝ :=
  ![3 / 2000, 3379 / 10000, 394 / 625, 137 / 5000, 3 / 2000, 13 / 10000]

/-- The atom factor of a slot: the quotient of the frame weight and the design weight. -/
noncomputable def class23FamilyFourteenRho (slot : Fin 6) : ℝ :=
  class23FamilyFourteenWeight slot / class23FamilyFourteenScale slot

/-- The fifteen pairing signs of the refined-family refuter.  An entry is `true` where the integer
pairing is negative. -/
def class23FamilyFourteenNeg : Fin 6 → Fin 6 → Bool :=
  ![![false, false, false, true, false, false],
    ![false, false, true, true, true, false],
    ![false, true, false, true, true, false],
    ![true, true, true, false, false, true],
    ![false, true, true, false, false, false],
    ![false, false, false, true, false, false]]

/-- The relabelling that sends the link word `165` to the representative `23`. -/
def class23FamilyFourteenRelabel : Equiv.Perm (Fin 6) :=
  ⟨![0, 4, 1, 2, 3, 5], ![0, 2, 3, 4, 1, 5], by decide, by decide⟩

/-- Each frame weight of the refined-family refuter is positive. -/
theorem class23FamilyFourteenWeight_pos : ∀ slot, 0 < class23FamilyFourteenWeight slot := by
  intro slot
  fin_cases slot <;> norm_num [class23FamilyFourteenWeight]

/-- Each design weight of the refined-family refuter is positive. -/
theorem class23FamilyFourteenScale_pos : ∀ slot, 0 < class23FamilyFourteenScale slot := by
  intro slot
  fin_cases slot <;> norm_num [class23FamilyFourteenScale]

/-- The sum of the design weights of the refined-family refuter is one. -/
theorem class23FamilyFourteenScale_sum : (∑ slot, class23FamilyFourteenScale slot) = 1 := by
  simp [class23FamilyFourteenScale, Fin.sum_univ_six]
  norm_num

/-- Each atom factor of the refined-family refuter is positive. -/
theorem class23FamilyFourteenRho_pos : ∀ slot, 0 < class23FamilyFourteenRho slot :=
  fun slot => div_pos (class23FamilyFourteenWeight_pos slot) (class23FamilyFourteenScale_pos slot)

/-- The atom factors of the refined-family refuter are not negative. -/
theorem class23FamilyFourteenRho_nonneg : ∀ slot, 0 ≤ class23FamilyFourteenRho slot :=
  fun slot => (class23FamilyFourteenRho_pos slot).le

/-- **THE FRAME IDENTITY OF THE REFINED-FAMILY REFUTER**, in matrix form. -/
theorem class23FamilyFourteen_parseval :
    (∑ slot, class23FamilyFourteenWeight slot • atomMatrix (class23FamilyFourteenRay slot)) = 1 := by
  ext rowIndex colIndex
  simp only [Matrix.sum_apply, Matrix.smul_apply, atomMatrix, Matrix.vecMulVec_apply,
    Fin.sum_univ_six, smul_eq_mul, class23FamilyFourteenRay, class23FamilyFourteenWeight, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.cons_val, Matrix.tail_cons]
  fin_cases rowIndex <;> fin_cases colIndex <;> norm_num [Matrix.one_apply]

/-- **THE REFINED-FAMILY REFUTER AS A WEIGHTED DESIGN.**  The atoms are the directions times the
square roots of the atom factors.  The weights are the design weights. -/
noncomputable def class23FamilyFourteenDesign : WeightedDesign 6 3 where
  atom := sqrtFrame class23FamilyFourteenRho class23FamilyFourteenRay
  weight := class23FamilyFourteenScale
  weight_pos := class23FamilyFourteenScale_pos
  weight_sum_one := class23FamilyFourteenScale_sum
  isParseval := by
    have hatom : ∀ slot, atomMatrix (sqrtFrame class23FamilyFourteenRho class23FamilyFourteenRay slot)
        = class23FamilyFourteenRho slot • atomMatrix (class23FamilyFourteenRay slot) :=
      fun slot => atomMatrix_sqrtFrame class23FamilyFourteenRho class23FamilyFourteenRay slot (class23FamilyFourteenRho_nonneg slot)
    have hcancel : ∀ slot, class23FamilyFourteenScale slot * class23FamilyFourteenRho slot = class23FamilyFourteenWeight slot :=
      fun slot => by
        rw [class23FamilyFourteenRho, mul_comm]
        exact div_mul_cancel₀ _ (class23FamilyFourteenScale_pos slot).ne'
    simp only [hatom, smul_smul, hcancel]
    exact class23FamilyFourteen_parseval

/-- The weights of the refined-family refuter are its design weights. -/
theorem class23FamilyFourteenDesign_weight (slot : Fin 6) :
    class23FamilyFourteenDesign.weight slot = class23FamilyFourteenScale slot := rfl

/-- The leverage of an atom of the refined-family refuter is rational. -/
theorem class23FamilyFourteenDesign_leverage (slot : Fin 6) :
    leverageOf (class23FamilyFourteenDesign.atom slot) = class23FamilyFourteenRho slot * leverageOf (class23FamilyFourteenRay slot) :=
  leverageOf_sqrtFrame class23FamilyFourteenRho class23FamilyFourteenRay slot (class23FamilyFourteenRho_nonneg slot)

/-- A pairing of two atoms of the refined-family refuter has the two square roots as factors. -/
theorem class23FamilyFourteenDesign_dot (slotOne slotTwo : Fin 6) :
    class23FamilyFourteenDesign.atom slotOne ⬝ᵥ class23FamilyFourteenDesign.atom slotTwo
      = Real.sqrt (class23FamilyFourteenRho slotOne) * Real.sqrt (class23FamilyFourteenRho slotTwo)
        * (class23FamilyFourteenRay slotOne ⬝ᵥ class23FamilyFourteenRay slotTwo) :=
  sqrtFrame_dotProduct_sqrtFrame class23FamilyFourteenRho class23FamilyFourteenRay slotOne slotTwo

/-- The share of an atom of the refined-family refuter is its frame weight times its integer
leverage. -/
theorem class23FamilyFourteenDesign_atomShare (slot : Fin 6) :
    atomShare class23FamilyFourteenDesign slot = class23FamilyFourteenWeight slot * leverageOf (class23FamilyFourteenRay slot) := by
  rw [atomShare, class23FamilyFourteenDesign_leverage, class23FamilyFourteenDesign_weight, class23FamilyFourteenRho,
    div_mul_eq_mul_div, mul_div_assoc']
  exact mul_div_cancel_left₀ _ (class23FamilyFourteenScale_pos slot).ne'

/-- The gap determinant of the refined-family refuter is rational.  The three square roots of a
triangle occur in pairs in the squared pairings and in the triangle product. -/
theorem class23FamilyFourteenDesign_tripleGapDet (first second third : Fin 6) :
    tripleGapDet (class23FamilyFourteenDesign.atom first) (class23FamilyFourteenDesign.atom second)
        (class23FamilyFourteenDesign.atom third)
      = (class23FamilyFourteenRho first * leverageOf (class23FamilyFourteenRay first) - 1)
          * (class23FamilyFourteenRho second * leverageOf (class23FamilyFourteenRay second) - 1)
          * (class23FamilyFourteenRho third * leverageOf (class23FamilyFourteenRay third) - 1)
        - (class23FamilyFourteenRho first * leverageOf (class23FamilyFourteenRay first) - 1)
          * (class23FamilyFourteenRho second * class23FamilyFourteenRho third
            * (class23FamilyFourteenRay second ⬝ᵥ class23FamilyFourteenRay third) ^ 2)
        - (class23FamilyFourteenRho second * leverageOf (class23FamilyFourteenRay second) - 1)
          * (class23FamilyFourteenRho first * class23FamilyFourteenRho third
            * (class23FamilyFourteenRay first ⬝ᵥ class23FamilyFourteenRay third) ^ 2)
        - (class23FamilyFourteenRho third * leverageOf (class23FamilyFourteenRay third) - 1)
          * (class23FamilyFourteenRho first * class23FamilyFourteenRho second
            * (class23FamilyFourteenRay first ⬝ᵥ class23FamilyFourteenRay second) ^ 2)
        + 2 * (class23FamilyFourteenRho first * class23FamilyFourteenRho second * class23FamilyFourteenRho third)
          * ((class23FamilyFourteenRay first ⬝ᵥ class23FamilyFourteenRay second)
            * (class23FamilyFourteenRay first ⬝ᵥ class23FamilyFourteenRay third)
            * (class23FamilyFourteenRay second ⬝ᵥ class23FamilyFourteenRay third)) := by
  rw [tripleGapDet, class23FamilyFourteenDesign_leverage, class23FamilyFourteenDesign_leverage, class23FamilyFourteenDesign_leverage,
    class23FamilyFourteenDesign_dot, class23FamilyFourteenDesign_dot, class23FamilyFourteenDesign_dot]
  have hfirst := Real.mul_self_sqrt (class23FamilyFourteenRho_nonneg first)
  have hsecond := Real.mul_self_sqrt (class23FamilyFourteenRho_nonneg second)
  have hthird := Real.mul_self_sqrt (class23FamilyFourteenRho_nonneg third)
  set rootFirst := Real.sqrt (class23FamilyFourteenRho first)
  set rootSecond := Real.sqrt (class23FamilyFourteenRho second)
  set rootThird := Real.sqrt (class23FamilyFourteenRho third)
  rw [← hfirst, ← hsecond, ← hthird]
  ring

/-! ## 7. The refined-family refuter: blocked, the class, and the two edges -/

/-- **THE REFINED-FAMILY REFUTER IS BLOCKED AT MASS ONE.**  Each atom has `3 s_c ≤ 2 + t_c`. -/
theorem class23FamilyFourteenDesign_blocked : ∀ slot,
    3 * atomShare class23FamilyFourteenDesign slot ≤ 2 + class23FamilyFourteenDesign.weight slot := by
  intro slot
  rw [class23FamilyFourteenDesign_atomShare, class23FamilyFourteenDesign_weight]
  fin_cases slot <;>
    norm_num [class23FamilyFourteenWeight, class23FamilyFourteenScale, class23FamilyFourteenRay, leverageOf, Fin.sum_univ_three]

/-- The edge sign of the refined-family refuter is the sign of the integer pairing, because the
two square roots are positive. -/
theorem class23FamilyFourteenDesign_edgeSign_eq (slotOne slotTwo : Fin 6) :
    edgeSign class23FamilyFourteenDesign slotOne slotTwo
      = if 0 ≤ class23FamilyFourteenRay slotOne ⬝ᵥ class23FamilyFourteenRay slotTwo then 1 else -1 := by
  rw [edgeSign, atomPairing, class23FamilyFourteenDesign_dot]
  have hpos : 0 < Real.sqrt (class23FamilyFourteenRho slotOne) * Real.sqrt (class23FamilyFourteenRho slotTwo) :=
    mul_pos (Real.sqrt_pos.mpr (class23FamilyFourteenRho_pos slotOne))
      (Real.sqrt_pos.mpr (class23FamilyFourteenRho_pos slotTwo))
  by_cases hsign : 0 ≤ class23FamilyFourteenRay slotOne ⬝ᵥ class23FamilyFourteenRay slotTwo
  · have hprod : 0 ≤ Real.sqrt (class23FamilyFourteenRho slotOne) * Real.sqrt (class23FamilyFourteenRho slotTwo)
        * (class23FamilyFourteenRay slotOne ⬝ᵥ class23FamilyFourteenRay slotTwo) := mul_nonneg hpos.le hsign
    simp only [hsign, hprod, ↓reduceIte]
  · have hprod : ¬ 0 ≤ Real.sqrt (class23FamilyFourteenRho slotOne) * Real.sqrt (class23FamilyFourteenRho slotTwo)
        * (class23FamilyFourteenRay slotOne ⬝ᵥ class23FamilyFourteenRay slotTwo) :=
      not_le.mpr (mul_neg_of_pos_of_neg hpos (not_le.mp hsign))
    simp only [hsign, hprod, ↓reduceIte]

/-- The fifteen edge signs of the refined-family refuter agree with the table of the integer
pairing signs. -/
theorem class23FamilyFourteenDesign_edgeSign (slotOne slotTwo : Fin 6) :
    edgeSign class23FamilyFourteenDesign slotOne slotTwo = if class23FamilyFourteenNeg slotOne slotTwo then -1 else 1 := by
  rw [class23FamilyFourteenDesign_edgeSign_eq]
  fin_cases slotOne <;> fin_cases slotTwo <;>
    norm_num [class23FamilyFourteenRay, class23FamilyFourteenNeg, dotProduct, Fin.sum_univ_three]

/-- **THE LINK WORD OF THE REFINED-FAMILY REFUTER IS `165`.** -/
theorem class23FamilyFourteenDesign_linkWordOf : linkWordOf class23FamilyFourteenDesign = 165 := by
  rw [linkWordOf_eq_packTenBits_of_negTable class23FamilyFourteenDesign class23FamilyFourteenNeg class23FamilyFourteenDesign_edgeSign]
  decide

/-- The relabelling `Gtz.class23FamilyFourteenRelabel` sends the link word `165` to the representative
`23`. -/
theorem class23FamilyFourteenRelabel_linkWord : relabelLinkWord class23FamilyFourteenRelabel 165 = 23 := by
  decide

/-- **THE REFINED-FAMILY REFUTER IS IN THE CLASS OF THE REPRESENTATIVE `23`.** -/
theorem class23FamilyFourteenDesign_relabel_linkWordOf :
    linkWordOf (relabelDesign class23FamilyFourteenDesign class23FamilyFourteenRelabel) = 23 := by
  rw [linkWordOf_relabelDesign, class23FamilyFourteenDesign_linkWordOf]
  exact class23FamilyFourteenRelabel_linkWord

/-- No pairing of the refined-family refuter is zero. -/
theorem class23FamilyFourteenDesign_atomPairing_ne_zero (slotOne slotTwo : Fin 6) (hne : slotOne ≠ slotTwo) :
    atomPairing class23FamilyFourteenDesign slotOne slotTwo ≠ 0 := by
  rw [atomPairing, class23FamilyFourteenDesign_dot]
  refine mul_ne_zero (mul_ne_zero (Real.sqrt_pos.mpr (class23FamilyFourteenRho_pos slotOne)).ne'
    (Real.sqrt_pos.mpr (class23FamilyFourteenRho_pos slotTwo)).ne') ?_
  fin_cases slotOne <;> fin_cases slotTwo <;>
    first
      | exact absurd rfl hne
      | norm_num [class23FamilyFourteenRay, dotProduct, Fin.sum_univ_three]

/-- **THE EDGE `{0, 5}` OF THE REFINED-FAMILY REFUTER IS FULLY COHERENT.** -/
theorem class23FamilyFourteenDesign_edge_coherent :
    ∀ other : Fin 6, other ≠ 0 → other ≠ 5 → tripleParity class23FamilyFourteenDesign 0 5 other = 1 := by
  intro other hzero hfive
  fin_cases other <;>
    first
      | exact absurd rfl hzero
      | exact absurd rfl hfive
      | (simp only [tripleParity, class23FamilyFourteenDesign_edgeSign]; norm_num [class23FamilyFourteenNeg])

/-- **THE EDGE `{1, 2}` OF THE REFINED-FAMILY REFUTER IS FULLY INCOHERENT.** -/
theorem class23FamilyFourteenDesign_edge_incoherent :
    ∀ other : Fin 6, other ≠ 1 → other ≠ 2 → tripleParity class23FamilyFourteenDesign 1 2 other = -1 := by
  intro other hone htwo
  fin_cases other <;>
    first
      | exact absurd rfl hone
      | exact absurd rfl htwo
      | (simp only [tripleParity, class23FamilyFourteenDesign_edgeSign]; norm_num [class23FamilyFourteenNeg])

/-- **NO TRIPLE THAT CONTAINS AN ATOM OF `{1, 2}` AND DOES NOT CONTAIN `{0, 5}` DOMINATES.**  Each
of the fourteen triples has a negative gap determinant. -/
theorem class23FamilyFourteenDesign_not_dominates_refined (first second third : Fin 6)
    (hfs : first < second) (hst : second < third)
    (hoff : ¬ ((0 : Fin 6) ∈ ({first, second, third} : Finset (Fin 6))
      ∧ (5 : Fin 6) ∈ ({first, second, third} : Finset (Fin 6))))
    (hmeet : (1 : Fin 6) ∈ ({first, second, third} : Finset (Fin 6))
      ∨ (2 : Fin 6) ∈ ({first, second, third} : Finset (Fin 6))) :
    ¬ Dominates class23FamilyFourteenDesign {first, second, third} := by
  fin_cases first <;> fin_cases second <;> fin_cases third
  all_goals first
    | exact absurd hfs (by decide)
    | exact absurd hst (by decide)
    | exact absurd hoff (by decide)
    | exact absurd hmeet (by decide)
    | exact not_dominates_of_tripleGapDet_neg class23FamilyFourteenDesign _ _ _ (by decide) (by decide)
        (by decide) (by
          rw [class23FamilyFourteenDesign_tripleGapDet]
          norm_num [class23FamilyFourteenRho, class23FamilyFourteenWeight, class23FamilyFourteenScale, class23FamilyFourteenRay, leverageOf,
            dotProduct, Fin.sum_univ_three])

/-! ## 8. The refined family rule is false in the class `23` -/

/-- **THE REFINED FAMILY RULE ON A CLASS.**  The rule is about a blocked design of the class with
fifteen nonzero pairings, a fully coherent edge `e` and a fully incoherent edge `f`.  Some
dominating triple contains an atom of `f` and does not contain `e`.  The Prop is false at
`23`. -/
def IncoherentEdgeMeetingFamilyRuleOnClass (representative : ℕ) : Prop :=
  ∀ D : WeightedDesign 6 3,
    (∀ slot, 3 * atomShare D slot ≤ 2 + D.weight slot) →
    (∀ slotOne slotTwo : Fin 6, slotOne ≠ slotTwo → atomPairing D slotOne slotTwo ≠ 0) →
    InLinkClass representative D →
    ∀ coherentOne coherentTwo incoherentOne incoherentTwo : Fin 6,
      coherentOne ≠ coherentTwo → incoherentOne ≠ incoherentTwo →
      (∀ other : Fin 6, other ≠ coherentOne → other ≠ coherentTwo →
        tripleParity D coherentOne coherentTwo other = 1) →
      (∀ other : Fin 6, other ≠ incoherentOne → other ≠ incoherentTwo →
        tripleParity D incoherentOne incoherentTwo other = -1) →
      ∃ first second third : Fin 6, first < second ∧ second < third
        ∧ Dominates D {first, second, third}
        ∧ ¬ (coherentOne ∈ ({first, second, third} : Finset (Fin 6))
          ∧ coherentTwo ∈ ({first, second, third} : Finset (Fin 6)))
        ∧ (incoherentOne ∈ ({first, second, third} : Finset (Fin 6))
          ∨ incoherentTwo ∈ ({first, second, third} : Finset (Fin 6)))

/-- **THE REFINED FAMILY RULE IS FALSE IN THE CLASS `23`.**  At the refined-family refuter no
triple that contains an atom of `{1, 2}` and does not contain `{0, 5}` dominates. -/
theorem not_incoherentEdgeMeetingFamilyRuleOnClass_23 :
    ¬ IncoherentEdgeMeetingFamilyRuleOnClass 23 := by
  intro hrule
  obtain ⟨first, second, third, hfs, hst, hdom, hoff, hmeet⟩ :=
    hrule class23FamilyFourteenDesign class23FamilyFourteenDesign_blocked class23FamilyFourteenDesign_atomPairing_ne_zero
      ⟨class23FamilyFourteenRelabel, class23FamilyFourteenDesign_relabel_linkWordOf⟩ 0 5 1 2 (by decide) (by decide)
      class23FamilyFourteenDesign_edge_coherent class23FamilyFourteenDesign_edge_incoherent
  exact class23FamilyFourteenDesign_not_dominates_refined first second third hfs hst hoff hmeet hdom

end Gtz
