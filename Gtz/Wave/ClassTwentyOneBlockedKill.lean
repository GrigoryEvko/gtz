import Gtz.Wave.IntegerRefuterWitnesses

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3200000

/-!
# The class-21 blocked kill as a kernel witness

The class-21 rule refuter of `Gtz.IntegerRefuterWitnesses` is an all-heavy design at which
the spike budget fires, so it sits outside the blocked stratum.  The measurement of
2026-09-13 (ledger, the family duels) found an exact rational design INSIDE the blocked
stratum, at mass one, where the class-21 family rule fails.  This module lands that design.

## The design

Six integer directions `(7132,6551,2493)`, `(-1626,5255,-8351)`, `(5221,8173,2439)`,
`(5223,-552,-8510)`, `(-7879,-4393,-4316)`, `(7179,-6848,-1251)`, with the frame weights `w`
that solve `sum w_c h_c h_c^T = I`, and the design weights `t = (17/10000, 827/2000, 71/10000,
2/625, 229/2500, 4829/10000)`, which add up to one.  The atoms are `sqrt(w_c / t_c) h_c`, so
the weighted Parseval identity is the frame identity of the directions.  The atom pairings
carry two square roots each, and every quantity of the pair vocabulary is rational because the
square roots pair up in the leverages, in the squared pairings and in the triangle product.

* The link word is `76` at base `0`, and the relabelling `(2 5 3)` sends it to the
  representative `21`.  No pairing vanishes.
* The design is BLOCKED at mass one: `3 s_c <= 2 + t_c` at every atom, with slacks from
  `0.29` to `1.63`.  It is all-heavy.
* Exactly three of the twenty triples dominate, `{0, 1, 3}`, `{0, 2, 3}` and `{0, 3, 5}`, each
  one strictly.  Each one is COHERENT.  The seventeen others have a negative gap determinant.
* The edge `{0, 3}` is fully coherent: all four triangles through it are coherent.  Every
  dominator contains it.

## The rule that dies

The class-21 family is the sixteen triples that do not contain the fully coherent edge of the
word.  `Gtz.BlockedCoherentEdgeFreeDominatorOnClass` states the rule on a class: every blocked
design of the class carries a dominator with no fully coherent edge.
`Gtz.not_blockedCoherentEdgeFreeDominatorOnClass_21` refutes it at the representative `21`
through this design.  The class-185 kill of the same measurement is the tree's
`Gtz.class185Design_blocked_and_coherent`.

## What is NOT claimed

Nothing here speaks about the classes `19` and `55`, where the family is the incoherent
triples and `Gtz.SectorIncoherentDominatorOnClass` is open.  The design carries no statement
about the pivot residue, because its scale total is one.
-/

namespace Gtz

open Matrix

/- The six-entry tables of this module are read at index five through the tree's
`Gtz.foilCons6_5`, as in `Gtz.IntegerRefuterWitnesses`. -/
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three Matrix.cons_val_four
  foilCons6_5

/-! ## Layer 0 — the data -/

/-- The six integer directions of the class-21 blocked kill. -/
noncomputable def class21KillRay : Fin 6 → (Fin 3 → ℝ) :=
  ![![7132, 6551, 2493], ![-1626, 5255, -8351], ![5221, 8173, 2439], ![5223, -552, -8510],
    ![-7879, -4393, -4316], ![7179, -6848, -1251]]

/-- The frame weights of the class-21 blocked kill: the unique solution of the six linear
equations `sum w_c h_c h_c^T = I`. -/
noncomputable def class21KillWeight : Fin 6 → ℝ :=
  ![2579764374071441638180320028206108007 / 2058601421047318914798677786109223708930748510,
    2720242546421174228245185576239191797 / 411720284209463782959735557221844741786149702,
    768687028057643146362064415622867278 / 147042958646237065342762699007801693495053465,
    1174254412264950705634719432922350389 / 205860142104731891479867778610922370893074851,
    841058370298438933735690731173198337 / 205860142104731891479867778610922370893074851,
    209448733778200780604904320316399519 / 29408591729247413068552539801560338699010693]

/-- The design weights of the class-21 blocked kill.  They add up to one. -/
noncomputable def class21KillScale : Fin 6 → ℝ :=
  ![17 / 10000, 827 / 2000, 71 / 10000, 2 / 625, 229 / 2500, 4829 / 10000]

/-- The atom factor of a slot: the frame weight over the design weight. -/
noncomputable def class21KillRho (slot : Fin 6) : ℝ :=
  class21KillWeight slot / class21KillScale slot

/-- The fifteen pairing signs of the class-21 blocked kill, `true` where the integer pairing
is negative. -/
def class21KillNeg : Fin 6 → Fin 6 → Bool :=
  ![![false, false, false, false, true, false],
    ![false, false, false, false, false, true],
    ![false, false, false, false, true, true],
    ![false, false, false, false, true, false],
    ![true, false, true, true, false, true],
    ![false, true, true, false, true, false]]

/-- The relabelling `(2 5 3)` of the atoms: it sends slot `2` to `5`, `5` to `3` and `3`
to `2`. -/
def class21KillRelabel : Equiv.Perm (Fin 6) :=
  ⟨![0, 1, 5, 2, 4, 3], ![0, 1, 3, 5, 4, 2], by decide, by decide⟩

/-- Every frame weight of the class-21 blocked kill is positive. -/
theorem class21KillWeight_pos : ∀ slot, 0 < class21KillWeight slot := by
  intro slot
  fin_cases slot <;> norm_num [class21KillWeight]

/-- Every design weight of the class-21 blocked kill is positive. -/
theorem class21KillScale_pos : ∀ slot, 0 < class21KillScale slot := by
  intro slot
  fin_cases slot <;> norm_num [class21KillScale]

/-- The design weights of the class-21 blocked kill add up to one. -/
theorem class21KillScale_sum : (∑ slot, class21KillScale slot) = 1 := by
  simp [class21KillScale, Fin.sum_univ_six]
  norm_num

/-- Every atom factor of the class-21 blocked kill is positive. -/
theorem class21KillRho_pos : ∀ slot, 0 < class21KillRho slot :=
  fun slot => div_pos (class21KillWeight_pos slot) (class21KillScale_pos slot)

/-- The atom factors of the class-21 blocked kill are nonnegative. -/
theorem class21KillRho_nonneg : ∀ slot, 0 ≤ class21KillRho slot :=
  fun slot => (class21KillRho_pos slot).le

/-- **THE FRAME IDENTITY OF THE CLASS-21 BLOCKED KILL**, in matrix form. -/
theorem class21Kill_parseval :
    (∑ slot, class21KillWeight slot • atomMatrix (class21KillRay slot)) = 1 := by
  ext rowIndex colIndex
  simp only [Matrix.sum_apply, Matrix.smul_apply, atomMatrix, Matrix.vecMulVec_apply,
    Fin.sum_univ_six, smul_eq_mul, class21KillRay, class21KillWeight, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.cons_val, Matrix.tail_cons]
  fin_cases rowIndex <;> fin_cases colIndex <;> norm_num [Matrix.one_apply]

/-! ## Layer 1 — the design and its dictionary -/

/-- **THE CLASS-21 BLOCKED KILL AS A WEIGHTED DESIGN.**  The atoms are the directions scaled
by the square roots of the atom factors, and the weights are the design weights. -/
noncomputable def class21KillDesign : WeightedDesign 6 3 where
  atom := sqrtFrame class21KillRho class21KillRay
  weight := class21KillScale
  weight_pos := class21KillScale_pos
  weight_sum_one := class21KillScale_sum
  isParseval := by
    have hatom : ∀ slot, atomMatrix (sqrtFrame class21KillRho class21KillRay slot)
        = class21KillRho slot • atomMatrix (class21KillRay slot) :=
      fun slot => atomMatrix_sqrtFrame class21KillRho class21KillRay slot
        (class21KillRho_nonneg slot)
    have hcancel : ∀ slot, class21KillScale slot * class21KillRho slot = class21KillWeight slot :=
      fun slot => by
        rw [class21KillRho, mul_comm]
        exact div_mul_cancel₀ _ (class21KillScale_pos slot).ne'
    simp only [hatom, smul_smul, hcancel]
    exact class21Kill_parseval

/-- The atoms of the class-21 blocked kill. -/
theorem class21KillDesign_atom (slot : Fin 6) :
    class21KillDesign.atom slot = Real.sqrt (class21KillRho slot) • class21KillRay slot := rfl

/-- The weights of the class-21 blocked kill. -/
theorem class21KillDesign_weight (slot : Fin 6) :
    class21KillDesign.weight slot = class21KillScale slot := rfl

/-- The leverage of an atom of the class-21 blocked kill is rational. -/
theorem class21KillDesign_leverage (slot : Fin 6) :
    leverageOf (class21KillDesign.atom slot)
      = class21KillRho slot * leverageOf (class21KillRay slot) :=
  leverageOf_sqrtFrame class21KillRho class21KillRay slot (class21KillRho_nonneg slot)

/-- A pairing of two atoms of the class-21 blocked kill carries the two square roots. -/
theorem class21KillDesign_dot (slotOne slotTwo : Fin 6) :
    class21KillDesign.atom slotOne ⬝ᵥ class21KillDesign.atom slotTwo
      = Real.sqrt (class21KillRho slotOne) * Real.sqrt (class21KillRho slotTwo)
        * (class21KillRay slotOne ⬝ᵥ class21KillRay slotTwo) :=
  sqrtFrame_dotProduct_sqrtFrame class21KillRho class21KillRay slotOne slotTwo

/-- The atom pairing of the class-21 blocked kill, in the vocabulary of the sector. -/
theorem class21KillDesign_atomPairing (slotOne slotTwo : Fin 6) :
    atomPairing class21KillDesign slotOne slotTwo
      = Real.sqrt (class21KillRho slotOne) * Real.sqrt (class21KillRho slotTwo)
        * (class21KillRay slotOne ⬝ᵥ class21KillRay slotTwo) :=
  class21KillDesign_dot slotOne slotTwo

/-- The share of an atom of the class-21 blocked kill is its frame weight against its
integer leverage. -/
theorem class21KillDesign_atomShare (slot : Fin 6) :
    atomShare class21KillDesign slot
      = class21KillWeight slot * leverageOf (class21KillRay slot) := by
  rw [atomShare, class21KillDesign_leverage, class21KillDesign_weight, class21KillRho,
    div_mul_eq_mul_div, mul_div_assoc']
  exact mul_div_cancel_left₀ _ (class21KillScale_pos slot).ne'

/-- **THE PAIR MINOR OF THE CLASS-21 BLOCKED KILL IS RATIONAL.** -/
theorem class21KillDesign_pairGapMinor (slotOne slotTwo : Fin 6) :
    pairGapMinor (class21KillDesign.atom slotOne) (class21KillDesign.atom slotTwo)
      = (class21KillRho slotOne * leverageOf (class21KillRay slotOne) - 1)
          * (class21KillRho slotTwo * leverageOf (class21KillRay slotTwo) - 1)
        - class21KillRho slotOne * class21KillRho slotTwo
          * (class21KillRay slotOne ⬝ᵥ class21KillRay slotTwo) ^ 2 := by
  rw [pairGapMinor, class21KillDesign_leverage, class21KillDesign_leverage,
    class21KillDesign_dot, mul_pow, mul_pow, Real.sq_sqrt (class21KillRho_nonneg slotOne),
    Real.sq_sqrt (class21KillRho_nonneg slotTwo)]

/-- **THE GAP DETERMINANT OF THE CLASS-21 BLOCKED KILL IS RATIONAL.**  The three square
roots of a triangle pair up in the squared pairings and in the triangle product. -/
theorem class21KillDesign_tripleGapDet (first second third : Fin 6) :
    tripleGapDet (class21KillDesign.atom first) (class21KillDesign.atom second)
        (class21KillDesign.atom third)
      = (class21KillRho first * leverageOf (class21KillRay first) - 1)
          * (class21KillRho second * leverageOf (class21KillRay second) - 1)
          * (class21KillRho third * leverageOf (class21KillRay third) - 1)
        - (class21KillRho first * leverageOf (class21KillRay first) - 1)
          * (class21KillRho second * class21KillRho third
            * (class21KillRay second ⬝ᵥ class21KillRay third) ^ 2)
        - (class21KillRho second * leverageOf (class21KillRay second) - 1)
          * (class21KillRho first * class21KillRho third
            * (class21KillRay first ⬝ᵥ class21KillRay third) ^ 2)
        - (class21KillRho third * leverageOf (class21KillRay third) - 1)
          * (class21KillRho first * class21KillRho second
            * (class21KillRay first ⬝ᵥ class21KillRay second) ^ 2)
        + 2 * (class21KillRho first * class21KillRho second * class21KillRho third)
          * ((class21KillRay first ⬝ᵥ class21KillRay second)
            * (class21KillRay first ⬝ᵥ class21KillRay third)
            * (class21KillRay second ⬝ᵥ class21KillRay third)) := by
  rw [tripleGapDet, class21KillDesign_leverage, class21KillDesign_leverage,
    class21KillDesign_leverage, class21KillDesign_dot, class21KillDesign_dot,
    class21KillDesign_dot]
  have hfirst := Real.mul_self_sqrt (class21KillRho_nonneg first)
  have hsecond := Real.mul_self_sqrt (class21KillRho_nonneg second)
  have hthird := Real.mul_self_sqrt (class21KillRho_nonneg third)
  set rootFirst := Real.sqrt (class21KillRho first)
  set rootSecond := Real.sqrt (class21KillRho second)
  set rootThird := Real.sqrt (class21KillRho third)
  rw [← hfirst, ← hsecond, ← hthird]
  ring

/-! ## Layer 2 — blocked, all-heavy, and the class -/

/-- **THE CLASS-21 BLOCKED KILL IS BLOCKED AT MASS ONE.**  Every atom has `3 s_c <= 2 + t_c`. -/
theorem class21KillDesign_blocked : ∀ slot,
    3 * atomShare class21KillDesign slot ≤ 2 + class21KillDesign.weight slot := by
  intro slot
  rw [class21KillDesign_atomShare, class21KillDesign_weight]
  fin_cases slot <;>
    norm_num [class21KillWeight, class21KillScale, class21KillRay, leverageOf,
      Fin.sum_univ_three]

/-- **THE CLASS-21 BLOCKED KILL IS ALL-HEAVY.**  The least leverage is at atom `5`, about
`1.475`. -/
theorem class21KillDesign_allHeavy : AllHeavy class21KillDesign := by
  intro slot
  rw [class21KillDesign_leverage]
  fin_cases slot <;>
    norm_num [class21KillRho, class21KillWeight, class21KillScale, class21KillRay, leverageOf,
      Fin.sum_univ_three]

/-- The edge sign of the class-21 blocked kill is the sign of the integer pairing, because
the two square roots are positive. -/
theorem class21KillDesign_edgeSign_eq (slotOne slotTwo : Fin 6) :
    edgeSign class21KillDesign slotOne slotTwo
      = if 0 ≤ class21KillRay slotOne ⬝ᵥ class21KillRay slotTwo then 1 else -1 := by
  rw [edgeSign, atomPairing, class21KillDesign_dot]
  have hpos : 0 < Real.sqrt (class21KillRho slotOne) * Real.sqrt (class21KillRho slotTwo) :=
    mul_pos (Real.sqrt_pos.mpr (class21KillRho_pos slotOne))
      (Real.sqrt_pos.mpr (class21KillRho_pos slotTwo))
  by_cases hsign : 0 ≤ class21KillRay slotOne ⬝ᵥ class21KillRay slotTwo
  · have hprod : 0 ≤ Real.sqrt (class21KillRho slotOne) * Real.sqrt (class21KillRho slotTwo)
        * (class21KillRay slotOne ⬝ᵥ class21KillRay slotTwo) := mul_nonneg hpos.le hsign
    simp only [hsign, hprod, ↓reduceIte]
  · have hprod : ¬ 0 ≤ Real.sqrt (class21KillRho slotOne) * Real.sqrt (class21KillRho slotTwo)
        * (class21KillRay slotOne ⬝ᵥ class21KillRay slotTwo) :=
      not_le.mpr (mul_neg_of_pos_of_neg hpos (not_le.mp hsign))
    simp only [hsign, hprod, ↓reduceIte]

/-- The fifteen edge signs of the class-21 blocked kill read the integer pairing table. -/
theorem class21KillDesign_edgeSign (slotOne slotTwo : Fin 6) :
    edgeSign class21KillDesign slotOne slotTwo
      = if class21KillNeg slotOne slotTwo then -1 else 1 := by
  rw [class21KillDesign_edgeSign_eq]
  fin_cases slotOne <;> fin_cases slotTwo <;>
    norm_num [class21KillRay, class21KillNeg, dotProduct, Fin.sum_univ_three]

/-- **THE LINK WORD OF THE CLASS-21 BLOCKED KILL IS `76`.** -/
theorem class21KillDesign_linkWordOf : linkWordOf class21KillDesign = 76 := by
  rw [linkWordOf_eq_packTenBits_of_negTable class21KillDesign class21KillNeg
    class21KillDesign_edgeSign]
  decide

/-- The relabelling `(2 5 3)` sends the link word `76` to the representative `21`. -/
theorem class21KillRelabel_linkWord : relabelLinkWord class21KillRelabel 76 = 21 := by
  decide

/-- **THE CLASS-21 BLOCKED KILL LIES IN THE CLASS OF THE REPRESENTATIVE `21`.** -/
theorem class21KillDesign_relabel_linkWordOf :
    linkWordOf (relabelDesign class21KillDesign class21KillRelabel) = 21 := by
  rw [linkWordOf_relabelDesign, class21KillDesign_linkWordOf]
  exact class21KillRelabel_linkWord

/-- No pairing of the class-21 blocked kill vanishes. -/
theorem class21KillDesign_atomPairing_ne_zero (slotOne slotTwo : Fin 6)
    (hne : slotOne ≠ slotTwo) : atomPairing class21KillDesign slotOne slotTwo ≠ 0 := by
  rw [class21KillDesign_atomPairing]
  refine mul_ne_zero (mul_ne_zero (Real.sqrt_pos.mpr (class21KillRho_pos slotOne)).ne'
    (Real.sqrt_pos.mpr (class21KillRho_pos slotTwo)).ne') ?_
  fin_cases slotOne <;> fin_cases slotTwo <;>
    first
      | exact absurd rfl hne
      | norm_num [class21KillRay, dotProduct, Fin.sum_univ_three]

/-- The link word of the class-21 blocked kill survives every proved sign lever. -/
theorem class21KillDesign_linkWordOf_mem_residualSectors :
    linkWordOf class21KillDesign ∈ residualSectors :=
  linkWordOf_mem_residualSectors class21KillDesign class21KillDesign_atomPairing_ne_zero

/-! ## Layer 3 — the dominators -/

/-- The triple `{0, 1, 3}` of the class-21 blocked kill dominates strictly. -/
theorem class21KillDesign_posDef_013 : (subsetSum class21KillDesign {0, 1, 3} - 1).PosDef := by
  refine (subsetSum_posDef_iff_pairVocabulary class21KillDesign 0 1 3 (by decide) (by decide)
    (by decide)).mpr ⟨?_, ?_, ?_⟩
  · rw [class21KillDesign_leverage]
    norm_num [class21KillRho, class21KillWeight, class21KillScale, class21KillRay, leverageOf,
      Fin.sum_univ_three]
  · rw [class21KillDesign_pairGapMinor]
    norm_num [class21KillRho, class21KillWeight, class21KillScale, class21KillRay, leverageOf,
      dotProduct, Fin.sum_univ_three]
  · rw [class21KillDesign_tripleGapDet]
    norm_num [class21KillRho, class21KillWeight, class21KillScale, class21KillRay, leverageOf,
      dotProduct, Fin.sum_univ_three]

/-- The triple `{0, 2, 3}` of the class-21 blocked kill dominates strictly. -/
theorem class21KillDesign_posDef_023 : (subsetSum class21KillDesign {0, 2, 3} - 1).PosDef := by
  refine (subsetSum_posDef_iff_pairVocabulary class21KillDesign 0 2 3 (by decide) (by decide)
    (by decide)).mpr ⟨?_, ?_, ?_⟩
  · rw [class21KillDesign_leverage]
    norm_num [class21KillRho, class21KillWeight, class21KillScale, class21KillRay, leverageOf,
      Fin.sum_univ_three]
  · rw [class21KillDesign_pairGapMinor]
    norm_num [class21KillRho, class21KillWeight, class21KillScale, class21KillRay, leverageOf,
      dotProduct, Fin.sum_univ_three]
  · rw [class21KillDesign_tripleGapDet]
    norm_num [class21KillRho, class21KillWeight, class21KillScale, class21KillRay, leverageOf,
      dotProduct, Fin.sum_univ_three]

/-- The triple `{0, 3, 5}` of the class-21 blocked kill dominates strictly. -/
theorem class21KillDesign_posDef_035 : (subsetSum class21KillDesign {0, 3, 5} - 1).PosDef := by
  refine (subsetSum_posDef_iff_pairVocabulary class21KillDesign 0 3 5 (by decide) (by decide)
    (by decide)).mpr ⟨?_, ?_, ?_⟩
  · rw [class21KillDesign_leverage]
    norm_num [class21KillRho, class21KillWeight, class21KillScale, class21KillRay, leverageOf,
      Fin.sum_univ_three]
  · rw [class21KillDesign_pairGapMinor]
    norm_num [class21KillRho, class21KillWeight, class21KillScale, class21KillRay, leverageOf,
      dotProduct, Fin.sum_univ_three]
  · rw [class21KillDesign_tripleGapDet]
    norm_num [class21KillRho, class21KillWeight, class21KillScale, class21KillRay, leverageOf,
      dotProduct, Fin.sum_univ_three]

/-- The triple `{0, 1, 3}` of the class-21 blocked kill dominates. -/
theorem class21KillDesign_dominates_013 : Dominates class21KillDesign {0, 1, 3} :=
  class21KillDesign_posDef_013.posSemidef

/-- The triple `{0, 2, 3}` of the class-21 blocked kill dominates. -/
theorem class21KillDesign_dominates_023 : Dominates class21KillDesign {0, 2, 3} :=
  class21KillDesign_posDef_023.posSemidef

/-- The triple `{0, 3, 5}` of the class-21 blocked kill dominates. -/
theorem class21KillDesign_dominates_035 : Dominates class21KillDesign {0, 3, 5} :=
  class21KillDesign_posDef_035.posSemidef

/-- **THE THREE DOMINATORS OF THE CLASS-21 BLOCKED KILL.**  Of the twenty triples exactly
`{0, 1, 3}`, `{0, 2, 3}` and `{0, 3, 5}` dominate.  Each of the seventeen others has a
negative gap determinant. -/
theorem class21KillDesign_dominates_iff (first second third : Fin 6)
    (hfirstSecond : first < second) (hsecondThird : second < third) :
    Dominates class21KillDesign {first, second, third}
      ↔ (first = 0 ∧ second = 1 ∧ third = 3) ∨ (first = 0 ∧ second = 2 ∧ third = 3)
        ∨ (first = 0 ∧ second = 3 ∧ third = 5) := by
  fin_cases first <;> fin_cases second <;> fin_cases third <;>
    first
      | exact absurd hfirstSecond (by decide)
      | exact absurd hsecondThird (by decide)
      | exact iff_of_true class21KillDesign_dominates_013 (by decide)
      | exact iff_of_true class21KillDesign_dominates_023 (by decide)
      | exact iff_of_true class21KillDesign_dominates_035 (by decide)
      | exact iff_of_false (not_dominates_of_tripleGapDet_neg class21KillDesign _ _ _
          (by decide) (by decide) (by decide) (by
            rw [class21KillDesign_tripleGapDet]
            norm_num [class21KillRho, class21KillWeight, class21KillScale, class21KillRay,
              leverageOf, dotProduct, Fin.sum_univ_three]))
          (by decide)

/-- **THE EDGE `{0, 3}` OF THE CLASS-21 BLOCKED KILL IS FULLY COHERENT.**  All four
triangles through it are coherent. -/
theorem class21KillDesign_edge_zero_three_coherent :
    tripleParity class21KillDesign 0 3 1 = 1 ∧ tripleParity class21KillDesign 0 3 2 = 1
      ∧ tripleParity class21KillDesign 0 3 4 = 1 ∧ tripleParity class21KillDesign 0 3 5 = 1 := by
  simp only [tripleParity, class21KillDesign_edgeSign]
  norm_num [class21KillNeg]

/-- Every dominator of the class-21 blocked kill is coherent. -/
theorem class21KillDesign_tripleParity_of_dominates (first second third : Fin 6)
    (hfirstSecond : first < second) (hsecondThird : second < third)
    (hdom : Dominates class21KillDesign {first, second, third}) :
    tripleParity class21KillDesign first second third = 1 := by
  rcases (class21KillDesign_dominates_iff first second third hfirstSecond hsecondThird).mp hdom
    with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    simp only [tripleParity, class21KillDesign_edgeSign] <;> norm_num [class21KillNeg]

/-- **EVERY DOMINATOR OF THE CLASS-21 BLOCKED KILL CONTAINS THE FULLY COHERENT EDGE
`{0, 3}`.** -/
theorem class21KillDesign_dominator_contains_edge (first second third : Fin 6)
    (hfirstSecond : first < second) (hsecondThird : second < third)
    (hdom : Dominates class21KillDesign {first, second, third}) :
    (0 : Fin 6) ∈ ({first, second, third} : Finset (Fin 6))
      ∧ (3 : Fin 6) ∈ ({first, second, third} : Finset (Fin 6)) := by
  rcases (class21KillDesign_dominates_iff first second third hfirstSecond hsecondThird).mp hdom
    with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide

/-- **A BLOCKED DATUM AT MASS ONE OF CLASS `21` WITH ONLY COHERENT DOMINATORS, EACH THROUGH
THE FULLY COHERENT EDGE.** -/
theorem class21KillDesign_blocked_and_coherent :
    (∀ slot, 3 * atomShare class21KillDesign slot ≤ 2 + class21KillDesign.weight slot)
      ∧ ∀ first second third : Fin 6, first < second → second < third →
          Dominates class21KillDesign {first, second, third} →
            tripleParity class21KillDesign first second third = 1 :=
  ⟨class21KillDesign_blocked, class21KillDesign_tripleParity_of_dominates⟩

/-! ## Layer 4 — the rule that dies -/

/-- **THE COHERENT-EDGE-FREE DOMINATOR RULE ON A CLASS, INSIDE THE BLOCKED STRATUM.**  Every
blocked design in the class of the representative word carries a dominator with no fully
coherent edge.  At the representative `21` this is the family of the sixteen triples that do
not contain the one fully coherent edge of the word.  The Prop is FALSE at `21`. -/
def BlockedCoherentEdgeFreeDominatorOnClass (representative : Nat) : Prop :=
  ∀ D : WeightedDesign 6 3,
    (∀ slot, 3 * atomShare D slot ≤ 2 + D.weight slot) →
    (∃ relabel : Equiv.Perm (Fin 6), linkWordOf (relabelDesign D relabel) = representative) →
    ∃ first second third : Fin 6, first < second ∧ second < third
      ∧ Dominates D ({first, second, third} : Finset (Fin 6))
      ∧ ¬ (∀ other : Fin 6, other ≠ first → other ≠ second →
          tripleParity D first second other = 1)
      ∧ ¬ (∀ other : Fin 6, other ≠ first → other ≠ third →
          tripleParity D first third other = 1)
      ∧ ¬ (∀ other : Fin 6, other ≠ second → other ≠ third →
          tripleParity D second third other = 1)

/-- Every triangle through the edge `{0, 3}` of the class-21 blocked kill is coherent. -/
theorem class21KillDesign_edge_zero_three_coherent_forall :
    ∀ other : Fin 6, other ≠ 0 → other ≠ 3 → tripleParity class21KillDesign 0 3 other = 1 := by
  intro other hzero hthree
  fin_cases other
  · exact absurd rfl hzero
  · exact class21KillDesign_edge_zero_three_coherent.1
  · exact class21KillDesign_edge_zero_three_coherent.2.1
  · exact absurd rfl hthree
  · exact class21KillDesign_edge_zero_three_coherent.2.2.1
  · exact class21KillDesign_edge_zero_three_coherent.2.2.2

/-- **THE CLASS-21 FAMILY RULE IS FALSE INSIDE THE BLOCKED STRATUM.**  At the class-21
blocked kill every dominator contains the fully coherent edge `{0, 3}`. -/
theorem not_blockedCoherentEdgeFreeDominatorOnClass_21 :
    ¬ BlockedCoherentEdgeFreeDominatorOnClass 21 := by
  intro hrule
  obtain ⟨first, second, third, hfirstSecond, hsecondThird, hdom, hedgeOne, hedgeTwo, -⟩ :=
    hrule class21KillDesign class21KillDesign_blocked
      ⟨class21KillRelabel, class21KillDesign_relabel_linkWordOf⟩
  rcases (class21KillDesign_dominates_iff first second third hfirstSecond hsecondThird).mp hdom
    with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact hedgeTwo class21KillDesign_edge_zero_three_coherent_forall
  · exact hedgeTwo class21KillDesign_edge_zero_three_coherent_forall
  · exact hedgeOne class21KillDesign_edge_zero_three_coherent_forall

end Gtz
