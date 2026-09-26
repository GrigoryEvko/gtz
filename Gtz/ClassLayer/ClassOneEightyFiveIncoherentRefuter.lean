/-
# An all-heavy blocked design of the class `185` with no incoherent dominating triple

`Gtz.SectorIncoherentDominatorOnClass` is the statement that each all-heavy design in the class
of a representative word has a dominating triple that is incoherent in the two-graph. Its
docstring records this statement as refuted at `185`. The design `Gtz.class185Design` has a
light atom. As a result, it does not refute this all-heavy statement. This module gives an
all-heavy design that refutes the statement in the kernel.

## The design

The design has the six integer directions `(-40,-19,-16)`, `(9,-37,28)`, `(-5,-10,3)`,
`(39,-24,-14)`, `(-1,3,11)` and `(-6,-9,1)`. The frame weights `w` are the solution of
`sum w_c h_c h_c^T = I`. The total is `S = sum w`. The design weights are `t = w / S`. The atoms
are `sqrt(S) h_c`, as in `Gtz.Wave.IntegerRefuterWitnesses`. The leverages are `S |h_c|^2`. The
pairings are `S h_c . h_d`. As a result, each gap determinant is a rational number.

The design has these properties:

* The link word is `185`.
* No pairing is zero.
* The design is ALL-HEAVY (the minimum leverage is `1.1255`).
* The design is BLOCKED at mass one (the minimum of `2 + t_c - 3 s_c` is `0.0586`).
* The triple `{0, 1, 3}` has a positive definite gap. It is COHERENT.
* The twelve incoherent triples have negative gap determinants.

Rational arithmetic, not in Lean, also gives negative gap determinants at the seven other
coherent triples. As a result, `{0, 1, 3}` is the only dominating triple. This module does not
prove these two facts.

## The refutation

`Gtz.not_sectorIncoherentDominatorOnClass_oneEightyFive`: the incoherent family rule is not
correct at the class of `185`, in the all-heavy blocked stratum. As a result, the incoherent
triples and the criterion `Gtz.dominates_iff_tripleGapDet_nonneg_of_sectorIncoherent` are not
sufficient for a proof of the class statement of `185`.
-/
import Gtz.Wave.IntegerRefuterWitnesses

namespace Gtz

open Matrix

attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three Matrix.cons_val_four
  foilCons6_5

/-- The six integer directions of the all-heavy refuter of the class `185`. -/
noncomputable def incoherentRefuter185Ray : Fin 6 → (Fin 3 → ℝ) :=
  ![![-40, -19, -16],
    ![9, -37, 28],
    ![-5, -10, 3],
    ![39, -24, -14],
    ![-1, 3, 11],
    ![-6, -9, 1]]

/-- The frame weights, which are the solution of `sum w_c h_c h_c^T = I`. -/
noncomputable def incoherentRefuter185Weight : Fin 6 → ℝ :=
  ![6475931084 / 24668228312423,
    7222350343 / 24668228312423,
    18602984615 / 24668228312423,
    106045828558 / 370023424686345,
    129992075995 / 24668228312423,
    989006038787 / 370023424686345]

/-- The total of the frame weights. -/
noncomputable def incoherentRefuter185Total : ℝ := 235296799860 / 24668228312423

/-- The design weights: the frame weights divided by their total. -/
noncomputable def incoherentRefuter185Scale : Fin 6 → ℝ :=
  ![1618982771 / 58824199965,
    7222350343 / 235296799860,
    3720596923 / 47059359972,
    53022914279 / 1764725998950,
    25998415199 / 47059359972,
    989006038787 / 3529451997900]

/-- The sign table of the pairings. The value is `true` where the integer pairing is negative. -/
def incoherentRefuter185Neg : Fin 6 → Fin 6 → Bool :=
  ![![false, true, false, true, true, false],
    ![true, false, false, false, false, false],
    ![false, false, false, false, false, false],
    ![true, false, false, false, true, true],
    ![true, false, false, true, false, true],
    ![false, false, false, true, true, false]]

/-- The total of the frame weights is positive. -/
private theorem incoherentRefuter185Total_pos : 0 < incoherentRefuter185Total := by
  norm_num [incoherentRefuter185Total]

/-- Each design weight is the frame weight divided by the total. -/
private theorem incoherentRefuter185Scale_eq (slot : Fin 6) :
    incoherentRefuter185Scale slot
      = incoherentRefuter185Weight slot / incoherentRefuter185Total := by
  fin_cases slot <;>
    norm_num [incoherentRefuter185Scale, incoherentRefuter185Weight, incoherentRefuter185Total]

/-- Each design weight is positive. -/
private theorem incoherentRefuter185Scale_pos : ∀ slot, 0 < incoherentRefuter185Scale slot := by
  intro slot
  fin_cases slot <;> norm_num [incoherentRefuter185Scale]

/-- The design weights have the sum one. -/
private theorem incoherentRefuter185Scale_sum : (∑ slot, incoherentRefuter185Scale slot) = 1 := by
  simp [incoherentRefuter185Scale, Fin.sum_univ_six]
  norm_num

/-- **THE FRAME IDENTITY OF THE ALL-HEAVY REFUTER.** -/
theorem incoherentRefuter185_parseval :
    (∑ slot, incoherentRefuter185Weight slot • atomMatrix (incoherentRefuter185Ray slot)) = 1 := by
  ext rowIndex colIndex
  simp only [Matrix.sum_apply, Matrix.smul_apply, atomMatrix, Matrix.vecMulVec_apply,
    Fin.sum_univ_six, smul_eq_mul, incoherentRefuter185Ray, incoherentRefuter185Weight,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val, Matrix.tail_cons]
  fin_cases rowIndex <;> fin_cases colIndex <;> norm_num [Matrix.one_apply]

/-- **THE ALL-HEAVY REFUTER AS A WEIGHTED DESIGN.** -/
noncomputable def incoherentRefuter185Design : WeightedDesign 6 3 where
  atom := sqrtFrame (fun _ => incoherentRefuter185Total) incoherentRefuter185Ray
  weight := incoherentRefuter185Scale
  weight_pos := incoherentRefuter185Scale_pos
  weight_sum_one := incoherentRefuter185Scale_sum
  isParseval := by
    have hatom : ∀ slot, atomMatrix (sqrtFrame (fun _ => incoherentRefuter185Total)
        incoherentRefuter185Ray slot)
        = incoherentRefuter185Total • atomMatrix (incoherentRefuter185Ray slot) :=
      fun slot => atomMatrix_sqrtFrame (fun _ => incoherentRefuter185Total)
        incoherentRefuter185Ray slot incoherentRefuter185Total_pos.le
    have hcancel : ∀ slot, incoherentRefuter185Weight slot / incoherentRefuter185Total
        * incoherentRefuter185Total = incoherentRefuter185Weight slot :=
      fun slot => div_mul_cancel₀ _ incoherentRefuter185Total_pos.ne'
    simp only [hatom, smul_smul, incoherentRefuter185Scale_eq, hcancel]
    exact incoherentRefuter185_parseval

/-- The leverage of an atom is the integer leverage multiplied by the total. -/
private theorem incoherentRefuter185Design_leverage (slot : Fin 6) :
    leverageOf (incoherentRefuter185Design.atom slot)
      = incoherentRefuter185Total * leverageOf (incoherentRefuter185Ray slot) :=
  leverageOf_sqrtFrame (fun _ => incoherentRefuter185Total) incoherentRefuter185Ray slot
    incoherentRefuter185Total_pos.le

/-- The pairing of two atoms is the integer pairing multiplied by the total. -/
private theorem incoherentRefuter185Design_dot (slotOne slotTwo : Fin 6) :
    incoherentRefuter185Design.atom slotOne ⬝ᵥ incoherentRefuter185Design.atom slotTwo
      = incoherentRefuter185Total
        * (incoherentRefuter185Ray slotOne ⬝ᵥ incoherentRefuter185Ray slotTwo) := by
  show sqrtFrame (fun _ => incoherentRefuter185Total) incoherentRefuter185Ray slotOne
    ⬝ᵥ sqrtFrame (fun _ => incoherentRefuter185Total) incoherentRefuter185Ray slotTwo = _
  rw [sqrtFrame_dotProduct_sqrtFrame, Real.mul_self_sqrt incoherentRefuter185Total_pos.le]

/-- The share of an atom is its frame weight multiplied by its integer leverage. -/
private theorem incoherentRefuter185Design_atomShare (slot : Fin 6) :
    atomShare incoherentRefuter185Design slot
      = incoherentRefuter185Weight slot * leverageOf (incoherentRefuter185Ray slot) := by
  rw [atomShare, incoherentRefuter185Design_leverage]
  show incoherentRefuter185Scale slot * _ = _
  rw [incoherentRefuter185Scale_eq, div_mul_eq_mul_div, mul_div_assoc,
    mul_div_cancel_left₀ _ incoherentRefuter185Total_pos.ne']

/-- **THE REFUTER IS ALL-HEAVY.** -/
theorem incoherentRefuter185Design_allHeavy : AllHeavy incoherentRefuter185Design := by
  intro slot
  rw [incoherentRefuter185Design_leverage]
  fin_cases slot <;>
    norm_num [incoherentRefuter185Total, incoherentRefuter185Ray, leverageOf, Fin.sum_univ_three]

/-- **THE REFUTER IS BLOCKED AT MASS ONE.** -/
theorem incoherentRefuter185Design_blocked (slot : Fin 6) :
    3 * atomShare incoherentRefuter185Design slot ≤ 2 + incoherentRefuter185Design.weight slot := by
  rw [incoherentRefuter185Design_atomShare]
  show _ ≤ 2 + incoherentRefuter185Scale slot
  fin_cases slot <;>
    norm_num [incoherentRefuter185Weight, incoherentRefuter185Scale, incoherentRefuter185Ray,
      leverageOf, Fin.sum_univ_three]

/-- The edge signs of the refuter agree with the sign table `Gtz.incoherentRefuter185Neg`. -/
private theorem incoherentRefuter185Design_edgeSign (slotOne slotTwo : Fin 6) :
    edgeSign incoherentRefuter185Design slotOne slotTwo
      = if incoherentRefuter185Neg slotOne slotTwo then -1 else 1 := by
  rw [edgeSign]
  show (if 0 ≤ incoherentRefuter185Design.atom slotOne ⬝ᵥ incoherentRefuter185Design.atom slotTwo
      then (1 : ℝ) else -1) = _
  rw [incoherentRefuter185Design_dot]
  fin_cases slotOne <;> fin_cases slotTwo <;>
    norm_num [incoherentRefuter185Total, incoherentRefuter185Ray, incoherentRefuter185Neg,
      dotProduct, Fin.sum_univ_three]

/-- **THE LINK WORD OF THE REFUTER IS `185`.** -/
theorem incoherentRefuter185Design_linkWordOf : linkWordOf incoherentRefuter185Design = 185 := by
  rw [linkWordOf_eq_packTenBits_of_negTable incoherentRefuter185Design incoherentRefuter185Neg
    incoherentRefuter185Design_edgeSign]
  decide

/-- No pairing of the refuter is zero. -/
theorem incoherentRefuter185Design_atomPairing_ne_zero (slotOne slotTwo : Fin 6)
    (hne : slotOne ≠ slotTwo) : atomPairing incoherentRefuter185Design slotOne slotTwo ≠ 0 := by
  show incoherentRefuter185Design.atom slotOne ⬝ᵥ incoherentRefuter185Design.atom slotTwo ≠ 0
  rw [incoherentRefuter185Design_dot]
  fin_cases slotOne <;> fin_cases slotTwo <;>
    first
      | exact absurd rfl hne
      | norm_num [incoherentRefuter185Total, incoherentRefuter185Ray, dotProduct,
          Fin.sum_univ_three]

/-- The triple `{0, 1, 3}` of the refuter has a positive definite gap. -/
theorem incoherentRefuter185Design_posDef_013 :
    (subsetSum incoherentRefuter185Design {0, 1, 3} - 1).PosDef := by
  refine (subsetSum_posDef_iff_pairVocabulary incoherentRefuter185Design 0 1 3 (by decide)
    (by decide) (by decide)).mpr ⟨?_, ?_, ?_⟩
  · rw [incoherentRefuter185Design_leverage]
    norm_num [incoherentRefuter185Total, incoherentRefuter185Ray, leverageOf, Fin.sum_univ_three]
  · rw [pairGapMinor, incoherentRefuter185Design_leverage, incoherentRefuter185Design_leverage,
      incoherentRefuter185Design_dot]
    norm_num [incoherentRefuter185Total, incoherentRefuter185Ray, leverageOf, dotProduct,
      Fin.sum_univ_three]
  · rw [tripleGapDet]
    simp only [incoherentRefuter185Design_leverage, incoherentRefuter185Design_dot]
    norm_num [incoherentRefuter185Total, incoherentRefuter185Ray, leverageOf, dotProduct,
      Fin.sum_univ_three]

set_option maxHeartbeats 800000 in
/-- **NO INCOHERENT TRIPLE OF THE REFUTER DOMINATES.**  Each ordered incoherent triple of the word
`185` has a negative gap determinant. -/
theorem incoherentRefuter185Design_not_dominates_of_incoherent (first second third : Fin 6)
    (hfirstSecond : first ≠ second) (hfirstThird : first ≠ third) (hsecondThird : second ≠ third)
    (hinc : sectorIncoherent 185 first second third = true) :
    ¬ Dominates incoherentRefuter185Design ({first, second, third} : Finset (Fin 6)) := by
  fin_cases first <;> fin_cases second <;> fin_cases third <;>
    first
      | exact absurd rfl hfirstSecond
      | exact absurd rfl hfirstThird
      | exact absurd rfl hsecondThird
      | exact absurd hinc (by decide)
      | exact not_dominates_of_tripleGapDet_neg incoherentRefuter185Design _ _ _ (by decide)
          (by decide) (by decide) (by
            rw [tripleGapDet]
            simp only [incoherentRefuter185Design_leverage, incoherentRefuter185Design_dot]
            norm_num [incoherentRefuter185Total, incoherentRefuter185Ray, leverageOf, dotProduct,
              Fin.sum_univ_three])

/-- **THE INCOHERENT FAMILY RULE IS NOT CORRECT AT THE CLASS OF `185`**, in the all-heavy
blocked stratum. -/
theorem not_sectorIncoherentDominatorOnClass_oneEightyFive :
    ¬ SectorIncoherentDominatorOnClass 185 := by
  intro hrule
  obtain ⟨first, second, third, hfirstSecond, hfirstThird, hsecondThird, hinc, hdom⟩ :=
    hrule incoherentRefuter185Design incoherentRefuter185Design_allHeavy
      ⟨1, by rw [linkWordOf_relabelDesign, incoherentRefuter185Design_linkWordOf]; decide⟩
  rw [incoherentRefuter185Design_linkWordOf] at hinc
  exact incoherentRefuter185Design_not_dominates_of_incoherent first second third hfirstSecond
    hfirstThird hsecondThird hinc hdom

end Gtz
