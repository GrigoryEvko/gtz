/-
# The tie sign law, its zero-case companion, the primitive ceiling, and the four-set split

Lane D of the wave session.  Four items came in.  Each item was conclusion-searched
against the tree before any proof was written.  The verdicts:

* **Item 1, the sign law.**  The nonpositive half is the contrapositive of the
  landed producer `Gtz.pairGapMinor_nonpos_of_gapDet_pos`
  (`Gtz/Wave/GapDetPositiveInadmissible.lean`).  This module spends that producer
  and lands the wrapper in determinant form at a no-strict design.  The landed
  `Gtz.isTie_live_gapDet_nonpos` (`Gtz/Wave/TieGraphTrichotomy.lean`) asks for a
  full tie and a live triple.  The law here asks less: the no-strict half of a
  tie, one admissible pair, and the two heavy atoms of that pair.
* **Item 1, the equality companion.**  NEW.  A zero gap determinant with a
  positive pair minor and one heavy atom gives WEAK domination.  The proof is a
  cleared Jacobi split of the Gram gap quadratic form.  No eigenvalue and no
  interlacing enters.  At a tie the zero case becomes an exact criterion:
  the determinant is zero exactly when the triple dominates.
* **Item 2, the minor ceiling.**  The landed
  `Gtz.pairComplBudget_nonpos_of_isTie` (`Gtz/Wave/PairComplementBudget.lean`)
  carries the same inequality BEHIND the hypothesis `Gtz.GtzWeighted m 3`.  The
  unconditional form at a primitive `(6,3)` tie is new.  It lands here from the
  sign law, the landed pair budget `Gtz.weighted_tripleGapDet_pairCompl`, and
  the landed package `Gtz.allHeavy_of_isPrimitiveDesign_of_isTie_sixThree`.
* **Item 3, the four-set determinant split.**  NEW.  The gap determinant of four
  atoms splits into the four triple gap determinants, plus the six pair minors,
  plus the leverage excess.  The one landed relative is the unit-vector identity
  `Gtz.IsHollowInvolution.sum_det_one_add_submatrix_fourSet_eq`
  (`Gtz/Quantitative/GTransformGate.lean`).  The split here is weight-free and
  fully general, and the unit-vector identity is its special shadow.
* **Item 4, the equal-spectra bridge.**  FOUND LANDED, nothing to add:
  `Gtz.det_subsetSum_triple_sub_one_eq_det_tripleGram_sub_one`
  (`Gtz/Wave/GapDeterminantSignComplement.lean`) is the bridge verbatim, with
  the scalar value `Gtz.det_tripleGram_sub_one`
  (`Gtz/Wave/TripleDeterminantCells.lean`) and the square flip
  `Gtz.det_mul_transpose_sub_one_comm` (`Gtz/Quantitative/ChartHadamard.lean`).
* **The pair-poison corollary.**  FOUND LANDED, nothing to add:
  `Gtz.forall_pairGapMinor_nonpos_of_gapDet_pos` already turns one positive gap
  determinant into three nonpositive pair minors at a no-strict triple.

## The mechanism of the companion

Write `H` for the Gram gap of the triple, `alpha = l_a - 1` for the first
excess, and `q = q_ab` for the pair minor.  The quadratic form `Q` of `H`
obeys one hypothesis-free identity, the cleared Jacobi split:

  `alpha * q * Q(v) = q * S1(v)^2 + S2(v)^2 + alpha * D * v_2^2` ,

with `S1, S2` linear in `v` and `D` the triple gap determinant
(`Gtz.tripleGram_gap_jacobi_split`).  With `D = 0`, `alpha > 0` and `q > 0`
the right side is a sum of squares, so `Q` is nonnegative and the Gram gap is
positive semidefinite.  The landed square flip
`Gtz.posSemidef_transpose_mul_sub_one_comm` (`Gtz/LinAlg/PsdKit.lean`) then
moves the verdict to the subset sum, which is weak domination.

[MEASURED, exact rational arithmetic, before any Lean proof.  The Jacobi split
and the four-atom split both hold exactly on 200 random rational instances
each.  The four-set fixture at `Gtz.uniformTieDesign`, four-set `{2, 3, 4, 5}`:
the four triple gap determinants are all exactly `0`, the six pair minors are
`20/3, 5/3, 20/3, 20/3, 5/3, 20/3` with total `30`, the leverage excess is
`4 * (11/3) - 3 = 35/3`, and the four-set gap determinant is exactly
`125/3 = 0 + 30 + 35/3`.]
-/
import Gtz.Wave.GapDetPositiveInadmissible
import Gtz.Wave.TieGraphTrichotomy
import Gtz.Wave.WeightedDetCapture
import Gtz.Wave.PrimitiveTiePackage
import Gtz.LinAlg.PsdKit
import Gtz.Core.Sanity

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3200000

namespace Gtz

open Matrix Finset

variable {m : ℕ}

/-! ## 1. The sign law of a no-strict design -/

/-- **THE TIE SIGN LAW, POLYNOMIAL FORM.**  At a design with no strict triple
dominator, a triple through a strictly admissible heavy pair has nonpositive
gap determinant.  The third atom is FREE: no heaviness and no admissibility is
asked of it.  This is the contrapositive of the landed
`Gtz.pairGapMinor_nonpos_of_gapDet_pos`, read through the landed all-pair form. -/
theorem tripleGapDet_nonpos_of_pairGapMinor_pos (D : WeightedDesign m 3)
    (hno : ∀ C : Finset (Fin m), C.card = 3 → ¬ (subsetSum D C - 1).PosDef)
    {a b e : Fin m} (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e)
    (hm : 0 < pairGapMinor (D.atom a) (D.atom b))
    (hxa : 1 < leverageOf (D.atom a)) (hxb : 1 < leverageOf (D.atom b)) :
    tripleGapDet (D.atom a) (D.atom b) (D.atom e) ≤ 0 := by
  by_contra hcon
  push Not at hcon
  have hpair := (forall_pairGapMinor_nonpos_of_gapDet_pos D hab hae hbe hxa hxb
    (hno _ (card_triple_eq hab hae hbe)) hcon).1
  exact absurd hm (not_lt.mpr hpair)

/-- **THE TIE SIGN LAW, DETERMINANT FORM (the headline).**  The same law read
on the subset sum through the landed bridge
`Gtz.subsetSum_gapDet_eq_tripleGapDet`. -/
theorem gapDet_nonpos_of_pairGapMinor_pos (D : WeightedDesign m 3)
    (hno : ∀ C : Finset (Fin m), C.card = 3 → ¬ (subsetSum D C - 1).PosDef)
    {a b e : Fin m} (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e)
    (hm : 0 < pairGapMinor (D.atom a) (D.atom b))
    (hxa : 1 < leverageOf (D.atom a)) (hxb : 1 < leverageOf (D.atom b)) :
    (subsetSum D ({a, b, e} : Finset (Fin m)) - 1).det ≤ 0 := by
  rw [subsetSum_gapDet_eq_tripleGapDet D a b e hab hae hbe]
  exact tripleGapDet_nonpos_of_pairGapMinor_pos D hno hab hae hbe hm hxa hxb

/-! ## 2. The equality companion: the zero case is weak domination

The route is pure Schur algebra on the Gram gap, with cleared denominators.
No eigenvalue, no interlacing, no square root. -/

/-- **THE GRAM GAP QUADRATIC FORM, IN PAIR VOCABULARY.**  The form reads the
three excesses on the diagonal and the three pairings off it. -/
theorem tripleGram_gap_quadForm (a b c v : Fin 3 → ℝ) :
    v ⬝ᵥ ((tripleGram a b c - 1) *ᵥ v)
      = (leverageOf a - 1) * v 0 ^ 2 + (leverageOf b - 1) * v 1 ^ 2
        + (leverageOf c - 1) * v 2 ^ 2
        + 2 * (a ⬝ᵥ b) * (v 0 * v 1) + 2 * (a ⬝ᵥ c) * (v 0 * v 2)
        + 2 * (b ⬝ᵥ c) * (v 1 * v 2) := by
  have hrow : ∀ i : Fin 3, ((tripleGram a b c - 1) *ᵥ v) i
      = (tripleGram a b c - 1) i 0 * v 0 + (tripleGram a b c - 1) i 1 * v 1
        + (tripleGram a b c - 1) i 2 * v 2 := by
    intro i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hdot : v ⬝ᵥ ((tripleGram a b c - 1) *ᵥ v)
      = v 0 * ((tripleGram a b c - 1) *ᵥ v) 0
        + v 1 * ((tripleGram a b c - 1) *ᵥ v) 1
        + v 2 * ((tripleGram a b c - 1) *ᵥ v) 2 := by
    simp only [dotProduct, Fin.sum_univ_three]
  rw [hdot, hrow 0, hrow 1, hrow 2, gap_zero_zero, gap_zero_one, gap_zero_two,
    gap_one_zero, gap_one_one, gap_one_two, gap_two_zero, gap_two_one, gap_two_two]
  ring

/-- **THE CLEARED JACOBI SPLIT.**  One hypothesis-free identity: the Gram gap
quadratic form, scaled by the first excess and the pair minor, is a weighted
sum of two squares plus the gap determinant against the last coordinate.  The
scale clears every denominator of the classical Jacobi decomposition. -/
theorem tripleGram_gap_jacobi_split (a b c v : Fin 3 → ℝ) :
    (leverageOf a - 1) * pairGapMinor a b
        * ((leverageOf a - 1) * v 0 ^ 2 + (leverageOf b - 1) * v 1 ^ 2
          + (leverageOf c - 1) * v 2 ^ 2
          + 2 * (a ⬝ᵥ b) * (v 0 * v 1) + 2 * (a ⬝ᵥ c) * (v 0 * v 2)
          + 2 * (b ⬝ᵥ c) * (v 1 * v 2))
      = pairGapMinor a b
          * ((leverageOf a - 1) * v 0 + (a ⬝ᵥ b) * v 1 + (a ⬝ᵥ c) * v 2) ^ 2
        + (pairGapMinor a b * v 1
            + ((leverageOf a - 1) * (b ⬝ᵥ c) - (a ⬝ᵥ b) * (a ⬝ᵥ c)) * v 2) ^ 2
        + (leverageOf a - 1) * tripleGapDet a b c * v 2 ^ 2 := by
  simp only [pairGapMinor, tripleGapDet]
  ring

/-- **THE ZERO CASE IS POSITIVE SEMIDEFINITE.**  A zero gap determinant with a
positive pair minor and one strictly heavy atom makes the Gram gap positive
semidefinite: the Jacobi split degenerates to a sum of squares.  The second
atom needs no hypothesis — the positive minor transports the heaviness. -/
theorem posSemidef_tripleGram_sub_one_of_tripleGapDet_eq_zero
    {a b c : Fin 3 → ℝ} (hxa : 1 < leverageOf a) (hq : 0 < pairGapMinor a b)
    (hdet : tripleGapDet a b c = 0) :
    (tripleGram a b c - 1).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨isHermitian_of_transpose_eq (tripleGram_sub_one_symm a b c), fun v => ?_⟩
  rw [star_trivial, tripleGram_gap_quadForm a b c v]
  have hsplit := tripleGram_gap_jacobi_split a b c v
  rw [hdet, mul_zero, zero_mul, add_zero] at hsplit
  have hterm1 : 0 ≤ pairGapMinor a b
      * ((leverageOf a - 1) * v 0 + (a ⬝ᵥ b) * v 1 + (a ⬝ᵥ c) * v 2) ^ 2 :=
    mul_nonneg hq.le (sq_nonneg _)
  have hterm2 : 0 ≤ (pairGapMinor a b * v 1
      + ((leverageOf a - 1) * (b ⬝ᵥ c) - (a ⬝ᵥ b) * (a ⬝ᵥ c)) * v 2) ^ 2 :=
    sq_nonneg _
  have hscale : 0 < (leverageOf a - 1) * pairGapMinor a b :=
    mul_pos (by linarith) hq
  nlinarith [hsplit, hterm1, hterm2, hscale]

/-- **THE EQUALITY COMPANION.**  At any `(m,3)` design, a triple through a
strictly admissible pair with one heavy atom and a ZERO gap determinant
dominates WEAKLY.  The landed square flip
`Gtz.posSemidef_transpose_mul_sub_one_comm` moves the Gram verdict to the
subset sum.  No tie and no no-strict hypothesis is needed. -/
theorem dominates_of_gapDet_eq_zero_of_pairGapMinor_pos (D : WeightedDesign m 3)
    {a b e : Fin m} (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e)
    (hm : 0 < pairGapMinor (D.atom a) (D.atom b))
    (hxa : 1 < leverageOf (D.atom a))
    (hdet : (subsetSum D ({a, b, e} : Finset (Fin m)) - 1).det = 0) :
    Dominates D ({a, b, e} : Finset (Fin m)) := by
  have hpoly : tripleGapDet (D.atom a) (D.atom b) (D.atom e) = 0 := by
    rw [← subsetSum_gapDet_eq_tripleGapDet D a b e hab hae hbe]
    exact hdet
  have hgram := posSemidef_tripleGram_sub_one_of_tripleGapDet_eq_zero hxa hm hpoly
  show (subsetSum D ({a, b, e} : Finset (Fin m)) - 1).PosSemidef
  rw [subsetSum_triple_eq_mul_transpose D a b e hab hae hbe]
  exact (posSemidef_transpose_mul_sub_one_comm _).mp hgram

/-- **THE EXACT CRITERION AT A TIE.**  On a triple through a strictly
admissible heavy pair, a tie decides weak domination by ONE polynomial
equation: the gap determinant is zero exactly when the triple dominates.  The
forward half is the equality companion.  The reverse half is the landed
`Gtz.gapDet_eq_zero_of_dominates_of_isTie`. -/
theorem gapDet_eq_zero_iff_dominates_of_isTie (D : WeightedDesign m 3)
    (htie : IsTie D) {a b e : Fin m} (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e)
    (hm : 0 < pairGapMinor (D.atom a) (D.atom b))
    (hxa : 1 < leverageOf (D.atom a)) :
    (subsetSum D ({a, b, e} : Finset (Fin m)) - 1).det = 0
      ↔ Dominates D ({a, b, e} : Finset (Fin m)) := by
  constructor
  · exact dominates_of_gapDet_eq_zero_of_pairGapMinor_pos D hab hae hbe hm hxa
  · exact gapDet_eq_zero_of_dominates_of_isTie D htie (card_triple_eq hab hae hbe)

/-! ## 3. The minor ceiling at a primitive tie

The landed `Gtz.pairComplBudget_nonpos_of_isTie` proves the same inequality
behind `Gtz.GtzWeighted m 3`.  Primitivity replaces that hypothesis: the landed
all-heavy package supplies strict heaviness, and the sign law caps every
completion of an admissible pair. -/

/-- **THE MINOR CEILING.**  At a primitive `(6,3)` tie every pair obeys

  `2 * q_ab * (t_a + t_b) <= x_a * (1 - t_b) + x_b * (1 - t_a)` ,

with `x = leverage - 1`.  For a positive minor the four completions have
nonpositive gap determinant by the sign law, so the landed pair budget
`Gtz.weighted_tripleGapDet_pairCompl` is nonpositive.  For a nonpositive minor
the left side is nonpositive and the right side is positive by heaviness. -/
theorem pairComplBudget_nonpos_of_isTie_of_isPrimitiveDesign
    (D : WeightedDesign 6 3) (htie : IsTie D) (hprim : IsPrimitiveDesign D)
    {a b : Fin 6} (hab : a ≠ b) :
    2 * pairGapMinor (D.atom a) (D.atom b) * (D.weight a + D.weight b)
      ≤ (leverageOf (D.atom a) - 1) * (1 - D.weight b)
        + (leverageOf (D.atom b) - 1) * (1 - D.weight a) := by
  have hheavy := allHeavy_of_isPrimitiveDesign_of_isTie_sixThree D hprim htie
  have hwa : D.weight a < 1 := weight_lt_one D (by norm_num) a
  have hwb : D.weight b < 1 := weight_lt_one D (by norm_num) b
  rcases le_or_gt (pairGapMinor (D.atom a) (D.atom b)) 0 with hq | hq
  · have hxa := hheavy a
    have hxb := hheavy b
    have hleft : 2 * pairGapMinor (D.atom a) (D.atom b)
        * (D.weight a + D.weight b) ≤ 0 := by
      nlinarith [hq, D.weight_pos a, D.weight_pos b]
    have hright1 : 0 ≤ (leverageOf (D.atom a) - 1) * (1 - D.weight b) :=
      mul_nonneg (by linarith) (by linarith)
    have hright2 : 0 ≤ (leverageOf (D.atom b) - 1) * (1 - D.weight a) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  · have hkey := weighted_tripleGapDet_pairCompl D hab
    have hnonpos : ∑ r ∈ ({a, b} : Finset (Fin 6))ᶜ,
        D.weight r * tripleGapDet (D.atom a) (D.atom b) (D.atom r) ≤ 0 := by
      refine Finset.sum_nonpos fun r hr => ?_
      have hmem := Finset.mem_compl.mp hr
      have hra : r ≠ a := fun h => hmem (by simp [h])
      have hrb : r ≠ b := fun h => hmem (by simp [h])
      have hdet := tripleGapDet_nonpos_of_pairGapMinor_pos D htie.2 hab
        (Ne.symm hra) (Ne.symm hrb) hq (hheavy a) (hheavy b)
      nlinarith [(D.weight_pos r).le, hdet]
    linarith [hkey, hnonpos]

/-! ## 4. The four-set determinant split

The gap determinant of a four-atom sum is NOT free of the triples: it is
exactly their total, plus the six pair minors, plus the leverage excess.  The
identity is hypothesis-free and weight-free. -/

/-- **THE FOUR-ATOM SPLIT.**  For any four vectors,

  `det(aa' + bb' + cc' + dd' - 1)
      = (D_abc + D_abd + D_acd + D_bcd) + (six pair minors) + (L - 3)` ,

with `D` the triple gap determinant and `L` the leverage total.  One
polynomial identity in twelve coordinates. -/
theorem det_add_four_atomMatrix_sub_one (a b c d : Fin 3 → ℝ) :
    (atomMatrix a + atomMatrix b + atomMatrix c + atomMatrix d - 1).det
      = (tripleGapDet a b c + tripleGapDet a b d + tripleGapDet a c d
          + tripleGapDet b c d)
        + (pairGapMinor a b + pairGapMinor a c + pairGapMinor a d
          + pairGapMinor b c + pairGapMinor b d + pairGapMinor c d)
        + (leverageOf a + leverageOf b + leverageOf c + leverageOf d - 3) := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.sub_apply, Matrix.add_apply, atomMatrix, Matrix.vecMulVec_apply,
    tripleGapDet, pairGapMinor, leverageOf, dotProduct, Fin.sum_univ_three,
    Matrix.one_apply, Fin.isValue]
  norm_num [Fin.ext_iff]
  ring

/-- **THE FOUR-SET SPLIT AT A DESIGN.**  The gap determinant of a four-set is
the total of its four triple gap determinants, plus its six pair minors, plus
its leverage excess.

[The fixture: at `Gtz.uniformTieDesign` on the four-set `{2, 3, 4, 5}` the
triple terms are all `0`, the minor total is `30`, the excess is `35/3`, and
the four-set gap determinant is `125/3`.  Checked exactly.] -/
theorem subsetSum_fourSet_gapDet_split (D : WeightedDesign m 3)
    {a b c d : Fin m} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (subsetSum D ({a, b, c, d} : Finset (Fin m)) - 1).det
      = ((subsetSum D ({a, b, c} : Finset (Fin m)) - 1).det
          + (subsetSum D ({a, b, d} : Finset (Fin m)) - 1).det
          + (subsetSum D ({a, c, d} : Finset (Fin m)) - 1).det
          + (subsetSum D ({b, c, d} : Finset (Fin m)) - 1).det)
        + (pairGapMinor (D.atom a) (D.atom b) + pairGapMinor (D.atom a) (D.atom c)
          + pairGapMinor (D.atom a) (D.atom d) + pairGapMinor (D.atom b) (D.atom c)
          + pairGapMinor (D.atom b) (D.atom d) + pairGapMinor (D.atom c) (D.atom d))
        + (leverageOf (D.atom a) + leverageOf (D.atom b) + leverageOf (D.atom c)
          + leverageOf (D.atom d) - 3) := by
  have hsum : subsetSum D ({a, b, c, d} : Finset (Fin m))
      = atomMatrix (D.atom a) + atomMatrix (D.atom b) + atomMatrix (D.atom c)
        + atomMatrix (D.atom d) := by
    rw [subsetSum, Finset.sum_insert (by simp [hab, hac, had]),
      Finset.sum_insert (by simp [hbc, hbd]), Finset.sum_insert (by simp [hcd]),
      Finset.sum_singleton]
    abel
  rw [hsum, det_add_four_atomMatrix_sub_one,
    subsetSum_gapDet_eq_tripleGapDet D a b c hab hac hbc,
    subsetSum_gapDet_eq_tripleGapDet D a b d hab had hbd,
    subsetSum_gapDet_eq_tripleGapDet D a c d hac had hcd,
    subsetSum_gapDet_eq_tripleGapDet D b c d hbc hbd hcd]

/-- **THE FOUR-SET CEILING AT A TIE.**  At a tie, a four-set of pairwise
admissible heavy atoms has its gap determinant capped by the six pair minors
plus the leverage excess: the landed four-vertex saturation
`Gtz.isTie_heavyFour_admissible_gapDet_nonpos` erases the triple terms of the
split. -/
theorem fourSet_gapDet_le_of_isTie_of_heavyFour (D : WeightedDesign m 3)
    (htie : IsTie D) {a b c d : Fin m}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hha : HeavyAtom D a) (hhb : HeavyAtom D b) (hhc : HeavyAtom D c)
    (hhd : HeavyAtom D d)
    (pab : AdmissiblePair (D.atom a) (D.atom b))
    (pac : AdmissiblePair (D.atom a) (D.atom c))
    (pad : AdmissiblePair (D.atom a) (D.atom d))
    (pbc : AdmissiblePair (D.atom b) (D.atom c))
    (pbd : AdmissiblePair (D.atom b) (D.atom d))
    (pcd : AdmissiblePair (D.atom c) (D.atom d)) :
    (subsetSum D ({a, b, c, d} : Finset (Fin m)) - 1).det
      ≤ (pairGapMinor (D.atom a) (D.atom b) + pairGapMinor (D.atom a) (D.atom c)
          + pairGapMinor (D.atom a) (D.atom d) + pairGapMinor (D.atom b) (D.atom c)
          + pairGapMinor (D.atom b) (D.atom d) + pairGapMinor (D.atom c) (D.atom d))
        + (leverageOf (D.atom a) + leverageOf (D.atom b) + leverageOf (D.atom c)
          + leverageOf (D.atom d) - 3) := by
  obtain ⟨h1, h2, h3, h4⟩ := isTie_heavyFour_admissible_gapDet_nonpos D htie
    hab hac had hbc hbd hcd hha hhb hhc hhd pab pac pad pbc pbd pcd
  rw [subsetSum_fourSet_gapDet_split D hab hac had hbc hbd hcd,
    subsetSum_gapDet_eq_tripleGapDet D a b c hab hac hbc,
    subsetSum_gapDet_eq_tripleGapDet D a b d hab had hbd,
    subsetSum_gapDet_eq_tripleGapDet D a c d hac had hcd,
    subsetSum_gapDet_eq_tripleGapDet D b c d hbc hbd hcd]
  linarith [h1, h2, h3, h4]

end Gtz
