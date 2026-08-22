/-
# The cardinality ladder of a `(6,3)` tie

At six labels and rank three the co-reading matrix `Omega` is one `6 x 6` positive
semidefinite matrix of rank three, and EVERY domination question is a principal
block of it.  The landed downdate criterion
(`Gtz.dominates_iff_posSemidef_one_sub_coReading`) reads a subset `S` through the
block of `1 - Omega` at the complement of `S`:

    S dominates          <->  the block of  1 - Omega  at  S^c  is positive semidefinite
    S dominates strictly <->  the same block is positive definite.

So the four cardinalities of interest read four block sizes:

| cardinality of `S` | block size | landed status at a primitive tie |
|---|---|---|
| 6 | `0 x 0` | strict |
| 5 | `1 x 1` | strict, all six (`Gtz.forall_posDef_gap_erase_of_isPrimitiveDesign_of_isTie`) |
| 4 | `2 x 2` | at least one strict (`Gtz.exists_posDef_gap_erase_pair_of_isPrimitiveDesign_of_isTie`) |
| 3 | `3 x 3` | none strict, at least one weak (`Gtz.IsTie`) |

This module supplies the `3 x 3` rung, which nobody had stated, and the exact
arithmetic that joins the rungs.

## What is new here

* **`Gtz.not_posDef_coTripleBlock_of_isTie`** -- at EVERY `(6,3)` tie, every one of
  the twenty `3 x 3` co-blocks fails to be positive definite.  This is the sharp
  form of the two landed weakenings
  `Gtz.one_le_sum_totalGapReading_triple_of_isTie` (the trace of the block is at
  least one) and `Gtz.one_le_sum_sq_coPairing_triple_of_isTie` (the squared
  Frobenius norm of the block is at least one), each of which follows from it.
  No primitivity, no all-heavy clause, no dual.

* **`Gtz.coTripleMinor`** -- the determinant of that block, written in the pair
  vocabulary of the chart: three co-atom readings and three co-pairings, no matrix.
  `Gtz.coTripleMinor_eq_det` is the bridge.

* **`Gtz.ladderTrichotomy_of_isTie`** -- the rungs cannot all hold.  At every tie
  and every triple `a, b, c`, at least one of these three is true:
  the co-atom reading of `a` is at least one (a five-set fails),
  the co-pair minor of `a, b` is not positive (a four-set fails),
  the co-triple minor is not positive (the triple's own determinant turns).
  `Gtz.ladder_of_isPrimitiveDesign_of_isTie` removes the first branch, because the
  five-set rung is landed at a primitive tie.

* **`Gtz.dominates_compl_triple_iff_coTripleMinor_nonneg`** -- ON THE STRATUM where
  every four-set is strict, domination of a triple is ONE determinant sign.  The
  cell `GtzWeighted 6 3` restricted to that stratum becomes
  `Gtz.exists_dominating_triple_iff_exists_coTripleMinor_nonneg`: twenty `3 x 3`
  determinants, one sign question.

* **`Gtz.not_dominates_of_fourCoplanar`** and
  `Gtz.coPairMinor_nonpos_of_fourCoplanar` -- the exact mechanism by which the
  four-set rung breaks.  Four coplanar atoms carry squared volume zero, a weak
  dominator carries squared volume at least one
  (`Gtz.one_le_det_subsetSum_of_dominates`), so a coplanar four-set never
  dominates, and the co-pair minor of the complementary pair is not positive.
  At a primitive tie this obstruction is silent, because
  `Gtz.not_fourCoplanar_of_isPrimitiveDesign_of_isTie` forbids four coplanar atoms.

## The shape of the argument

Everything runs through one dictionary.  `Gtz.posDef_finThree_iff_leadingMinors`
turns positive definiteness of a symmetric `3 x 3` into three scalar signs, and the
three signs of the co-block are exactly the three rungs: the diagonal entry is the
five-set reading, the leading `2 x 2` minor is `Gtz.coPairMinor`, and the
determinant is `Gtz.coTripleMinor`.  The tie refuses the whole block, so it refuses
at least one sign.

## Where the ladder was measured

[MEASURED outside Lean, in double precision, and reported for the record only.  The
`(6,3)` split diamond `Gtz.sixSplitDiamondDesign` is an exact tie whose co-reading
diagonal is `(1/3, 3/4, 3/4, 3/4, 3/4, 1/3)`.  Twelve of its twenty triples
dominate and none strictly.  Thirteen of its fifteen four-sets dominate strictly,
and the two that fail are exactly the two whose four atoms are coplanar -- the two
four-sets that carry both copies of the split spine together with a two-edge path.
So the coplanar obstruction of Part 7 is the whole of the failure there.  Away from
the split, at designs whose weights, primitivity margin and four-set volumes are all
bounded away from zero, a non-positive co-pair minor was still reached, but only at
designs whose triple gap was of order `1e-4`.  No design with a non-positive co-pair
minor and healthy margins was driven below that gap.  Nothing in this paragraph is
claimed as a theorem.]
-/
import Gtz.Wave.HChartSynthesis
import Gtz.Wave.PrimitiveTieSharpTransport
import Gtz.Wave.ComplementVolumeRowLaw
import Gtz.Wave.CoweightedMemberLedger
import Gtz.Wave.PairBracketMass
import Gtz.Design.KFourBandAtlas
import Gtz.Reduction.PrincipalMinorsThree

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

open Matrix Finset

variable {m k : ℕ}

/-! ## Part 1 — the triple selection

The three-element analogue of `Gtz.pairPick`.  It carries the same two facts: it is
injective on distinct labels, and its image is the three-element set. -/

/-- The three-element selection of three labels. -/
def triplePick (a b c : Fin m) : Fin 3 → Fin m := ![a, b, c]

@[simp] theorem triplePick_zero (a b c : Fin m) : triplePick a b c 0 = a := rfl

@[simp] theorem triplePick_one (a b c : Fin m) : triplePick a b c 1 = b := rfl

@[simp] theorem triplePick_two (a b c : Fin m) : triplePick a b c 2 = c := rfl

set_option linter.unusedSimpArgs false in
theorem triplePick_injective {a b c : Fin m} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Function.Injective (triplePick a b c) := by
  intro left right hlr
  fin_cases left <;> fin_cases right <;>
    simp only [triplePick, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two] at hlr ⊢ <;>
    first
      | rfl
      | exact absurd hlr hab
      | exact absurd hlr.symm hab
      | exact absurd hlr hac
      | exact absurd hlr.symm hac
      | exact absurd hlr hbc
      | exact absurd hlr.symm hbc

theorem image_triplePick {a b c : Fin m} :
    Finset.image (triplePick a b c) Finset.univ = {a, b, c} := by
  classical
  ext label
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨slot, hslot⟩
    fin_cases slot
    · exact Or.inl hslot.symm
    · exact Or.inr (Or.inl hslot.symm)
    · exact Or.inr (Or.inr hslot.symm)
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

/-- The three-element index set of three distinct labels.  A twin of
`Gtz.card_triple`, kept here under a name of its own so that this module and
`Gtz.Wave.BranchBProductKill` can sit in one import graph. -/
theorem card_ladderTriple {a b c : Fin m} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset (Fin m)).card = 3 := by
  classical
  rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
    Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]

/-! ## Part 2 — the co-block of a triple and its determinant

`Gtz.coReadingMatrix` at a triple selection is the `3 x 3` Gram matrix of the three
atoms in the metric of the total gap.  Its diagonal entries are the co-atom
readings and its off-diagonal entries are the co-pairings, so the block
`1 - Omega` is written entirely in the chart's pair vocabulary. -/

/-- **THE CO-BLOCK OF A TRIPLE**: the `3 x 3` matrix whose positive definiteness
decides strict domination by the COMPLEMENTARY triple. -/
noncomputable def coTripleBlock (D : WeightedDesign m k) (a b c : Fin m) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  (1 : Matrix (Fin 3) (Fin 3) ℝ) - coReadingMatrix D (triplePick a b c)

theorem coTripleBlock_zero_zero (D : WeightedDesign m k) (a b c : Fin m) :
    coTripleBlock D a b c 0 0 = 1 - totalGapReading D a := by
  show (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 0 - coReadingMatrix D (triplePick a b c) 0 0 = _
  rw [Matrix.one_apply_eq, coReadingMatrix_diag]
  rfl

theorem coTripleBlock_one_one (D : WeightedDesign m k) (a b c : Fin m) :
    coTripleBlock D a b c 1 1 = 1 - totalGapReading D b := by
  show (1 : Matrix (Fin 3) (Fin 3) ℝ) 1 1 - coReadingMatrix D (triplePick a b c) 1 1 = _
  rw [Matrix.one_apply_eq, coReadingMatrix_diag]
  rfl

theorem coTripleBlock_two_two (D : WeightedDesign m k) (a b c : Fin m) :
    coTripleBlock D a b c 2 2 = 1 - totalGapReading D c := by
  show (1 : Matrix (Fin 3) (Fin 3) ℝ) 2 2 - coReadingMatrix D (triplePick a b c) 2 2 = _
  rw [Matrix.one_apply_eq, coReadingMatrix_diag]
  rfl

private theorem coTripleBlock_off (D : WeightedDesign m k) (a b c : Fin m)
    {leftSlot rightSlot : Fin 3} (hne : leftSlot ≠ rightSlot) :
    coTripleBlock D a b c leftSlot rightSlot
      = -coPairing D (triplePick a b c leftSlot) (triplePick a b c rightSlot) := by
  show (1 : Matrix (Fin 3) (Fin 3) ℝ) leftSlot rightSlot
    - coReadingMatrix D (triplePick a b c) leftSlot rightSlot = _
  rw [Matrix.one_apply_ne hne, coReadingMatrix_apply, coPairing]
  ring

theorem coTripleBlock_zero_one (D : WeightedDesign m k) (a b c : Fin m) :
    coTripleBlock D a b c 0 1 = -coPairing D a b := coTripleBlock_off D a b c (by decide)

theorem coTripleBlock_zero_two (D : WeightedDesign m k) (a b c : Fin m) :
    coTripleBlock D a b c 0 2 = -coPairing D a c := coTripleBlock_off D a b c (by decide)

theorem coTripleBlock_one_two (D : WeightedDesign m k) (a b c : Fin m) :
    coTripleBlock D a b c 1 2 = -coPairing D b c := coTripleBlock_off D a b c (by decide)

theorem coTripleBlock_one_zero (D : WeightedDesign m k) (a b c : Fin m) :
    coTripleBlock D a b c 1 0 = -coPairing D a b := by
  rw [coTripleBlock_off D a b c (by decide)]
  show -coPairing D b a = _
  rw [coPairing_comm]

theorem coTripleBlock_two_zero (D : WeightedDesign m k) (a b c : Fin m) :
    coTripleBlock D a b c 2 0 = -coPairing D a c := by
  rw [coTripleBlock_off D a b c (by decide)]
  show -coPairing D c a = _
  rw [coPairing_comm]

theorem coTripleBlock_two_one (D : WeightedDesign m k) (a b c : Fin m) :
    coTripleBlock D a b c 2 1 = -coPairing D b c := by
  rw [coTripleBlock_off D a b c (by decide)]
  show -coPairing D c b = _
  rw [coPairing_comm]

theorem coTripleBlock_transpose (D : WeightedDesign m k) (a b c : Fin m) :
    (coTripleBlock D a b c)ᵀ = coTripleBlock D a b c := by
  rw [coTripleBlock, Matrix.transpose_sub, Matrix.transpose_one, coReadingMatrix_transpose]

/-- **THE CO-TRIPLE MINOR**: the determinant of the co-block, in the pair
vocabulary.  Three co-atom readings, three co-pairings, no matrix. -/
noncomputable def coTripleMinor (D : WeightedDesign m k) (a b c : Fin m) : ℝ :=
  (1 - totalGapReading D a) * (1 - totalGapReading D b) * (1 - totalGapReading D c)
    - (1 - totalGapReading D a) * coPairing D b c ^ 2
    - (1 - totalGapReading D b) * coPairing D a c ^ 2
    - (1 - totalGapReading D c) * coPairing D a b ^ 2
    - 2 * coPairing D a b * coPairing D a c * coPairing D b c

theorem coTripleMinor_eq_det (D : WeightedDesign m k) (a b c : Fin m) :
    coTripleMinor D a b c = (coTripleBlock D a b c).det := by
  rw [Matrix.det_fin_three, coTripleBlock_zero_zero, coTripleBlock_one_one,
    coTripleBlock_two_two, coTripleBlock_zero_one, coTripleBlock_zero_two,
    coTripleBlock_one_two, coTripleBlock_one_zero, coTripleBlock_two_zero,
    coTripleBlock_two_one, coTripleMinor]
  ring

/-- The co-triple minor does not see the order of its three labels: swap the first
two. -/
theorem coTripleMinor_swap_left (D : WeightedDesign m k) (a b c : Fin m) :
    coTripleMinor D a b c = coTripleMinor D b a c := by
  rw [coTripleMinor, coTripleMinor, coPairing_comm D b a]
  ring

/-- The co-triple minor does not see the order of its three labels: swap the last
two. -/
theorem coTripleMinor_swap_right (D : WeightedDesign m k) (a b c : Fin m) :
    coTripleMinor D a b c = coTripleMinor D a c b := by
  rw [coTripleMinor, coTripleMinor, coPairing_comm D c b]
  ring

/-! ## Part 3 — the three rungs are the three leading minors

The landed `Gtz.posDef_finThree_iff_leadingMinors` turns positive definiteness of a
symmetric `3 x 3` into three scalar signs.  At the co-block those three signs are
the five-set rung, the four-set rung and the triple's own determinant. -/

/-- **THE CO-BLOCK IS POSITIVE DEFINITE EXACTLY WHEN THE THREE RUNGS HOLD.** -/
theorem posDef_coTripleBlock_iff (D : WeightedDesign m k) (a b c : Fin m) :
    (coTripleBlock D a b c).PosDef
      ↔ totalGapReading D a < 1 ∧ 0 < coPairMinor D a b ∧ 0 < coTripleMinor D a b c := by
  rw [posDef_finThree_iff_leadingMinors _ (coTripleBlock_transpose D a b c),
    coTripleBlock_zero_zero, coTripleBlock_one_one, coTripleBlock_two_two,
    coTripleBlock_zero_one, coTripleBlock_zero_two, coTripleBlock_one_two]
  constructor
  · rintro ⟨hdiag, hminor, hdet⟩
    refine ⟨by linarith, ?_, ?_⟩
    · rw [coPairMinor]; nlinarith [hminor]
    · rw [coTripleMinor]; nlinarith [hdet]
  · rintro ⟨hread, hminor, hdet⟩
    rw [coPairMinor] at hminor
    rw [coTripleMinor] at hdet
    exact ⟨by linarith, by nlinarith [hminor], by nlinarith [hdet]⟩

/-- **THE CO-BLOCK IS POSITIVE SEMIDEFINITE ONCE THE THREE READINGS, THE THREE PAIR
MINORS AND THE DETERMINANT ARE NONNEGATIVE.**  The seven principal minors of the
`3 x 3` block are exactly these seven scalars. -/
theorem posSemidef_coTripleBlock_of_minors (D : WeightedDesign m k) (a b c : Fin m)
    (hreadA : totalGapReading D a ≤ 1) (hreadB : totalGapReading D b ≤ 1)
    (hreadC : totalGapReading D c ≤ 1)
    (hab : 0 ≤ coPairMinor D a b) (hac : 0 ≤ coPairMinor D a c)
    (hbc : 0 ≤ coPairMinor D b c) (hdet : 0 ≤ coTripleMinor D a b c) :
    (coTripleBlock D a b c).PosSemidef := by
  refine posSemidef_three_of_principalMinors (coTripleBlock_transpose D a b c)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [coTripleBlock_zero_zero]; linarith
  · rw [coTripleBlock_one_one]; linarith
  · rw [coTripleBlock_two_two]; linarith
  · rw [coTripleBlock_zero_zero, coTripleBlock_one_one, coTripleBlock_zero_one]
    rw [coPairMinor] at hab; nlinarith [hab]
  · rw [coTripleBlock_zero_zero, coTripleBlock_two_two, coTripleBlock_zero_two]
    rw [coPairMinor] at hac; nlinarith [hac]
  · rw [coTripleBlock_one_one, coTripleBlock_two_two, coTripleBlock_one_two]
    rw [coPairMinor] at hbc; nlinarith [hbc]
  · rw [← coTripleMinor_eq_det]; exact hdet

/-- The determinant of a positive semidefinite co-block is nonnegative. -/
theorem coTripleMinor_nonneg_of_posSemidef (D : WeightedDesign m k) (a b c : Fin m)
    (hpsd : (coTripleBlock D a b c).PosSemidef) : 0 ≤ coTripleMinor D a b c := by
  rw [coTripleMinor_eq_det]; exact hpsd.det_nonneg

/-! ## Part 4 — the dictionary with domination at `(6,3)`

At six labels the complement of a triple is a triple, so the co-block of `a, b, c`
decides the triple `{a,b,c}ᶜ`. -/

theorem compl_triple_card {a b c : Fin 6} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (({a, b, c} : Finset (Fin 6))ᶜ).card = 3 := by
  classical
  rw [Finset.card_compl, card_ladderTriple hab hac hbc, Fintype.card_fin]

private theorem compl_image_triplePick {a b c : Fin 6} :
    Finset.image (triplePick a b c) Finset.univ = ((({a, b, c} : Finset (Fin 6))ᶜ)ᶜ) := by
  classical
  rw [compl_compl]; exact image_triplePick

/-- **STRICT DOMINATION BY THE COMPLEMENTARY TRIPLE IS THE CO-BLOCK BEING POSITIVE
DEFINITE.** -/
theorem posDef_gap_compl_triple_iff (D : WeightedDesign 6 3) {a b c : Fin 6}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (subsetSum D (({a, b, c} : Finset (Fin 6))ᶜ) - 1).PosDef
      ↔ (coTripleBlock D a b c).PosDef :=
  posDef_gap_iff_posDef_one_sub_coReading D (by norm_num)
    (triplePick_injective hab hac hbc) _ compl_image_triplePick

/-- **DOMINATION BY THE COMPLEMENTARY TRIPLE IS THE CO-BLOCK BEING POSITIVE
SEMIDEFINITE.** -/
theorem dominates_compl_triple_iff (D : WeightedDesign 6 3) {a b c : Fin 6}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Dominates D (({a, b, c} : Finset (Fin 6))ᶜ)
      ↔ (coTripleBlock D a b c).PosSemidef :=
  dominates_iff_posSemidef_one_sub_coReading D (by norm_num)
    (triplePick_injective hab hac hbc) _ compl_image_triplePick

/-! ## Part 5 — the ladder at a tie

A tie refuses a strict dominator of size three.  Through the dictionary that is a
refusal of positive definiteness at every one of the twenty `3 x 3` co-blocks. -/

/-- **EVERY TRIPLE CO-BLOCK OF A `(6,3)` TIE FAILS TO BE POSITIVE DEFINITE.**

Unconditional: no primitivity, no all-heavy clause, no dual.  This is the sharp
`3 x 3` rung.  The two landed weakenings
`Gtz.one_le_sum_totalGapReading_triple_of_isTie` and
`Gtz.one_le_sum_sq_coPairing_triple_of_isTie` read the trace and the squared
Frobenius norm of the same block, and each follows from this refusal. -/
theorem not_posDef_coTripleBlock_of_isTie (D : WeightedDesign 6 3) (htie : IsTie D)
    {a b c : Fin 6} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ¬ (coTripleBlock D a b c).PosDef := by
  intro hpos
  exact htie.2 (({a, b, c} : Finset (Fin 6))ᶜ) (compl_triple_card hab hac hbc)
    ((posDef_gap_compl_triple_iff D hab hac hbc).mpr hpos)

/-- **THE QUADRATIC FORM READING OF THE SAME REFUSAL.**  Some nonzero probe reads
the co-block of every triple at most zero.  Equivalently, the largest eigenvalue of
the `3 x 3` co-reading block is at least one. -/
theorem exists_quadForm_coTripleBlock_nonpos_of_isTie (D : WeightedDesign 6 3)
    (htie : IsTie D) {a b c : Fin 6} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ probe : Fin 3 → ℝ, probe ≠ 0
      ∧ probe ⬝ᵥ (coTripleBlock D a b c *ᵥ probe) ≤ 0 := by
  by_contra hnone
  push Not at hnone
  refine not_posDef_coTripleBlock_of_isTie D htie hab hac hbc ?_
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨isHermitian_of_transpose_eq (coTripleBlock_transpose D a b c), fun probe hprobe => ?_⟩
  rw [star_trivial]
  exact hnone probe hprobe

/-- **THE LADDER TRICHOTOMY.**  At every `(6,3)` tie and every triple of distinct
labels, at least one rung fails: the five-set rung at `a`, the four-set rung at the
pair `a, b`, or the triple's own determinant.

The three branches are the three leading minors of one `3 x 3` matrix, so the
statement is exactly the tie's refusal of that matrix. -/
theorem ladderTrichotomy_of_isTie (D : WeightedDesign 6 3) (htie : IsTie D)
    {a b c : Fin 6} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    1 ≤ totalGapReading D a ∨ coPairMinor D a b ≤ 0 ∨ coTripleMinor D a b c ≤ 0 := by
  by_contra hall
  push Not at hall
  obtain ⟨hread, hpair, hdet⟩ := hall
  exact not_posDef_coTripleBlock_of_isTie D htie hab hac hbc
    ((posDef_coTripleBlock_iff D a b c).mpr ⟨hread, hpair, hdet⟩)

/-- **THE LADDER AT A PRIMITIVE TIE.**  The five-set rung is landed there
(`Gtz.forall_posDef_gap_erase_of_isPrimitiveDesign_of_isTie`), so the trichotomy
loses its first branch.  Every triple either carries a pair whose four-set fails, or
turns its own determinant. -/
theorem ladder_of_isPrimitiveDesign_of_isTie (D : WeightedDesign 6 3)
    (hprimitive : IsPrimitiveDesign D) (htie : IsTie D)
    {a b c : Fin 6} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    coPairMinor D a b ≤ 0 ∨ coTripleMinor D a b c ≤ 0 := by
  rcases ladderTrichotomy_of_isTie D htie hab hac hbc with hread | hrest
  · exact absurd (totalGapReading_lt_one_of_isPrimitiveDesign_of_isTie_sixThree D
      hprimitive htie a) (not_lt.mpr hread)
  · exact hrest

/-- **THE FULL LADDER.**  Once every four-set of a primitive `(6,3)` tie dominates
strictly, every one of the twenty triple determinants turns.  The whole boundary
then sits at cardinality three.

The hypothesis is the four-set rung in its strongest form.  The tree owns it for
ONE pair (`Gtz.exists_posDef_gap_erase_pair_of_isPrimitiveDesign_of_isTie`), and
this theorem is the unconditional implication that consumes it for all fifteen. -/
theorem forall_coTripleMinor_nonpos_of_forall_coPairMinor_pos (D : WeightedDesign 6 3)
    (hprimitive : IsPrimitiveDesign D) (htie : IsTie D)
    (hpairs : ∀ p q : Fin 6, p ≠ q → 0 < coPairMinor D p q)
    {a b c : Fin 6} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    coTripleMinor D a b c ≤ 0 := by
  rcases ladder_of_isPrimitiveDesign_of_isTie D hprimitive htie hab hac hbc with hpair | hdet
  · exact absurd (hpairs a b hab) (not_lt.mpr hpair)
  · exact hdet

/-! ## Part 6 — the stratum where every four-set is strict

On that stratum the four-set rung and the five-set rung are both discharged, so the
seven principal minors of every co-block reduce to one determinant.  Domination of a
triple becomes one sign, and the open cell becomes twenty sign questions. -/

/-- **DOMINATION OF A TRIPLE IS ONE DETERMINANT SIGN.**  The hypotheses are the
five-set rung and the four-set rung. -/
theorem dominates_compl_triple_iff_coTripleMinor_nonneg (D : WeightedDesign 6 3)
    (hreadings : ∀ label : Fin 6, totalGapReading D label < 1)
    (hpairs : ∀ p q : Fin 6, p ≠ q → 0 < coPairMinor D p q)
    {a b c : Fin 6} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Dominates D (({a, b, c} : Finset (Fin 6))ᶜ) ↔ 0 ≤ coTripleMinor D a b c := by
  rw [dominates_compl_triple_iff D hab hac hbc]
  constructor
  · exact coTripleMinor_nonneg_of_posSemidef D a b c
  · intro hdet
    exact posSemidef_coTripleBlock_of_minors D a b c (hreadings a).le (hreadings b).le
      (hreadings c).le (hpairs a b hab).le (hpairs a c hac).le (hpairs b c hbc).le hdet

/-- **THE CELL ON THAT STRATUM IS TWENTY DETERMINANT SIGNS.**  A design of the
stratum has a dominating triple exactly when one of its twenty co-triple minors is
nonnegative. -/
theorem exists_dominating_triple_iff_exists_coTripleMinor_nonneg (D : WeightedDesign 6 3)
    (hreadings : ∀ label : Fin 6, totalGapReading D label < 1)
    (hpairs : ∀ p q : Fin 6, p ≠ q → 0 < coPairMinor D p q) :
    (∃ C : Finset (Fin 6), C.card = 3 ∧ Dominates D C)
      ↔ ∃ a b c : Fin 6, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ 0 ≤ coTripleMinor D a b c := by
  classical
  constructor
  · rintro ⟨C, hcard, hdom⟩
    have hcompl : Cᶜ.card = 3 := by
      rw [Finset.card_compl, hcard, Fintype.card_fin]
    set pick := Cᶜ.orderEmbOfFin hcompl with hpickDef
    have hpick : Function.Injective pick := (Cᶜ.orderEmbOfFin hcompl).injective
    have himage : Finset.image pick Finset.univ = Cᶜ := image_orderEmbOfFin_univ hcompl
    refine ⟨pick 0, pick 1, pick 2, ?_, ?_, ?_, ?_⟩
    · exact fun h => absurd (hpick h) (by decide)
    · exact fun h => absurd (hpick h) (by decide)
    · exact fun h => absurd (hpick h) (by decide)
    · have hset : ({pick 0, pick 1, pick 2} : Finset (Fin 6)) = Cᶜ := by
        rw [← himage, ← image_triplePick (a := pick 0) (b := pick 1) (c := pick 2)]
        congr 1
        funext slot
        fin_cases slot <;> rfl
      have hdomC : Dominates D (({pick 0, pick 1, pick 2} : Finset (Fin 6))ᶜ) := by
        rw [hset, compl_compl]; exact hdom
      refine (dominates_compl_triple_iff_coTripleMinor_nonneg D hreadings hpairs
        (fun h => absurd (hpick h) (by decide)) (fun h => absurd (hpick h) (by decide))
        (fun h => absurd (hpick h) (by decide))).mp hdomC
  · rintro ⟨a, b, c, hab, hac, hbc, hdet⟩
    refine ⟨(({a, b, c} : Finset (Fin 6))ᶜ), compl_triple_card hab hac hbc, ?_⟩
    exact (dominates_compl_triple_iff_coTripleMinor_nonneg D hreadings hpairs hab hac hbc).mpr hdet

/-! ## Part 7 — the coplanar obstruction, the exact mechanism of a broken rung

A weak dominator carries squared volume at least one
(`Gtz.one_le_det_subsetSum_of_dominates`).  Four coplanar atoms carry squared volume
zero, because the four-atom determinant is the total of the four squared brackets
(`Gtz.det_sum_four_atomMatrix`).  So a coplanar four-set never dominates, and the
co-pair minor of the complementary pair is not positive. -/

theorem subsetSum_four (D : WeightedDesign m k) {x y z w : Fin m}
    (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w) (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w) :
    subsetSum D ({x, y, z, w} : Finset (Fin m))
      = atomMatrix (D.atom x) + atomMatrix (D.atom y) + atomMatrix (D.atom z)
        + atomMatrix (D.atom w) := by
  classical
  rw [subsetSum, Finset.sum_insert (by simp [hxy, hxz, hxw]),
    Finset.sum_insert (by simp [hyz, hyw]), Finset.sum_insert (by simp [hzw]),
    Finset.sum_singleton]
  abel

theorem det_subsetSum_four (D : WeightedDesign m 3) {x y z w : Fin m}
    (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w) (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w) :
    (subsetSum D ({x, y, z, w} : Finset (Fin m))).det
      = tripleBracket (D.atom x) (D.atom y) (D.atom z) ^ 2
        + tripleBracket (D.atom x) (D.atom y) (D.atom w) ^ 2
        + tripleBracket (D.atom x) (D.atom z) (D.atom w) ^ 2
        + tripleBracket (D.atom y) (D.atom z) (D.atom w) ^ 2 := by
  have hone : ∀ v : Fin 3 → ℝ, (1 : ℝ) • atomMatrix v = atomMatrix v := fun v => one_smul _ _
  have hshape : subsetSum D ({x, y, z, w} : Finset (Fin m))
      = (1 : ℝ) • atomMatrix (D.atom x) + (1 : ℝ) • atomMatrix (D.atom y)
        + (1 : ℝ) • atomMatrix (D.atom z) + (1 : ℝ) • atomMatrix (D.atom w) := by
    rw [hone, hone, hone, hone]
    exact subsetSum_four D hxy hxz hxw hyz hyw hzw
  rw [hshape, det_sum_four_atomMatrix,
    ← tripleBracket_eq_cross_dot, ← tripleBracket_eq_cross_dot,
    ← tripleBracket_eq_cross_dot, ← tripleBracket_eq_cross_dot]
  ring

/-- **A COPLANAR FOUR-SET NEVER DOMINATES.**  Its squared volume is zero and a weak
dominator needs squared volume at least one. -/
theorem not_dominates_of_fourCoplanar (D : WeightedDesign m 3) {x y z w : Fin m}
    (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w) (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w)
    (hcoplanar : FourCoplanar D x y z w) :
    ¬ Dominates D ({x, y, z, w} : Finset (Fin m)) := by
  intro hdom
  have hfloor := one_le_det_subsetSum_of_dominates D hdom
  obtain ⟨hone, htwo, hthree, hfour⟩ := hcoplanar
  rw [det_subsetSum_four D hxy hxz hxw hyz hyw hzw, hone, htwo, hthree, hfour] at hfloor
  norm_num at hfloor

/-- The complement of a pair of `Fin 6` is the four remaining labels. -/
theorem compl_pair_eq_four {p q x y z w : Fin 6}
    (hpq : p ≠ q) (hpx : p ≠ x) (hpy : p ≠ y) (hpz : p ≠ z) (hpw : p ≠ w)
    (hqx : q ≠ x) (hqy : q ≠ y) (hqz : q ≠ z) (hqw : q ≠ w)
    (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w) (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w) :
    (({p, q} : Finset (Fin 6))ᶜ) = ({x, y, z, w} : Finset (Fin 6)) := by
  classical
  have hcardPair : ({p, q} : Finset (Fin 6)).card = 2 := by
    rw [Finset.card_insert_of_notMem (by simp [hpq]), Finset.card_singleton]
  have hcardCompl : (({p, q} : Finset (Fin 6))ᶜ).card = 4 := by
    rw [Finset.card_compl, hcardPair, Fintype.card_fin]
  have hcardFour : ({x, y, z, w} : Finset (Fin 6)).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hxy, hxz, hxw]),
      Finset.card_insert_of_notMem (by simp [hyz, hyw]),
      Finset.card_insert_of_notMem (by simp [hzw]), Finset.card_singleton]
  have hsub : ({x, y, z, w} : Finset (Fin 6)) ⊆ (({p, q} : Finset (Fin 6))ᶜ) := by
    intro label hlabel
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlabel
    simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton]
    rcases hlabel with rfl | rfl | rfl | rfl
    · exact fun h => h.elim (fun hh => hpx hh.symm) (fun hh => hqx hh.symm)
    · exact fun h => h.elim (fun hh => hpy hh.symm) (fun hh => hqy hh.symm)
    · exact fun h => h.elim (fun hh => hpz hh.symm) (fun hh => hqz hh.symm)
    · exact fun h => h.elim (fun hh => hpw hh.symm) (fun hh => hqw hh.symm)
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcardCompl, hcardFour])).symm

/-- **THE BROKEN RUNG.**  If the four labels outside a pair are coplanar, the pair's
co-pair minor is not positive, so the four-set it decides does not dominate
strictly.

`Gtz.not_fourCoplanar_of_isPrimitiveDesign_of_isTie` forbids the hypothesis at a
primitive `(6,3)` tie, so this obstruction is silent there. -/
theorem coPairMinor_nonpos_of_fourCoplanar (D : WeightedDesign 6 3) {p q x y z w : Fin 6}
    (hpq : p ≠ q) (hpx : p ≠ x) (hpy : p ≠ y) (hpz : p ≠ z) (hpw : p ≠ w)
    (hqx : q ≠ x) (hqy : q ≠ y) (hqz : q ≠ z) (hqw : q ≠ w)
    (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w) (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w)
    (hread : totalGapReading D p < 1) (hcoplanar : FourCoplanar D x y z w) :
    coPairMinor D p q ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have hposDef := posDef_gap_erase_pair_of_coPairMinor_pos D (by norm_num) hpq hread hpos
  have hdom : Dominates D ({x, y, z, w} : Finset (Fin 6)) := by
    rw [← compl_pair_eq_four hpq hpx hpy hpz hpw hqx hqy hqz hqw hxy hxz hxw hyz hyw hzw]
    exact hposDef.posSemidef
  exact not_dominates_of_fourCoplanar D hxy hxz hxw hyz hyw hzw hcoplanar hdom

/-- **THE COPLANAR-FREE READING.**  A positive co-pair minor forbids the four labels
outside the pair from being coplanar. -/
theorem not_fourCoplanar_of_coPairMinor_pos (D : WeightedDesign 6 3) {p q x y z w : Fin 6}
    (hpq : p ≠ q) (hpx : p ≠ x) (hpy : p ≠ y) (hpz : p ≠ z) (hpw : p ≠ w)
    (hqx : q ≠ x) (hqy : q ≠ y) (hqz : q ≠ z) (hqw : q ≠ w)
    (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w) (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w)
    (hread : totalGapReading D p < 1) (hpos : 0 < coPairMinor D p q) :
    ¬ FourCoplanar D x y z w := fun hcoplanar =>
  absurd hpos (not_lt.mpr (coPairMinor_nonpos_of_fourCoplanar D hpq hpx hpy hpz hpw
    hqx hqy hqz hqw hxy hxz hxw hyz hyw hzw hread hcoplanar))

/-! ## Part 8 — the Schur reading of the triple determinant

The co-block has a positive pivot at a primitive tie, so its determinant factors
through the two co-pair minors that share that pivot.  The identity is exact and
needs no hypothesis at all. -/

/-- **THE TRIPLE DETERMINANT AS A DOWNDATE OF ONE PAIR MINOR.**  Peel the third
label: the triple determinant is the third co-atom co-reading times the co-pair
minor of the other two, less three terms carrying the third label. -/
theorem coTripleMinor_eq_peel (D : WeightedDesign m k) (a b c : Fin m) :
    coTripleMinor D a b c
      = (1 - totalGapReading D c) * coPairMinor D a b
        - (1 - totalGapReading D a) * coPairing D b c ^ 2
        - (1 - totalGapReading D b) * coPairing D a c ^ 2
        - 2 * coPairing D a b * coPairing D a c * coPairing D b c := by
  rw [coTripleMinor, coPairMinor]; ring

/-- **THE SCHUR IDENTITY OF THE CO-BLOCK.**  The pivot times the triple
determinant is the product of the two co-pair minors at that pivot, less one
square.  Exact, at every design and every three labels. -/
theorem pivot_mul_coTripleMinor (D : WeightedDesign m k) (a b c : Fin m) :
    (1 - totalGapReading D a) * coTripleMinor D a b c
      = coPairMinor D a b * coPairMinor D a c
        - ((1 - totalGapReading D a) * coPairing D b c
            + coPairing D a b * coPairing D a c) ^ 2 := by
  rw [coTripleMinor, coPairMinor, coPairMinor]; ring

/-- **THE CAP ON TWO CO-PAIR MINORS THAT SHARE A LABEL.**  At a primitive `(6,3)`
tie, one positive co-pair minor at a label caps the product of the two co-pair
minors at that label by a square.

The pivot is positive there, the tie turns the triple determinant, and the Schur
identity converts that sign into the cap.  This is the quantitative content of the
ladder: the four-set rung cannot hold at two pairs of a triple without paying for
it in the co-pairings. -/
theorem coPairMinor_mul_le_sq_of_isPrimitiveDesign_of_isTie (D : WeightedDesign 6 3)
    (hprimitive : IsPrimitiveDesign D) (htie : IsTie D)
    {a b c : Fin 6} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hpos : 0 < coPairMinor D a b) :
    coPairMinor D a b * coPairMinor D a c
      ≤ ((1 - totalGapReading D a) * coPairing D b c
          + coPairing D a b * coPairing D a c) ^ 2 := by
  have hread : totalGapReading D a < 1 :=
    totalGapReading_lt_one_of_isPrimitiveDesign_of_isTie_sixThree D hprimitive htie a
  have hpivot : (0 : ℝ) < 1 - totalGapReading D a := by linarith
  have hdet : coTripleMinor D a b c ≤ 0 := by
    rcases ladder_of_isPrimitiveDesign_of_isTie D hprimitive htie hab hac hbc with hpair | hdet
    · exact absurd hpos (not_lt.mpr hpair)
    · exact hdet
  have hidentity := pivot_mul_coTripleMinor D a b c
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hpivot.le hdet, hidentity]

/-- **THE PEELED FORM OF THE SAME CAP.**  At a primitive `(6,3)` tie with a
positive co-pair minor at the pair `a, b`, the third co-atom co-reading times that
minor is capped by the three terms carrying the third label. -/
theorem coReading_mul_coPairMinor_le_of_isPrimitiveDesign_of_isTie (D : WeightedDesign 6 3)
    (hprimitive : IsPrimitiveDesign D) (htie : IsTie D)
    {a b c : Fin 6} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hpos : 0 < coPairMinor D a b) :
    (1 - totalGapReading D c) * coPairMinor D a b
      ≤ (1 - totalGapReading D a) * coPairing D b c ^ 2
        + (1 - totalGapReading D b) * coPairing D a c ^ 2
        + 2 * coPairing D a b * coPairing D a c * coPairing D b c := by
  have hdet : coTripleMinor D a b c ≤ 0 := by
    rcases ladder_of_isPrimitiveDesign_of_isTie D hprimitive htie hab hac hbc with hpair | hdet
    · exact absurd hpos (not_lt.mpr hpair)
    · exact hdet
  rw [coTripleMinor_eq_peel] at hdet
  linarith

/-! ## Part 9 — the pairing cap and the co-pair minor

The campaign owns a second four-set quantity, `Gtz.pairCapSlack`, the determinant
of the WEIGHTED four-atom moment matrix.  It vanishes exactly at four coplanar
atoms (`Gtz.pairCapSlack_eq_zero_iff_fourCoplanar'`).  The two quantities are NOT
the same and they do not vanish on the same locus, but one implication holds and it
is the one the coplanar obstruction supplies. -/

/-- **A VANISHING PAIRING CAP KILLS THE CO-PAIR MINOR.**  If the pairing cap of a
pair is attained, the four labels outside it are coplanar, so the four-set they
carry does not dominate and the co-pair minor is not positive. -/
theorem coPairMinor_nonpos_of_pairCapSlack_eq_zero (D : WeightedDesign 6 3)
    {p q : Fin 6} (hpq : p ≠ q) (hread : totalGapReading D p < 1)
    (hslack : pairCapSlack D p q = 0) : coPairMinor D p q ≤ 0 := by
  obtain ⟨x, y, z, w, hxy, hxz, hxw, hyz, hyw, hzw,
    hpx, hpy, hpz, hpw, hqx, hqy, hqz, hqw⟩ := exists_complementary_four p q hpq
  have hcoplanar : FourCoplanar D x y z w :=
    (pairCapSlack_eq_zero_iff_fourCoplanar' D hpq hpx hpy hpz hpw hqx hqy hqz hqw
      hxy hxz hxw hyz hyw hzw).mp hslack
  exact coPairMinor_nonpos_of_fourCoplanar D hpq hpx hpy hpz hpw hqx hqy hqz hqw
    hxy hxz hxw hyz hyw hzw hread hcoplanar

/-- **A POSITIVE CO-PAIR MINOR FORCES A SLACK PAIRING CAP.**  The converse is not
claimed and is not true: the two quantities have different zero sets, and only this
direction follows from the coplanar obstruction. -/
theorem pairCapSlack_pos_of_coPairMinor_pos (D : WeightedDesign 6 3)
    {p q : Fin 6} (hpq : p ≠ q) (hread : totalGapReading D p < 1)
    (hpos : 0 < coPairMinor D p q) : 0 < pairCapSlack D p q := by
  obtain ⟨x, y, z, w, hxy, hxz, hxw, hyz, hyw, hzw,
    hpx, hpy, hpz, hpw, hqx, hqy, hqz, hqw⟩ := exists_complementary_four p q hpq
  have hnonneg : (0 : ℝ) ≤ pairCapSlack D p q := by
    rw [pairCapSlack_eq_sum_complement_volumes' D hpq hpx hpy hpz hpw hqx hqy hqz hqw
      hxy hxz hxw hyz hyw hzw]
    have hx := (D.weight_pos x).le
    have hy := (D.weight_pos y).le
    have hz := (D.weight_pos z).le
    have hw := (D.weight_pos w).le
    positivity
  rcases hnonneg.lt_or_eq with hlt | heq
  · exact hlt
  · exact absurd hpos
      (not_lt.mpr (coPairMinor_nonpos_of_pairCapSlack_eq_zero D hpq hread heq.symm))

/-! ## Part 10 — the ladder, packaged

One statement carrying every rung a primitive `(6,3)` tie is known to satisfy, and
the exact place where the ladder can still break. -/

/-- **THE CARDINALITY LADDER OF A PRIMITIVE `(6,3)` TIE.**

The five clauses read the five cardinalities from the top:

1. every co-atom co-reading is below one, so every five-set dominates strictly
2. every one of the twenty triple co-blocks fails to be positive definite, so no
   triple dominates strictly
3. at every triple, either the leading pair's four-set fails or the triple's own
   determinant turns
4. a positive co-pair minor forces a slack pairing cap at that pair
5. once every four-set is strict, every one of the twenty triple determinants is
   not positive, and the whole boundary sits at cardinality three.

Clause 3 is the only place a rung can still break, and clause 5 says what the
ladder becomes when it does not. -/
theorem sixThree_primitiveTie_cardinalityLadder (D : WeightedDesign 6 3)
    (hprimitive : IsPrimitiveDesign D) (htie : IsTie D) :
    (∀ label : Fin 6, totalGapReading D label < 1)
      ∧ (∀ a b c : Fin 6, a ≠ b → a ≠ c → b ≠ c → ¬ (coTripleBlock D a b c).PosDef)
      ∧ (∀ a b c : Fin 6, a ≠ b → a ≠ c → b ≠ c →
          coPairMinor D a b ≤ 0 ∨ coTripleMinor D a b c ≤ 0)
      ∧ (∀ p q : Fin 6, p ≠ q → 0 < coPairMinor D p q → 0 < pairCapSlack D p q)
      ∧ ((∀ p q : Fin 6, p ≠ q → 0 < coPairMinor D p q) →
          ∀ a b c : Fin 6, a ≠ b → a ≠ c → b ≠ c → coTripleMinor D a b c ≤ 0) := by
  refine ⟨fun label =>
      totalGapReading_lt_one_of_isPrimitiveDesign_of_isTie_sixThree D hprimitive htie label,
    fun a b c hab hac hbc => not_posDef_coTripleBlock_of_isTie D htie hab hac hbc,
    fun a b c hab hac hbc => ladder_of_isPrimitiveDesign_of_isTie D hprimitive htie hab hac hbc,
    fun p q hpq hpos => pairCapSlack_pos_of_coPairMinor_pos D hpq
      (totalGapReading_lt_one_of_isPrimitiveDesign_of_isTie_sixThree D hprimitive htie p) hpos,
    fun hpairs a b c hab hac hbc =>
      forall_coTripleMinor_nonpos_of_forall_coPairMinor_pos D hprimitive htie hpairs
        hab hac hbc⟩

/-- **THE SIGNATURE OF EVERY TRIPLE CO-BLOCK ON THE STRICT FOUR-SET STRATUM.**

Every diagonal entry is positive, every one of the three `2 x 2` principal minors is
positive, and the determinant is not positive.  A symmetric `3 x 3` with that
pattern has exactly one eigenvalue that is not positive, so the co-reading block of
every triple has exactly one eigenvalue of at least one while every one of its
`2 x 2` blocks stays strictly below one.  The eigenvalue reading is Cauchy
interlacing and is not formalised here.  The three signs are. -/
theorem coBlockSignature_of_forall_coPairMinor_pos (D : WeightedDesign 6 3)
    (hprimitive : IsPrimitiveDesign D) (htie : IsTie D)
    (hpairs : ∀ p q : Fin 6, p ≠ q → 0 < coPairMinor D p q)
    {a b c : Fin 6} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (0 < 1 - totalGapReading D a ∧ 0 < 1 - totalGapReading D b
        ∧ 0 < 1 - totalGapReading D c)
      ∧ (0 < coPairMinor D a b ∧ 0 < coPairMinor D a c ∧ 0 < coPairMinor D b c)
      ∧ coTripleMinor D a b c ≤ 0 := by
  have hread : ∀ label : Fin 6, totalGapReading D label < 1 := fun label =>
    totalGapReading_lt_one_of_isPrimitiveDesign_of_isTie_sixThree D hprimitive htie label
  exact ⟨⟨by linarith [hread a], by linarith [hread b], by linarith [hread c]⟩,
    ⟨hpairs a b hab, hpairs a c hac, hpairs b c hbc⟩,
    forall_coTripleMinor_nonpos_of_forall_coPairMinor_pos D hprimitive htie hpairs
      hab hac hbc⟩

end Gtz
