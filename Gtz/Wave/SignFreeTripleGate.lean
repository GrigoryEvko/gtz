import Mathlib
import Gtz.Core.Basic
import Gtz.LinAlg.ProjectionForm
import Gtz.Design.TripleGramSylvester
import Gtz.Design.FrameConservation
import Gtz.Design.GaleDualWindow
import Gtz.Reduction.PrincipalMinorsThree
import Gtz.Reduction.Reductions
import Gtz.Reduction.BranchTransferConstants
import Gtz.Reduction.DiagonalRungs
import Gtz.Reduction.UniformSliceIdentification
import Gtz.Quantitative.WeightProductFloor
import Gtz.Quantitative.ChartHadamard
import Gtz.Quantitative.WeightedTripleCriterion
import Gtz.Wave.TripleDeterminantCells
import Gtz.Wave.ComplementPairDeterminantLaw
import Gtz.Wave.CorankOneGramMirror
import Gtz.Wave.CorankStratumCollapse
import Gtz.Wave.LeverageSpectralFloor
import Gtz.Wave.ComplementBlockBudget
import Gtz.Quantitative.WindowPolarity
import Gtz.Wave.GaleInvolution

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

/-!
# The sign-free triple gate, the signed determinant, and the selector

Domination of a triple splits into SIX SIGN-FREE clauses and ONE SIGNED clause.
The six clauses are the three diagonal minors and the three pair minors of the gap
`S_T - 1`.  They read the three leverages and the three SQUARED pairings, and no
sign survives in them.  The seventh clause is the gap determinant
`Gtz.tripleGapDet`, whose cross term `2 (a.b)(a.c)(b.c)` is the only place a sign
enters.

## What is here, and what is prior art

* `Gtz.SignFreeTripleGate` and
  `Gtz.dominates_triple_iff_signFreeTripleGate_and_tripleGapDet` — the criterion,
  as an IFF, at every weight and at rank three.  It is a TRANSLATION of the landed
  `Gtz.dominates_triple_iff_slackClauses`
  (`Gtz/Quantitative/WeightedTripleCriterion.lean`), which gives the same seven
  clauses in the normalized vocabulary under three POSITIVE leverages.  The
  translation is exact and clause by clause: `weightSlack = (l - 1) / l`,
  `edgeWeight = <a,b>^2 / (l_a l_b)` and
  `slackDeterminantThree = tripleGapDet / (l_a l_b l_c)`, each a division by a
  positive number.  There are two gains.  The form here asks no positivity, so it
  also decides a triple with a zero atom.  And it speaks raw Gram data with no
  division, which is the vocabulary of the Wave layer.  The tree also carried the
  STRICT leading-minor form (`Gtz.subsetSum_posDef_iff_pairVocabulary`), the
  boundary witness that refutes it
  (`Gtz.exists_dominatingTriple_withoutStrictGate`), and the backward half at a tie
  (`Gtz.dominates_of_isTie_of_pairGapMinor_nonneg_of_gapDet_nonneg`), where
  `Gtz.IsTie` pays for the three diagonal clauses through `GtzWeighted 5 3`.
* `Gtz.pairGapMinor_eq_chartPairMinor_of_uniformWeight` and
  `Gtz.det_projectionBlock_sub_sixth_of_uniformWeight` — the dictionary.  At the
  uniform weight the pair minor is `36` times its chart form and the gap
  determinant is `216` times the shifted chart determinant.  The determinant half
  is the uniform specialization, at `6 ^ 3 = 216`, of the landed
  `Gtz.projectionBlockDet_eq_weightProd_mul_tripleGapDet`
  (`Gtz/Wave/TripleDeterminantSharp.lean`).  The pair-minor half is new: the tree
  had no bridge between `Gtz.pairMinorAt` and `Gtz.pairGapMinor`.
* `Gtz.sum_offDiag_pairGapMinor_eq_sixtySix_of_uniformWeight` — the pair-minor
  total of a uniform `(6,3)` design is `66` over ordered distinct pairs, that is
  `33` over the fifteen unordered pairs.  Design blind.  It is `36` times the
  landed chart-unit law `Gtz.sum_sum_pairMinorAt_diagonalShift_erase_uniform`
  (`Gtz/Wave/OffsetMinorProduct.lean`), whose value is `11/6`: one law in two
  unit systems.  The proof here goes through the landed general law
  `Gtz.sum_offDiag_pairGapMinor_sixThree`.
* `Gtz.gtzOriginal_six_three_iff_gatedSelector` — the selector statement is
  EXACTLY `GtzOriginal 6 3`.  This is a restatement in the gate vocabulary and NOT
  a reduction.  The module claims no progress on the target.
* `Gtz.not_ungatedLargestTripleGapDetSelects` — a rational kernel witness that
  refutes the rule "take the triple of largest gap determinant".
* `Gtz.exists_uniformDesign_monochromaticTriples_fail_sixThree` — a second
  rational kernel witness that refutes the max-min threshold rule on
  `Gtz.edgeWeight` at the threshold `16/157`.
* `Gtz.secondInvariantOfThree_projectionBlock_sub_half` and its subset form — the
  second invariant of a half-shifted chart block is `(T ^ 2 + R - 3 / 4) / 2` with
  `T` the share excess of the triple and `R` the landed cross mass.  Field blind,
  and its only input is idempotency of the chart.

## What is NOT here, and why

`Gtz.tripleGapDet_nonneg_of_dominates`
(`Gtz/Wave/CorankStratumCollapse.lean`) and `Gtz.pairGapMinor_nonneg_triple`
(same file) already carry the forward halves.  This module consumes them and does
not restate them.  `Gtz.dominates_of_isTie_of_pairGapMinor_nonneg_of_gapDet_nonneg`
(`Gtz/Wave/SupportLawChain.lean`) and its `(5,3)` twin
(`Gtz/Ties/FiveThreeMinorFamilies.lean`) are instances of the backward half below.
Do not reprove them and do not delete them.

ONE DESIGNED STATEMENT IS NOT LANDED.  The sharp scalar split gate — a second
invariant of the half-shifted block at least `-1/12` forces the triple or its
complement — is correct and its constant is sharp, with the complementary spectra
`(1/6, 1, 1)` and `(0, 0, 5/6)` attaining it at uniform split-tie type C.  It needs
the contrapositive of `Gtz.posSemidef_three_of_elementarySymmetric` in nine cases,
and it fires at no split of the trine, of the icosahedron, or of uniform split-tie
types A, B and D, so its value is documentary.  The half of it that IS landed is
`Gtz.secondInvariantOfThree_projectionBlock_sub_half`, which supplies the scalar the
gate would read.

## Where the statements are tight, and where they fail

The criterion is an identity and has no margin.  At each of the four
uniform-weight split-tie types the gated argmax set of `Gtz.tripleGapDet` is
EXACTLY the set of dominating triples, and the gated maximum is zero.  At tie type
C the UNGATED argmax is a single triple of determinant `1/54` in chart units that
does not dominate.

The selector is FALSE at the complex trine, where every share is `1/2` and the
largest shifted chart determinant is `-1/108`.  The gate alone is FIELD BLIND: it
is nonempty at the trine and at both complex `(6,3)` ties of the record.  So the
gate carries no realness and the determinant carries all of it.  The whole field
content is one line.  Over the reals the cross term is determined up to its sign
by the three squared pairings, because its square is their product.  Over the
complex numbers only the real part enters and it fills an interval.

## Scope

Every statement below is REAL and at rank three.  The selector statements target
`GtzOriginal 6 3` and nothing more.  `GtzOriginal 6 3` is strictly weaker than
`GtzWeighted 6 3`, and no fixed-size arrow joins them
(`Gtz/Reduction/UniformSliceIdentification.lean`, header).  The four uniform
split-tie types each carry a parallel pair, so each lies outside the single open
arm `Gtz.StressFreeHingeHoldsSixThree`.

## One hazard

The gate uses NON-STRICT heaviness `1 <= leverageOf`.  `Gtz.AllHeavy`
(`Gtz/Reduction/Reductions.lean`) is the STRICT `1 < leverageOf`.  A gate built on
`Gtz.AllHeavy` loses every dominator whose gap block carries a zero diagonal
entry, and such dominators exist.  Do not substitute one for the other.
-/

namespace Gtz

open Matrix

/-! ## 1. The criterion.  Weight free, rank three. -/

/-- **THE SIGN-FREE TRIPLE GATE.**  The six principal minors of the gap `S_T - 1`
that read no sign: the three diagonal entries and the three `2 x 2` minors.  Every
clause is a polynomial in the three leverages and the three SQUARED pairings. -/
def SignFreeTripleGate {m : ℕ} (D : WeightedDesign m 3) (x y z : Fin m) : Prop :=
  1 ≤ leverageOf (D.atom x) ∧ 1 ≤ leverageOf (D.atom y)
    ∧ 1 ≤ leverageOf (D.atom z)
    ∧ 0 ≤ pairGapMinor (D.atom x) (D.atom y)
    ∧ 0 ≤ pairGapMinor (D.atom x) (D.atom z)
    ∧ 0 ≤ pairGapMinor (D.atom y) (D.atom z)

/-- The three-element selection is unchanged by a transposition of its labels. -/
theorem tripleSet_swap_head {m : ℕ} (x y z : Fin m) :
    ({y, x, z} : Finset (Fin m)) = {x, y, z} := by
  ext probe; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

/-- The three-element selection is unchanged by a rotation of its labels. -/
theorem tripleSet_rotate_left {m : ℕ} (x y z : Fin m) :
    ({z, x, y} : Finset (Fin m)) = {x, y, z} := by
  ext probe; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

/-- **THE FORWARD HALF.**  A weak dominator satisfies all six sign-free clauses.
The three leverages come from the inside leverage floor and the three pair minors
from the shipped triple form. -/
theorem signFreeTripleGate_of_dominates {m : ℕ} (D : WeightedDesign m 3)
    (x y z : Fin m) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hdom : Dominates D ({x, y, z} : Finset (Fin m))) :
    SignFreeTripleGate D x y z := by
  obtain ⟨hxyMinor, hxzMinor, hyzMinor⟩ := pairGapMinor_nonneg_triple D hxy hxz hyz hdom
  refine ⟨one_le_leverage_of_mem_dominating_triple D hxy hxz hyz hdom, ?_, ?_,
    hxyMinor, hxzMinor, hyzMinor⟩
  · exact one_le_leverage_of_mem_dominating_triple D (Ne.symm hxy) hyz hxz
      (by rw [tripleSet_swap_head]; exact hdom)
  · exact one_le_leverage_of_mem_dominating_triple D (Ne.symm hxz) (Ne.symm hyz) hxy
      (by rw [tripleSet_rotate_left]; exact hdom)

/-- **THE BACKWARD HALF.**  The six sign-free clauses and the gap determinant give
weak domination.  The engine is the seven-principal-minor criterion, which has no
strictness anywhere; the leading-minor form of the tree is strictly weaker and
fails on the positive semidefinite boundary. -/
theorem dominates_of_signFreeTripleGate_of_tripleGapDet_nonneg {m : ℕ}
    (D : WeightedDesign m 3) (x y z : Fin m)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hgate : SignFreeTripleGate D x y z)
    (hdet : 0 ≤ tripleGapDet (D.atom x) (D.atom y) (D.atom z)) :
    Dominates D ({x, y, z} : Finset (Fin m)) := by
  obtain ⟨hlx, hly, hlz, hxyMinor, hxzMinor, hyzMinor⟩ := hgate
  rw [dominates_triple_iff_tripleGram_posSemidef D x y z hxy hxz hyz]
  refine posSemidef_three_of_principalMinors (tripleGram_sub_one_symm _ _ _)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [gap_zero_zero]; linarith
  · rw [gap_one_one]; linarith
  · rw [gap_two_two]; linarith
  · rw [gap_zero_zero, gap_one_one, gap_zero_one]
    rw [pairGapMinor_eq_sub_sq] at hxyMinor
    exact hxyMinor
  · rw [gap_zero_zero, gap_two_two, gap_zero_two]
    rw [pairGapMinor_eq_sub_sq] at hxzMinor
    exact hxzMinor
  · rw [gap_one_one, gap_two_two, gap_one_two]
    rw [pairGapMinor_eq_sub_sq] at hyzMinor
    exact hyzMinor
  · rw [det_tripleGram_sub_one]
    exact hdet

/-- **THE CRITERION.**  A triple dominates exactly when its six sign-free minors
are nonnegative and its gap determinant is nonnegative.  No strictness, no tie, no
weight hypothesis, no cap and no involution. -/
theorem dominates_triple_iff_signFreeTripleGate_and_tripleGapDet {m : ℕ}
    (D : WeightedDesign m 3) (x y z : Fin m)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    Dominates D ({x, y, z} : Finset (Fin m))
      ↔ SignFreeTripleGate D x y z
          ∧ 0 ≤ tripleGapDet (D.atom x) (D.atom y) (D.atom z) := by
  refine ⟨fun hdom => ⟨signFreeTripleGate_of_dominates D x y z hxy hxz hyz hdom,
    tripleGapDet_nonneg_of_dominates D hxy hxz hyz hdom⟩, ?_⟩
  rintro ⟨hgate, hdet⟩
  exact dominates_of_signFreeTripleGate_of_tripleGapDet_nonneg D x y z hxy hxz hyz hgate hdet

/-- **THE FAILURE READING.**  A triple with a negative pair minor never dominates,
whatever its determinant does.  This is the clause every kernel witness below
spends. -/
theorem not_dominates_of_pairGapMinor_neg {m : ℕ} (D : WeightedDesign m 3)
    (x y z : Fin m) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hneg : pairGapMinor (D.atom x) (D.atom y) < 0) :
    ¬ Dominates D ({x, y, z} : Finset (Fin m)) := fun hdom =>
  absurd (pairGapMinor_nonneg_of_dominates_triple D x y z hxy hxz hyz hdom) (not_le.mpr hneg)

/-! ## 2. The uniform dictionary -/

/-- **THE PAIR MINOR IS THE CHART PAIR MINOR, SCALED BY `36`.**  At the uniform
weight the leverage is six times the share and the raw pairing is six times the
chart entry, so both factors of the minor scale by six. -/
theorem pairGapMinor_eq_chartPairMinor_of_uniformWeight (D : WeightedDesign 6 3)
    (huniform : ∀ atomIndex : Fin 6, D.weight atomIndex = (6 : ℝ)⁻¹) (a b : Fin 6) :
    pairGapMinor (D.atom a) (D.atom b)
      = 36 * ((atomShare D a - (6 : ℝ)⁻¹) * (atomShare D b - (6 : ℝ)⁻¹)
          - projectionOfDesign D a b ^ 2) := by
  have hchart : projectionOfDesign D a b = (6 : ℝ)⁻¹ * (D.atom a ⬝ᵥ D.atom b) := by
    rw [projectionOfDesign_apply, huniform, huniform,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ (6 : ℝ)⁻¹)]
  have hshareLeft : atomShare D a = (6 : ℝ)⁻¹ * leverageOf (D.atom a) := by
    rw [atomShare, huniform]
  have hshareRight : atomShare D b = (6 : ℝ)⁻¹ * leverageOf (D.atom b) := by
    rw [atomShare, huniform]
  rw [hchart, hshareLeft, hshareRight, pairGapMinor_eq_sub_sq]
  ring

/-- **THE GAP DETERMINANT IS THE SHIFTED CHART DETERMINANT, SCALED BY `216`.**  At
the uniform weight the block shift `P_C - (1/6) 1` is `(1/6)` times the Gram gap,
and the determinant of a `3 x 3` scaling carries the cube. -/
theorem det_projectionBlock_sub_sixth_of_uniformWeight (D : WeightedDesign 6 3)
    (huniform : ∀ atomIndex : Fin 6, D.weight atomIndex = (6 : ℝ)⁻¹)
    {selected : Finset (Fin 6)} (hcard : selected.card = 3) :
    (216 : ℝ) * ((projectionOfDesign D).submatrix (selected.orderEmbOfFin hcard)
        (selected.orderEmbOfFin hcard) - (6 : ℝ)⁻¹ • 1).det
      = (subsetSum D selected - 1).det := by
  have hgram : (selectedAtomRows D (selected.orderEmbOfFin hcard))ᵀ
      * selectedAtomRows D (selected.orderEmbOfFin hcard) = subsetSum D selected := by
    rw [transpose_mul_selectedAtomRows D _ (selected.orderEmbOfFin hcard).injective,
      image_orderEmbOfFin_eq hcard]
  rw [projectionBlock_of_uniformWeight D huniform hcard, ← smul_sub, Matrix.det_smul,
    Fintype.card_fin, ← det_transpose_mul_sub_one_comm, hgram, ← mul_assoc]
  norm_num

/-- **THE TRIPLE READING OF THE DICTIONARY.** -/
theorem tripleGapDet_eq_chartDet_of_uniformWeight (D : WeightedDesign 6 3)
    (huniform : ∀ atomIndex : Fin 6, D.weight atomIndex = (6 : ℝ)⁻¹)
    {x y z : Fin 6} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hcard : ({x, y, z} : Finset (Fin 6)).card = 3) :
    tripleGapDet (D.atom x) (D.atom y) (D.atom z)
      = (216 : ℝ) * ((projectionOfDesign D).submatrix
          (({x, y, z} : Finset (Fin 6)).orderEmbOfFin hcard)
          (({x, y, z} : Finset (Fin 6)).orderEmbOfFin hcard) - (6 : ℝ)⁻¹ • 1).det := by
  rw [det_projectionBlock_sub_sixth_of_uniformWeight D huniform hcard,
    det_subsetSum_tripleGap_eq_tripleGapDet D hxy hxz hyz]

/-- The leverage total of a uniform `(6,3)` design is `18`. -/
theorem sum_leverage_eq_eighteen_of_uniformWeight (D : WeightedDesign 6 3)
    (huniform : ∀ atomIndex : Fin 6, D.weight atomIndex = (6 : ℝ)⁻¹) :
    ∑ atomIndex, leverageOf (D.atom atomIndex) = 18 := by
  have htotal := sum_weight_mul_leverage D
  simp only [huniform, ← Finset.mul_sum] at htotal
  push_cast at htotal
  linarith

/-- The squared-pairing total of a uniform `(6,3)` design is `108`. -/
theorem sum_sq_atomPairing_eq_oneHundredEight_of_uniformWeight (D : WeightedDesign 6 3)
    (huniform : ∀ atomIndex : Fin 6, D.weight atomIndex = (6 : ℝ)⁻¹) :
    ∑ a, ∑ b, (D.atom a ⬝ᵥ D.atom b) ^ 2 = 108 := by
  have hchartTotal := sum_sq_projectionOfDesign_entry_eq_rank D
  have hentry : ∀ a b : Fin 6, projectionOfDesign D a b ^ 2
      = (36 : ℝ)⁻¹ * (D.atom a ⬝ᵥ D.atom b) ^ 2 := by
    intro a b
    rw [sq_projectionOfDesign_apply, huniform, huniform]
    ring
  simp only [hentry, ← Finset.mul_sum] at hchartTotal
  push_cast at hchartTotal
  linarith

/-- **THE PAIR-MINOR TOTAL AT A UNIFORM WEIGHT IS `66`.**  Over the thirty ordered
distinct pairs, hence `33` over the fifteen unordered pairs.  Design blind: no
tie, no sign, no primitivity.  In chart units the same law reads `11/12`. -/
theorem sum_offDiag_pairGapMinor_eq_sixtySix_of_uniformWeight (D : WeightedDesign 6 3)
    (huniform : ∀ atomIndex : Fin 6, D.weight atomIndex = (6 : ℝ)⁻¹) :
    ∑ a, ∑ b ∈ Finset.univ.erase a, pairGapMinor (D.atom a) (D.atom b) = 66 := by
  rw [sum_offDiag_pairGapMinor_sixThree D, sum_leverage_eq_eighteen_of_uniformWeight D huniform,
    sum_sq_atomPairing_eq_oneHundredEight_of_uniformWeight D huniform]
  norm_num

/-! ## 3. The selector -/

/-- **THE GATE IS NONEMPTY.**  Every uniform `(6,3)` design has a triple whose six
sign-free minors are all nonnegative.  FIELD BLIND: it holds at the complex trine
with all twenty triples, so it carries no realness. -/
def GateNonemptySixThree : Prop :=
  ∀ D : WeightedDesign 6 3, (∀ atomIndex : Fin 6, D.weight atomIndex = (6 : ℝ)⁻¹) →
    ∃ x y z : Fin 6, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ SignFreeTripleGate D x y z

/-- **THE GATED SELECTOR.**  Some gated triple has a nonnegative gap determinant. -/
def GatedSelectorSixThree : Prop :=
  ∀ D : WeightedDesign 6 3, (∀ atomIndex : Fin 6, D.weight atomIndex = (6 : ℝ)⁻¹) →
    ∃ x y z : Fin 6, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ SignFreeTripleGate D x y z
      ∧ 0 ≤ tripleGapDet (D.atom x) (D.atom y) (D.atom z)

/-- **THE SELECTOR IS THE 1997 STATEMENT.**  `Gtz.GatedSelectorSixThree` is EXACTLY
`GtzOriginal 6 3`.  This is a restatement in the gate vocabulary and NOT a
reduction: the module makes no claim of progress on the target. -/
theorem gtzOriginal_six_three_iff_gatedSelector :
    GtzOriginal 6 3 ↔ GatedSelectorSixThree := by
  rw [gtzOriginal_iff_forall_uniform_dominates (n := 6) (k := 3) (by norm_num)]
  constructor
  · intro hslice D huniform
    obtain ⟨selected, hcard, hdom⟩ := hslice D (by simpa using huniform)
    obtain ⟨x, y, z, hxy, hxz, hyz, hsel⟩ := Finset.card_eq_three.mp hcard
    subst hsel
    obtain ⟨hgate, hdet⟩ :=
      (dominates_triple_iff_signFreeTripleGate_and_tripleGapDet D x y z hxy hxz hyz).mp hdom
    exact ⟨x, y, z, hxy, hxz, hyz, hgate, hdet⟩
  · intro hselector D huniform
    obtain ⟨x, y, z, hxy, hxz, hyz, hgate, hdet⟩ := hselector D (by simpa using huniform)
    refine ⟨{x, y, z}, Finset.card_eq_three.mpr ⟨x, y, z, hxy, hxz, hyz, rfl⟩, ?_⟩
    exact dominates_of_signFreeTripleGate_of_tripleGapDet_nonneg D x y z hxy hxz hyz hgate hdet

/-- The gate half of the selector, standing alone.  The converse implication is
FALSE as a route to the target: the gate floor is positive over the reals AND over
the complex numbers, so the gate alone carries no realness. -/
theorem gateNonemptySixThree_of_gatedSelector (hselector : GatedSelectorSixThree) :
    GateNonemptySixThree := fun D huniform =>
  let ⟨x, y, z, hxy, hxz, hyz, hgate, _⟩ := hselector D huniform
  ⟨x, y, z, hxy, hxz, hyz, hgate⟩

/-! ## 4. Two general readings of the criterion, for the kernel witnesses -/

/-- A triple with a negative gap determinant never dominates. -/
theorem not_dominates_of_tripleGapDet_neg {m : ℕ} (D : WeightedDesign m 3)
    (x y z : Fin m) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hneg : tripleGapDet (D.atom x) (D.atom y) (D.atom z) < 0) :
    ¬ Dominates D ({x, y, z} : Finset (Fin m)) := fun hdom =>
  absurd (tripleGapDet_nonneg_of_dominates D hxy hxz hyz hdom) (not_le.mpr hneg)

/-- The pairing of two atoms of a row design is the size times the rows' pairing:
the two square roots of the uniform weight clear each other. -/
theorem dotProduct_rowDesign_atom {n k : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin k) ℝ)
    (hortho : Aᵀ * A = 1) (r s : Fin n) :
    (rowDesign hn A hortho).atom r ⬝ᵥ (rowDesign hn A hortho).atom s
      = (n : ℝ) * (A r ⬝ᵥ A s) := by
  have hsqrt : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg n)
  show (Real.sqrt (n : ℝ) • A r) ⬝ᵥ (Real.sqrt (n : ℝ) • A s) = _
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, hsqrt]

/-- The leverage of a row design atom is the size times the row's squared length. -/
theorem leverageOf_rowDesign_atom {n k : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin k) ℝ)
    (hortho : Aᵀ * A = 1) (r : Fin n) :
    leverageOf ((rowDesign hn A hortho).atom r) = (n : ℝ) * (A r ⬝ᵥ A r) := by
  rw [leverageOf_eq_dotProduct, dotProduct_rowDesign_atom]

/-! ## 5. The first kernel witness: the largest gap determinant does not select -/

/-- The rational orthonormal frame of the ungated-rule refuter.  Entry
denominators divide `50`. -/
noncomputable def ungatedRefuterFrame : Matrix (Fin 6) (Fin 3) ℝ :=
  !![39/50, -7/25, 7/25;
     2/5, 3/5, 2/5;
     -2/5, 2/5, 3/5;
     7/50, 9/25, -9/25;
     3/50, 11/25, -11/25;
     11/50, 7/25, -7/25]

/-- The frame has orthonormal columns. -/
theorem transpose_mul_ungatedRefuterFrame :
    ungatedRefuterFrameᵀ * ungatedRefuterFrame = 1 := by
  ext leftSlot rightSlot
  fin_cases leftSlot <;> fin_cases rightSlot <;>
    simp [ungatedRefuterFrame, Matrix.mul_apply, Fin.sum_univ_six] <;> norm_num

/-- The uniform `(6,3)` design of the ungated-rule refuter. -/
noncomputable def ungatedRefuterDesign : WeightedDesign 6 3 :=
  rowDesign (by norm_num) ungatedRefuterFrame transpose_mul_ungatedRefuterFrame

theorem ungatedRefuterDesign_weight (atomIndex : Fin 6) :
    ungatedRefuterDesign.weight atomIndex = (6 : ℝ)⁻¹ := by
  show ((6 : ℕ) : ℝ)⁻¹ = (6 : ℝ)⁻¹
  norm_num

/-- The thirty-six atom pairings of the ungated-rule refuter, as a table.  The
diagonal carries the six leverages. -/
noncomputable def ungatedRefuterPair : Fin 6 → Fin 6 → ℝ :=
  ![![5739/1250, 192/125, -192/125, -693/1250, -1497/1250, 111/1250],
    ![192/125, 102/25, 48/25, 96/125, 84/125, 108/125],
    ![-192/125, 48/25, 102/25, -96/125, -84/125, -108/125],
    ![-693/1250, 96/125, -96/125, 2091/1250, 2439/1250, 1743/1250],
    ![-1497/1250, 84/125, -84/125, 2439/1250, 2931/1250, 1947/1250],
    ![111/1250, 108/125, -108/125, 1743/1250, 1947/1250, 1539/1250]]

theorem ungatedRefuterDesign_pairing (r s : Fin 6) :
    ungatedRefuterDesign.atom r ⬝ᵥ ungatedRefuterDesign.atom s = ungatedRefuterPair r s := by
  rw [ungatedRefuterDesign, dotProduct_rowDesign_atom]
  fin_cases r <;> fin_cases s <;>
    simp [ungatedRefuterFrame, ungatedRefuterPair, dotProduct, Fin.sum_univ_three] <;> norm_num

theorem ungatedRefuterDesign_leverage (r : Fin 6) :
    leverageOf (ungatedRefuterDesign.atom r) = ungatedRefuterPair r r := by
  rw [leverageOf_eq_dotProduct, ungatedRefuterDesign_pairing]

theorem ungatedRefuterDesign_pairGapMinor (a b : Fin 6) :
    pairGapMinor (ungatedRefuterDesign.atom a) (ungatedRefuterDesign.atom b)
      = (ungatedRefuterPair a a - 1) * (ungatedRefuterPair b b - 1)
        - ungatedRefuterPair a b ^ 2 := by
  rw [pairGapMinor_eq_sub_sq, ungatedRefuterDesign_leverage, ungatedRefuterDesign_leverage,
    ungatedRefuterDesign_pairing]

/-- **THE WITNESS SITS IN THE OPEN REGION.**  Every share lies strictly between
`1/6` and `5/6`, so neither the deflation branch nor the Gale ceiling closes it. -/
theorem ungatedRefuterDesign_atomShare_mem_Ioo (atomIndex : Fin 6) :
    atomShare ungatedRefuterDesign atomIndex ∈ Set.Ioo ((6 : ℝ)⁻¹) (5 / 6) := by
  rw [atomShare, ungatedRefuterDesign_weight, ungatedRefuterDesign_leverage]
  fin_cases atomIndex <;> norm_num [ungatedRefuterPair, Set.mem_Ioo]

/-- **THE WITNESS IS PARALLEL FREE.**  Every distinct pair satisfies the STRICT
Cauchy-Schwarz inequality, so the parallel merge closes no pair of it. -/
theorem ungatedRefuterDesign_no_parallel_pair (a b : Fin 6) (hne : a ≠ b) :
    (ungatedRefuterDesign.atom a ⬝ᵥ ungatedRefuterDesign.atom b) ^ 2
      < leverageOf (ungatedRefuterDesign.atom a)
        * leverageOf (ungatedRefuterDesign.atom b) := by
  rw [ungatedRefuterDesign_pairing, ungatedRefuterDesign_leverage, ungatedRefuterDesign_leverage]
  fin_cases a <;> fin_cases b <;>
    first
      | exact absurd rfl hne
      | norm_num [ungatedRefuterPair]

/-- The gap determinant of the ungated-rule refuter is largest at the triple
`{3, 4, 5}`, where it is `4447/1250`. -/
theorem ungatedRefuterDesign_tripleGapDet_le (u v w : Fin 6)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    tripleGapDet (ungatedRefuterDesign.atom u) (ungatedRefuterDesign.atom v)
        (ungatedRefuterDesign.atom w) ≤ 4447 / 1250 := by
  rw [tripleGapDet_eq_tripleDetForm, ungatedRefuterDesign_leverage,
    ungatedRefuterDesign_leverage, ungatedRefuterDesign_leverage,
    ungatedRefuterDesign_pairing, ungatedRefuterDesign_pairing, ungatedRefuterDesign_pairing]
  fin_cases u <;> fin_cases v <;> fin_cases w <;>
    first
      | exact absurd rfl huv
      | exact absurd rfl huw
      | exact absurd rfl hvw
      | norm_num [tripleDetForm, ungatedRefuterPair]

theorem ungatedRefuterDesign_tripleGapDet_max :
    tripleGapDet (ungatedRefuterDesign.atom 3) (ungatedRefuterDesign.atom 4)
        (ungatedRefuterDesign.atom 5) = 4447 / 1250 := by
  rw [tripleGapDet_eq_tripleDetForm, ungatedRefuterDesign_leverage,
    ungatedRefuterDesign_leverage, ungatedRefuterDesign_leverage,
    ungatedRefuterDesign_pairing, ungatedRefuterDesign_pairing, ungatedRefuterDesign_pairing]
  simp [tripleDetForm, ungatedRefuterPair]
  norm_num

/-- **THE LARGEST GAP DETERMINANT DOES NOT SELECT.**  A uniform `(6,3)` design
whose UNIQUE triple of largest `Gtz.tripleGapDet` has a NONNEGATIVE determinant and
still fails to dominate, while five of its twenty triples dominate.  So no rule
that maximises the gap determinant alone can prove `GtzOriginal 6 3`.  The gate
names the reason: the maximiser fails a sign-free clause.

The frame is rational with entry denominators dividing `50`, every share lies
strictly inside `(1/6, 5/6)`, and the design is parallel free
(`Gtz.ungatedRefuterDesign_atomShare_mem_Ioo`,
`Gtz.ungatedRefuterDesign_no_parallel_pair`), so neither deflation, nor the Gale
ceiling, nor the parallel merge closes this design. -/
theorem not_ungatedLargestTripleGapDetSelects :
    ∃ D : WeightedDesign 6 3, (∀ atomIndex : Fin 6, D.weight atomIndex = (6 : ℝ)⁻¹)
      ∧ ∃ x y z : Fin 6, x ≠ y ∧ x ≠ z ∧ y ≠ z
        ∧ (∀ u v w : Fin 6, u ≠ v → u ≠ w → v ≠ w →
            tripleGapDet (D.atom u) (D.atom v) (D.atom w)
              ≤ tripleGapDet (D.atom x) (D.atom y) (D.atom z))
        ∧ 0 ≤ tripleGapDet (D.atom x) (D.atom y) (D.atom z)
        ∧ ¬ SignFreeTripleGate D x y z
        ∧ ¬ Dominates D ({x, y, z} : Finset (Fin 6))
        ∧ ∃ p q r : Fin 6, p ≠ q ∧ p ≠ r ∧ q ≠ r
            ∧ Dominates D ({p, q, r} : Finset (Fin 6)) := by
  have hminor : pairGapMinor (ungatedRefuterDesign.atom 3) (ungatedRefuterDesign.atom 4)
      = -(1814 / 625) := by
    rw [ungatedRefuterDesign_pairGapMinor]
    simp [ungatedRefuterPair]
    norm_num
  refine ⟨ungatedRefuterDesign, ungatedRefuterDesign_weight, 3, 4, 5, by decide, by decide,
    by decide, ?_, ?_, ?_, ?_, 1, 2, 4, by decide, by decide, by decide, ?_⟩
  · intro u v w huv huw hvw
    rw [ungatedRefuterDesign_tripleGapDet_max]
    exact ungatedRefuterDesign_tripleGapDet_le u v w huv huw hvw
  · rw [ungatedRefuterDesign_tripleGapDet_max]; norm_num
  · rintro ⟨-, -, -, hgate, -, -⟩
    rw [hminor] at hgate
    norm_num at hgate
  · refine not_dominates_of_pairGapMinor_neg ungatedRefuterDesign 3 4 5 (by decide) (by decide)
      (by decide) ?_
    rw [hminor]; norm_num
  · refine dominates_of_signFreeTripleGate_of_tripleGapDet_nonneg ungatedRefuterDesign 1 2 4
      (by decide) (by decide) (by decide) ?_ ?_
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [ungatedRefuterDesign_leverage, ungatedRefuterDesign_pairGapMinor,
          ungatedRefuterPair] <;>
        norm_num
    · rw [tripleGapDet_eq_tripleDetForm, ungatedRefuterDesign_leverage,
        ungatedRefuterDesign_leverage, ungatedRefuterDesign_leverage,
        ungatedRefuterDesign_pairing, ungatedRefuterDesign_pairing, ungatedRefuterDesign_pairing]
      simp [tripleDetForm, ungatedRefuterPair]
      norm_num

/-! ## 6. The second kernel witness: no monochromatic triple carries its split -/

/-- The edge weight in the pair vocabulary: the squared pairing over the product of
the two leverages.  Both square roots of the direction Gram clear. -/
theorem edgeWeight_eq_sq_atomPairing_div {m k : ℕ} (D : WeightedDesign m k) (a b : Fin m)
    (ha : 0 < leverageOf (D.atom a)) (hb : 0 < leverageOf (D.atom b)) :
    edgeWeight D a b
      = (D.atom a ⬝ᵥ D.atom b) ^ 2
        / (leverageOf (D.atom a) * leverageOf (D.atom b)) := by
  have hleft : (Real.sqrt (leverageOf (D.atom a)))⁻¹ ^ 2 = (leverageOf (D.atom a))⁻¹ := by
    rw [inv_pow, Real.sq_sqrt ha.le]
  have hright : (Real.sqrt (leverageOf (D.atom b)))⁻¹ ^ 2 = (leverageOf (D.atom b))⁻¹ := by
    rw [inv_pow, Real.sq_sqrt hb.le]
  rw [edgeWeight, directionGram_eq_scaled_atomPairing, mul_pow, mul_pow, hleft, hright,
    div_eq_mul_inv, mul_inv]
  ring

/-- The rational orthonormal frame of the max-min refuter.  Entry denominators
divide `35`. -/
noncomputable def maxMinRefuterFrame : Matrix (Fin 6) (Fin 3) ℝ :=
  !![5/7, -4/35, 12/35;
     -4/7, -3/7, 2/7;
     0, 2/5, 4/5;
     -2/7, -4/35, 12/35;
     0, 2/5, -1/5;
     -2/7, 24/35, -2/35]

/-- The frame has orthonormal columns. -/
theorem transpose_mul_maxMinRefuterFrame :
    maxMinRefuterFrameᵀ * maxMinRefuterFrame = 1 := by
  ext leftSlot rightSlot
  fin_cases leftSlot <;> fin_cases rightSlot <;>
    simp [maxMinRefuterFrame, Matrix.mul_apply, Fin.sum_univ_six] <;> norm_num

/-- The uniform `(6,3)` design of the max-min refuter. -/
noncomputable def maxMinRefuterDesign : WeightedDesign 6 3 :=
  rowDesign (by norm_num) maxMinRefuterFrame transpose_mul_maxMinRefuterFrame

theorem maxMinRefuterDesign_weight (atomIndex : Fin 6) :
    maxMinRefuterDesign.weight atomIndex = (6 : ℝ)⁻¹ := by
  show ((6 : ℕ) : ℝ)⁻¹ = (6 : ℝ)⁻¹
  norm_num

/-- The thirty-six atom pairings of the max-min refuter, as a table.  The diagonal
carries the six leverages. -/
noncomputable def maxMinRefuterPair : Fin 6 → Fin 6 → ℝ :=
  ![![942/245, -384/245, 48/35, -108/245, -24/35, -444/245],
    ![-384/245, 174/49, 12/35, 456/245, -48/35, -216/245],
    ![48/35, 12/35, 24/5, 48/35, 0, 48/35],
    ![-108/245, 456/245, 48/35, 312/245, -24/35, -24/245],
    ![-24/35, -48/35, 0, -24/35, 6/5, 12/7],
    ![-444/245, -216/245, 48/35, -24/245, 12/7, 816/245]]

/-- The thirty-six edge weights of the max-min refuter, as a table. -/
noncomputable def maxMinRefuterEdge : Fin 6 → Fin 6 → ℝ :=
  ![![1, 4096/22765, 16/157, 81/2041, 16/157, 1369/5338],
    ![4096/22765, 1, 1/145, 1444/1885, 64/145, 162/2465],
    ![16/157, 1/145, 1, 4/13, 0, 2/17],
    ![81/2041, 1444/1885, 4/13, 1, 4/13, 1/442],
    ![16/157, 64/145, 0, 4/13, 1, 25/34],
    ![1369/5338, 162/2465, 2/17, 1/442, 25/34, 1]]

theorem maxMinRefuterDesign_pairing (r s : Fin 6) :
    maxMinRefuterDesign.atom r ⬝ᵥ maxMinRefuterDesign.atom s = maxMinRefuterPair r s := by
  rw [maxMinRefuterDesign, dotProduct_rowDesign_atom]
  fin_cases r <;> fin_cases s <;>
    simp [maxMinRefuterFrame, maxMinRefuterPair, dotProduct, Fin.sum_univ_three] <;> norm_num

theorem maxMinRefuterDesign_leverage (r : Fin 6) :
    leverageOf (maxMinRefuterDesign.atom r) = maxMinRefuterPair r r := by
  rw [leverageOf_eq_dotProduct, maxMinRefuterDesign_pairing]

theorem maxMinRefuterDesign_leverage_pos (r : Fin 6) :
    0 < leverageOf (maxMinRefuterDesign.atom r) := by
  rw [maxMinRefuterDesign_leverage]
  fin_cases r <;> norm_num [maxMinRefuterPair]

theorem maxMinRefuterDesign_pairGapMinor (a b : Fin 6) :
    pairGapMinor (maxMinRefuterDesign.atom a) (maxMinRefuterDesign.atom b)
      = (maxMinRefuterPair a a - 1) * (maxMinRefuterPair b b - 1)
        - maxMinRefuterPair a b ^ 2 := by
  rw [pairGapMinor_eq_sub_sq, maxMinRefuterDesign_leverage, maxMinRefuterDesign_leverage,
    maxMinRefuterDesign_pairing]

/-- **THE WITNESS SITS IN THE OPEN REGION.** -/
theorem maxMinRefuterDesign_atomShare_mem_Ioo (atomIndex : Fin 6) :
    atomShare maxMinRefuterDesign atomIndex ∈ Set.Ioo ((6 : ℝ)⁻¹) (5 / 6) := by
  rw [atomShare, maxMinRefuterDesign_weight, maxMinRefuterDesign_leverage]
  fin_cases atomIndex <;> norm_num [maxMinRefuterPair, Set.mem_Ioo]

/-- **THE WITNESS IS PARALLEL FREE.** -/
theorem maxMinRefuterDesign_no_parallel_pair (a b : Fin 6) (hne : a ≠ b) :
    (maxMinRefuterDesign.atom a ⬝ᵥ maxMinRefuterDesign.atom b) ^ 2
      < leverageOf (maxMinRefuterDesign.atom a) * leverageOf (maxMinRefuterDesign.atom b) := by
  rw [maxMinRefuterDesign_pairing, maxMinRefuterDesign_leverage, maxMinRefuterDesign_leverage]
  fin_cases a <;> fin_cases b <;>
    first
      | exact absurd rfl hne
      | norm_num [maxMinRefuterPair]

theorem maxMinRefuterDesign_edgeWeight (a b : Fin 6) :
    edgeWeight maxMinRefuterDesign a b = maxMinRefuterEdge a b := by
  rw [edgeWeight_eq_sq_atomPairing_div _ a b (maxMinRefuterDesign_leverage_pos a)
      (maxMinRefuterDesign_leverage_pos b), maxMinRefuterDesign_pairing,
    maxMinRefuterDesign_leverage, maxMinRefuterDesign_leverage]
  fin_cases a <;> fin_cases b <;> norm_num [maxMinRefuterPair, maxMinRefuterEdge]

/-- **THE THREE DOMINATORS, AND NO OTHERS.**  Every card-three selection other than
`{0,1,2}`, `{0,3,5}` and `{1,2,5}` fails to dominate. -/
theorem maxMinRefuterDesign_not_dominates_triple (x y z : Fin 6)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hfirst : ({x, y, z} : Finset (Fin 6)) ≠ {0, 1, 2})
    (hsecond : ({x, y, z} : Finset (Fin 6)) ≠ {0, 3, 5})
    (hthird : ({x, y, z} : Finset (Fin 6)) ≠ {1, 2, 5}) :
    ¬ Dominates maxMinRefuterDesign ({x, y, z} : Finset (Fin 6)) := by
  rw [dominates_triple_iff_signFreeTripleGate_and_tripleGapDet _ x y z hxy hxz hyz]
  simp only [SignFreeTripleGate, tripleGapDet_eq_tripleDetForm, maxMinRefuterDesign_leverage,
    maxMinRefuterDesign_pairGapMinor, maxMinRefuterDesign_pairing]
  fin_cases x <;> fin_cases y <;> fin_cases z <;>
    first
      | exact absurd rfl hxy
      | exact absurd rfl hxz
      | exact absurd rfl hyz
      | exact absurd (by decide) hfirst
      | exact absurd (by decide) hsecond
      | exact absurd (by decide) hthird
      | norm_num [tripleDetForm, maxMinRefuterPair]

theorem maxMinRefuterDesign_not_dominates {selected : Finset (Fin 6)}
    (hcard : selected.card = 3) (hfirst : selected ≠ {0, 1, 2})
    (hsecond : selected ≠ {0, 3, 5}) (hthird : selected ≠ {1, 2, 5}) :
    ¬ Dominates maxMinRefuterDesign selected := by
  obtain ⟨x, y, z, hxy, hxz, hyz, hsel⟩ := Finset.card_eq_three.mp hcard
  subst hsel
  exact maxMinRefuterDesign_not_dominates_triple x y z hxy hxz hyz hfirst hsecond hthird

theorem dominates_maxMinRefuterDesign_zero_one_two :
    Dominates maxMinRefuterDesign ({0, 1, 2} : Finset (Fin 6)) := by
  refine dominates_of_signFreeTripleGate_of_tripleGapDet_nonneg maxMinRefuterDesign 0 1 2
    (by decide) (by decide) (by decide) ?_ ?_
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [maxMinRefuterDesign_leverage, maxMinRefuterDesign_pairGapMinor,
        maxMinRefuterPair] <;>
      norm_num
  · rw [tripleGapDet_eq_tripleDetForm, maxMinRefuterDesign_leverage,
      maxMinRefuterDesign_leverage, maxMinRefuterDesign_leverage, maxMinRefuterDesign_pairing,
      maxMinRefuterDesign_pairing, maxMinRefuterDesign_pairing]
    simp [tripleDetForm, maxMinRefuterPair]
    norm_num

/-- **NO MONOCHROMATIC TRIPLE CARRIES ITS SPLIT.**  A uniform `(6,3)` design and a
threshold at which EVERY triple whose three edge weights lie on one side of the
threshold fails, together with its complement, while the design has a dominating
triple.  The threshold `16/157` is the max-min weight of the reversed edge weight,
negated, so the tree's own selection — `Gtz.maxMinWeight`, `Gtz.exists_heavyTriple`
and `Gtz.exists_lightTriple` — returns only useless candidates here.  The statement
names no orientation, so it kills both classes of that threshold at once.

Five of the twenty triples are monochromatic at `16/157`: `{0,1,4}`, `{0,2,4}`,
`{0,2,5}`, `{0,4,5}` and `{1,3,4}`.  The three dominating triples are `{0,1,2}`,
`{0,3,5}` and `{1,2,5}`.  The frame is rational with entry denominators dividing
`35`, every share lies strictly inside `(1/6, 5/6)`, and the design is parallel
free, so neither deflation, nor the Gale ceiling, nor the parallel merge closes
it. -/
theorem exists_uniformDesign_monochromaticTriples_fail_sixThree :
    ∃ D : WeightedDesign 6 3, (∀ atomIndex : Fin 6, D.weight atomIndex = (6 : ℝ)⁻¹)
      ∧ (∃ p q r : Fin 6, p ≠ q ∧ p ≠ r ∧ q ≠ r
          ∧ Dominates D ({p, q, r} : Finset (Fin 6)))
      ∧ ∀ x y z : Fin 6, x ≠ y → x ≠ z → y ≠ z →
          ((16 / 157 ≤ edgeWeight D x y ∧ 16 / 157 ≤ edgeWeight D x z
              ∧ 16 / 157 ≤ edgeWeight D y z)
            ∨ (edgeWeight D x y ≤ 16 / 157 ∧ edgeWeight D x z ≤ 16 / 157
              ∧ edgeWeight D y z ≤ 16 / 157)) →
          ¬ Dominates D ({x, y, z} : Finset (Fin 6))
            ∧ ¬ Dominates D (({x, y, z} : Finset (Fin 6))ᶜ) := by
  refine ⟨maxMinRefuterDesign, maxMinRefuterDesign_weight,
    ⟨0, 1, 2, by decide, by decide, by decide, dominates_maxMinRefuterDesign_zero_one_two⟩, ?_⟩
  intro x y z hxy hxz hyz hmono
  rw [maxMinRefuterDesign_edgeWeight, maxMinRefuterDesign_edgeWeight,
    maxMinRefuterDesign_edgeWeight] at hmono
  fin_cases x <;> fin_cases y <;> fin_cases z <;>
    first
      | exact absurd rfl hxy
      | exact absurd rfl hxz
      | exact absurd rfl hyz
      | exact ⟨maxMinRefuterDesign_not_dominates (by decide) (by decide) (by decide) (by decide),
          maxMinRefuterDesign_not_dominates (by decide) (by decide) (by decide) (by decide)⟩
      | exact absurd hmono (by norm_num [maxMinRefuterEdge])

/-! ## 7. The cross mass reads the second invariant of a half-shifted chart block -/

/-- **THE SECOND INVARIANT OF A HALF-SHIFTED CHART BLOCK.**  It is the share excess
squared, plus the landed cross mass, less three quarters, halved.  No weight
hypothesis, no tie, and the identity is field blind.  The only input is idempotency
of the chart, through the row law behind `Gtz.blockSquareMass_add_crossBlockMass`. -/
theorem secondInvariantOfThree_projectionBlock_sub_half {m : ℕ} (D : WeightedDesign m 3)
    (pick : Fin 3 → Fin m) (hinj : Function.Injective pick) :
    secondInvariantOfThree
        ((projectionOfDesign D).submatrix pick pick - (2 : ℝ)⁻¹ • 1)
      = (((∑ slot, atomShare D (pick slot)) - 3 / 2) ^ 2
          + crossBlockMass D pick - 3 / 4) / 2 := by
  have hsym : ∀ a b : Fin m, projectionOfDesign D b a = projectionOfDesign D a b := by
    intro a b
    conv_lhs => rw [← projectionOfDesign_transpose D]
    rfl
  have hmass := blockSquareMass_add_crossBlockMass D pick hinj
  simp only [Fin.sum_univ_three, projectionOfDesign_diagonal, hsym (pick 0) (pick 1),
    hsym (pick 0) (pick 2), hsym (pick 1) (pick 2)] at hmass
  simp only [secondInvariantOfThree, Matrix.sub_apply, Matrix.submatrix_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.sum_univ_three, atomShare,
    projectionOfDesign_diagonal, hsym (pick 0) (pick 1), hsym (pick 0) (pick 2),
    hsym (pick 1) (pick 2)]
  norm_num [Fin.ext_iff]
  linear_combination (-1 / 2 : ℝ) * hmass

/-- **THE SAME IDENTITY, INDEXED BY THE SUBSET.**  The form the chart analysis uses:
with `T` the share excess of the triple and `R` its cross mass, the second invariant
of the half-shifted block is `(T ^ 2 + R - 3 / 4) / 2`. -/
theorem secondInvariantOfThree_projectionBlock_sub_half_finset {m : ℕ}
    (D : WeightedDesign m 3) {selected : Finset (Fin m)} (hcard : selected.card = 3) :
    secondInvariantOfThree
        ((projectionOfDesign D).submatrix (selected.orderEmbOfFin hcard)
          (selected.orderEmbOfFin hcard) - (2 : ℝ)⁻¹ • 1)
      = (((∑ atomLabel ∈ selected, atomShare D atomLabel) - 3 / 2) ^ 2
          + crossMass D selected - 3 / 4) / 2 := by
  rw [secondInvariantOfThree_projectionBlock_sub_half D (selected.orderEmbOfFin hcard)
      (selected.orderEmbOfFin hcard).injective,
    crossBlockMass_eq_crossMass D (selected.orderEmbOfFin hcard)
      (selected.orderEmbOfFin hcard).injective,
    image_orderEmbOfFin_eq hcard, sum_orderEmbOfFin_eq_sum selected hcard (atomShare D)]

end Gtz
