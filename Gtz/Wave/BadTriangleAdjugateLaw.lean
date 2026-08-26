/-
Copyright (c) 2026 Grigory Evko. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Gtz.LinAlg.AdjugatePosSemidef
import Gtz.LinAlg.SignForcing
import Gtz.Wave.CornerBadTriangle
import Gtz.Wave.CrossLedgerRigidity

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

/-!
# A bad triangle is one adjugate form read at three atoms

A BAD TRIANGLE of a `(6,3)` design is three labels whose three co-pair minors are
all at most zero.  `Gtz.forall_coTripleMinor_nonpos_or_badTriangle` puts every
primitive boundary system on one of two horns, and the second horn is a bad
triangle.  `Gtz.corner_badTriangle_nonpos` shows that a corner always sits on
that second horn.

This module reduces the whole bad-triangle condition to ONE `3x3` symmetric
matrix and its adjugate.

## The reduction

Write `T` for the OUTSIDE TRIPLE of a candidate triangle `{a, b, c}`, that is
`T = {a, b, c}ᶜ`, and write `B = subsetSum D T - 1` for the gap of that outside
triple.  The complement of the pair `{a, b}` is `insert c T`, so the four-set
that the co-pair minor of `{a, b}` decides is the outside triple with the third
inside label added.  The rank-one determinant expansion
`Gtz.det_add_atomMatrix_adjugate` then gives

  `det (totalGap D) * coPairMinor D a b = det B + g_c ⬝ (adjugate B) g_c` .

So the three co-pair minors of the triangle are ONE scalar `det B` and ONE
quadratic form `adjugate B`, read at the three inside atoms.

## The five laws

* **The triangle trace law.**  The three readings total the adjugate trace
  against the total gap, and every copy of `det B` cancels:

    `det (totalGap D) * (m_ab + m_ac + m_bc) = trace (adjugate B * totalGap D)` .

* **A dominating outside triple degenerates the triangle.**  If `T` dominates,
  each four-set `insert x T` is a sum of two positive semidefinite matrices, so
  its determinant is at least zero and each co-pair minor is at least zero.  A
  bad triangle there therefore has all three minors EXACTLY ZERO, never strictly
  negative, and each of the three four-sets dominates without dominating
  strictly.

* **The adjugate criterion, and it is an equivalence.**  If `adjugate B = 0` then
  all three co-pair minors are zero, with no hypothesis at all.  This strictly
  contains `Gtz.corner_outside_coPairMinor_eq_zero`, because a corner gap
  `lam • atomMatrix u` has zero adjugate.  The converse holds as soon as the
  outside triple dominates, and Part 9 proves it.

* **A dominating outside triple sends a bad triangle to a corner.**  The three
  bridges each read as a sum of two nonnegative terms that totals zero, so the
  outside gap determinant is zero and the adjugate form vanishes at each of the
  three inside atoms.  A design has no probe that the outside gap kills and that
  the three inside atoms all miss, so the adjugate itself is zero, and the
  outside gap is a nonnegative multiple of an atom matrix.  The two equivalences
  are `Gtz.badTriangle_iff_adjugate_outsideGap_eq_zero` and
  `Gtz.badTriangle_iff_exists_rankOne_outsideGap`.

* **The parallel class of three.**  If the outside triple's atom sum is a scaled
  atom matrix, one pairing inequality for each inside label decides the whole
  triangle.  This is the mechanism of every bad triangle in the owned corpus, and
  primitivity removes it.

## The parity law

At a design whose co-readings are all below one — the landed consequence of a
primitive boundary system, `Gtz.totalGapReading_lt_one_of_isPrimitiveDesign_of_isTie_sixThree`
— a bad triangle forces the product of its three co-pairings below the negative
of the product of its three co-readings, as soon as its co-triple minor is
positive.  In particular no co-pairing of a bad triangle vanishes.

## The brick that the converse needs

`Gtz.posSemidef_adjugate` in `Gtz/LinAlg/AdjugatePosSemidef.lean`: the adjugate of
a positive semidefinite matrix is positive semidefinite, at every finite index
type.  Mathlib carries the definite case only, through `adjugate M = det M * M⁻¹`,
and that identity needs an inverse.  The brick factors the matrix as `Lᴴ L`,
reverses the product with `Matrix.adjugate_mul_distrib`, and reads
`adjugate M = adjugate L * (adjugate L)ᴴ`.

## The field-blindness ceiling

Every proof in this module is a polynomial identity or a positive semidefinite
fact.  Both transfer word for word from the real symmetric forms to the complex
Hermitian forms, with the squared co-pairing replaced by its squared modulus and
the co-pairing product by its real part.  So NO law in this module can close the
`(6,3)` residual on its own, because the residual is false over the complex
numbers.  The real ingredient — six generic rank-one forms span the six
dimensions of `Sym_3(ℝ)`, and nine do not span the nine of `Herm_3(ℂ)` — enters
nowhere here, and any lane that uses these laws must supply it separately.

The complex vocabulary carries no analogue of `Gtz.totalGap`, so there is no
complex co-pair minor and no direct control test against
`Gtz.complexHingeSixDesign`.  The ceiling above is read off the proofs instead.

Parts 9 and 10 stay below that ceiling.  The adjugate of a Hermitian matrix is
Hermitian, the factorization reads no eigenvalue, and the design count uses only
Parseval and positive weights.  Each step has a complex analogue.

## The field door, and it is Part 11

The parity law is the exception, and Part 11 spends it.  The triangle product of
three real vectors is a gauge invariant of the three LINES
(`Gtz.triangleProduct_smul`), so its sign is a two-graph datum.  Sign forcing
(`Gtz.exists_nonneg_triangleProduct_of_card_ge`) reads that datum: `k + 2` real
vectors in `R^k` carry a triple of nonnegative product, which is FIVE atoms at
rank three.  A `(6,3)` design has six.

`Gtz.exists_not_badTriangle_of_coReading_lt_one` is the payoff.  At a `(6,3)`
design whose co-readings are below one, some triple is not a bad triangle of
positive co-triple minor.

The complex threshold of the same theorem is `2 k + 2`, which is EIGHT atoms at
rank three (`Gtz.exists_pos_realTriangleProduct_of_complex_card_ge`).  Six atoms
do not reach it.  So Part 11 is not replayable over the complex numbers at the
size that matters, and it is the only part of this module of which that is true.

## What was measured, and what it is not

MEASURED, not proved here: the ten owned `(6,3)` boundary systems carry a bad
triangle in exactly four cases, and each of the four has a parallel class of
three labels, with the bad triangle on the complement of that class.  The five
with no parallel class of three carry no bad triangle.  MEASURED over 27481
all-heavy configurations without parallel pairs: 20448 bad triangles, and the
outside triple gap was indefinite in every one of them, in agreement with the
laws below.  These numbers are prose.  They give the shape of the problem, and
they are not results.
-/

namespace Gtz

open Matrix Finset

/-! ## Part 1 — the complement of a pair, inside a triangle -/

/-- **THE COMPLEMENT OF A PAIR IS THE OUTSIDE TRIPLE PLUS THE THIRD LABEL.**  The
whole cardinality bookkeeping of this module, isolated.  Compare
`Gtz.exists_compl_pair_eq_insert_of_card_three`, which starts from a triple and
finds the third outside label. -/
theorem compl_pair_eq_insert_compl_triple {a b c : Fin 6} (hac : a ≠ c) (hbc : b ≠ c) :
    (({a, b} : Finset (Fin 6))ᶜ) = insert c ((({a, b, c} : Finset (Fin 6))ᶜ)) := by
  ext x
  simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or]
  constructor
  · rintro ⟨hxa, hxb⟩
    by_cases hxc : x = c
    · exact Or.inl hxc
    · exact Or.inr ⟨hxa, hxb, hxc⟩
  · rintro (rfl | ⟨hxa, hxb, _⟩)
    · exact ⟨fun hca => hac hca.symm, fun hcb => hbc hcb.symm⟩
    · exact ⟨hxa, hxb⟩

/-- The third label is not in the outside triple. -/
theorem third_notMem_compl_triple (a b c : Fin 6) :
    c ∉ (({a, b, c} : Finset (Fin 6))ᶜ) := by simp

/-! The two reorderings of a triangle that this module needs are the shipped
`Gtz.triple_swap_eq` (`{x, z, y} = {x, y, z}`) and `Gtz.triple_rotate`
(`{first, second, third} = {third, first, second}`, used at `b c a`). -/

/-! ## Part 2 — the co-pair minor is one adjugate reading -/

/-- **THE OUTSIDE-TRIPLE BRIDGE.**  The co-pair minor of two labels of a triangle
is the outside triple's gap determinant plus the adjugate reading of the THIRD
label of that triangle.

This is `Gtz.det_totalGap_mul_coPairMinor` composed with the rank-one determinant
expansion `Gtz.det_add_atomMatrix_adjugate`.  It needs no tie, no primitivity, no
weight, and no sign anywhere. -/
theorem det_totalGap_mul_coPairMinor_eq_outsideGap (D : WeightedDesign 6 3)
    {a b c : Fin 6} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (totalGap D).det * coPairMinor D a b
      = (subsetSum D ((({a, b, c} : Finset (Fin 6))ᶜ)) - 1).det
        + D.atom c ⬝ᵥ ((subsetSum D ((({a, b, c} : Finset (Fin 6))ᶜ)) - 1).adjugate
            *ᵥ D.atom c) := by
  rw [det_totalGap_mul_coPairMinor D (by norm_num) hab,
    compl_pair_eq_insert_compl_triple hac hbc,
    subsetSum_insert_sub_one D (third_notMem_compl_triple a b c),
    det_add_atomMatrix_adjugate]

/-- The bridge at the second pair of the triangle. -/
theorem det_totalGap_mul_coPairMinor_eq_outsideGap_mid (D : WeightedDesign 6 3)
    {a b c : Fin 6} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (totalGap D).det * coPairMinor D a c
      = (subsetSum D ((({a, b, c} : Finset (Fin 6))ᶜ)) - 1).det
        + D.atom b ⬝ᵥ ((subsetSum D ((({a, b, c} : Finset (Fin 6))ᶜ)) - 1).adjugate
            *ᵥ D.atom b) := by
  have h := det_totalGap_mul_coPairMinor_eq_outsideGap D hac hab (Ne.symm hbc)
  rwa [triple_swap_eq (x := a) (y := b) (z := c)] at h

/-- The bridge at the third pair of the triangle. -/
theorem det_totalGap_mul_coPairMinor_eq_outsideGap_last (D : WeightedDesign 6 3)
    {a b c : Fin 6} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (totalGap D).det * coPairMinor D b c
      = (subsetSum D ((({a, b, c} : Finset (Fin 6))ᶜ)) - 1).det
        + D.atom a ⬝ᵥ ((subsetSum D ((({a, b, c} : Finset (Fin 6))ᶜ)) - 1).adjugate
            *ᵥ D.atom a) := by
  have h := det_totalGap_mul_coPairMinor_eq_outsideGap D hbc (Ne.symm hab) (Ne.symm hac)
  rwa [triple_rotate b c a] at h

/-! ## Part 3 — the triangle trace law -/

/-- The outside triple and the triangle rebuild the total gap. -/
theorem totalGap_eq_outsideGap_add_subsetSum (D : WeightedDesign 6 3) (a b c : Fin 6) :
    totalGap D
      = (subsetSum D ((({a, b, c} : Finset (Fin 6))ᶜ)) - 1)
        + subsetSum D ({a, b, c} : Finset (Fin 6)) := by
  have hsplit : subsetSum D ((({a, b, c} : Finset (Fin 6))ᶜ))
      + subsetSum D ({a, b, c} : Finset (Fin 6)) = subsetSum D Finset.univ := by
    rw [subsetSum, subsetSum, subsetSum]
    have h := Finset.sum_add_sum_compl (({a, b, c} : Finset (Fin 6))ᶜ)
      (fun label => atomMatrix (D.atom label))
    rwa [compl_compl] at h
  rw [totalGap, ← hsplit]
  abel

/-- **THE TRIANGLE TRACE LAW.**  The three co-pair minors of a triangle total the
adjugate trace of the outside triple's gap against the total gap.  Every copy of
the outside determinant cancels, so the law reads one matrix pairing and nothing
else.

Unconditional: no tie, no primitivity, no weight, no sign. -/
theorem det_totalGap_mul_sum_coPairMinor_eq_trace (D : WeightedDesign 6 3)
    {a b c : Fin 6} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (totalGap D).det * (coPairMinor D a b + coPairMinor D a c + coPairMinor D b c)
      = Matrix.trace
          ((subsetSum D ((({a, b, c} : Finset (Fin 6))ᶜ)) - 1).adjugate * totalGap D) := by
  classical
  have hone := det_totalGap_mul_coPairMinor_eq_outsideGap D hab hac hbc
  have htwo := det_totalGap_mul_coPairMinor_eq_outsideGap_mid D hab hac hbc
  have hthree := det_totalGap_mul_coPairMinor_eq_outsideGap_last D hab hac hbc
  have hreadings : ∑ label ∈ ({a, b, c} : Finset (Fin 6)),
        D.atom label
          ⬝ᵥ ((subsetSum D ((({a, b, c} : Finset (Fin 6))ᶜ)) - 1).adjugate *ᵥ D.atom label)
      = ((subsetSum D ((({a, b, c} : Finset (Fin 6))ᶜ)) - 1).adjugate
          * subsetSum D ({a, b, c} : Finset (Fin 6))).trace :=
    sum_readings_eq_trace D _ _
  have hexpand : ∑ label ∈ ({a, b, c} : Finset (Fin 6)),
        D.atom label
          ⬝ᵥ ((subsetSum D ((({a, b, c} : Finset (Fin 6))ᶜ)) - 1).adjugate *ᵥ D.atom label)
      = D.atom a ⬝ᵥ ((subsetSum D ((({a, b, c} : Finset (Fin 6))ᶜ)) - 1).adjugate *ᵥ D.atom a)
        + D.atom b ⬝ᵥ ((subsetSum D ((({a, b, c} : Finset (Fin 6))ᶜ)) - 1).adjugate *ᵥ D.atom b)
        + D.atom c ⬝ᵥ ((subsetSum D ((({a, b, c} : Finset (Fin 6))ᶜ)) - 1).adjugate
            *ᵥ D.atom c) := by
    rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
      Finset.sum_singleton]
    ring
  have hselfTrace : Matrix.trace
        ((subsetSum D ((({a, b, c} : Finset (Fin 6))ᶜ)) - 1).adjugate
          * (subsetSum D ((({a, b, c} : Finset (Fin 6))ᶜ)) - 1))
      = 3 * (subsetSum D ((({a, b, c} : Finset (Fin 6))ᶜ)) - 1).det := by
    rw [Matrix.adjugate_mul, Matrix.trace_smul, Matrix.trace_one]
    simp only [Fintype.card_fin, smul_eq_mul, Nat.cast_ofNat]
    ring
  have hsplit : Matrix.trace
        ((subsetSum D ((({a, b, c} : Finset (Fin 6))ᶜ)) - 1).adjugate * totalGap D)
      = 3 * (subsetSum D ((({a, b, c} : Finset (Fin 6))ᶜ)) - 1).det
        + ((subsetSum D ((({a, b, c} : Finset (Fin 6))ᶜ)) - 1).adjugate
            * subsetSum D ({a, b, c} : Finset (Fin 6))).trace := by
    rw [totalGap_eq_outsideGap_add_subsetSum D a b c, Matrix.mul_add, Matrix.trace_add,
      hselfTrace]
  rw [hsplit, ← hreadings, hexpand]
  linarith [hone, htwo, hthree]

/-! ## Part 4 — a dominating outside triple degenerates the triangle -/

/-- The four-set of the outside triple and one inside label is positive
semidefinite as soon as the outside triple dominates. -/
theorem posSemidef_gap_insert_of_dominates (D : WeightedDesign 6 3) {a b c : Fin 6}
    (hdom : Dominates D ((({a, b, c} : Finset (Fin 6))ᶜ))) :
    (subsetSum D (insert c ((({a, b, c} : Finset (Fin 6))ᶜ))) - 1).PosSemidef := by
  rw [subsetSum_insert_sub_one D (third_notMem_compl_triple a b c)]
  exact hdom.add (posSemidef_atomMatrix (D.atom c))

/-- **A DOMINATING OUTSIDE TRIPLE MAKES EVERY CO-PAIR MINOR OF ITS TRIANGLE
NONNEGATIVE.**  The four-set that the minor decides is a sum of two positive
semidefinite matrices, so its determinant is at least zero, and the total gap
determinant is a positive factor. -/
theorem coPairMinor_nonneg_of_dominates_outsideTriple (D : WeightedDesign 6 3)
    {a b c : Fin 6} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hdom : Dominates D ((({a, b, c} : Finset (Fin 6))ᶜ))) :
    0 ≤ coPairMinor D a b := by
  have hpsd : (subsetSum D ((({a, b} : Finset (Fin 6))ᶜ)) - 1).PosSemidef := by
    rw [compl_pair_eq_insert_compl_triple hac hbc]
    exact posSemidef_gap_insert_of_dominates D hdom
  have hdet : 0 ≤ (subsetSum D ((({a, b} : Finset (Fin 6))ᶜ)) - 1).det := hpsd.det_nonneg
  have hbridge := det_totalGap_mul_coPairMinor D (by norm_num) hab
  have hpos : 0 < (totalGap D).det := (posDef_totalGap D (by norm_num)).det_pos
  nlinarith [hbridge, hdet, hpos]

/-- **A BAD TRIANGLE WITH A DOMINATING OUTSIDE TRIPLE IS EXACTLY DEGENERATE.**
Each of its three co-pair minors is zero, never strictly negative.  So the second
horn of `Gtz.forall_coTripleMinor_nonpos_or_badTriangle`, when its outside triple
dominates, is always the equality case that `Gtz.corner_exists_outside_badTriangle`
exhibits at a corner. -/
theorem coPairMinor_eq_zero_of_badTriangle_of_dominates_outsideTriple
    (D : WeightedDesign 6 3) {a b c : Fin 6} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hdom : Dominates D ((({a, b, c} : Finset (Fin 6))ᶜ)))
    (hone : coPairMinor D a b ≤ 0) (htwo : coPairMinor D a c ≤ 0)
    (hthree : coPairMinor D b c ≤ 0) :
    coPairMinor D a b = 0 ∧ coPairMinor D a c = 0 ∧ coPairMinor D b c = 0 := by
  have hfirst := coPairMinor_nonneg_of_dominates_outsideTriple D hab hac hbc hdom
  have hsecond : 0 ≤ coPairMinor D a c := by
    have h := coPairMinor_nonneg_of_dominates_outsideTriple D hac hab (Ne.symm hbc)
      (by rwa [triple_swap_eq (x := a) (y := b) (z := c)])
    exact h
  have hthirdNonneg : 0 ≤ coPairMinor D b c := by
    have h := coPairMinor_nonneg_of_dominates_outsideTriple D hbc (Ne.symm hab) (Ne.symm hac)
      (by rwa [triple_rotate b c a])
    exact h
  exact ⟨le_antisymm hone hfirst, le_antisymm htwo hsecond, le_antisymm hthree hthirdNonneg⟩

/-- **THE THREE FOUR-SETS OF SUCH A TRIANGLE ALL DOMINATE, AND NONE DOMINATES
STRICTLY.**  A bad triangle whose outside triple dominates therefore says that
every four-set built from that triple sits exactly on the boundary. -/
theorem gap_insert_posSemidef_not_posDef_of_badTriangle_of_dominates
    (D : WeightedDesign 6 3) {a b c : Fin 6} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hdom : Dominates D ((({a, b, c} : Finset (Fin 6))ᶜ)))
    (hone : coPairMinor D a b ≤ 0) (htwo : coPairMinor D a c ≤ 0)
    (hthree : coPairMinor D b c ≤ 0) :
    (subsetSum D (insert c ((({a, b, c} : Finset (Fin 6))ᶜ))) - 1).PosSemidef
      ∧ ¬ (subsetSum D (insert c ((({a, b, c} : Finset (Fin 6))ᶜ))) - 1).PosDef := by
  refine ⟨posSemidef_gap_insert_of_dominates D hdom, ?_⟩
  intro hposDef
  obtain ⟨hzero, _, _⟩ :=
    coPairMinor_eq_zero_of_badTriangle_of_dominates_outsideTriple D hab hac hbc hdom
      hone htwo hthree
  have hbridge := det_totalGap_mul_coPairMinor D (by norm_num) hab
  rw [hzero, mul_zero, compl_pair_eq_insert_compl_triple hac hbc] at hbridge
  exact absurd hposDef.det_pos (by rw [← hbridge]; exact lt_irrefl 0)

/-! ## Part 5 — the adjugate criterion -/

/-- A vanishing adjugate forces a vanishing determinant. -/
theorem det_eq_zero_of_adjugate_eq_zero {form : Matrix (Fin 3) (Fin 3) ℝ}
    (hadj : form.adjugate = 0) : form.det = 0 := by
  have hmul := Matrix.adjugate_mul form
  rw [hadj, Matrix.zero_mul] at hmul
  have hentry := congrFun (congrFun hmul 0) 0
  simpa using hentry.symm

/-- **THE ADJUGATE CRITERION.**  A vanishing adjugate at the outside triple's gap
makes every co-pair minor of the triangle exactly zero.

No tie, no primitivity, no weight, no domination.  This strictly contains
`Gtz.corner_outside_coPairMinor_eq_zero`: a corner gap is `lam • atomMatrix u`,
whose adjugate vanishes. -/
theorem coPairMinor_eq_zero_of_adjugate_outsideGap_eq_zero (D : WeightedDesign 6 3)
    {a b c : Fin 6} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hadj : (subsetSum D ((({a, b, c} : Finset (Fin 6))ᶜ)) - 1).adjugate = 0) :
    coPairMinor D a b = 0 := by
  have hbridge := det_totalGap_mul_coPairMinor_eq_outsideGap D hab hac hbc
  rw [hadj, det_eq_zero_of_adjugate_eq_zero hadj] at hbridge
  simp only [Matrix.zero_mulVec, dotProduct_zero, add_zero] at hbridge
  have hpos : 0 < (totalGap D).det := (posDef_totalGap D (by norm_num)).det_pos
  have : (totalGap D).det * coPairMinor D a b = 0 := hbridge
  rcases mul_eq_zero.mp this with hzero | hzero
  · exact absurd hzero (ne_of_gt hpos)
  · exact hzero

/-- The adjugate of a corner gap vanishes: a scaled atom matrix has rank at most
one, and in three dimensions every two-by-two cofactor of it is zero. -/
theorem adjugate_smul_atomMatrix_eq_zero (lam : ℝ) (u : Fin 3 → ℝ) :
    (lam • atomMatrix u).adjugate = 0 := by
  rw [Matrix.adjugate_fin_three]
  ext rowIndex colIndex
  fin_cases rowIndex <;> fin_cases colIndex <;>
    simp [atomMatrix, Matrix.vecMulVec_apply] <;> ring

/-- **THE ADJUGATE CRITERION CONTAINS THE CORNER.**  The corner hypothesis of
`Gtz.corner_outside_coPairMinor_eq_zero` gives a vanishing adjugate, so that
theorem is the adjugate criterion at a corner. -/
theorem adjugate_outsideGap_eq_zero_of_corner (D : WeightedDesign 6 3)
    {a b c : Fin 6} {lam : ℝ} {u : Fin 3 → ℝ}
    (hgap : subsetSum D ((({a, b, c} : Finset (Fin 6))ᶜ)) - 1 = lam • atomMatrix u) :
    (subsetSum D ((({a, b, c} : Finset (Fin 6))ᶜ)) - 1).adjugate = 0 := by
  rw [hgap]
  exact adjugate_smul_atomMatrix_eq_zero lam u

/-- **A VANISHING ADJUGATE IS A BAD TRIANGLE**, in the exact shape of the second
horn of `Gtz.forall_coTripleMinor_nonpos_or_badTriangle`. -/
theorem badTriangle_of_adjugate_outsideGap_eq_zero (D : WeightedDesign 6 3)
    {a b c : Fin 6} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hadj : (subsetSum D ((({a, b, c} : Finset (Fin 6))ᶜ)) - 1).adjugate = 0) :
    coPairMinor D a b = 0 ∧ coPairMinor D a c = 0 ∧ coPairMinor D b c = 0 := by
  refine ⟨coPairMinor_eq_zero_of_adjugate_outsideGap_eq_zero D hab hac hbc hadj, ?_, ?_⟩
  · exact coPairMinor_eq_zero_of_adjugate_outsideGap_eq_zero D hac hab (Ne.symm hbc)
      (by rwa [triple_swap_eq (x := a) (y := b) (z := c)])
  · exact coPairMinor_eq_zero_of_adjugate_outsideGap_eq_zero D hbc (Ne.symm hab) (Ne.symm hac)
      (by rwa [triple_rotate b c a])

/-! ## Part 6 — the parallel class of three, which is the corpus mechanism -/

/-- The gap of a scaled atom matrix has determinant `scale * leverage - 1`.  Two
eigenvalues of that gap are `-1`, so the two signs cancel. -/
theorem det_smul_atomMatrix_sub_one (scale : ℝ) (axis : Fin 3 → ℝ) :
    (scale • atomMatrix axis - 1).det = scale * leverageOf axis - 1 := by
  simp [Matrix.det_fin_three, Matrix.sub_apply, Matrix.smul_apply, atomMatrix,
    Matrix.vecMulVec_apply, leverageOf, Fin.sum_univ_three]
  ring

/-- The adjugate reading of that gap, at any probe.  Two terms: the squared
pairing with the axis, and the probe's own leverage against the axis gap. -/
theorem dotProduct_adjugate_smul_atomMatrix_sub_one (scale : ℝ) (axis probe : Fin 3 → ℝ) :
    probe ⬝ᵥ ((scale • atomMatrix axis - 1).adjugate *ᵥ probe)
      = scale * (axis ⬝ᵥ probe) ^ 2
        + (1 - scale * leverageOf axis) * leverageOf probe := by
  simp [Matrix.adjugate_fin_three, Matrix.sub_apply, Matrix.smul_apply, atomMatrix,
    Matrix.vecMulVec_apply, leverageOf, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
  ring

/-- **THE PARALLEL CLASS OF THREE IS A BAD TRIANGLE.**  If the outside triple's
atom sum is a scaled atom matrix, the triangle's three co-pair minors are decided
by one inequality per inside label:

  `scale * (axis . g_x)^2  <=  (scale * leverageOf axis - 1) * (leverageOf g_x - 1)` .

Three equal atoms give `scale = 3`.  The corpus mechanism, isolated.

MEASURED: four of the ten owned `(6,3)` boundary systems carry a bad triangle,
and each of the four has exactly this shape — a parallel class of three labels,
with the triangle on the complement of that class.  Primitivity forbids a
parallel class outright, so this whole family of bad triangles is exactly what
`Gtz.IsPrimitiveDesign` removes.

DEAD ROUTE, recorded: Cauchy-Schwarz cannot relax the bound to one on the inside
leverage alone.  It gives `scale * (axis . g_x)^2 <= scale * l * l_x`, and that
clears the right side only when `scale * l + l_x <= 1`.  All-heavy forces
`l_x > 1`, so the relaxed form is never satisfiable.  The pairing must stay. -/
theorem coPairMinor_nonpos_of_outsideGap_eq_smul_atomMatrix (D : WeightedDesign 6 3)
    {a b c : Fin 6} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {scale : ℝ} {axis : Fin 3 → ℝ}
    (hsum : subsetSum D ((({a, b, c} : Finset (Fin 6))ᶜ)) = scale • atomMatrix axis)
    (hbound : scale * (axis ⬝ᵥ D.atom c) ^ 2
      ≤ (scale * leverageOf axis - 1) * (leverageOf (D.atom c) - 1)) :
    coPairMinor D a b ≤ 0 := by
  have hbridge := det_totalGap_mul_coPairMinor_eq_outsideGap D hab hac hbc
  rw [hsum, det_smul_atomMatrix_sub_one, dotProduct_adjugate_smul_atomMatrix_sub_one] at hbridge
  have hpos : 0 < (totalGap D).det := (posDef_totalGap D (by norm_num)).det_pos
  nlinarith [hbridge, hbound, hpos]

/-! ## Part 7 — the parity law -/

/-- A nonpositive co-pair minor says the squared co-pairing clears the product of
the two co-readings. -/
theorem sq_coPairing_ge_of_coPairMinor_nonpos {m k : ℕ} (D : WeightedDesign m k)
    {left right : Fin m} (hminor : coPairMinor D left right ≤ 0) :
    (1 - totalGapReading D left) * (1 - totalGapReading D right)
      ≤ coPairing D left right ^ 2 := by
  rw [coPairMinor] at hminor
  linarith

/-- **NO CO-PAIRING OF A BAD TRIANGLE VANISHES**, as soon as the two co-readings
are below one.  At a primitive `(6,3)` boundary system that hypothesis is landed
as `Gtz.totalGapReading_lt_one_of_isPrimitiveDesign_of_isTie_sixThree`. -/
theorem coPairing_ne_zero_of_coPairMinor_nonpos {m k : ℕ} (D : WeightedDesign m k)
    {left right : Fin m} (hleft : totalGapReading D left < 1)
    (hright : totalGapReading D right < 1) (hminor : coPairMinor D left right ≤ 0) :
    coPairing D left right ≠ 0 := by
  intro hzero
  have hge := sq_coPairing_ge_of_coPairMinor_nonpos D hminor
  rw [hzero] at hge
  nlinarith [hge, hleft, hright]

/-- **THE PARITY LAW.**  At a design whose co-readings are below one, a bad
triangle with a positive co-triple minor has its three co-pairings multiplying to
strictly less than minus the product of its three co-readings.  In particular
that product is strictly negative: the three co-pairings cannot all have the same
sign, and no two of them can be the only negative ones.

The co-triple minor is the outside triple's gap determinant divided by the total
gap determinant, through `Gtz.det_totalGap_mul_coTripleMinor`, so the hypothesis
selects exactly the outside triples of positive determinant. -/
theorem coPairing_prod_lt_of_badTriangle_of_coTripleMinor_pos {m k : ℕ}
    (D : WeightedDesign m k) {a b c : Fin m}
    (ha : totalGapReading D a < 1) (hb : totalGapReading D b < 1)
    (hc : totalGapReading D c < 1)
    (hone : coPairMinor D a b ≤ 0) (htwo : coPairMinor D a c ≤ 0)
    (hthree : coPairMinor D b c ≤ 0) (hpos : 0 < coTripleMinor D a b c) :
    coPairing D a b * coPairing D a c * coPairing D b c
      < -((1 - totalGapReading D a) * (1 - totalGapReading D b)
            * (1 - totalGapReading D c)) := by
  have hsa : 0 < 1 - totalGapReading D a := by linarith
  have hsb : 0 < 1 - totalGapReading D b := by linarith
  have hsc : 0 < 1 - totalGapReading D c := by linarith
  have hab := sq_coPairing_ge_of_coPairMinor_nonpos D hone
  have hac := sq_coPairing_ge_of_coPairMinor_nonpos D htwo
  have hbc := sq_coPairing_ge_of_coPairMinor_nonpos D hthree
  rw [coTripleMinor] at hpos
  nlinarith [mul_le_mul_of_nonneg_left hab hsc.le, mul_le_mul_of_nonneg_left hac hsb.le,
    mul_le_mul_of_nonneg_left hbc hsa.le, hpos, hsa, hsb, hsc]

/-- **THE PARITY, IN SIGN FORM.** -/
theorem coPairing_prod_neg_of_badTriangle_of_coTripleMinor_pos {m k : ℕ}
    (D : WeightedDesign m k) {a b c : Fin m}
    (ha : totalGapReading D a < 1) (hb : totalGapReading D b < 1)
    (hc : totalGapReading D c < 1)
    (hone : coPairMinor D a b ≤ 0) (htwo : coPairMinor D a c ≤ 0)
    (hthree : coPairMinor D b c ≤ 0) (hpos : 0 < coTripleMinor D a b c) :
    coPairing D a b * coPairing D a c * coPairing D b c < 0 := by
  have hsa : 0 < 1 - totalGapReading D a := by linarith
  have hsb : 0 < 1 - totalGapReading D b := by linarith
  have hsc : 0 < 1 - totalGapReading D c := by linarith
  have hmain := coPairing_prod_lt_of_badTriangle_of_coTripleMinor_pos D ha hb hc
    hone htwo hthree hpos
  nlinarith [hmain, mul_pos (mul_pos hsa hsb) hsc]

/-! ## Part 8 — the squeeze, and what it does not do

At a primitive boundary system some four-set dominates strictly
(`Gtz.exists_posDef_gap_erase_pair_of_isPrimitiveDesign_of_isTie`), so some
co-pair minor is strictly positive.  That pair cannot be an edge of a bad
triangle.  A pair sits inside exactly four of the twenty triples, so the squeeze
removes four candidate triangles and leaves sixteen.

MEASURED: every one of 27481 all-heavy configurations without parallel pairs
carries a strictly dominating four-set, and 13380 of them carry a bad triangle as
well.  The squeeze and a bad triangle therefore coexist, and the squeeze alone
does not close the second horn.  This is a negative result, and it is recorded
here so that the route is not opened again. -/

/-- **A STRICTLY DOMINATING FOUR-SET IS A STRICTLY POSITIVE CO-PAIR MINOR.** -/
theorem exists_coPairMinor_pos_of_isPrimitiveDesign_of_isTie (D : WeightedDesign 6 3)
    (hprimitive : IsPrimitiveDesign D) (htie : IsTie D) :
    ∃ leftLabel rightLabel : Fin 6, leftLabel ≠ rightLabel
      ∧ 0 < coPairMinor D leftLabel rightLabel := by
  obtain ⟨leftLabel, rightLabel, hne, hposDef⟩ :=
    exists_posDef_gap_erase_pair_of_isPrimitiveDesign_of_isTie D hprimitive htie
  refine ⟨leftLabel, rightLabel, hne, ?_⟩
  have hbridge := det_totalGap_mul_coPairMinor D (by norm_num) hne
  have hgap : 0 < (subsetSum D (({leftLabel, rightLabel} : Finset (Fin 6))ᶜ) - 1).det :=
    hposDef.det_pos
  have hpos : 0 < (totalGap D).det := (posDef_totalGap D (by norm_num)).det_pos
  nlinarith [hbridge, hgap, hpos]

/-- **THE STRICT PAIR IS NOT AN EDGE OF A BAD TRIANGLE.**  A pair of strictly
positive co-pair minor cannot sit inside a bad triangle. -/
theorem coPairMinor_pos_pair_not_subset_badTriangle (D : WeightedDesign 6 3)
    {leftLabel rightLabel a b c : Fin 6} (hne : leftLabel ≠ rightLabel)
    (hstrict : 0 < coPairMinor D leftLabel rightLabel)
    (hab : coPairMinor D a b ≤ 0) (hac : coPairMinor D a c ≤ 0)
    (hbc : coPairMinor D b c ≤ 0) :
    ¬ ({leftLabel, rightLabel} : Finset (Fin 6)) ⊆ ({a, b, c} : Finset (Fin 6)) := by
  intro hsub
  have hleft : leftLabel ∈ ({a, b, c} : Finset (Fin 6)) := hsub (by simp)
  have hright : rightLabel ∈ ({a, b, c} : Finset (Fin 6)) := hsub (by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hleft hright
  rcases hleft with rfl | rfl | rfl <;> rcases hright with rfl | rfl | rfl <;>
    first
      | exact absurd rfl hne
      | linarith
      | (rw [coPairMinor_comm] at hstrict; linarith)


/-! ## Part 9 — the converse of the adjugate criterion

Part 5 sends a vanishing adjugate to a bad triangle, with no hypothesis at all.
This part sends a bad triangle back to a vanishing adjugate, under the one
hypothesis that the outside triple dominates.

The new ingredient is `Gtz.posSemidef_adjugate`: the adjugate of a positive
semidefinite matrix is positive semidefinite.  Mathlib carries the definite case
only, through `adjugate M = det M • M⁻¹`, and it carries no matrix square root.
-/

/-- **A DOMINATING OUTSIDE TRIPLE HIDES NO KERNEL FROM THE THREE INSIDE ATOMS.**
A probe that the outside triple's gap kills, and that the three inside atoms all
read as zero, is itself zero.

One scalar count carries the proof.  The gap form of a selection is the
deficiency-weighted readings inside the selection minus the weighted readings
outside it (`Gtz.dotProduct_subsetSum_sub_one_mulVec`).  Here the readings
outside the selection are the three inside atoms of the triangle, and they
vanish.  Every deficiency `1 - t` is positive, so every reading in the outside
triple vanishes as well.  Parseval then reads the probe energy as zero.

This is where the design structure enters.  The statement is false for a bare
positive semidefinite matrix. -/
theorem eq_zero_of_outsideGap_mulVec_eq_zero_of_inside_orthogonal (D : WeightedDesign 6 3)
    {a b c : Fin 6} {probe : Fin 3 → ℝ}
    (hker : (subsetSum D ((({a, b, c} : Finset (Fin 6))ᶜ)) - 1) *ᵥ probe = 0)
    (hreadA : D.atom a ⬝ᵥ probe = 0) (hreadB : D.atom b ⬝ᵥ probe = 0)
    (hreadC : D.atom c ⬝ᵥ probe = 0) :
    probe = 0 := by
  classical
  have hquad : probe
      ⬝ᵥ ((subsetSum D ((({a, b, c} : Finset (Fin 6))ᶜ)) - 1) *ᵥ probe) = 0 := by
    rw [hker, dotProduct_zero]
  rw [dotProduct_subsetSum_sub_one_mulVec, compl_compl] at hquad
  have hinside : ∑ label ∈ ({a, b, c} : Finset (Fin 6)),
      D.weight label * (D.atom label ⬝ᵥ probe) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun label hmem => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl
    · rw [hreadA]; ring
    · rw [hreadB]; ring
    · rw [hreadC]; ring
  have houtside : ∑ label ∈ ((({a, b, c} : Finset (Fin 6))ᶜ)),
      (1 - D.weight label) * (D.atom label ⬝ᵥ probe) ^ 2 = 0 := by
    rw [hinside] at hquad
    linarith [hquad]
  have hdeficiency : ∀ label : Fin 6, 0 < 1 - D.weight label := by
    intro label
    have := weight_lt_one D (by norm_num) label
    linarith
  have hnonneg : ∀ label ∈ ((({a, b, c} : Finset (Fin 6))ᶜ)),
      0 ≤ (1 - D.weight label) * (D.atom label ⬝ᵥ probe) ^ 2 :=
    fun label _ => mul_nonneg (hdeficiency label).le (sq_nonneg _)
  have hzeroOutside : ∀ label ∈ ((({a, b, c} : Finset (Fin 6))ᶜ)),
      D.atom label ⬝ᵥ probe = 0 := by
    intro label hmem
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp houtside label hmem
    rcases mul_eq_zero.mp hterm with hzero | hzero
    · exact absurd hzero (ne_of_gt (hdeficiency label))
    · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hzero
  have hall : ∀ label : Fin 6, D.atom label ⬝ᵥ probe = 0 := by
    intro label
    by_cases hmem : label ∈ ((({a, b, c} : Finset (Fin 6))ᶜ))
    · exact hzeroOutside label hmem
    · rw [Finset.mem_compl, not_not, Finset.mem_insert, Finset.mem_insert,
        Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl
      · exact hreadA
      · exact hreadB
      · exact hreadC
  have hsum : ∑ label, D.weight label * (D.atom label ⬝ᵥ probe) ^ 2 = 0 :=
    Finset.sum_eq_zero fun label _ => by rw [hall label]; ring
  have hself : probe ⬝ᵥ probe = 0 := by
    rw [← parseval_weighted_sum_sq D probe, hsum]
  exact eq_zero_of_dotProduct_self_eq_zero hself

/-- **A BAD TRIANGLE WITH A DOMINATING OUTSIDE TRIPLE HAS A VANISHING ADJUGATE.**
This is the converse of `Gtz.badTriangle_of_adjugate_outsideGap_eq_zero`.

Four steps.  The three co-pair minors are zero
(`Gtz.coPairMinor_eq_zero_of_badTriangle_of_dominates_outsideTriple`).  Each of
the three bridges of Part 2 then reads as a sum of two nonnegative terms that
totals zero, because the gap determinant of a positive semidefinite matrix is
nonnegative and the adjugate of a positive semidefinite matrix is positive
semidefinite.  So the gap determinant is zero and the adjugate form vanishes at
each of the three inside atoms.  Every column of the adjugate is therefore a
probe of the kind that the previous theorem sends to zero. -/
theorem adjugate_outsideGap_eq_zero_of_badTriangle_of_dominates (D : WeightedDesign 6 3)
    {a b c : Fin 6} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hdom : Dominates D ((({a, b, c} : Finset (Fin 6))ᶜ)))
    (hone : coPairMinor D a b ≤ 0) (htwo : coPairMinor D a c ≤ 0)
    (hthree : coPairMinor D b c ≤ 0) :
    (subsetSum D ((({a, b, c} : Finset (Fin 6))ᶜ)) - 1).adjugate = 0 := by
  classical
  obtain ⟨hzeroAB, hzeroAC, hzeroBC⟩ :=
    coPairMinor_eq_zero_of_badTriangle_of_dominates_outsideTriple D hab hac hbc hdom
      hone htwo hthree
  have hpsd : (subsetSum D ((({a, b, c} : Finset (Fin 6))ᶜ)) - 1).PosSemidef := hdom
  have hadjPsd :
      (subsetSum D ((({a, b, c} : Finset (Fin 6))ᶜ)) - 1).adjugate.PosSemidef :=
    posSemidef_adjugate hpsd
  have hform : ∀ vec : Fin 3 → ℝ, 0 ≤ vec
      ⬝ᵥ ((subsetSum D ((({a, b, c} : Finset (Fin 6))ᶜ)) - 1).adjugate *ᵥ vec) := by
    intro vec
    have hnn := hadjPsd.dotProduct_mulVec_nonneg vec
    rwa [star_trivial] at hnn
  have hdetNonneg : 0 ≤ (subsetSum D ((({a, b, c} : Finset (Fin 6))ᶜ)) - 1).det :=
    hpsd.det_nonneg
  have hbridgeC := det_totalGap_mul_coPairMinor_eq_outsideGap D hab hac hbc
  have hbridgeB := det_totalGap_mul_coPairMinor_eq_outsideGap_mid D hab hac hbc
  have hbridgeA := det_totalGap_mul_coPairMinor_eq_outsideGap_last D hab hac hbc
  rw [hzeroAB, mul_zero] at hbridgeC
  rw [hzeroAC, mul_zero] at hbridgeB
  rw [hzeroBC, mul_zero] at hbridgeA
  have hdetZero : (subsetSum D ((({a, b, c} : Finset (Fin 6))ᶜ)) - 1).det = 0 := by
    linarith [hform (D.atom c), hbridgeC, hdetNonneg]
  have hreadA : D.atom a
      ⬝ᵥ ((subsetSum D ((({a, b, c} : Finset (Fin 6))ᶜ)) - 1).adjugate *ᵥ D.atom a) = 0 := by
    linarith [hbridgeA, hdetZero]
  have hreadB : D.atom b
      ⬝ᵥ ((subsetSum D ((({a, b, c} : Finset (Fin 6))ᶜ)) - 1).adjugate *ᵥ D.atom b) = 0 := by
    linarith [hbridgeB, hdetZero]
  have hreadC : D.atom c
      ⬝ᵥ ((subsetSum D ((({a, b, c} : Finset (Fin 6))ᶜ)) - 1).adjugate *ᵥ D.atom c) = 0 := by
    linarith [hbridgeC, hdetZero]
  have hkerA : (subsetSum D ((({a, b, c} : Finset (Fin 6))ᶜ)) - 1).adjugate *ᵥ D.atom a = 0 :=
    mulVec_eq_zero_of_posSemidef_of_dotProduct_zero hadjPsd hreadA
  have hkerB : (subsetSum D ((({a, b, c} : Finset (Fin 6))ᶜ)) - 1).adjugate *ᵥ D.atom b = 0 :=
    mulVec_eq_zero_of_posSemidef_of_dotProduct_zero hadjPsd hreadB
  have hkerC : (subsetSum D ((({a, b, c} : Finset (Fin 6))ᶜ)) - 1).adjugate *ᵥ D.atom c = 0 :=
    mulVec_eq_zero_of_posSemidef_of_dotProduct_zero hadjPsd hreadC
  have hsymm : ((subsetSum D ((({a, b, c} : Finset (Fin 6))ᶜ)) - 1).adjugate)ᵀ
      = (subsetSum D ((({a, b, c} : Finset (Fin 6))ᶜ)) - 1).adjugate :=
    Matrix.isHermitian_iff_isSymm.mp hadjPsd.isHermitian
  have hcolumn : ∀ vec : Fin 3 → ℝ,
      (subsetSum D ((({a, b, c} : Finset (Fin 6))ᶜ)) - 1).adjugate *ᵥ vec = 0 := by
    intro vec
    refine eq_zero_of_outsideGap_mulVec_eq_zero_of_inside_orthogonal D
      (a := a) (b := b) (c := c) ?_ ?_ ?_ ?_
    · rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, hdetZero, zero_smul, Matrix.zero_mulVec]
    · rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm, hkerA, zero_dotProduct]
    · rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm, hkerB, zero_dotProduct]
    · rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm, hkerC, zero_dotProduct]
  ext rowIndex colIndex
  have hsingle := congrFun (hcolumn (Pi.single colIndex 1)) rowIndex
  simpa using hsingle

/-- **THE ADJUGATE CRITERION IS AN EQUIVALENCE ON A DOMINATING OUTSIDE TRIPLE.**
Under one hypothesis — the outside triple dominates — the second horn of
`Gtz.forall_coTripleMinor_nonpos_or_badTriangle` is exactly a vanishing adjugate.

The backward arrow is `Gtz.badTriangle_of_adjugate_outsideGap_eq_zero` and needs
no hypothesis.  The forward arrow needs the domination. -/
theorem badTriangle_iff_adjugate_outsideGap_eq_zero (D : WeightedDesign 6 3)
    {a b c : Fin 6} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hdom : Dominates D ((({a, b, c} : Finset (Fin 6))ᶜ))) :
    (coPairMinor D a b ≤ 0 ∧ coPairMinor D a c ≤ 0 ∧ coPairMinor D b c ≤ 0)
      ↔ (subsetSum D ((({a, b, c} : Finset (Fin 6))ᶜ)) - 1).adjugate = 0 := by
  constructor
  · rintro ⟨hone, htwo, hthree⟩
    exact adjugate_outsideGap_eq_zero_of_badTriangle_of_dominates D hab hac hbc hdom
      hone htwo hthree
  · intro hadj
    obtain ⟨hone, htwo, hthree⟩ :=
      badTriangle_of_adjugate_outsideGap_eq_zero D hab hac hbc hadj
    exact ⟨le_of_eq hone, le_of_eq htwo, le_of_eq hthree⟩

/-! ## Part 10 — the corner, in the normal form of the corpus -/

/-- **A VANISHING ADJUGATE IS A VANISHING TWO-BY-TWO MINOR.**  At size three the
nine entries of the adjugate are the nine two-by-two minors, up to sign.  A minor
whose two rows agree, or whose two columns agree, is zero for free.

No positive semidefiniteness and no symmetry. -/
theorem minorVanishes_of_adjugate_eq_zero {form : Matrix (Fin 3) (Fin 3) ℝ}
    (hadj : form.adjugate = 0) : MinorVanishes form := by
  have hentry : ∀ rowIndex colIndex : Fin 3, form.adjugate rowIndex colIndex = 0 := by
    intro rowIndex colIndex
    rw [hadj]
    simp
  have entryZeroZero := hentry 0 0
  have entryZeroOne := hentry 0 1
  have entryZeroTwo := hentry 0 2
  have entryOneZero := hentry 1 0
  have entryOneOne := hentry 1 1
  have entryOneTwo := hentry 1 2
  have entryTwoZero := hentry 2 0
  have entryTwoOne := hentry 2 1
  have entryTwoTwo := hentry 2 2
  simp [Matrix.adjugate_fin_three] at entryZeroZero entryZeroOne entryZeroTwo entryOneZero entryOneOne entryOneTwo entryTwoZero entryTwoOne entryTwoTwo
  intro rowOne rowTwo colOne colTwo
  fin_cases rowOne <;> fin_cases rowTwo <;> fin_cases colOne <;> fin_cases colTwo <;>
    (try simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]) <;>
    linarith [entryZeroZero, entryZeroOne, entryZeroTwo, entryOneZero, entryOneOne,
      entryOneTwo, entryTwoZero, entryTwoOne, entryTwoTwo]

/-- **A BAD TRIANGLE WITH A DOMINATING OUTSIDE TRIPLE IS EXACTLY A CORNER.**  The
outside triple's gap is a nonnegative multiple of an atom matrix, which is the
corner normal form that `Gtz.adjugate_outsideGap_eq_zero_of_corner` reads in the
other direction.

So the second horn of `Gtz.forall_coTripleMinor_nonpos_or_badTriangle`, on a
dominating outside triple, carries no configuration that a corner does not. -/
theorem exists_rankOne_outsideGap_of_badTriangle_of_dominates (D : WeightedDesign 6 3)
    {a b c : Fin 6} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hdom : Dominates D ((({a, b, c} : Finset (Fin 6))ᶜ)))
    (hone : coPairMinor D a b ≤ 0) (htwo : coPairMinor D a c ≤ 0)
    (hthree : coPairMinor D b c ≤ 0) :
    ∃ (axis : Fin 3 → ℝ) (scale : ℝ), 0 ≤ scale
      ∧ subsetSum D ((({a, b, c} : Finset (Fin 6))ᶜ)) - 1 = scale • atomMatrix axis := by
  have hadj := adjugate_outsideGap_eq_zero_of_badTriangle_of_dominates D hab hac hbc hdom
    hone htwo hthree
  exact exists_rankOne_of_posSemidef_of_minorVanishes hdom (minorVanishes_of_adjugate_eq_zero hadj)

/-- **THE FULL EQUIVALENCE ON A DOMINATING OUTSIDE TRIPLE.**  Three conditions
agree: the triangle is bad, the outside gap has a vanishing adjugate, and the
outside gap is a corner. -/
theorem badTriangle_iff_exists_rankOne_outsideGap (D : WeightedDesign 6 3)
    {a b c : Fin 6} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hdom : Dominates D ((({a, b, c} : Finset (Fin 6))ᶜ))) :
    (coPairMinor D a b ≤ 0 ∧ coPairMinor D a c ≤ 0 ∧ coPairMinor D b c ≤ 0)
      ↔ ∃ (axis : Fin 3 → ℝ) (scale : ℝ), 0 ≤ scale
          ∧ subsetSum D ((({a, b, c} : Finset (Fin 6))ᶜ)) - 1 = scale • atomMatrix axis := by
  constructor
  · rintro ⟨hone, htwo, hthree⟩
    exact exists_rankOne_outsideGap_of_badTriangle_of_dominates D hab hac hbc hdom
      hone htwo hthree
  · rintro ⟨axis, scale, _, hshape⟩
    obtain ⟨hone, htwo, hthree⟩ := badTriangle_of_adjugate_outsideGap_eq_zero D hab hac hbc
      (adjugate_outsideGap_eq_zero_of_corner D hshape)
    exact ⟨le_of_eq hone, le_of_eq htwo, le_of_eq hthree⟩

/-! ## Part 11 — the parity, and the one place the field enters

Every law of Parts 1 thru 10 transfers to the Hermitian forms word for word.  The
parity law of Part 7 is the exception, and this part says why and spends it.

Over the reals the triangle product `p_ab p_ac p_bc` is a SIGN, and that sign is a
gauge invariant: `Gtz.triangleProduct_smul` rescales the three vectors by
arbitrary scalars and multiplies the product by the SQUARE of their product, so
negating any atom leaves the sign fixed.  The family of triples of negative sign
is therefore a two-graph on the six labels.  Over the complex numbers the same
invariant is a phase, and the parity law bounds only its cosine.

`Gtz.exists_nonneg_triangleProduct_of_card_ge` reads that gauge invariant: any
`dim + 2` real vectors carry a triple of nonnegative product.  In `R^3` that is
five atoms, and a `(6,3)` design has six.  The complex threshold is `2 dim + 2`,
which is eight, so six atoms do not reach it.  This part is the field door of the
lane.
-/

/-- **THE CO-PAIRING IS A PLAIN DOT PRODUCT OF WHITENED ATOMS.**  The total gap is
positive definite, so one congruence turns its inverse into an identity, and the
co-pairing of two labels becomes the dot product of the two whitened atoms.

This is what lets the sign-forcing family of `Gtz/LinAlg/SignForcing.lean`, which
reads the plain dot product, act on the co-reading metric. -/
theorem exists_whitener_dotProduct_eq_coPairing {m k : ℕ} (D : WeightedDesign m k)
    (hm : 2 ≤ m) :
    ∃ whitener : Matrix (Fin k) (Fin k) ℝ, ∀ leftLabel rightLabel : Fin m,
      (whitener *ᵥ D.atom leftLabel) ⬝ᵥ (whitener *ᵥ D.atom rightLabel)
        = coPairing D leftLabel rightLabel := by
  obtain ⟨congruence, hunit, hspec⟩ := exists_congruence_to_one (posDef_totalGap D hm)
  have hinv : congruence * congruenceᵀ = (totalGap D)⁻¹ :=
    mul_transpose_congruence_to_one hunit hspec
  have hsymm : ((totalGap D)⁻¹)ᵀ = (totalGap D)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, totalGap_transpose]
  refine ⟨congruenceᵀ, fun leftLabel rightLabel => ?_⟩
  calc (congruenceᵀ *ᵥ D.atom leftLabel) ⬝ᵥ (congruenceᵀ *ᵥ D.atom rightLabel)
      = ((congruenceᵀ)ᵀ *ᵥ (congruenceᵀ *ᵥ D.atom leftLabel)) ⬝ᵥ D.atom rightLabel :=
        (dotProduct_mulVec_transpose congruenceᵀ (congruenceᵀ *ᵥ D.atom leftLabel)
          (D.atom rightLabel)).symm
    _ = ((congruence * congruenceᵀ) *ᵥ D.atom leftLabel) ⬝ᵥ D.atom rightLabel := by
        rw [Matrix.transpose_transpose, Matrix.mulVec_mulVec]
    _ = (((totalGap D)⁻¹)ᵀ *ᵥ D.atom leftLabel) ⬝ᵥ D.atom rightLabel := by
        rw [hinv, hsymm]
    _ = D.atom leftLabel ⬝ᵥ ((totalGap D)⁻¹ *ᵥ D.atom rightLabel) :=
        dotProduct_mulVec_transpose _ _ _
    _ = coPairing D leftLabel rightLabel := rfl

/-- **SIGN FORCING IN THE CO-READING METRIC.**  A design with at least `k + 2`
atoms carries three labels whose co-pairing product is nonnegative.

The bound is the real one.  Over the complex numbers the same theorem needs
`2 k + 2` atoms, so at `k = 3` this law fires at six atoms and its complex
analogue does not. -/
theorem exists_nonneg_coPairing_product {m k : ℕ} (D : WeightedDesign m k) (hm : 2 ≤ m)
    (hsize : k + 2 ≤ m) (hthree : 3 ≤ m) :
    ∃ a b c : Fin m, a ≠ b ∧ a ≠ c ∧ b ≠ c
      ∧ 0 ≤ coPairing D a b * coPairing D a c * coPairing D b c := by
  obtain ⟨whitener, hwhiten⟩ := exists_whitener_dotProduct_eq_coPairing D hm
  obtain ⟨a, b, c, hab, hac, hbc, hprod⟩ :=
    exists_nonneg_triangleProduct_of_card_ge (fun label => whitener *ᵥ D.atom label)
      (by simpa using hsize) (by simpa using hthree)
  refine ⟨a, b, c, hab, hac, hbc, ?_⟩
  simpa only [triangleProduct, hwhiten] using hprod

/-- **A `(6,3)` DESIGN HAS A TRIPLE THAT IS NOT A BAD TRIANGLE OF POSITIVE
CO-TRIPLE MINOR.**  Sign forcing gives a triple of nonnegative co-pairing
product, and the parity law of Part 7 says every bad triangle of positive
co-triple minor has a strictly negative one.

The hypothesis on the co-readings is landed at a primitive `(6,3)` boundary
system as `Gtz.totalGapReading_lt_one_of_isPrimitiveDesign_of_isTie_sixThree`.

This statement does not survive complexification.  Six atoms are two short of the
complex sign-forcing threshold of eight
(`Gtz.exists_pos_realTriangleProduct_of_complex_card_ge`). -/
theorem exists_not_badTriangle_of_coReading_lt_one (D : WeightedDesign 6 3)
    (hread : ∀ label : Fin 6, totalGapReading D label < 1) :
    ∃ a b c : Fin 6, a ≠ b ∧ a ≠ c ∧ b ≠ c
      ∧ ¬ (coPairMinor D a b ≤ 0 ∧ coPairMinor D a c ≤ 0 ∧ coPairMinor D b c ≤ 0
            ∧ 0 < coTripleMinor D a b c) := by
  obtain ⟨a, b, c, hab, hac, hbc, hprod⟩ :=
    exists_nonneg_coPairing_product D (by norm_num) (by norm_num) (by norm_num)
  refine ⟨a, b, c, hab, hac, hbc, ?_⟩
  rintro ⟨hone, htwo, hthree, hpos⟩
  have hneg := coPairing_prod_neg_of_badTriangle_of_coTripleMinor_pos D
    (hread a) (hread b) (hread c) hone htwo hthree hpos
  linarith

end Gtz
