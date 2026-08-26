/-
Copyright (c) 2026 Grigory Evko. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
# Every corner is a degenerate triangle on its outside labels

At size six a corner `C` has three outside labels.  This module shows that the
three co-pair minors of those labels are exactly zero, unconditionally.

## The argument

Take two outside labels `d` and `e`.  The complementary four-set is `C` together
with the third outside label `f`, so its gap is

  `subsetSum D {d, e}ᶜ - 1 = lam • atomMatrix u + atomMatrix (D.atom f)` ,

a sum of two rank-one forms.  Two rank-one forms never fill three dimensions, so
that determinant vanishes (`Gtz.det_atomPair_eq_zero`).  The determinant bridge
`Gtz.det_totalGap_mul_coPairMinor` reads the same determinant as the total gap
determinant times the co-pair minor, and the total gap is positive definite at
every design of two atoms or more (`Gtz.posDef_totalGap`).  A positive factor
times the minor is zero, so the minor is zero.

## Why this matters

`Gtz.forall_coTripleMinor_nonpos_or_badTriangle` says that a primitive boundary
system either has all its co-triple minors nonpositive, or carries three labels
whose three co-pair minors are all nonpositive — a bad triangle.  This module
shows that a corner always carries such a triangle, on its own outside labels,
and with the three minors exactly zero rather than merely nonpositive.

A proof that no boundary system carries a bad triangle would therefore kill the
corner stratum and at the same time collapse the dichotomy to its first horn.
This module is what makes that consolidation statable.  It is not a shortcut: a
measurement records that bad triangles occupy approximately 58 percent of generic
all-heavy configurations without proportional pairs, so the boundary hypothesis
would carry the whole content of such a proof.

## What the argument does not use

No tie, no primitivity, no weight, no unit axis, no sign on the gap scale, and no
positivity of the corner gap.  Only the rank-one shape of the corner gap and the
cardinality bookkeeping.
-/
import Gtz.Wave.ComplementGapChain

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix Finset

/-! ## 1. The complement of two outside labels -/

/-- **THE FOUR-SET OF A CORNER AND ONE OUTSIDE LABEL.**  At size six the
complement of two outside labels is the corner together with the third outside
label.  This is the whole cardinality bookkeeping of the module, isolated. -/
theorem exists_compl_pair_eq_insert_of_card_three {C : Finset (Fin 6)}
    (hcard : C.card = 3) {d e : Fin 6} (hd : d ∉ C) (he : e ∉ C) (hde : d ≠ e) :
    ∃ f : Fin 6, f ∉ C ∧ (({d, e} : Finset (Fin 6))ᶜ) = insert f C := by
  classical
  have hsub : C ⊆ (({d, e} : Finset (Fin 6))ᶜ) := by
    intro w hw
    simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl)
    · exact hd hw
    · exact he hw
  have hpair : ({d, e} : Finset (Fin 6)).card = 2 := Finset.card_pair hde
  have hcompl : (({d, e} : Finset (Fin 6))ᶜ).card = 4 := by
    rw [Finset.card_compl, hpair]
    simp
  have hdiff : ((({d, e} : Finset (Fin 6))ᶜ) \ C).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, hcompl, hcard]
  obtain ⟨f, hfset⟩ := Finset.card_eq_one.mp hdiff
  have hfmem : f ∈ (({d, e} : Finset (Fin 6))ᶜ) \ C := by
    rw [hfset]; exact Finset.mem_singleton_self f
  have hfnot : f ∉ C := (Finset.mem_sdiff.mp hfmem).2
  refine ⟨f, hfnot, ?_⟩
  have hins : insert f C ⊆ (({d, e} : Finset (Fin 6))ᶜ) := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hwC
    · exact (Finset.mem_sdiff.mp hfmem).1
    · exact hsub hwC
  have hinscard : (insert f C).card = 4 := by
    rw [Finset.card_insert_of_notMem hfnot, hcard]
  exact (Finset.eq_of_subset_of_card_le hins (by rw [hcompl, hinscard])).symm

/-! ## 2. The four-set gap of a corner is singular -/

/-- **THE COMPLEMENTARY FOUR-SET OF A CORNER IS SINGULAR.**  Adding one atom to a
corner gap gives a sum of two rank-one forms, which never fills three
dimensions. -/
theorem det_gap_compl_pair_eq_zero_of_corner (D : WeightedDesign 6 3)
    {C : Finset (Fin 6)} (hcard : C.card = 3) {lam : ℝ} {u : Fin 3 → ℝ}
    (hgap : subsetSum D C - 1 = lam • atomMatrix u)
    {d e : Fin 6} (hd : d ∉ C) (he : e ∉ C) (hde : d ≠ e) :
    (subsetSum D (({d, e} : Finset (Fin 6))ᶜ) - 1).det = 0 := by
  obtain ⟨f, hfnot, hset⟩ := exists_compl_pair_eq_insert_of_card_three hcard hd he hde
  rw [hset, subsetSum_insert_sub_one D hfnot, hgap]
  exact det_atomPair_eq_zero lam u (D.atom f)

/-! ## 3. The outside co-pair minors vanish -/

/-- **EVERY CORNER KILLS THE CO-PAIR MINOR OF EVERY OUTSIDE PAIR.**  The
determinant bridge carries the singular four-set back to the minor, and the total
gap determinant is a positive factor that can be divided out.  No tie, no
primitivity, no weight, no unit axis, no sign on the gap scale. -/
theorem corner_outside_coPairMinor_eq_zero (D : WeightedDesign 6 3)
    {C : Finset (Fin 6)} (hcard : C.card = 3) {lam : ℝ} {u : Fin 3 → ℝ}
    (hgap : subsetSum D C - 1 = lam • atomMatrix u)
    {d e : Fin 6} (hd : d ∉ C) (he : e ∉ C) (hde : d ≠ e) :
    coPairMinor D d e = 0 := by
  have hbridge := det_totalGap_mul_coPairMinor D (by norm_num) hde
  rw [det_gap_compl_pair_eq_zero_of_corner D hcard hgap hd he hde] at hbridge
  have hpos : 0 < (totalGap D).det := (posDef_totalGap D (by norm_num)).det_pos
  rcases mul_eq_zero.mp hbridge with hzero | hzero
  · exact absurd hzero (ne_of_gt hpos)
  · exact hzero

/-! ## 4. The bad triangle -/

/-- **THE THREE OUTSIDE LABELS OF A CORNER.**  At size six the complement of a
corner has exactly three labels. -/
theorem exists_outside_triple_of_card_three {C : Finset (Fin 6)} (hcard : C.card = 3) :
    ∃ d e f : Fin 6, d ≠ e ∧ d ≠ f ∧ e ≠ f
      ∧ d ∉ C ∧ e ∉ C ∧ f ∉ C := by
  classical
  have hcompl : (Cᶜ).card = 3 := by
    rw [Finset.card_compl, hcard]
    simp
  obtain ⟨d, e, f, hde, hdf, hef, hset⟩ := Finset.card_eq_three.mp hcompl
  have hmem : ∀ w : Fin 6, w ∈ ({d, e, f} : Finset (Fin 6)) → w ∉ C := by
    intro w hw
    rw [← hset] at hw
    exact Finset.mem_compl.mp hw
  exact ⟨d, e, f, hde, hdf, hef,
    hmem d (by simp), hmem e (by simp), hmem f (by simp)⟩

/-- **EVERY CORNER IS A DEGENERATE TRIANGLE.**  The three outside labels of a
corner carry three vanishing co-pair minors.  This is the second horn of
`Gtz.forall_coTripleMinor_nonpos_or_badTriangle`, exhibited outright and with
equality in place of the inequality. -/
theorem corner_exists_outside_badTriangle (D : WeightedDesign 6 3)
    {C : Finset (Fin 6)} (hcard : C.card = 3) {lam : ℝ} {u : Fin 3 → ℝ}
    (hgap : subsetSum D C - 1 = lam • atomMatrix u) :
    ∃ d e f : Fin 6, d ≠ e ∧ d ≠ f ∧ e ≠ f
      ∧ coPairMinor D d e = 0 ∧ coPairMinor D d f = 0 ∧ coPairMinor D e f = 0 := by
  obtain ⟨d, e, f, hde, hdf, hef, hdC, heC, hfC⟩ := exists_outside_triple_of_card_three hcard
  exact ⟨d, e, f, hde, hdf, hef,
    corner_outside_coPairMinor_eq_zero D hcard hgap hdC heC hde,
    corner_outside_coPairMinor_eq_zero D hcard hgap hdC hfC hdf,
    corner_outside_coPairMinor_eq_zero D hcard hgap heC hfC hef⟩

/-- **THE CORNER SITS ON THE SECOND HORN.**  The bad triangle in the shape the
dichotomy `Gtz.forall_coTripleMinor_nonpos_or_badTriangle` states it.  A refutation
of the second horn at a boundary system therefore refutes the corner stratum, and
at the same time collapses that dichotomy to its first horn. -/
theorem corner_badTriangle_nonpos (D : WeightedDesign 6 3)
    {C : Finset (Fin 6)} (hcard : C.card = 3) {lam : ℝ} {u : Fin 3 → ℝ}
    (hgap : subsetSum D C - 1 = lam • atomMatrix u) :
    ∃ a b c : Fin 6, a ≠ b ∧ a ≠ c ∧ b ≠ c
      ∧ coPairMinor D a b ≤ 0 ∧ coPairMinor D a c ≤ 0 ∧ coPairMinor D b c ≤ 0 := by
  obtain ⟨d, e, f, hde, hdf, hef, h1, h2, h3⟩ :=
    corner_exists_outside_badTriangle D hcard hgap
  exact ⟨d, e, f, hde, hdf, hef, le_of_eq h1, le_of_eq h2, le_of_eq h3⟩

end Gtz
