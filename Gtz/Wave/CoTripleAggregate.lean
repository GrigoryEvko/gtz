/-
Copyright (c) 2026 Grigory Evko. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Gtz.Wave.CardinalityLadder
import Gtz.Wave.GapDeterminantWindow
import Gtz.Quantitative.CauchyBinetLayerSum

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

/-!
# The twenty co-triple minors, and the window they cut on the inverse trace

`Gtz.coTripleMinor` decides the complementary four-set, and the ladder of
`Gtz/Wave/CardinalityLadder.lean` reads a tie through the sign of its twenty
values.  This module adds the aggregate law and the clause the aggregate cuts.

THE REDUCTION.  A co-triple block is `1 - R G⁻¹ Rᵀ` with `R` the three atom
rows of the triple.  One commutation of the determinant turns it into
`1 - G⁻¹ RᵀR`, and `RᵀR` is the moment of the triple, so the whole block
determinant is the gap determinant of the COMPLEMENTARY triple divided by
`det G`.  The twenty co-triple minors are therefore the twenty gap
determinants, and those already have a landed aggregate in
`Gtz.sum_det_subsetSum_sub_one_sixThree_eq`.  No eigenvalue and no spectral
theorem enters.

THE CLAUSE.  The ladder gives a dichotomy at a primitive tie: either every
co-triple minor is at most zero, or three labels carry three nonpositive
co-pair minors.  On the first horn the aggregate is at most zero, and the
aggregate law then forces the inverse trace above a cubic threshold.  With the
landed `Gtz.trace_totalGap_inv_lt_one_of_isPrimitiveDesign_of_isTie` that is a
two-sided window on `trace G⁻¹`.
-/

namespace Gtz

open Matrix Finset

/-! ## Part 1 — the second layer of a rank-three form -/

/-- The second minor sum is blind to a sign change, because each of its terms is
a product of two entries. -/
theorem secondMinorSum_neg (M : Matrix (Fin 3) (Fin 3) ℝ) :
    secondMinorSum (-M) = secondMinorSum M := by
  simp only [secondMinorSum, Matrix.neg_apply]
  ring

/-- The second minor sum of a form shifted by the identity. -/
theorem secondMinorSum_one_add (M : Matrix (Fin 3) (Fin 3) ℝ) :
    secondMinorSum ((1 : Matrix (Fin 3) (Fin 3) ℝ) + M)
      = 3 + 2 * Matrix.trace M + secondMinorSum M := by
  norm_num +decide [secondMinorSum, Matrix.add_apply, Matrix.one_apply, Matrix.trace,
    Matrix.diag, Fin.sum_univ_three]
  ring

/-- **THE SECOND LAYER IS THE SECOND MINOR SUM.**  At rank three the level-two
principal minor total of `Gtz/Quantitative/CauchyBinetLayerSum.lean` agrees with
the explicit `Gtz.secondMinorSum` of `Gtz/Wave/TripleVolumeRowLaw.lean`. -/
theorem principalMinorTotal_two_eq_secondMinorSum (M : Matrix (Fin 3) (Fin 3) ℝ) :
    principalMinorTotal M 2 = secondMinorSum M := by
  have hcard : Fintype.card (Fin 3) = 3 := Fintype.card_fin 3
  have htop : principalMinorTotal M 3 = M.det := by
    have h := principalMinorTotal_card M
    rwa [hcard] at h
  have hsigned := det_sub_one_eq_sum_signed_principalMinorTotal M
  rw [hcard, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, principalMinorTotal_zero, principalMinorTotal_one, htop] at hsigned
  have hrewrite : M - (1 : Matrix (Fin 3) (Fin 3) ℝ)
      = -((1 : Matrix (Fin 3) (Fin 3) ℝ) + (-M)) := by
    abel
  have halt : (M - (1 : Matrix (Fin 3) (Fin 3) ℝ)).det
      = -(((1 : Matrix (Fin 3) (Fin 3) ℝ) + (-M)).det) := by
    rw [hrewrite, Matrix.det_neg, hcard]
    norm_num
  rw [det_one_add_eq (-M), Matrix.trace_neg, secondMinorSum_neg, Matrix.det_neg, hcard] at halt
  norm_num at hsigned halt
  linarith

/-! ## Part 2 — the per-triple law -/

/-- **THE CO-TRIPLE MINOR IS THE COMPLEMENTARY GAP DETERMINANT.**  One
commutation of the determinant turns the co-reading block into the moment of the
triple, and the total gap less that moment is the gap of the complement.

No eigenvalue enters, and the identity holds at every design of the cell. -/
theorem det_totalGap_mul_coTripleMinor (D : WeightedDesign 6 3) {a b c : Fin 6}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (totalGap D).det * coTripleMinor D a b c
      = (subsetSum D (({a, b, c} : Finset (Fin 6))ᶜ) - 1).det := by
  classical
  have hm : (2 : ℕ) ≤ 6 := by norm_num
  have hpd := posDef_totalGap D hm
  have hunit : IsUnit (totalGap D).det := hpd.det_pos.ne'.isUnit
  have hinj := triplePick_injective hab hac hbc
  have hrows := transpose_mul_selectedAtomRows D (triplePick a b c) hinj
  have hcompl : Finset.image (triplePick a b c) Finset.univ
      = ((({a, b, c} : Finset (Fin 6))ᶜ)ᶜ) := by
    rw [compl_compl]; exact image_triplePick
  have hgap := gap_eq_totalGap_sub_rows D hinj (({a, b, c} : Finset (Fin 6))ᶜ) hcompl
  have hcomm : ((1 : Matrix (Fin 3) (Fin 3) ℝ)
        - selectedAtomRows D (triplePick a b c) * (totalGap D)⁻¹
            * (selectedAtomRows D (triplePick a b c))ᵀ).det
      = ((1 : Matrix (Fin 3) (Fin 3) ℝ)
        - (totalGap D)⁻¹ * ((selectedAtomRows D (triplePick a b c))ᵀ
            * selectedAtomRows D (triplePick a b c))).det := by
    have hleft : (1 : Matrix (Fin 3) (Fin 3) ℝ)
        - selectedAtomRows D (triplePick a b c) * (totalGap D)⁻¹
            * (selectedAtomRows D (triplePick a b c))ᵀ
        = 1 + (-(selectedAtomRows D (triplePick a b c)))
            * ((totalGap D)⁻¹ * (selectedAtomRows D (triplePick a b c))ᵀ) := by
      rw [Matrix.neg_mul, ← Matrix.mul_assoc]
      abel
    have hright : (1 : Matrix (Fin 3) (Fin 3) ℝ)
        + ((totalGap D)⁻¹ * (selectedAtomRows D (triplePick a b c))ᵀ)
            * (-(selectedAtomRows D (triplePick a b c)))
        = 1 - (totalGap D)⁻¹ * ((selectedAtomRows D (triplePick a b c))ᵀ
            * selectedAtomRows D (triplePick a b c)) := by
      rw [Matrix.mul_neg, Matrix.mul_assoc]
      abel
    rw [hleft, Matrix.det_one_add_mul_comm, hright]
  have hfactor : (1 : Matrix (Fin 3) (Fin 3) ℝ)
      - (totalGap D)⁻¹ * ((selectedAtomRows D (triplePick a b c))ᵀ
          * selectedAtomRows D (triplePick a b c))
      = (totalGap D)⁻¹ * (totalGap D
          - (selectedAtomRows D (triplePick a b c))ᵀ
            * selectedAtomRows D (triplePick a b c)) := by
    rw [Matrix.mul_sub, Matrix.nonsing_inv_mul _ hunit]
  have hprod : (totalGap D).det * ((totalGap D)⁻¹).det = 1 := by
    rw [← Matrix.det_mul, Matrix.mul_nonsing_inv _ hunit, Matrix.det_one]
  rw [coTripleMinor_eq_det, coTripleBlock, coReadingMatrix, hcomm, hfactor, Matrix.det_mul,
    ← hgap, ← mul_assoc, hprod, one_mul]

/-! ## Part 3 — the aggregate -/

/-- **THE TWENTY GAP DETERMINANTS, READ THROUGH THE TOTAL GAP.**  This is
`Gtz.sum_det_subsetSum_sub_one_sixThree_eq` with the moment traded for the gap.
Every coefficient is an integer and the right side carries no inverse. -/
theorem sum_det_gap_triple_totalGap (D : WeightedDesign 6 3) :
    ∑ selected ∈ (Finset.univ : Finset (Fin 6)).powersetCard 3,
        (subsetSum D selected - 1).det
      = (totalGap D).det - 3 * secondMinorSum (totalGap D)
        + 3 * Matrix.trace (totalGap D) - 1 := by
  have hN : subsetSum D Finset.univ = (1 : Matrix (Fin 3) (Fin 3) ℝ) + totalGap D := by
    rw [totalGap]; abel
  have htr : Matrix.trace ((1 : Matrix (Fin 3) (Fin 3) ℝ) + totalGap D)
      = 3 + Matrix.trace (totalGap D) := by
    rw [Matrix.trace_add, Matrix.trace_one]
    norm_num
  rw [sum_det_subsetSum_sub_one_sixThree_eq D, hN, principalMinorTotal_two_eq_secondMinorSum,
    det_one_add_eq, secondMinorSum_one_add, htr]
  ring

/-! ## Part 4 — the dichotomy -/

/-- **A POSITIVE CO-TRIPLE MINOR MAKES ITS TRIPLE A BAD TRIANGLE.**  The ladder
holds at each of the three orderings, and the co-triple minor is symmetric, so
the three co-pair minors inside the triple are all at most zero. -/
theorem coPairMinor_nonpos_triple_of_coTripleMinor_pos (D : WeightedDesign 6 3)
    (hprimitive : IsPrimitiveDesign D) (htie : IsTie D)
    {a b c : Fin 6} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hpos : 0 < coTripleMinor D a b c) :
    coPairMinor D a b ≤ 0 ∧ coPairMinor D a c ≤ 0 ∧ coPairMinor D b c ≤ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rcases ladder_of_isPrimitiveDesign_of_isTie D hprimitive htie hab hac hbc with hpair | hminor
    · exact hpair
    · exact absurd hminor (not_le.mpr hpos)
  · rcases ladder_of_isPrimitiveDesign_of_isTie D hprimitive htie hac hab hbc.symm with
      hpair | hminor
    · exact hpair
    · rw [coTripleMinor_swap_right] at hminor
      exact absurd hminor (not_le.mpr hpos)
  · rcases ladder_of_isPrimitiveDesign_of_isTie D hprimitive htie hbc hab.symm hac.symm with
      hpair | hminor
    · exact hpair
    · rw [coTripleMinor_swap_right, coTripleMinor_swap_left] at hminor
      exact absurd hminor (not_le.mpr hpos)

/-- **THE DICHOTOMY AT A PRIMITIVE TIE.**  Either every co-triple minor is at
most zero, or three labels carry three nonpositive co-pair minors.

The second horn is a triangle in the graph of nonpositive co-pair minors.  At
the split diamond the two nonpositive pairs are disjoint, so that design sits on
the first horn, where the hypothesis that all fifteen co-pair minors are
strictly positive fails. -/
theorem forall_coTripleMinor_nonpos_or_badTriangle (D : WeightedDesign 6 3)
    (hprimitive : IsPrimitiveDesign D) (htie : IsTie D) :
    (∀ a b c : Fin 6, a ≠ b → a ≠ c → b ≠ c → coTripleMinor D a b c ≤ 0)
      ∨ (∃ a b c : Fin 6, a ≠ b ∧ a ≠ c ∧ b ≠ c
          ∧ coPairMinor D a b ≤ 0 ∧ coPairMinor D a c ≤ 0 ∧ coPairMinor D b c ≤ 0) := by
  classical
  by_cases hall : ∀ a b c : Fin 6, a ≠ b → a ≠ c → b ≠ c → coTripleMinor D a b c ≤ 0
  · exact Or.inl hall
  · refine Or.inr ?_
    push Not at hall
    obtain ⟨a, b, c, hab, hac, hbc, hpos⟩ := hall
    obtain ⟨hone, htwo, hthree⟩ :=
      coPairMinor_nonpos_triple_of_coTripleMinor_pos D hprimitive htie hab hac hbc hpos
    exact ⟨a, b, c, hab, hac, hbc, hone, htwo, hthree⟩

/-! ## Part 5 — the window -/

/-- On the first horn every gap determinant of a triple is at most zero. -/
theorem det_gap_triple_nonpos_of_forall_coTripleMinor_nonpos (D : WeightedDesign 6 3)
    (hnonpos : ∀ a b c : Fin 6, a ≠ b → a ≠ c → b ≠ c → coTripleMinor D a b c ≤ 0)
    (selected : Finset (Fin 6)) (hcard : selected.card = 3) :
    (subsetSum D selected - 1).det ≤ 0 := by
  classical
  have hm : (2 : ℕ) ≤ 6 := by norm_num
  have hdetpos : 0 < (totalGap D).det := (posDef_totalGap D hm).det_pos
  have hcompl : (selectedᶜ : Finset (Fin 6)).card = 3 := by
    rw [Finset.card_compl, hcard]
    norm_num
  obtain ⟨a, b, c, hab, hac, hbc, hset⟩ := Finset.card_eq_three.mp hcompl
  have hback : selected = (({a, b, c} : Finset (Fin 6))ᶜ) := by
    rw [← hset, compl_compl]
  rw [hback, ← det_totalGap_mul_coTripleMinor D hab hac hbc]
  exact mul_nonpos_of_nonneg_of_nonpos hdetpos.le (hnonpos a b c hab hac hbc)

/-- **THE INVERSE TRACE IS BOUNDED BELOW BY A CUBIC.**  On the first horn of the
dichotomy the aggregate is at most zero.  The aggregate law, the inverse-trace
reading of the second minor sum, and the arithmetic-geometric mean at the
inverse gap then give the threshold.

Paired with `Gtz.trace_totalGap_inv_lt_one_of_isPrimitiveDesign_of_isTie` this is
a two-sided window on the inverse trace at a primitive tie. -/
theorem twentySeven_le_trace_totalGap_inv_cubic_of_forall_coTripleMinor_nonpos
    (D : WeightedDesign 6 3)
    (hnonpos : ∀ a b c : Fin 6, a ≠ b → a ≠ c → b ≠ c → coTripleMinor D a b c ≤ 0) :
    27 ≤ 81 * Matrix.trace (totalGap D)⁻¹ + Matrix.trace (totalGap D)⁻¹ ^ 3 := by
  classical
  have hm : (2 : ℕ) ≤ 6 := by norm_num
  have hpd := posDef_totalGap D hm
  have hdetpos : 0 < (totalGap D).det := hpd.det_pos
  have hinvpd := posDef_totalGap_inv D hm
  have hinvdetpos : 0 < ((totalGap D)⁻¹).det := hinvpd.det_pos
  have hprod : (totalGap D).det * ((totalGap D)⁻¹).det = 1 := by
    rw [← Matrix.det_mul, Matrix.mul_nonsing_inv _ hdetpos.ne'.isUnit, Matrix.det_one]
  have hsum : ∑ selected ∈ (Finset.univ : Finset (Fin 6)).powersetCard 3,
      (subsetSum D selected - 1).det ≤ 0 := by
    refine Finset.sum_nonpos ?_
    intro selected hmem
    exact det_gap_triple_nonpos_of_forall_coTripleMinor_nonpos D hnonpos selected
      (Finset.mem_powersetCard.mp hmem).2
  rw [sum_det_gap_triple_totalGap D] at hsum
  have hsecond : secondMinorSum (totalGap D)
      = Matrix.trace (totalGap D)⁻¹ * (totalGap D).det := by
    have h := trace_inv_eq_secondMinorSum_div_det hpd
    field_simp at h
    linarith
  have htracepos : 0 < Matrix.trace (totalGap D) := hpd.trace_pos
  have hcube : ((totalGap D)⁻¹).det ≤ (Matrix.trace (totalGap D)⁻¹ / 3) ^ 3 :=
    det_le_cube_trace_div_three hinvpd.posSemidef
  rw [hsecond] at hsum
  nlinarith [hsum, hcube, hdetpos, hinvdetpos, hprod, htracepos,
    mul_pos htracepos hinvdetpos]

end Gtz
