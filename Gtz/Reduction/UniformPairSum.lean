/-
# The pair sum of the uniform `(6,3)` cell, on the triples

`K = P - (1/6) 1` is the uniform gap of a `(6,3)` design and `D_C = det K[C]` is the determinant
of a triple.  The tree has the four-completion sum `Gtz.sum_compl_det_gapBlock` along the
enumerations `![a, b, x]`.  This file gives the same law for `Gtz.uniformTripleDet`, as a sum
on the complement of the pair, and it gives the two corollaries that the star of an atom uses.

## The results

* `Gtz.sum_compl_uniformTripleDet_pair`: for `a ≠ b`,
  `sum_{x not in {a,b}} D_{abx} = (2/3) det K[ab] - (5/36) tr K[ab]`.
* `Gtz.sum_compl_uniformTripleDet_pair_projection`: the same law with the entries of the
  projector.
* `Gtz.sum_compl_uniformTripleDet_pair_gram`: the same law with the Gram entries `g_a . g_b` of
  the atoms, at the uniform weight.
* `Gtz.exists_uniformTripleDet_nonneg_of_pairSum_nonneg`: a nonnegative pair sum gives a triple
  through the pair with a nonnegative determinant.
* `Gtz.exists_uniformTripleDet_nonneg_of_pairDet_ge` (the row-sum lemma): if `K_bb <= K_aa` and
  `det K[ab] >= (5/12) K_aa`, some triple through the pair has a nonnegative determinant.

The file makes no change to a declaration of the tree.
-/
import Mathlib
import Gtz.Reduction.UniformTwoLowBricks

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

/-- A label of the complement of a pair is different from the two labels of the pair. -/
theorem ne_of_mem_compl_pair {a b x : Fin 6} (hx : x ∈ ({a, b} : Finset (Fin 6))ᶜ) :
    a ≠ x ∧ b ≠ x := by
  rw [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
  exact ⟨fun h => hx.1 h.symm, fun h => hx.2 h.symm⟩

/-- **THE PAIR-SUM IDENTITY ON THE TRIPLES.**  For two different labels `a, b` of a `(6,3)`
design, the four determinants of the triples through the pair have the sum
`(2/3) det K[ab] - (5/36) tr K[ab]`. -/
theorem sum_compl_uniformTripleDet_pair (D : WeightedDesign 6 3) {a b : Fin 6} (hab : a ≠ b) :
    ∑ x ∈ ({a, b} : Finset (Fin 6))ᶜ, uniformTripleDet D {a, b, x}
      = 2 / 3 * (uniformGap D a a * uniformGap D b b - uniformGap D a b * uniformGap D a b)
        - 5 / 36 * (uniformGap D a a + uniformGap D b b) := by
  rw [← sum_compl_det_gapBlock D hab]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨hax, hbx⟩ := ne_of_mem_compl_pair hx
  exact uniformTripleDet_triple_eq_det_gapBlock_vecCons D hab hax hbx

/-- The pair-sum identity with the entries of the projector `P`:
`(2/3)((P_aa - 1/6)(P_bb - 1/6) - P_ab^2) - (5/36)(P_aa + P_bb - 1/3)`. -/
theorem sum_compl_uniformTripleDet_pair_projection (D : WeightedDesign 6 3) {a b : Fin 6}
    (hab : a ≠ b) :
    ∑ x ∈ ({a, b} : Finset (Fin 6))ᶜ, uniformTripleDet D {a, b, x}
      = 2 / 3 * ((projectionOfDesign D a a - 1 / 6) * (projectionOfDesign D b b - 1 / 6)
            - projectionOfDesign D a b ^ 2)
        - 5 / 36 * (projectionOfDesign D a a + projectionOfDesign D b b - 1 / 3) := by
  rw [sum_compl_uniformTripleDet_pair D hab, uniformGap_diag, uniformGap_diag,
    uniformGap_offDiag D hab]
  ring

/-- At the uniform weight an entry of the projector is one sixth of the Gram entry of the
atoms. -/
theorem projectionOfDesign_eq_dotProduct_div_six (D : WeightedDesign 6 3)
    (huniform : ∀ c, D.weight c = 1 / 6) (x y : Fin 6) :
    projectionOfDesign D x y = (D.atom x ⬝ᵥ D.atom y) / 6 := by
  have hsq : Real.sqrt (1 / 6 : ℝ) * Real.sqrt (1 / 6) = 1 / 6 :=
    Real.mul_self_sqrt (by norm_num)
  rw [projectionOfDesign_apply, huniform x, huniform y, hsq]
  ring

/-- The pair-sum identity with the Gram entries `g_a . g_b` of the atoms, at the uniform
weight. -/
theorem sum_compl_uniformTripleDet_pair_gram (D : WeightedDesign 6 3)
    (huniform : ∀ c, D.weight c = 1 / 6) {a b : Fin 6} (hab : a ≠ b) :
    ∑ x ∈ ({a, b} : Finset (Fin 6))ᶜ, uniformTripleDet D {a, b, x}
      = 2 / 3 * (((D.atom a ⬝ᵥ D.atom a) / 6 - 1 / 6) * ((D.atom b ⬝ᵥ D.atom b) / 6 - 1 / 6)
            - ((D.atom a ⬝ᵥ D.atom b) / 6) ^ 2)
        - 5 / 36 * ((D.atom a ⬝ᵥ D.atom a) / 6 + (D.atom b ⬝ᵥ D.atom b) / 6 - 1 / 3) := by
  rw [sum_compl_uniformTripleDet_pair_projection D hab,
    projectionOfDesign_eq_dotProduct_div_six D huniform a a,
    projectionOfDesign_eq_dotProduct_div_six D huniform b b,
    projectionOfDesign_eq_dotProduct_div_six D huniform a b]

/-- The complement of a pair of two different labels is not empty. -/
theorem compl_pair_nonempty {a b : Fin 6} (hab : a ≠ b) :
    (({a, b} : Finset (Fin 6))ᶜ).Nonempty := by
  rw [← Finset.card_pos, Finset.card_compl, Fintype.card_fin, Finset.card_pair hab]
  norm_num

/-- **A NONNEGATIVE PAIR SUM GIVES A TRIPLE.**  If `(2/3) det K[ab] - (5/36) tr K[ab]` is not
negative, some triple through the pair has a nonnegative determinant. -/
theorem exists_uniformTripleDet_nonneg_of_pairSum_nonneg (D : WeightedDesign 6 3) {a b : Fin 6}
    (hab : a ≠ b)
    (hsum : 0 ≤ 2 / 3
          * (uniformGap D a a * uniformGap D b b - uniformGap D a b * uniformGap D a b)
        - 5 / 36 * (uniformGap D a a + uniformGap D b b)) :
    ∃ x : Fin 6, a ≠ x ∧ b ≠ x ∧ 0 ≤ uniformTripleDet D {a, b, x} := by
  by_contra hne
  push Not at hne
  have hall : ∀ x ∈ ({a, b} : Finset (Fin 6))ᶜ, uniformTripleDet D {a, b, x} < 0 := by
    intro x hx
    obtain ⟨hax, hbx⟩ := ne_of_mem_compl_pair hx
    exact hne x hax hbx
  have hlt := Finset.sum_lt_sum_of_nonempty (compl_pair_nonempty hab) hall
  rw [Finset.sum_const_zero, sum_compl_uniformTripleDet_pair D hab] at hlt
  linarith

/-- **THE ROW-SUM LEMMA.**  Let `K_bb <= K_aa` (the atom `a` is not lighter than the atom `b`) and
`det K[ab] >= (5/12) K_aa`.  Then some triple through the pair has a nonnegative determinant.
The pair sum is `(2/3)(det K[ab] - (5/12) K_aa) + (5/36)(K_aa - K_bb)`. -/
theorem exists_uniformTripleDet_nonneg_of_pairDet_ge (D : WeightedDesign 6 3) {a b : Fin 6}
    (hab : a ≠ b) (hheavy : uniformGap D b b ≤ uniformGap D a a)
    (hdet : 5 / 12 * uniformGap D a a
      ≤ uniformGap D a a * uniformGap D b b - uniformGap D a b * uniformGap D a b) :
    ∃ x : Fin 6, a ≠ x ∧ b ≠ x ∧ 0 ≤ uniformTripleDet D {a, b, x} :=
  exists_uniformTripleDet_nonneg_of_pairSum_nonneg D hab (by linarith)

end Gtz
