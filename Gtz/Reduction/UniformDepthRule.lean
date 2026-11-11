/-
# The depth rule of the uniform `(6,3)` cell

For a triple `C` at a uniform design, the depth of the bisection `C | Cᶜ` is the number
`-(D_C + D_{Cᶜ})`, with `D_C = det (P[C] - (1/6) 1)`.  The twenty determinants have the sum `-7/27`
(`Gtz.sum_uniformTripleDet`).  As a result, the twenty depths have the sum `14/27`, and some triple
has a depth of `7/270` or more.

## The results

* `Gtz.exists_uniformDepth_ge`: some triple has a depth of `7/270` or more.
* `Gtz.UniformDeepDominator`: the open Prop W with one more hypothesis, a triple of depth `7/270`
  or more.
* `Gtz.gtzOriginal_six_three_iff_deep`: the 1997 statement at `(6,3)` is equivalent to
  `Gtz.UniformDeepDominator`.

So a proof of the 1997 statement at `(6,3)` can use a reference bisection with a depth of `7/270`
or more.  The depth is `5/54` when the block `P[C]` has the eigenvalues `0` and `1`, and it is zero
when the block has the eigenvalues `1/6` and `5/6`.
-/
import Mathlib
import Gtz.Reduction.UniformCaseOneChain

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

/-- The depth of the bisection of a triple `C`: the number `-(D_C + D_{Cᶜ})`. -/
noncomputable def uniformDepth (D : WeightedDesign 6 3) (C : Finset (Fin 6)) : ℝ :=
  -(uniformTripleDet D C + uniformTripleDet D Cᶜ)

/-- The determinants of the twenty complements have the sum `-7/27`.  The complement is a
bijection of the set of the triples. -/
theorem sum_uniformTripleDet_compl (D : WeightedDesign 6 3) :
    ∑ C ∈ uniformTriples, uniformTripleDet D Cᶜ = -(7 / 27) := by
  rw [← sum_uniformTripleDet D]
  refine Finset.sum_nbij' (fun C => Cᶜ) (fun C => Cᶜ) ?_ ?_ ?_ ?_ ?_
  · intro C hC
    exact compl_mem_uniformTriples hC
  · intro C hC
    exact compl_mem_uniformTriples hC
  · intro C _
    exact compl_compl C
  · intro C _
    exact compl_compl C
  · intro C _
    rfl

/-- The twenty depths have the sum `14/27`. -/
theorem sum_uniformDepth (D : WeightedDesign 6 3) :
    ∑ C ∈ uniformTriples, uniformDepth D C = 14 / 27 := by
  simp only [uniformDepth]
  rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, sum_uniformTripleDet,
    sum_uniformTripleDet_compl]
  norm_num

/-- **THE DEPTH RULE.**  At each `(6,3)` design some triple has a depth of `7/270` or more.  The
mean of the twenty depths is `7/270`. -/
theorem exists_uniformDepth_ge (D : WeightedDesign 6 3) :
    ∃ C ∈ uniformTriples, 7 / 270 ≤ uniformDepth D C := by
  by_contra hne
  push Not at hne
  have hcard : uniformTriples.card = 20 := by
    rw [uniformTriples, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rfl
  have hlt := Finset.sum_lt_sum_of_nonempty uniformTriples_nonempty hne
  rw [sum_uniformDepth, Finset.sum_const, hcard, nsmul_eq_mul] at hlt
  norm_num at hlt

/-- **W at a deep bisection.**  At a uniform design, let each of the twenty determinants be
nonpositive, and let a triple have a depth of `7/270` or more.  Then some triple dominates.  This
is the open Prop W with one more hypothesis. -/
def UniformDeepDominator : Prop :=
  ∀ D : WeightedDesign 6 3, (∀ c, D.weight c = 1 / 6) →
    (∀ T ∈ uniformTriples, uniformTripleDet D T ≤ 0) →
      ∀ C ∈ uniformTriples, 7 / 270 ≤ uniformDepth D C → ∃ T ∈ uniformTriples, Dominates D T

/-- The statement at a deep bisection gives W.  The depth rule supplies the triple. -/
theorem uniformDominatorOfNonpositiveDeterminants_of_deep (hdeep : UniformDeepDominator) :
    UniformDominatorOfNonpositiveDeterminants := by
  intro D huniform hall
  obtain ⟨C, hC, hdepth⟩ := exists_uniformDepth_ge D
  exact hdeep D huniform hall C hC hdepth

/-- **THE 1997 STATEMENT AT `(6,3)` FROM THE STATEMENT AT A DEEP BISECTION.** -/
theorem gtzOriginal_six_three_of_deep (hdeep : UniformDeepDominator) : GtzOriginal 6 3 :=
  gtzOriginal_six_three_of_W (uniformDominatorOfNonpositiveDeterminants_of_deep hdeep)

/-- **THE EQUIVALENCE.**  The 1997 statement at `(6,3)` holds if and only if the statement at a
deep bisection holds. -/
theorem gtzOriginal_six_three_iff_deep : GtzOriginal 6 3 ↔ UniformDeepDominator :=
  ⟨fun horiginal D huniform hall _ _ _ =>
      uniformDominatorOfNonpositiveDeterminants_of_gtzOriginal horiginal D huniform hall,
    gtzOriginal_six_three_of_deep⟩

end Gtz
