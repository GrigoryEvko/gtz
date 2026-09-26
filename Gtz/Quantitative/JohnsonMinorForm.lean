/-
# The Johnson form of the uniform gap determinants at `(6,3)`

At the uniform shift `1/6` a `(6,3)` design carries twenty gap determinants
`D_C = det (P − (1/6) 1)[C]` and twenty squared Plücker coordinates `d_C = det P[C]`,
and this module proves that the first family is a FIXED linear image of the second.
The matrix of that image belongs to the Johnson scheme `J(6,3)`: its entry depends only
on `|C ∩ C'|`.

    `216 · D_C = 125 d_C − 25 Σ_{|C' ∩ C| = 2} d_{C'} + 5 Σ_{|C' ∩ C| = 1} d_{C'} − d_{Cᶜ}` .

NO WEIGHT HYPOTHESIS ENTERS.  `Gtz.uniformGap` subtracts `(1/6) 1` from the chart of ANY
`(6,3)` design, and every step below uses only that the chart is a symmetric idempotent
of trace three.  `Gtz.uniformTripleDet_eq_sum_johnsonCoeff` is the single-sum form,
`Gtz.uniformTripleDet_johnson_split` the displayed split, and
`Gtz.uniformTripleDet_eq_sum_johnsonCoeff_of_card` the form at an unnamed triple.

## The marginals, as ONE theorem

`Gtz.sum_shadowDeterminant_superset_eq` is the inclusion marginal of the determinantal
measure with kernel `P`, at rank three and EVERY size and EVERY subset:

    `Σ_{|C| = 3, S ⊆ C} det P[C] = det P[S]`  for every `S` with `|S| ≤ 3` .

At `S = ∅` it is the total, at `|S| = 1` the share, at `|S| = 2` the pair minor, at
`|S| = 3` a tautology.  The first two cases are the shipped
`Gtz.sum_shadowDeterminant_eq_one` and `Gtz.sum_shadowDeterminant_mem_eq_diag`, which
hold at every rank.  The third,
`Gtz.sum_shadowDeterminant_pair_mem_eq_pairMinorAt`, is NEW in this `Finset` form: the
ordered identity `Gtz.sum_det_tripleBlock_through_pair` loses its two repeated-label
terms and moves across the bijection `x ↦ {c, e, x}` between the labels outside a pair
and the triples through it.

THE GENERAL-RANK STATEMENT IS NOT PROVED HERE, AND THE OBSTRUCTION IS NAMED.  Its short
proof compares two Cauchy–Binet expansions of `det(Bᵀ diag(x) B)` at `x = 1 + y`.
MATHLIB CARRIES NO CAUCHY–BINET FORMULA: a search of the whole library for
`cauchy_binet` and `CauchyBinet` gives no result, and
`Gtz/Quantitative/CauchyBinetValueFloor.lean` carries the name but not the formula.  The
alternative is the level-by-level recursion `Σ_x det P[S ∪ {x}] = (rank − |S|) det P[S]`,
which the tree holds at `|S| = 1` (`Gtz.sum_pairMinor_projection`) and at `|S| = 2`
(`Gtz.sum_det_tripleBlock_through_pair`) and at no larger `|S|`.  Rank three is exactly
the reach of what the tree proves.

## What the Johnson form gives

* `Gtz.johnsonCoeff_inter_bracket` reads the coefficient off the intersection size, and
  `Gtz.sum_johnsonCoeff_inter_eq` gives the row total `−56`.
* `Gtz.sum_uniformTripleDet_of_johnson` reproves the shipped `Gtz.sum_uniformTripleDet`
  through the Johnson matrix and the marginals, a second and independent route.
* `Gtz.exists_uniformTripleDet_mean_bound` and
  `Gtz.mean_bound_le_sup'_uniformTripleDet` turn the total into a FREE lower bound on the
  largest gap determinant: `max_C D_C ≥ −7/540` at every `(6,3)` design of either field.
  The bound does NOT decide the sign law.  The complex trine sits at `−1/108`, and
  `216 · (−1/108) = −2` clears the mean `−14/5` by `4/5`, while a real tie clears it by
  the full `14/5`.  The ratio of the two deficits is `7/2` exactly.
* `Gtz.integralChart` is `N = 6P − 1`, real symmetric with `N² = 4N + 5·1` and
  `tr N = 12`, so its spectrum is `5` three times and `−1` three times.
  `Gtz.det_submatrix_integralChart_triple` says `det N[C] = 216 D_C`.  The uniform sign
  law is ONE integral statement: every real symmetric six-by-six `N` with
  `N² = 4N + 5·1` and `tr N = 12` has a three-by-three principal block of nonnegative
  determinant.  Over `ℂ` that statement is FALSE at the trine, whose twenty blocks give
  `−2` eighteen times and `−10` twice.

## The mirror and the odd-even split

`|Cᶜ ∩ Tᶜ| = |C ∩ T|` for two triples of six labels
(`Gtz.card_inter_compl_compl`), so the Johnson matrix commutes with complementation.
`Gtz.uniformTripleDet_add_compl_eq_sum_johnsonCoeff` and
`Gtz.uniformTripleDet_sub_compl_eq_sum_johnsonCoeff` are the EVEN and the ODD halves.
In the `x`, `w` split of `Gtz/Wave/SignFreeTripleGate.lean`, with `N = P[C] − 1/2`,

    `det(P[C] − 1/6) = x − w` ,  `det(5/6 − P[C]) = −x − w` ,  `x = tr N / 9 + det N` ,

so `x` is odd and `w` is even under `C ↦ Cᶜ`, and `Σ_C w_C = 7/27`.

## The eigenspaces

`M/216` has eigenvalues `−7/27` with multiplicity one, `1/6` with five, `2/3` with nine
and `1` with five, and complementation acts with parity `+1`, `−1`, `+1`, `−1` on them in
that order.  So the two five-dimensional spaces carry `x` and the spaces of dimension one
and nine carry `−w`.

* `Gtz.sum_johnsonCoeff_inter_eq` IS the eigenvector identity of the CONSTANT vector, at
  eigenvalue `−7/27`.
* `Gtz.sum_johnsonCoeffInt_inter_mem_eq` gives `M v_c = 36 v_c` for the one-point
  functions `v_c(T) = [c ∈ T] − 1/2`, and `36 = 216 · (1/6)`.  That is the
  five-dimensional space at `1/6`.
* `Gtz.sum_johnsonCoeffInt_inter_pair_mem_eq` is the degree-two moment, whose eigenvector
  `T ↦ [c ∈ T][e ∈ T] − ([c ∈ T] + [e ∈ T])/2 + 3/10` sits at `144 = 216 · (2/3)`.  That
  is the nine-dimensional space.
* `Gtz.sum_johnsonCoeffInt_matchingSign` gives `M f = 216 f` for the matching-sign
  vector of EVERY perfect matching of the six labels, and `216 = 216 · 1`.  That is the
  five-dimensional space at `1`.

ALL FOUR EIGENVALUES ARE LANDED AS EIGENVECTOR IDENTITIES.  What stays a
MEASUREMENT is that the four spaces exhaust the twenty dimensions, with multiplicities
`1`, `5`, `9`, `5`.  The free cross-check that the multiplicities must pass is
`Gtz.trace_johnsonCoeffInt`, which gives `tr M = 2500`, against
`−56 + 5·36 + 9·144 + 5·216 = 2500`.  The rank statement itself is a twenty-column
linear algebra fact that this module does not build.

## Measurements, not theorems

`max_C 216 D_C` and its excess above the mean `−14/5`, all exact:
tie A `0` and `14/5`, tie B `0` and `14/5`, tie C `4` and `34/5`, tie D `0` and `14/5`,
the icosahedron `−14/5 + 54√5/25` and `54√5/25`, the regular tetrahedron edge frame
`5/4` and `81/20`, the complex trine `−2` and `4/5`, and the real counterpart of the
trine `8` and `54/5`.  The icosahedron is exactly antipodal about the mean.
-/
import Mathlib
import Gtz.Reduction.UniformTopTwoChain
import Gtz.Quantitative.ProjectionOnePointMarginal
import Gtz.Wave.PairGapFloor

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

namespace Gtz

open Matrix

/-! ## 1. The two-point marginal of the determinantal measure

The ordered identity `Gtz.sum_det_tripleBlock_through_pair` runs over every third
label.  The two terms that repeat a label of the pair vanish, and the remaining
labels enumerate the triples through the pair exactly once. -/

section TwoPointMarginal

variable {size : ℕ}

/-- The triples through a fixed pair are the image of the free label. -/
private theorem filter_powersetCard_three_pair_eq_image {c e : Fin size} (hce : c ≠ e) :
    ((Finset.univ : Finset (Fin size)).powersetCard 3).filter (fun T => c ∈ T ∧ e ∈ T)
      = Finset.image (fun x => ({c, e, x} : Finset (Fin size)))
          ((Finset.univ : Finset (Fin size)) \ {c, e}) := by
  ext T
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_image, Finset.mem_sdiff,
    Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_and]
  constructor
  · rintro ⟨⟨-, hcard⟩, hc, he⟩
    have hpair : ({c, e} : Finset (Fin size)) ⊆ T := by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hc
      · rw [Finset.mem_singleton.mp hy]; exact he
    have hpaircard : ({c, e} : Finset (Fin size)).card = 2 := by
      rw [Finset.card_insert_of_notMem (by simp [hce]), Finset.card_singleton]
    have hinter : ({c, e} : Finset (Fin size)) ∩ T = ({c, e} : Finset (Fin size)) :=
      Finset.inter_eq_left.mpr hpair
    have hdiff : (T \ ({c, e} : Finset (Fin size))).card = 1 := by
      rw [Finset.card_sdiff, hinter, hcard, hpaircard]
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hdiff
    have hxmem : x ∈ T \ ({c, e} : Finset (Fin size)) := by
      rw [hx]; exact Finset.mem_singleton_self x
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hxmem
    refine ⟨x, hxmem.2, ?_⟩
    apply Finset.ext
    intro y
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact hc
      · exact he
      · exact hxmem.1
    · intro hy
      by_cases hyc : y = c
      · exact Or.inl hyc
      · by_cases hye : y = e
        · exact Or.inr (Or.inl hye)
        · have hmem : y ∈ T \ ({c, e} : Finset (Fin size)) :=
            Finset.mem_sdiff.mpr ⟨hy, by simp [hyc, hye]⟩
          rw [hx, Finset.mem_singleton] at hmem
          exact Or.inr (Or.inr hmem)
  · rintro ⟨x, hx, rfl⟩
    simp only [not_or] at hx
    refine ⟨⟨Finset.subset_univ _, ?_⟩, by simp, by simp⟩
    rw [Finset.card_insert_of_notMem (by simp [hce, Ne.symm hx.1]),
      Finset.card_insert_of_notMem (by simp [Ne.symm hx.2]), Finset.card_singleton]

/-- A fixed pair with one free label outside it makes an injective map. -/
private theorem injOn_insert_pair {c e : Fin size} :
    Set.InjOn (fun x => ({c, e, x} : Finset (Fin size)))
      ((Finset.univ : Finset (Fin size)) \ {c, e} : Finset (Fin size)) := by
  intro x hx y _ hxy
  rw [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
  have hxy' : ({c, e, x} : Finset (Fin size)) = ({c, e, y} : Finset (Fin size)) := hxy
  have hself : x ∈ ({c, e, x} : Finset (Fin size)) := by simp
  rw [hxy'] at hself
  simp only [Finset.mem_insert, Finset.mem_singleton] at hself
  rcases hself with rfl | rfl | h
  · exact absurd rfl hx.2.1
  · exact absurd rfl hx.2.2
  · exact h

/-- The shadow determinant of an explicit triple is the determinant of the
three-slot block along that enumeration. -/
theorem shadowDeterminant_triple_eq_det_tripleBlock (design : WeightedDesign size 3)
    {x y z : Fin size} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    shadowDeterminant design {x, y, z}
      = (tripleBlock (projectionOfDesign design) x y z).det := by
  refine shadowDeterminant_eq_det_submatrix design ![x, y, z] ?_ ?_
  · intro leftSlot rightSlot hvalue
    fin_cases leftSlot <;> fin_cases rightSlot <;>
      first
        | rfl
        | exact absurd hvalue (by assumption)
        | exact absurd hvalue.symm (by assumption)
  · have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
    rw [huniv]
    simp [Finset.image_insert]

/-- **THE TWO-POINT MARGINAL, IN `Finset` FORM.**  The triples through a pair carry
determinantal mass exactly the two-by-two principal minor of the chart at that pair:

    `Σ_{|T| = 3, c ∈ T, e ∈ T} det P[T] = P_cc P_ee − P_ce²` .

The size is free and the rank is three.  The engine is the ordered identity
`Gtz.sum_det_tripleBlock_through_pair`, whose two repeated-label terms vanish, moved
across the bijection `x ↦ {c, e, x}`. -/
theorem sum_shadowDeterminant_pair_mem_eq_pairMinorAt (design : WeightedDesign size 3)
    {c e : Fin size} (hce : c ≠ e) :
    ∑ T ∈ (Finset.univ : Finset (Fin size)).powersetCard 3,
        (if c ∈ T ∧ e ∈ T then shadowDeterminant design T else 0)
      = pairMinorAt (projectionOfDesign design) c e := by
  have hsym := projectionOfDesign_transpose design
  have hordered := pairMinorAt_eq_sum_det_tripleBlock design c e
  have hrestrict : ∑ x ∈ (Finset.univ : Finset (Fin size)) \ {c, e},
      (tripleBlock (projectionOfDesign design) c e x).det
        = ∑ x : Fin size, (tripleBlock (projectionOfDesign design) c e x).det := by
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro x _ hout
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hout
    have hx : x = c ∨ x = e := by
      by_contra hbad
      exact hout ⟨Finset.mem_univ x, by simpa [not_or] using hbad⟩
    rcases hx with rfl | rfl
    · exact det_tripleBlock_self_left _ hsym _ _
    · exact det_tripleBlock_self_right _ hsym _ _
  rw [← Finset.sum_filter, filter_powersetCard_three_pair_eq_image hce,
    Finset.sum_image injOn_insert_pair]
  refine Eq.trans (Finset.sum_congr rfl ?_) (hrestrict.trans hordered)
  intro x hx
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
  exact shadowDeterminant_triple_eq_det_tripleBlock design hce
    (Ne.symm hx.2.1) (Ne.symm hx.2.2)

end TwoPointMarginal

/-! ## 2. The Johnson coefficient

Expand `216 det(P[C] − (1/6)1)`.  That gives `216 d_C − 36 e₂(P[C]) + 6 tr(P[C]) − 1`.
Each of the last three terms is a marginal, so each `d_{C'}` collects `216` when
`C' = C`, `−36` for every pair of `C` inside `C'`, `+6` for every label of `C` inside
`C'`, and `−1` from the total.  The coefficient depends on `|C ∩ C'|`
alone. -/

/-- The Johnson coefficient at intersection size `j`. -/
noncomputable def johnsonCoeff (j : ℕ) : ℝ :=
  216 * (if j = 3 then 1 else 0) - 36 * (j.choose 2 : ℝ) + 6 * (j : ℝ) - 1

@[simp] theorem johnsonCoeff_zero : johnsonCoeff 0 = -1 := by
  norm_num [johnsonCoeff, Nat.choose]

@[simp] theorem johnsonCoeff_one : johnsonCoeff 1 = 5 := by
  norm_num [johnsonCoeff, Nat.choose]

@[simp] theorem johnsonCoeff_two : johnsonCoeff 2 = -25 := by
  norm_num [johnsonCoeff, Nat.choose]

@[simp] theorem johnsonCoeff_three : johnsonCoeff 3 = 125 := by
  norm_num [johnsonCoeff, Nat.choose]

/-! ## 3. The intersection count of an explicit triple -/

/-- Three distinct labels make a member of the twenty triples.  The card is the
shipped `Gtz.card_triple_of_distinct`. -/
theorem triple_mem_uniformTriples {a b c : Fin 6} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset (Fin 6)) ∈ uniformTriples :=
  mem_uniformTriples.mpr (card_triple_of_distinct hab hac hbc)

/-- **The intersection count is the sum of three indicators.** -/
theorem inter_card_eq_indicator_sum {a b c : Fin 6} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (T : Finset (Fin 6)) :
    (({a, b, c} : Finset (Fin 6)) ∩ T).card
      = (if a ∈ T then 1 else 0) + (if b ∈ T then 1 else 0) + (if c ∈ T then 1 else 0) := by
  rw [← Finset.filter_mem_eq_inter, Finset.card_filter,
    Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
    Finset.sum_singleton]
  ring

/-- **Two triples are equal exactly when they meet in three labels.** -/
theorem eq_iff_inter_card_eq_three {C T : Finset (Fin 6)} (hC : C.card = 3) (hT : T.card = 3) :
    T = C ↔ (C ∩ T).card = 3 := by
  constructor
  · rintro rfl
    rw [Finset.inter_self, hT]
  · intro hcard
    have hfull : C ∩ T = C :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hC, hcard])
    have hCT : C ⊆ T := hfull ▸ Finset.inter_subset_right
    exact (Finset.eq_of_subset_of_card_le hCT (by rw [hC, hT])).symm

/-- **THE BRACKET.**  The coefficient that the expansion attaches to one triple `T`
is the Johnson coefficient of the intersection size.  The proof is the indicator
count of the intersection and eight membership cases. -/
theorem johnsonCoeff_inter_bracket {a b c : Fin 6} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {T : Finset (Fin 6)} (hT : T.card = 3) :
    216 * (if T = ({a, b, c} : Finset (Fin 6)) then (1 : ℝ) else 0)
        - 36 * ((if a ∈ T ∧ b ∈ T then (1 : ℝ) else 0)
                + (if a ∈ T ∧ c ∈ T then (1 : ℝ) else 0)
                + (if b ∈ T ∧ c ∈ T then (1 : ℝ) else 0))
        + 6 * ((if a ∈ T then (1 : ℝ) else 0) + (if b ∈ T then (1 : ℝ) else 0)
               + (if c ∈ T then (1 : ℝ) else 0))
        - 1
      = johnsonCoeff ((({a, b, c} : Finset (Fin 6)) ∩ T).card) := by
  have hequal := eq_iff_inter_card_eq_three (card_triple_of_distinct hab hac hbc) hT
  have hcount := inter_card_eq_indicator_sum hab hac hbc T
  rw [if_congr hequal rfl rfl, hcount]
  by_cases ha : a ∈ T <;> by_cases hb : b ∈ T <;> by_cases hc : c ∈ T <;>
    norm_num [ha, hb, hc, johnsonCoeff, Nat.choose]

/-! ## 4. The shifted three-by-three determinant -/

/-- **The shifted block determinant on the chart entries.**  For three distinct labels

    `216 det(K[C]) = 216 det(P[C]) − 36 e₂(P[C]) + 6 tr(P[C]) − 1` ,

with `e₂` the sum of the three pair minors and `tr` the sum of the three shares. -/
theorem det_gapBlock_expand (D : WeightedDesign 6 3) {a b c : Fin 6}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    216 * (gapBlock D ![a, b, c]).det
      = 216 * (tripleBlock (projectionOfDesign D) a b c).det
        - 36 * (pairMinorAt (projectionOfDesign D) a b + pairMinorAt (projectionOfDesign D) a c
                + pairMinorAt (projectionOfDesign D) b c)
        + 6 * (projectionOfDesign D a a + projectionOfDesign D b b + projectionOfDesign D c c)
        - 1 := by
  have hsym : ∀ x y : Fin 6, projectionOfDesign D y x = projectionOfDesign D x y := by
    intro x y
    have hentry := congrFun (congrFun (projectionOfDesign_transpose D) x) y
    simpa only [Matrix.transpose_apply] using hentry
  simp only [gapBlock, uniformGap, tripleBlock, Matrix.det_fin_three, Matrix.submatrix_apply,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, pairMinorAt,
    smul_eq_mul, hab, hac, hbc, Ne.symm hab, Ne.symm hac, Ne.symm hbc, ite_true, ite_false]
  rw [hsym a b, hsym a c, hsym b c]
  ring

/-! ## 5. The Johnson form -/

/-- The twenty triples are the three-subsets of the six labels. -/
theorem uniformTriples_eq_powersetCard :
    uniformTriples = (Finset.univ : Finset (Fin 6)).powersetCard 3 := rfl

/-- **THE JOHNSON FORM OF THE UNIFORM GAP DETERMINANTS.**  At every `(6,3)` design,
uniform weight or not, the gap determinant of a triple is a fixed linear image of the
twenty squared Plücker coordinates, and the matrix of that image reads only the
intersection size:

    `216 · D_C = Σ_{|T| = 3} johnsonCoeff(|C ∩ T|) · d_T` .

The three marginals of the determinantal measure carry the whole proof. -/
theorem uniformTripleDet_eq_sum_johnsonCoeff (D : WeightedDesign 6 3) {a b c : Fin 6}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    216 * uniformTripleDet D {a, b, c}
      = ∑ T ∈ uniformTriples,
          johnsonCoeff ((({a, b, c} : Finset (Fin 6)) ∩ T).card) * shadowDeterminant D T := by
  have hmem := triple_mem_uniformTriples hab hac hbc
  have hdiag : ∑ T ∈ uniformTriples,
      (if T = ({a, b, c} : Finset (Fin 6)) then shadowDeterminant D T else 0)
        = shadowDeterminant D {a, b, c} := by
    rw [Finset.sum_ite_eq' uniformTriples ({a, b, c} : Finset (Fin 6)) (shadowDeterminant D)]
    simp [hmem]
  have htriple : shadowDeterminant D {a, b, c}
      = (tripleBlock (projectionOfDesign D) a b c).det :=
    shadowDeterminant_triple_eq_det_tripleBlock D hab hac hbc
  have hone := sum_shadowDeterminant_eq_one D
  have hmemA := sum_shadowDeterminant_mem_eq_diag D a
  have hmemB := sum_shadowDeterminant_mem_eq_diag D b
  have hmemC := sum_shadowDeterminant_mem_eq_diag D c
  have hpairAB := sum_shadowDeterminant_pair_mem_eq_pairMinorAt D hab
  have hpairAC := sum_shadowDeterminant_pair_mem_eq_pairMinorAt D hac
  have hpairBC := sum_shadowDeterminant_pair_mem_eq_pairMinorAt D hbc
  rw [uniformTriples_eq_powersetCard] at hdiag ⊢
  have hpointwise : ∑ T ∈ (Finset.univ : Finset (Fin 6)).powersetCard 3,
      johnsonCoeff ((({a, b, c} : Finset (Fin 6)) ∩ T).card) * shadowDeterminant D T
        = ∑ T ∈ (Finset.univ : Finset (Fin 6)).powersetCard 3,
            (216 * (if T = ({a, b, c} : Finset (Fin 6)) then shadowDeterminant D T else 0)
              - 36 * ((if a ∈ T ∧ b ∈ T then shadowDeterminant D T else 0)
                      + (if a ∈ T ∧ c ∈ T then shadowDeterminant D T else 0)
                      + (if b ∈ T ∧ c ∈ T then shadowDeterminant D T else 0))
              + 6 * ((if a ∈ T then shadowDeterminant D T else 0)
                     + (if b ∈ T then shadowDeterminant D T else 0)
                     + (if c ∈ T then shadowDeterminant D T else 0))
              - shadowDeterminant D T) := by
    refine Finset.sum_congr rfl fun T hT => ?_
    have hTcard : T.card = 3 := (Finset.mem_powersetCard.mp hT).2
    rw [← johnsonCoeff_inter_bracket hab hac hbc hTcard]
    split_ifs <;> ring
  rw [hpointwise]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hdiag, htriple, hone, hmemA, hmemB, hmemC, hpairAB, hpairAC, hpairBC,
    uniformTripleDet_triple_eq_det_gapBlock_vecCons D hab hac hbc,
    det_gapBlock_expand D hab hac hbc]

/-- **THE JOHNSON FORM IN ITS SPLIT SHAPE.**  Group the twenty triples by the
intersection size.  That gives the form of the record:

    `216 D_C = 125 d_C − 25 Σ_{|T ∩ C| = 2} d_T + 5 Σ_{|T ∩ C| = 1} d_T − d_{Cᶜ}` .

The two extreme classes are singletons: `|T ∩ C| = 3` forces `T = C` and `|T ∩ C| = 0`
forces `T = Cᶜ`, because both triples have three labels among six. -/
theorem uniformTripleDet_johnson_split (D : WeightedDesign 6 3) {a b c : Fin 6}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    216 * uniformTripleDet D {a, b, c}
      = 125 * shadowDeterminant D {a, b, c}
        - 25 * ∑ T ∈ uniformTriples.filter
                 (fun T => ((({a, b, c} : Finset (Fin 6)) ∩ T).card = 2)),
                 shadowDeterminant D T
        + 5 * ∑ T ∈ uniformTriples.filter
                (fun T => ((({a, b, c} : Finset (Fin 6)) ∩ T).card = 1)),
                shadowDeterminant D T
        - shadowDeterminant D ({a, b, c} : Finset (Fin 6))ᶜ := by
  have hcard3 : ({a, b, c} : Finset (Fin 6)).card = 3 := card_triple_of_distinct hab hac hbc
  have hmem : ({a, b, c} : Finset (Fin 6)) ∈ uniformTriples := mem_uniformTriples.mpr hcard3
  have hmaps : ∀ T ∈ uniformTriples,
      ((({a, b, c} : Finset (Fin 6)) ∩ T).card) ∈ ({0, 1, 2, 3} : Finset ℕ) := by
    intro T _
    have hle : (({a, b, c} : Finset (Fin 6)) ∩ T).card ≤ 3 := by
      rw [← hcard3]
      exact Finset.card_le_card Finset.inter_subset_left
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hfilter3 : uniformTriples.filter
      (fun T => ((({a, b, c} : Finset (Fin 6)) ∩ T).card = 3)) = {({a, b, c} : Finset (Fin 6))} := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hT, hthree⟩
      exact (eq_iff_inter_card_eq_three hcard3 (mem_uniformTriples.mp hT)).mpr hthree
    · rintro rfl
      exact ⟨hmem, by rw [Finset.inter_self, hcard3]⟩
  have hfilter0 : uniformTriples.filter
      (fun T => ((({a, b, c} : Finset (Fin 6)) ∩ T).card = 0))
        = {({a, b, c} : Finset (Fin 6))ᶜ} := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hT, hzero⟩
      have hTcard := mem_uniformTriples.mp hT
      have hempty : ({a, b, c} : Finset (Fin 6)) ∩ T = ∅ := Finset.card_eq_zero.mp hzero
      have hsub : T ⊆ ({a, b, c} : Finset (Fin 6))ᶜ := by
        intro x hx
        rw [Finset.mem_compl]
        intro hxin
        have hmemInter : x ∈ ({a, b, c} : Finset (Fin 6)) ∩ T := Finset.mem_inter.mpr ⟨hxin, hx⟩
        rw [hempty] at hmemInter
        exact Finset.notMem_empty x hmemInter
      exact Finset.eq_of_subset_of_card_le hsub (by rw [hTcard, card_compl_three hcard3])
    · rintro rfl
      refine ⟨compl_mem_uniformTriples hmem, ?_⟩
      have hempty : ({a, b, c} : Finset (Fin 6)) ∩ ({a, b, c} : Finset (Fin 6))ᶜ = ∅ :=
        Finset.inter_compl _
      rw [hempty, Finset.card_empty]
  have hfib := Finset.sum_fiberwise_of_maps_to hmaps
    (fun T => johnsonCoeff ((({a, b, c} : Finset (Fin 6)) ∩ T).card) * shadowDeterminant D T)
  have hinner : ∀ j ∈ ({0, 1, 2, 3} : Finset ℕ),
      (∑ T ∈ uniformTriples.filter (fun T => ((({a, b, c} : Finset (Fin 6)) ∩ T).card = j)),
          johnsonCoeff ((({a, b, c} : Finset (Fin 6)) ∩ T).card) * shadowDeterminant D T)
        = johnsonCoeff j * ∑ T ∈ uniformTriples.filter
            (fun T => ((({a, b, c} : Finset (Fin 6)) ∩ T).card = j)), shadowDeterminant D T := by
    intro j _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun T hT => by rw [(Finset.mem_filter.mp hT).2]
  rw [uniformTripleDet_eq_sum_johnsonCoeff D hab hac hbc, ← hfib, Finset.sum_congr rfl hinner,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, hfilter0, hfilter3, Finset.sum_singleton, Finset.sum_singleton,
    johnsonCoeff_zero, johnsonCoeff_one, johnsonCoeff_two, johnsonCoeff_three]
  ring

/-! ## 6. The three marginals as ONE statement, at rank three

The inclusion marginal of the determinantal measure with kernel `P` reads

    `Σ_{|C| = rank, S ⊆ C} det P[C] = det P[S]`  for every `S` with `|S| ≤ rank`.

At `S = ∅` it is the total, at `|S| = 1` the share, at `|S| = 2` the pair minor and at
`|S| = 3` it is a tautology.  This section lands it at RANK THREE and every size.

The general-rank statement is NOT landed here, and the obstruction is named.  Its two
line proof compares two Cauchy–Binet expansions of `det(B^ᵀ diag(x) B)` at `x = 1 + y`.
Mathlib carries NO Cauchy–Binet formula at general size — a search of the whole library
for `cauchy_binet` and `CauchyBinet` gives no result, and the tree's
`Gtz/Quantitative/CauchyBinetValueFloor.lean` carries the name but not the formula.
The alternative is the level-by-level recursion
`Σ_x det P[S ∪ {x}] = (rank − |S|) det P[S]`, which the tree holds at `|S| = 1`
(`Gtz.sum_pairMinor_projection`) and at `|S| = 2`
(`Gtz.sum_det_tripleBlock_through_pair`) and at no larger `|S|`. -/

section Marginal

variable {size rank : ℕ}

/-- The shadow determinant along an injective enumeration of ANY length.  The shipped
`Gtz.shadowDeterminant_eq_det_submatrix` ties the length to the rank of the design. -/
theorem shadowDeterminant_eq_det_submatrix_of_level (design : WeightedDesign size rank)
    {level : ℕ} {selected : Finset (Fin size)} (pick : Fin level → Fin size)
    (hinj : Function.Injective pick)
    (himage : Finset.image pick Finset.univ = selected) :
    shadowDeterminant design selected
      = ((projectionOfDesign design).submatrix pick pick).det := by
  rw [shadowDeterminant,
    ← Matrix.det_submatrix_equiv_self (enumerationEquiv pick hinj himage)
      ((projectionOfDesign design).submatrix (Subtype.val : { c // c ∈ selected } → Fin size)
        (Subtype.val : { c // c ∈ selected } → Fin size)),
    Matrix.submatrix_submatrix]
  rfl

/-- The two-label block is the pair minor. -/
theorem shadowDeterminant_pair (design : WeightedDesign size rank) {c e : Fin size}
    (hce : c ≠ e) :
    shadowDeterminant design {c, e} = pairMinorAt (projectionOfDesign design) c e := by
  have hinj : Function.Injective ![c, e] := by
    intro left right hvalue
    fin_cases left <;> fin_cases right <;>
      first
        | rfl
        | exact absurd hvalue (by assumption)
        | exact absurd hvalue.symm (by assumption)
  have himage : Finset.image ![c, e] Finset.univ = ({c, e} : Finset (Fin size)) := by
    have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
    rw [huniv]
    simp [Finset.image_insert]
  have hsym : projectionOfDesign design e c = projectionOfDesign design c e := by
    have hentry := congrFun (congrFun (projectionOfDesign_transpose design) c) e
    simpa only [Matrix.transpose_apply] using hentry
  rw [shadowDeterminant_eq_det_submatrix_of_level design ![c, e] hinj himage,
    Matrix.det_fin_two]
  simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, pairMinorAt]
  rw [hsym]
  ring

/-- **THE INCLUSION MARGINAL AT RANK THREE, EVERY SIZE AND EVERY SUBSET.**

    `Σ_{|C| = 3, S ⊆ C} det P[C] = det P[S]`  for every `S` with `|S| ≤ 3` .

One statement carries all three marginals of the determinantal measure: the total at
`S = ∅`, the share at `|S| = 1`, and the pair minor at `|S| = 2`. -/
theorem sum_shadowDeterminant_superset_eq (design : WeightedDesign size 3)
    {S : Finset (Fin size)} (hS : S.card ≤ 3) :
    ∑ C ∈ (Finset.univ : Finset (Fin size)).powersetCard 3,
        (if S ⊆ C then shadowDeterminant design C else 0)
      = shadowDeterminant design S := by
  interval_cases hcard : S.card
  · obtain rfl := Finset.card_eq_zero.mp hcard
    simp only [Finset.empty_subset, ite_true]
    rw [shadowDeterminant_empty, sum_shadowDeterminant_eq_one design]
  · obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp hcard
    simp only [Finset.singleton_subset_iff]
    rw [shadowDeterminant_singleton, sum_shadowDeterminant_mem_eq_diag design c,
      projectionOfDesign_diagonal]
  · obtain ⟨c, e, hce, rfl⟩ := Finset.card_eq_two.mp hcard
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    rw [shadowDeterminant_pair design hce,
      sum_shadowDeterminant_pair_mem_eq_pairMinorAt design hce]
  · have hsub : ∀ C ∈ (Finset.univ : Finset (Fin size)).powersetCard 3, (S ⊆ C) = (C = S) := by
      intro C hC
      have hCcard := (Finset.mem_powersetCard.mp hC).2
      refine propext ⟨fun hle => ?_, ?_⟩
      · exact (Finset.eq_of_subset_of_card_le hle (by rw [hcard, hCcard])).symm
      · rintro rfl
        exact Finset.Subset.refl C
    have hcongr : ∑ C ∈ (Finset.univ : Finset (Fin size)).powersetCard 3,
        (if S ⊆ C then shadowDeterminant design C else 0)
          = ∑ C ∈ (Finset.univ : Finset (Fin size)).powersetCard 3,
              (if C = S then shadowDeterminant design C else 0) :=
      Finset.sum_congr rfl fun C hC => by simp only [hsub C hC]
    rw [hcongr, Finset.sum_ite_eq' ((Finset.univ : Finset (Fin size)).powersetCard 3) S
        (shadowDeterminant design)]
    simp [Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hcard⟩]

end Marginal

/-! ## 7. The row total, and the mean bound it gives -/

/-- The Johnson coefficient over the integers, so that the twenty-by-twenty counts are
kernel evaluations. -/
def johnsonCoeffInt (j : ℕ) : ℤ :=
  216 * (if j = 3 then 1 else 0) - 36 * (j.choose 2 : ℤ) + 6 * (j : ℤ) - 1

theorem johnsonCoeff_eq_cast (j : ℕ) : johnsonCoeff j = (johnsonCoeffInt j : ℝ) := by
  simp only [johnsonCoeff, johnsonCoeffInt]
  split_ifs <;> push_cast <;> ring

/-- The twenty triples. -/
theorem card_uniformTriples : uniformTriples.card = 20 := by decide

/-- **THE ROW TOTAL OF THE JOHNSON MATRIX, over the integers.** -/
theorem sum_johnsonCoeffInt_inter_eq :
    ∀ C ∈ uniformTriples, ∑ T ∈ uniformTriples, johnsonCoeffInt ((C ∩ T).card) = -56 := by
  decide

/-- **THE ROW TOTAL OF THE JOHNSON MATRIX.**  Every row of the Johnson matrix totals
`125 − 25·9 + 5·9 − 1 = −56`, which is `216` times the landed `Gtz.sum_uniformTripleDet`.
This is the eigenvector statement of the CONSTANT vector, at eigenvalue `−7/27`. -/
theorem sum_johnsonCoeff_inter_eq {C : Finset (Fin 6)} (hC : C ∈ uniformTriples) :
    ∑ T ∈ uniformTriples, johnsonCoeff ((C ∩ T).card) = -56 := by
  have hint := sum_johnsonCoeffInt_inter_eq C hC
  have hcast : ∑ T ∈ uniformTriples, johnsonCoeff ((C ∩ T).card)
      = ((∑ T ∈ uniformTriples, johnsonCoeffInt ((C ∩ T).card) : ℤ) : ℝ) := by
    rw [Int.cast_sum]
    exact Finset.sum_congr rfl fun T _ => johnsonCoeff_eq_cast _
  rw [hcast, hint]
  norm_num

/-- **THE MEAN BOUND.**  The twenty gap determinants total `−7/27`, so the largest is at
least the mean `−7/540`.  The bound holds at every `(6,3)` design and needs no field
hypothesis.  It does NOT decide the sign law: the complex trine sits at `−1/108`, which
clears `−7/540` by `7/540`. -/
theorem exists_uniformTripleDet_mean_bound (D : WeightedDesign 6 3) :
    ∃ C ∈ uniformTriples, -(7 / 540 : ℝ) ≤ uniformTripleDet D C := by
  by_contra hbad
  simp only [not_exists, not_and, not_le] at hbad
  have hlt : ∑ C ∈ uniformTriples, uniformTripleDet D C
      < ∑ _C ∈ uniformTriples, -(7 / 540 : ℝ) :=
    Finset.sum_lt_sum_of_nonempty uniformTriples_nonempty fun C hC => hbad C hC
  rw [sum_uniformTripleDet D, Finset.sum_const, card_uniformTriples, nsmul_eq_mul] at hlt
  norm_num at hlt

/-- **THE MEAN BOUND AS A SUPREMUM.** -/
theorem mean_bound_le_sup'_uniformTripleDet (D : WeightedDesign 6 3) :
    -(7 / 540 : ℝ) ≤ uniformTriples.sup' uniformTriples_nonempty (uniformTripleDet D) := by
  obtain ⟨C, hC, hle⟩ := exists_uniformTripleDet_mean_bound D
  exact hle.trans (Finset.le_sup' (uniformTripleDet D) hC)

/-! ## 8. The integral form of the sign law

`N = 6P − 1` is real symmetric with `N² = 4N + 5·1` and `tr N = 12`, so its spectrum is
`5` three times and `−1` three times.  Its three-by-three principal blocks carry `216 D_C`,
so the uniform sign law is ONE statement about such an `N`. -/

/-- The integral chart `N = 6P − 1`, written as six times the uniform gap. -/
noncomputable def integralChart (D : WeightedDesign 6 3) : Matrix (Fin 6) (Fin 6) ℝ :=
  (6 : ℝ) • uniformGap D

/-- The integral chart in its projector form. -/
theorem integralChart_eq_smul_sub_one (D : WeightedDesign 6 3) :
    integralChart D = (6 : ℝ) • projectionOfDesign D - 1 := by
  rw [integralChart, uniformGap, smul_sub, smul_smul]
  norm_num

theorem integralChart_transpose (D : WeightedDesign 6 3) :
    (integralChart D)ᵀ = integralChart D := by
  rw [integralChart, Matrix.transpose_smul, uniformGap_transpose]

/-- **THE QUADRATIC LAW.**  `N² = 4N + 5·1`, which pins the spectrum to `{5, −1}`, three
eigenvalues each.  The engine is the shipped `Gtz.uniformGap_mul_self`. -/
theorem integralChart_mul_self (D : WeightedDesign 6 3) :
    integralChart D * integralChart D = (4 : ℝ) • integralChart D + (5 : ℝ) • 1 := by
  rw [integralChart, Matrix.smul_mul, Matrix.mul_smul, uniformGap_mul_self, smul_smul]
  module

/-- **THE TRACE LAW.**  `tr N = 6 · 2 = 12`. -/
theorem trace_integralChart (D : WeightedDesign 6 3) : (integralChart D).trace = 12 := by
  rw [integralChart, Matrix.trace_smul, trace_uniformGap, smul_eq_mul]
  norm_num

/-- **THE BLOCK DETERMINANT.**  `det N[C] = 216 D_C` at every injective enumeration. -/
theorem det_submatrix_integralChart (D : WeightedDesign 6 3) (pick : Fin 3 → Fin 6) :
    ((integralChart D).submatrix pick pick).det = 216 * (gapBlock D pick).det := by
  have hblock : (integralChart D).submatrix pick pick = (6 : ℝ) • gapBlock D pick := rfl
  rw [hblock, Matrix.det_smul, Fintype.card_fin]
  norm_num

/-- **THE INTEGRAL FORM AT AN EXPLICIT TRIPLE.**  The uniform sign law at `(6,3)` is one
statement about a real symmetric `N` with `N² = 4N + 5·1` and `tr N = 12`: some
three-by-three principal block has a nonnegative determinant.  Over `ℂ` it is FALSE at
the trine, whose twenty blocks give `−2` eighteen times and `−10` twice. -/
theorem det_submatrix_integralChart_triple (D : WeightedDesign 6 3) {a b c : Fin 6}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ((integralChart D).submatrix ![a, b, c] ![a, b, c]).det
      = 216 * uniformTripleDet D {a, b, c} := by
  rw [det_submatrix_integralChart D ![a, b, c],
    uniformTripleDet_triple_eq_det_gapBlock_vecCons D hab hac hbc]

/-! ## 9. The moment identities, and the eigenspaces they reach

The matrix `M` with entries `johnsonCoeff (|C ∩ T|)` lies in the Johnson scheme
`J(6,3)`.  `M/216` has eigenvalues `−7/27` with multiplicity one, `1/6` with five,
`2/3` with nine and `1` with five, and complementation acts with parity `+1`, `−1`,
`+1`, `−1` on them in that order.

* The CONSTANT vector spans the first eigenspace, and
  `Gtz.sum_johnsonCoeff_inter_eq` is its eigenvector identity.
* The one-point functions `T ↦ [c ∈ T] − 1/2` span the second, of dimension five.
  `Gtz.sum_johnsonCoeffInt_inter_mem_eq` gives `M v_c = 36 v_c`, and `36 = 216 · (1/6)`.
* The two-point functions carry the third, of dimension nine.
  `Gtz.sum_johnsonCoeffInt_inter_pair_mem_eq` is the degree-two moment, and the
  eigenvector is `T ↦ [c ∈ T][e ∈ T] − ([c ∈ T] + [e ∈ T])/2 + 3/10` at eigenvalue
  `144 = 216 · (2/3)`.
* The fourth eigenspace, of dimension five at eigenvalue `1`, is NOT reached here.  It
  is the orthogonal complement of the degree-two functions, and its eigenvalue follows
  from `tr M = 20 · 125 = 2500 = −56 + 5·36 + 9·144 + 5·216` and from the other three.
  That last step needs the full spectral decomposition of a twenty-by-twenty matrix,
  which this module does not build.

In the odd-even split of `Gtz/Wave/SignFreeTripleGate.lean`, the two five-dimensional
spaces carry the ODD part `x_C` and the spaces of dimension one and nine carry `−w_C`. -/

/-- **THE DEGREE-ONE MOMENT.**  `Σ_T johnsonCoeff(|C ∩ T|) · [c ∈ T] = 36·[c ∈ C] − 46`.
Subtract half the row total.  That turns this into `M v_c = 36 v_c` for the one-point
function `v_c(T) = [c ∈ T] − 1/2`, so `1/6` is an eigenvalue of `M/216`. -/
theorem sum_johnsonCoeffInt_inter_mem_eq :
    ∀ C ∈ uniformTriples, ∀ c : Fin 6,
      ∑ T ∈ uniformTriples, (if c ∈ T then johnsonCoeffInt ((C ∩ T).card) else 0)
        = 36 * (if c ∈ C then 1 else 0) - 46 := by
  decide

/-- **THE DEGREE-TWO MOMENT.**  For two distinct labels

    `Σ_T johnsonCoeff(|C ∩ T|)·[c ∈ T][e ∈ T] = 144·[c ∈ C][e ∈ C] − 54([c ∈ C] + [e ∈ C]) + 14` .

The eigenvector `T ↦ [c ∈ T][e ∈ T] − ([c ∈ T] + [e ∈ T])/2 + 3/10` sits at `144`, so
`2/3` is an eigenvalue of `M/216`. -/
theorem sum_johnsonCoeffInt_inter_pair_mem_eq :
    ∀ C ∈ uniformTriples, ∀ c : Fin 6, ∀ e : Fin 6, c ≠ e →
      ∑ T ∈ uniformTriples, (if c ∈ T ∧ e ∈ T then johnsonCoeffInt ((C ∩ T).card) else 0)
        = 144 * (if c ∈ C then 1 else 0) * (if e ∈ C then 1 else 0)
          - 54 * ((if c ∈ C then 1 else 0) + (if e ∈ C then 1 else 0)) + 14 := by
  decide

/-- **THE TRACE OF THE JOHNSON MATRIX** is `20 · 125 = 2500`, and the four eigenvalues
of `M` with their multiplicities reproduce it: `−56 + 5·36 + 9·144 + 5·216 = 2500`. -/
theorem trace_johnsonCoeffInt :
    ∑ C ∈ uniformTriples, johnsonCoeffInt ((C ∩ C).card) = 2500 := by
  decide

/-! ## 10. The subset form, the mirror, and the odd-even split

The Johnson matrix commutes with complementation, because `|Cᶜ ∩ Tᶜ| = |C ∩ T|` for two
triples of six labels.  So the Johnson form splits into an EVEN part and an ODD part
under `C ↦ Cᶜ`, and the split is exactly the `x`, `w` split of
`Gtz/Wave/SignFreeTripleGate.lean`: with `N = P[C] − 1/2`,

    `det(P[C] − 1/6) = x − w` ,  `det(5/6 − P[C]) = −x − w` ,
    `x = tr N / 9 + det N` ,  `w = 19/216 − (tr N² + R)/6` ,

so `x` is odd and `w` is even.  The two five-dimensional Johnson eigenspaces, at `1/6`
and at `1`, carry `x`, and the eigenspaces of dimension one and nine, at `−7/27` and at
`2/3`, carry `−w`.  The even total over the twenty triples is `Σ_C w_C = 7/27`. -/

/-- **THE JOHNSON FORM AT AN UNNAMED TRIPLE.**  The explicit-label form transported to
every three-subset of the six labels. -/
theorem uniformTripleDet_eq_sum_johnsonCoeff_of_card (D : WeightedDesign 6 3)
    {C : Finset (Fin 6)} (hC : C.card = 3) :
    216 * uniformTripleDet D C
      = ∑ T ∈ uniformTriples, johnsonCoeff ((C ∩ T).card) * shadowDeterminant D T := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hC
  exact uniformTripleDet_eq_sum_johnsonCoeff D hab hac hbc

/-- **COMPLEMENTATION PRESERVES THE INTERSECTION SIZE** of two triples of six labels,
because `Cᶜ ∩ Tᶜ = (C ∪ T)ᶜ` and the two cards total six. -/
theorem card_inter_compl_compl {C T : Finset (Fin 6)} (hC : C.card = 3) (hT : T.card = 3) :
    (Cᶜ ∩ Tᶜ).card = (C ∩ T).card := by
  have hcompl : Cᶜ ∩ Tᶜ = (C ∪ T)ᶜ := by rw [Finset.compl_union]
  have hunion := Finset.card_union_add_card_inter C T
  rw [hC, hT] at hunion
  have hle : (C ∪ T).card ≤ 6 := by simpa using Finset.card_le_univ (C ∪ T)
  rw [hcompl, Finset.card_compl, Fintype.card_fin]
  omega

/-- Complementation permutes the twenty triples. -/
theorem image_compl_uniformTriples :
    uniformTriples.image (fun T : Finset (Fin 6) => Tᶜ) = uniformTriples := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro T hT
    obtain ⟨S, hS, hcompl⟩ := Finset.mem_image.mp hT
    rw [← hcompl]
    exact compl_mem_uniformTriples hS
  · rw [Finset.card_image_of_injective _ compl_injective]

/-- Every total over the twenty triples is invariant under complementation. -/
theorem sum_uniformTriples_compl (f : Finset (Fin 6) → ℝ) :
    ∑ T ∈ uniformTriples, f Tᶜ = ∑ T ∈ uniformTriples, f T := by
  have himage : ∑ T ∈ uniformTriples.image (fun T : Finset (Fin 6) => Tᶜ), f T
      = ∑ T ∈ uniformTriples, f Tᶜ :=
    Finset.sum_image (fun _ _ _ _ hxy => compl_injective hxy)
  rw [image_compl_uniformTriples] at himage
  exact himage.symm

/-- **THE MIRROR OF THE JOHNSON FORM.**  Read the form at the complementary triple, then
change the index by complementation.  The complement moves onto the Plücker
coordinates. -/
theorem uniformTripleDet_compl_eq_sum_johnsonCoeff (D : WeightedDesign 6 3)
    {C : Finset (Fin 6)} (hC : C ∈ uniformTriples) :
    216 * uniformTripleDet D Cᶜ
      = ∑ T ∈ uniformTriples, johnsonCoeff ((C ∩ T).card) * shadowDeterminant D Tᶜ := by
  have hcompl := uniformTripleDet_eq_sum_johnsonCoeff_of_card D
    (card_compl_three (mem_uniformTriples.mp hC))
  rw [hcompl, ← sum_uniformTriples_compl
    (fun T => johnsonCoeff ((Cᶜ ∩ T).card) * shadowDeterminant D T)]
  refine Finset.sum_congr rfl fun T hT => ?_
  rw [card_inter_compl_compl (mem_uniformTriples.mp hC) (mem_uniformTriples.mp hT)]

/-- **THE EVEN HALF.**  The Johnson form of the mirror sum `D_C + D_{Cᶜ}` reads the EVEN
part of the Plücker vector.  In the `x`, `w` split this is `−2 w_C`. -/
theorem uniformTripleDet_add_compl_eq_sum_johnsonCoeff (D : WeightedDesign 6 3)
    {C : Finset (Fin 6)} (hC : C ∈ uniformTriples) :
    216 * (uniformTripleDet D C + uniformTripleDet D Cᶜ)
      = ∑ T ∈ uniformTriples,
          johnsonCoeff ((C ∩ T).card) * (shadowDeterminant D T + shadowDeterminant D Tᶜ) := by
  rw [mul_add, uniformTripleDet_eq_sum_johnsonCoeff_of_card D (mem_uniformTriples.mp hC),
    uniformTripleDet_compl_eq_sum_johnsonCoeff D hC, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun T _ => (mul_add _ _ _).symm

/-- **THE ODD HALF.**  The Johnson form of the mirror difference `D_C − D_{Cᶜ}` reads the
ODD part of the Plücker vector.  In the `x`, `w` split this is `2 x_C`. -/
theorem uniformTripleDet_sub_compl_eq_sum_johnsonCoeff (D : WeightedDesign 6 3)
    {C : Finset (Fin 6)} (hC : C ∈ uniformTriples) :
    216 * (uniformTripleDet D C - uniformTripleDet D Cᶜ)
      = ∑ T ∈ uniformTriples,
          johnsonCoeff ((C ∩ T).card) * (shadowDeterminant D T - shadowDeterminant D Tᶜ) := by
  rw [mul_sub, uniformTripleDet_eq_sum_johnsonCoeff_of_card D (mem_uniformTriples.mp hC),
    uniformTripleDet_compl_eq_sum_johnsonCoeff D hC, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun T _ => (mul_sub _ _ _).symm

/-- **THE TOTAL, REPROVED THROUGH THE JOHNSON MATRIX.**  The total of the Johnson form
over the twenty triples exchanges the two indices.  The column total is again `−56`, so
the twenty gap determinants add to `−56/216 = −7/27`.  This is a second proof of the shipped
`Gtz.sum_uniformTripleDet`, through the Johnson matrix and the marginals rather than
through a coefficient of `det(1 + X K)`. -/
theorem sum_uniformTripleDet_of_johnson (D : WeightedDesign 6 3) :
    ∑ C ∈ uniformTriples, uniformTripleDet D C = -(7 / 27 : ℝ) := by
  have hone : ∑ T ∈ uniformTriples, shadowDeterminant D T = 1 := by
    rw [uniformTriples_eq_powersetCard]
    exact sum_shadowDeterminant_eq_one D
  have hstep : ∑ C ∈ uniformTriples, 216 * uniformTripleDet D C = -56 := by
    calc ∑ C ∈ uniformTriples, 216 * uniformTripleDet D C
        = ∑ C ∈ uniformTriples, ∑ T ∈ uniformTriples,
            johnsonCoeff ((C ∩ T).card) * shadowDeterminant D T :=
          Finset.sum_congr rfl fun C hC =>
            uniformTripleDet_eq_sum_johnsonCoeff_of_card D (mem_uniformTriples.mp hC)
      _ = ∑ T ∈ uniformTriples, ∑ C ∈ uniformTriples,
            johnsonCoeff ((C ∩ T).card) * shadowDeterminant D T := Finset.sum_comm
      _ = ∑ T ∈ uniformTriples, shadowDeterminant D T * (-56 : ℝ) := by
          refine Finset.sum_congr rfl fun T hT => ?_
          have hrow : ∑ C ∈ uniformTriples, johnsonCoeff ((C ∩ T).card) = -56 := by
            rw [← sum_johnsonCoeff_inter_eq hT]
            exact Finset.sum_congr rfl fun C _ => by rw [Finset.inter_comm]
          rw [← Finset.sum_mul, hrow]
          ring
      _ = (∑ T ∈ uniformTriples, shadowDeterminant D T) * (-56 : ℝ) := (Finset.sum_mul _ _ _).symm
      _ = -56 := by rw [hone]; ring
  rw [← Finset.mul_sum] at hstep
  linarith

/-! ## 11. The sign law in integral form

The uniform sign law asks for a triple with a nonnegative gap determinant.  Through
`Gtz.integralChart` that becomes a statement about a real symmetric matrix with two
scalar constraints and no design inside.  The statement is STRICTLY STRONGER than the
design form, because a real symmetric `N` with `N² = 4N + 5·1` and `tr N = 12` need not
come from a `(6,3)` design without a factorisation step.  The implication that this
section proves runs from the integral form to the design form. -/

/-- **THE INTEGRAL SIGN LAW AT `(6,3)`.**  Every real symmetric six-by-six `N` with
`N² = 4N + 5·1` and `tr N = 12` has a three-by-three principal block of nonnegative
determinant.  The two constraints pin the spectrum to `5` three times and `−1` three
times, so `N = 6P − 1` for a rank-three orthogonal projector `P`.  Over `ℂ` the
statement is FALSE at the trine, whose twenty blocks give `−2` eighteen times and `−10`
twice. -/
def IntegralSignLawSixThree : Prop :=
  ∀ N : Matrix (Fin 6) (Fin 6) ℝ, Nᵀ = N →
    N * N = (4 : ℝ) • N + (5 : ℝ) • 1 → N.trace = 12 →
      ∃ pick : Fin 3 → Fin 6, Function.Injective pick ∧ 0 ≤ (N.submatrix pick pick).det

/-- The image of an injective three-label enumeration is one of the twenty triples. -/
theorem image_mem_uniformTriples {pick : Fin 3 → Fin 6} (hinj : Function.Injective pick) :
    Finset.image pick Finset.univ ∈ uniformTriples := by
  refine mem_uniformTriples.mpr ?_
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- **THE INTEGRAL FORM IMPLIES THE DESIGN FORM.**  If every real symmetric `N` with
`N² = 4N + 5·1` and `tr N = 12` carries a nonnegative block determinant, then every
`(6,3)` design carries a triple with a nonnegative gap determinant. -/
theorem exists_nonneg_uniformTripleDet_of_integralSignLaw
    (hlaw : IntegralSignLawSixThree) (D : WeightedDesign 6 3) :
    ∃ C ∈ uniformTriples, 0 ≤ uniformTripleDet D C := by
  obtain ⟨pick, hinj, hnonneg⟩ := hlaw (integralChart D) (integralChart_transpose D)
    (integralChart_mul_self D) (trace_integralChart D)
  refine ⟨Finset.image pick Finset.univ, image_mem_uniformTriples hinj, ?_⟩
  rw [uniformTripleDet_image_eq_det_gapBlock D hinj]
  rw [det_submatrix_integralChart D pick] at hnonneg
  linarith

/-- **THE INTEGRAL FORM IMPLIES THE SHIPPED PROP.**  `Gtz.UniformDominatorOfNonpositiveDeterminants`
is the last of the three open parts of the landed uniform TOP2 chain, and its hypothesis
region is the boundary `max_C D_C = 0`.  The integral sign law gives it directly, because
a nonnegative determinant among twenty nonpositive ones is a zero determinant at a triple
that the chain then reads. -/
theorem exists_nonneg_of_integralSignLaw_of_forall_nonpos
    (hlaw : IntegralSignLawSixThree) (D : WeightedDesign 6 3)
    (hnonpos : ∀ C ∈ uniformTriples, uniformTripleDet D C ≤ 0) :
    ∃ C ∈ uniformTriples, uniformTripleDet D C = 0 := by
  obtain ⟨C, hC, hge⟩ := exists_nonneg_uniformTripleDet_of_integralSignLaw hlaw D
  exact ⟨C, hC, le_antisymm (hnonpos C hC) hge⟩

/-! ## 12. The fourth Johnson eigenspace

Split the six labels into three pairs and read the sign vector

    `f(T) = ([a₁ ∈ T] − [b₁ ∈ T]) · ([a₂ ∈ T] − [b₂ ∈ T]) · ([a₃ ∈ T] − [b₃ ∈ T])` .

`f` vanishes at every triple that is not a transversal of the matching, and it is `±1`
at the eight transversals.  `M f = 216 f`, so `1` is an eigenvalue of `M/216`, and the
fifteen matchings span exactly the five-dimensional fourth eigenspace.

THE ARITHMETIC BEHIND THE EIGENVALUE.  At a transversal `C` the intersection size with
another transversal counts the pairs on which the two agree, so the sum collapses to
`−m(0) + 3 m(1) − 3 m(2) + m(3) = 1 + 15 + 75 + 125 = 216` with
`m = johnsonCoeff`.  At a non-transversal `C` some pair sits inside `C` or outside it,
the intersection size does not depend on the choice in that pair, and the two signs
cancel.

`Gtz.sum_johnsonCoeffInt_matchingSign` covers EVERY perfect matching, in canonical
order.  Five instances follow, and they are independent.  MEASUREMENT, not a theorem
here: the fifteen matching-sign vectors have rank five over `ℚ`, and the five matchings
`{01|23|45}`, `{01|24|35}`, `{02|13|45}`, `{02|14|35}`, `{03|14|25}` already reach that
rank (`scratchpad/fakecrux/sh1_v3.py`).  The rank computation is a twenty-column linear
algebra fact that this module does not mechanize. -/

/-- The matching-sign vector of three label pairs. -/
def matchingSign (a₁ b₁ a₂ b₂ a₃ b₃ : Fin 6) (T : Finset (Fin 6)) : ℤ :=
  ((if a₁ ∈ T then 1 else 0) - (if b₁ ∈ T then 1 else 0))
    * ((if a₂ ∈ T then 1 else 0) - (if b₂ ∈ T then 1 else 0))
    * ((if a₃ ∈ T then 1 else 0) - (if b₃ ∈ T then 1 else 0))

/-- **THE FOURTH JOHNSON EIGENSPACE.**  `M f = 216 f` for the matching-sign vector of
EVERY perfect matching of the six labels, so `1` is an eigenvalue of `M/216`.  The
matching is given in its canonical order: the first label of each pair is the smaller,
and the first labels increase.  Every perfect matching has exactly one such reading, so
the statement covers all fifteen of them. -/
theorem sum_johnsonCoeffInt_matchingSign :
    ∀ a₁ b₁ a₂ b₂ a₃ b₃ : Fin 6, a₁ < a₂ → a₂ < a₃ → a₁ < b₁ → a₂ < b₂ → a₃ < b₃ →
      ({a₁, b₁, a₂, b₂, a₃, b₃} : Finset (Fin 6)).card = 6 →
      ∀ C ∈ uniformTriples,
        ∑ T ∈ uniformTriples, johnsonCoeffInt ((C ∩ T).card) * matchingSign a₁ b₁ a₂ b₂ a₃ b₃ T
          = 216 * matchingSign a₁ b₁ a₂ b₂ a₃ b₃ C := by
  decide

/-- The fourth eigenspace at the matching `01|23|45`. -/
theorem sum_johnsonCoeffInt_matchingSign_zeroOne :
    ∀ C ∈ uniformTriples,
      ∑ T ∈ uniformTriples, johnsonCoeffInt ((C ∩ T).card) * matchingSign 0 1 2 3 4 5 T
        = 216 * matchingSign 0 1 2 3 4 5 C :=
  sum_johnsonCoeffInt_matchingSign 0 1 2 3 4 5 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

/-- The fourth eigenspace at the matching `01|24|35`. -/
theorem sum_johnsonCoeffInt_matchingSign_zeroOneTwoFour :
    ∀ C ∈ uniformTriples,
      ∑ T ∈ uniformTriples, johnsonCoeffInt ((C ∩ T).card) * matchingSign 0 1 2 4 3 5 T
        = 216 * matchingSign 0 1 2 4 3 5 C :=
  sum_johnsonCoeffInt_matchingSign 0 1 2 4 3 5 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

/-- The fourth eigenspace at the matching `02|13|45`. -/
theorem sum_johnsonCoeffInt_matchingSign_zeroTwo :
    ∀ C ∈ uniformTriples,
      ∑ T ∈ uniformTriples, johnsonCoeffInt ((C ∩ T).card) * matchingSign 0 2 1 3 4 5 T
        = 216 * matchingSign 0 2 1 3 4 5 C :=
  sum_johnsonCoeffInt_matchingSign 0 2 1 3 4 5 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

/-- The fourth eigenspace at the matching `02|14|35`. -/
theorem sum_johnsonCoeffInt_matchingSign_zeroTwoOneFour :
    ∀ C ∈ uniformTriples,
      ∑ T ∈ uniformTriples, johnsonCoeffInt ((C ∩ T).card) * matchingSign 0 2 1 4 3 5 T
        = 216 * matchingSign 0 2 1 4 3 5 C :=
  sum_johnsonCoeffInt_matchingSign 0 2 1 4 3 5 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

/-- The fourth eigenspace at the matching `03|14|25`.  These five matchings already span
the whole eigenspace. -/
theorem sum_johnsonCoeffInt_matchingSign_zeroThree :
    ∀ C ∈ uniformTriples,
      ∑ T ∈ uniformTriples, johnsonCoeffInt ((C ∩ T).card) * matchingSign 0 3 1 4 2 5 T
        = 216 * matchingSign 0 3 1 4 2 5 C :=
  sum_johnsonCoeffInt_matchingSign 0 3 1 4 2 5 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

/-- **THE MATCHING-SIGN VECTOR IS ODD** under complementation, which places the fourth
eigenspace beside the second in the odd-even split. -/
theorem matchingSign_compl :
    ∀ T ∈ uniformTriples, matchingSign 0 1 2 3 4 5 Tᶜ = -matchingSign 0 1 2 3 4 5 T := by
  decide

end Gtz
