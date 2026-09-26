/-
# The four signs of the parallel wall: the count laws of the two-low completions

At the uniform weight `1/6` a `(6,3)` design is a rank-three projector `P` on `ℝ^6`, the gap
of a triple is `K[C] = P[C] - (1/6) 1`, and a triple is TWO-LOW when `det K[C] > 0` and `C`
does not dominate.  `Gtz/Reduction/UniformTwoLowBricks.lean` shows that at a PARALLEL PAIR
`{a,b}` domination is impossible, so the four triples through the pair carry no information
beyond the sign of one `2 x 2` determinant each:

    `det K[{a,b,x}] = -(1/6) det R_x`,
    `det R_x = (σ - 1/6)(s_x - 1/6) - (P_ax² + P_bx²)`,   `σ = s_a + s_b`.

This module lands the arithmetic of THOSE FOUR SIGNS.  Every statement is a consequence of
the landed wall sum `∑_x det K[{a,b,x}] = 7/108 - σ/4`, the projector bound `s_i ≤ 1`, and
the trace `∑_i s_i = 3`.  No conjecture and no search appears.

## The upper cap on one completion

`Gtz.wall_completion_det_ge`: at `σ ≥ 1/6` every completion has
`det K[{a,b,x}] ≥ -(5/36)(σ - 1/6)`.  The proof is two signs: `(σ - 1/6)(s_x - 1) ≤ 0`
because `s_x ≤ 1`, and `P_ax² + P_bx² ≥ 0`.  In the merged reading this is
`det R_x ≤ (5/6)(σ - 1/6)`, the mirror of the landed lower cap `det R_x ≥ -5/36`.

## The count laws

Against the wall sum the cap gives one threshold for each count of two-low completions.

* FOUR two-low forces `σ < 7/27`.  This is the landed `7/27` law, restated here only as the
  equality case `Gtz.wall_completion_det_eq_zero_of_seven_div_27`: at `σ = 7/27` no completion
  determinant is negative only if ALL FOUR ARE ZERO.
* THREE two-low forces `σ < 3/8`: `Gtz.merged_share_lt_three_div_eight_of_erase_pos`.
* TWO two-low forces nothing, because the cap gives `7/108 - σ/4 > -(5/18)(σ - 1/6)`, which
  holds at every `σ`.  So the binding case of U on the wall is exactly the case of TWO
  two-low completions, in agreement with every measurement of its extremal.

Below `1/6` the law runs the other way.  `det K[{a,b,x}] ≤ 0` at `σ < 1/6` forces
`s_x ≤ 1/6`, and two such completions contradict `∑_i s_i = 3`, so

    `Gtz.wall_completion_det_pos_of_ne_of_merged_share_lt_sixth`:
    at `σ < 1/6` AT MOST ONE completion has a nonpositive determinant,
    so AT LEAST THREE of the four completions are two-low.

BOTH THRESHOLDS ARE SHARP, and neither is attained.  At `p = q = (1/4,1/4,1/4,1/4)` in the
simplex coordinates of the wall the four criteria are equalities at `σ = 7/27`, and at
`σ = 7/27 - 10⁻⁴` all four determinants are `+6.25·10⁻⁶`.  A one-parameter family carries
three strictly two-low completions at every `σ < 3/8`, with the three determinants
`+2.89·10⁻⁹`, `+1.45·10⁻⁹`, `+1.45·10⁻⁹` at `σ = 0.374999947917`.  The count floor below
`1/6` is sharp too: the count is exactly three at 36921 of 351704 sampled wall designs.

## The split identity

At a parallel pair the twelve triples that carry exactly one atom of the pair come in six
pairs, and each pair obeys

    `Gtz.wall_split_identity`:
    `s_b · det K[{a,x,y}] - s_a · det K[{b,x,y}] = (1/6)(s_a - s_b) · det K[{x,y}]`.

The proof is three products of the landed row relations, with no nonvanishing hypothesis.
The corollary `Gtz.det_gapBlock_eq_of_equal_shares` says that AT AN EQUAL-SHARE PARALLEL PAIR
the two triples over each completion pair have the SAME determinant.  This is the mechanism
behind the equal shares measured at every recorded extremal of U: the eight determinants that
do not meet the pair in exactly one atom do not see the split at all, and each of the six
mixed pairs is a pair of values of one affine function of the split at the two points
`s_a` and `s_b`, whose maximum over a fixed sum is least at the midpoint.

## The simplex form of the wall, recorded and not mechanised

Write `p_x = c_x² / (1 - σ)` for the squared pair-line coordinate and `q_x = ŵ_x²` for the
squared entry of the unit vector that completes the pair line inside the kernel of the
perpendicular Gram.  Then `D_x = 1 - p_x - q_x` is the squared perpendicular length of the
completion, both `p` and `q` run over the simplex of four nonnegative numbers that sum to
one, and for `σ > 1/6`

    `x` is two-low  ⟺  `6 q_x + L p_x > 5`,   `L = 30 σ / (6 σ - 1) ≥ 6`,

while `∑_x (6 q_x + L p_x) = 6 + L` exactly.  So `k` two-low completions force `5k < 6 + L`,
which is `σ < 7/27` at `k = 4`, `σ < 3/8` at `k = 3`, and nothing at `k = 2`.  The criterion
agreed with the direct eigenvalue classification at every one of 178999 sampled wall designs.
The chart proofs below are the same three statements without the simplex coordinates.
-/
import Mathlib
import Gtz.Reduction.UniformTwoLowBricks
import Gtz.Ties.AllTied

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

/-! ## 1. The upper cap on one wall completion -/

/-- **THE UPPER CAP ON A WALL COMPLETION.**  At a parallel pair of merged share
`σ = s_a + s_b` at least `1/6`, every completion obeys

    `det K[{a,b,x}] ≥ -(5/36) (σ - 1/6)`,

in the merged reading `det R_x ≤ (5/6)(σ - 1/6)`.

The two inputs are the projector bound `s_x ≤ 1` of `Gtz.projectionDiagonal_le_one`, which
makes `(σ - 1/6)(s_x - 1) ≤ 0`, and the nonnegativity of the two squared pairings.  This is
the mirror of the landed lower cap `Gtz.wall_two_by_two_det_ge`, and it is the only extra
ingredient that the count laws need. -/
theorem wall_completion_det_ge (D : WeightedDesign 6 3) {a b x : Fin 6}
    (hab : a ≠ b) (hax : a ≠ x) (hbx : b ≠ x)
    (hwall : projectionOfDesign D a b * projectionOfDesign D a b
      = projectionOfDesign D a a * projectionOfDesign D b b)
    (hrow1 : projectionOfDesign D a x * projectionOfDesign D b b
      = projectionOfDesign D a b * projectionOfDesign D b x)
    (hrow2 : projectionOfDesign D b x * projectionOfDesign D a a
      = projectionOfDesign D a b * projectionOfDesign D a x)
    (hsigma : (1 / 6 : ℝ) ≤ projectionOfDesign D a a + projectionOfDesign D b b) :
    -(5 / 36) * (projectionOfDesign D a a + projectionOfDesign D b b - 1 / 6)
      ≤ (gapBlock D ![a, b, x]).det := by
  rw [det_gapBlock_wall D hab hax hbx hwall hrow1 hrow2]
  have hx := projectionDiagonal_le_one D x
  nlinarith [sq_nonneg (projectionOfDesign D a x), sq_nonneg (projectionOfDesign D b x),
    mul_nonneg (sub_nonneg.mpr hsigma) (sub_nonneg.mpr hx)]

/-- The same cap with the row relations produced from one vanishing combination of the two
scaled frame rows, which is the form that a parallel pair supplies directly. -/
theorem wall_completion_det_ge_of_row_relation (D : WeightedDesign 6 3) {a b x : Fin 6}
    {α β : ℝ} (hab : a ≠ b) (hax : a ≠ x) (hbx : b ≠ x) (hne : α ≠ 0 ∨ β ≠ 0)
    (hrel : ∀ coord : Fin 3,
      α * scaledAtomRows D a coord + β * scaledAtomRows D b coord = 0)
    (hsigma : (1 / 6 : ℝ) ≤ projectionOfDesign D a a + projectionOfDesign D b b) :
    -(5 / 36) * (projectionOfDesign D a a + projectionOfDesign D b b - 1 / 6)
      ≤ (gapBlock D ![a, b, x]).det := by
  obtain ⟨hwall, hrows⟩ := wall_hypotheses_of_row_relation D hne hrel
  exact wall_completion_det_ge D hab hax hbx hwall (hrows x).1 (hrows x).2 hsigma

/-! ## 2. The count laws of the two-low completions -/

/-- The four completions of a pair, as a `Finset` of cardinality four. -/
theorem card_compl_pair {a b : Fin 6} (hab : a ≠ b) :
    (({a, b} : Finset (Fin 6))ᶜ).card = 4 := by
  rw [Finset.card_compl, Finset.card_pair hab]
  simp

/-- **THREE TWO-LOW COMPLETIONS FORCE `σ < 3/8`.**  If every completion of a parallel pair
except possibly one has a positive gap determinant, the merged share of the pair is below
`3/8`.

The proof is the landed wall sum `∑_x det K[{a,b,x}] = 7/108 - σ/4` against the upper cap on
the excepted completion: three positive terms and one term at least `-(5/36)(σ - 1/6)` force
`7/108 - σ/4 > -(5/36)(σ - 1/6)`, which is `σ < 3/8`.  Below `1/6` the conclusion is free.

SHARP AND NOT ATTAINED.  The family `p_1 = (5 + η)/L`, `q_1 = 0`, `p_2 = p_3 = (1 - p_1)/2`,
`q_2 = q_3 = 1/2`, `p_4 = q_4 = 0` with `η = (L - 9)/2` carries three strictly two-low
completions at every `L > 9`, that is at every `σ < 3/8`.  At `σ = 0.374999947917` the three
determinants are `+2.894·10⁻⁹`, `+1.447·10⁻⁹`, `+1.447·10⁻⁹`. -/
theorem merged_share_lt_three_div_eight_of_erase_pos (D : WeightedDesign 6 3) {a b : Fin 6}
    {α β : ℝ} (hab : a ≠ b) (hne : α ≠ 0 ∨ β ≠ 0)
    (hrel : ∀ coord : Fin 3,
      α * scaledAtomRows D a coord + β * scaledAtomRows D b coord = 0)
    {w : Fin 6} (hw : w ∈ ({a, b} : Finset (Fin 6))ᶜ)
    (hpos : ∀ x ∈ (({a, b} : Finset (Fin 6))ᶜ).erase w, 0 < (gapBlock D ![a, b, x]).det) :
    projectionOfDesign D a a + projectionOfDesign D b b < 3 / 8 := by
  by_cases hsigma : projectionOfDesign D a a + projectionOfDesign D b b < 1 / 6
  · linarith
  push Not at hsigma
  have haw : a ≠ w := by
    intro h
    exact (Finset.mem_compl.mp hw) (by rw [← h]; exact Finset.mem_insert_self a _)
  have hbw : b ≠ w := by
    intro h
    refine (Finset.mem_compl.mp hw) ?_
    rw [← h]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  have hcap := wall_completion_det_ge_of_row_relation D hab haw hbw hne hrel hsigma
  have hsum := sum_compl_det_gapBlock_wall D hab
    (wall_hypotheses_of_row_relation D hne hrel).1
  have hsplit : ∑ x ∈ ({a, b} : Finset (Fin 6))ᶜ, (gapBlock D ![a, b, x]).det
      = (gapBlock D ![a, b, w]).det
        + ∑ x ∈ (({a, b} : Finset (Fin 6))ᶜ).erase w, (gapBlock D ![a, b, x]).det :=
    (Finset.add_sum_erase _ _ hw).symm
  have hrestpos : 0 < ∑ x ∈ (({a, b} : Finset (Fin 6))ᶜ).erase w,
      (gapBlock D ![a, b, x]).det := by
    refine Finset.sum_pos hpos (Finset.card_pos.mp ?_)
    have := card_compl_pair hab
    rw [Finset.card_erase_of_mem hw, this]
    omega
  have hkey : (gapBlock D ![a, b, w]).det
      + ∑ x ∈ (({a, b} : Finset (Fin 6))ᶜ).erase w, (gapBlock D ![a, b, x]).det
      = 7 / 108 - (projectionOfDesign D a a + projectionOfDesign D b b) / 4 := by
    rw [← hsplit]
    exact hsum
  linarith

/-- **THE EQUALITY CASE OF THE `7/27` LAW.**  At a parallel pair of merged share exactly
`7/27`, if no completion has a negative gap determinant then EVERY completion determinant is
zero.

The wall sum is `7/108 - σ/4`, which vanishes exactly at `σ = 7/27`.  Four nonnegative terms
with sum zero are all zero.

SHARP.  In the simplex coordinates the equality point `p = q = (1/4,1/4,1/4,1/4)` realises it
at `D_x = 1/2` for every completion, and at `σ = 7/27 - 10⁻⁴` the same point carries four
strictly two-low completions with determinants `+6.25·10⁻⁶` each.  So the landed strict law
`Gtz.merged_share_lt_seven_div_27_of_forall_twoLow` has a supremum that is not attained, and
its boundary is this equality family. -/
theorem wall_completion_det_eq_zero_of_seven_div_27 (D : WeightedDesign 6 3) {a b : Fin 6}
    (hab : a ≠ b)
    (hwall : projectionOfDesign D a b * projectionOfDesign D a b
      = projectionOfDesign D a a * projectionOfDesign D b b)
    (hshare : projectionOfDesign D a a + projectionOfDesign D b b = 7 / 27)
    (hnonneg : ∀ x ∈ ({a, b} : Finset (Fin 6))ᶜ, 0 ≤ (gapBlock D ![a, b, x]).det)
    {x : Fin 6} (hx : x ∈ ({a, b} : Finset (Fin 6))ᶜ) :
    (gapBlock D ![a, b, x]).det = 0 := by
  have hsum := sum_compl_det_gapBlock_wall D hab hwall
  have hzero : ∑ z ∈ ({a, b} : Finset (Fin 6))ᶜ, (gapBlock D ![a, b, z]).det = 0 := by
    rw [hsum, hshare]
    norm_num
  exact (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hzero x hx

/-! ## 3. The count floor below one sixth -/

/-- A completion with a nonpositive gap determinant at a merged share below `1/6` has a small
share.  The wall block form makes `det K ≤ 0` the same as `det R_x ≥ 0`, and with
`σ - 1/6 < 0` and `P_ax² + P_bx² ≥ 0` that forces `s_x ≤ 1/6`. -/
theorem share_le_sixth_of_wall_det_nonpos (D : WeightedDesign 6 3) {a b x : Fin 6}
    (hab : a ≠ b) (hax : a ≠ x) (hbx : b ≠ x)
    (hwall : projectionOfDesign D a b * projectionOfDesign D a b
      = projectionOfDesign D a a * projectionOfDesign D b b)
    (hrow1 : projectionOfDesign D a x * projectionOfDesign D b b
      = projectionOfDesign D a b * projectionOfDesign D b x)
    (hrow2 : projectionOfDesign D b x * projectionOfDesign D a a
      = projectionOfDesign D a b * projectionOfDesign D a x)
    (hsigma : projectionOfDesign D a a + projectionOfDesign D b b < 1 / 6)
    (hdet : (gapBlock D ![a, b, x]).det ≤ 0) :
    projectionOfDesign D x x ≤ 1 / 6 := by
  rw [det_gapBlock_wall D hab hax hbx hwall hrow1 hrow2] at hdet
  nlinarith [sq_nonneg (projectionOfDesign D a x), sq_nonneg (projectionOfDesign D b x)]

/-- The shares of the six atoms add to three.  This is `Gtz.sum_uniformGap_diag` read in
projection units. -/
theorem sum_projection_diag (D : WeightedDesign 6 3) :
    ∑ i : Fin 6, projectionOfDesign D i i = 3 := by
  have h := sum_uniformGap_diag D
  have hentry : ∀ i : Fin 6, uniformGap D i i = projectionOfDesign D i i - 1 / 6 :=
    uniformGap_diag D
  rw [Finset.sum_congr rfl fun i _ => hentry i, Finset.sum_sub_distrib] at h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  linarith

/-- The shares of four distinct atoms are at most the total minus one, because the two
remaining shares are at most one each. -/
theorem sum_four_shares_le (D : WeightedDesign 6 3) {a b x y : Fin 6}
    (hab : a ≠ b) (hax : a ≠ x) (hay : a ≠ y) (hbx : b ≠ x) (hby : b ≠ y) (hxy : x ≠ y) :
    projectionOfDesign D a a + projectionOfDesign D b b + projectionOfDesign D x x
      + projectionOfDesign D y y ≥ 1 := by
  classical
  set S : Finset (Fin 6) := {a, b, x, y} with hS
  have hcard : S.card = 4 := by
    rw [hS]
    rw [Finset.card_insert_of_notMem (by simp [hab, hax, hay]),
      Finset.card_insert_of_notMem (by simp [hbx, hby]),
      Finset.card_insert_of_notMem (by simp [hxy]), Finset.card_singleton]
  have hsplit : ∑ i : Fin 6, projectionOfDesign D i i
      = ∑ i ∈ S, projectionOfDesign D i i + ∑ i ∈ Sᶜ, projectionOfDesign D i i :=
    (Finset.sum_add_sum_compl S _).symm
  have hcompl : Sᶜ.card = 2 := by
    rw [Finset.card_compl, hcard]
    simp
  have hbound : ∑ i ∈ Sᶜ, projectionOfDesign D i i ≤ 2 := by
    calc ∑ i ∈ Sᶜ, projectionOfDesign D i i
        ≤ ∑ _i ∈ Sᶜ, (1 : ℝ) := Finset.sum_le_sum fun i _ => projectionDiagonal_le_one D i
      _ = 2 := by rw [Finset.sum_const, hcompl]; norm_num
  have hin : ∑ i ∈ S, projectionOfDesign D i i
      = projectionOfDesign D a a + projectionOfDesign D b b + projectionOfDesign D x x
        + projectionOfDesign D y y := by
    rw [hS]
    rw [Finset.sum_insert (by simp [hab, hax, hay]), Finset.sum_insert (by simp [hbx, hby]),
      Finset.sum_insert (by simp [hxy]), Finset.sum_singleton]
    ring
  rw [sum_projection_diag D, hin] at hsplit
  linarith

/-- **THE COUNT FLOOR BELOW ONE SIXTH.**  At a parallel pair whose merged share is below
`1/6`, AT MOST ONE completion has a nonpositive gap determinant.  So at least three of the
four completions are two-low, because domination is impossible on the wall.

The proof is a share count.  A nonpositive determinant forces `s_x ≤ 1/6`, so two of them
give `s_a + s_b + s_x + s_y < 1/6 + 1/6 + 1/6 = 1/2`, while the other two shares are at most
one each and the six shares add to three.

SHARP.  On 351704 sampled wall designs with `σ < 1/6` the count of two-low completions is
three at 36921 and four at 314783, and never below three. -/
theorem wall_completion_det_pos_of_ne_of_merged_share_lt_sixth (D : WeightedDesign 6 3)
    {a b x y : Fin 6} (hab : a ≠ b) (hax : a ≠ x) (hbx : b ≠ x) (hay : a ≠ y) (hby : b ≠ y)
    (hxy : x ≠ y)
    (hwall : projectionOfDesign D a b * projectionOfDesign D a b
      = projectionOfDesign D a a * projectionOfDesign D b b)
    (hrowx1 : projectionOfDesign D a x * projectionOfDesign D b b
      = projectionOfDesign D a b * projectionOfDesign D b x)
    (hrowx2 : projectionOfDesign D b x * projectionOfDesign D a a
      = projectionOfDesign D a b * projectionOfDesign D a x)
    (hrowy1 : projectionOfDesign D a y * projectionOfDesign D b b
      = projectionOfDesign D a b * projectionOfDesign D b y)
    (hrowy2 : projectionOfDesign D b y * projectionOfDesign D a a
      = projectionOfDesign D a b * projectionOfDesign D a y)
    (hsigma : projectionOfDesign D a a + projectionOfDesign D b b < 1 / 6)
    (hx : (gapBlock D ![a, b, x]).det ≤ 0) (hy : (gapBlock D ![a, b, y]).det ≤ 0) :
    False := by
  have hsx := share_le_sixth_of_wall_det_nonpos D hab hax hbx hwall hrowx1 hrowx2 hsigma hx
  have hsy := share_le_sixth_of_wall_det_nonpos D hab hay hby hwall hrowy1 hrowy2 hsigma hy
  have hfour := sum_four_shares_le D hab hax hay hbx hby hxy
  linarith

/-- The count floor with the row relations produced from one vanishing combination of the two
scaled frame rows.  At a parallel pair of merged share below `1/6` no two completions have a
nonpositive gap determinant. -/
theorem wall_two_nonpos_false_of_row_relation (D : WeightedDesign 6 3) {a b x y : Fin 6}
    {α β : ℝ} (hab : a ≠ b) (hax : a ≠ x) (hbx : b ≠ x) (hay : a ≠ y) (hby : b ≠ y)
    (hxy : x ≠ y) (hne : α ≠ 0 ∨ β ≠ 0)
    (hrel : ∀ coord : Fin 3,
      α * scaledAtomRows D a coord + β * scaledAtomRows D b coord = 0)
    (hsigma : projectionOfDesign D a a + projectionOfDesign D b b < 1 / 6)
    (hx : (gapBlock D ![a, b, x]).det ≤ 0) (hy : (gapBlock D ![a, b, y]).det ≤ 0) :
    False := by
  obtain ⟨hwall, hrows⟩ := wall_hypotheses_of_row_relation D hne hrel
  exact wall_completion_det_pos_of_ne_of_merged_share_lt_sixth D hab hax hbx hay hby hxy
    hwall (hrows x).1 (hrows x).2 (hrows y).1 (hrows y).2 hsigma hx hy

/-- **THE COUNT FLOOR IN TWO-LOW FORM.**  At a parallel pair of merged share below `1/6`, at
most one of any two distinct completions fails to be two-low.  Domination is impossible on
the wall, so a nonpositive determinant is the only alternative to two-lowness. -/
theorem isTwoLow_or_isTwoLow_of_merged_share_lt_sixth (D : WeightedDesign 6 3)
    (huniform : ∀ c, D.weight c = 1 / 6) {a b x y : Fin 6} {α β : ℝ}
    (hab : a ≠ b) (hax : a ≠ x) (hbx : b ≠ x) (hay : a ≠ y) (hby : b ≠ y) (hxy : x ≠ y)
    (hne : α ≠ 0 ∨ β ≠ 0)
    (hrel : ∀ coord : Fin 3,
      α * scaledAtomRows D a coord + β * scaledAtomRows D b coord = 0)
    (hsigma : projectionOfDesign D a a + projectionOfDesign D b b < 1 / 6) :
    IsTwoLow D {a, b, x} ∨ IsTwoLow D {a, b, y} := by
  rcases isTwoLow_or_uniformTripleDet_nonpos_wall D huniform hab hax hbx hne hrel with hxl | hxn
  · exact Or.inl hxl
  rcases isTwoLow_or_uniformTripleDet_nonpos_wall D huniform hab hay hby hne hrel with hyl | hyn
  · exact Or.inr hyl
  rw [uniformTripleDet_triple_eq_det_gapBlock_vecCons D hab hax hbx] at hxn
  rw [uniformTripleDet_triple_eq_det_gapBlock_vecCons D hab hay hby] at hyn
  exact absurd (wall_two_nonpos_false_of_row_relation D hab hax hbx hay hby hxy hne hrel
    hsigma hxn hyn) not_false

/-! ## 4. The split identity of the twelve mixed triples -/

/-- The three merged products of a parallel pair.  Each one is a single product of the two
landed row relations, and none of them needs a nonvanishing hypothesis. -/
theorem wall_mixed_products (D : WeightedDesign 6 3) {a b : Fin 6}
    (hrows : ∀ z : Fin 6, projectionOfDesign D a z * projectionOfDesign D b b
        = projectionOfDesign D a b * projectionOfDesign D b z
      ∧ projectionOfDesign D b z * projectionOfDesign D a a
        = projectionOfDesign D a b * projectionOfDesign D a z) (x y : Fin 6) :
    projectionOfDesign D a x * projectionOfDesign D a y * projectionOfDesign D b b
      = projectionOfDesign D b x * projectionOfDesign D b y * projectionOfDesign D a a := by
  have h1 := (hrows x).1
  have h2 := (hrows y).2
  calc projectionOfDesign D a x * projectionOfDesign D a y * projectionOfDesign D b b
      = projectionOfDesign D a y * (projectionOfDesign D a x * projectionOfDesign D b b) := by
        ring
    _ = projectionOfDesign D a y * (projectionOfDesign D a b * projectionOfDesign D b x) := by
        rw [h1]
    _ = projectionOfDesign D b x * (projectionOfDesign D a b * projectionOfDesign D a y) := by
        ring
    _ = projectionOfDesign D b x * (projectionOfDesign D b y * projectionOfDesign D a a) := by
        rw [h2]
    _ = projectionOfDesign D b x * projectionOfDesign D b y * projectionOfDesign D a a := by
        ring

/-- **THE SPLIT IDENTITY.**  At a parallel pair `{a,b}` and any two further atoms `x`, `y`,

    `s_b · det K[{a,x,y}] - s_a · det K[{b,x,y}] = (1/6)(s_a - s_b) · det K[{x,y}]`.

The twelve triples that meet the pair in exactly one atom therefore see the split of the
merged share ONLY through this one antisymmetric relation.  The proof is the general `3 x 3`
expansion of `Gtz.det_gapBlock_vecCons_expand` together with three products of the landed row
relations, and it needs no nonvanishing hypothesis anywhere. -/
theorem wall_split_identity (D : WeightedDesign 6 3) {a b x y : Fin 6}
    (hax : a ≠ x) (hay : a ≠ y) (hbx : b ≠ x) (hby : b ≠ y)
    (hrows : ∀ z : Fin 6, projectionOfDesign D a z * projectionOfDesign D b b
        = projectionOfDesign D a b * projectionOfDesign D b z
      ∧ projectionOfDesign D b z * projectionOfDesign D a a
        = projectionOfDesign D a b * projectionOfDesign D a z) :
    projectionOfDesign D b b * (gapBlock D ![a, x, y]).det
        - projectionOfDesign D a a * (gapBlock D ![b, x, y]).det
      = 1 / 6 * (projectionOfDesign D a a - projectionOfDesign D b b)
        * (uniformGap D x x * uniformGap D y y - uniformGap D x y * uniformGap D x y) := by
  have hexa := det_gapBlock_vecCons_expand D a x y
  have hexb := det_gapBlock_vecCons_expand D b x y
  have hda := uniformGap_diag D a
  have hdb := uniformGap_diag D b
  have hoax := uniformGap_offDiag D hax
  have hoay := uniformGap_offDiag D hay
  have hobx := uniformGap_offDiag D hbx
  have hoby := uniformGap_offDiag D hby
  have hsq : projectionOfDesign D a x * projectionOfDesign D a x * projectionOfDesign D b b
      = projectionOfDesign D b x * projectionOfDesign D b x * projectionOfDesign D a a :=
    wall_mixed_products D hrows x x
  have hsqy : projectionOfDesign D a y * projectionOfDesign D a y * projectionOfDesign D b b
      = projectionOfDesign D b y * projectionOfDesign D b y * projectionOfDesign D a a :=
    wall_mixed_products D hrows y y
  have hcross := wall_mixed_products D hrows x y
  rw [hexa, hexb, hda, hdb, hoax, hoay, hobx, hoby]
  linear_combination (-(uniformGap D y y)) * hsq - (uniformGap D x x) * hsqy
    + 2 * (uniformGap D x y) * hcross

/-- **EQUAL SHARES EQUALISE THE MIXED TRIPLES.**  At a parallel pair whose two shares agree
and are not zero, the two triples over each pair of further atoms have the same gap
determinant.

This is the mechanism behind the equal shares measured at every recorded extremal of U on the
wall.  The eight determinants that do not meet the pair in exactly one atom do not depend on
the split at all, and each of the six mixed pairs is a pair of values of ONE affine function
of the split, so the larger of the two is least when the two shares agree. -/
theorem det_gapBlock_eq_of_equal_shares (D : WeightedDesign 6 3) {a b x y : Fin 6}
    (hax : a ≠ x) (hay : a ≠ y) (hbx : b ≠ x) (hby : b ≠ y)
    (hrows : ∀ z : Fin 6, projectionOfDesign D a z * projectionOfDesign D b b
        = projectionOfDesign D a b * projectionOfDesign D b z
      ∧ projectionOfDesign D b z * projectionOfDesign D a a
        = projectionOfDesign D a b * projectionOfDesign D a z)
    (hshare : projectionOfDesign D a a = projectionOfDesign D b b)
    (hpos : projectionOfDesign D a a ≠ 0) :
    (gapBlock D ![a, x, y]).det = (gapBlock D ![b, x, y]).det := by
  have hid := wall_split_identity D hax hay hbx hby hrows
  rw [← hshare] at hid
  have hzero : projectionOfDesign D a a
      * ((gapBlock D ![a, x, y]).det - (gapBlock D ![b, x, y]).det) = 0 := by
    linear_combination hid
  rcases mul_eq_zero.mp hzero with h | h
  · exact absurd h hpos
  · linarith [sub_eq_zero.mp h]

/-! ## 5. The collinear corner

THE EXTREME CORNER OF THE WALL.  In the simplex coordinates the corner `D_x = D_y = 0`,
`D_z = D_w = 1` forces `c_z = c_w = 0`, because `s_z = D_z + c_z^2` and the projector bound
gives `s_z ≤ 1`.  So the corner is exactly the design with FOUR COLLINEAR ATOMS of squared
lengths `t_1, ..., t_4` that add to one, and two further atoms that are orthonormal and
orthogonal to the line.  Its chart is `g gᵀ` on the four collinear labels and the identity on
the other two, and its twenty gap determinants split into three families in closed form.  -/

/-- **THE COLLINEAR CORNER, IN CHART FORM.**  Four atoms `line 0, ..., line 3` on one line of
squared lengths `g p * g p`, and two further atoms `z`, `w` that are orthonormal and
orthogonal to the line.  The chart of such a design is `g gᵀ` on the line labels and the
identity on `{z, w}`. -/
structure IsCollinearCorner (D : WeightedDesign 6 3) (line : Fin 4 → Fin 6) (z w : Fin 6)
    (g : Fin 4 → ℝ) : Prop where
  /-- The four line labels are distinct. -/
  inj : Function.Injective line
  /-- No line label is `z`. -/
  ne_z : ∀ p, line p ≠ z
  /-- No line label is `w`. -/
  ne_w : ∀ p, line p ≠ w
  /-- The two further labels are distinct. -/
  zw : z ≠ w
  /-- The chart on the line is the outer square of `g`. -/
  onLine : ∀ p q, projectionOfDesign D (line p) (line q) = g p * g q
  /-- The line is orthogonal to `z`. -/
  offZ : ∀ p, projectionOfDesign D (line p) z = 0
  /-- The line is orthogonal to `w`. -/
  offW : ∀ p, projectionOfDesign D (line p) w = 0
  /-- The atom `z` is a unit vector. -/
  chartZZ : projectionOfDesign D z z = 1
  /-- The atom `w` is a unit vector. -/
  chartWW : projectionOfDesign D w w = 1
  /-- The atoms `z` and `w` are orthogonal. -/
  chartZW : projectionOfDesign D z w = 0

namespace IsCollinearCorner

variable {D : WeightedDesign 6 3} {line : Fin 4 → Fin 6} {z w : Fin 6} {g : Fin 4 → ℝ}

/-- The gap diagonal at a line label. -/
theorem gap_line_diag (h : IsCollinearCorner D line z w g) (p : Fin 4) :
    uniformGap D (line p) (line p) = g p * g p - 1 / 6 := by
  rw [uniformGap_diag, h.onLine p p]

/-- The gap entry of two distinct line labels. -/
theorem gap_line_offDiag (h : IsCollinearCorner D line z w g) {p q : Fin 4} (hpq : p ≠ q) :
    uniformGap D (line p) (line q) = g p * g q := by
  rw [uniformGap_offDiag D (fun hcon => hpq (h.inj hcon)), h.onLine p q]

/-- The gap entry of a line label and `z`. -/
theorem gap_line_z (h : IsCollinearCorner D line z w g) (p : Fin 4) :
    uniformGap D (line p) z = 0 := by
  rw [uniformGap_offDiag D (h.ne_z p), h.offZ p]

/-- The gap entry of a line label and `w`. -/
theorem gap_line_w (h : IsCollinearCorner D line z w g) (p : Fin 4) :
    uniformGap D (line p) w = 0 := by
  rw [uniformGap_offDiag D (h.ne_w p), h.offW p]

/-- The gap diagonal at `z`. -/
theorem gap_zz (h : IsCollinearCorner D line z w g) : uniformGap D z z = 5 / 6 := by
  rw [uniformGap_diag, h.chartZZ]
  norm_num

/-- The gap diagonal at `w`. -/
theorem gap_ww (h : IsCollinearCorner D line z w g) : uniformGap D w w = 5 / 6 := by
  rw [uniformGap_diag, h.chartWW]
  norm_num

/-- The gap entry of `z` and `w`. -/
theorem gap_zw (h : IsCollinearCorner D line z w g) : uniformGap D z w = 0 := by
  rw [uniformGap_offDiag D h.zw, h.chartZW]

/-- **THE THREE COLLINEAR LABELS.**  A triple of line labels has gap determinant
`(1/36)(g_p² + g_q² + g_r² - 1/6)`.  Its gap block is a rank-one matrix minus `(1/6) 1`, so
its spectrum is `(g_p² + g_q² + g_r² - 1/6, -1/6, -1/6)`. -/
theorem det_three_line (h : IsCollinearCorner D line z w g) {p q r : Fin 4} (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r) :
    (gapBlock D ![line p, line q, line r]).det
      = 1 / 36 * (g p * g p + g q * g q + g r * g r - 1 / 6) := by
  rw [det_gapBlock_vecCons_expand D (line p) (line q) (line r), h.gap_line_diag p,
    h.gap_line_diag q, h.gap_line_diag r, h.gap_line_offDiag hpq, h.gap_line_offDiag hqr,
    h.gap_line_offDiag hpr]
  ring

/-- **TWO COLLINEAR LABELS AND ONE UNIT ATOM.**  Such a triple has gap determinant
`-(5/36)(g_p² + g_q² - 1/6)`, with spectrum `(g_p² + g_q² - 1/6, -1/6, 5/6)`. -/
theorem det_two_line_z (h : IsCollinearCorner D line z w g) {p q : Fin 4} (hpq : p ≠ q) :
    (gapBlock D ![line p, line q, z]).det
      = -(5 / 36) * (g p * g p + g q * g q - 1 / 6) := by
  rw [det_gapBlock_vecCons_expand D (line p) (line q) z, h.gap_line_diag p, h.gap_line_diag q,
    h.gap_line_offDiag hpq, h.gap_line_z p, h.gap_line_z q, h.gap_zz]
  ring

/-- The same with `w` in place of `z`. -/
theorem det_two_line_w (h : IsCollinearCorner D line z w g) {p q : Fin 4} (hpq : p ≠ q) :
    (gapBlock D ![line p, line q, w]).det
      = -(5 / 36) * (g p * g p + g q * g q - 1 / 6) := by
  rw [det_gapBlock_vecCons_expand D (line p) (line q) w, h.gap_line_diag p, h.gap_line_diag q,
    h.gap_line_offDiag hpq, h.gap_line_w p, h.gap_line_w q, h.gap_ww]
  ring

/-- **ONE COLLINEAR LABEL AND BOTH UNIT ATOMS.**  Such a triple has diagonal gap block
`diag(g_p² - 1/6, 5/6, 5/6)` and gap determinant `(25/36)(g_p² - 1/6)`. -/
theorem det_one_line_zw (h : IsCollinearCorner D line z w g) (p : Fin 4) :
    (gapBlock D ![line p, z, w]).det = 25 / 36 * (g p * g p - 1 / 6) := by
  rw [det_gapBlock_vecCons_expand D (line p) z w, h.gap_line_diag p, h.gap_zz, h.gap_ww,
    h.gap_line_z p, h.gap_line_w p, h.gap_zw]
  ring

/-- **THE SIX LABELS OF A COLLINEAR CORNER EXHAUST THE DESIGN.** -/
theorem univ_eq (h : IsCollinearCorner D line z w g) :
    (Finset.univ : Finset (Fin 6))
      = insert z (insert w (Finset.image line Finset.univ)) := by
  classical
  refine (Finset.eq_univ_of_card _ ?_).symm
  have himage : (Finset.image line Finset.univ).card = 4 := by
    rw [Finset.card_image_of_injective _ h.inj]
    simp
  have hwnot : w ∉ Finset.image line Finset.univ := by
    intro hmem
    obtain ⟨p, -, hp⟩ := Finset.mem_image.mp hmem
    exact h.ne_w p hp
  have hznot : z ∉ insert w (Finset.image line Finset.univ) := by
    intro hmem
    rcases Finset.mem_insert.mp hmem with hzw | hmem'
    · exact h.zw hzw
    · obtain ⟨p, -, hp⟩ := Finset.mem_image.mp hmem'
      exact h.ne_z p hp
  rw [Finset.card_insert_of_notMem hznot, Finset.card_insert_of_notMem hwnot, himage]
  simp

/-- **THE COLLINEAR SQUARES ADD TO ONE.**  The six shares of a design add to three, and the
two unit atoms carry one each, so the four squared lengths on the line add to one. -/
theorem sum_sq_eq_one (h : IsCollinearCorner D line z w g) : ∑ p : Fin 4, g p * g p = 1 := by
  classical
  have htotal := sum_projection_diag D
  have hwnot : w ∉ Finset.image line Finset.univ := by
    intro hmem
    obtain ⟨p, -, hp⟩ := Finset.mem_image.mp hmem
    exact h.ne_w p hp
  have hznot : z ∉ insert w (Finset.image line Finset.univ) := by
    intro hmem
    rcases Finset.mem_insert.mp hmem with hzw | hmem'
    · exact h.zw hzw
    · obtain ⟨p, -, hp⟩ := Finset.mem_image.mp hmem'
      exact h.ne_z p hp
  rw [h.univ_eq, Finset.sum_insert hznot, Finset.sum_insert hwnot,
    Finset.sum_image fun p _ q _ hpq => h.inj hpq, h.chartZZ, h.chartWW] at htotal
  have hline : ∀ p : Fin 4, projectionOfDesign D (line p) (line p) = g p * g p :=
    fun p => h.onLine p p
  rw [Finset.sum_congr rfl fun p _ => hline p] at htotal
  linarith

/-- **A TRIPLE THROUGH TWO COLLINEAR ATOMS NEVER DOMINATES.**  The gap block carries the
eigenvalue `-1/6` on the vector `(g_q, -g_p, 0)`, whose quadratic form is `-(g_p² + g_q²)/6`.
When both squares vanish the first diagonal entry is `-1/6` and the form at `(1,0,0)` is
negative.  So neither the three-collinear family nor the two-collinear family dominates, at
every collinear corner. -/
theorem not_posSemidef_two_line (h : IsCollinearCorner D line z w g) {p q : Fin 4}
    (hpq : p ≠ q) (c : Fin 6) : ¬ (gapBlock D ![line p, line q, c]).PosSemidef := by
  intro hpsd
  have hform := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2
  have hpp := h.gap_line_diag p
  have hqq := h.gap_line_diag q
  have hpq' := h.gap_line_offDiag hpq
  have hqp : uniformGap D (line q) (line p) = g p * g q := by
    rw [uniformGap_apply_symm D (line q) (line p), hpq']
  by_cases hzero : g p = 0
  · have hval := hform (![1, 0, 0] : Fin 3 → ℝ)
    rw [star_trivial] at hval
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, gapBlock, Matrix.submatrix_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons] at hval
    rw [hpp] at hval
    nlinarith [hval, hzero]
  · have hval := hform (![g q, -g p, 0] : Fin 3 → ℝ)
    rw [star_trivial] at hval
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, gapBlock, Matrix.submatrix_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons] at hval
    rw [hpp, hqq, hpq', hqp] at hval
    have hpos : 0 < g p * g p := by
      rcases lt_trichotomy (g p) 0 with hlt | heq | hgt
      · nlinarith
      · exact absurd heq hzero
      · nlinarith
    nlinarith [hval, sq_nonneg (g q)]

/-- **THE TRIPLE OF ONE COLLINEAR ATOM AND BOTH UNIT ATOMS DOMINATES EXACTLY WHEN ITS SQUARE
REACHES `1/6`.**  Its gap block is `diag(g_p² - 1/6, 5/6, 5/6)`. -/
theorem posSemidef_one_line_zw (h : IsCollinearCorner D line z w g) {p : Fin 4}
    (hg : 1 / 6 ≤ g p * g p) : (gapBlock D ![line p, z, w]).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨gapBlock_isHermitian D _, fun v => ?_⟩
  rw [star_trivial]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, gapBlock, Matrix.submatrix_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons]
  have hzp : uniformGap D z (line p) = 0 := by
    rw [uniformGap_apply_symm D z (line p), h.gap_line_z p]
  have hwp : uniformGap D w (line p) = 0 := by
    rw [uniformGap_apply_symm D w (line p), h.gap_line_w p]
  have hwz : uniformGap D w z = 0 := by
    rw [uniformGap_apply_symm D w z, h.gap_zw]
  rw [h.gap_line_diag p, h.gap_zz, h.gap_ww, h.gap_line_z p, h.gap_line_w p, h.gap_zw,
    hzp, hwp, hwz]
  nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), hg]

end IsCollinearCorner

/-! ## 6. The arithmetic of the corner U-gap -/

/-- **THE CORNER ARITHMETIC.**  Four reals that add to one, with `t big` the largest, obey
`25 t big + t other ≥ 13/2` at EVERY index `other`.

The two inputs are `4 t big ≥ 1`, which gives `t big ≥ 1/4`, and `3 t big + t other ≥ 1`,
which gives `t other ≥ 1 - 3 t big`.  Together `25 t big + t other ≥ 22 t big + 1 ≥ 13/2`.
The bound is attained exactly at the four equal values `1/4`, and it is the exact minimum of
the U-gap at the collinear corner in units of `1/36`. -/
theorem thirteen_halves_le_of_sum_one {t : Fin 4 → ℝ} (hsum : ∑ i, t i = 1) {big : Fin 4}
    (hbig : ∀ i, t i ≤ t big) (other : Fin 4) : 13 / 2 ≤ 25 * t big + t other := by
  classical
  have hfour : (1 : ℝ) ≤ 4 * t big := by
    calc (1 : ℝ) = ∑ i, t i := hsum.symm
      _ ≤ ∑ _i : Fin 4, t big := Finset.sum_le_sum fun i _ => hbig i
      _ = 4 * t big := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
  have hthree : (1 : ℝ) ≤ 3 * t big + t other := by
    have hsplit : ∑ i, t i = t other + ∑ i ∈ Finset.univ.erase other, t i :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ other)).symm
    have hcard : (Finset.univ.erase other).card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ other), Finset.card_univ, Fintype.card_fin]
    have hrest : ∑ i ∈ Finset.univ.erase other, t i ≤ 3 * t big := by
      calc ∑ i ∈ Finset.univ.erase other, t i
          ≤ ∑ _i ∈ Finset.univ.erase other, t big := Finset.sum_le_sum fun i _ => hbig i
        _ = 3 * t big := by rw [Finset.sum_const, hcard]; ring
    rw [hsum] at hsplit
    linarith
  linarith

variable {D : WeightedDesign 6 3} {line : Fin 4 → Fin 6} {z w : Fin 6} {g : Fin 4 → ℝ}

/-- The three squares of a triple of line labels add to one minus the fourth square. -/
theorem sum_three_sq_eq (h : IsCollinearCorner D line z w g) {p q r : Fin 4} (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r) :
    ∃ o : Fin 4, g p * g p + g q * g q + g r * g r = 1 - g o * g o := by
  classical
  have hcard3 : ({p, q, r} : Finset (Fin 4)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hpq, hpr]),
      Finset.card_insert_of_notMem (by simp [hqr]), Finset.card_singleton]
  have hne : 0 < (({p, q, r} : Finset (Fin 4))ᶜ).card := by
    rw [Finset.card_compl, hcard3]
    simp
  obtain ⟨o, ho⟩ := Finset.card_pos.mp hne
  rw [Finset.mem_compl] at ho
  refine ⟨o, ?_⟩
  have hop : o ≠ p := fun hcon => ho (by rw [hcon]; exact Finset.mem_insert_self p _)
  have hoq : o ≠ q := fun hcon => ho (by
    rw [hcon]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self q _))
  have hor : o ≠ r := fun hcon => ho (by
    rw [hcon]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self r)))
  have huniv : (Finset.univ : Finset (Fin 4)) = {p, q, r, o} := by
    refine (Finset.eq_univ_of_card _ ?_).symm
    rw [Finset.card_insert_of_notMem (by simp [hpq, hpr, Ne.symm hop]),
      Finset.card_insert_of_notMem (by simp [hqr, Ne.symm hoq]),
      Finset.card_insert_of_notMem (by simp [Ne.symm hor]), Finset.card_singleton]
    simp
  have hsum := h.sum_sq_eq_one
  rw [huniv, Finset.sum_insert (by simp [hpq, hpr, Ne.symm hop]),
    Finset.sum_insert (by simp [hqr, Ne.symm hoq]),
    Finset.sum_insert (by simp [Ne.symm hor]), Finset.sum_singleton] at hsum
  linarith

/-! ## 7. The U-gap at the collinear corner -/

/-- **THE THREE-COLLINEAR FAMILY IS BEATEN BY `1/24`.**  At a collinear corner, the triple of
the largest collinear atom with the two unit atoms beats every triple of three collinear atoms
by at least `1/24`, and it dominates whenever its square reaches `1/6`.

The inequality is exactly the corner arithmetic `25 M + m ≥ 13/2`, because in the closed forms
the difference is `(1/36)(25 M + t_o - 5)` with `t_o` the square of the collinear atom that the
triple omits.  THE BOUND IS SHARP: at the four equal squares `1/4` the difference is exactly
`1/24`, the two-low determinants are `7/432` and the dominator determinant is `25/432`. -/
theorem corner_three_line_beaten (h : IsCollinearCorner D line z w g) {big : Fin 4}
    (hbig : ∀ i, g i * g i ≤ g big * g big) {p q r : Fin 4} (hpq : p ≠ q) (hpr : p ≠ r)
    (hqr : q ≠ r) :
    (gapBlock D ![line p, line q, line r]).det + 1 / 24
      ≤ (gapBlock D ![line big, z, w]).det := by
  obtain ⟨o, ho⟩ := sum_three_sq_eq h hpq hpr hqr
  have harith : (13 : ℝ) / 2 ≤ 25 * (g big * g big) + g o * g o :=
    thirteen_halves_le_of_sum_one (t := fun i => g i * g i) h.sum_sq_eq_one hbig o
  rw [h.det_three_line hpq hpr hqr, h.det_one_line_zw big, ho]
  linarith

/-- **THE TWO-COLLINEAR FAMILY IS BEATEN BY `65/432`.**  A triple of two collinear atoms and
one unit atom has a positive determinant only when the two squares add to less than `1/6`.
The other two squares then add to more than `5/6`, so the largest square is above `5/12` and
the dominator determinant is at least `25/144`, while the two-low determinant is below `5/216`.
The margin `65/432 = 0.1505` is more than three times the corner minimum `1/24`, so this
family never binds. -/
theorem corner_two_line_beaten (h : IsCollinearCorner D line z w g) {big : Fin 4}
    (hbig : ∀ i, g i * g i ≤ g big * g big) {p q : Fin 4} (hpq : p ≠ q)
    (hpos : 0 < (gapBlock D ![line p, line q, z]).det) :
    (gapBlock D ![line p, line q, z]).det + 65 / 432
      ≤ (gapBlock D ![line big, z, w]).det := by
  classical
  rw [h.det_two_line_z hpq] at hpos ⊢
  rw [h.det_one_line_zw big]
  have hsmall : g p * g p + g q * g q < 1 / 6 := by linarith
  have hcard2 : ({p, q} : Finset (Fin 4)).card = 2 := Finset.card_pair hpq
  have hcompl : (({p, q} : Finset (Fin 4))ᶜ).card = 2 := by
    rw [Finset.card_compl, hcard2]
    simp
  have hsum := h.sum_sq_eq_one
  have hsplit : ∑ i, g i * g i
      = ∑ i ∈ ({p, q} : Finset (Fin 4)), g i * g i
        + ∑ i ∈ ({p, q} : Finset (Fin 4))ᶜ, g i * g i :=
    (Finset.sum_add_sum_compl _ _).symm
  have hin : ∑ i ∈ ({p, q} : Finset (Fin 4)), g i * g i = g p * g p + g q * g q :=
    Finset.sum_pair hpq
  have hout : ∑ i ∈ ({p, q} : Finset (Fin 4))ᶜ, g i * g i ≤ 2 * (g big * g big) := by
    calc ∑ i ∈ ({p, q} : Finset (Fin 4))ᶜ, g i * g i
        ≤ ∑ _i ∈ ({p, q} : Finset (Fin 4))ᶜ, g big * g big :=
          Finset.sum_le_sum fun i _ => hbig i
      _ = 2 * (g big * g big) := by rw [Finset.sum_const, hcompl]; ring
  rw [hsum, hin] at hsplit
  linarith

/-! ## 8. The mirror of a wall completion

THE STRONGEST WALL BRICK.  At a parallel pair the gap block of every completion carries the
eigenvalue `-1/6`, so its mirror block `(2/3) 1 - K[{a,b,x}]` carries `5/6`.  The landed pair
identity then collapses to an AFFINE relation between the determinant of a completion and the
determinant of its complement, which is the triple of the OTHER THREE COMPLETIONS:

    `det K[{a,b,x}ᶜ] = (5/9)(1 - s_a - s_b - s_x) - 5 det K[{a,b,x}]`.

So the complement beats the completion exactly when `det K[{a,b,x}] < (5/54)(1 - σ - s_x)`, and
the U-gap along the complement route is `(5/9)(1 - σ - s_x) - 6 det K[{a,b,x}]`.  In the
simplex coordinates of the wall that number is

    `(5/18) σ D_x + (13/18)(1 - σ) q_x - 5/36`,

which is why the recorded minimiser of the U-gap sits where it does.  MEASURED: at the deepest
wall point on record the two-low completion `x` has `σ = 0.424120431840`, `D_x = 0.116460`,
`q_x = 0.306493`, and the three terms give `0.013720 + 0.127475 - 0.138889 = 0.002306`, which is
the U-gap of that design to fifteen digits. -/

/-- The trace of the chart block of an explicit triple is the sum of the three shares. -/
theorem trace_projectionBlock_triple (D : WeightedDesign 6 3) {a b x : Fin 6}
    (hab : a ≠ b) (hax : a ≠ x) (hbx : b ≠ x)
    (hC : ({a, b, x} : Finset (Fin 6)).card = 3) :
    ((projectionOfDesign D).submatrix (({a, b, x} : Finset (Fin 6)).orderEmbOfFin hC)
        (({a, b, x} : Finset (Fin 6)).orderEmbOfFin hC)).trace
      = projectionOfDesign D a a + projectionOfDesign D b b + projectionOfDesign D x x := by
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  rw [sum_orderEmbOfFin_eq_sum ({a, b, x} : Finset (Fin 6)) hC
      (fun c => projectionOfDesign D c c),
    sum_triple_eq hab hax hbx (fun c => projectionOfDesign D c c)]
  ring

/-- The second invariant of the chart block of an explicit triple, in the six chart entries. -/
theorem secondInvariant_projectionBlock_triple (D : WeightedDesign 6 3) {a b x : Fin 6}
    (hab : a ≠ b) (hax : a ≠ x) (hbx : b ≠ x)
    (hC : ({a, b, x} : Finset (Fin 6)).card = 3) :
    secondInvariantOfThree ((projectionOfDesign D).submatrix
        (({a, b, x} : Finset (Fin 6)).orderEmbOfFin hC)
        (({a, b, x} : Finset (Fin 6)).orderEmbOfFin hC))
      = (projectionOfDesign D a a * projectionOfDesign D b b
            - projectionOfDesign D a b * projectionOfDesign D a b)
        + (projectionOfDesign D a a * projectionOfDesign D x x
            - projectionOfDesign D a x * projectionOfDesign D a x)
        + (projectionOfDesign D b b * projectionOfDesign D x x
            - projectionOfDesign D b x * projectionOfDesign D b x) := by
  classical
  set emb := (({a, b, x} : Finset (Fin 6)).orderEmbOfFin hC) with hemb
  set B := (projectionOfDesign D).submatrix emb emb with hB
  have hsym : ∀ i j : Fin 6, projectionOfDesign D i j = projectionOfDesign D j i := by
    intro i j
    have h := congrFun (congrFun (projectionOfDesign_transpose D) j) i
    rwa [Matrix.transpose_apply] at h
  have htrace := trace_projectionBlock_triple D hab hax hbx hC
  have hsquare : (B * B).trace
      = ∑ c ∈ ({a, b, x} : Finset (Fin 6)), ∑ d ∈ ({a, b, x} : Finset (Fin 6)),
          projectionOfDesign D c d * projectionOfDesign D d c := by
    simp only [hB, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.submatrix_apply]
    rw [sum_orderEmbOfFin_eq_sum ({a, b, x} : Finset (Fin 6)) hC
      (fun c => ∑ t : Fin 3, projectionOfDesign D c (emb t) * projectionOfDesign D (emb t) c)]
    refine Finset.sum_congr rfl fun c _ => ?_
    exact sum_orderEmbOfFin_eq_sum ({a, b, x} : Finset (Fin 6)) hC
      (fun d => projectionOfDesign D c d * projectionOfDesign D d c)
  rw [sum_triple_eq hab hax hbx] at hsquare
  simp only [sum_triple_eq hab hax hbx] at hsquare
  have hkey := trace_mul_self_fin_three B
  rw [hsquare, htrace] at hkey
  have hab' := hsym a b
  have hax' := hsym a x
  have hbx' := hsym b x
  linear_combination (1 / 2 : ℝ) * hkey + projectionOfDesign D a b * hab'
    + projectionOfDesign D a x * hax' + projectionOfDesign D b x * hbx'

/-- **THE MIRROR OF A WALL COMPLETION.**  At a parallel pair `{a,b}` the gap determinant of the
complement of a completion is an AFFINE function of the completion determinant:

    `det K[{a,b,x}ᶜ] = (5/9)(1 - s_a - s_b - s_x) - 5 det K[{a,b,x}]`.

The complement of `{a,b,x}` is the triple of the other three completions, which never contains
the parallel pair, so this identity delivers the beating candidate of `Gtz`'s wall dichotomy in
closed form.  The proof is the landed pair identity `Gtz.uniformTripleDet_add_compl`, the wall
Cauchy-Schwarz equality `P_ab² = s_a s_b`, which kills one term of the second invariant, and the
landed wall block form of the completion determinant. -/
theorem uniformTripleDet_compl_wall (D : WeightedDesign 6 3) {a b x : Fin 6}
    (hab : a ≠ b) (hax : a ≠ x) (hbx : b ≠ x)
    (hwall : projectionOfDesign D a b * projectionOfDesign D a b
      = projectionOfDesign D a a * projectionOfDesign D b b)
    (hrow1 : projectionOfDesign D a x * projectionOfDesign D b b
      = projectionOfDesign D a b * projectionOfDesign D b x)
    (hrow2 : projectionOfDesign D b x * projectionOfDesign D a a
      = projectionOfDesign D a b * projectionOfDesign D a x) :
    uniformTripleDet D ({a, b, x} : Finset (Fin 6))ᶜ
      = 5 / 9 * (1 - projectionOfDesign D a a - projectionOfDesign D b b
          - projectionOfDesign D x x)
        - 5 * uniformTripleDet D {a, b, x} := by
  have hC : ({a, b, x} : Finset (Fin 6)).card = 3 :=
    Finset.card_eq_three.mpr ⟨a, b, x, hab, hax, hbx, rfl⟩
  have hpair := uniformTripleDet_add_compl D hC
  rw [trace_projectionBlock_triple D hab hax hbx hC,
    secondInvariant_projectionBlock_triple D hab hax hbx hC] at hpair
  have hdet : uniformTripleDet D {a, b, x}
      = -(1 / 6) * ((projectionOfDesign D a a + projectionOfDesign D b b - 1 / 6)
            * (projectionOfDesign D x x - 1 / 6)
          - (projectionOfDesign D a x * projectionOfDesign D a x
              + projectionOfDesign D b x * projectionOfDesign D b x)) := by
    rw [uniformTripleDet_triple_eq_det_gapBlock_vecCons D hab hax hbx]
    exact det_gapBlock_wall D hab hax hbx hwall hrow1 hrow2
  rw [hdet] at hpair ⊢
  linarith [hpair, hwall]

/-- **THE COMPLEMENT BEATS THE COMPLETION EXACTLY BELOW ONE THRESHOLD.**  At a parallel pair the
complement of a completion has the larger gap determinant precisely when

    `det K[{a,b,x}] < (5/54)(1 - s_a - s_b - s_x)`.

This is the sharp criterion behind the beating set of U on the wall, and the margin is
`(5/9)(1 - σ - s_x) - 6 det K[{a,b,x}]`. -/
theorem uniformTripleDet_lt_compl_wall_iff (D : WeightedDesign 6 3) {a b x : Fin 6}
    (hab : a ≠ b) (hax : a ≠ x) (hbx : b ≠ x)
    (hwall : projectionOfDesign D a b * projectionOfDesign D a b
      = projectionOfDesign D a a * projectionOfDesign D b b)
    (hrow1 : projectionOfDesign D a x * projectionOfDesign D b b
      = projectionOfDesign D a b * projectionOfDesign D b x)
    (hrow2 : projectionOfDesign D b x * projectionOfDesign D a a
      = projectionOfDesign D a b * projectionOfDesign D a x) :
    uniformTripleDet D {a, b, x} < uniformTripleDet D ({a, b, x} : Finset (Fin 6))ᶜ
      ↔ uniformTripleDet D {a, b, x}
          < 5 / 54 * (1 - projectionOfDesign D a a - projectionOfDesign D b b
              - projectionOfDesign D x x) := by
  rw [uniformTripleDet_compl_wall D hab hax hbx hwall hrow1 hrow2]
  constructor <;> intro h <;> linarith

/-! ## 9. A proved case of U on the wall -/

/-- **CAUCHY-SCHWARZ ON THE CHART.**  Every chart entry is bounded by the two shares that it
joins, because the chart entry is the dot product of the two scaled frame rows. -/
theorem sq_projectionOfDesign_le (D : WeightedDesign 6 3) (i j : Fin 6) :
    projectionOfDesign D i j * projectionOfDesign D i j
      ≤ projectionOfDesign D i i * projectionOfDesign D j j := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3))
    (scaledAtomRows D i) (scaledAtomRows D j)
  simp only [sq] at hcs
  rw [projectionOfDesign_eq_dotProduct D i j, projectionOfDesign_eq_dotProduct D i i,
    projectionOfDesign_eq_dotProduct D j j]
  simpa [dotProduct] using hcs

/-- **THE `21/26` THRESHOLD.**  At a parallel pair, if the merged share of the pair and the
share of a completion add to less than `21/26`, the complement of that completion has the
STRICTLY LARGER gap determinant.

The proof is the mirror identity against one Cauchy-Schwarz bound.  The squared pairings obey
`P_ax² + P_bx² ≤ (s_a + s_b) s_x`, so `6 det K[{a,b,x}] ≤ (σ + s_x)/6 - 1/36`, and the mirror
criterion `det K < (5/54)(1 - σ - s_x)` then holds as soon as `(σ + s_x)(13/18) < 21/36`.

The constant `21/26` is the landed MU3 floor of
`Gtz.exists_eigenvalue_ge_of_det_pos_of_det_compl_le`, read here as a bound on a SUM OF THREE
SHARES and not on an eigenvalue. -/
theorem uniformTripleDet_lt_compl_wall_of_share_sum_lt (D : WeightedDesign 6 3) {a b x : Fin 6}
    (hab : a ≠ b) (hax : a ≠ x) (hbx : b ≠ x)
    (hwall : projectionOfDesign D a b * projectionOfDesign D a b
      = projectionOfDesign D a a * projectionOfDesign D b b)
    (hrow1 : projectionOfDesign D a x * projectionOfDesign D b b
      = projectionOfDesign D a b * projectionOfDesign D b x)
    (hrow2 : projectionOfDesign D b x * projectionOfDesign D a a
      = projectionOfDesign D a b * projectionOfDesign D a x)
    (hshare : projectionOfDesign D a a + projectionOfDesign D b b + projectionOfDesign D x x
      < 21 / 26) :
    uniformTripleDet D {a, b, x} < uniformTripleDet D ({a, b, x} : Finset (Fin 6))ᶜ := by
  rw [uniformTripleDet_lt_compl_wall_iff D hab hax hbx hwall hrow1 hrow2,
    uniformTripleDet_triple_eq_det_gapBlock_vecCons D hab hax hbx,
    det_gapBlock_wall D hab hax hbx hwall hrow1 hrow2]
  have hax2 := sq_projectionOfDesign_le D a x
  have hbx2 := sq_projectionOfDesign_le D b x
  linarith

/-- **U HOLDS AT A WALL DESIGN WHOSE TWO-LOW LEADER IS A COMPLETION BELOW THE THRESHOLD.**
If the two-low triple with the largest gap determinant is a completion `{a,b,x}` of a parallel
pair and its determinant is below `(5/54)(1 - s_a - s_b - s_x)`, then EVERY triple with the
largest determinant DOMINATES, so the hypothesis of `Gtz.UniformTopOneUniqueTwoNegative` is
empty at that design.

The proof is the mirror identity.  The complement of the leader is a triple whose determinant
exceeds the leader's, so the argmax determinant exceeds every two-low determinant, and an
argmax that failed to dominate would itself be two-low.  The uniform weight enters only
through the caller, because `Gtz.IsTwoLow` already carries the domination flag. -/
theorem dominates_argmax_of_wall_completion_leader (D : WeightedDesign 6 3) {a b x : Fin 6}
    (hab : a ≠ b) (hax : a ≠ x) (hbx : b ≠ x)
    (hwall : projectionOfDesign D a b * projectionOfDesign D a b
      = projectionOfDesign D a a * projectionOfDesign D b b)
    (hrow1 : projectionOfDesign D a x * projectionOfDesign D b b
      = projectionOfDesign D a b * projectionOfDesign D b x)
    (hrow2 : projectionOfDesign D b x * projectionOfDesign D a a
      = projectionOfDesign D a b * projectionOfDesign D a x)
    (hlow : IsTwoLow D {a, b, x})
    (hleader : ∀ T ∈ uniformTriples, IsTwoLow D T →
      uniformTripleDet D T ≤ uniformTripleDet D {a, b, x})
    (hthresh : uniformTripleDet D {a, b, x}
      < 5 / 54 * (1 - projectionOfDesign D a a - projectionOfDesign D b b
          - projectionOfDesign D x x))
    {C1 : Finset (Fin 6)} (hC1 : C1 ∈ uniformTriples)
    (hargmax : ∀ T ∈ uniformTriples, uniformTripleDet D T ≤ uniformTripleDet D C1) :
    Dominates D C1 := by
  have hcard : ({a, b, x} : Finset (Fin 6)).card = 3 :=
    Finset.card_eq_three.mpr ⟨a, b, x, hab, hax, hbx, rfl⟩
  have hbeat : uniformTripleDet D {a, b, x}
      < uniformTripleDet D ({a, b, x} : Finset (Fin 6))ᶜ :=
    (uniformTripleDet_lt_compl_wall_iff D hab hax hbx hwall hrow1 hrow2).mpr hthresh
  have hcompl : ({a, b, x} : Finset (Fin 6))ᶜ ∈ uniformTriples :=
    compl_mem_uniformTriples (mem_uniformTriples.mpr hcard)
  have hstrict : uniformTripleDet D {a, b, x} < uniformTripleDet D C1 :=
    lt_of_lt_of_le hbeat (hargmax _ hcompl)
  by_contra hnot
  exact absurd (hleader C1 hC1 ⟨lt_trans hlow.det_pos hstrict, hnot⟩) (not_le.mpr hstrict)

/-- **THE SAME IN THE SHARE FORM.**  If the two-low leader is a completion of a parallel pair
and the three shares involved add to less than `21/26`, every argmax dominates.  This is a
fully chart-level sufficient condition, with no determinant threshold to evaluate. -/
theorem dominates_argmax_of_wall_completion_leader_share (D : WeightedDesign 6 3)
    {a b x : Fin 6} (hab : a ≠ b) (hax : a ≠ x) (hbx : b ≠ x)
    (hwall : projectionOfDesign D a b * projectionOfDesign D a b
      = projectionOfDesign D a a * projectionOfDesign D b b)
    (hrow1 : projectionOfDesign D a x * projectionOfDesign D b b
      = projectionOfDesign D a b * projectionOfDesign D b x)
    (hrow2 : projectionOfDesign D b x * projectionOfDesign D a a
      = projectionOfDesign D a b * projectionOfDesign D a x)
    (hlow : IsTwoLow D {a, b, x})
    (hleader : ∀ T ∈ uniformTriples, IsTwoLow D T →
      uniformTripleDet D T ≤ uniformTripleDet D {a, b, x})
    (hshare : projectionOfDesign D a a + projectionOfDesign D b b + projectionOfDesign D x x
      < 21 / 26)
    {C1 : Finset (Fin 6)} (hC1 : C1 ∈ uniformTriples)
    (hargmax : ∀ T ∈ uniformTriples, uniformTripleDet D T ≤ uniformTripleDet D C1) :
    Dominates D C1 := by
  refine dominates_argmax_of_wall_completion_leader D hab hax hbx hwall hrow1 hrow2
    hlow hleader ?_ hC1 hargmax
  exact (uniformTripleDet_lt_compl_wall_iff D hab hax hbx hwall hrow1 hrow2).mp
    (uniformTripleDet_lt_compl_wall_of_share_sum_lt D hab hax hbx hwall hrow1 hrow2 hshare)

/-! ## 10. The merged share cap, and the residual case of U on the wall -/

/-- The row law of the chart: the squares of one row add to its diagonal entry.  This is the
entry form of idempotence, `∑_j P_ij P_ji = P_ii`, with the symmetry of the chart. -/
theorem sum_sq_projection_row (D : WeightedDesign 6 3) (i : Fin 6) :
    ∑ j : Fin 6, projectionOfDesign D i j * projectionOfDesign D i j
      = projectionOfDesign D i i := by
  have hidem := projectionOfDesign_mul_self D
  have hentry := congrFun (congrFun hidem i) i
  rw [Matrix.mul_apply] at hentry
  have hsym : ∀ j : Fin 6, projectionOfDesign D j i = projectionOfDesign D i j := by
    intro j
    have h := congrFun (congrFun (projectionOfDesign_transpose D) i) j
    rwa [Matrix.transpose_apply] at h
  rw [← hentry]
  exact Finset.sum_congr rfl fun j _ => by rw [hsym j]

/-- **THE MERGED SHARE OF A PARALLEL PAIR IS AT MOST ONE.**  The two atoms of a parallel pair
sit on one line, and the squared chart entries of the first row already carry `s_a² + s_a s_b`,
which the row law caps by `s_a`.

In the frame picture this is the statement that the squared coordinates of the six atoms along
the pair line add to one, so the pair alone cannot carry more than that. -/
theorem merged_share_le_one (D : WeightedDesign 6 3) {a b : Fin 6} (hab : a ≠ b)
    (hwall : projectionOfDesign D a b * projectionOfDesign D a b
      = projectionOfDesign D a a * projectionOfDesign D b b)
    (hpos : 0 < projectionOfDesign D a a) :
    projectionOfDesign D a a + projectionOfDesign D b b ≤ 1 := by
  classical
  have hrow := sum_sq_projection_row D a
  have hsplit : ∑ j : Fin 6, projectionOfDesign D a j * projectionOfDesign D a j
      = projectionOfDesign D a a * projectionOfDesign D a a
        + projectionOfDesign D a b * projectionOfDesign D a b
        + ∑ j ∈ ({a, b} : Finset (Fin 6))ᶜ,
            projectionOfDesign D a j * projectionOfDesign D a j :=
    uniformSumSplitPair hab fun j => projectionOfDesign D a j * projectionOfDesign D a j
  have hrest : 0 ≤ ∑ j ∈ ({a, b} : Finset (Fin 6))ᶜ,
      projectionOfDesign D a j * projectionOfDesign D a j :=
    Finset.sum_nonneg fun j _ => mul_self_nonneg _
  rw [hsplit, hwall] at hrow
  nlinarith [hrow, hrest, hpos]

/-- **THE RESIDUAL CASE OF U ON THE PARALLEL WALL.**  If the two-low triple with the largest
gap determinant is a completion `{a,b,x}` of a parallel pair, and some triple with the largest
determinant of all twenty fails to dominate, then BOTH

    `(5/54)(1 - s_a - s_b - s_x) ≤ det K[{a,b,x}]`   and   `21/26 ≤ s_a + s_b + s_x`.

This is the exact obstruction that the wall leaves.  Everything outside it is closed by
`Gtz.dominates_argmax_of_wall_completion_leader`.

MEASURED, AND THE RESIDUAL IS NOT WHERE THE EXTREMAL SITS.  At the deepest wall design on
record the leader is the completion `{0,1,5}` with `det = 0.011385149483081`, the share sum is
`0.872890`, which is above `21/26 = 0.807692`, and the determinant threshold is
`(5/54)(1 - 0.872890) = 0.011769`.  The determinant is BELOW the threshold, so the closed case
applies and the argmax of that design dominates. -/
theorem wall_residual_of_not_dominates_argmax (D : WeightedDesign 6 3) {a b x : Fin 6}
    (hab : a ≠ b) (hax : a ≠ x) (hbx : b ≠ x)
    (hwall : projectionOfDesign D a b * projectionOfDesign D a b
      = projectionOfDesign D a a * projectionOfDesign D b b)
    (hrow1 : projectionOfDesign D a x * projectionOfDesign D b b
      = projectionOfDesign D a b * projectionOfDesign D b x)
    (hrow2 : projectionOfDesign D b x * projectionOfDesign D a a
      = projectionOfDesign D a b * projectionOfDesign D a x)
    (hlow : IsTwoLow D {a, b, x})
    (hleader : ∀ T ∈ uniformTriples, IsTwoLow D T →
      uniformTripleDet D T ≤ uniformTripleDet D {a, b, x})
    {C1 : Finset (Fin 6)} (hC1 : C1 ∈ uniformTriples)
    (hargmax : ∀ T ∈ uniformTriples, uniformTripleDet D T ≤ uniformTripleDet D C1)
    (hnot : ¬ Dominates D C1) :
    5 / 54 * (1 - projectionOfDesign D a a - projectionOfDesign D b b
        - projectionOfDesign D x x) ≤ uniformTripleDet D {a, b, x}
      ∧ 21 / 26 ≤ projectionOfDesign D a a + projectionOfDesign D b b
        + projectionOfDesign D x x := by
  constructor
  · by_contra hcon
    push Not at hcon
    exact hnot (dominates_argmax_of_wall_completion_leader D hab hax hbx hwall hrow1 hrow2
      hlow hleader hcon hC1 hargmax)
  · by_contra hcon
    push Not at hcon
    exact hnot (dominates_argmax_of_wall_completion_leader_share D hab hax hbx hwall hrow1
      hrow2 hlow hleader hcon hC1 hargmax)

/-! ## 11. The corner, closed without a case analysis -/

/-- **THE TYPE C TRIPLE IS NEVER TWO-LOW.**  A positive determinant on `{line p, z, w}` forces
`g_p² > 1/6`, and then the gap block `diag(g_p² - 1/6, 5/6, 5/6)` is positive semidefinite, so
the triple dominates.  Two-lowness asks for the opposite. -/
theorem not_isTwoLow_one_line_zw (h : IsCollinearCorner D line z w g)
    (huniform : ∀ c, D.weight c = 1 / 6) (p : Fin 4) : ¬ IsTwoLow D {line p, z, w} := by
  rintro ⟨hpos, hnot⟩
  rw [uniformTripleDet_triple_eq_det_gapBlock_vecCons D (h.ne_z p) (h.ne_w p) h.zw,
    h.det_one_line_zw p] at hpos
  refine hnot ?_
  rw [dominates_triple_iff_posSemidef_gapBlock_vecCons D huniform (h.ne_z p) (h.ne_w p) h.zw]
  exact h.posSemidef_one_line_zw (by linarith)

/-- The two-collinear family with `w` in place of `z` is beaten by the same margin. -/
theorem corner_two_line_w_beaten (h : IsCollinearCorner D line z w g) {big : Fin 4}
    (hbig : ∀ i, g i * g i ≤ g big * g big) {p q : Fin 4} (hpq : p ≠ q)
    (hpos : 0 < (gapBlock D ![line p, line q, w]).det) :
    (gapBlock D ![line p, line q, w]).det + 65 / 432
      ≤ (gapBlock D ![line big, z, w]).det := by
  rw [h.det_two_line_w hpq] at hpos
  have hz : 0 < (gapBlock D ![line p, line q, z]).det := by
    rw [h.det_two_line_z hpq]
    linarith
  have hbeat := corner_two_line_beaten h hbig hpq hz
  rw [h.det_two_line_z hpq] at hbeat
  rw [h.det_two_line_w hpq]
  linarith

/-- **THE CORNER U-GAP WITHOUT A CASE ANALYSIS.**  At a collinear corner whose largest
collinear square reaches `13/50`, EVERY two-low triple is beaten by at least `1/24` by the
triple of the largest collinear atom with the two unit atoms.

The proof needs no classification of the two-low triple.  The landed cap
`Gtz.uniformTripleDet_le_five_div_216` gives `det ≤ 5/216` at every two-low triple, and
`(25/36)(M - 1/6) - 5/216 ≥ 1/24` holds exactly from `M ≥ 13/50`.

The largest square is always at least `1/4`, so this closes the corner outside the narrow band
`M ∈ [1/4, 13/50)`, of width `1/100`.  Inside that band the three closed-form families
`Gtz.corner_three_line_beaten`, `Gtz.corner_two_line_beaten` and
`Gtz.not_isTwoLow_one_line_zw` give the same conclusion with the exact constant `1/24`, which
is attained at the four equal squares `1/4`. -/
theorem corner_uGap_of_max_ge (h : IsCollinearCorner D line z w g)
    (huniform : ∀ c, D.weight c = 1 / 6) {big : Fin 4} (hbig : (13 : ℝ) / 50 ≤ g big * g big)
    {S : Finset (Fin 6)} (hS : S.card = 3) (hlow : IsTwoLow D S) :
    uniformTripleDet D S + 1 / 24 ≤ uniformTripleDet D {line big, z, w} := by
  have hcap := uniformTripleDet_le_five_div_216 D huniform hS hlow
  rw [uniformTripleDet_triple_eq_det_gapBlock_vecCons D (h.ne_z big) (h.ne_w big) h.zw,
    h.det_one_line_zw big]
  linarith

/-- The largest collinear square of a corner is at least one quarter, because the four squares
add to one. -/
theorem IsCollinearCorner.quarter_le_max (h : IsCollinearCorner D line z w g) {big : Fin 4}
    (hbig : ∀ i, g i * g i ≤ g big * g big) : (1 : ℝ) / 4 ≤ g big * g big := by
  have harith : (13 : ℝ) / 2 ≤ 25 * (g big * g big) + g big * g big :=
    thirteen_halves_le_of_sum_one (t := fun i => g i * g i) h.sum_sq_eq_one hbig big
  linarith

/-- **U HOLDS AT EVERY COLLINEAR CORNER, WITH MARGIN `5/144`, AND NO CASE ANALYSIS.**  At a
collinear corner the triple of the largest collinear atom with the two unit atoms beats EVERY
two-low triple by at least `5/144`.

The proof uses only two landed facts and one line of arithmetic.  The cap
`Gtz.uniformTripleDet_le_five_div_216` caps every two-low determinant at `5/216 = 10/432`, and
the largest collinear square is at least `1/4`, so the dominator determinant `(25/36)(M - 1/6)`
is at least `25/432`.  The difference is `15/432 = 5/144`.

THE EXACT MINIMUM IS `1/24`, not `5/144`.  The families `Gtz.corner_three_line_beaten` and
`Gtz.corner_two_line_beaten` give the sharp constants `1/24` and `65/432`, and `1/24` is
attained at the four equal squares `1/4`.  The weaker `5/144` here is the price of proving the
statement for an unclassified two-low triple. -/
theorem corner_uGap (h : IsCollinearCorner D line z w g) (huniform : ∀ c, D.weight c = 1 / 6)
    {big : Fin 4} (hbig : ∀ i, g i * g i ≤ g big * g big)
    {S : Finset (Fin 6)} (hS : S.card = 3) (hlow : IsTwoLow D S) :
    uniformTripleDet D S + 5 / 144 ≤ uniformTripleDet D {line big, z, w} := by
  have hcap := uniformTripleDet_le_five_div_216 D huniform hS hlow
  have hquarter := h.quarter_le_max hbig
  rw [uniformTripleDet_triple_eq_det_gapBlock_vecCons D (h.ne_z big) (h.ne_w big) h.zw,
    h.det_one_line_zw big]
  linarith

/-- **THE ARGMAX OF A COLLINEAR CORNER DOMINATES.**  At a collinear corner that carries a
two-low triple, every triple with the largest gap determinant dominates.  So the hypothesis of
`Gtz.UniformTopOneUniqueTwoNegative` is EMPTY at every collinear corner, and U holds there with
the margin `5/144` of `Gtz.corner_uGap`.

The collinear corner is the extreme corner of the parallel wall in the simplex coordinates,
`D_x = D_y = 0` and `D_z = D_w = 1`.  MEASURED: an exact rational sweep of the corner at
denominator `120` and a random search of 200000 points both return the minimum U-gap `1/24`,
attained at the four equal collinear squares `1/4`.  So the corner sits a factor of eighteen
above the deepest wall point on record, whose U-gap is `0.002306`. -/
theorem dominates_argmax_of_collinearCorner (h : IsCollinearCorner D line z w g)
    (huniform : ∀ c, D.weight c = 1 / 6) {big : Fin 4}
    (hbig : ∀ i, g i * g i ≤ g big * g big)
    {S : Finset (Fin 6)} (hS : S.card = 3) (hlow : IsTwoLow D S)
    {C1 : Finset (Fin 6)} (hC1 : C1 ∈ uniformTriples)
    (hargmax : ∀ T ∈ uniformTriples, uniformTripleDet D T ≤ uniformTripleDet D C1) :
    Dominates D C1 := by
  have hcard : ({line big, z, w} : Finset (Fin 6)).card = 3 :=
    Finset.card_eq_three.mpr ⟨line big, z, w, h.ne_z big, h.ne_w big, h.zw, rfl⟩
  have hbeat := corner_uGap h huniform hbig hS hlow
  have htop : uniformTripleDet D {line big, z, w} ≤ uniformTripleDet D C1 :=
    hargmax _ (mem_uniformTriples.mpr hcard)
  by_contra hnot
  have hC1low : IsTwoLow D C1 := ⟨by linarith [hlow.det_pos], hnot⟩
  have := corner_uGap h huniform hbig (mem_uniformTriples.mp hC1) hC1low
  linarith

/-! ## 12. The pair identity in chart entries, and the U-gap of the complement route -/

/-- **THE PAIR IDENTITY IN CHART ENTRIES.**  For every triple of distinct labels of every
uniform design,

    `det K[{a,b,x}] + det K[{a,b,x}ᶜ]
       = 31/54 - (2/3)(s_a + s_b + s_x)
         + (2/3)[(s_a s_b - P_ab²) + (s_a s_x - P_ax²) + (s_b s_x - P_bx²)]`.

This is the landed `Gtz.uniformTripleDet_add_compl` with its trace and its second invariant
written out in the six chart entries.  No parallel pair is needed, and the three bracketed
terms are the three `2 x 2` principal minors of the chart block.  On a parallel wall the first
one vanishes, which is where the mirror of a wall completion comes from. -/
theorem uniformTripleDet_add_compl_entries (D : WeightedDesign 6 3) {a b x : Fin 6}
    (hab : a ≠ b) (hax : a ≠ x) (hbx : b ≠ x) :
    uniformTripleDet D {a, b, x} + uniformTripleDet D ({a, b, x} : Finset (Fin 6))ᶜ
      = 31 / 54
        - 2 / 3 * (projectionOfDesign D a a + projectionOfDesign D b b
            + projectionOfDesign D x x)
        + 2 / 3 * ((projectionOfDesign D a a * projectionOfDesign D b b
              - projectionOfDesign D a b * projectionOfDesign D a b)
            + (projectionOfDesign D a a * projectionOfDesign D x x
              - projectionOfDesign D a x * projectionOfDesign D a x)
            + (projectionOfDesign D b b * projectionOfDesign D x x
              - projectionOfDesign D b x * projectionOfDesign D b x)) := by
  have hC : ({a, b, x} : Finset (Fin 6)).card = 3 :=
    Finset.card_eq_three.mpr ⟨a, b, x, hab, hax, hbx, rfl⟩
  have hpair := uniformTripleDet_add_compl D hC
  rw [trace_projectionBlock_triple D hab hax hbx hC,
    secondInvariant_projectionBlock_triple D hab hax hbx hC] at hpair
  rw [hpair]
  ring

/-- **THE U-GAP OF THE COMPLEMENT ROUTE, IN CLOSED FORM.**  At a parallel pair the complement
of a completion beats it by exactly

    `(5/9)(1 - s_a - s_b - s_x) - 6 det K[{a,b,x}]`.

This is the exact U-gap of the wall whenever the beating triple is the complement of the
two-low leader, which is the case that the census calls binding.  In the simplex coordinates
of the wall the same number reads `(5/18) σ D_x + (13/18)(1 - σ) q_x - 5/36`, with `D_x` the
squared perpendicular length of the completion and `q_x` the squared entry of the unit vector
that completes the pair line inside the kernel of the perpendicular Gram.

MEASURED at the deepest wall point on record: `σ = 0.424120431840`, `D_x = 0.116460`,
`q_x = 0.306493`, and the three terms give `0.013720 + 0.127475 - 0.138889 = 0.002306`, the
U-gap of that design to fifteen digits. -/
theorem uniformTripleDet_compl_sub_wall (D : WeightedDesign 6 3) {a b x : Fin 6}
    (hab : a ≠ b) (hax : a ≠ x) (hbx : b ≠ x)
    (hwall : projectionOfDesign D a b * projectionOfDesign D a b
      = projectionOfDesign D a a * projectionOfDesign D b b)
    (hrow1 : projectionOfDesign D a x * projectionOfDesign D b b
      = projectionOfDesign D a b * projectionOfDesign D b x)
    (hrow2 : projectionOfDesign D b x * projectionOfDesign D a a
      = projectionOfDesign D a b * projectionOfDesign D a x) :
    uniformTripleDet D ({a, b, x} : Finset (Fin 6))ᶜ - uniformTripleDet D {a, b, x}
      = 5 / 9 * (1 - projectionOfDesign D a a - projectionOfDesign D b b
          - projectionOfDesign D x x)
        - 6 * uniformTripleDet D {a, b, x} := by
  rw [uniformTripleDet_compl_wall D hab hax hbx hwall hrow1 hrow2]
  ring

end Gtz
