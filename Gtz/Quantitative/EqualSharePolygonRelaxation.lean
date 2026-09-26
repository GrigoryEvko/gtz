import Gtz.Quantitative.SignFreeResidualFieldFence

/-!
# The edge-polygon relaxation of the equal-share `(6,3)` stratum

`Gtz.not_signFreeResidualFieldBlindSixThree` refutes the field-blind weakening of
`Gtz.exists_signFreeTripleResidual_le_four_ninths` that keeps only nonnegativity, the vertex
sums and the cap `sigma_C <= 1`.  The refuting weight system `Gtz.fieldFenceWeight` is NOT a
chart: its zero set is a four-cycle plus a pair, which no equal-share chart carries.

THE MISSING HYPOTHESIS IS THE EDGE POLYGON.  At an equal-share `(6,3)` chart the vanishing
supply chain `Gtz.sum_sdiff_directionGram_mul_six` makes four products of sum zero at every
pair, so each is bounded by the sum of the other three.  Over `C` the four numbers are complex
of sum zero and the same bound holds, so the hypothesis is FIELD BLIND, exactly like the cap.

This module states the relaxation with that hypothesis attached, supplies all four hypotheses
at an equal-share design, and shows that the standing refutation does NOT transfer.

## What is known about the relaxation

The relaxation is an optimisation problem on the fifteen edge weights.  In the scaled variables
`q = w/4` and the objective `f_C = 6 sqrt(q_ab q_bc q_ca) + 1/9 - Q_C`, whose sign is the sign
of `4/9 - h_C`, the campaign measured the infimum of `max_C f_C` and then computed it exactly.

* WITHOUT the edge polygon the infimum is `-0.0067932...`, NEGATIVE, which is the content of
  `Gtz.not_signFreeResidualFieldBlindSixThree`.
* WITH the edge polygon the infimum is POSITIVE, and it is the algebraic number of degree four

    `186624 V^4 - 62208 V^3 + 18576 V^2 - 904 V + 9 = 0`,
    `V = 0.01357989323798667736864212426951884177297...`

  The minimiser is exact.  Its fifteen weights carry four values: one on the six pairs inside
  two disjoint triangles, and one on each of the three perfect matchings between them.  In
  square-root coordinates `b = B^2` on the triangles, with `A + D = 6 B C` and
  `A D = C^2 + 6 B^3 - 2 B^2`, the parameter `B` is the root near `0.26054697` of

    `144 B^4 - 48 B^3 - 12 B^2 + 1 = 0`,

  which is the point where the edge polygon goes tight at six of its sixty rows.  Fourteen of
  the twenty triples sit at the maximum and no cap is active.

## Why the refuting weight system is not a chart: THE WALL LAW

At an equal-share chart with a vanishing pair `(a,b)` the spectrum of `P[{a,b}]` is
`{1/2 - P_ab, 1/2 + P_ab}`, so by the mirror law the complementary block on the four other
slots has spectrum `{1/2 - P_ab, 1/2 + P_ab, 0, 1}`.  At `P_ab = 0` the block `T` of
`S = 2 P - 1` there is `u u^T - v v^T` with `u` and `v` orthonormal.  A vanishing diagonal
forces `v_c = eps_c u_c` with `eps_c` a sign, so `T_cd = u_c u_d (1 - eps_c eps_d)` vanishes at
every pair of EQUAL sign, and `sum_c eps_c u_c^2 = 0` splits the four slots two and two, or one
and three.  Two and two at every vanishing pair gives a VANISHING PERFECT MATCHING with three
zeros.  One and three propagates to TWO DISJOINT TRIANGLES with six zeros.  A mixed pattern
would need four pairwise orthogonal directions in `R^3` and is impossible.

`Gtz.fieldFenceWeight` has a zero set that is a FOUR-CYCLE plus a pair, which is neither
pattern, so it is not a chart.  The edge polygon is what sees that, and
`Gtz.not_edgePolygon_fieldFenceWeight` is the proof.  The same wall law explains the LAYOUT of
the relaxation minimiser: its small class is a perfect matching between the two triangles,
which is the pattern the wall law permits, and the edge polygon pins it STRICTLY OFF the wall.

So `Gtz.SignFreeResidualPolygonSixThree` has no counterexample among the fifteen moduli, and
the sharper `Gtz.SignFreeResidualPolygonMarginSixThree` has margin `1/20` to spare against the
measured infimum.  Neither is proved here.  They are the NAMED TARGETS that a later
certificate has to hit, and `Gtz.exists_signFreeTripleResidual_le_four_ninths_of_polygon` is
the reason hitting either one closes the equal-share stratum over both fields.
-/

namespace Gtz

open scoped BigOperators

/-! ## 1. The polygon supply at an equal-share design -/

/-- **THE EDGE POLYGON IN WEIGHT COORDINATES.**  At an equal-share `(6,3)` design the squared
direction correlation of a pair through one middle atom is at most the sum of the same
quantity through the three remaining atoms.  This is the vanishing supply chain read through
`Real.sqrt (x^2 * y^2) = |x * y|`, and over `C` the four numbers are complex of sum zero, so
the same bound holds there. -/
theorem sqrt_edgeWeight_mul_le_sum_of_isEqualShare (D : WeightedDesign 6 3)
    (hequal : IsEqualShare D) {firstIndex secondIndex middleIndex : Fin 6}
    (hdistinct : firstIndex ≠ secondIndex) (hmiddleFirst : middleIndex ≠ firstIndex)
    (hmiddleSecond : middleIndex ≠ secondIndex) :
    Real.sqrt (edgeWeight D firstIndex middleIndex * edgeWeight D middleIndex secondIndex)
      ≤ ∑ otherIndex ∈ (Finset.univ \ ({firstIndex, secondIndex} : Finset (Fin 6))).erase
          middleIndex,
          Real.sqrt (edgeWeight D firstIndex otherIndex
            * edgeWeight D otherIndex secondIndex) := by
  classical
  have hsqrt : ∀ leftIndex rightIndex : Fin 6,
      Real.sqrt (edgeWeight D firstIndex leftIndex * edgeWeight D leftIndex rightIndex)
        = |directionGram D firstIndex leftIndex * directionGram D leftIndex rightIndex| := by
    intro leftIndex rightIndex
    have hrewrite : edgeWeight D firstIndex leftIndex * edgeWeight D leftIndex rightIndex
        = (directionGram D firstIndex leftIndex
            * directionGram D leftIndex rightIndex) ^ 2 := by
      simp only [edgeWeight]; ring
    rw [hrewrite, Real.sqrt_sq_eq_abs]
  have hmember : middleIndex
      ∈ Finset.univ \ ({firstIndex, secondIndex} : Finset (Fin 6)) := by
    simp [Finset.mem_sdiff, hmiddleFirst, hmiddleSecond]
  have hchain := sum_sdiff_directionGram_mul_six D hequal hdistinct
  have hsplit : directionGram D firstIndex middleIndex
        * directionGram D middleIndex secondIndex
      + ∑ otherIndex ∈ (Finset.univ \ ({firstIndex, secondIndex} : Finset (Fin 6))).erase
          middleIndex,
          directionGram D firstIndex otherIndex
            * directionGram D otherIndex secondIndex = 0 :=
    (Finset.add_sum_erase (Finset.univ \ ({firstIndex, secondIndex} : Finset (Fin 6)))
      (fun otherIndex => directionGram D firstIndex otherIndex
        * directionGram D otherIndex secondIndex) hmember).trans hchain
  have habs : |directionGram D firstIndex middleIndex
        * directionGram D middleIndex secondIndex|
      ≤ ∑ otherIndex ∈ (Finset.univ \ ({firstIndex, secondIndex} : Finset (Fin 6))).erase
          middleIndex,
          |directionGram D firstIndex otherIndex
            * directionGram D otherIndex secondIndex| := by
    have hneg : directionGram D firstIndex middleIndex
          * directionGram D middleIndex secondIndex
        = -∑ otherIndex ∈ (Finset.univ \ ({firstIndex, secondIndex} : Finset (Fin 6))).erase
            middleIndex,
            directionGram D firstIndex otherIndex
              * directionGram D otherIndex secondIndex := by linarith
    rw [hneg, abs_neg]
    exact Finset.abs_sum_le_sum_abs _ _
  rw [hsqrt middleIndex secondIndex]
  refine habs.trans (le_of_eq (Finset.sum_congr rfl fun otherIndex _ => ?_))
  rw [hsqrt otherIndex secondIndex]

/-! ## 2. The relaxation -/

/-- **THE EDGE-POLYGON RELAXATION of the equal-share `(6,3)` stratum.**  Four hypotheses, all
of them FIELD BLIND, on a weight system on the fifteen pairs of `Fin 6`:

* every weight is nonnegative,
* every vertex sum is one,
* every DISTINCT triple has `sigma_C <= 1`,
* every pair and every middle atom obey the EDGE POLYGON.

The conclusion is the one that closes the stratum: some distinct triple has sign-free residual
at most `4/9`.  This is `Gtz.SignFreeResidualFieldBlindSixThree` with the edge polygon added and
with the cap restricted to distinct triples, which is what a chart actually supplies. -/
def SignFreeResidualPolygonSixThree : Prop :=
  ∀ weightOf : Fin 6 → Fin 6 → ℝ,
    (∀ first second, 0 ≤ weightOf first second) →
    (∀ vertexIndex, ∑ otherIndex ∈ Finset.univ.erase vertexIndex,
      weightOf vertexIndex otherIndex = 1) →
    (∀ first second third : Fin 6, first ≠ second → first ≠ third → second ≠ third →
      weightOf first second + weightOf first third + weightOf second third ≤ 1) →
    (∀ first second middle : Fin 6, first ≠ second → middle ≠ first → middle ≠ second →
      Real.sqrt (weightOf first middle * weightOf middle second)
        ≤ ∑ other ∈ (Finset.univ \ ({first, second} : Finset (Fin 6))).erase middle,
            Real.sqrt (weightOf first other * weightOf other second)) →
    ∃ first second third : Fin 6, first ≠ second ∧ first ≠ third ∧ second ≠ third ∧
      signFreeTripleResidual (weightOf first second) (weightOf first third)
        (weightOf second third) ≤ 4 / 9

/-- **THE SHARP FORM.**  The same four hypotheses with the conclusion `h_C <= 71/180`.  The
measured and then exactly computed infimum of `(4/9 - h)/4` over the relaxation is
`0.013579893237986677...`, so the true bound is `4/9 - 4 V = 0.39012487...`, and `71/180` is
`4/9 - 1/20 = 0.394444...`, a rational number safely above it.  The relaxation's own
minimiser does not refute this Prop. -/
def SignFreeResidualPolygonMarginSixThree : Prop :=
  ∀ weightOf : Fin 6 → Fin 6 → ℝ,
    (∀ first second, 0 ≤ weightOf first second) →
    (∀ vertexIndex, ∑ otherIndex ∈ Finset.univ.erase vertexIndex,
      weightOf vertexIndex otherIndex = 1) →
    (∀ first second third : Fin 6, first ≠ second → first ≠ third → second ≠ third →
      weightOf first second + weightOf first third + weightOf second third ≤ 1) →
    (∀ first second middle : Fin 6, first ≠ second → middle ≠ first → middle ≠ second →
      Real.sqrt (weightOf first middle * weightOf middle second)
        ≤ ∑ other ∈ (Finset.univ \ ({first, second} : Finset (Fin 6))).erase middle,
            Real.sqrt (weightOf first other * weightOf other second)) →
    ∃ first second third : Fin 6, first ≠ second ∧ first ≠ third ∧ second ≠ third ∧
      signFreeTripleResidual (weightOf first second) (weightOf first third)
        (weightOf second third) ≤ 71 / 180

/-- The sharp form implies the plain one, because `71/180 <= 4/9`. -/
theorem signFreeResidualPolygonSixThree_of_margin
    (hmargin : SignFreeResidualPolygonMarginSixThree) : SignFreeResidualPolygonSixThree := by
  intro weightOf hnonneg hvertex hcap hpolygon
  obtain ⟨first, second, third, hfirstSecond, hfirstThird, hsecondThird, hvalue⟩ :=
    hmargin weightOf hnonneg hvertex hcap hpolygon
  exact ⟨first, second, third, hfirstSecond, hfirstThird, hsecondThird, by linarith⟩

/-! ## 3. The relaxation closes the stratum -/

/-- **THE RELAXATION IS A GENUINE TARGET.**  Every hypothesis of
`Gtz.SignFreeResidualPolygonSixThree` holds at the edge weights of an equal-share `(6,3)`
design, so the relaxation delivers the conclusion that
`Gtz.exists_signFreeTripleResidual_le_four_ninths` delivers from the real-only cap.  Unlike
that route, every hypothesis here survives the passage to `C`. -/
theorem exists_signFreeTripleResidual_le_four_ninths_of_polygon
    (hrelaxation : SignFreeResidualPolygonSixThree) (D : WeightedDesign 6 3)
    (hequal : IsEqualShare D) :
    ∃ first second third : Fin 6, first ≠ second ∧ first ≠ third ∧ second ≠ third ∧
      signFreeTripleResidual (edgeWeight D first second) (edgeWeight D first third)
        (edgeWeight D second third) ≤ 4 / 9 := by
  refine hrelaxation (edgeWeight D) (edgeWeight_nonneg D) (fun vertexIndex => ?_)
    (fun first second third hfirstSecond hfirstThird hsecondThird => ?_)
    (fun first second middle hdistinct hmiddleFirst hmiddleSecond =>
      sqrt_edgeWeight_mul_le_sum_of_isEqualShare D hequal hdistinct hmiddleFirst hmiddleSecond)
  · simpa [edgeWeight] using sum_sq_directionGram_erase_six D hequal vertexIndex
  · have hcap := directionTripleSigma_le_one_six D hequal hfirstSecond hfirstThird hsecondThird
    simpa [directionTripleSigma, edgeWeight] using hcap

/-! ## 4. The standing refutation does not transfer -/

/-- **THE FIELD FENCE WEIGHT SYSTEM FAILS THE EDGE POLYGON.**  At the pair `(0, 4)` through the
middle atom `2` the left side is `sqrt(1/8)` and every one of the three remaining products
vanishes, because the four-cycle `0-1-2-3-0` kills `w_01` and `w_03` and the pair `{4,5}` kills
`w_54`.  So `Gtz.not_signFreeResidualFieldBlindSixThree` says nothing about
`Gtz.SignFreeResidualPolygonSixThree`. -/
theorem not_edgePolygon_fieldFenceWeight :
    ¬ (∀ first second middle : Fin 6, first ≠ second → middle ≠ first → middle ≠ second →
        Real.sqrt (fieldFenceWeight first middle * fieldFenceWeight middle second)
          ≤ ∑ other ∈ (Finset.univ \ ({first, second} : Finset (Fin 6))).erase middle,
              Real.sqrt (fieldFenceWeight first other * fieldFenceWeight other second)) := by
  intro hpolygon
  have hrow := hpolygon 0 4 2 (by decide) (by decide) (by decide)
  have hsum : ∑ other ∈ (Finset.univ \ ({(0 : Fin 6), 4} : Finset (Fin 6))).erase 2,
      Real.sqrt (fieldFenceWeight 0 other * fieldFenceWeight other 4) = 0 := by
    have hset : (Finset.univ \ ({(0 : Fin 6), 4} : Finset (Fin 6))).erase 2
        = ({1, 3, 5} : Finset (Fin 6)) := by decide
    rw [hset]
    norm_num [Finset.sum_insert, fieldFenceWeight]
  have hleft : Real.sqrt (fieldFenceWeight 0 2 * fieldFenceWeight 2 4)
      = Real.sqrt (1 / 8 : ℝ) := by
    norm_num [fieldFenceWeight]
  rw [hsum, hleft] at hrow
  have hpos : (0 : ℝ) < Real.sqrt (1 / 8 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  linarith

end Gtz
