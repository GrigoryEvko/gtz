/-
# The single-block flat-trace law

At a crux of the (6,3) chart problem every active triple `T` carries a second-order form
`q_T` on the chart directions `X` in `R^{3 x 3}`.  The form has two parts.  The curvature
part is `|X^T b|^2 - |X a|^2`, with `a = V^T y` and `b = K^T y` the two frame parts of the
unit tight vector `y` of the triple.  The concavity part is `- u(X)^T N u(X)`, with the
motion `u(X) = K (X a) + V (X^T b)` and the pseudo-inverse `N` of the level block on the
plane orthogonal to `y`.  This module reads one block alone.  The frames `V` and `K` are
the rows of the ambient frames at the three atoms of the triple.  Then `V V^T + K K^T = 1`,
and the tight vector satisfies `V V^T y = w y` atom by atom, with `w_c = t_c + v` the level
weights of the triple.  The level block of the triple is
`P[T] - diag(t_T) - v * 1 = P[T] - diag(w)`.

**The law.**  Under the strict floor `0 < w_c < 1` at the three atoms, the trace of `q_T`
over the plane `b^T X a = 0` is negative.  `singleBlock_flatTrace_neg` states it, and
`exists_flat_chart_descent_of_tightBlock` gives a chart direction `X` with `b^T X a = 0` and
`q_T(X) < 0`.  The proof uses only four properties of the pseudo-inverse.  It is symmetric,
it is positive semidefinite, it kills `y`, and `N (V V^T - diag w) = 1 - y y^T`.

## The six steps

1. The summed block identity.  The outer square of the motion, summed over the nine matrix
   units, is `|a|^2 K K^T + |b|^2 V V^T + (K b)(V a)^T + (V a)(K b)^T`
   (`sum_blockMotion_atomMatrix_eq`).
2. The nine traces.  The sum of the curvature over the nine units is `3 (|b|^2 - |a|^2)`.
   The sum of the concavity is the trace of `N` against the summed outer square, which is
   `s tr N + (1 - 2 s)(2 + sum_c w_c N_cc) - 2 Q`, with `s = sum_c w_c y_c^2` and
   `Q = (w y)^T N (w y)` (`trace_pseudoInverse_mul_summed_eq`).
3. The gradient direction `g = b a^T` has `|g|^2 = s (1 - s)`, curvature
   `s (1 - s)(1 - 2 s)`, and motion `(s + (1 - 2 s) w) y`.  Then
   `q_T(g) = s (1 - s)(1 - 2 s) - (1 - 2 s)^2 Q`.
4. The flat trace is the nine trace minus `q_T(g) / |g|^2`
   (`sum_bilinear_flatProjection_eq`).  It equals `- tr(N G)` with
   `G = diag(s + (1 - 2 s) w) - kappa z z^T`, `z = (w - s) y`, and
   `kappa = (s^2 + (1 - s)^2) / (s (1 - s))` (`sum_blockSecondForm_flatProjection_eq`).
5. `N = B^T B` by the spectral theorem, and each row `x` of `B` is orthogonal to `y`.  The
   trace `tr(N G)` is the sum over the rows of `x^T diag(s + (1 - 2 s) w) x - kappa (z . x)^2`
   (`downdateTrace_pos`).
6. Each row term is positive when the row is nonzero (`downdate_pos_on_plane`).  The shift
   of `z` by a multiple of `y` is free on the plane.  The shift to
   `beta = s^2 / (s^2 + (1 - s)^2)` makes the weighted Cauchy-Schwarz bound sharp.  The
   bound is then `sum_c y_c^2 (w_c - beta)^2 / Wt_c < 1 / kappa`
   (`sum_sq_div_shiftedWeight_lt`), from the strict convexity chord
   `(w - beta)^2 / Wt(w) < (1 - w) beta^2 / s + w (1 - beta)^2 / (1 - s)` (`chord_lt`) and
   the endpoint average `(1 - s) beta^2 / s + s (1 - beta)^2 / (1 - s) = 1 / kappa`
   (`chord_endpoint_average`).  Here `Wt(w) = s + (1 - 2 s) w`.

## The split of the flat subspace

The flat subspace `b^T X a = 0` has three orthogonal parts.  `E_A` is the set of directions
`c a^T` with `c` orthogonal to `b`, and `E_B` is the set of directions `b d^T` with `d`
orthogonal to `a`.  The remaining part is the set of directions with `X^T b = 0` and
`X a = 0`.  The block form is zero there, because the form depends on `X` only through
`X^T b` and `X a`.  The metric is `|c a^T + b d^T|^2 = s |c|^2 + (1 - s) |d|^2`.
`blockTraceEA` and `blockTraceEB` are the traces of the block form over an orthonormal basis
of each part, written with the plane projector `perpProjector`.

On `E_A` the form is `q(c a^T) = - s^2 |c|^2 - s^2 (K c)^T N (K c)`, negative at every
nonzero direction (`blockSecondForm_vecMulVec_left`).  Its trace is
`- s tr(N (1 - w)) + s Q / (1 - s)` (`blockTraceEA_eq`).  On `E_B` the form is
`q(b d^T) = (1 - s)^2 (|d|^2 - (V d)^T N (V d))`, which has no fixed sign
(`blockSecondForm_vecMulVec_right`).  Its trace is `- (1 - s) tr(N w) + (1 - s) Q / s`
(`blockTraceEB_eq`).  The sum of the two traces is the flat trace of the theorem
(`sum_blockSecondForm_flatProjection_eq_add`).

**The sharper law.**  The two partial traces are negative under the same hypotheses.
`singleBlock_flatTrace_EA_neg` comes from the pointwise negativity.
`singleBlock_flatTrace_EB_neg` is the inequality `Q < s tr(N w)`.  By the argument of the
total, it reduces to `s w - z z^T > 0` on the plane orthogonal to `y`
(`sq_sum_downdateVec_mul_lt`).  In the probability vector `p = y^2` with
`E = sum_c p_c / w_c`, the shift of `z` to `(w - 1/E) y` is free on the plane, and the
weighted Cauchy-Schwarz bound then reads `s - 1/E < s`.  No chord bound is necessary for
this half, and it is strict because `E` is finite.  `singleBlock_flatTrace_neg_of_split`
gives the total again from the two halves, without the chord.

The two halves hold at 422 of 422 random floor blocks and at 114 of 114 data blocks.  The
sum of the two traces is the flat trace at 256 bits, with residuals `4e-72` and `3e-70`
(`scratchpad/fakecrux/logs/qmain_eab.log`).

The gradients of the other blocks have a component in `E_A` with weight approximately
`pi^2 (1 - s') / s` and a component in `E_B` with weight approximately `beta^2 s' / (1 - s)`,
where `pi = a_T . a_T'`, `beta = b_T . b_T'`, and `s'` is the chart mass of the other block.
The common-direction combination stays open.

## The measured record

The law holds at 114 of 114 active blocks of the sixteen data and at 562 of 562 random
tight blocks with the strict floor (`scratchpad/fakecrux/logs/qmain_singleblock.log`).  It
does NOT hold at 1116 of 2428 random tight blocks WITHOUT the floor.  In this form the floor
is necessary and sufficient.  The matrix `G` is positive semidefinite on the plane at 20000
of 20000 random `(w, y)` and at 17314 of 17314 crux-shaped ones, with worst least eigenvalue
`+0.007` (`logs/qmain_gcond.log`).  All residuals are at most `1e-70`.

## What this law does not do

This theorem does NOT close the flat-critical descent law
`Gtz.FlatCriticalDescentLawSixThree`.  That law needs ONE direction that is a descent
direction for ALL active blocks at the same time.  This law gives one direction for EACH
block, and the directions can be different from block to block.
-/
import Mathlib
import Gtz.Wave.ChartSecondOrderDescent
import Gtz.Quantitative.TwoMomentCertificate
import Gtz.Wave.SupportTwoRayleighKill

namespace Gtz
open scoped Matrix

/-! ## Part I: the real inequalities -/

/-- `Wt(w) = s + (1 - 2s) w = (1 - w) s + w (1 - s)`. -/
theorem shiftedWeight_eq (chartMass weight : ℝ) :
    chartMass + (1 - 2 * chartMass) * weight
      = (1 - weight) * chartMass + weight * (1 - chartMass) := by ring

/-- The shifted weight is positive for a chart mass in `(0, 1)` and a weight in `[0, 1]`. -/
theorem shiftedWeight_pos {chartMass weight : ℝ} (hmass0 : 0 < chartMass)
    (hmass1 : chartMass < 1) (hweight0 : 0 ≤ weight) (hweight1 : weight ≤ 1) :
    0 < chartMass + (1 - 2 * chartMass) * weight := by
  rw [shiftedWeight_eq]
  rcases le_or_gt chartMass (1 - chartMass) with hcase | hcase
  · nlinarith [mul_nonneg hweight0 (sub_nonneg.mpr hcase)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hweight1) (sub_nonneg.mpr hcase.le)]

/-- **THE CONVEXITY CHORD, STRICT.**  For `0 < w < 1` the value `(w - beta)^2 / Wt(w)` is
strictly below the chord through the endpoint values. -/
theorem chord_lt {chartMass weight beta : ℝ} (hmass0 : 0 < chartMass) (hmass1 : chartMass < 1)
    (hweight0 : 0 < weight) (hweight1 : weight < 1) (hbeta0 : 0 < beta) (hbeta1 : beta < 1) :
    (weight - beta) ^ 2 / (chartMass + (1 - 2 * chartMass) * weight)
      < (1 - weight) * (beta ^ 2 / chartMass) + weight * ((1 - beta) ^ 2 / (1 - chartMass)) := by
  have hshift := shiftedWeight_pos hmass0 hmass1 (le_of_lt hweight0) (le_of_lt hweight1)
  have hgap : 0 < 1 - chartMass := by linarith
  have hcross : 0 < chartMass * (1 - beta) + (1 - chartMass) * beta := by positivity
  rw [div_lt_iff₀ hshift]
  have hkey : (chartMass + (1 - 2 * chartMass) * weight)
        * ((1 - weight) * (beta ^ 2 / chartMass) + weight * ((1 - beta) ^ 2 / (1 - chartMass)))
      - (weight - beta) ^ 2
      = weight * (1 - weight) * (chartMass * (1 - beta) + (1 - chartMass) * beta) ^ 2
        / (chartMass * (1 - chartMass)) := by
    field_simp
    ring
  have hpos : 0 < weight * (1 - weight) * (chartMass * (1 - beta) + (1 - chartMass) * beta) ^ 2
      / (chartMass * (1 - chartMass)) := by
    have : 0 < 1 - weight := by linarith
    positivity
  linarith

/-- The scale `kappa = (s^2 + (1 - s)^2) / (s (1 - s))` of the downdate. -/
noncomputable def chordScale (chartMass : ℝ) : ℝ :=
  (chartMass ^ 2 + (1 - chartMass) ^ 2) / (chartMass * (1 - chartMass))

/-- The shift `beta = s^2 / (s^2 + (1 - s)^2)` that makes the Cauchy-Schwarz bound sharp. -/
noncomputable def chordShift (chartMass : ℝ) : ℝ :=
  chartMass ^ 2 / (chartMass ^ 2 + (1 - chartMass) ^ 2)

/-- The shift is positive. -/
theorem chordShift_pos {chartMass : ℝ} (hmass0 : 0 < chartMass) : 0 < chordShift chartMass := by
  unfold chordShift; positivity

/-- The shift is below one. -/
theorem chordShift_lt_one {chartMass : ℝ} (hmass0 : 0 < chartMass) (hmass1 : chartMass < 1) :
    chordShift chartMass < 1 := by
  unfold chordShift
  have hgap : 0 < 1 - chartMass := by linarith
  rw [div_lt_one (by positivity)]
  nlinarith

/-- The scale `kappa` is positive. -/
theorem chordScale_pos {chartMass : ℝ} (hmass0 : 0 < chartMass) (hmass1 : chartMass < 1) :
    0 < chordScale chartMass := by
  unfold chordScale
  have hgap : 0 < 1 - chartMass := by linarith
  positivity

/-- The chord value at the two endpoints, averaged with masses `1 - s` and `s`, is `1 / kappa`. -/
theorem chord_endpoint_average {chartMass : ℝ} (hmass0 : 0 < chartMass) (hmass1 : chartMass < 1) :
    (1 - chartMass) * (chordShift chartMass ^ 2 / chartMass)
        + chartMass * ((1 - chordShift chartMass) ^ 2 / (1 - chartMass))
      = (chordScale chartMass)⁻¹ := by
  have hgap : 0 < 1 - chartMass := by linarith
  have hsq : 0 < chartMass ^ 2 + (1 - chartMass) ^ 2 := by positivity
  unfold chordShift chordScale
  field_simp
  ring

/-- Masses of total one have a positive member. -/
theorem exists_sq_pos_of_sum_eq_one {tightVec : Fin 3 → ℝ}
    (hunit : ∑ atomIndex, tightVec atomIndex ^ 2 = 1) :
    ∃ atomIndex ∈ (Finset.univ : Finset (Fin 3)), 0 < tightVec atomIndex ^ 2 := by
  by_contra hcontra
  have hall : ∀ atomIndex ∈ (Finset.univ : Finset (Fin 3)), tightVec atomIndex ^ 2 ≤ 0 :=
    fun atomIndex hmem => le_of_not_gt fun hgt => hcontra ⟨atomIndex, hmem, hgt⟩
  have hzero : ∑ atomIndex, tightVec atomIndex ^ 2 = 0 :=
    Finset.sum_eq_zero fun atomIndex hmem => le_antisymm (hall atomIndex hmem) (sq_nonneg _)
  linarith

/-- The chart mass `s = sum_c w_c y_c^2` is positive when the weights are. -/
theorem chartMass_pos {weight tightVec : Fin 3 → ℝ}
    (hweight0 : ∀ atomIndex, 0 < weight atomIndex)
    (hunit : ∑ atomIndex, tightVec atomIndex ^ 2 = 1) :
    0 < ∑ atomIndex, weight atomIndex * tightVec atomIndex ^ 2 := by
  obtain ⟨atomIndex, -, hpos⟩ := exists_sq_pos_of_sum_eq_one hunit
  exact Finset.sum_pos' (fun other _ => mul_nonneg (le_of_lt (hweight0 other)) (sq_nonneg _))
    ⟨atomIndex, Finset.mem_univ _, mul_pos (hweight0 atomIndex) hpos⟩

/-- The chart mass is below one when the weights are. -/
theorem chartMass_lt_one {weight tightVec : Fin 3 → ℝ}
    (hweight1 : ∀ atomIndex, weight atomIndex < 1)
    (hunit : ∑ atomIndex, tightVec atomIndex ^ 2 = 1) :
    ∑ atomIndex, weight atomIndex * tightVec atomIndex ^ 2 < 1 := by
  obtain ⟨atomIndex, -, hpos⟩ := exists_sq_pos_of_sum_eq_one hunit
  have hle : ∀ other ∈ (Finset.univ : Finset (Fin 3)),
      weight other * tightVec other ^ 2 ≤ 1 * tightVec other ^ 2 :=
    fun other _ => mul_le_mul_of_nonneg_right (le_of_lt (hweight1 other)) (sq_nonneg _)
  have hlt : weight atomIndex * tightVec atomIndex ^ 2 < 1 * tightVec atomIndex ^ 2 :=
    mul_lt_mul_of_pos_right (hweight1 atomIndex) hpos
  calc ∑ other, weight other * tightVec other ^ 2 < ∑ other, 1 * tightVec other ^ 2 :=
      Finset.sum_lt_sum hle ⟨atomIndex, Finset.mem_univ _, hlt⟩
    _ = 1 := by simp [hunit]

/-- **THE PROBABILITY INEQUALITY.**  With masses `y_c^2` of total one, weights in `(0, 1)`, and
`s` the mean weight, the mean of `(w - beta)^2 / Wt(w)` is strictly below `1 / kappa`. -/
theorem sum_sq_div_shiftedWeight_lt {weight tightVec : Fin 3 → ℝ}
    (hweight0 : ∀ atomIndex, 0 < weight atomIndex) (hweight1 : ∀ atomIndex, weight atomIndex < 1)
    (hunit : ∑ atomIndex, tightVec atomIndex ^ 2 = 1) :
    let chartMass := ∑ atomIndex, weight atomIndex * tightVec atomIndex ^ 2
    ∑ atomIndex, tightVec atomIndex ^ 2
        * ((weight atomIndex - chordShift chartMass) ^ 2
          / (chartMass + (1 - 2 * chartMass) * weight atomIndex))
      < (chordScale chartMass)⁻¹ := by
  intro chartMass
  have hmassNonneg : ∀ atomIndex, 0 ≤ tightVec atomIndex ^ 2 := fun _ => sq_nonneg _
  have hmass0 : 0 < chartMass := chartMass_pos hweight0 hunit
  have hmass1 : chartMass < 1 := chartMass_lt_one hweight1 hunit
  have hbeta0 := chordShift_pos hmass0
  have hbeta1 := chordShift_lt_one hmass0 hmass1
  have hterm : ∀ atomIndex ∈ (Finset.univ : Finset (Fin 3)),
      tightVec atomIndex ^ 2
          * ((weight atomIndex - chordShift chartMass) ^ 2
            / (chartMass + (1 - 2 * chartMass) * weight atomIndex))
        ≤ tightVec atomIndex ^ 2
          * ((1 - weight atomIndex) * (chordShift chartMass ^ 2 / chartMass)
            + weight atomIndex * ((1 - chordShift chartMass) ^ 2 / (1 - chartMass))) :=
    fun atomIndex _ => mul_le_mul_of_nonneg_left
      (le_of_lt (chord_lt hmass0 hmass1 (hweight0 atomIndex) (hweight1 atomIndex) hbeta0 hbeta1))
      (hmassNonneg atomIndex)
  obtain ⟨witness, -, hpos⟩ := exists_sq_pos_of_sum_eq_one hunit
  have hstrict : tightVec witness ^ 2
        * ((weight witness - chordShift chartMass) ^ 2
          / (chartMass + (1 - 2 * chartMass) * weight witness))
      < tightVec witness ^ 2
        * ((1 - weight witness) * (chordShift chartMass ^ 2 / chartMass)
          + weight witness * ((1 - chordShift chartMass) ^ 2 / (1 - chartMass))) :=
    mul_lt_mul_of_pos_left
      (chord_lt hmass0 hmass1 (hweight0 witness) (hweight1 witness) hbeta0 hbeta1) hpos
  have hsumLt := Finset.sum_lt_sum hterm ⟨witness, Finset.mem_univ _, hstrict⟩
  have hsumEq : ∑ atomIndex, tightVec atomIndex ^ 2
        * ((1 - weight atomIndex) * (chordShift chartMass ^ 2 / chartMass)
          + weight atomIndex * ((1 - chordShift chartMass) ^ 2 / (1 - chartMass)))
      = (1 - chartMass) * (chordShift chartMass ^ 2 / chartMass)
        + chartMass * ((1 - chordShift chartMass) ^ 2 / (1 - chartMass)) := by
    have hexpand : ∀ atomIndex : Fin 3, tightVec atomIndex ^ 2
          * ((1 - weight atomIndex) * (chordShift chartMass ^ 2 / chartMass)
            + weight atomIndex * ((1 - chordShift chartMass) ^ 2 / (1 - chartMass)))
        = (chordShift chartMass ^ 2 / chartMass) * tightVec atomIndex ^ 2
          - (chordShift chartMass ^ 2 / chartMass) * (weight atomIndex * tightVec atomIndex ^ 2)
          + ((1 - chordShift chartMass) ^ 2 / (1 - chartMass))
            * (weight atomIndex * tightVec atomIndex ^ 2) := fun atomIndex => by ring
    rw [Finset.sum_congr rfl fun atomIndex _ => hexpand atomIndex, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hunit]
    ring
  rw [hsumEq, chord_endpoint_average hmass0 hmass1] at hsumLt
  exact hsumLt

/-- **WEIGHTED CAUCHY-SCHWARZ** with positive weights `d`. -/
theorem weighted_cauchySchwarz_three {denominator : Fin 3 → ℝ}
    (hpos : ∀ atomIndex, 0 < denominator atomIndex)
    (left right : Fin 3 → ℝ) :
    (∑ atomIndex, left atomIndex * right atomIndex) ^ 2
      ≤ (∑ atomIndex, left atomIndex ^ 2 / denominator atomIndex)
        * ∑ atomIndex, denominator atomIndex * right atomIndex ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3))
    (fun atomIndex => left atomIndex / Real.sqrt (denominator atomIndex))
    (fun atomIndex => Real.sqrt (denominator atomIndex) * right atomIndex)
  have hproduct : ∀ atomIndex, left atomIndex / Real.sqrt (denominator atomIndex)
      * (Real.sqrt (denominator atomIndex) * right atomIndex)
      = left atomIndex * right atomIndex := by
    intro atomIndex
    have hsqrt : 0 < Real.sqrt (denominator atomIndex) := Real.sqrt_pos.mpr (hpos atomIndex)
    field_simp
  have hleft : ∀ atomIndex, (left atomIndex / Real.sqrt (denominator atomIndex)) ^ 2
      = left atomIndex ^ 2 / denominator atomIndex := by
    intro atomIndex
    rw [div_pow, Real.sq_sqrt (le_of_lt (hpos atomIndex))]
  have hright : ∀ atomIndex, (Real.sqrt (denominator atomIndex) * right atomIndex) ^ 2
      = denominator atomIndex * right atomIndex ^ 2 := by
    intro atomIndex
    rw [mul_pow, Real.sq_sqrt (le_of_lt (hpos atomIndex))]
  simp only [hproduct, hleft, hright] at hcs
  exact hcs

/-- **THE DOWNDATE IS POSITIVE DEFINITE ON THE PLANE.**  For `x` orthogonal to `y` and nonzero,
`x^T Wt x - kappa (z . x)^2 > 0`, with `z = (w - s) y`.  The shift by `beta` is free on the
plane, then Cauchy-Schwarz against the weights `Wt`, then the probability inequality. -/
theorem downdate_pos_on_plane {weight tightVec probe : Fin 3 → ℝ}
    (hweight0 : ∀ atomIndex, 0 < weight atomIndex) (hweight1 : ∀ atomIndex, weight atomIndex < 1)
    (hunit : ∑ atomIndex, tightVec atomIndex ^ 2 = 1)
    (horthogonal : ∑ atomIndex, probe atomIndex * tightVec atomIndex = 0) (hne : probe ≠ 0) :
    let chartMass := ∑ atomIndex, weight atomIndex * tightVec atomIndex ^ 2
    chordScale chartMass
        * (∑ atomIndex, (weight atomIndex - chartMass) * tightVec atomIndex * probe atomIndex) ^ 2
      < ∑ atomIndex,
        (chartMass + (1 - 2 * chartMass) * weight atomIndex) * probe atomIndex ^ 2 := by
  intro chartMass
  have hmass0 : 0 < chartMass := chartMass_pos hweight0 hunit
  have hmass1 : chartMass < 1 := chartMass_lt_one hweight1 hunit
  have hexpect := sum_sq_div_shiftedWeight_lt hweight0 hweight1 hunit
  simp only at hexpect
  have hkappa := chordScale_pos hmass0 hmass1
  have hdenominator : ∀ atomIndex, 0 < chartMass + (1 - 2 * chartMass) * weight atomIndex :=
    fun atomIndex => shiftedWeight_pos hmass0 hmass1 (le_of_lt (hweight0 atomIndex))
      (le_of_lt (hweight1 atomIndex))
  have hshift : ∑ atomIndex, (weight atomIndex - chartMass) * tightVec atomIndex * probe atomIndex
      = ∑ atomIndex, ((weight atomIndex - chordShift chartMass) * tightVec atomIndex)
          * probe atomIndex := by
    have hdiff : ∑ atomIndex, (weight atomIndex - chartMass) * tightVec atomIndex * probe atomIndex
        - ∑ atomIndex, ((weight atomIndex - chordShift chartMass) * tightVec atomIndex)
            * probe atomIndex
        = (chordShift chartMass - chartMass)
          * ∑ atomIndex, probe atomIndex * tightVec atomIndex := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun atomIndex _ => by ring
    rw [horthogonal, mul_zero] at hdiff
    linarith
  have hcs := weighted_cauchySchwarz_three hdenominator
    (fun atomIndex => (weight atomIndex - chordShift chartMass) * tightVec atomIndex) probe
  have hexpand : ∑ atomIndex, ((weight atomIndex - chordShift chartMass) * tightVec atomIndex) ^ 2
        / (chartMass + (1 - 2 * chartMass) * weight atomIndex)
      = ∑ atomIndex, tightVec atomIndex ^ 2
          * ((weight atomIndex - chordShift chartMass) ^ 2
            / (chartMass + (1 - 2 * chartMass) * weight atomIndex)) :=
    Finset.sum_congr rfl fun atomIndex _ => by ring
  rw [hexpand] at hcs
  have hquad : 0 < ∑ atomIndex,
      (chartMass + (1 - 2 * chartMass) * weight atomIndex) * probe atomIndex ^ 2 := by
    obtain ⟨atomIndex, hne'⟩ := Function.ne_iff.mp hne
    refine Finset.sum_pos' (fun other _ => mul_nonneg (le_of_lt (hdenominator other)) (sq_nonneg _))
      ⟨atomIndex, Finset.mem_univ _, mul_pos (hdenominator atomIndex)
        (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hne')))⟩
  rw [hshift]
  calc chordScale chartMass
        * (∑ atomIndex, ((weight atomIndex - chordShift chartMass) * tightVec atomIndex)
          * probe atomIndex) ^ 2
      ≤ chordScale chartMass
        * ((∑ atomIndex, tightVec atomIndex ^ 2
            * ((weight atomIndex - chordShift chartMass) ^ 2
              / (chartMass + (1 - 2 * chartMass) * weight atomIndex)))
          * ∑ atomIndex,
            (chartMass + (1 - 2 * chartMass) * weight atomIndex) * probe atomIndex ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (le_of_lt hkappa)
    _ < chordScale chartMass
        * ((chordScale chartMass)⁻¹
          * ∑ atomIndex,
            (chartMass + (1 - 2 * chartMass) * weight atomIndex) * probe atomIndex ^ 2) := by
        gcongr
    _ = ∑ atomIndex,
          (chartMass + (1 - 2 * chartMass) * weight atomIndex) * probe atomIndex ^ 2 := by
        rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hkappa), one_mul]

/-! ## Part II: the block algebra -/

/-- **THE BLOCK MOTION** `u(X) = Kt (X a) + Vt (X^T b)` of a chart direction. -/
noncomputable def blockMotion (frameV frameK : Matrix (Fin 3) (Fin 3) ℝ)
    (chartPart complementPart : Fin 3 → ℝ) (dir : Matrix (Fin 3) (Fin 3) ℝ) : Fin 3 → ℝ :=
  frameK *ᵥ (dir *ᵥ chartPart) + frameV *ᵥ (dirᵀ *ᵥ complementPart)

/-- **THE BLOCK CURVATURE** `|X^T b|^2 - |X a|^2` of a chart direction. -/
noncomputable def blockCurvature (chartPart complementPart : Fin 3 → ℝ)
    (dir : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (dirᵀ *ᵥ complementPart) ⬝ᵥ (dirᵀ *ᵥ complementPart)
    - (dir *ᵥ chartPart) ⬝ᵥ (dir *ᵥ chartPart)

/-- **THE BLOCK SECOND-ORDER FORM** `q(X) = Curv(X) - u(X)^T N u(X)`. -/
noncomputable def blockSecondForm (frameV frameK : Matrix (Fin 3) (Fin 3) ℝ)
    (chartPart complementPart : Fin 3 → ℝ) (pseudoInverse : Matrix (Fin 3) (Fin 3) ℝ)
    (dir : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  blockCurvature chartPart complementPart dir
    - blockMotion frameV frameK chartPart complementPart dir
      ⬝ᵥ (pseudoInverse *ᵥ blockMotion frameV frameK chartPart complementPart dir)

/-- The motion of a matrix unit, entry by entry. -/
theorem blockMotion_single_apply (frameV frameK : Matrix (Fin 3) (Fin 3) ℝ)
    (chartPart complementPart : Fin 3 → ℝ) (rowDir colDir atomIndex : Fin 3) :
    blockMotion frameV frameK chartPart complementPart (Matrix.single rowDir colDir (1 : ℝ))
        atomIndex
      = frameK atomIndex rowDir * chartPart colDir
        + frameV atomIndex colDir * complementPart rowDir := by
  rw [blockMotion, Pi.add_apply, Matrix.transpose_single, Matrix.single_mulVec,
    Matrix.single_mulVec, mulVec_update_zero_apply, mulVec_update_zero_apply]
  ring

/-- **THE SUMMED BLOCK IDENTITY.**  The outer square of the motion, summed over the nine matrix
units, is `|a|^2 Kt Kt^T + |b|^2 Vt Vt^T + (Kt b)(Vt a)^T + (Vt a)(Kt b)^T`. -/
theorem sum_blockMotion_atomMatrix_eq (frameV frameK : Matrix (Fin 3) (Fin 3) ℝ)
    (chartPart complementPart : Fin 3 → ℝ) :
    ∑ rowDir : Fin 3, ∑ colDir : Fin 3,
        atomMatrix (blockMotion frameV frameK chartPart complementPart
          (Matrix.single rowDir colDir (1 : ℝ)))
      = (chartPart ⬝ᵥ chartPart) • (frameK * frameKᵀ)
        + (complementPart ⬝ᵥ complementPart) • (frameV * frameVᵀ)
        + Matrix.vecMulVec (frameK *ᵥ complementPart) (frameV *ᵥ chartPart)
        + Matrix.vecMulVec (frameV *ᵥ chartPart) (frameK *ᵥ complementPart) := by
  have hKK : ∀ rowIndex colIndex : Fin 3,
      ∑ dirIndex : Fin 3, frameK rowIndex dirIndex * frameK colIndex dirIndex
        = (frameK * frameKᵀ) rowIndex colIndex := by
    intro rowIndex colIndex
    simp [Matrix.mul_apply, Matrix.transpose_apply]
  have hVV : ∀ rowIndex colIndex : Fin 3,
      ∑ dirIndex : Fin 3, frameV rowIndex dirIndex * frameV colIndex dirIndex
        = (frameV * frameVᵀ) rowIndex colIndex := by
    intro rowIndex colIndex
    simp [Matrix.mul_apply, Matrix.transpose_apply]
  have hKb : ∀ rowIndex : Fin 3,
      ∑ dirIndex : Fin 3, frameK rowIndex dirIndex * complementPart dirIndex
        = (frameK *ᵥ complementPart) rowIndex := fun _ => rfl
  have hVa : ∀ rowIndex : Fin 3,
      ∑ dirIndex : Fin 3, frameV rowIndex dirIndex * chartPart dirIndex
        = (frameV *ᵥ chartPart) rowIndex := fun _ => rfl
  have haa : chartPart ⬝ᵥ chartPart = ∑ dirIndex : Fin 3, chartPart dirIndex * chartPart dirIndex :=
    rfl
  have hbb : complementPart ⬝ᵥ complementPart
      = ∑ dirIndex : Fin 3, complementPart dirIndex * complementPart dirIndex := rfl
  ext rowIndex colIndex
  simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, atomMatrix,
    Matrix.vecMulVec_apply, blockMotion_single_apply, ← hKK, ← hVV, ← hKb, ← hVa, haa, hbb,
    Fin.sum_univ_three]
  ring

/-- The nine-direction trace of the curvature is `3 (|b|^2 - |a|^2)`. -/
theorem sum_blockCurvature_single_eq (chartPart complementPart : Fin 3 → ℝ) :
    ∑ rowDir : Fin 3, ∑ colDir : Fin 3,
        blockCurvature chartPart complementPart (Matrix.single rowDir colDir (1 : ℝ))
      = 3 * (complementPart ⬝ᵥ complementPart - chartPart ⬝ᵥ chartPart) := by
  have hterm : ∀ rowDir colDir : Fin 3,
      blockCurvature chartPart complementPart (Matrix.single rowDir colDir (1 : ℝ))
        = complementPart rowDir ^ 2 - chartPart colDir ^ 2 := by
    intro rowDir colDir
    rw [blockCurvature, Matrix.transpose_single, Matrix.single_mulVec, Matrix.single_mulVec]
    simp [dotProduct, Function.update_apply, Finset.sum_ite_eq', sq]
  simp only [hterm, dotProduct, Fin.sum_univ_three]
  ring

/-- The nine-direction trace of the concavity is the trace of `N` against the summed outer
square. -/
theorem sum_blockMotion_dotProduct_pseudoInverse_eq (frameV frameK : Matrix (Fin 3) (Fin 3) ℝ)
    (chartPart complementPart : Fin 3 → ℝ) (pseudoInverse : Matrix (Fin 3) (Fin 3) ℝ) :
    ∑ rowDir : Fin 3, ∑ colDir : Fin 3,
        blockMotion frameV frameK chartPart complementPart (Matrix.single rowDir colDir (1 : ℝ))
          ⬝ᵥ (pseudoInverse *ᵥ blockMotion frameV frameK chartPart complementPart
            (Matrix.single rowDir colDir (1 : ℝ)))
      = Matrix.trace (pseudoInverse * ∑ rowDir : Fin 3, ∑ colDir : Fin 3,
          atomMatrix (blockMotion frameV frameK chartPart complementPart
            (Matrix.single rowDir colDir (1 : ℝ)))) := by
  rw [Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun rowDir _ => ?_
  rw [Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun colDir _ => ?_
  rw [atomMatrix, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]

/-- **THE FROBENIUS PAIRING** of two chart directions. -/
def frobeniusPairing (left right : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ∑ rowIndex : Fin 3, ∑ colIndex : Fin 3, left rowIndex colIndex * right rowIndex colIndex

/-- **THE FLAT PROJECTION** of a chart direction off the gradient direction. -/
noncomputable def flatProjection (gradient dir : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  dir - (frobeniusPairing gradient dir / frobeniusPairing gradient gradient) • gradient

/-- The pairing is linear in the second slot along a scaled subtraction. -/
theorem frobeniusPairing_sub_smul (gradient dir : Matrix (Fin 3) (Fin 3) ℝ) (scale : ℝ) :
    frobeniusPairing gradient (dir - scale • gradient)
      = frobeniusPairing gradient dir - scale * frobeniusPairing gradient gradient := by
  simp only [frobeniusPairing, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, mul_sub,
    Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun rowIndex _ => Finset.sum_congr rfl fun colIndex _ => by ring

/-- The flat projection is orthogonal to the gradient. -/
theorem frobeniusPairing_flatProjection (gradient dir : Matrix (Fin 3) (Fin 3) ℝ)
    (hne : frobeniusPairing gradient gradient ≠ 0) :
    frobeniusPairing gradient (flatProjection gradient dir) = 0 := by
  rw [flatProjection, frobeniusPairing_sub_smul, div_mul_cancel₀ _ hne, sub_self]

/-- The pairing of a matrix with a matrix unit reads one entry. -/
theorem frobeniusPairing_single (gradient : Matrix (Fin 3) (Fin 3) ℝ) (rowDir colDir : Fin 3) :
    frobeniusPairing gradient (Matrix.single rowDir colDir (1 : ℝ)) = gradient rowDir colDir := by
  simp [frobeniusPairing, Matrix.single_apply, ite_and, Finset.sum_ite_eq]

/-- The matrix units expand a matrix with its own entries as coefficients. -/
theorem sum_entry_smul_single (form : Matrix (Fin 3) (Fin 3) ℝ) :
    ∑ rowIndex : Fin 3, ∑ colIndex : Fin 3,
        form rowIndex colIndex • Matrix.single rowIndex colIndex (1 : ℝ) = form := by
  ext rowIndex colIndex
  simp [Matrix.sum_apply, Matrix.single_apply, ite_and, Finset.sum_ite_eq']

/-- **THE FLAT TRACE OF A QUADRATIC FORM** is the nine-direction trace minus the value at the
gradient over its squared length.  The form is given by a symmetric bilinear function. -/
theorem sum_bilinear_flatProjection_eq
    (bilinear : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → ℝ)
    (hadd : ∀ first second third, bilinear (first + second) third
      = bilinear first third + bilinear second third)
    (hsmul : ∀ (scale : ℝ) first third,
      bilinear (scale • first) third = scale * bilinear first third)
    (hsymm : ∀ first third, bilinear first third = bilinear third first)
    (gradient : Matrix (Fin 3) (Fin 3) ℝ) (hne : frobeniusPairing gradient gradient ≠ 0) :
    ∑ rowDir : Fin 3, ∑ colDir : Fin 3,
        bilinear (flatProjection gradient (Matrix.single rowDir colDir (1 : ℝ)))
          (flatProjection gradient (Matrix.single rowDir colDir (1 : ℝ)))
      = (∑ rowDir : Fin 3, ∑ colDir : Fin 3,
          bilinear (Matrix.single rowDir colDir (1 : ℝ)) (Matrix.single rowDir colDir (1 : ℝ)))
        - bilinear gradient gradient / frobeniusPairing gradient gradient := by
  have hsub : ∀ first second third, bilinear (first - second) third
      = bilinear first third - bilinear second third := by
    intro first second third
    rw [sub_eq_add_neg, hadd, ← neg_one_smul ℝ second, hsmul]
    ring
  have hsubRight : ∀ first second third, bilinear third (first - second)
      = bilinear third first - bilinear third second := by
    intro first second third
    rw [hsymm, hsub, hsymm first third, hsymm second third]
  have hsmulRight : ∀ (scale : ℝ) first third, bilinear third (scale • first)
      = scale * bilinear third first := by
    intro scale first third
    rw [hsymm, hsmul, hsymm]
  -- the additive map `X ↦ bilinear X gradient`
  let pairing : Matrix (Fin 3) (Fin 3) ℝ →+ ℝ :=
    AddMonoidHom.mk' (fun dir => bilinear dir gradient)
      fun first second => hadd first second gradient
  have hpairingSum : ∑ rowDir : Fin 3, ∑ colDir : Fin 3,
      (frobeniusPairing gradient (Matrix.single rowDir colDir (1 : ℝ))
        / frobeniusPairing gradient gradient)
        * bilinear (Matrix.single rowDir colDir (1 : ℝ)) gradient
      = bilinear gradient gradient / frobeniusPairing gradient gradient := by
    have hexpand : ∀ rowDir colDir : Fin 3,
        (frobeniusPairing gradient (Matrix.single rowDir colDir (1 : ℝ))
          / frobeniusPairing gradient gradient)
          * bilinear (Matrix.single rowDir colDir (1 : ℝ)) gradient
        = pairing ((frobeniusPairing gradient gradient)⁻¹
            • (gradient rowDir colDir • Matrix.single rowDir colDir (1 : ℝ))) := by
      intro rowDir colDir
      show _ = bilinear _ gradient
      rw [hsmul, hsmul, frobeniusPairing_single]
      ring
    simp only [hexpand]
    have hinner : ∀ rowDir : Fin 3,
        ∑ colDir : Fin 3, pairing ((frobeniusPairing gradient gradient)⁻¹
            • (gradient rowDir colDir • Matrix.single rowDir colDir (1 : ℝ)))
          = pairing (∑ colDir : Fin 3, (frobeniusPairing gradient gradient)⁻¹
            • (gradient rowDir colDir • Matrix.single rowDir colDir (1 : ℝ))) :=
      fun rowDir => (map_sum pairing _ _).symm
    simp only [hinner]
    rw [← map_sum pairing]
    simp only [← Finset.smul_sum, sum_entry_smul_single]
    show bilinear _ gradient = _
    rw [hsmul, div_eq_inv_mul]
  have hsquareSum : ∑ rowDir : Fin 3, ∑ colDir : Fin 3,
      (frobeniusPairing gradient (Matrix.single rowDir colDir (1 : ℝ))
        / frobeniusPairing gradient gradient) ^ 2
      = (frobeniusPairing gradient gradient)⁻¹ := by
    simp only [frobeniusPairing_single, div_pow]
    simp only [← Finset.sum_div]
    have hgg : ∑ rowDir : Fin 3, ∑ colDir : Fin 3, gradient rowDir colDir ^ 2
        = frobeniusPairing gradient gradient := by
      simp [frobeniusPairing, sq]
    rw [hgg, sq, div_mul_eq_div_div, div_self hne, one_div]
  have hexpandTerm : ∀ rowDir colDir : Fin 3,
      bilinear (flatProjection gradient (Matrix.single rowDir colDir (1 : ℝ)))
          (flatProjection gradient (Matrix.single rowDir colDir (1 : ℝ)))
        = bilinear (Matrix.single rowDir colDir (1 : ℝ)) (Matrix.single rowDir colDir (1 : ℝ))
          - 2 * ((frobeniusPairing gradient (Matrix.single rowDir colDir (1 : ℝ))
              / frobeniusPairing gradient gradient)
            * bilinear (Matrix.single rowDir colDir (1 : ℝ)) gradient)
          + (frobeniusPairing gradient (Matrix.single rowDir colDir (1 : ℝ))
              / frobeniusPairing gradient gradient) ^ 2 * bilinear gradient gradient := by
    intro rowDir colDir
    rw [flatProjection, hsub, hsubRight, hsubRight, hsmul, hsmulRight, hsmulRight, hsmul,
      hsymm gradient (Matrix.single rowDir colDir 1)]
    ring
  simp only [hexpandTerm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul]
  rw [hpairingSum, hsquareSum]
  ring


/-! ## Part III: the Gram factorization and the downdate trace -/

/-- **A POSITIVE SEMIDEFINITE FORM IS A GRAM MATRIX** `B^T B`, from the spectral theorem. -/
theorem exists_transpose_mul_self_of_posSemidef {form : Matrix (Fin 3) (Fin 3) ℝ}
    (hform : form.PosSemidef) :
    ∃ factor : Matrix (Fin 3) (Fin 3) ℝ, form = factorᵀ * factor := by
  classical
  set unitaryPart : Matrix (Fin 3) (Fin 3) ℝ :=
    (hform.1.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ) with hunitaryPart
  have hspectral : unitaryPart * Matrix.diagonal hform.1.eigenvalues * unitaryPartᴴ = form :=
    eigenvector_congruence hform.1
  refine ⟨Matrix.diagonal (fun slot => Real.sqrt (hform.1.eigenvalues slot)) * unitaryPartᵀ, ?_⟩
  have hsq : (fun slot => Real.sqrt (hform.1.eigenvalues slot)
      * Real.sqrt (hform.1.eigenvalues slot)) = hform.1.eigenvalues := by
    funext slot
    exact Real.mul_self_sqrt (hform.eigenvalues_nonneg slot)
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
    Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal, hsq,
    ← Matrix.mul_assoc, ← Matrix.conjTranspose_eq_transpose_of_trivial, hspectral]

/-- The chart mass `s = sum_c w_c y_c^2`. -/
noncomputable def chartMassOf (weight tightVec : Fin 3 → ℝ) : ℝ :=
  ∑ atomIndex, weight atomIndex * tightVec atomIndex ^ 2

/-- The downdate vector `z_c = (w_c - s) y_c`. -/
noncomputable def downdateVec (weight tightVec : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun atomIndex => (weight atomIndex - chartMassOf weight tightVec) * tightVec atomIndex

/-- **THE DOWNDATE TRACE** `sum_c Wt_c N_cc - kappa z^T N z`. -/
noncomputable def downdateTrace (weight tightVec : Fin 3 → ℝ)
    (pseudoInverse : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ∑ atomIndex, (chartMassOf weight tightVec
      + (1 - 2 * chartMassOf weight tightVec) * weight atomIndex)
      * pseudoInverse atomIndex atomIndex
    - chordScale (chartMassOf weight tightVec)
      * (downdateVec weight tightVec ⬝ᵥ (pseudoInverse *ᵥ downdateVec weight tightVec))

/-- **THE GENERAL DOWNDATE TRACE.**  For a nonzero positive semidefinite `N` that kills `y`, a
positive definite downdate on the plane orthogonal to `y` gives a positive trace. -/
theorem sum_diag_mul_sub_dotProduct_pos {diagWeight shifted tightVec : Fin 3 → ℝ} {scale : ℝ}
    {pseudoInverse : Matrix (Fin 3) (Fin 3) ℝ}
    (hpsd : pseudoInverse.PosSemidef) (hkernel : pseudoInverse *ᵥ tightVec = 0)
    (hne : pseudoInverse ≠ 0)
    (hplane : ∀ probe : Fin 3 → ℝ, (∑ atomIndex, probe atomIndex * tightVec atomIndex = 0) →
      probe ≠ 0 →
      scale * (∑ atomIndex, shifted atomIndex * probe atomIndex) ^ 2
        < ∑ atomIndex, diagWeight atomIndex * probe atomIndex ^ 2) :
    0 < ∑ atomIndex, diagWeight atomIndex * pseudoInverse atomIndex atomIndex
      - scale * (shifted ⬝ᵥ (pseudoInverse *ᵥ shifted)) := by
  obtain ⟨factor, hfactor⟩ := exists_transpose_mul_self_of_posSemidef hpsd
  have hrows : factor *ᵥ tightVec = 0 := by
    have hzero : (factor *ᵥ tightVec) ⬝ᵥ (factor *ᵥ tightVec) = 0 := by
      rw [← dotProduct_mulVec_transpose, Matrix.mulVec_mulVec, ← hfactor, hkernel,
        zero_dotProduct]
    exact dotProduct_self_eq_zero.mp hzero
  have hrow : ∀ rowIndex, ∑ atomIndex, factor rowIndex atomIndex * tightVec atomIndex = 0 :=
    fun rowIndex => congrFun hrows rowIndex
  have hdiag : ∀ atomIndex, pseudoInverse atomIndex atomIndex
      = ∑ rowIndex, factor rowIndex atomIndex ^ 2 := by
    intro atomIndex
    rw [hfactor, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun rowIndex _ => by rw [Matrix.transpose_apply, sq]
  have hquad : shifted ⬝ᵥ (pseudoInverse *ᵥ shifted)
      = ∑ rowIndex, (∑ atomIndex, factor rowIndex atomIndex * shifted atomIndex) ^ 2 := by
    rw [hfactor, ← Matrix.mulVec_mulVec, dotProduct_comm, dotProduct_mulVec_transpose,
      dotProduct_self_eq_sum_sq]
    rfl
  have hfactorNe : factor ≠ 0 := by
    intro hzero
    exact hne (by rw [hfactor, hzero, Matrix.transpose_zero, Matrix.zero_mul])
  obtain ⟨witness, hwitness⟩ := Function.ne_iff.mp hfactorNe
  have hsplit : ∑ atomIndex, diagWeight atomIndex * pseudoInverse atomIndex atomIndex
        - scale * (shifted ⬝ᵥ (pseudoInverse *ᵥ shifted))
      = ∑ rowIndex, (∑ atomIndex, diagWeight atomIndex * factor rowIndex atomIndex ^ 2
          - scale * (∑ atomIndex, shifted atomIndex * factor rowIndex atomIndex) ^ 2) := by
    rw [hquad]
    simp only [hdiag, Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun rowIndex _ => ?_
    congr 1
    congr 2
    exact Finset.sum_congr rfl fun atomIndex _ => by ring
  rw [hsplit]
  refine Finset.sum_pos' (fun rowIndex _ => ?_) ⟨witness, Finset.mem_univ _, ?_⟩
  · by_cases hzeroRow : factor rowIndex = 0
    · have hentry : ∀ atomIndex, factor rowIndex atomIndex = 0 := fun atomIndex =>
        congrFun hzeroRow atomIndex
      simp [hentry]
    · exact le_of_lt (sub_pos.mpr (hplane (factor rowIndex) (hrow rowIndex) hzeroRow))
  · exact sub_pos.mpr (hplane (factor witness) (hrow witness) hwitness)

/-- **THE DOWNDATE TRACE IS POSITIVE** for a nonzero positive semidefinite `N` that kills `y`,
from the general downdate trace and the downdate on the plane. -/
theorem downdateTrace_pos {weight tightVec : Fin 3 → ℝ} {pseudoInverse : Matrix (Fin 3) (Fin 3) ℝ}
    (hweight0 : ∀ atomIndex, 0 < weight atomIndex) (hweight1 : ∀ atomIndex, weight atomIndex < 1)
    (hunit : ∑ atomIndex, tightVec atomIndex ^ 2 = 1)
    (hpsd : pseudoInverse.PosSemidef) (hkernel : pseudoInverse *ᵥ tightVec = 0)
    (hne : pseudoInverse ≠ 0) :
    0 < downdateTrace weight tightVec pseudoInverse := by
  rw [downdateTrace]
  refine sum_diag_mul_sub_dotProduct_pos (diagWeight := fun atomIndex =>
    chartMassOf weight tightVec + (1 - 2 * chartMassOf weight tightVec) * weight atomIndex)
    (shifted := downdateVec weight tightVec) (scale := chordScale (chartMassOf weight tightVec))
    hpsd hkernel hne fun probe horthogonal hprobe => ?_
  have hlt := downdate_pos_on_plane hweight0 hweight1 hunit horthogonal hprobe
  simp only at hlt
  exact hlt

/-! ## Part IV: the block data at a tight block -/

/-- The chart part of the tight vector has square norm equal to the chart mass. -/
theorem dotProduct_chartPart_self {frameV : Matrix (Fin 3) (Fin 3) ℝ}
    {weight tightVec : Fin 3 → ℝ}
    (htight : (frameV * frameVᵀ) *ᵥ tightVec
      = fun atomIndex => weight atomIndex * tightVec atomIndex) :
    (frameVᵀ *ᵥ tightVec) ⬝ᵥ (frameVᵀ *ᵥ tightVec) = chartMassOf weight tightVec := by
  rw [dotProduct_mulVec_transpose, Matrix.mulVec_mulVec, htight, chartMassOf]
  exact Finset.sum_congr rfl fun atomIndex _ => by ring

/-- The complement frame reads the complement of the chart on the tight vector. -/
theorem complement_mulVec_eq {frameV frameK : Matrix (Fin 3) (Fin 3) ℝ}
    {weight tightVec : Fin 3 → ℝ}
    (hframe : frameV * frameVᵀ + frameK * frameKᵀ = 1)
    (htight : (frameV * frameVᵀ) *ᵥ tightVec
      = fun atomIndex => weight atomIndex * tightVec atomIndex) :
    frameK *ᵥ (frameKᵀ *ᵥ tightVec)
      = tightVec - fun atomIndex => weight atomIndex * tightVec atomIndex := by
  rw [Matrix.mulVec_mulVec, eq_sub_of_add_eq' hframe, Matrix.sub_mulVec, Matrix.one_mulVec, htight]

/-- The complement part of the tight vector has square norm one minus the chart mass. -/
theorem dotProduct_complementPart_self {frameV frameK : Matrix (Fin 3) (Fin 3) ℝ}
    {weight tightVec : Fin 3 → ℝ}
    (hframe : frameV * frameVᵀ + frameK * frameKᵀ = 1)
    (htight : (frameV * frameVᵀ) *ᵥ tightVec
      = fun atomIndex => weight atomIndex * tightVec atomIndex)
    (hunit : tightVec ⬝ᵥ tightVec = 1) :
    (frameKᵀ *ᵥ tightVec) ⬝ᵥ (frameKᵀ *ᵥ tightVec) = 1 - chartMassOf weight tightVec := by
  rw [dotProduct_mulVec_transpose, complement_mulVec_eq hframe htight, dotProduct_sub, hunit,
    chartMassOf]
  congr 1
  exact Finset.sum_congr rfl fun atomIndex _ => by ring

/-- A unit tight vector has masses of total one. -/
theorem sum_sq_eq_one_of_dotProduct {tightVec : Fin 3 → ℝ} (hunit : tightVec ⬝ᵥ tightVec = 1) :
    ∑ atomIndex, tightVec atomIndex ^ 2 = 1 := by
  rw [← dotProduct_self_eq_sum_sq, hunit]

/-- The pairing of a rank-one direction with itself is the product of the square norms. -/
theorem frobeniusPairing_vecMulVec_self (left right : Fin 3 → ℝ) :
    frobeniusPairing (Matrix.vecMulVec left right) (Matrix.vecMulVec left right)
      = (left ⬝ᵥ left) * (right ⬝ᵥ right) := by
  simp only [frobeniusPairing, Matrix.vecMulVec_apply, dotProduct, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun rowIndex _ => Finset.sum_congr rfl fun colIndex _ => by ring

/-- The curvature at the gradient direction `b a^T`. -/
theorem blockCurvature_vecMulVec (chartPart complementPart : Fin 3 → ℝ) :
    blockCurvature chartPart complementPart (Matrix.vecMulVec complementPart chartPart)
      = (complementPart ⬝ᵥ complementPart) ^ 2 * (chartPart ⬝ᵥ chartPart)
        - (chartPart ⬝ᵥ chartPart) ^ 2 * (complementPart ⬝ᵥ complementPart) := by
  rw [blockCurvature, Matrix.transpose_vecMulVec, vecMulVec_mulVec_eq, vecMulVec_mulVec_eq,
    dotProduct_smul, smul_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, smul_eq_mul]
  ring

/-- The motion at the gradient direction `b a^T`. -/
theorem blockMotion_vecMulVec (frameV frameK : Matrix (Fin 3) (Fin 3) ℝ)
    (chartPart complementPart : Fin 3 → ℝ) :
    blockMotion frameV frameK chartPart complementPart (Matrix.vecMulVec complementPart chartPart)
      = (chartPart ⬝ᵥ chartPart) • (frameK *ᵥ complementPart)
        + (complementPart ⬝ᵥ complementPart) • (frameV *ᵥ chartPart) := by
  rw [blockMotion, Matrix.transpose_vecMulVec, vecMulVec_mulVec_eq, vecMulVec_mulVec_eq,
    Matrix.mulVec_smul, Matrix.mulVec_smul]

/-- The motion is additive in the direction. -/
theorem blockMotion_add (frameV frameK : Matrix (Fin 3) (Fin 3) ℝ)
    (chartPart complementPart : Fin 3 → ℝ) (left right : Matrix (Fin 3) (Fin 3) ℝ) :
    blockMotion frameV frameK chartPart complementPart (left + right)
      = blockMotion frameV frameK chartPart complementPart left
        + blockMotion frameV frameK chartPart complementPart right := by
  simp only [blockMotion, Matrix.transpose_add, Matrix.add_mulVec, Matrix.mulVec_add]
  abel

/-- The motion is homogeneous in the direction. -/
theorem blockMotion_smul (frameV frameK : Matrix (Fin 3) (Fin 3) ℝ)
    (chartPart complementPart : Fin 3 → ℝ) (scale : ℝ) (dir : Matrix (Fin 3) (Fin 3) ℝ) :
    blockMotion frameV frameK chartPart complementPart (scale • dir)
      = scale • blockMotion frameV frameK chartPart complementPart dir := by
  simp only [blockMotion, Matrix.transpose_smul, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_add]

/-- **THE BLOCK SECOND-ORDER BILINEAR FORM**, whose diagonal is the block second-order form. -/
noncomputable def blockSecondBilinear (frameV frameK : Matrix (Fin 3) (Fin 3) ℝ)
    (chartPart complementPart : Fin 3 → ℝ) (pseudoInverse : Matrix (Fin 3) (Fin 3) ℝ)
    (left right : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ((leftᵀ *ᵥ complementPart) ⬝ᵥ (rightᵀ *ᵥ complementPart)
      - (left *ᵥ chartPart) ⬝ᵥ (right *ᵥ chartPart))
    - blockMotion frameV frameK chartPart complementPart left
      ⬝ᵥ (pseudoInverse *ᵥ blockMotion frameV frameK chartPart complementPart right)

/-- The diagonal of the bilinear form is the block second-order form. -/
theorem blockSecondBilinear_self (frameV frameK : Matrix (Fin 3) (Fin 3) ℝ)
    (chartPart complementPart : Fin 3 → ℝ) (pseudoInverse : Matrix (Fin 3) (Fin 3) ℝ)
    (dir : Matrix (Fin 3) (Fin 3) ℝ) :
    blockSecondBilinear frameV frameK chartPart complementPart pseudoInverse dir dir
      = blockSecondForm frameV frameK chartPart complementPart pseudoInverse dir := rfl

/-- The bilinear form is additive in the first slot. -/
theorem blockSecondBilinear_add (frameV frameK : Matrix (Fin 3) (Fin 3) ℝ)
    (chartPart complementPart : Fin 3 → ℝ) (pseudoInverse : Matrix (Fin 3) (Fin 3) ℝ)
    (first second third : Matrix (Fin 3) (Fin 3) ℝ) :
    blockSecondBilinear frameV frameK chartPart complementPart pseudoInverse (first + second) third
      = blockSecondBilinear frameV frameK chartPart complementPart pseudoInverse first third
        + blockSecondBilinear frameV frameK chartPart complementPart pseudoInverse second
          third := by
  simp only [blockSecondBilinear, blockMotion_add, Matrix.transpose_add, Matrix.add_mulVec,
    add_dotProduct]
  ring

/-- The bilinear form is homogeneous in the first slot. -/
theorem blockSecondBilinear_smul (frameV frameK : Matrix (Fin 3) (Fin 3) ℝ)
    (chartPart complementPart : Fin 3 → ℝ) (pseudoInverse : Matrix (Fin 3) (Fin 3) ℝ)
    (scale : ℝ) (first third : Matrix (Fin 3) (Fin 3) ℝ) :
    blockSecondBilinear frameV frameK chartPart complementPart pseudoInverse (scale • first) third
      = scale * blockSecondBilinear frameV frameK chartPart complementPart pseudoInverse first
        third := by
  simp only [blockSecondBilinear, blockMotion_smul, Matrix.transpose_smul, Matrix.smul_mulVec,
    smul_dotProduct, smul_eq_mul]
  ring

/-- The bilinear form is symmetric when the pseudo-inverse is. -/
theorem blockSecondBilinear_comm (frameV frameK : Matrix (Fin 3) (Fin 3) ℝ)
    (chartPart complementPart : Fin 3 → ℝ) {pseudoInverse : Matrix (Fin 3) (Fin 3) ℝ}
    (hsymm : pseudoInverseᵀ = pseudoInverse) (first third : Matrix (Fin 3) (Fin 3) ℝ) :
    blockSecondBilinear frameV frameK chartPart complementPart pseudoInverse first third
      = blockSecondBilinear frameV frameK chartPart complementPart pseudoInverse third first := by
  rw [blockSecondBilinear, blockSecondBilinear, dotProduct_mulVec_comm_of_transpose_eq hsymm,
    dotProduct_comm (firstᵀ *ᵥ complementPart), dotProduct_comm (first *ᵥ chartPart)]

/-! ## Part V: the nine trace in closed form and the flat trace -/

/-- The nine-direction trace of the block form, before the tight-block data. -/
theorem sum_blockSecondForm_single_eq (frameV frameK : Matrix (Fin 3) (Fin 3) ℝ)
    (chartPart complementPart : Fin 3 → ℝ) (pseudoInverse : Matrix (Fin 3) (Fin 3) ℝ) :
    ∑ rowDir : Fin 3, ∑ colDir : Fin 3,
        blockSecondForm frameV frameK chartPart complementPart pseudoInverse
          (Matrix.single rowDir colDir (1 : ℝ))
      = 3 * (complementPart ⬝ᵥ complementPart - chartPart ⬝ᵥ chartPart)
        - Matrix.trace (pseudoInverse
          * ((chartPart ⬝ᵥ chartPart) • (frameK * frameKᵀ)
            + (complementPart ⬝ᵥ complementPart) • (frameV * frameVᵀ)
            + Matrix.vecMulVec (frameK *ᵥ complementPart) (frameV *ᵥ chartPart)
            + Matrix.vecMulVec (frameV *ᵥ chartPart) (frameK *ᵥ complementPart))) := by
  simp only [blockSecondForm, Finset.sum_sub_distrib]
  rw [sum_blockCurvature_single_eq, sum_blockMotion_dotProduct_pseudoInverse_eq,
    sum_blockMotion_atomMatrix_eq]

/-- The trace of `N` against the chart block is `2 + sum_c w_c N_cc`. -/
theorem trace_pseudoInverse_mul_chart_eq {frameV : Matrix (Fin 3) (Fin 3) ℝ}
    {weight tightVec : Fin 3 → ℝ} {pseudoInverse : Matrix (Fin 3) (Fin 3) ℝ}
    (hunit : tightVec ⬝ᵥ tightVec = 1)
    (hinverse : pseudoInverse * (frameV * frameVᵀ - Matrix.diagonal weight)
      = 1 - atomMatrix tightVec) :
    Matrix.trace (pseudoInverse * (frameV * frameVᵀ))
      = 2 + ∑ atomIndex, weight atomIndex * pseudoInverse atomIndex atomIndex := by
  have htraceDiag : Matrix.trace (pseudoInverse * Matrix.diagonal weight)
      = ∑ atomIndex, weight atomIndex * pseudoInverse atomIndex atomIndex := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal]
    exact Finset.sum_congr rfl fun atomIndex _ => mul_comm _ _
  have hsplit : pseudoInverse * (frameV * frameVᵀ)
      = (1 - atomMatrix tightVec) + pseudoInverse * Matrix.diagonal weight := by
    rw [← hinverse, ← Matrix.mul_add, sub_add_cancel]
  rw [hsplit, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, atomMatrix,
    Matrix.trace_vecMulVec, hunit, htraceDiag]
  norm_num

/-- **THE TRACE OF `N` AGAINST THE SUMMED OUTER SQUARE** at a tight block. -/
theorem trace_pseudoInverse_mul_summed_eq {frameV frameK : Matrix (Fin 3) (Fin 3) ℝ}
    {weight tightVec : Fin 3 → ℝ} {pseudoInverse : Matrix (Fin 3) (Fin 3) ℝ}
    (hframe : frameV * frameVᵀ + frameK * frameKᵀ = 1)
    (htight : (frameV * frameVᵀ) *ᵥ tightVec
      = fun atomIndex => weight atomIndex * tightVec atomIndex)
    (hunit : tightVec ⬝ᵥ tightVec = 1)
    (hsymm : pseudoInverseᵀ = pseudoInverse) (hkernel : pseudoInverse *ᵥ tightVec = 0)
    (hinverse : pseudoInverse * (frameV * frameVᵀ - Matrix.diagonal weight)
      = 1 - atomMatrix tightVec) :
    Matrix.trace (pseudoInverse
        * (((frameVᵀ *ᵥ tightVec) ⬝ᵥ (frameVᵀ *ᵥ tightVec)) • (frameK * frameKᵀ)
          + ((frameKᵀ *ᵥ tightVec) ⬝ᵥ (frameKᵀ *ᵥ tightVec)) • (frameV * frameVᵀ)
          + Matrix.vecMulVec (frameK *ᵥ (frameKᵀ *ᵥ tightVec)) (frameV *ᵥ (frameVᵀ *ᵥ tightVec))
          + Matrix.vecMulVec (frameV *ᵥ (frameVᵀ *ᵥ tightVec))
            (frameK *ᵥ (frameKᵀ *ᵥ tightVec))))
      = chartMassOf weight tightVec * Matrix.trace pseudoInverse
        + (1 - 2 * chartMassOf weight tightVec)
          * (2 + ∑ atomIndex, weight atomIndex * pseudoInverse atomIndex atomIndex)
        - 2 * ((fun atomIndex => weight atomIndex * tightVec atomIndex)
          ⬝ᵥ (pseudoInverse *ᵥ fun atomIndex => weight atomIndex * tightVec atomIndex)) := by
  have hVa : frameV *ᵥ (frameVᵀ *ᵥ tightVec)
      = fun atomIndex => weight atomIndex * tightVec atomIndex := by
    rw [Matrix.mulVec_mulVec, htight]
  have hKb := complement_mulVec_eq hframe htight
  have hKK : frameK * frameKᵀ = 1 - frameV * frameVᵀ := eq_sub_of_add_eq' hframe
  have hyN : tightVec ᵥ* pseudoInverse = 0 := by
    rw [← Matrix.mulVec_transpose, hsymm, hkernel]
  have hyNdot : ∀ probe, tightVec ⬝ᵥ (pseudoInverse *ᵥ probe) = 0 := fun probe => by
    rw [Matrix.dotProduct_mulVec, hyN, zero_dotProduct]
  have htraceP := trace_pseudoInverse_mul_chart_eq hunit hinverse
  have hT3 : Matrix.trace (pseudoInverse * Matrix.vecMulVec (frameK *ᵥ (frameKᵀ *ᵥ tightVec))
        (frameV *ᵥ (frameVᵀ *ᵥ tightVec)))
      = -((fun atomIndex => weight atomIndex * tightVec atomIndex)
          ⬝ᵥ (pseudoInverse *ᵥ fun atomIndex => weight atomIndex * tightVec atomIndex)) := by
    rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, hKb, hVa, Matrix.mulVec_sub, hkernel,
      zero_sub, neg_dotProduct, dotProduct_comm]
  have hT4 : Matrix.trace (pseudoInverse * Matrix.vecMulVec (frameV *ᵥ (frameVᵀ *ᵥ tightVec))
        (frameK *ᵥ (frameKᵀ *ᵥ tightVec)))
      = -((fun atomIndex => weight atomIndex * tightVec atomIndex)
          ⬝ᵥ (pseudoInverse *ᵥ fun atomIndex => weight atomIndex * tightVec atomIndex)) := by
    rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, hKb, hVa, dotProduct_sub, dotProduct_comm,
      hyNdot, zero_sub, dotProduct_comm]
  rw [Matrix.mul_add, Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add,
    Matrix.trace_add, hT3, hT4, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul,
    Matrix.trace_smul, smul_eq_mul, smul_eq_mul, hKK, Matrix.mul_sub, Matrix.mul_one,
    Matrix.trace_sub, htraceP, dotProduct_chartPart_self htight,
    dotProduct_complementPart_self hframe htight hunit]
  ring

/-- The concavity of the gradient motion is `(1 - 2 s)^2` times the concavity of `w y`. -/
theorem dotProduct_gradientMotion_pseudoInverse {weight tightVec : Fin 3 → ℝ}
    {pseudoInverse : Matrix (Fin 3) (Fin 3) ℝ} (hsymm : pseudoInverseᵀ = pseudoInverse)
    (hkernel : pseudoInverse *ᵥ tightVec = 0) (chartMass : ℝ) :
    (chartMass • (tightVec - fun atomIndex => weight atomIndex * tightVec atomIndex)
        + (1 - chartMass) • fun atomIndex => weight atomIndex * tightVec atomIndex)
      ⬝ᵥ (pseudoInverse *ᵥ
        (chartMass • (tightVec - fun atomIndex => weight atomIndex * tightVec atomIndex)
          + (1 - chartMass) • fun atomIndex => weight atomIndex * tightVec atomIndex))
      = (1 - 2 * chartMass) ^ 2 * ((fun atomIndex => weight atomIndex * tightVec atomIndex)
          ⬝ᵥ (pseudoInverse *ᵥ fun atomIndex => weight atomIndex * tightVec atomIndex)) := by
  have hyN : tightVec ᵥ* pseudoInverse = 0 := by
    rw [← Matrix.mulVec_transpose, hsymm, hkernel]
  have hyNdot : ∀ probe, tightVec ⬝ᵥ (pseudoInverse *ᵥ probe) = 0 := fun probe => by
    rw [Matrix.dotProduct_mulVec, hyN, zero_dotProduct]
  have hNu : pseudoInverse *ᵥ
        (chartMass • (tightVec - fun atomIndex => weight atomIndex * tightVec atomIndex)
          + (1 - chartMass) • fun atomIndex => weight atomIndex * tightVec atomIndex)
      = (1 - 2 * chartMass)
        • (pseudoInverse *ᵥ fun atomIndex => weight atomIndex * tightVec atomIndex) := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_sub, hkernel,
      zero_sub]
    funext atomIndex
    simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    ring
  rw [hNu, dotProduct_smul, add_dotProduct, smul_dotProduct, smul_dotProduct, sub_dotProduct,
    hyNdot, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  ring

/-- The concavity of `w y` equals the concavity of the downdate vector. -/
theorem dotProduct_downdateVec_pseudoInverse {weight tightVec : Fin 3 → ℝ}
    {pseudoInverse : Matrix (Fin 3) (Fin 3) ℝ} (hsymm : pseudoInverseᵀ = pseudoInverse)
    (hkernel : pseudoInverse *ᵥ tightVec = 0) :
    downdateVec weight tightVec ⬝ᵥ (pseudoInverse *ᵥ downdateVec weight tightVec)
      = (fun atomIndex => weight atomIndex * tightVec atomIndex)
          ⬝ᵥ (pseudoInverse *ᵥ fun atomIndex => weight atomIndex * tightVec atomIndex) := by
  have hyN : tightVec ᵥ* pseudoInverse = 0 := by
    rw [← Matrix.mulVec_transpose, hsymm, hkernel]
  have hyNdot : ∀ probe, tightVec ⬝ᵥ (pseudoInverse *ᵥ probe) = 0 := fun probe => by
    rw [Matrix.dotProduct_mulVec, hyN, zero_dotProduct]
  have hvec : downdateVec weight tightVec
      = (fun atomIndex => weight atomIndex * tightVec atomIndex)
        - chartMassOf weight tightVec • tightVec := by
    funext atomIndex
    simp only [downdateVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hvec, Matrix.mulVec_sub, Matrix.mulVec_smul, hkernel, smul_zero, sub_zero, sub_dotProduct,
    smul_dotProduct, hyNdot, smul_eq_mul, mul_zero, sub_zero]

/-- The gradient pairing `|g|^2 = (1 - s) s` at a tight block. -/
theorem frobeniusPairing_gradient_eq {frameV frameK : Matrix (Fin 3) (Fin 3) ℝ}
    {weight tightVec : Fin 3 → ℝ}
    (hframe : frameV * frameVᵀ + frameK * frameKᵀ = 1)
    (htight : (frameV * frameVᵀ) *ᵥ tightVec
      = fun atomIndex => weight atomIndex * tightVec atomIndex)
    (hunit : tightVec ⬝ᵥ tightVec = 1) :
    frobeniusPairing (Matrix.vecMulVec (frameKᵀ *ᵥ tightVec) (frameVᵀ *ᵥ tightVec))
        (Matrix.vecMulVec (frameKᵀ *ᵥ tightVec) (frameVᵀ *ᵥ tightVec))
      = (1 - chartMassOf weight tightVec) * chartMassOf weight tightVec := by
  rw [frobeniusPairing_vecMulVec_self, dotProduct_chartPart_self htight,
    dotProduct_complementPart_self hframe htight hunit]

/-- The gradient pairing is positive under the strict floor. -/
theorem frobeniusPairing_gradient_pos {frameV frameK : Matrix (Fin 3) (Fin 3) ℝ}
    {weight tightVec : Fin 3 → ℝ}
    (hframe : frameV * frameVᵀ + frameK * frameKᵀ = 1)
    (htight : (frameV * frameVᵀ) *ᵥ tightVec
      = fun atomIndex => weight atomIndex * tightVec atomIndex)
    (hunit : tightVec ⬝ᵥ tightVec = 1)
    (hweight0 : ∀ atomIndex, 0 < weight atomIndex) (hweight1 : ∀ atomIndex, weight atomIndex < 1) :
    0 < frobeniusPairing (Matrix.vecMulVec (frameKᵀ *ᵥ tightVec) (frameVᵀ *ᵥ tightVec))
        (Matrix.vecMulVec (frameKᵀ *ᵥ tightVec) (frameVᵀ *ᵥ tightVec)) := by
  rw [frobeniusPairing_gradient_eq hframe htight hunit]
  have hmass0 : 0 < chartMassOf weight tightVec :=
    chartMass_pos hweight0 (sum_sq_eq_one_of_dotProduct hunit)
  have hmass1 : chartMassOf weight tightVec < 1 :=
    chartMass_lt_one hweight1 (sum_sq_eq_one_of_dotProduct hunit)
  exact mul_pos (by linarith) hmass0

/-- **THE FLAT TRACE IS MINUS THE DOWNDATE TRACE.** -/
theorem sum_blockSecondForm_flatProjection_eq {frameV frameK : Matrix (Fin 3) (Fin 3) ℝ}
    {weight tightVec : Fin 3 → ℝ} {pseudoInverse : Matrix (Fin 3) (Fin 3) ℝ}
    (hframe : frameV * frameVᵀ + frameK * frameKᵀ = 1)
    (htight : (frameV * frameVᵀ) *ᵥ tightVec
      = fun atomIndex => weight atomIndex * tightVec atomIndex)
    (hunit : tightVec ⬝ᵥ tightVec = 1)
    (hweight0 : ∀ atomIndex, 0 < weight atomIndex) (hweight1 : ∀ atomIndex, weight atomIndex < 1)
    (hsymm : pseudoInverseᵀ = pseudoInverse) (hkernel : pseudoInverse *ᵥ tightVec = 0)
    (hinverse : pseudoInverse * (frameV * frameVᵀ - Matrix.diagonal weight)
      = 1 - atomMatrix tightVec) :
    ∑ rowDir : Fin 3, ∑ colDir : Fin 3,
        blockSecondForm frameV frameK (frameVᵀ *ᵥ tightVec) (frameKᵀ *ᵥ tightVec) pseudoInverse
          (flatProjection (Matrix.vecMulVec (frameKᵀ *ᵥ tightVec) (frameVᵀ *ᵥ tightVec))
            (Matrix.single rowDir colDir (1 : ℝ)))
      = -downdateTrace weight tightVec pseudoInverse := by
  have hne := ne_of_gt (frobeniusPairing_gradient_pos hframe htight hunit hweight0 hweight1)
  have hflat := sum_bilinear_flatProjection_eq
    (blockSecondBilinear frameV frameK (frameVᵀ *ᵥ tightVec) (frameKᵀ *ᵥ tightVec) pseudoInverse)
    (blockSecondBilinear_add frameV frameK _ _ pseudoInverse)
    (blockSecondBilinear_smul frameV frameK _ _ pseudoInverse)
    (blockSecondBilinear_comm frameV frameK _ _ hsymm)
    (Matrix.vecMulVec (frameKᵀ *ᵥ tightVec) (frameVᵀ *ᵥ tightVec)) hne
  simp only [blockSecondBilinear_self] at hflat
  rw [hflat, sum_blockSecondForm_single_eq,
    trace_pseudoInverse_mul_summed_eq hframe htight hunit hsymm hkernel hinverse, blockSecondForm,
    blockCurvature_vecMulVec, blockMotion_vecMulVec, complement_mulVec_eq hframe htight,
    Matrix.mulVec_mulVec, htight, dotProduct_chartPart_self htight,
    dotProduct_complementPart_self hframe htight hunit,
    dotProduct_gradientMotion_pseudoInverse hsymm hkernel,
    frobeniusPairing_gradient_eq hframe htight hunit, downdateTrace,
    dotProduct_downdateVec_pseudoInverse hsymm hkernel, chordScale]
  have hmass0 : 0 < chartMassOf weight tightVec :=
    chartMass_pos hweight0 (sum_sq_eq_one_of_dotProduct hunit)
  have hmass1 : chartMassOf weight tightVec < 1 :=
    chartMass_lt_one hweight1 (sum_sq_eq_one_of_dotProduct hunit)
  have hgap : 0 < 1 - chartMassOf weight tightVec := by linarith
  have htraceN : Matrix.trace pseudoInverse = ∑ atomIndex, pseudoInverse atomIndex atomIndex := rfl
  have hshifted : ∑ atomIndex, (chartMassOf weight tightVec
        + (1 - 2 * chartMassOf weight tightVec) * weight atomIndex)
        * pseudoInverse atomIndex atomIndex
      = chartMassOf weight tightVec * ∑ atomIndex, pseudoInverse atomIndex atomIndex
        + (1 - 2 * chartMassOf weight tightVec)
          * ∑ atomIndex, weight atomIndex * pseudoInverse atomIndex atomIndex := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun atomIndex _ => by ring
  rw [htraceN, hshifted]
  field_simp
  ring

/-- **THE SINGLE-BLOCK FLAT-TRACE LAW.** -/
theorem singleBlock_flatTrace_neg {frameV frameK : Matrix (Fin 3) (Fin 3) ℝ}
    {weight tightVec : Fin 3 → ℝ} {pseudoInverse : Matrix (Fin 3) (Fin 3) ℝ}
    (hframe : frameV * frameVᵀ + frameK * frameKᵀ = 1)
    (htight : (frameV * frameVᵀ) *ᵥ tightVec
      = fun atomIndex => weight atomIndex * tightVec atomIndex)
    (hunit : tightVec ⬝ᵥ tightVec = 1)
    (hweight0 : ∀ atomIndex, 0 < weight atomIndex) (hweight1 : ∀ atomIndex, weight atomIndex < 1)
    (hsymm : pseudoInverseᵀ = pseudoInverse) (hpsd : pseudoInverse.PosSemidef)
    (hkernel : pseudoInverse *ᵥ tightVec = 0)
    (hinverse : pseudoInverse * (frameV * frameVᵀ - Matrix.diagonal weight)
      = 1 - atomMatrix tightVec) :
    ∑ rowDir : Fin 3, ∑ colDir : Fin 3,
        blockSecondForm frameV frameK (frameVᵀ *ᵥ tightVec) (frameKᵀ *ᵥ tightVec) pseudoInverse
          (flatProjection (Matrix.vecMulVec (frameKᵀ *ᵥ tightVec) (frameVᵀ *ᵥ tightVec))
            (Matrix.single rowDir colDir (1 : ℝ)))
      < 0 := by
  rw [sum_blockSecondForm_flatProjection_eq hframe htight hunit hweight0 hweight1 hsymm hkernel
    hinverse, neg_lt_zero]
  have hne : pseudoInverse ≠ 0 := by
    intro hzero
    have htrace := congrArg Matrix.trace hinverse
    rw [hzero, Matrix.zero_mul, Matrix.trace_zero, Matrix.trace_sub, Matrix.trace_one,
      Fintype.card_fin, atomMatrix, Matrix.trace_vecMulVec, hunit] at htrace
    norm_num at htrace
  exact downdateTrace_pos hweight0 hweight1 (sum_sq_eq_one_of_dotProduct hunit) hpsd hkernel hne

/-- **A FLAT CHART DESCENT DIRECTION EXISTS AT EVERY TIGHT BLOCK** with the strict floor. -/
theorem exists_flat_chart_descent_of_tightBlock {frameV frameK : Matrix (Fin 3) (Fin 3) ℝ}
    {weight tightVec : Fin 3 → ℝ} {pseudoInverse : Matrix (Fin 3) (Fin 3) ℝ}
    (hframe : frameV * frameVᵀ + frameK * frameKᵀ = 1)
    (htight : (frameV * frameVᵀ) *ᵥ tightVec
      = fun atomIndex => weight atomIndex * tightVec atomIndex)
    (hunit : tightVec ⬝ᵥ tightVec = 1)
    (hweight0 : ∀ atomIndex, 0 < weight atomIndex) (hweight1 : ∀ atomIndex, weight atomIndex < 1)
    (hsymm : pseudoInverseᵀ = pseudoInverse) (hpsd : pseudoInverse.PosSemidef)
    (hkernel : pseudoInverse *ᵥ tightVec = 0)
    (hinverse : pseudoInverse * (frameV * frameVᵀ - Matrix.diagonal weight)
      = 1 - atomMatrix tightVec) :
    ∃ dir : Matrix (Fin 3) (Fin 3) ℝ,
      frobeniusPairing (Matrix.vecMulVec (frameKᵀ *ᵥ tightVec) (frameVᵀ *ᵥ tightVec)) dir = 0
        ∧ blockSecondForm frameV frameK (frameVᵀ *ᵥ tightVec) (frameKᵀ *ᵥ tightVec) pseudoInverse
            dir < 0 := by
  have hsum := singleBlock_flatTrace_neg hframe htight hunit hweight0 hweight1 hsymm hpsd hkernel
    hinverse
  have hne := ne_of_gt (frobeniusPairing_gradient_pos hframe htight hunit hweight0 hweight1)
  have hrow : ∑ rowDir : Fin 3, (∑ colDir : Fin 3,
      blockSecondForm frameV frameK (frameVᵀ *ᵥ tightVec) (frameKᵀ *ᵥ tightVec) pseudoInverse
        (flatProjection (Matrix.vecMulVec (frameKᵀ *ᵥ tightVec) (frameVᵀ *ᵥ tightVec))
          (Matrix.single rowDir colDir (1 : ℝ))))
      < ∑ rowDir : Fin 3, (0 : ℝ) := by
    rw [Finset.sum_const_zero]
    exact hsum
  obtain ⟨rowDir, -, hrowDir⟩ := Finset.exists_lt_of_sum_lt hrow
  have hcol : ∑ colDir : Fin 3,
      blockSecondForm frameV frameK (frameVᵀ *ᵥ tightVec) (frameKᵀ *ᵥ tightVec) pseudoInverse
        (flatProjection (Matrix.vecMulVec (frameKᵀ *ᵥ tightVec) (frameVᵀ *ᵥ tightVec))
          (Matrix.single rowDir colDir (1 : ℝ)))
      < ∑ colDir : Fin 3, (0 : ℝ) := by
    rw [Finset.sum_const_zero]
    exact hrowDir
  obtain ⟨colDir, -, hcolDir⟩ := Finset.exists_lt_of_sum_lt hcol
  exact ⟨flatProjection (Matrix.vecMulVec (frameKᵀ *ᵥ tightVec) (frameVᵀ *ᵥ tightVec))
    (Matrix.single rowDir colDir (1 : ℝ)), frobeniusPairing_flatProjection _ _ hne, hcolDir⟩


/-! ## Part VI: the plane projector -/

/-- **THE PLANE PROJECTOR** onto the plane orthogonal to an axis. -/
noncomputable def perpProjector (axis : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  1 - (axis ⬝ᵥ axis)⁻¹ • atomMatrix axis

/-- The plane projector is symmetric. -/
theorem perpProjector_transpose (axis : Fin 3 → ℝ) :
    (perpProjector axis)ᵀ = perpProjector axis := by
  rw [perpProjector, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul,
    atomMatrix, Matrix.transpose_vecMulVec]

/-- The plane projector is idempotent. -/
theorem perpProjector_mul_self {axis : Fin 3 → ℝ} (hne : axis ⬝ᵥ axis ≠ 0) :
    perpProjector axis * perpProjector axis = perpProjector axis := by
  have hkey : (axis ⬝ᵥ axis)⁻¹ * (axis ⬝ᵥ axis) = 1 := inv_mul_cancel₀ hne
  have hsq : (axis ⬝ᵥ axis)⁻¹ * (axis ⬝ᵥ axis)⁻¹ * (axis ⬝ᵥ axis) = (axis ⬝ᵥ axis)⁻¹ := by
    rw [mul_assoc, hkey, mul_one]
  rw [perpProjector, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, atomMatrix_mul_atomMatrix, smul_smul, smul_smul, hsq,
    atomMatrix, sub_self, sub_zero]

/-- The image of the plane projector is orthogonal to the axis. -/
theorem perpProjector_mulVec_dotProduct {axis : Fin 3 → ℝ} (hne : axis ⬝ᵥ axis ≠ 0)
    (probe : Fin 3 → ℝ) : (perpProjector axis *ᵥ probe) ⬝ᵥ axis = 0 := by
  have hkey : (axis ⬝ᵥ axis)⁻¹ * (axis ⬝ᵥ axis) = 1 := inv_mul_cancel₀ hne
  rw [perpProjector, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    atomMatrix_mulVec_eq_dotProduct_smul, sub_dotProduct, smul_dotProduct, smul_dotProduct,
    smul_eq_mul, smul_eq_mul, dotProduct_comm probe axis]
  linear_combination (-(axis ⬝ᵥ probe)) * hkey

/-- The columns of a matrix sum their outer squares to `A A^T`. -/
theorem sum_atomMatrix_mulVec_single (form : Matrix (Fin 3) (Fin 3) ℝ) :
    ∑ colIndex : Fin 3, atomMatrix (form *ᵥ Pi.single colIndex (1 : ℝ)) = form * formᵀ := by
  ext rowIndex colIndex
  simp [Matrix.sum_apply, atomMatrix, Matrix.vecMulVec_apply, Matrix.mul_apply,
    Matrix.transpose_apply]

/-- The outer square of an image is the congruence of the outer square. -/
theorem atomMatrix_mulVec_eq (form : Matrix (Fin 3) (Fin 3) ℝ) (probe : Fin 3 → ℝ) :
    atomMatrix (form *ᵥ probe) = form * atomMatrix probe * formᵀ := by
  rw [atomMatrix, atomMatrix, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose]

/-- The plane projector has trace two. -/
theorem sum_dotProduct_perpProjector_single {axis : Fin 3 → ℝ} (hne : axis ⬝ᵥ axis ≠ 0) :
    ∑ colIndex : Fin 3, (perpProjector axis *ᵥ Pi.single colIndex (1 : ℝ))
        ⬝ᵥ (perpProjector axis *ᵥ Pi.single colIndex (1 : ℝ)) = 2 := by
  have hterm : ∀ colIndex : Fin 3, (perpProjector axis *ᵥ Pi.single colIndex (1 : ℝ))
        ⬝ᵥ (perpProjector axis *ᵥ Pi.single colIndex (1 : ℝ))
      = Matrix.trace (atomMatrix (perpProjector axis *ᵥ Pi.single colIndex (1 : ℝ))) := by
    intro colIndex
    rw [atomMatrix, Matrix.trace_vecMulVec]
  simp only [hterm]
  rw [← Matrix.trace_sum, sum_atomMatrix_mulVec_single, perpProjector_transpose,
    perpProjector_mul_self hne, perpProjector, Matrix.trace_sub, Matrix.trace_smul,
    Matrix.trace_one, Fintype.card_fin, atomMatrix, Matrix.trace_vecMulVec, smul_eq_mul,
    inv_mul_cancel₀ hne]
  norm_num

/-- **THE COMPRESSED CONCAVITY OVER THE PLANE.**  The sum of the concavity of `M` over the
columns of the plane projector is the trace against `M M^T` minus the axis term. -/
theorem sum_dotProduct_mulVec_perpProjector_eq {axis : Fin 3 → ℝ} (hne : axis ⬝ᵥ axis ≠ 0)
    (motion form : Matrix (Fin 3) (Fin 3) ℝ) :
    ∑ colIndex : Fin 3, (motion *ᵥ (perpProjector axis *ᵥ Pi.single colIndex (1 : ℝ)))
        ⬝ᵥ (form *ᵥ (motion *ᵥ (perpProjector axis *ᵥ Pi.single colIndex (1 : ℝ))))
      = Matrix.trace (form * (motion * motionᵀ))
        - (axis ⬝ᵥ axis)⁻¹ * ((motion *ᵥ axis) ⬝ᵥ (form *ᵥ (motion *ᵥ axis))) := by
  have hleft : ∑ colIndex : Fin 3,
        (motion *ᵥ (perpProjector axis *ᵥ Pi.single colIndex (1 : ℝ)))
        ⬝ᵥ (form *ᵥ (motion *ᵥ (perpProjector axis *ᵥ Pi.single colIndex (1 : ℝ))))
      = Matrix.trace (form * ∑ colIndex : Fin 3,
          atomMatrix (motion *ᵥ (perpProjector axis *ᵥ Pi.single colIndex (1 : ℝ)))) := by
    rw [Matrix.mul_sum, Matrix.trace_sum]
    exact Finset.sum_congr rfl fun colIndex _ => (trace_mul_atomMatrix form _).symm
  have hsum : ∑ colIndex : Fin 3,
        atomMatrix (motion *ᵥ (perpProjector axis *ᵥ Pi.single colIndex (1 : ℝ)))
      = motion * perpProjector axis * motionᵀ := by
    simp only [Matrix.mulVec_mulVec]
    rw [sum_atomMatrix_mulVec_single, Matrix.transpose_mul, perpProjector_transpose,
      Matrix.mul_assoc, ← Matrix.mul_assoc (perpProjector axis),
      perpProjector_mul_self hne, ← Matrix.mul_assoc]
  rw [hleft, hsum, perpProjector, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul, ← atomMatrix_mulVec_eq, trace_mul_atomMatrix]

/-! ## Part VII: the two halves of the flat subspace -/

/-- The block form on a direction `c a^T` with `c` orthogonal to `b`. -/
theorem blockSecondForm_vecMulVec_left (frameV frameK : Matrix (Fin 3) (Fin 3) ℝ)
    (chartPart complementPart : Fin 3 → ℝ) (pseudoInverse : Matrix (Fin 3) (Fin 3) ℝ)
    {probe : Fin 3 → ℝ} (hprobe : probe ⬝ᵥ complementPart = 0) :
    blockSecondForm frameV frameK chartPart complementPart pseudoInverse
        (Matrix.vecMulVec probe chartPart)
      = -((chartPart ⬝ᵥ chartPart) ^ 2 * (probe ⬝ᵥ probe))
        - (chartPart ⬝ᵥ chartPart) ^ 2
          * ((frameK *ᵥ probe) ⬝ᵥ (pseudoInverse *ᵥ (frameK *ᵥ probe))) := by
  simp only [blockSecondForm, blockCurvature, blockMotion, Matrix.transpose_vecMulVec,
    vecMulVec_mulVec_eq, hprobe, zero_smul, dotProduct_zero, Matrix.mulVec_zero, add_zero,
    Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

/-- The block form on a direction `b d^T` with `d` orthogonal to `a`. -/
theorem blockSecondForm_vecMulVec_right (frameV frameK : Matrix (Fin 3) (Fin 3) ℝ)
    (chartPart complementPart : Fin 3 → ℝ) (pseudoInverse : Matrix (Fin 3) (Fin 3) ℝ)
    {probe : Fin 3 → ℝ} (hprobe : probe ⬝ᵥ chartPart = 0) :
    blockSecondForm frameV frameK chartPart complementPart pseudoInverse
        (Matrix.vecMulVec complementPart probe)
      = (complementPart ⬝ᵥ complementPart) ^ 2 * (probe ⬝ᵥ probe)
        - (complementPart ⬝ᵥ complementPart) ^ 2
          * ((frameV *ᵥ probe) ⬝ᵥ (pseudoInverse *ᵥ (frameV *ᵥ probe))) := by
  simp only [blockSecondForm, blockCurvature, blockMotion, Matrix.transpose_vecMulVec,
    vecMulVec_mulVec_eq, hprobe, zero_smul, dotProduct_zero, Matrix.mulVec_zero, zero_add,
    Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

/-- **THE TRACE OF THE BLOCK FORM OVER `E_A`**, the directions `c a^T` with `c` orthogonal to
`b`, over an orthonormal basis. -/
noncomputable def blockTraceEA (frameV frameK : Matrix (Fin 3) (Fin 3) ℝ)
    (chartPart complementPart : Fin 3 → ℝ) (pseudoInverse : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (∑ colIndex : Fin 3, blockSecondForm frameV frameK chartPart complementPart pseudoInverse
      (Matrix.vecMulVec (perpProjector complementPart *ᵥ Pi.single colIndex (1 : ℝ))
        chartPart))
    / (chartPart ⬝ᵥ chartPart)

/-- **THE TRACE OF THE BLOCK FORM OVER `E_B`**, the directions `b d^T` with `d` orthogonal to
`a`, over an orthonormal basis. -/
noncomputable def blockTraceEB (frameV frameK : Matrix (Fin 3) (Fin 3) ℝ)
    (chartPart complementPart : Fin 3 → ℝ) (pseudoInverse : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (∑ colIndex : Fin 3, blockSecondForm frameV frameK chartPart complementPart pseudoInverse
      (Matrix.vecMulVec complementPart
        (perpProjector chartPart *ᵥ Pi.single colIndex (1 : ℝ))))
    / (complementPart ⬝ᵥ complementPart)

/-- The concavity of the complement image `K b = (1 - w) y` equals the concavity of `w y`. -/
theorem dotProduct_complementImage_pseudoInverse {frameV frameK : Matrix (Fin 3) (Fin 3) ℝ}
    {weight tightVec : Fin 3 → ℝ} {pseudoInverse : Matrix (Fin 3) (Fin 3) ℝ}
    (hframe : frameV * frameVᵀ + frameK * frameKᵀ = 1)
    (htight : (frameV * frameVᵀ) *ᵥ tightVec
      = fun atomIndex => weight atomIndex * tightVec atomIndex)
    (hsymm : pseudoInverseᵀ = pseudoInverse) (hkernel : pseudoInverse *ᵥ tightVec = 0) :
    (frameK *ᵥ (frameKᵀ *ᵥ tightVec)) ⬝ᵥ (pseudoInverse *ᵥ (frameK *ᵥ (frameKᵀ *ᵥ tightVec)))
      = (fun atomIndex => weight atomIndex * tightVec atomIndex)
          ⬝ᵥ (pseudoInverse *ᵥ fun atomIndex => weight atomIndex * tightVec atomIndex) := by
  have hyN : tightVec ᵥ* pseudoInverse = 0 := by
    rw [← Matrix.mulVec_transpose, hsymm, hkernel]
  have hyNdot : ∀ probe, tightVec ⬝ᵥ (pseudoInverse *ᵥ probe) = 0 := fun probe => by
    rw [Matrix.dotProduct_mulVec, hyN, zero_dotProduct]
  rw [complement_mulVec_eq hframe htight, Matrix.mulVec_sub, hkernel, zero_sub, dotProduct_neg,
    sub_dotProduct, hyNdot, zero_sub, neg_neg]

/-- **THE `E_A` TRACE IN CLOSED FORM**: `- s tr(N (1 - w)) + s Q / (1 - s)`. -/
theorem blockTraceEA_eq {frameV frameK : Matrix (Fin 3) (Fin 3) ℝ}
    {weight tightVec : Fin 3 → ℝ} {pseudoInverse : Matrix (Fin 3) (Fin 3) ℝ}
    (hframe : frameV * frameVᵀ + frameK * frameKᵀ = 1)
    (htight : (frameV * frameVᵀ) *ᵥ tightVec
      = fun atomIndex => weight atomIndex * tightVec atomIndex)
    (hunit : tightVec ⬝ᵥ tightVec = 1)
    (hweight0 : ∀ atomIndex, 0 < weight atomIndex) (hweight1 : ∀ atomIndex, weight atomIndex < 1)
    (hsymm : pseudoInverseᵀ = pseudoInverse) (hkernel : pseudoInverse *ᵥ tightVec = 0)
    (hinverse : pseudoInverse * (frameV * frameVᵀ - Matrix.diagonal weight)
      = 1 - atomMatrix tightVec) :
    blockTraceEA frameV frameK (frameVᵀ *ᵥ tightVec) (frameKᵀ *ᵥ tightVec) pseudoInverse
      = -(chartMassOf weight tightVec * (Matrix.trace pseudoInverse
          - ∑ atomIndex, weight atomIndex * pseudoInverse atomIndex atomIndex))
        + chartMassOf weight tightVec
          * ((fun atomIndex => weight atomIndex * tightVec atomIndex)
            ⬝ᵥ (pseudoInverse *ᵥ fun atomIndex => weight atomIndex * tightVec atomIndex))
          / (1 - chartMassOf weight tightVec) := by
  have hmass0 : 0 < chartMassOf weight tightVec :=
    chartMass_pos hweight0 (sum_sq_eq_one_of_dotProduct hunit)
  have hmass1 : chartMassOf weight tightVec < 1 :=
    chartMass_lt_one hweight1 (sum_sq_eq_one_of_dotProduct hunit)
  have hgap : 0 < 1 - chartMassOf weight tightVec := by linarith
  have hbb := dotProduct_complementPart_self hframe htight hunit
  have hbne : (frameKᵀ *ᵥ tightVec) ⬝ᵥ (frameKᵀ *ᵥ tightVec) ≠ 0 := by
    rw [hbb]; exact ne_of_gt hgap
  have hterm : ∀ colIndex : Fin 3,
      blockSecondForm frameV frameK (frameVᵀ *ᵥ tightVec) (frameKᵀ *ᵥ tightVec) pseudoInverse
        (Matrix.vecMulVec (perpProjector (frameKᵀ *ᵥ tightVec) *ᵥ Pi.single colIndex (1 : ℝ))
          (frameVᵀ *ᵥ tightVec))
      = -(((frameVᵀ *ᵥ tightVec) ⬝ᵥ (frameVᵀ *ᵥ tightVec)) ^ 2
          * ((perpProjector (frameKᵀ *ᵥ tightVec) *ᵥ Pi.single colIndex (1 : ℝ))
            ⬝ᵥ (perpProjector (frameKᵀ *ᵥ tightVec) *ᵥ Pi.single colIndex (1 : ℝ))))
        - ((frameVᵀ *ᵥ tightVec) ⬝ᵥ (frameVᵀ *ᵥ tightVec)) ^ 2
          * ((frameK *ᵥ (perpProjector (frameKᵀ *ᵥ tightVec) *ᵥ Pi.single colIndex (1 : ℝ)))
            ⬝ᵥ (pseudoInverse *ᵥ (frameK
              *ᵥ (perpProjector (frameKᵀ *ᵥ tightVec) *ᵥ Pi.single colIndex (1 : ℝ))))) :=
    fun colIndex => blockSecondForm_vecMulVec_left frameV frameK _ _ pseudoInverse
      (perpProjector_mulVec_dotProduct hbne _)
  rw [blockTraceEA]
  simp only [hterm, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
  rw [sum_dotProduct_perpProjector_single hbne,
    sum_dotProduct_mulVec_perpProjector_eq hbne frameK pseudoInverse, eq_sub_of_add_eq' hframe,
    Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub,
    trace_pseudoInverse_mul_chart_eq hunit hinverse,
    dotProduct_complementImage_pseudoInverse hframe htight hsymm hkernel, hbb,
    dotProduct_chartPart_self htight]
  field_simp
  ring

/-- **THE `E_B` TRACE IN CLOSED FORM**: `- (1 - s) tr(N w) + (1 - s) Q / s`. -/
theorem blockTraceEB_eq {frameV frameK : Matrix (Fin 3) (Fin 3) ℝ}
    {weight tightVec : Fin 3 → ℝ} {pseudoInverse : Matrix (Fin 3) (Fin 3) ℝ}
    (hframe : frameV * frameVᵀ + frameK * frameKᵀ = 1)
    (htight : (frameV * frameVᵀ) *ᵥ tightVec
      = fun atomIndex => weight atomIndex * tightVec atomIndex)
    (hunit : tightVec ⬝ᵥ tightVec = 1)
    (hweight0 : ∀ atomIndex, 0 < weight atomIndex) (hweight1 : ∀ atomIndex, weight atomIndex < 1)
    (hinverse : pseudoInverse * (frameV * frameVᵀ - Matrix.diagonal weight)
      = 1 - atomMatrix tightVec) :
    blockTraceEB frameV frameK (frameVᵀ *ᵥ tightVec) (frameKᵀ *ᵥ tightVec) pseudoInverse
      = -((1 - chartMassOf weight tightVec)
          * ∑ atomIndex, weight atomIndex * pseudoInverse atomIndex atomIndex)
        + (1 - chartMassOf weight tightVec)
          * ((fun atomIndex => weight atomIndex * tightVec atomIndex)
            ⬝ᵥ (pseudoInverse *ᵥ fun atomIndex => weight atomIndex * tightVec atomIndex))
          / chartMassOf weight tightVec := by
  have hmass0 : 0 < chartMassOf weight tightVec :=
    chartMass_pos hweight0 (sum_sq_eq_one_of_dotProduct hunit)
  have hmass1 : chartMassOf weight tightVec < 1 :=
    chartMass_lt_one hweight1 (sum_sq_eq_one_of_dotProduct hunit)
  have hgap : 0 < 1 - chartMassOf weight tightVec := by linarith
  have haa := dotProduct_chartPart_self htight
  have hane : (frameVᵀ *ᵥ tightVec) ⬝ᵥ (frameVᵀ *ᵥ tightVec) ≠ 0 := by
    rw [haa]; exact ne_of_gt hmass0
  have hVa : frameV *ᵥ (frameVᵀ *ᵥ tightVec)
      = fun atomIndex => weight atomIndex * tightVec atomIndex := by
    rw [Matrix.mulVec_mulVec, htight]
  have hterm : ∀ colIndex : Fin 3,
      blockSecondForm frameV frameK (frameVᵀ *ᵥ tightVec) (frameKᵀ *ᵥ tightVec) pseudoInverse
        (Matrix.vecMulVec (frameKᵀ *ᵥ tightVec)
          (perpProjector (frameVᵀ *ᵥ tightVec) *ᵥ Pi.single colIndex (1 : ℝ)))
      = ((frameKᵀ *ᵥ tightVec) ⬝ᵥ (frameKᵀ *ᵥ tightVec)) ^ 2
          * ((perpProjector (frameVᵀ *ᵥ tightVec) *ᵥ Pi.single colIndex (1 : ℝ))
            ⬝ᵥ (perpProjector (frameVᵀ *ᵥ tightVec) *ᵥ Pi.single colIndex (1 : ℝ)))
        - ((frameKᵀ *ᵥ tightVec) ⬝ᵥ (frameKᵀ *ᵥ tightVec)) ^ 2
          * ((frameV *ᵥ (perpProjector (frameVᵀ *ᵥ tightVec) *ᵥ Pi.single colIndex (1 : ℝ)))
            ⬝ᵥ (pseudoInverse *ᵥ (frameV
              *ᵥ (perpProjector (frameVᵀ *ᵥ tightVec) *ᵥ Pi.single colIndex (1 : ℝ))))) :=
    fun colIndex => blockSecondForm_vecMulVec_right frameV frameK _ _ pseudoInverse
      (perpProjector_mulVec_dotProduct hane _)
  rw [blockTraceEB]
  simp only [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_dotProduct_perpProjector_single hane,
    sum_dotProduct_mulVec_perpProjector_eq hane frameV pseudoInverse,
    trace_pseudoInverse_mul_chart_eq hunit hinverse, hVa, haa,
    dotProduct_complementPart_self hframe htight hunit]
  field_simp
  ring

/-- **THE FLAT TRACE IS THE SUM OF THE TWO HALVES.**  The remaining part of the flat subspace
carries the zero form. -/
theorem sum_blockSecondForm_flatProjection_eq_add {frameV frameK : Matrix (Fin 3) (Fin 3) ℝ}
    {weight tightVec : Fin 3 → ℝ} {pseudoInverse : Matrix (Fin 3) (Fin 3) ℝ}
    (hframe : frameV * frameVᵀ + frameK * frameKᵀ = 1)
    (htight : (frameV * frameVᵀ) *ᵥ tightVec
      = fun atomIndex => weight atomIndex * tightVec atomIndex)
    (hunit : tightVec ⬝ᵥ tightVec = 1)
    (hweight0 : ∀ atomIndex, 0 < weight atomIndex) (hweight1 : ∀ atomIndex, weight atomIndex < 1)
    (hsymm : pseudoInverseᵀ = pseudoInverse) (hkernel : pseudoInverse *ᵥ tightVec = 0)
    (hinverse : pseudoInverse * (frameV * frameVᵀ - Matrix.diagonal weight)
      = 1 - atomMatrix tightVec) :
    ∑ rowDir : Fin 3, ∑ colDir : Fin 3,
        blockSecondForm frameV frameK (frameVᵀ *ᵥ tightVec) (frameKᵀ *ᵥ tightVec) pseudoInverse
          (flatProjection (Matrix.vecMulVec (frameKᵀ *ᵥ tightVec) (frameVᵀ *ᵥ tightVec))
            (Matrix.single rowDir colDir (1 : ℝ)))
      = blockTraceEA frameV frameK (frameVᵀ *ᵥ tightVec) (frameKᵀ *ᵥ tightVec) pseudoInverse
        + blockTraceEB frameV frameK (frameVᵀ *ᵥ tightVec) (frameKᵀ *ᵥ tightVec)
          pseudoInverse := by
  have hmass0 : 0 < chartMassOf weight tightVec :=
    chartMass_pos hweight0 (sum_sq_eq_one_of_dotProduct hunit)
  have hmass1 : chartMassOf weight tightVec < 1 :=
    chartMass_lt_one hweight1 (sum_sq_eq_one_of_dotProduct hunit)
  have hgap : 0 < 1 - chartMassOf weight tightVec := by linarith
  rw [sum_blockSecondForm_flatProjection_eq hframe htight hunit hweight0 hweight1 hsymm hkernel
    hinverse, blockTraceEA_eq hframe htight hunit hweight0 hweight1 hsymm hkernel hinverse,
    blockTraceEB_eq hframe htight hunit hweight0 hweight1 hinverse, downdateTrace,
    dotProduct_downdateVec_pseudoInverse hsymm hkernel, chordScale]
  have htraceN : Matrix.trace pseudoInverse = ∑ atomIndex, pseudoInverse atomIndex atomIndex := rfl
  have hshifted : ∑ atomIndex, (chartMassOf weight tightVec
        + (1 - 2 * chartMassOf weight tightVec) * weight atomIndex)
        * pseudoInverse atomIndex atomIndex
      = chartMassOf weight tightVec * ∑ atomIndex, pseudoInverse atomIndex atomIndex
        + (1 - 2 * chartMassOf weight tightVec)
          * ∑ atomIndex, weight atomIndex * pseudoInverse atomIndex atomIndex := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun atomIndex _ => by ring
  rw [htraceN, hshifted]
  field_simp
  ring

/-! ## Part VIII: the two halves are negative -/

/-- **THE `E_A` HALF IS NEGATIVE**, from the pointwise negativity `q(c a^T) <= - s^2 |c|^2`. -/
theorem singleBlock_flatTrace_EA_neg {frameV frameK : Matrix (Fin 3) (Fin 3) ℝ}
    {weight tightVec : Fin 3 → ℝ} {pseudoInverse : Matrix (Fin 3) (Fin 3) ℝ}
    (hframe : frameV * frameVᵀ + frameK * frameKᵀ = 1)
    (htight : (frameV * frameVᵀ) *ᵥ tightVec
      = fun atomIndex => weight atomIndex * tightVec atomIndex)
    (hunit : tightVec ⬝ᵥ tightVec = 1)
    (hweight0 : ∀ atomIndex, 0 < weight atomIndex) (hweight1 : ∀ atomIndex, weight atomIndex < 1)
    (hpsd : pseudoInverse.PosSemidef) :
    blockTraceEA frameV frameK (frameVᵀ *ᵥ tightVec) (frameKᵀ *ᵥ tightVec) pseudoInverse < 0 := by
  have hmass0 : 0 < chartMassOf weight tightVec :=
    chartMass_pos hweight0 (sum_sq_eq_one_of_dotProduct hunit)
  have hmass1 : chartMassOf weight tightVec < 1 :=
    chartMass_lt_one hweight1 (sum_sq_eq_one_of_dotProduct hunit)
  have hgap : 0 < 1 - chartMassOf weight tightVec := by linarith
  have hbb := dotProduct_complementPart_self hframe htight hunit
  have haa := dotProduct_chartPart_self htight
  have hbne : (frameKᵀ *ᵥ tightVec) ⬝ᵥ (frameKᵀ *ᵥ tightVec) ≠ 0 := by
    rw [hbb]; exact ne_of_gt hgap
  have hterm : ∀ colIndex : Fin 3,
      blockSecondForm frameV frameK (frameVᵀ *ᵥ tightVec) (frameKᵀ *ᵥ tightVec) pseudoInverse
        (Matrix.vecMulVec (perpProjector (frameKᵀ *ᵥ tightVec) *ᵥ Pi.single colIndex (1 : ℝ))
          (frameVᵀ *ᵥ tightVec))
      ≤ -(chartMassOf weight tightVec ^ 2
          * ((perpProjector (frameKᵀ *ᵥ tightVec) *ᵥ Pi.single colIndex (1 : ℝ))
            ⬝ᵥ (perpProjector (frameKᵀ *ᵥ tightVec) *ᵥ Pi.single colIndex (1 : ℝ)))) := by
    intro colIndex
    rw [blockSecondForm_vecMulVec_left frameV frameK _ _ pseudoInverse
      (perpProjector_mulVec_dotProduct hbne _), haa]
    have hconcave := dotProduct_mulVec_nonneg_of_posSemidef hpsd
      (frameK *ᵥ (perpProjector (frameKᵀ *ᵥ tightVec) *ᵥ Pi.single colIndex (1 : ℝ)))
    nlinarith [sq_nonneg (chartMassOf weight tightVec)]
  have hsum : ∑ colIndex : Fin 3,
      blockSecondForm frameV frameK (frameVᵀ *ᵥ tightVec) (frameKᵀ *ᵥ tightVec) pseudoInverse
        (Matrix.vecMulVec (perpProjector (frameKᵀ *ᵥ tightVec) *ᵥ Pi.single colIndex (1 : ℝ))
          (frameVᵀ *ᵥ tightVec))
      ≤ -(2 * chartMassOf weight tightVec ^ 2) := by
    calc ∑ colIndex : Fin 3,
          blockSecondForm frameV frameK (frameVᵀ *ᵥ tightVec) (frameKᵀ *ᵥ tightVec) pseudoInverse
            (Matrix.vecMulVec
              (perpProjector (frameKᵀ *ᵥ tightVec) *ᵥ Pi.single colIndex (1 : ℝ))
              (frameVᵀ *ᵥ tightVec))
        ≤ ∑ colIndex : Fin 3, -(chartMassOf weight tightVec ^ 2
            * ((perpProjector (frameKᵀ *ᵥ tightVec) *ᵥ Pi.single colIndex (1 : ℝ))
              ⬝ᵥ (perpProjector (frameKᵀ *ᵥ tightVec) *ᵥ Pi.single colIndex (1 : ℝ)))) :=
          Finset.sum_le_sum fun colIndex _ => hterm colIndex
      _ = -(2 * chartMassOf weight tightVec ^ 2) := by
          rw [Finset.sum_neg_distrib, ← Finset.mul_sum,
            sum_dotProduct_perpProjector_single hbne]
          ring
  rw [blockTraceEA, haa]
  refine div_neg_of_neg_of_pos ?_ hmass0
  nlinarith [sq_nonneg (chartMassOf weight tightVec)]

/-- The harmonic mass `E = sum_c y_c^2 / w_c` is positive. -/
theorem harmonicMass_pos {weight tightVec : Fin 3 → ℝ}
    (hweight0 : ∀ atomIndex, 0 < weight atomIndex)
    (hunit : ∑ atomIndex, tightVec atomIndex ^ 2 = 1) :
    0 < ∑ atomIndex, tightVec atomIndex ^ 2 / weight atomIndex := by
  obtain ⟨atomIndex, -, hpos⟩ := exists_sq_pos_of_sum_eq_one hunit
  exact Finset.sum_pos' (fun other _ => div_nonneg (sq_nonneg _) (le_of_lt (hweight0 other)))
    ⟨atomIndex, Finset.mem_univ _, div_pos hpos (hweight0 atomIndex)⟩

/-- The mean of `(w - beta)^2 / w` against the masses `y_c^2` is `s - 2 beta + beta^2 E`. -/
theorem sum_sq_div_weight_eq {weight tightVec : Fin 3 → ℝ}
    (hweight0 : ∀ atomIndex, 0 < weight atomIndex)
    (hunit : ∑ atomIndex, tightVec atomIndex ^ 2 = 1) (beta : ℝ) :
    ∑ atomIndex, ((weight atomIndex - beta) * tightVec atomIndex) ^ 2 / weight atomIndex
      = chartMassOf weight tightVec - 2 * beta
        + beta ^ 2 * ∑ atomIndex, tightVec atomIndex ^ 2 / weight atomIndex := by
  have hterm : ∀ atomIndex,
      ((weight atomIndex - beta) * tightVec atomIndex) ^ 2 / weight atomIndex
        = weight atomIndex * tightVec atomIndex ^ 2 - 2 * beta * tightVec atomIndex ^ 2
          + beta ^ 2 * (tightVec atomIndex ^ 2 / weight atomIndex) := by
    intro atomIndex
    have hne := ne_of_gt (hweight0 atomIndex)
    field_simp
    ring
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hunit,
    chartMassOf]
  ring

/-- **THE `E_B` DOWNDATE IS POSITIVE DEFINITE ON THE PLANE.**  For `x` orthogonal to `y` and
nonzero, `(z . x)^2 < s x^T w x`, with `z = (w - s) y`.  No chord bound is necessary. -/
theorem sq_sum_downdateVec_mul_lt {weight tightVec probe : Fin 3 → ℝ}
    (hweight0 : ∀ atomIndex, 0 < weight atomIndex)
    (hunit : ∑ atomIndex, tightVec atomIndex ^ 2 = 1)
    (horthogonal : ∑ atomIndex, probe atomIndex * tightVec atomIndex = 0) (hne : probe ≠ 0) :
    (∑ atomIndex, downdateVec weight tightVec atomIndex * probe atomIndex) ^ 2
      < chartMassOf weight tightVec * ∑ atomIndex, weight atomIndex * probe atomIndex ^ 2 := by
  have hharmonic := harmonicMass_pos hweight0 hunit
  set harmonic := ∑ atomIndex, tightVec atomIndex ^ 2 / weight atomIndex with hharmonicDef
  have hshift : ∑ atomIndex, downdateVec weight tightVec atomIndex * probe atomIndex
      = ∑ atomIndex, ((weight atomIndex - harmonic⁻¹) * tightVec atomIndex) * probe atomIndex := by
    have hdiff : ∑ atomIndex, downdateVec weight tightVec atomIndex * probe atomIndex
        - ∑ atomIndex, ((weight atomIndex - harmonic⁻¹) * tightVec atomIndex) * probe atomIndex
        = (harmonic⁻¹ - chartMassOf weight tightVec)
          * ∑ atomIndex, probe atomIndex * tightVec atomIndex := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun atomIndex _ => by rw [downdateVec]; ring
    rw [horthogonal, mul_zero] at hdiff
    linarith
  have hcs := weighted_cauchySchwarz_three hweight0
    (fun atomIndex => (weight atomIndex - harmonic⁻¹) * tightVec atomIndex) probe
  have hvalue := sum_sq_div_weight_eq hweight0 hunit harmonic⁻¹
  rw [← hharmonicDef] at hvalue
  have hvalue' : ∑ atomIndex, ((weight atomIndex - harmonic⁻¹) * tightVec atomIndex) ^ 2
        / weight atomIndex
      = chartMassOf weight tightVec - harmonic⁻¹ := by
    rw [hvalue]
    field_simp
    ring
  rw [hvalue'] at hcs
  have hquad : 0 < ∑ atomIndex, weight atomIndex * probe atomIndex ^ 2 := by
    obtain ⟨atomIndex, hne'⟩ := Function.ne_iff.mp hne
    refine Finset.sum_pos' (fun other _ => mul_nonneg (le_of_lt (hweight0 other)) (sq_nonneg _))
      ⟨atomIndex, Finset.mem_univ _, mul_pos (hweight0 atomIndex)
        (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hne')))⟩
  have hinv : 0 < harmonic⁻¹ := inv_pos.mpr hharmonic
  rw [hshift]
  calc (∑ atomIndex, ((weight atomIndex - harmonic⁻¹) * tightVec atomIndex) * probe atomIndex) ^ 2
      ≤ (chartMassOf weight tightVec - harmonic⁻¹)
          * ∑ atomIndex, weight atomIndex * probe atomIndex ^ 2 := hcs
    _ < chartMassOf weight tightVec * ∑ atomIndex, weight atomIndex * probe atomIndex ^ 2 := by
        nlinarith

/-- **THE `E_B` DOWNDATE TRACE IS POSITIVE**: `s tr(N w) - z^T N z > 0`. -/
theorem downdateTraceEB_pos {weight tightVec : Fin 3 → ℝ} {pseudoInverse : Matrix (Fin 3) (Fin 3) ℝ}
    (hweight0 : ∀ atomIndex, 0 < weight atomIndex)
    (hunit : ∑ atomIndex, tightVec atomIndex ^ 2 = 1)
    (hpsd : pseudoInverse.PosSemidef) (hkernel : pseudoInverse *ᵥ tightVec = 0)
    (hne : pseudoInverse ≠ 0) :
    0 < chartMassOf weight tightVec
        * ∑ atomIndex, weight atomIndex * pseudoInverse atomIndex atomIndex
      - downdateVec weight tightVec ⬝ᵥ (pseudoInverse *ᵥ downdateVec weight tightVec) := by
  have hmain := sum_diag_mul_sub_dotProduct_pos (diagWeight := fun atomIndex =>
    chartMassOf weight tightVec * weight atomIndex) (shifted := downdateVec weight tightVec)
    (scale := 1) hpsd hkernel hne (fun probe horthogonal hprobe => by
      rw [one_mul]
      have hlt := sq_sum_downdateVec_mul_lt hweight0 hunit horthogonal hprobe
      rw [Finset.mul_sum] at hlt
      calc (∑ atomIndex, downdateVec weight tightVec atomIndex * probe atomIndex) ^ 2
          < ∑ atomIndex, chartMassOf weight tightVec * (weight atomIndex * probe atomIndex ^ 2) :=
            hlt
        _ = ∑ atomIndex, chartMassOf weight tightVec * weight atomIndex * probe atomIndex ^ 2 :=
            Finset.sum_congr rfl fun atomIndex _ => by ring)
  rw [one_mul] at hmain
  have hfold : ∑ atomIndex, chartMassOf weight tightVec * weight atomIndex
        * pseudoInverse atomIndex atomIndex
      = chartMassOf weight tightVec
        * ∑ atomIndex, weight atomIndex * pseudoInverse atomIndex atomIndex := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun atomIndex _ => by ring
  rw [hfold] at hmain
  exact hmain

/-- **THE `E_B` HALF IS NEGATIVE**, from the `E_B` downdate trace. -/
theorem singleBlock_flatTrace_EB_neg {frameV frameK : Matrix (Fin 3) (Fin 3) ℝ}
    {weight tightVec : Fin 3 → ℝ} {pseudoInverse : Matrix (Fin 3) (Fin 3) ℝ}
    (hframe : frameV * frameVᵀ + frameK * frameKᵀ = 1)
    (htight : (frameV * frameVᵀ) *ᵥ tightVec
      = fun atomIndex => weight atomIndex * tightVec atomIndex)
    (hunit : tightVec ⬝ᵥ tightVec = 1)
    (hweight0 : ∀ atomIndex, 0 < weight atomIndex) (hweight1 : ∀ atomIndex, weight atomIndex < 1)
    (hsymm : pseudoInverseᵀ = pseudoInverse) (hpsd : pseudoInverse.PosSemidef)
    (hkernel : pseudoInverse *ᵥ tightVec = 0)
    (hinverse : pseudoInverse * (frameV * frameVᵀ - Matrix.diagonal weight)
      = 1 - atomMatrix tightVec) :
    blockTraceEB frameV frameK (frameVᵀ *ᵥ tightVec) (frameKᵀ *ᵥ tightVec) pseudoInverse < 0 := by
  have hmass0 : 0 < chartMassOf weight tightVec :=
    chartMass_pos hweight0 (sum_sq_eq_one_of_dotProduct hunit)
  have hmass1 : chartMassOf weight tightVec < 1 :=
    chartMass_lt_one hweight1 (sum_sq_eq_one_of_dotProduct hunit)
  have hgap : 0 < 1 - chartMassOf weight tightVec := by linarith
  have hne : pseudoInverse ≠ 0 := by
    intro hzero
    have htrace := congrArg Matrix.trace hinverse
    rw [hzero, Matrix.zero_mul, Matrix.trace_zero, Matrix.trace_sub, Matrix.trace_one,
      Fintype.card_fin, atomMatrix, Matrix.trace_vecMulVec, hunit] at htrace
    norm_num at htrace
  have hpos := downdateTraceEB_pos hweight0 (sum_sq_eq_one_of_dotProduct hunit) hpsd hkernel hne
  rw [dotProduct_downdateVec_pseudoInverse hsymm hkernel] at hpos
  rw [blockTraceEB_eq hframe htight hunit hweight0 hweight1 hinverse]
  have hkey : -((1 - chartMassOf weight tightVec)
        * ∑ atomIndex, weight atomIndex * pseudoInverse atomIndex atomIndex)
      + (1 - chartMassOf weight tightVec)
        * ((fun atomIndex => weight atomIndex * tightVec atomIndex)
          ⬝ᵥ (pseudoInverse *ᵥ fun atomIndex => weight atomIndex * tightVec atomIndex))
        / chartMassOf weight tightVec
      = -((1 - chartMassOf weight tightVec) / chartMassOf weight tightVec
        * (chartMassOf weight tightVec
            * ∑ atomIndex, weight atomIndex * pseudoInverse atomIndex atomIndex
          - (fun atomIndex => weight atomIndex * tightVec atomIndex)
            ⬝ᵥ (pseudoInverse *ᵥ fun atomIndex => weight atomIndex * tightVec atomIndex))) := by
    field_simp
    ring
  rw [hkey, neg_lt_zero]
  exact mul_pos (div_pos hgap hmass0) hpos

/-- **THE TOTAL FROM THE TWO HALVES.**  The landed flat-trace law again, without the chord. -/
theorem singleBlock_flatTrace_neg_of_split {frameV frameK : Matrix (Fin 3) (Fin 3) ℝ}
    {weight tightVec : Fin 3 → ℝ} {pseudoInverse : Matrix (Fin 3) (Fin 3) ℝ}
    (hframe : frameV * frameVᵀ + frameK * frameKᵀ = 1)
    (htight : (frameV * frameVᵀ) *ᵥ tightVec
      = fun atomIndex => weight atomIndex * tightVec atomIndex)
    (hunit : tightVec ⬝ᵥ tightVec = 1)
    (hweight0 : ∀ atomIndex, 0 < weight atomIndex) (hweight1 : ∀ atomIndex, weight atomIndex < 1)
    (hsymm : pseudoInverseᵀ = pseudoInverse) (hpsd : pseudoInverse.PosSemidef)
    (hkernel : pseudoInverse *ᵥ tightVec = 0)
    (hinverse : pseudoInverse * (frameV * frameVᵀ - Matrix.diagonal weight)
      = 1 - atomMatrix tightVec) :
    ∑ rowDir : Fin 3, ∑ colDir : Fin 3,
        blockSecondForm frameV frameK (frameVᵀ *ᵥ tightVec) (frameKᵀ *ᵥ tightVec) pseudoInverse
          (flatProjection (Matrix.vecMulVec (frameKᵀ *ᵥ tightVec) (frameVᵀ *ᵥ tightVec))
            (Matrix.single rowDir colDir (1 : ℝ)))
      < 0 := by
  rw [sum_blockSecondForm_flatProjection_eq_add hframe htight hunit hweight0 hweight1 hsymm hkernel
    hinverse]
  exact add_neg (singleBlock_flatTrace_EA_neg hframe htight hunit hweight0 hweight1 hpsd)
    (singleBlock_flatTrace_EB_neg hframe htight hunit hweight0 hweight1 hsymm hpsd hkernel hinverse)

end Gtz
