/-
# Dominated mirror pairs in the Klein-symmetric family

The Klein-symmetric family `Gtz.SymmetricCollapseData` has three mirror
pairs: the heavy pair `{w, g}`, the spike pair `{b, f}` and the ghost pair
`{a, e}`.  The pair deficit of a mirror pair is DIAGONAL, so its positive
definiteness is three coordinate inequalities.  A strictly dominated pair
excludes a tie (`Gtz.not_isTie_of_strictlyDominatedPair`), so each mirror
pair gives an explicit tie-free region of the family:

* the heavy pair, when `wq² < 1` and `wn² < 1`;
* the spike pair, when `bp² < 1` and `bq² < 1`;
* the ghost pair, when `ap² < 1` and `an² < 1`.

At the singular point `wq² = 2/3` and `wn² = 1`: the heavy-pair region has
the singular point on its boundary, where the heavy pair is dominated with
equality along the `n` axis.  Through the axis Parseval equations, the
heavy-pair conditions `wq² < 1` and `wn² < 1` read `bq² > 1 + ta / tb` and
`an² > 1 + tb / ta`.  The second one is the boundary at the singular point.
-/
import Gtz.Wave.DominatedPair
import Gtz.Wave.SymmetricCollapseFamily

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000

namespace Gtz

open Matrix

/-! ## 1. A diagonal quadratic form with positive coefficients is positive definite -/

/-- A symmetric `3 x 3` matrix whose form is a positive combination of the three
squared coordinates is positive definite. -/
theorem posDef_of_form_eq_weighted_sq {M : Matrix (Fin 3) (Fin 3) ℝ} (hsym : Mᵀ = M)
    {c0 c1 c2 : ℝ} (h0 : 0 < c0) (h1 : 0 < c1) (h2 : 0 < c2)
    (hform : ∀ w : Fin 3 → ℝ,
      w ⬝ᵥ (M *ᵥ w) = c0 * w 0 ^ 2 + c1 * w 1 ^ 2 + c2 * w 2 ^ 2) :
    M.PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨isHermitian_of_transpose_eq hsym, fun w hw => ?_⟩
  rw [star_trivial, hform]
  have hne : w 0 ≠ 0 ∨ w 1 ≠ 0 ∨ w 2 ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hw (by
      ext i
      fin_cases i <;> simp [hall.1, hall.2.1, hall.2.2])
  have hsq : ∀ x : ℝ, x ≠ 0 → 0 < x ^ 2 := fun x hx =>
    lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hx))
  have e0 := mul_nonneg h0.le (sq_nonneg (w 0))
  have e1 := mul_nonneg h1.le (sq_nonneg (w 1))
  have e2 := mul_nonneg h2.le (sq_nonneg (w 2))
  rcases hne with h | h | h
  · linarith [mul_pos h0 (hsq _ h)]
  · linarith [mul_pos h1 (hsq _ h)]
  · linarith [mul_pos h2 (hsq _ h)]

namespace SymmetricCollapseData

variable (d : SymmetricCollapseData)

theorem design_weight (c : Fin 6) : d.design.weight c = d.weight c := rfl

theorem design_atom (c : Fin 6) : d.design.atom c = d.atom c := rfl

/-! ## 2. The three mirror-pair deficits are diagonal -/

/-- The heavy pair `{w, g}` (labels `0, 1`): its deficit form is
`2 tw (w₀² + (1 - wq²) w₁² + (1 - wn²) w₂²)`. -/
theorem heavyPairDeficit_form (w : Fin 3 → ℝ) :
    w ⬝ᵥ (pairDeficit d.design 0 1 *ᵥ w)
      = 2 * d.tw * w 0 ^ 2 + 2 * d.tw * (1 - d.wq ^ 2) * w 1 ^ 2
        + 2 * d.tw * (1 - d.wn ^ 2) * w 2 ^ 2 := by
  rw [pairDeficit_form, design_weight, design_weight, design_atom, design_atom]
  simp only [weight, atom, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  ring

/-- The spike pair `{b, f}` (labels `2, 3`): its deficit form is
`2 tb ((1 - bp²) w₀² + (1 - bq²) w₁² + w₂²)`. -/
theorem spikePairDeficit_form (w : Fin 3 → ℝ) :
    w ⬝ᵥ (pairDeficit d.design 2 3 *ᵥ w)
      = 2 * d.tb * (1 - d.bp ^ 2) * w 0 ^ 2 + 2 * d.tb * (1 - d.bq ^ 2) * w 1 ^ 2
        + 2 * d.tb * w 2 ^ 2 := by
  rw [pairDeficit_form, design_weight, design_weight, design_atom, design_atom]
  simp [weight, atom, dotProduct, Fin.sum_univ_three]
  ring

/-- The ghost pair `{a, e}` (labels `4, 5`): its deficit form is
`2 ta ((1 - ap²) w₀² + w₁² + (1 - an²) w₂²)`. -/
theorem ghostPairDeficit_form (w : Fin 3 → ℝ) :
    w ⬝ᵥ (pairDeficit d.design 4 5 *ᵥ w)
      = 2 * d.ta * (1 - d.ap ^ 2) * w 0 ^ 2 + 2 * d.ta * w 1 ^ 2
        + 2 * d.ta * (1 - d.an ^ 2) * w 2 ^ 2 := by
  rw [pairDeficit_form, design_weight, design_weight, design_atom, design_atom]
  simp [weight, atom, dotProduct, Fin.sum_univ_three]
  ring

/-! ## 3. Three explicit tie-free regions -/

/-- **THE HEAVY PAIR IS STRICTLY DOMINATED** when `wq² < 1` and `wn² < 1`. -/
theorem strictlyDominatedPair_heavy (hq : d.wq ^ 2 < 1) (hn : d.wn ^ 2 < 1) :
    StrictlyDominatedPair d.design 0 1 := by
  have htw : 0 < d.tw := d.tw_pos
  refine posDef_of_form_eq_weighted_sq (pairDeficit_transpose _ _ _) ?_ ?_ ?_
    (heavyPairDeficit_form d)
  · positivity
  · exact mul_pos (mul_pos two_pos htw) (by linarith)
  · exact mul_pos (mul_pos two_pos htw) (by linarith)

/-- **THE SPIKE PAIR IS STRICTLY DOMINATED** when `bp² < 1` and `bq² < 1`. -/
theorem strictlyDominatedPair_spike (hp : d.bp ^ 2 < 1) (hq : d.bq ^ 2 < 1) :
    StrictlyDominatedPair d.design 2 3 := by
  have htb : 0 < d.tb := d.tb_pos
  refine posDef_of_form_eq_weighted_sq (pairDeficit_transpose _ _ _) ?_ ?_ ?_
    (spikePairDeficit_form d)
  · exact mul_pos (mul_pos two_pos htb) (by linarith)
  · exact mul_pos (mul_pos two_pos htb) (by linarith)
  · positivity

/-- **THE GHOST PAIR IS STRICTLY DOMINATED** when `ap² < 1` and `an² < 1`. -/
theorem strictlyDominatedPair_ghost (hp : d.ap ^ 2 < 1) (hn : d.an ^ 2 < 1) :
    StrictlyDominatedPair d.design 4 5 := by
  have hta : 0 < d.ta := d.ta_pos
  refine posDef_of_form_eq_weighted_sq (pairDeficit_transpose _ _ _) ?_ ?_ ?_
    (ghostPairDeficit_form d)
  · exact mul_pos (mul_pos two_pos hta) (by linarith)
  · positivity
  · exact mul_pos (mul_pos two_pos hta) (by linarith)

/-- **NO TIE WITH SHORT HEAVY ATOMS.**  The region `wq² < 1`, `wn² < 1` of the
family is tie-free.  The singular point (`wq² = 2/3`, `wn² = 1`) sits on its
boundary. -/
theorem not_isTie_of_heavy_short (hq : d.wq ^ 2 < 1) (hn : d.wn ^ 2 < 1) :
    ¬ IsTie d.design :=
  not_isTie_of_strictlyDominatedPair d.design (by decide)
    (strictlyDominatedPair_heavy d hq hn)

/-- **NO TIE WITH SHORT SPIKES.** -/
theorem not_isTie_of_spike_short (hp : d.bp ^ 2 < 1) (hq : d.bq ^ 2 < 1) :
    ¬ IsTie d.design :=
  not_isTie_of_strictlyDominatedPair d.design (by decide)
    (strictlyDominatedPair_spike d hp hq)

/-- **NO TIE WITH SHORT GHOSTS.** -/
theorem not_isTie_of_ghost_short (hp : d.ap ^ 2 < 1) (hn : d.an ^ 2 < 1) :
    ¬ IsTie d.design :=
  not_isTie_of_strictlyDominatedPair d.design (by decide)
    (strictlyDominatedPair_ghost d hp hn)

/-! ## 4. The heavy-pair region in spike coordinates -/

/-- Through the `q` axis Parseval equation, `wq² < 1` is `bq² > 1 + ta / tb`. -/
theorem wq_sq_lt_one_iff : d.wq ^ 2 < 1 ↔ 1 + d.ta / d.tb < d.bq ^ 2 := by
  have htb : 0 < d.tb := d.tb_pos
  have htw : 0 < 1 / 2 - d.ta - d.tb := d.tw_pos
  have hq := d.parseval_q
  have key : 1 + d.ta / d.tb = (d.tb + d.ta) / d.tb := by
    rw [eq_div_iff htb.ne', add_mul, one_mul, div_mul_cancel₀ _ htb.ne']
  rw [key, div_lt_iff₀ htb]
  constructor
  · intro h
    nlinarith [mul_pos htw (sub_pos.mpr h)]
  · intro h
    by_contra hcon
    push Not at hcon
    nlinarith [mul_nonneg htw.le (sub_nonneg.mpr hcon)]

/-- Through the `n` axis Parseval equation, `wn² < 1` is `an² > 1 + tb / ta`. -/
theorem wn_sq_lt_one_iff : d.wn ^ 2 < 1 ↔ 1 + d.tb / d.ta < d.an ^ 2 := by
  have hta : 0 < d.ta := d.ta_pos
  have htw : 0 < 1 / 2 - d.ta - d.tb := d.tw_pos
  have hn := d.parseval_n
  have key : 1 + d.tb / d.ta = (d.ta + d.tb) / d.ta := by
    rw [eq_div_iff hta.ne', add_mul, one_mul, div_mul_cancel₀ _ hta.ne']
  rw [key, div_lt_iff₀ hta]
  constructor
  · intro h
    nlinarith [mul_pos htw (sub_pos.mpr h)]
  · intro h
    by_contra hcon
    push Not at hcon
    nlinarith [mul_nonneg htw.le (sub_nonneg.mpr hcon)]

/-- **THE HEAVY-PAIR KILL IN SPIKE AND GHOST COORDINATES.**  A member with
`bq² > 1 + ta / tb` and `an² > 1 + tb / ta` is not a tie. -/
theorem not_isTie_of_long_spike_and_ghost (hq : 1 + d.ta / d.tb < d.bq ^ 2)
    (hn : 1 + d.tb / d.ta < d.an ^ 2) : ¬ IsTie d.design :=
  d.not_isTie_of_heavy_short (d.wq_sq_lt_one_iff.mpr hq) (d.wn_sq_lt_one_iff.mpr hn)

/-! ## 5. The singular ray is tie-free

On the ray `wq² = 2/3`, `ap² = 2` through the singular point, with `X = wn² − 1`:
the heavy pair is strictly dominated for `X < 0`, the orbit `{b, f, a}` is strict
for `(1 − 2ta − 2tb)(1 − 4ta − tb) X < 2tb (1 − 6ta − tb)`, and the orbit
`{w, b, f}` is strict for `(1 + 4ta + tb) X > 2tb`.  The two orbit regions
overlap for `ta, tb ≤ 1/10`, by the polynomial margin
`4ta + 3tb − 32ta² − 20 ta tb − 3tb² > 0`.  The three regions cover the ray. -/

/-- The orbit `{b, f, a}` is strict on the ray when `(1 + 4ta + tb)(wn² − 1) ≤ 2tb`. -/
theorem gapBFA_posDef_of_ray (hq : d.wq ^ 2 = 2 / 3) (hp : d.ap ^ 2 = 2)
    (hta : d.ta ≤ 1 / 10) (htb : d.tb ≤ 1 / 10)
    (hX : (d.wn ^ 2 - 1) * (1 + 4 * d.ta + d.tb) ≤ 2 * d.tb) : d.gapBFA.PosDef := by
  have hta0 := d.ta_pos
  have htb0 := d.tb_pos
  have hP := d.parseval_p
  have hQ := d.parseval_q
  have hN := d.parseval_n
  rw [hp] at hP
  rw [hq] at hQ
  rw [gapBFA_posDef_iff, hp]
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [sq_nonneg d.bp]
  · by_contra h
    push Not at h
    have := mul_le_mul_of_nonneg_left h htb0.le
    nlinarith
  · have hK : 0 ≤ (1 - 2 * d.ta - 2 * d.tb) * (1 - 4 * d.ta - d.tb) :=
      mul_nonneg (by linarith) (by linarith)
    have h1 := mul_le_mul_of_nonneg_left hX hK
    have hpoly : 0 < 2 * d.tb * (4 * d.ta + 3 * d.tb - 32 * d.ta ^ 2 - 20 * d.ta * d.tb
        - 3 * d.tb ^ 2) := by
      apply mul_pos (by linarith)
      nlinarith [mul_pos hta0 (by linarith : (0 : ℝ) < 1 - 8 * d.ta),
        mul_pos htb0 (by linarith : (0 : ℝ) < 3 - 20 * d.ta - 3 * d.tb)]
    have hR : 0 < (1 + 4 * d.ta + d.tb) * (2 * d.tb * (1 - 6 * d.ta - d.tb)
        - (1 - 2 * d.ta - 2 * d.tb) * (1 - 4 * d.ta - d.tb) * (d.wn ^ 2 - 1)) := by
      nlinarith [h1, hpoly]
    have hRHS : 0 < 2 * d.tb * (1 - 6 * d.ta - d.tb)
        - (1 - 2 * d.ta - 2 * d.tb) * (1 - 4 * d.ta - d.tb) * (d.wn ^ 2 - 1) :=
      (mul_pos_iff_of_pos_left (by linarith)).mp hR
    have hid : 2 * d.ta * d.tb * ((2 * d.bp ^ 2 + 2 - 1) * (d.an ^ 2 - 1) - 2 * d.an ^ 2)
        = 2 * d.tb * (1 - 6 * d.ta - d.tb)
          - (1 - 2 * d.ta - 2 * d.tb) * (1 - 4 * d.ta - d.tb) * (d.wn ^ 2 - 1) := by
      linear_combination (2 * d.ta * (d.an ^ 2 - 1)) * hP + (1 - 4 * d.ta - d.tb) * hN
    have hpos : 0 < 2 * d.ta * d.tb := by positivity
    rw [← hid] at hRHS
    exact (mul_pos_iff_of_pos_left hpos).mp hRHS

/-- The orbit `{w, b, f}` is strict on the ray when `(1 + 4ta + tb)(wn² − 1) > 2tb`. -/
theorem gapBFW_posDef_of_ray (hq : d.wq ^ 2 = 2 / 3) (hp : d.ap ^ 2 = 2)
    (hta : d.ta ≤ 1 / 10) (htb : d.tb ≤ 1 / 10)
    (hX : 2 * d.tb < (d.wn ^ 2 - 1) * (1 + 4 * d.ta + d.tb)) : d.gapBFW.PosDef := by
  have hta0 := d.ta_pos
  have htb0 := d.tb_pos
  have hP := d.parseval_p
  have hQ := d.parseval_q
  rw [hp] at hP
  rw [hq] at hQ
  rw [gapBFW_posDef_iff, hq]
  have hbq : 1 < 2 * d.bq ^ 2 := by
    by_contra h
    push Not at h
    have := mul_le_mul_of_nonneg_left h htb0.le
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · by_contra h
    push Not at h
    have := mul_le_mul_of_nonneg_left h htb0.le
    nlinarith
  · linarith
  · have hid : 3 * d.tb * ((2 * d.bq ^ 2 + 2 / 3 - 1) * (d.wn ^ 2 - 1) - 2 / 3 * d.wn ^ 2)
        = (1 + 4 * d.ta + d.tb) * (d.wn ^ 2 - 1) - 2 * d.tb := by
      linear_combination (3 * (d.wn ^ 2 - 1)) * hQ
    have hpos : 0 < 3 * d.tb := by positivity
    have hR : 0 < (1 + 4 * d.ta + d.tb) * (d.wn ^ 2 - 1) - 2 * d.tb := by linarith
    rw [← hid] at hR
    exact (mul_pos_iff_of_pos_left hpos).mp hR

/-- **THE SINGULAR RAY IS TIE-FREE.**  On the ray `wq² = 2/3`, `ap² = 2` with
`ta, tb ≤ 1/10`, no member of the family is a tie: below `wn² = 1` the heavy
pair is strictly dominated, and above it one of the orbits `{b, f, a}` and
`{w, b, f}` is strict. -/
theorem not_isTie_of_singularRay (hq : d.wq ^ 2 = 2 / 3) (hp : d.ap ^ 2 = 2)
    (hta : d.ta ≤ 1 / 10) (htb : d.tb ≤ 1 / 10) : ¬ IsTie d.design := by
  by_cases hn : d.wn ^ 2 < 1
  · exact d.not_isTie_of_heavy_short (by rw [hq]; norm_num) hn
  · refine d.not_isTie_of_orbitStrict ?_
    by_cases hX : (d.wn ^ 2 - 1) * (1 + 4 * d.ta + d.tb) ≤ 2 * d.tb
    · exact Or.inr (Or.inr (Or.inr (Or.inl (d.gapBFA_posDef_of_ray hq hp hta htb hX))))
    · push Not at hX
      exact Or.inr (Or.inr (Or.inl (d.gapBFW_posDef_of_ray hq hp hta htb hX)))

end SymmetricCollapseData

end Gtz
