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

/-! ## 4a. The singular surfaces `wn² = 1` and `wq² = 1` are tie-free

On `wn² = 1` with `wq² < 1`, the heavy pair is dominated and its deficit form
vanishes exactly along the `n` axis.  Every triple of the complement
`{b, f, a, e}` contains a ghost, and a ghost reads `n` at `an² = 1 + tb / ta > 1`.
So the four-set selector of the complement dominates strictly.  The mirror
statement holds on `wq² = 1` with `wn² < 1` through the spikes. -/

/-- A symmetric `3 x 3` matrix whose form is a nonnegative combination of the three
squared coordinates is positive semidefinite. -/
theorem posSemidef_of_form_eq_weighted_sq {M : Matrix (Fin 3) (Fin 3) ℝ} (hsym : Mᵀ = M)
    {c0 c1 c2 : ℝ} (h0 : 0 ≤ c0) (h1 : 0 ≤ c1) (h2 : 0 ≤ c2)
    (hform : ∀ w : Fin 3 → ℝ,
      w ⬝ᵥ (M *ᵥ w) = c0 * w 0 ^ 2 + c1 * w 1 ^ 2 + c2 * w 2 ^ 2) :
    M.PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨isHermitian_of_transpose_eq hsym, fun w => ?_⟩
  rw [star_trivial, hform]
  have e0 := mul_nonneg h0 (sq_nonneg (w 0))
  have e1 := mul_nonneg h1 (sq_nonneg (w 1))
  have e2 := mul_nonneg h2 (sq_nonneg (w 2))
  linarith

/-- Every triple of `{2, 3, 4, 5}` contains a ghost (`4` or `5`). -/
theorem ghost_mem_of_triple {T : Finset (Fin 6)} (hT : T.card = 3)
    (hsub : T ⊆ ({0, 1} : Finset (Fin 6))ᶜ) : (4 : Fin 6) ∈ T ∨ (5 : Fin 6) ∈ T := by
  by_contra h
  push Not at h
  have hsub2 : T ⊆ ({2, 3} : Finset (Fin 6)) := by
    intro x hx
    have hx' := hsub hx
    simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hx'
    simp only [Finset.mem_insert, Finset.mem_singleton]
    fin_cases x <;> simp_all
  have := Finset.card_le_card hsub2
  rw [hT, Finset.card_pair (by decide)] at this
  omega

/-- Every triple of `{2, 3, 4, 5}` contains a spike (`2` or `3`). -/
theorem spike_mem_of_triple {T : Finset (Fin 6)} (hT : T.card = 3)
    (hsub : T ⊆ ({0, 1} : Finset (Fin 6))ᶜ) : (2 : Fin 6) ∈ T ∨ (3 : Fin 6) ∈ T := by
  by_contra h
  push Not at h
  have hsub2 : T ⊆ ({4, 5} : Finset (Fin 6)) := by
    intro x hx
    have hx' := hsub hx
    simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hx'
    simp only [Finset.mem_insert, Finset.mem_singleton]
    fin_cases x <;> simp_all
  have := Finset.card_le_card hsub2
  rw [hT, Finset.card_pair (by decide)] at this
  omega

theorem heavyPair_dominated_of_le (hq : d.wq ^ 2 ≤ 1) (hn : d.wn ^ 2 ≤ 1) :
    DominatedPair d.design 0 1 := by
  have htw : 0 < d.tw := d.tw_pos
  refine posSemidef_of_form_eq_weighted_sq (pairDeficit_transpose _ _ _) ?_ ?_ ?_
    (heavyPairDeficit_form d)
  · positivity
  · exact mul_nonneg (mul_nonneg (by norm_num) htw.le) (by linarith)
  · exact mul_nonneg (mul_nonneg (by norm_num) htw.le) (by linarith)

/-- A ghost reads the `n` axis above one when `wn² = 1`: `an² = 1 + tb / ta`. -/
theorem one_lt_an_sq_of_wn (hn : d.wn ^ 2 = 1) : 1 < d.an ^ 2 := by
  have hta := d.ta_pos
  have htb := d.tb_pos
  have hN := d.parseval_n
  rw [hn] at hN
  by_contra h
  push Not at h
  have := mul_le_mul_of_nonneg_left h hta.le
  nlinarith

/-- A spike reads the `q` axis above one when `wq² = 1`: `bq² = 1 + ta / tb`. -/
theorem one_lt_bq_sq_of_wq (hq : d.wq ^ 2 = 1) : 1 < d.bq ^ 2 := by
  have hta := d.ta_pos
  have htb := d.tb_pos
  have hQ := d.parseval_q
  rw [hq] at hQ
  by_contra h
  push Not at h
  have := mul_le_mul_of_nonneg_left h htb.le
  nlinarith

/-- **NO TIE ON THE SURFACE `wn² = 1`** (with `wq² < 1`). -/
theorem not_isTie_of_heavy_singular_n (hq : d.wq ^ 2 < 1) (hn : d.wn ^ 2 = 1) :
    ¬ IsTie d.design := by
  have htw : 0 < d.tw := d.tw_pos
  have han := d.one_lt_an_sq_of_wn hn
  refine not_isTie_of_dominatedPair_of_overread d.design (by decide)
    (d.heavyPair_dominated_of_le hq.le hn.le) ?_
  intro T hT hsub w hw hform
  rw [heavyPairDeficit_form, hn] at hform
  have hc1 : 0 < 2 * d.tw * (1 - d.wq ^ 2) := mul_pos (by positivity) (by linarith)
  have e0 : 0 ≤ 2 * d.tw * w 0 ^ 2 := by positivity
  have e1 : 0 ≤ 2 * d.tw * (1 - d.wq ^ 2) * w 1 ^ 2 := mul_nonneg hc1.le (sq_nonneg _)
  have h0 : w 0 = 0 := by
    have : 2 * d.tw * w 0 ^ 2 = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact pow_eq_zero_iff (by norm_num) |>.mp h
  have h1 : w 1 = 0 := by
    have : 2 * d.tw * (1 - d.wq ^ 2) * w 1 ^ 2 = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact pow_eq_zero_iff (by norm_num) |>.mp h
  have h2 : w 2 ≠ 0 := by
    intro h2
    exact hw (by
      ext i
      fin_cases i <;> simp [h0, h1, h2])
  have hw2 : 0 < w 2 ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 h2))
  have hnorm : w ⬝ᵥ w = w 2 ^ 2 := by
    simp [dotProduct, Fin.sum_univ_three, h0, h1]
    ring
  have hghost : ∀ c : Fin 6, c = 4 ∨ c = 5 → (d.design.atom c ⬝ᵥ w) ^ 2 = d.an ^ 2 * w 2 ^ 2 := by
    intro c hc
    rcases hc with rfl | rfl <;>
      simp [design, atom, dotProduct, Fin.sum_univ_three, h0, h1] <;> ring
  rcases ghost_mem_of_triple hT hsub with hmem | hmem
  · have hle := Finset.single_le_sum (fun x _ => sq_nonneg (d.design.atom x ⬝ᵥ w)) hmem
    rw [hghost 4 (Or.inl rfl)] at hle
    rw [hnorm]
    nlinarith
  · have hle := Finset.single_le_sum (fun x _ => sq_nonneg (d.design.atom x ⬝ᵥ w)) hmem
    rw [hghost 5 (Or.inr rfl)] at hle
    rw [hnorm]
    nlinarith

/-- **NO TIE ON THE SURFACE `wq² = 1`** (with `wn² < 1`). -/
theorem not_isTie_of_heavy_singular_q (hq : d.wq ^ 2 = 1) (hn : d.wn ^ 2 < 1) :
    ¬ IsTie d.design := by
  have htw : 0 < d.tw := d.tw_pos
  have hbq := d.one_lt_bq_sq_of_wq hq
  refine not_isTie_of_dominatedPair_of_overread d.design (by decide)
    (d.heavyPair_dominated_of_le hq.le hn.le) ?_
  intro T hT hsub w hw hform
  rw [heavyPairDeficit_form, hq] at hform
  have hc2 : 0 < 2 * d.tw * (1 - d.wn ^ 2) := mul_pos (by positivity) (by linarith)
  have e0 : 0 ≤ 2 * d.tw * w 0 ^ 2 := by positivity
  have e2 : 0 ≤ 2 * d.tw * (1 - d.wn ^ 2) * w 2 ^ 2 := mul_nonneg hc2.le (sq_nonneg _)
  have h0 : w 0 = 0 := by
    have : 2 * d.tw * w 0 ^ 2 = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact pow_eq_zero_iff (by norm_num) |>.mp h
  have h2 : w 2 = 0 := by
    have : 2 * d.tw * (1 - d.wn ^ 2) * w 2 ^ 2 = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact pow_eq_zero_iff (by norm_num) |>.mp h
  have h1 : w 1 ≠ 0 := by
    intro h1
    exact hw (by
      ext i
      fin_cases i <;> simp [h0, h1, h2])
  have hw1 : 0 < w 1 ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 h1))
  have hnorm : w ⬝ᵥ w = w 1 ^ 2 := by
    simp [dotProduct, Fin.sum_univ_three, h0, h2]
    ring
  have hspike : ∀ c : Fin 6, c = 2 ∨ c = 3 → (d.design.atom c ⬝ᵥ w) ^ 2 = d.bq ^ 2 * w 1 ^ 2 := by
    intro c hc
    rcases hc with rfl | rfl <;>
      simp [design, atom, dotProduct, Fin.sum_univ_three, h0, h2] <;> ring
  rcases spike_mem_of_triple hT hsub with hmem | hmem
  · have hle := Finset.single_le_sum (fun x _ => sq_nonneg (d.design.atom x ⬝ᵥ w)) hmem
    rw [hspike 2 (Or.inl rfl)] at hle
    rw [hnorm]
    nlinarith
  · have hle := Finset.single_le_sum (fun x _ => sq_nonneg (d.design.atom x ⬝ᵥ w)) hmem
    rw [hspike 3 (Or.inr rfl)] at hle
    rw [hnorm]
    nlinarith

/-- **THE CLOSED HALF `wn² ≤ 1` IS TIE-FREE** (with `wq² < 1`). -/
theorem not_isTie_of_wn_sq_le_one (hq : d.wq ^ 2 < 1) (hn : d.wn ^ 2 ≤ 1) :
    ¬ IsTie d.design := by
  rcases lt_or_eq_of_le hn with h | h
  · exact d.not_isTie_of_heavy_short hq h
  · exact d.not_isTie_of_heavy_singular_n hq h

/-- **THE CLOSED HALF `wq² ≤ 1` IS TIE-FREE** (with `wn² < 1`). -/
theorem not_isTie_of_wq_sq_le_one (hq : d.wq ^ 2 ≤ 1) (hn : d.wn ^ 2 < 1) :
    ¬ IsTie d.design := by
  rcases lt_or_eq_of_le hq with h | h
  · exact d.not_isTie_of_heavy_short h hn
  · exact d.not_isTie_of_heavy_singular_q h hn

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

/-! ## 5a. The two-orbit overlap, off the ray

With `X = wn² − 1`, the orbit `{w, b, f}` is strict when `(2bq² − 1) X > wq²`
and the orbit `{b, f, a}` is strict when `(2bp² − 1)(tb − tw X) > ap² ta`, both
affine in `X`.  The two half-lines overlap when the root of the first sits
below the root of the second:
`wq² tw (2bp² − 1) < (2bq² − 1)(tb (2bp² − 1) − ap² ta)`.
Then every `X ≥ 0` has a strict orbit, and `X < 0` has the heavy pair. -/

/-- The orbit `{b, f, a}` is strict when `(2bp² − 1)(tb − tw X) > ap² ta`. -/
theorem gapBFA_posDef_of_affine (hbp : 1 < 2 * d.bp ^ 2) (hbq : 1 < 2 * d.bq ^ 2)
    (hA : d.ap ^ 2 * d.ta
      < (2 * d.bp ^ 2 - 1) * (d.tb - (1 / 2 - d.ta - d.tb) * (d.wn ^ 2 - 1))) :
    d.gapBFA.PosDef := by
  have hta := d.ta_pos
  have hN := d.parseval_n
  rw [gapBFA_posDef_iff]
  refine ⟨by nlinarith [sq_nonneg d.ap], hbq, ?_⟩
  have hid : d.ta * ((2 * d.bp ^ 2 + d.ap ^ 2 - 1) * (d.an ^ 2 - 1) - d.ap ^ 2 * d.an ^ 2)
      = (2 * d.bp ^ 2 - 1) * (d.tb - (1 / 2 - d.ta - d.tb) * (d.wn ^ 2 - 1))
        - d.ap ^ 2 * d.ta := by
    linear_combination (2 * d.bp ^ 2 - 1) / 2 * hN
  have hpos : 0 < d.ta * ((2 * d.bp ^ 2 + d.ap ^ 2 - 1) * (d.an ^ 2 - 1)
      - d.ap ^ 2 * d.an ^ 2) := by
    rw [hid]
    linarith
  exact (mul_pos_iff_of_pos_left hta).mp hpos

/-- The orbit `{w, b, f}` is strict when `(2bq² − 1) X > wq²`. -/
theorem gapBFW_posDef_of_affine (hbp : 1 < 2 * d.bp ^ 2) (hbq : 1 < 2 * d.bq ^ 2)
    (hB : d.wq ^ 2 < (2 * d.bq ^ 2 - 1) * (d.wn ^ 2 - 1)) : d.gapBFW.PosDef := by
  rw [gapBFW_posDef_iff]
  refine ⟨hbp, by nlinarith [sq_nonneg d.wq], ?_⟩
  have hid : (2 * d.bq ^ 2 + d.wq ^ 2 - 1) * (d.wn ^ 2 - 1) - d.wq ^ 2 * d.wn ^ 2
      = (2 * d.bq ^ 2 - 1) * (d.wn ^ 2 - 1) - d.wq ^ 2 := by ring
  rw [hid]
  linarith

/-- **THE TWO-ORBIT OVERLAP KILLS THE MEMBER.**  When the half-lines of
`{w, b, f}` and `{b, f, a}` overlap, no value of `wn²` gives a tie. -/
theorem not_isTie_of_orbit_overlap (hq : d.wq ^ 2 < 1) (hbp : 1 < 2 * d.bp ^ 2)
    (hbq : 1 < 2 * d.bq ^ 2)
    (hΦ : d.wq ^ 2 * (1 / 2 - d.ta - d.tb) * (2 * d.bp ^ 2 - 1)
      < (2 * d.bq ^ 2 - 1) * (d.tb * (2 * d.bp ^ 2 - 1) - d.ap ^ 2 * d.ta)) :
    ¬ IsTie d.design := by
  have hta := d.ta_pos
  have htw : 0 < 1 / 2 - d.ta - d.tb := d.tw_pos
  by_cases hn : d.wn ^ 2 < 1
  · exact d.not_isTie_of_heavy_short hq hn
  · refine d.not_isTie_of_orbitStrict ?_
    by_cases hX : (2 * d.bq ^ 2 - 1) * (d.wn ^ 2 - 1) ≤ d.wq ^ 2
    · refine Or.inr (Or.inr (Or.inr (Or.inl (d.gapBFA_posDef_of_affine hbp hbq ?_))))
      have hK : 0 ≤ (1 / 2 - d.ta - d.tb) * (2 * d.bp ^ 2 - 1) :=
        mul_nonneg htw.le (by linarith)
      have h1 := mul_le_mul_of_nonneg_left hX hK
      have hbq' : 0 < 2 * d.bq ^ 2 - 1 := by linarith
      have h2 : (1 / 2 - d.ta - d.tb) * (2 * d.bp ^ 2 - 1) * (d.wn ^ 2 - 1)
          < d.tb * (2 * d.bp ^ 2 - 1) - d.ap ^ 2 * d.ta := by
        by_contra hcon
        push Not at hcon
        have := mul_le_mul_of_nonneg_left hcon hbq'.le
        nlinarith
      nlinarith
    · push Not at hX
      exact Or.inr (Or.inr (Or.inl (d.gapBFW_posDef_of_affine hbp hbq hX)))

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
