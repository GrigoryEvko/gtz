import Gtz.Wave.TransferPairLaw

/-!
# The sign of the leak diagonal at a crux

The two-sided sandwich of `Gtz/Wave/AffineSandwich.lean` holds at every crux and at every chart
flat pair `(h, dt)`:

    Σ_c dt_c² / (1 - w_c)  ≤  2 Σ_c h_c dt_c  ≤  Σ_c dt_c² / w_c.

This module reads the lower half at one frame direction, and it gives that half a shape with no
weight direction on the right.

**The variance form.**  A chart flat pair has `Σ_c dt_c = 0`, so the pairing `Σ_c h_c dt_c` stays
the same when a constant leaves `h`.  The termwise bound `2 x y ≤ 2 x² b + y² / (2 b)` at
`x = h_c - shift`, `y = dt_c` and `b = 1 - w_c` then gives

    Σ_c dt_c² / (1 - w_c)  ≤  4 Σ_c (h_c - shift)² (1 - w_c)

for every real shift.  The best shift is the `(1 - w)`-mean of `h`, and the right side carries no
weight direction at all.  The landed sandwich never used the zero-sum clause, so this bound is a
new consequence and not an instance.

**The single-atom form.**  At `h = Pi.single c 1` the pairing is the single entry `dt_c`, so

    0  ≤  Σ_d dt_d² / (1 - w_d)  ≤  2 dt_c.

The five other entries sum to `-dt_c`, and Sedrakyan's lemma on them adds the ceiling

    dt_c  ≤  2 (1 - w_c) (5 - W + w_c) / (6 - W),        W = Σ_c w_c.

**The matrix form.**  Write `Y'[T,c] = y_{T,c}²` on the block, `S'[T,c] = (P y_T)_c²` off the
block, and `L' = Y' W (1 - W) - S'`.  A chart flat pair solves `2 L' h = Y' dt` at every active
triple.  With `Y'` invertible the weight direction at `h = e_c` is the column
`dt = 2 (Y'⁻¹ L') e_c`, so `dt_c = 2 (Y'⁻¹ L')_cc`.  The floor above says that the diagonal of the
leak operator is nonnegative, that is `(Y'⁻¹ S')_cc ≤ w_c (1 - w_c)`.  The ceiling above says
`(Y'⁻¹ L')_cc ≤ (1 - w_c) (5 - W + w_c) / (6 - W)`.  The factor two between the two readings is
the factor two in `dt = 2 (Y'⁻¹ L') e_c`.
-/

namespace Gtz

variable (crux : SixThreeCrux) {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}

/-! ## 1. The single-atom frame direction -/

/-- The pairing of a weight direction with a single-atom frame direction is one entry.  It is
`Gtz.sum_mul_pi_single` with the two factors in the other order. -/
theorem sum_singleFrame_mul (atomIndex : Fin 6) (dt : Fin 6 → ℝ) :
    ∑ index, (Pi.single atomIndex (1 : ℝ) : Fin 6 → ℝ) index * dt index = dt atomIndex := by
  rw [Finset.sum_congr rfl fun index _ => mul_comm
    ((Pi.single atomIndex (1 : ℝ) : Fin 6 → ℝ) index) (dt index)]
  exact sum_mul_pi_single dt atomIndex

/-! ## 2. The variance form of the lower half -/

/-- **THE FRAME VARIANCE BOUND.**  At a crux the weight direction of every chart flat pair has
`(1 - w)⁻¹`-energy at most four times the `(1 - w)`-energy of the recentered frame direction.
The bound holds at every shift, and the best shift is the `(1 - w)`-mean of the frame direction.
The proof consumes the zero-sum clause of `Gtz.IsChartFlatPair`, which the sandwich itself never
used. -/
theorem SixThreeCrux.sum_sq_div_le_frameVariance_of_chartFlatPair
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (h dt : Fin 6 → ℝ) (hflat : IsChartFlatPair crux tightDir h dt) (shift : ℝ) :
    ∑ c, dt c ^ 2 / (1 - levelWeight crux c)
      ≤ 4 * ∑ c, (h c - shift) ^ 2 * (1 - levelWeight crux c) := by
  have hlow := crux.dualDrift_nonpos_of_chartFlatPair htight h dt hflat
  have hshift : ∑ c, (h c - shift) * dt c = ∑ c, h c * dt c := by
    have hsplit : ∑ c, (h c - shift) * dt c = (∑ c, h c * dt c) - shift * ∑ c, dt c := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun c _ => by ring
    rw [hsplit, hflat.1, mul_zero, sub_zero]
  have hterm : ∑ c, 2 * ((h c - shift) * dt c)
      ≤ ∑ c, (2 * ((h c - shift) ^ 2 * (1 - levelWeight crux c))
        + dt c ^ 2 / (1 - levelWeight crux c) / 2) := by
    refine Finset.sum_le_sum fun c _ => ?_
    have hblock : 0 < 1 - levelWeight crux c := sub_pos.mpr (levelWeight_lt_one crux c)
    have hkey : 2 * ((h c - shift) * dt c)
        - 2 * ((h c - shift) ^ 2 * (1 - levelWeight crux c))
        ≤ dt c ^ 2 / (1 - levelWeight crux c) / 2 := by
      rw [div_div, le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (2 * (1 - levelWeight crux c) * (h c - shift) - dt c)]
    linarith
  have hleft : ∑ c, 2 * ((h c - shift) * dt c) = 2 * ∑ c, h c * dt c := by
    rw [← Finset.mul_sum, hshift]
  have hright : ∑ c, (2 * ((h c - shift) ^ 2 * (1 - levelWeight crux c))
        + dt c ^ 2 / (1 - levelWeight crux c) / 2)
      = 2 * (∑ c, (h c - shift) ^ 2 * (1 - levelWeight crux c))
        + (∑ c, dt c ^ 2 / (1 - levelWeight crux c)) / 2 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
  rw [hleft, hright] at hterm
  linarith

/-! ## 3. The floor on the leak diagonal -/

/-- **THE LOWER HALF AT ONE ATOM.**  At a crux a chart flat pair whose frame direction is the
single atom `atomIndex` has `Σ_d dt_d² / (1 - w_d) ≤ 2 dt_c`. -/
theorem SixThreeCrux.sum_sq_div_le_two_mul_of_singleFrame
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (atomIndex : Fin 6) (dt : Fin 6 → ℝ)
    (hflat : IsChartFlatPair crux tightDir (Pi.single atomIndex 1) dt) :
    ∑ index, dt index ^ 2 / (1 - levelWeight crux index) ≤ 2 * dt atomIndex := by
  have hlow := crux.dualDrift_nonpos_of_chartFlatPair htight (Pi.single atomIndex 1) dt hflat
  rwa [sum_singleFrame_mul] at hlow

/-- **THE SIGN LAW.**  At a crux the weight direction of a single-atom chart flat pair is
nonnegative at its own atom.  In the matrix form the diagonal of the leak operator `Y'⁻¹ L'` is
nonnegative, that is `(Y'⁻¹ S')_cc ≤ w_c (1 - w_c)`. -/
theorem SixThreeCrux.singleFrame_weight_nonneg
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (atomIndex : Fin 6) (dt : Fin 6 → ℝ)
    (hflat : IsChartFlatPair crux tightDir (Pi.single atomIndex 1) dt) :
    0 ≤ dt atomIndex := by
  have hfloor := crux.sum_sq_div_le_two_mul_of_singleFrame htight atomIndex dt hflat
  have hnonneg : 0 ≤ ∑ index, dt index ^ 2 / (1 - levelWeight crux index) :=
    Finset.sum_nonneg fun index _ =>
      div_nonneg (sq_nonneg _) (sub_pos.mpr (levelWeight_lt_one crux index)).le
  linarith

/-! ## 4. The ceiling on the leak diagonal -/

/-- **THE CEILING.**  At a crux the weight direction of a single-atom chart flat pair obeys
`dt_c ≤ 2 (1 - w_c) (5 - W + w_c) / (6 - W)` with `W = Σ_c w_c`.  The proof adds the Cauchy-Schwarz
bound on the five other entries, whose sum is `-dt_c`, to the floor above.  In the
matrix form the diagonal of the leak operator obeys
`(Y'⁻¹ L')_cc ≤ (1 - w_c) (5 - W + w_c) / (6 - W)`. -/
theorem SixThreeCrux.singleFrame_weight_le
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (atomIndex : Fin 6) (dt : Fin 6 → ℝ)
    (hflat : IsChartFlatPair crux tightDir (Pi.single atomIndex 1) dt) :
    dt atomIndex ≤ 2 * ((1 - levelWeight crux atomIndex)
      * (5 - ∑ index, levelWeight crux index + levelWeight crux atomIndex)
      / (6 - ∑ index, levelWeight crux index)) := by
  have hWlt := sum_levelWeight_lt_one crux
  have hwpos := levelWeight_pos crux atomIndex
  have hblock : ∀ index : Fin 6, 0 < 1 - levelWeight crux index := fun index =>
    sub_pos.mpr (levelWeight_lt_one crux index)
  have hfloor := crux.sum_sq_div_le_two_mul_of_singleFrame htight atomIndex dt hflat
  have hnonneg := crux.singleFrame_weight_nonneg htight atomIndex dt hflat
  have hdtErase : ∑ index ∈ Finset.univ.erase atomIndex, dt index = -dt atomIndex := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ atomIndex), hflat.1, zero_sub]
  have hone : ∑ index : Fin 6, (1 - levelWeight crux index)
      = 6 - ∑ index, levelWeight crux index := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    norm_num
  have hweightErase : ∑ index ∈ Finset.univ.erase atomIndex, (1 - levelWeight crux index)
      = 5 - ∑ index, levelWeight crux index + levelWeight crux atomIndex := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ atomIndex), hone]
    ring
  have hsqErase : ∑ index ∈ Finset.univ.erase atomIndex,
        dt index ^ 2 / (1 - levelWeight crux index)
      = (∑ index, dt index ^ 2 / (1 - levelWeight crux index))
        - dt atomIndex ^ 2 / (1 - levelWeight crux atomIndex) :=
    Finset.sum_erase_eq_sub (Finset.mem_univ atomIndex)
  have hCS := Finset.sq_sum_div_le_sum_sq_div (Finset.univ.erase atomIndex) dt
    (g := fun index => 1 - levelWeight crux index) fun index _ => hblock index
  rw [hdtErase, hweightErase, hsqErase, neg_sq] at hCS
  have hApos : 0 < 5 - ∑ index, levelWeight crux index + levelWeight crux atomIndex := by
    linarith
  have hBpos : 0 < 1 - levelWeight crux atomIndex := hblock atomIndex
  have hsix : 0 < 6 - ∑ index, levelWeight crux index := by linarith
  have hcomb : dt atomIndex ^ 2
        / (5 - ∑ index, levelWeight crux index + levelWeight crux atomIndex)
      + dt atomIndex ^ 2 / (1 - levelWeight crux atomIndex) ≤ 2 * dt atomIndex := by
    linarith
  have hexp : dt atomIndex ^ 2
        / (5 - ∑ index, levelWeight crux index + levelWeight crux atomIndex)
      + dt atomIndex ^ 2 / (1 - levelWeight crux atomIndex)
      = dt atomIndex ^ 2
          * ((5 - ∑ index, levelWeight crux index + levelWeight crux atomIndex)
            + (1 - levelWeight crux atomIndex))
        / ((5 - ∑ index, levelWeight crux index + levelWeight crux atomIndex)
          * (1 - levelWeight crux atomIndex)) := by
    field_simp
    ring
  rw [hexp, div_le_iff₀ (mul_pos hApos hBpos)] at hcomb
  rcases eq_or_lt_of_le hnonneg with hzero | hpos
  · have hceil : (0 : ℝ) ≤ 2 * ((1 - levelWeight crux atomIndex)
        * (5 - ∑ index, levelWeight crux index + levelWeight crux atomIndex)
        / (6 - ∑ index, levelWeight crux index)) :=
      mul_nonneg (by norm_num) (div_nonneg (mul_nonneg hBpos.le hApos.le) hsix.le)
    linarith
  · rw [← mul_div_assoc, le_div_iff₀ hsix]
    have hstep : dt atomIndex * (dt atomIndex * (6 - ∑ index, levelWeight crux index))
        ≤ dt atomIndex * (2 * ((1 - levelWeight crux atomIndex)
          * (5 - ∑ index, levelWeight crux index + levelWeight crux atomIndex))) := by
      nlinarith [hcomb]
    exact le_of_mul_le_mul_left hstep hpos

end Gtz
