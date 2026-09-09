/-
# The contracted atom row bound at the flipped crux

## What this module does

The block dictionary of a crux says that an active triple `T` dominates the level, which in the
shifted frame is the Loewner statement `G_T ⪰ 1` on the three shifted atoms of `T`
(`Gtz.SixThreeCrux.mem_chartArgmaxFamily_iff_posSemidef_shiftedBlockSum_sub_one`).  Ledger 7z-s
and 7z-w report that every TRACE reading of that statement is two orders away from what the
level ceiling needs, and that its ONE sharp reading is a CONTRACTION at an off-block shifted
atom, `Gtz.chart_diag_le_sum_chart_sq_div`:

    P_dd  ≤  Σ_{c ∈ T} P_cd² / w_c ,      w_c = t_c + v the level weight.

That bound is attained with slack `2.2e-77` at two of the thirteen genuine count-six classes.

This module reads the SAME matrix fact at the flipped crux.  The level flip
`P_E = D_w - N M⁻¹ N` (`Gtz.levelFlipChart`, with `M = P - D_w` the level gap and
`N = diag √(w(1-w))`) is the chart of a crux with the SAME level weights and the COMPLEMENTARY
argmax family (`Gtz.levelFlipCrux`, `Gtz.chartArgmaxFamily_levelFlipCrux`).  So the contracted
bound at the flipped crux and at the triple `Tᶜ` reads

    (P_E)_dd  ≤  Σ_{c ∉ T} (P_E)_cd² / w_c .

The flip dictionary makes `G_T ⪰ 1` and `G^E_{Tᶜ} ⪰ 1` the SAME statement, but the two
contractions probe it at two vector systems that the flip does not match, because the map
between the two charts is an inverse.  So the dual instance is a genuinely new scalar
consequence of the primal matrix fact, and the two together give SIX sharp readings at every
active triple where the primal alone gave three: the primal is sharp at the three atoms off the
block, the dual at the three atoms on it.

## The four layers

1. **The dual bound.**  `Gtz.SixThreeCrux.flipChart_diagonal_le_sum_sq_div_levelWeight` and the
   complement form `Gtz.SixThreeCrux.sum_inBlock_sq_flipChart_le`.  Both are the landed primal
   bound read at `Gtz.levelFlipCrux`, with `Gtz.levelFlipChart_diag_eq` and
   `Gtz.levelFlipChart_sq_of_ne` for the entries.

2. **The level-gap inverse.**  At an atom `d` ON the block the dual bound is, with `X = M⁻¹`,

       1  ≤  (1 - w_d) ( X_dd + Σ_{c ∉ T} (1 - w_c) X_cd² )

   (`Gtz.SixThreeCrux.one_le_one_sub_levelWeight_mul_levelGapInv_row`).  Paired with the free
   upper bound `X_dd ≤ (1 - w_d)⁻¹`, which is the nonnegativity of a projector diagonal, this is
   a TWO-SIDED WINDOW on the diagonal of the inverse level gap
   (`Gtz.SixThreeCrux.levelGapInv_diagonal_window`), at the atoms ON the block.  Its primal twin
   `Gtz.SixThreeCrux.levelGap_diagonal_window` is a two-sided window on the diagonal of the
   level gap itself, at the atoms OFF the block.  The pair pins the gap and its inverse on
   complementary atom sets at every active triple.

3. **The inverse level gap in closed form, with no six-by-six inverse.**  With `V` the scaled
   atom rows (`Vᵀ V = 1`, `P = V Vᵀ`) and the three-by-three

       H = Vᵀ D_{(1-w)/w} V      (`Gtz.dualFrameGram`),
       Θ = V H⁻¹ Vᵀ              (`Gtz.dualFrameResolvent`),

   the identity is `M⁻¹ = D_{1/w} Θ D_{1/w} - D_{1/w}` (`Gtz.levelGap_inv_eq`), that is
   `X_cd = Θ_cd / (w_c w_d) - δ_cd / w_c` (`Gtz.levelGapInv_diag_eq`,
   `Gtz.levelGapInv_apply_of_ne`).  The proof is four lines from `Vᵀ D_{1/w} V = H + 1` and
   `(H + 1) H⁻¹ = 1 + H⁻¹`, with no adjugate, no determinant expansion and no spectral theorem.
   `H` is a unit because `(1 - w_c)/w_c > 0` and `V` has independent columns.  Substituting the
   closed form into layer two gives the dual bound in the PRIMAL frame
   (`Gtz.SixThreeCrux.dualContractedRow_frame_form`),

       w_d / (1 - w_d)  ≤  Θ_dd + Σ_{c ∉ T} (1 - w_c) Θ_cd² / w_c² ,   d ∈ T,

   with one three-by-three inverse and no square root.

4. **The aggregates, and the exact fences.**  `Gtz.sum_levelScalingSq_mul_levelGapInv_diagonal`
   is the identity `Σ_c w_c (1 - w_c) X_cc = W - 3` with `W = Σ_c w_c`, and it is the reason the
   aggregate of the dual half cannot serve the level ceiling: the dual bound pushes `X_dd` UP,
   so it pushes `W` UP.  `Gtz.sum_ratio_mul_dualFrameResolvent_diagonal` is the dual frame
   leverage law `Σ_c ((1 - w_c)/w_c) Θ_cc = 3`, the exact analogue of `Σ_c P_cc = 3`, and
   `Gtz.trace_dualFrameResolvent` says `tr Θ = tr H⁻¹`.  Its docstring records why the
   Cauchy-Schwarz reading of the frame form against that law collapses to `ω ≤ 3`.
   `Gtz.SixThreeCrux.sum_inBlock_flipChart_diagonal_le` is the dual weight cap in summed form,
   `Σ_{c ∈ T} (P_E)_cc ≤ 3 (1 - ω)` for a floor `ω` on the level weights, the mirror of the
   landed `Σ_{c ∈ T} P_cc ≥ 3 ω`.  Both halves of that window are loose by more than `0.89` at
   every one of the 88 stationary data.

## What was measured, and what it decides

At 256 bits over the 88 stationary data of counts five to nine
(`scratchpad/fakecrux/qcrf_score.jl`, `qcrf_forms.jl`, `qcrf_relax.jl`):

* every identity of this module holds, worst residual `2.3e-70`, and the two resolvent trace
  identities hold to `6.9e-77`;
* the dual bound holds at 88 of 88 with least slack `-3.9e-77`, that is EXACTLY ZERO, and it is
  attained at `nc_r5_602`, the count-seven datum at level `-0.011499` that sits closest to the
  crux window, where the primal least slack, normalized by the chart diagonal, is `0.240`.  So
  the dual half is attained where the primal half is far from attained;
* comparing the two normalized least slacks at each datum, the dual half is STRICTLY sharper at
  17 of the 88 data, the primal half at 14, and the two are equal at 57, which is the 56
  self-dual data plus one.  So the flip adds strictly, and it adds exactly where the datum is
  not a fixed point of the flip;
* on the relaxed set where only the 36 primal contracted bounds are imposed at a covering
  six-family with the level weights inside the crux window, a dual bound FAILS at 5860 of the
  6879 primal-feasible points, worst dual slack `-0.994`, and the reverse failure occurs at 4183
  points.  A 256-bit verified point has least primal slack `+3.2e-8` and least dual slack `-1.0`.
  So neither family implies the other;
* REFUTED for the ceiling: at the doubled-atom configuration of
  `Gtz.blockTightness_not_bound_weightTotal` (three orthonormal directions each used twice,
  `w_c = 1/2`, weight total THREE) BOTH families hold WITH EQUALITY at every transversal triple
  and every atom, to `8.6e-78`.  So the pair cannot bound the weight total either, and the fence
  of 7z-u survives the flip.  The structural reason is
  `Gtz.levelFlipChart_eq_one_sub_chart_of_uniform`: at uniform level weights the flip is the
  plain complement `1 - P`, so the dual family is the primal family of the complementary chart.
-/
import Gtz.Wave.BlockTightnessDual
import Gtz.Wave.DualLeverageCount

namespace Gtz

open Matrix

variable (crux : SixThreeCrux)

/-! ## 1. The flipped chart, entry by entry -/

/-- The square of a level scaling entry is `w (1 - w)`. -/
theorem levelScaling_apply_sq (c : Fin 6) :
    Real.sqrt (levelWeight crux c * (1 - levelWeight crux c)) ^ 2
      = levelWeight crux c * (1 - levelWeight crux c) :=
  Real.sq_sqrt (mul_pos (levelWeight_pos crux c)
    (sub_pos.mpr (levelWeight_lt_one crux c))).le

/-- **THE OFF-DIAGONAL ENTRY OF THE FLIPPED CHART.**  `(P_E)_cd = -n_c X_cd n_d` away from the
diagonal, with `n_c = √(w_c (1 - w_c))` and `X = M⁻¹` the inverse level gap. -/
theorem levelFlipChart_of_ne {c d : Fin 6} (hne : c ≠ d) :
    levelFlipChart crux c d
      = -(Real.sqrt (levelWeight crux c * (1 - levelWeight crux c))
          * (levelGap crux)⁻¹ c d
          * Real.sqrt (levelWeight crux d * (1 - levelWeight crux d))) := by
  show (levelFlipGap crux + Matrix.diagonal (levelWeight crux)) c d = _
  rw [Matrix.add_apply, Matrix.diagonal_apply_ne _ hne, add_zero, levelFlipGap, Matrix.neg_apply,
    levelScaling, Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- The square of an off-diagonal entry of the flipped chart, with the square roots cleared. -/
theorem levelFlipChart_sq_of_ne {c d : Fin 6} (hne : c ≠ d) :
    levelFlipChart crux c d ^ 2
      = levelWeight crux c * (1 - levelWeight crux c)
        * (levelWeight crux d * (1 - levelWeight crux d))
        * (levelGap crux)⁻¹ c d ^ 2 := by
  rw [levelFlipChart_of_ne crux hne, neg_sq, mul_pow, mul_pow, levelScaling_apply_sq,
    levelScaling_apply_sq]
  ring

/-- **THE DIAGONAL ENTRY OF THE FLIPPED CHART.**
`(P_E)_dd = w_d - w_d (1 - w_d) X_dd`. -/
theorem levelFlipChart_diag_eq (c : Fin 6) :
    levelFlipChart crux c c
      = levelWeight crux c
        - levelWeight crux c * (1 - levelWeight crux c) * (levelGap crux)⁻¹ c c := by
  have hsq := levelScaling_apply_sq crux c
  have hcollapse : Real.sqrt (levelWeight crux c * (1 - levelWeight crux c))
      * (levelGap crux)⁻¹ c c * Real.sqrt (levelWeight crux c * (1 - levelWeight crux c))
      = levelWeight crux c * (1 - levelWeight crux c) * (levelGap crux)⁻¹ c c := by
    linear_combination ((levelGap crux)⁻¹ c c) * hsq
  show (levelFlipGap crux + Matrix.diagonal (levelWeight crux)) c c = _
  rw [Matrix.add_apply, Matrix.diagonal_apply_eq, levelFlipGap, Matrix.neg_apply, levelScaling,
    Matrix.mul_diagonal, Matrix.diagonal_mul, hcollapse]
  ring

/-- The diagonal of the flipped chart is nonnegative: it is the total of the squares of its own
row, because the flipped chart is a symmetric idempotent. -/
theorem levelFlipChart_diagonal_nonneg (d : Fin 6) : 0 ≤ levelFlipChart crux d d := by
  rw [← sum_sq_projectionRow_eq_diagonal (levelFlipChart_transpose crux)
    (levelFlipChart_mul_self crux) d]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The column law of the flipped chart: the squares of one of its columns total its diagonal
entry. -/
theorem sum_sq_levelFlipChart_eq_diagonal (d : Fin 6) :
    ∑ c : Fin 6, levelFlipChart crux c d ^ 2 = levelFlipChart crux d d := by
  rw [← sum_sq_projectionRow_eq_diagonal (levelFlipChart_transpose crux)
    (levelFlipChart_mul_self crux) d]
  exact Finset.sum_congr rfl fun c _ => by
    rw [projection_apply_comm (levelFlipChart_transpose crux) d c]

/-- The trace of the flipped chart, as a plain sum of diagonal entries. -/
theorem sum_levelFlipChart_diagonal :
    ∑ c : Fin 6, levelFlipChart crux c c = (3 : ℝ) := trace_levelFlipChart crux

/-! ## 2. The dual contracted atom row bound -/

/-- The complement of an active triple is active at the flipped crux. -/
theorem compl_mem_chartArgmaxFamily_levelFlipCrux {triple : Finset (Fin 6)}
    (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design)) :
    tripleᶜ ∈ chartArgmaxFamily (chartPointOfDesign (levelFlipCrux crux).design) := by
  rw [chartArgmaxFamily_levelFlipCrux]
  exact Finset.mem_image_of_mem (·ᶜ) hmem

/-- The level weight of the flipped crux, written at an atom. -/
theorem levelWeight_levelFlipCrux_apply (c : Fin 6) :
    (chartPointOfDesign (levelFlipCrux crux).design).weight c
        + chartObjective (chartPointOfDesign (levelFlipCrux crux).design)
      = levelWeight crux c := congrFun (levelWeight_levelFlipCrux crux) c

/-- **THE DUAL CONTRACTED ATOM ROW BOUND.**  The landed contracted bound
`Gtz.chart_diag_le_sum_chart_sq_div`, read at the flipped crux and at the complement of an
active triple:

    (P_E)_dd  ≤  Σ_{c ∉ T} (P_E)_cd² / w_c .

Every count is covered, not count six alone.  The sum runs over the three atoms OFF the triple,
which is where the primal bound sums over the three atoms ON it, so the dual instance reads the
half of the chart column that the primal instance discards. -/
theorem SixThreeCrux.flipChart_diagonal_le_sum_sq_div_levelWeight (crux : SixThreeCrux)
    {triple : Finset (Fin 6)} (hcard : triple.card = 3)
    (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design)) (atomIndex : Fin 6) :
    levelFlipChart crux atomIndex atomIndex
      ≤ ∑ other ∈ tripleᶜ,
        levelFlipChart crux other atomIndex ^ 2 / levelWeight crux other := by
  classical
  have hfloor : ∀ c : Fin 6, 0 < (levelFlipCrux crux).design.weight c
      + chartObjective (chartPointOfDesign (levelFlipCrux crux).design) := fun c => by
    rw [show (levelFlipCrux crux).design.weight c
        + chartObjective (chartPointOfDesign (levelFlipCrux crux).design)
        = levelWeight crux c from levelWeight_levelFlipCrux_apply crux c]
    exact levelWeight_pos crux c
  have hbase := _root_.Gtz.chart_diag_le_sum_chart_sq_div
    (design := (levelFlipCrux crux).design) (triple := tripleᶜ)
    (card_compl_eq_three hcard) hfloor (compl_mem_chartArgmaxFamily_levelFlipCrux crux hmem)
    atomIndex
  rw [chart_chartPointOfDesign_levelFlipCrux crux] at hbase
  simp only [levelWeight_levelFlipCrux_apply] at hbase
  exact hbase

/-- **THE COMPLEMENT FORM OF THE DUAL BOUND.**  Since `Σ_c (P_E)_cd² = (P_E)_dd` at a projector,
the dual bound moves the on-block part of its own column law to the right:

    Σ_{c ∈ T} (P_E)_cd²  ≤  Σ_{c ∉ T} (P_E)_cd² (1 - w_c) / w_c .

The primal complement form caps the level weights of the atoms ON the triple, this one caps the
level weights of the atoms OFF it, so the pair caps all six. -/
theorem SixThreeCrux.sum_inBlock_sq_flipChart_le (crux : SixThreeCrux)
    {triple : Finset (Fin 6)} (hcard : triple.card = 3)
    (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design)) (atomIndex : Fin 6) :
    ∑ other ∈ triple, levelFlipChart crux other atomIndex ^ 2
      ≤ ∑ other ∈ tripleᶜ, levelFlipChart crux other atomIndex ^ 2
        * (1 - levelWeight crux other) / levelWeight crux other := by
  classical
  have hbound := crux.flipChart_diagonal_le_sum_sq_div_levelWeight hcard hmem atomIndex
  have hsplit := Finset.sum_add_sum_compl triple
    (fun other : Fin 6 => levelFlipChart crux other atomIndex ^ 2)
  rw [sum_sq_levelFlipChart_eq_diagonal crux atomIndex] at hsplit
  have hgap : ∑ other ∈ tripleᶜ,
        levelFlipChart crux other atomIndex ^ 2 / levelWeight crux other
      - ∑ other ∈ tripleᶜ, levelFlipChart crux other atomIndex ^ 2
      = ∑ other ∈ tripleᶜ, levelFlipChart crux other atomIndex ^ 2
        * (1 - levelWeight crux other) / levelWeight crux other := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun other _ => by
      field_simp [(levelWeight_pos crux other).ne']
  rw [← hgap]
  linarith [hbound, hsplit]

/-! ## 3. The level-gap inverse form, and the two-sided window -/

/-- The dual bound, written in the inverse level gap, at an atom ON the active triple.  For
`c ∉ T` and `d ∈ T` the entry `(P_E)_cd` carries no diagonal term, so the whole statement
collapses to a bound on one column of `M⁻¹`:

    1  ≤  (1 - w_d) ( X_dd + Σ_{c ∉ T} (1 - w_c) X_cd² ) . -/
theorem SixThreeCrux.one_le_one_sub_levelWeight_mul_levelGapInv_row (crux : SixThreeCrux)
    {triple : Finset (Fin 6)} (hcard : triple.card = 3)
    (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    {atomIndex : Fin 6} (hin : atomIndex ∈ triple) :
    1 ≤ (1 - levelWeight crux atomIndex)
      * ((levelGap crux)⁻¹ atomIndex atomIndex
        + ∑ other ∈ tripleᶜ,
            (1 - levelWeight crux other) * (levelGap crux)⁻¹ other atomIndex ^ 2) := by
  classical
  have hwd := levelWeight_pos crux atomIndex
  have hbound := crux.flipChart_diagonal_le_sum_sq_div_levelWeight hcard hmem atomIndex
  have hsum : ∑ other ∈ tripleᶜ,
        levelFlipChart crux other atomIndex ^ 2 / levelWeight crux other
      = levelWeight crux atomIndex * (1 - levelWeight crux atomIndex)
        * ∑ other ∈ tripleᶜ,
            (1 - levelWeight crux other) * (levelGap crux)⁻¹ other atomIndex ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun other hother => ?_
    have hne : other ≠ atomIndex := fun heq => (Finset.mem_compl.mp hother) (heq ▸ hin)
    have hwo := (levelWeight_pos crux other).ne'
    rw [levelFlipChart_sq_of_ne crux hne]
    field_simp
  rw [levelFlipChart_diag_eq crux atomIndex, hsum] at hbound
  have hmul : levelWeight crux atomIndex * 1
      ≤ levelWeight crux atomIndex * ((1 - levelWeight crux atomIndex)
        * ((levelGap crux)⁻¹ atomIndex atomIndex
          + ∑ other ∈ tripleᶜ,
              (1 - levelWeight crux other) * (levelGap crux)⁻¹ other atomIndex ^ 2)) := by
    nlinarith [hbound]
  exact le_of_mul_le_mul_left hmul hwd

/-- The free upper half of the window: the diagonal of the flipped chart is nonnegative, so
`X_dd ≤ (1 - w_d)⁻¹` at every atom. -/
theorem SixThreeCrux.levelGapInv_diagonal_le (crux : SixThreeCrux) (atomIndex : Fin 6) :
    (levelGap crux)⁻¹ atomIndex atomIndex ≤ (1 - levelWeight crux atomIndex)⁻¹ := by
  have hwd := levelWeight_pos crux atomIndex
  have hpos : 0 < 1 - levelWeight crux atomIndex :=
    sub_pos.mpr (levelWeight_lt_one crux atomIndex)
  have hnn : 0 ≤ levelWeight crux atomIndex - levelWeight crux atomIndex
      * (1 - levelWeight crux atomIndex) * (levelGap crux)⁻¹ atomIndex atomIndex := by
    rw [← levelFlipChart_diag_eq crux atomIndex]
    exact levelFlipChart_diagonal_nonneg crux atomIndex
  have hmul : levelWeight crux atomIndex * ((levelGap crux)⁻¹ atomIndex atomIndex
      * (1 - levelWeight crux atomIndex)) ≤ levelWeight crux atomIndex * 1 := by
    nlinarith [hnn]
  have hkey := le_of_mul_le_mul_left hmul hwd
  calc (levelGap crux)⁻¹ atomIndex atomIndex
      = (levelGap crux)⁻¹ atomIndex atomIndex * (1 - levelWeight crux atomIndex)
          * (1 - levelWeight crux atomIndex)⁻¹ := by field_simp
    _ ≤ 1 * (1 - levelWeight crux atomIndex)⁻¹ :=
        mul_le_mul_of_nonneg_right hkey (inv_pos.mpr hpos).le
    _ = (1 - levelWeight crux atomIndex)⁻¹ := one_mul _

/-- **THE TWO-SIDED WINDOW ON THE DIAGONAL OF THE INVERSE LEVEL GAP.**  At an active triple and
an atom ON it,

    (1 - w_d)⁻¹ - Σ_{c ∉ T} (1 - w_c) X_cd²  ≤  X_dd  ≤  (1 - w_d)⁻¹ .

The upper half is free, from the nonnegativity of a projector diagonal.  The lower half is the
dual contracted bound, and it is EXACTLY ATTAINED at `nc_r5_602`, the count-seven datum closest
to the crux window, where the primal bound has slack `0.240`. -/
theorem SixThreeCrux.levelGapInv_diagonal_window (crux : SixThreeCrux)
    {triple : Finset (Fin 6)} (hcard : triple.card = 3)
    (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    {atomIndex : Fin 6} (hin : atomIndex ∈ triple) :
    (1 - levelWeight crux atomIndex)⁻¹
        - ∑ other ∈ tripleᶜ,
            (1 - levelWeight crux other) * (levelGap crux)⁻¹ other atomIndex ^ 2
      ≤ (levelGap crux)⁻¹ atomIndex atomIndex
    ∧ (levelGap crux)⁻¹ atomIndex atomIndex ≤ (1 - levelWeight crux atomIndex)⁻¹ := by
  refine ⟨?_, crux.levelGapInv_diagonal_le atomIndex⟩
  have hlow := crux.one_le_one_sub_levelWeight_mul_levelGapInv_row hcard hmem hin
  have hpos : 0 < 1 - levelWeight crux atomIndex :=
    sub_pos.mpr (levelWeight_lt_one crux atomIndex)
  rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ hpos]
  nlinarith [hlow]

/-- **THE PRIMAL TWIN OF THE WINDOW.**  At an active triple and an atom OFF it, the diagonal of
the level gap itself is pinned on both sides:

    -w_d  ≤  M_dd  ≤  -w_d + Σ_{c ∈ T} M_cd² / w_c .

The lower half is free, from the nonnegativity of the chart diagonal.  The upper half is the
landed primal contracted bound, written in the gap.  Together with the previous window the pair
pins the gap at the three atoms off the triple and its inverse at the three atoms on it, so
every atom of the crux carries a two-sided reading at every active triple. -/
theorem SixThreeCrux.levelGap_diagonal_window (crux : SixThreeCrux)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    {triple : Finset (Fin 6)} (hcard : triple.card = 3)
    (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    {atomIndex : Fin 6} (hout : atomIndex ∉ triple) :
    -levelWeight crux atomIndex ≤ levelGap crux atomIndex atomIndex
    ∧ levelGap crux atomIndex atomIndex
        ≤ -levelWeight crux atomIndex
          + ∑ other ∈ triple, levelGap crux other atomIndex ^ 2 / levelWeight crux other := by
  classical
  have hoff : ∀ c ∈ triple, levelGap crux c atomIndex
      = (chartPointOfDesign crux.design).chart c atomIndex := fun c hc => by
    have hne : c ≠ atomIndex := fun heq => hout (heq ▸ hc)
    show ((chartPointOfDesign crux.design).chart
      - Matrix.diagonal (levelWeight crux)) c atomIndex = _
    rw [Matrix.sub_apply, Matrix.diagonal_apply_ne _ hne, sub_zero]
  have hdiag : levelGap crux atomIndex atomIndex
      = (chartPointOfDesign crux.design).chart atomIndex atomIndex
        - levelWeight crux atomIndex := by
    show ((chartPointOfDesign crux.design).chart
      - Matrix.diagonal (levelWeight crux)) atomIndex atomIndex = _
    rw [Matrix.sub_apply, Matrix.diagonal_apply_eq]
  have hnn : 0 ≤ (chartPointOfDesign crux.design).chart atomIndex atomIndex := by
    rw [← sum_sq_projectionRow_eq_diagonal (chartPointOfDesign crux.design).isSymmetric
      (chartPointOfDesign crux.design).isIdempotent atomIndex]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hbase := crux.chart_diag_le_sum_chart_sq_div htight hcard hmem atomIndex
  have hterms : ∀ c ∈ triple, (chartPointOfDesign crux.design).chart c atomIndex ^ 2
      / ((chartPointOfDesign crux.design).weight c
        + chartObjective (chartPointOfDesign crux.design))
      = levelGap crux c atomIndex ^ 2 / levelWeight crux c := fun c hc => by
    rw [hoff c hc]; rfl
  rw [Finset.sum_congr rfl hterms] at hbase
  exact ⟨by rw [hdiag]; linarith, by rw [hdiag]; linarith⟩

/-! ## 4. The inverse level gap in closed form, with no six-by-six inverse -/

/-- The three-by-three DUAL FRAME GRAM `H = Vᵀ D_{(1-w)/w} V` of a crux, with `V` the scaled
atom rows.  Equivalently `H = Σ_c (1 - w_c) ã_c ã_cᵀ` on the shifted atoms, so `H + 1` is the
Gram `Σ_c ã_c ã_cᵀ` of the shifted atoms themselves. -/
noncomputable def dualFrameGram : Matrix (Fin 3) (Fin 3) ℝ :=
  (scaledAtomRows crux.design)ᵀ
    * Matrix.diagonal (fun c => (1 - levelWeight crux c) / levelWeight crux c)
    * scaledAtomRows crux.design

theorem dualFrameGram_transpose : (dualFrameGram crux)ᵀ = dualFrameGram crux := by
  rw [dualFrameGram, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.diagonal_transpose, Matrix.mul_assoc]

/-- The dual frame Gram reads as a positive combination of squares in the frame coordinates. -/
theorem dotProduct_dualFrameGram_mulVec (probe : Fin 3 → ℝ) :
    probe ⬝ᵥ (dualFrameGram crux *ᵥ probe)
      = ∑ c : Fin 6, (1 - levelWeight crux c) / levelWeight crux c
        * (scaledAtomRows crux.design *ᵥ probe) c ^ 2 := by
  rw [dualFrameGram, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    dotProduct_mulVec, Matrix.vecMul_transpose]
  simp only [Matrix.mulVec_diagonal, dotProduct]
  exact Finset.sum_congr rfl fun c _ => by ring

/-- **THE DUAL FRAME GRAM IS A UNIT.**  The coefficients `(1 - w_c)/w_c` are positive and the
scaled frame has independent columns, so the form vanishes only at zero.  No spectral theorem. -/
theorem isUnit_det_dualFrameGram : IsUnit (dualFrameGram crux).det := by
  refine (Matrix.isUnit_iff_isUnit_det _).mp
    ((Matrix.mulVec_injective_iff_isUnit (A := dualFrameGram crux)).mp fun x y hxy => ?_)
  have hzero : dualFrameGram crux *ᵥ (x - y) = 0 := by
    rw [Matrix.mulVec_sub, hxy, sub_self]
  have hform : (x - y) ⬝ᵥ (dualFrameGram crux *ᵥ (x - y)) = 0 := by
    rw [hzero, dotProduct_zero]
  rw [dotProduct_dualFrameGram_mulVec] at hform
  have hterms := (Finset.sum_eq_zero_iff_of_nonneg fun c _ =>
    mul_nonneg (div_nonneg (sub_pos.mpr (levelWeight_lt_one crux c)).le
      (levelWeight_pos crux c).le) (sq_nonneg _)).mp hform
  have hframe : scaledAtomRows crux.design *ᵥ (x - y) = 0 := by
    funext c
    have hc := hterms c (Finset.mem_univ c)
    have hcoef : (1 - levelWeight crux c) / levelWeight crux c ≠ 0 :=
      (div_pos (sub_pos.mpr (levelWeight_lt_one crux c)) (levelWeight_pos crux c)).ne'
    rcases mul_eq_zero.mp hc with h | h
    · exact absurd h hcoef
    · exact pow_eq_zero_iff two_ne_zero |>.mp h
  have hxy0 : x - y = 0 := by
    have hone := congrArg (fun mat : Matrix (Fin 3) (Fin 3) ℝ => mat *ᵥ (x - y))
      (transpose_mul_scaledAtomRows crux.design)
    simpa only [← Matrix.mulVec_mulVec, hframe, Matrix.mulVec_zero, Matrix.one_mulVec]
      using hone.symm
  exact sub_eq_zero.mp hxy0

/-- The scaled frame read against the reciprocal level weights is the dual frame Gram plus one:
`Vᵀ D_{1/w} V = H + 1`, because `(1 - w)/w + 1 = 1/w`. -/
theorem transpose_mul_diagonal_inv_mul_scaledAtomRows :
    (scaledAtomRows crux.design)ᵀ
        * Matrix.diagonal (fun c => (levelWeight crux c)⁻¹) * scaledAtomRows crux.design
      = dualFrameGram crux + 1 := by
  have hdiag : Matrix.diagonal (fun c => (levelWeight crux c)⁻¹)
      = Matrix.diagonal (fun c => (1 - levelWeight crux c) / levelWeight crux c)
        + (1 : Matrix (Fin 6) (Fin 6) ℝ) := by
    rw [← Matrix.diagonal_one, Matrix.diagonal_add]
    congr 1
    funext c
    have := (levelWeight_pos crux c).ne'
    field_simp
    ring
  rw [hdiag, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, dualFrameGram,
    transpose_mul_scaledAtomRows]

/-- The DUAL FRAME RESOLVENT `Θ = V H⁻¹ Vᵀ`, a six-by-six matrix built from one three-by-three
inverse. -/
noncomputable def dualFrameResolvent : Matrix (Fin 6) (Fin 6) ℝ :=
  scaledAtomRows crux.design * (dualFrameGram crux)⁻¹ * (scaledAtomRows crux.design)ᵀ

theorem dualFrameResolvent_transpose :
    (dualFrameResolvent crux)ᵀ = dualFrameResolvent crux := by
  rw [dualFrameResolvent, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_nonsing_inv, dualFrameGram_transpose, Matrix.mul_assoc]

/-- The level gap in the scaled frame: `M = V Vᵀ - D_w`. -/
theorem levelGap_eq_scaledAtomRows :
    levelGap crux = scaledAtomRows crux.design * (scaledAtomRows crux.design)ᵀ
      - Matrix.diagonal (levelWeight crux) := rfl

/-- **THE INVERSE LEVEL GAP IN CLOSED FORM.**  With `D = D_{1/w}` the reciprocal level weights,
`H` the dual frame Gram and `Θ = V H⁻¹ Vᵀ`,

    M⁻¹ = D Θ D - D .

The whole proof is `Vᵀ D V = H + 1` followed by `(H + 1) H⁻¹ = 1 + H⁻¹`: no adjugate, no
determinant expansion, no spectral theorem, and the only inverse is of a three-by-three matrix. -/
theorem levelGap_inv_eq :
    (levelGap crux)⁻¹
      = Matrix.diagonal (fun c => (levelWeight crux c)⁻¹) * dualFrameResolvent crux
          * Matrix.diagonal (fun c => (levelWeight crux c)⁻¹)
        - Matrix.diagonal (fun c => (levelWeight crux c)⁻¹) := by
  classical
  set V := scaledAtomRows crux.design with hV
  set D := Matrix.diagonal (fun c => (levelWeight crux c)⁻¹) with hD
  set H := dualFrameGram crux with hH
  have hdet : IsUnit H.det := isUnit_det_dualFrameGram crux
  have hDw : Matrix.diagonal (levelWeight crux) * D = 1 := by
    rw [hD, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext c
    exact mul_inv_cancel₀ (levelWeight_pos crux c).ne'
  have hMD : levelGap crux * D = V * Vᵀ * D - 1 := by
    rw [levelGap_eq_scaledAtomRows, ← hV, Matrix.sub_mul, hDw]
  have hVD : Vᵀ * D * V = H + 1 := transpose_mul_diagonal_inv_mul_scaledAtomRows crux
  have hHi : (H + 1) * H⁻¹ = 1 + H⁻¹ := by
    rw [Matrix.add_mul, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
  have hcore : V * Vᵀ * D * (V * H⁻¹ * Vᵀ) = V * Vᵀ + V * H⁻¹ * Vᵀ := by
    have hassoc : V * Vᵀ * D * (V * H⁻¹ * Vᵀ) = V * (Vᵀ * D * V * H⁻¹) * Vᵀ := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, hVD, Matrix.add_mul, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_add,
      Matrix.mul_one, Matrix.one_mul, Matrix.add_mul]
  have hright : levelGap crux * (D * dualFrameResolvent crux * D - D) = 1 := by
    have hexp : levelGap crux * (D * dualFrameResolvent crux * D) = V * Vᵀ * D := by
      have hres : D * dualFrameResolvent crux * D = D * (V * H⁻¹ * Vᵀ) * D := by
        rw [dualFrameResolvent, ← hV, ← hH]
      have hsplit : levelGap crux * (D * (V * H⁻¹ * Vᵀ) * D)
          = levelGap crux * D * (V * H⁻¹ * Vᵀ) * D := by simp only [Matrix.mul_assoc]
      have hfold : V * Vᵀ * D * (V * H⁻¹ * Vᵀ) * D - 1 * (V * H⁻¹ * Vᵀ) * D
          = V * Vᵀ * D := by
        rw [hcore, Matrix.one_mul, Matrix.add_mul]
        abel
      rw [hres, hsplit, hMD, Matrix.sub_mul, Matrix.sub_mul, hfold]
    rw [Matrix.mul_sub, hexp, hMD]
    abel
  exact Matrix.inv_eq_right_inv hright

/-- **THE DIAGONAL OF THE INVERSE LEVEL GAP.**  `X_cc = Θ_cc / w_c² - 1 / w_c`. -/
theorem levelGapInv_diag_eq (c : Fin 6) :
    (levelGap crux)⁻¹ c c
      = dualFrameResolvent crux c c / (levelWeight crux c * levelWeight crux c)
        - (levelWeight crux c)⁻¹ := by
  have hw := (levelWeight_pos crux c).ne'
  rw [levelGap_inv_eq, Matrix.sub_apply, Matrix.diagonal_apply_eq, Matrix.mul_diagonal,
    Matrix.diagonal_mul]
  field_simp

/-- **THE OFF-DIAGONAL ENTRIES OF THE INVERSE LEVEL GAP.**  `X_cd = Θ_cd / (w_c w_d)`. -/
theorem levelGapInv_apply_of_ne {c d : Fin 6} (hne : c ≠ d) :
    (levelGap crux)⁻¹ c d
      = dualFrameResolvent crux c d / (levelWeight crux c * levelWeight crux d) := by
  have hwc := (levelWeight_pos crux c).ne'
  have hwd := (levelWeight_pos crux d).ne'
  rw [levelGap_inv_eq, Matrix.sub_apply, Matrix.diagonal_apply_ne _ hne, Matrix.mul_diagonal,
    Matrix.diagonal_mul]
  field_simp
  ring

/-! ## 5. The dual bound in the primal frame -/

/-- **THE FRAME FORM OF THE DUAL CONTRACTED BOUND.**  Substituting the closed form of the
inverse level gap into the dual bound removes the six-by-six inverse: at an active triple `T`
and an atom `d` ON it,

    w_d / (1 - w_d)  ≤  Θ_dd + Σ_{c ∉ T} (1 - w_c) Θ_cd² / w_c² ,

with `Θ = V H⁻¹ Vᵀ` and `H = Vᵀ D_{(1-w)/w} V`.  One three-by-three inverse, no square root, no
determinant expansion.  Measured over the 88 stationary data at 256 bits, the least slack is
`-4.3e-78`, that is exactly zero, with zero violations. -/
theorem SixThreeCrux.dualContractedRow_frame_form (crux : SixThreeCrux)
    {triple : Finset (Fin 6)} (hcard : triple.card = 3)
    (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    {atomIndex : Fin 6} (hin : atomIndex ∈ triple) :
    levelWeight crux atomIndex / (1 - levelWeight crux atomIndex)
      ≤ dualFrameResolvent crux atomIndex atomIndex
        + ∑ other ∈ tripleᶜ, (1 - levelWeight crux other) / levelWeight crux other ^ 2
          * dualFrameResolvent crux other atomIndex ^ 2 := by
  classical
  have hwd := levelWeight_pos crux atomIndex
  have hone : 0 < 1 - levelWeight crux atomIndex :=
    sub_pos.mpr (levelWeight_lt_one crux atomIndex)
  have hlow := crux.one_le_one_sub_levelWeight_mul_levelGapInv_row hcard hmem hin
  have hS : ∑ other ∈ tripleᶜ,
        (1 - levelWeight crux other) * (levelGap crux)⁻¹ other atomIndex ^ 2
      = (∑ other ∈ tripleᶜ, (1 - levelWeight crux other) / levelWeight crux other ^ 2
          * dualFrameResolvent crux other atomIndex ^ 2)
        / (levelWeight crux atomIndex * levelWeight crux atomIndex) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun other hother => ?_
    have hne : other ≠ atomIndex := fun heq => (Finset.mem_compl.mp hother) (heq ▸ hin)
    have hwo := (levelWeight_pos crux other).ne'
    rw [levelGapInv_apply_of_ne crux hne]
    field_simp
  rw [hS, levelGapInv_diag_eq crux atomIndex] at hlow
  have hw2 : (0 : ℝ) < levelWeight crux atomIndex * levelWeight crux atomIndex := mul_pos hwd hwd
  have hclean : levelWeight crux atomIndex * levelWeight crux atomIndex
      * ((1 - levelWeight crux atomIndex)
        * (dualFrameResolvent crux atomIndex atomIndex
            / (levelWeight crux atomIndex * levelWeight crux atomIndex)
          - (levelWeight crux atomIndex)⁻¹
          + (∑ other ∈ tripleᶜ, (1 - levelWeight crux other) / levelWeight crux other ^ 2
              * dualFrameResolvent crux other atomIndex ^ 2)
            / (levelWeight crux atomIndex * levelWeight crux atomIndex)))
      = (1 - levelWeight crux atomIndex)
        * (dualFrameResolvent crux atomIndex atomIndex - levelWeight crux atomIndex
          + ∑ other ∈ tripleᶜ, (1 - levelWeight crux other) / levelWeight crux other ^ 2
              * dualFrameResolvent crux other atomIndex ^ 2) := by
    field_simp
  have hmul := mul_le_mul_of_nonneg_left hlow hw2.le
  rw [mul_one, hclean] at hmul
  rw [div_le_iff₀ hone]
  nlinarith [hmul]

/-! ## 6. The aggregates, and the fences -/

/-- **THE WEIGHTED TRACE OF THE INVERSE LEVEL GAP.**  `Σ_c w_c (1 - w_c) X_cc = W - 3` with
`W = Σ_c w_c`, from the trace of the flipped chart alone.

This identity is the exact obstruction to using the dual half for the level ceiling.  A ceiling
proof needs an UPPER bound on `W`, so it needs UPPER bounds on the diagonal of `X`.  The dual
contracted bound gives LOWER bounds on that diagonal, and the only upper bound available is the
free `X_dd ≤ (1 - w_d)⁻¹`, whose weighted total is `W`, that is `-3 ≤ 0`. -/
theorem sum_levelScalingSq_mul_levelGapInv_diagonal :
    ∑ c : Fin 6, levelWeight crux c * (1 - levelWeight crux c) * (levelGap crux)⁻¹ c c
      = (∑ c : Fin 6, levelWeight crux c) - 3 := by
  have htrace := sum_levelFlipChart_diagonal crux
  rw [Finset.sum_congr rfl fun c (_ : c ∈ (Finset.univ : Finset (Fin 6))) =>
    levelFlipChart_diag_eq crux c, Finset.sum_sub_distrib] at htrace
  linarith

/-- Moving the frame across a trace: `tr(D V K Vᵀ) = tr(Vᵀ D V K)`. -/
private theorem trace_diagonal_mul_frame_conj (weightRow : Fin 6 → ℝ)
    (core : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix.trace (Matrix.diagonal weightRow
        * (scaledAtomRows crux.design * core * (scaledAtomRows crux.design)ᵀ))
      = Matrix.trace ((scaledAtomRows crux.design)ᵀ * Matrix.diagonal weightRow
          * scaledAtomRows crux.design * core) := by
  rw [show Matrix.diagonal weightRow
        * (scaledAtomRows crux.design * core * (scaledAtomRows crux.design)ᵀ)
      = (Matrix.diagonal weightRow * scaledAtomRows crux.design * core)
        * (scaledAtomRows crux.design)ᵀ from by simp only [Matrix.mul_assoc]]
  rw [Matrix.trace_mul_comm]
  simp only [← Matrix.mul_assoc]

/-- **THE TRACE OF THE DUAL FRAME RESOLVENT** is the trace of the inverse dual frame Gram,
because the scaled frame has orthonormal columns. -/
theorem trace_dualFrameResolvent :
    Matrix.trace (dualFrameResolvent crux) = Matrix.trace (dualFrameGram crux)⁻¹ := by
  rw [dualFrameResolvent, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc,
    transpose_mul_scaledAtomRows, Matrix.mul_one]

/-- **THE DUAL FRAME LEVERAGE LAW.**  `Σ_c ((1 - w_c)/w_c) Θ_cc = 3`, the exact analogue of
`Σ_c P_cc = 3` for the dual frame resolvent.

REFUTED as a route to the level ceiling.  The Cauchy-Schwarz bound `Θ_cd² ≤ Θ_cc Θ_dd` turns
the frame form of the dual contracted bound into `w_d/(1 - w_d) ≤ Θ_dd (1 + Σ_{c ∉ T}
((1-w_c)/w_c²) Θ_cc)`, and this law caps that sum by `3/ω` for a weight floor `ω`.  Summing the
resulting lower bounds on `Θ_dd` against the law itself gives `6 ω/(ω + 3) ≤ 3`, that is
`ω ≤ 3`, which is vacuous. -/
theorem sum_ratio_mul_dualFrameResolvent_diagonal :
    ∑ c : Fin 6, (1 - levelWeight crux c) / levelWeight crux c * dualFrameResolvent crux c c
      = 3 := by
  have hsum : ∑ c : Fin 6, (1 - levelWeight crux c) / levelWeight crux c
        * dualFrameResolvent crux c c
      = Matrix.trace (Matrix.diagonal (fun c => (1 - levelWeight crux c) / levelWeight crux c)
        * dualFrameResolvent crux) := by
    rw [Matrix.trace]
    exact (Finset.sum_congr rfl fun c _ => by
      rw [Matrix.diag_apply, Matrix.diagonal_mul]).symm
  rw [hsum, dualFrameResolvent, trace_diagonal_mul_frame_conj crux _ (dualFrameGram crux)⁻¹,
    show (scaledAtomRows crux.design)ᵀ
        * Matrix.diagonal (fun c => (1 - levelWeight crux c) / levelWeight crux c)
        * scaledAtomRows crux.design = dualFrameGram crux from rfl,
    Matrix.mul_nonsing_inv _ (isUnit_det_dualFrameGram crux), Matrix.trace_one]
  norm_num

/-- A scalar multiple of the identity commutes past a product on both sides. -/
private theorem smul_one_mul_mul_smul_one (scale : ℝ) (mat : Matrix (Fin 6) (Fin 6) ℝ) :
    (scale • (1 : Matrix (Fin 6) (Fin 6) ℝ)) * mat * (scale • (1 : Matrix (Fin 6) (Fin 6) ℝ))
      = (scale * scale) • mat := by
  rw [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]

/-- A projector minus a multiple of the identity, times a combination of the same two. -/
private theorem shifted_projector_mul_combo {mat : Matrix (Fin 6) (Fin 6) ℝ}
    (hidem : mat * mat = mat) (shift coefP coefOne : ℝ) :
    (mat - shift • (1 : Matrix (Fin 6) (Fin 6) ℝ))
        * (coefP • mat + coefOne • (1 : Matrix (Fin 6) (Fin 6) ℝ))
      = (coefP + coefOne - shift * coefP) • mat
        - (shift * coefOne) • (1 : Matrix (Fin 6) (Fin 6) ℝ) := by
  simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul, hidem,
    Matrix.mul_one, Matrix.one_mul]
  module

/-- **THE FLIP AT UNIFORM LEVEL WEIGHTS IS THE PLAIN COMPLEMENT.**  If every level weight equals
one value `ω`, then `M⁻¹ = (ω(1-ω))⁻¹ P - ω⁻¹`, the scaling cancels the whole denominator, and
`P_E = 1 - P`.

This is the structural reason the flip cannot reach the level ceiling.  At the doubled-atom
configuration of `Gtz.blockTightness_not_bound_weightTotal` the level weights are uniform at one
half and the weight total is three, so the dual family of contracted bounds is the primal family
of the complementary chart, and both hold WITH EQUALITY at every transversal triple and every
atom (measured to `8.6e-78`). -/
theorem levelFlipChart_eq_one_sub_chart_of_uniform {value : ℝ}
    (huniform : ∀ c : Fin 6, levelWeight crux c = value) :
    levelFlipChart crux = 1 - (chartPointOfDesign crux.design).chart := by
  classical
  have hvpos : 0 < value := by rw [← huniform 0]; exact levelWeight_pos crux 0
  have hvlt : value < 1 := by rw [← huniform 0]; exact levelWeight_lt_one crux 0
  have hone : 0 < 1 - value := sub_pos.mpr hvlt
  set P := (chartPointOfDesign crux.design).chart with hP
  have hidem : P * P = P := (chartPointOfDesign crux.design).isIdempotent
  have hdiagonal : Matrix.diagonal (levelWeight crux)
      = value • (1 : Matrix (Fin 6) (Fin 6) ℝ) := by
    ext i j
    rcases eq_or_ne i j with rfl | hne
    · simp [huniform]
    · simp [Matrix.diagonal_apply_ne _ hne, Matrix.one_apply_ne hne]
  have hM : levelGap crux = P - value • (1 : Matrix (Fin 6) (Fin 6) ℝ) := by
    rw [levelGap, ← hP, hdiagonal]
  have hcoefP : (value * (1 - value))⁻¹ + -value⁻¹ - value * (value * (1 - value))⁻¹ = 0 := by
    field_simp
    ring
  have hcoefOne : -(value * -value⁻¹) = 1 := by field_simp
  have hprod : levelGap crux
      * ((value * (1 - value))⁻¹ • P + (-value⁻¹) • (1 : Matrix (Fin 6) (Fin 6) ℝ)) = 1 := by
    rw [hM, shifted_projector_mul_combo hidem, hcoefP, zero_smul, zero_sub, ← neg_smul, hcoefOne,
      one_smul]
  have hinv : (levelGap crux)⁻¹
      = (value * (1 - value))⁻¹ • P + (-value⁻¹) • (1 : Matrix (Fin 6) (Fin 6) ℝ) :=
    Matrix.inv_eq_right_inv hprod
  have hscaling : levelScaling crux
      = Real.sqrt (value * (1 - value)) • (1 : Matrix (Fin 6) (Fin 6) ℝ) := by
    rw [levelScaling]
    ext i j
    rcases eq_or_ne i j with rfl | hne
    · simp [huniform]
    · simp [Matrix.diagonal_apply_ne _ hne, Matrix.one_apply_ne hne]
  have hsq : Real.sqrt (value * (1 - value)) * Real.sqrt (value * (1 - value))
      = value * (1 - value) := Real.mul_self_sqrt (mul_pos hvpos hone).le
  have hkeyP : value * (1 - value) * (value * (1 - value))⁻¹ = 1 :=
    mul_inv_cancel₀ (mul_pos hvpos hone).ne'
  have hkeyOne : value * (1 - value) * -value⁻¹ = -(1 - value) := by field_simp
  have hgapE : levelFlipGap crux = -P + (1 - value) • (1 : Matrix (Fin 6) (Fin 6) ℝ) := by
    rw [levelFlipGap, hinv, hscaling, smul_one_mul_mul_smul_one, hsq, smul_add, smul_smul,
      smul_smul, hkeyP, hkeyOne, one_smul, neg_add, ← neg_smul, neg_neg]
  rw [levelFlipChart, hgapE, hdiagonal, add_assoc, ← add_smul]
  have hsum : (1 - value) + value = (1 : ℝ) := by ring
  rw [hsum, one_smul]
  abel

/-- **THE DUAL WEIGHT CAP AT AN ATOM.**  If every level weight off an active triple is at least
`ω`, then `ω (P_E)_dd ≤ Σ_{c ∉ T} (P_E)_cd²` at every atom `d`.  This is the mirror of the landed
`Gtz.SixThreeCrux.levelWeightFloor_mul_chartDiagonal_le`, at the complementary atoms. -/
theorem SixThreeCrux.levelWeightFloor_mul_flipChart_diagonal_le (crux : SixThreeCrux)
    {triple : Finset (Fin 6)} (hcard : triple.card = 3)
    (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    {floor : ℝ} (hfloorPos : 0 < floor)
    (hfloorLe : ∀ other ∈ tripleᶜ, floor ≤ levelWeight crux other) (atomIndex : Fin 6) :
    floor * levelFlipChart crux atomIndex atomIndex
      ≤ ∑ other ∈ tripleᶜ, levelFlipChart crux other atomIndex ^ 2 := by
  classical
  have hbase := crux.flipChart_diagonal_le_sum_sq_div_levelWeight hcard hmem atomIndex
  have hbound : ∑ other ∈ tripleᶜ,
        levelFlipChart crux other atomIndex ^ 2 / levelWeight crux other
      ≤ (∑ other ∈ tripleᶜ, levelFlipChart crux other atomIndex ^ 2) / floor := by
    rw [Finset.sum_div]
    exact Finset.sum_le_sum fun other hother =>
      div_le_div_of_nonneg_left (sq_nonneg _) hfloorPos (hfloorLe other hother)
  have hle : levelFlipChart crux atomIndex atomIndex
      ≤ (∑ other ∈ tripleᶜ, levelFlipChart crux other atomIndex ^ 2) / floor :=
    le_trans hbase hbound
  rw [le_div_iff₀ hfloorPos] at hle
  linarith

/-- **THE TWO-SIDED LEVERAGE WINDOW AT AN ACTIVE TRIPLE.**  Summing the dual weight cap over the
six atoms and closing the column sums gives `3 ω ≤ Σ_{c ∉ T} (P_E)_cc`, and the flipped chart has
trace three, so

    Σ_{c ∈ T} (P_E)_cc  ≤  3 (1 - ω) .

Paired with the landed `3 ω ≤ Σ_{c ∈ T} P_cc` this is a two-sided window on ONE active triple,
read at the chart and at its flip.  REFUTED as a route to the level ceiling: over the 88
stationary data the two halves are loose by `0.894` and `0.927`. -/
theorem SixThreeCrux.sum_inBlock_flipChart_diagonal_le (crux : SixThreeCrux)
    {triple : Finset (Fin 6)} (hcard : triple.card = 3)
    (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    {floor : ℝ} (hfloorPos : 0 < floor)
    (hfloorLe : ∀ other ∈ tripleᶜ, floor ≤ levelWeight crux other) :
    ∑ other ∈ triple, levelFlipChart crux other other ≤ 3 * (1 - floor) := by
  classical
  have hsum := Finset.sum_le_sum fun atomIndex (_ : atomIndex ∈ (Finset.univ : Finset (Fin 6))) =>
    crux.levelWeightFloor_mul_flipChart_diagonal_le hcard hmem hfloorPos hfloorLe atomIndex
  have htrace := sum_levelFlipChart_diagonal crux
  have hleft : ∑ atomIndex : Fin 6, floor * levelFlipChart crux atomIndex atomIndex
      = 3 * floor := by
    rw [← Finset.mul_sum, htrace]; ring
  have hright : ∑ atomIndex : Fin 6, ∑ other ∈ tripleᶜ,
        levelFlipChart crux other atomIndex ^ 2
      = ∑ other ∈ tripleᶜ, levelFlipChart crux other other := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun other _ => ?_
    rw [← sum_sq_levelFlipChart_eq_diagonal crux other]
    exact Finset.sum_congr rfl fun c _ => by
      rw [projection_apply_comm (levelFlipChart_transpose crux) other c]
  rw [hleft, hright] at hsum
  have hsplit := Finset.sum_add_sum_compl triple
    (fun other : Fin 6 => levelFlipChart crux other other)
  rw [htrace] at hsplit
  linarith

/-! ## 7. The pair -/

/-- **THE CONTRACTED ROW PAIR.**  At every active triple of a crux and every atom, the chart and
its flip both carry a contracted row bound:

    P_dd  ≤  Σ_{c ∈ T} P_cd² / w_c        and       (P_E)_dd  ≤  Σ_{c ∉ T} (P_E)_cd² / w_c .

The first is sharp at the three atoms OFF the triple and automatic at the three atoms ON it, the
second the other way round, so the pair gives SIX sharp readings of one matrix fact where the
primal alone gave three.  Measured at 256 bits over the 88 stationary data, both hold at 88 of 88
with least slack exactly zero.  Comparing the two normalized least slacks, the dual half is
strictly sharper at 17 of the 88 data, the primal half at 14, and the two agree at 57, which is
the self-dual population.  On the relaxed set where only the primal family is imposed, the dual
half fails at 5860 of 6879 primal-feasible points, so neither family implies the other. -/
theorem SixThreeCrux.contractedRowPair (crux : SixThreeCrux)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    {triple : Finset (Fin 6)} (hcard : triple.card = 3)
    (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design)) (atomIndex : Fin 6) :
    (chartPointOfDesign crux.design).chart atomIndex atomIndex
        ≤ ∑ other ∈ triple,
          (chartPointOfDesign crux.design).chart other atomIndex ^ 2 / levelWeight crux other
    ∧ levelFlipChart crux atomIndex atomIndex
        ≤ ∑ other ∈ tripleᶜ,
          levelFlipChart crux other atomIndex ^ 2 / levelWeight crux other :=
  ⟨crux.chart_diag_le_sum_chart_sq_div htight hcard hmem atomIndex,
    crux.flipChart_diagonal_le_sum_sq_div_levelWeight hcard hmem atomIndex⟩

end Gtz

