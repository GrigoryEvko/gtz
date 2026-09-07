/-
# Share-flat directions at a crux: the two kills of the `alpha = 0` ray

A weight direction `dt` is SHARE-FLAT at a crux when `sum_c dt_c rho_{T,c} = 0` at every active
triple `T`, with `rho_{T,c} = (P y_T)_c^2 / w_c` the share of atom `c` in the tight vector of
`T` and `w = t + v`. In the affine picture of `Gtz/Wave/AffineDescent.lean` this is the flat pair
`(h, dt)` with `h = dt / (2w)`, whose atom scale `alpha = 2h - dt/w` vanishes: along its ray the
atoms keep their scale, the frame weights move by `step * dt`, the chart moves by the closed form,
the chart weights move LINEARLY (`t + step dt`), the deficit is `-step * sum dt`, and every active
block stays at or below the level.

Two kills follow.

* `sum dt ≠ 0`: one sign of the step gives a first-order deficit, the lift lands below the level,
  against the global minimality of the crux. Any active count.
* `sum dt = 0` at a crux with SIX active triples, and a nonzero motion `P ((dt/w) ⊙ P y_T)` at some
  active `T`: the objective along the ray is exactly the level, so every point of the ray is a
  crux; the block `T` is strictly below the level there (equality in the termwise bound of the
  block form forces the probe `W'^{-1} B a`, which forces zero motion), so the new crux has at
  most five active triples, against the count floor `six_le_card_chartArgmaxFamily`.

What stays open is the case of zero motion at every active triple, which the general flat-weight
module handles for pure weight directions by a chain of cruxes, and whose share-flat analogue
needs the tight vectors to span or the atom dyads to be independent.
-/
import Gtz.Wave.AffineDescent
import Gtz.Wave.FlatWeightExclusionGeneral

namespace Gtz

open Matrix Filter Topology

variable {size rank : ℕ}

/-! ## The strict block bound -/

/-- **Strict version of the block bound.**  When the probe differs from `W'⁻¹ B a` at some index,
the termwise bound `2 u y ≤ w' u² + y²/w'` is strict there. -/
theorem dotProduct_blockForm_lt (G : Matrix (Fin rank) (Fin rank) ℝ) (hunit : IsUnit G.det)
    (B : Matrix (Fin rank) (Fin rank) ℝ) (wt : Fin rank → ℝ) (hwt : ∀ index, 0 < wt index)
    (a u : Fin rank → ℝ) (hsolve : Bᵀ *ᵥ u = G *ᵥ a)
    (hstrict : ∃ index, wt index * u index ≠ (B *ᵥ a) index) :
    u ⬝ᵥ ((B * G⁻¹ * Bᵀ - Matrix.diagonal wt) *ᵥ u)
      < ∑ index, (B *ᵥ a) index ^ 2 / wt index - a ⬝ᵥ (G *ᵥ a) := by
  have hfirst : u ⬝ᵥ ((B * G⁻¹ * Bᵀ) *ᵥ u) = a ⬝ᵥ (G *ᵥ a) := by
    have hpull : (B * G⁻¹ * Bᵀ) *ᵥ u = B *ᵥ (G⁻¹ *ᵥ (Bᵀ *ᵥ u)) := by
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hpull, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsolve,
      Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul G hunit, Matrix.one_mulVec, dotProduct_comm]
  have hdiag : u ⬝ᵥ (Matrix.diagonal wt *ᵥ u) = ∑ index, wt index * u index ^ 2 := by
    simp only [dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun index _ => by ring
  have hpair : a ⬝ᵥ (G *ᵥ a) = ∑ index, u index * (B *ᵥ a) index := by
    rw [dotProduct_comm, ← hsolve, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
    rfl
  have hgap : ∀ index, wt index * u index ^ 2 + (B *ᵥ a) index ^ 2 / wt index
      - 2 * (u index * (B *ᵥ a) index)
      = (wt index * u index - (B *ᵥ a) index) ^ 2 / wt index := by
    intro index
    have hpos := hwt index
    field_simp
    try ring
  have hterm : ∀ index, 2 * (u index * (B *ᵥ a) index)
      ≤ wt index * u index ^ 2 + (B *ᵥ a) index ^ 2 / wt index := by
    intro index
    have hsq : 0 ≤ (wt index * u index - (B *ᵥ a) index) ^ 2 / wt index :=
      div_nonneg (sq_nonneg _) (hwt index).le
    linarith [hgap index]
  obtain ⟨index₀, hindex₀⟩ := hstrict
  have hstrictTerm : 2 * (u index₀ * (B *ᵥ a) index₀)
      < wt index₀ * u index₀ ^ 2 + (B *ᵥ a) index₀ ^ 2 / wt index₀ := by
    have hsq : 0 < (wt index₀ * u index₀ - (B *ᵥ a) index₀) ^ 2 / wt index₀ :=
      div_pos (by positivity) (hwt index₀)
    linarith [hgap index₀]
  have hsum : 2 * (a ⬝ᵥ (G *ᵥ a))
      < ∑ index, wt index * u index ^ 2 + ∑ index, (B *ᵥ a) index ^ 2 / wt index := by
    rw [hpair, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_lt_sum (fun index _ => hterm index) ⟨index₀, Finset.mem_univ _, hstrictTerm⟩
  rw [Matrix.sub_mulVec, dotProduct_sub, hfirst, hdiag]
  linarith

/-! ## The probe of the block, in the frame -/

/-- `Bᵀ (B a / w')` is the frame transpose of the block-supported vector `p (V a) / w`. -/
theorem transpose_mulVec_div_levelWeight (design : WeightedDesign size rank) (h dt : Fin size → ℝ)
    (v step : ℝ) {selected : Finset (Fin size)} (hcard : selected.card = rank)
    (hw : ∀ atomIndex, design.weight atomIndex + v ≠ 0)
    (hscale : ∀ atomIndex, 0 < affineFrameScale h step atomIndex)
    (hatom : ∀ atomIndex, affineAtomScale h dt (fun c => design.weight c + v) step atomIndex ≠ 0)
    (a : Fin rank → ℝ) :
    ((affineRoot h step * scaledAtomRows design).submatrix (selected.orderEmbOfFin hcard) id)ᵀ
        *ᵥ (fun index =>
          ((affineRoot h step * scaledAtomRows design).submatrix (selected.orderEmbOfFin hcard) id
              *ᵥ a) index
            / affineLevelWeight h dt (fun c => design.weight c + v) step
              (selected.orderEmbOfFin hcard index))
      = (scaledAtomRows design)ᵀ *ᵥ (fun atomIndex => if atomIndex ∈ selected then
          affineAtomScale h dt (fun c => design.weight c + v) step atomIndex
            * (scaledAtomRows design *ᵥ a) atomIndex / (design.weight atomIndex + v) else 0) := by
  set pick := selected.orderEmbOfFin hcard with hpick
  rw [Matrix.mulVec_transpose, Matrix.mulVec_transpose]
  ext coord
  simp only [Matrix.vecMul, dotProduct]
  have hentry : ∀ index, ((affineRoot h step * scaledAtomRows design).submatrix pick id) index coord
      = Real.sqrt (affineFrameScale h step (pick index)) * scaledAtomRows design (pick index) coord := by
    intro index
    rw [affineRoot_mul_frame_submatrix, Matrix.diagonal_mul]
    rfl
  have hterm : ∀ index,
      ((affineRoot h step * scaledAtomRows design).submatrix pick id *ᵥ a) index
        / affineLevelWeight h dt (fun c => design.weight c + v) step (pick index)
        * ((affineRoot h step * scaledAtomRows design).submatrix pick id) index coord
      = affineAtomScale h dt (fun c => design.weight c + v) step (pick index)
          * (scaledAtomRows design *ᵥ a) (pick index) / (design.weight (pick index) + v)
        * scaledAtomRows design (pick index) coord := by
    intro index
    rw [affineRoot_mul_frame_submatrix_mulVec, hentry, affineLevelWeight]
    have hs := hscale (pick index)
    have hp := hatom (pick index)
    have hwc := hw (pick index)
    set root := Real.sqrt (affineFrameScale h step (pick index)) with hroot
    have hroot2 : root * root = affineFrameScale h step (pick index) := Real.mul_self_sqrt hs.le
    have hrootne : root ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
    rw [← hroot2]
    field_simp
    try ring
  rw [Finset.sum_congr rfl fun index _ => hterm index]
  have hindicator : (fun atomIndex => (if atomIndex ∈ selected then
      affineAtomScale h dt (fun c => design.weight c + v) step atomIndex
        * (scaledAtomRows design *ᵥ a) atomIndex / (design.weight atomIndex + v) else 0)
      * scaledAtomRows design atomIndex coord)
      = fun atomIndex => if atomIndex ∈ selected then
        affineAtomScale h dt (fun c => design.weight c + v) step atomIndex
          * (scaledAtomRows design *ᵥ a) atomIndex / (design.weight atomIndex + v)
          * scaledAtomRows design atomIndex coord else 0 := by
    funext atomIndex
    split_ifs <;> simp
  rw [hindicator, Finset.sum_ite_mem, Finset.univ_inter,
    sum_selected_eq_sum_pick pick pick.injective (image_orderEmbOfFin hcard)]

/-- **The strict active-block bound.**  With a tight and flat witness whose motion is nonzero,
the compressed gap block of the lifted curve point is strictly below `v - δ/size`. -/
theorem lambdaMinMat_affineBlock_lt [Nonempty (Fin rank)] (design : WeightedDesign size rank)
    (h dt : Fin size → ℝ) (v step : ℝ) {selected : Finset (Fin size)}
    (hcard : selected.card = rank)
    (hw : ∀ atomIndex, 0 < design.weight atomIndex + v)
    (hscale : ∀ atomIndex, 0 < affineFrameScale h step atomIndex)
    (hatom : ∀ atomIndex,
      0 < affineAtomScale h dt (fun c => design.weight c + v) step atomIndex)
    (hunit : IsUnit (affineFrameOperator (scaledAtomRows design) h step).det)
    (hframe : ((scaledAtomRows design).submatrix (selected.orderEmbOfFin hcard) id).det ≠ 0)
    (a : Fin rank → ℝ) (ha : a ≠ 0)
    (htight : ∑ atomIndex ∈ selected,
        design.weight atomIndex / (design.weight atomIndex + v)
          * (design.atom atomIndex ⬝ᵥ a) ^ 2
      = ∑ atomIndex, design.weight atomIndex * (design.atom atomIndex ⬝ᵥ a) ^ 2)
    (hflat : ∑ atomIndex ∈ selected,
        (2 * h atomIndex - dt atomIndex / (design.weight atomIndex + v))
          * (design.weight atomIndex / (design.weight atomIndex + v))
          * (design.atom atomIndex ⬝ᵥ a) ^ 2
      = ∑ atomIndex, 2 * h atomIndex * design.weight atomIndex
          * (design.atom atomIndex ⬝ᵥ a) ^ 2)
    (hmotion : affineFrameOperator (scaledAtomRows design) h step *ᵥ a
      ≠ (scaledAtomRows design)ᵀ *ᵥ (fun atomIndex => if atomIndex ∈ selected then
          affineAtomScale h dt (fun c => design.weight c + v) step atomIndex
            * (scaledAtomRows design *ᵥ a) atomIndex / (design.weight atomIndex + v) else 0)) :
    lambdaMinMat ((affineChart (scaledAtomRows design) h step
        - Matrix.diagonal (affineWeight h dt (fun c => design.weight c + v) v step)).submatrix
          (selected.orderEmbOfFin hcard) (selected.orderEmbOfFin hcard))
      < v - affineDeficit h dt (fun c => design.weight c + v) v step / size := by
  set pick := selected.orderEmbOfFin hcard with hpickdef
  have hBdet : ((affineRoot h step * scaledAtomRows design).submatrix pick id).det ≠ 0 :=
    det_affineRoot_mul_frame_submatrix_ne_zero (scaledAtomRows design) h step pick hscale hframe
  have hBTunit : IsUnit ((affineRoot h step * scaledAtomRows design).submatrix pick id)ᵀ.det := by
    rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.mpr hBdet
  set u := (((affineRoot h step * scaledAtomRows design).submatrix pick id)ᵀ)⁻¹
    *ᵥ (affineFrameOperator (scaledAtomRows design) h step *ᵥ a) with hudef
  have hsolve : ((affineRoot h step * scaledAtomRows design).submatrix pick id)ᵀ *ᵥ u
      = affineFrameOperator (scaledAtomRows design) h step *ᵥ a := by
    rw [hudef, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hBTunit, Matrix.one_mulVec]
  have hGa : affineFrameOperator (scaledAtomRows design) h step *ᵥ a ≠ 0 := by
    intro hzero
    apply ha
    have := congrArg (fun x => (affineFrameOperator (scaledAtomRows design) h step)⁻¹ *ᵥ x) hzero
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit] using this
  have hu : u ≠ 0 := by
    intro hzero
    apply hGa
    rw [← hsolve, hzero, Matrix.mulVec_zero]
  have hnormPos : 0 < u ⬝ᵥ u := dotProduct_self_pos_of_ne_zero hu
  have hwt : ∀ index, 0 < affineLevelWeight h dt (fun c => design.weight c + v) step (pick index) :=
    fun index => by
      unfold affineLevelWeight
      exact div_pos (mul_pos (hw (pick index)) (hscale (pick index))) (hatom (pick index))
  -- the probe differs from `W'⁻¹ B a` because the motion is nonzero
  have hstrict : ∃ index, affineLevelWeight h dt (fun c => design.weight c + v) step (pick index)
      * u index
      ≠ ((affineRoot h step * scaledAtomRows design).submatrix pick id *ᵥ a) index := by
    by_contra hall
    simp only [not_exists, ne_eq, not_not] at hall
    apply hmotion
    rw [← transpose_mulVec_div_levelWeight design h dt v step hcard (fun c => (hw c).ne') hscale
      (fun c => (hatom c).ne') a, ← hsolve]
    congr 1
    funext index
    rw [← hall index]
    have hne := (hwt index).ne'
    show u index = affineLevelWeight h dt (fun c => design.weight c + v) step (pick index) * u index
      / affineLevelWeight h dt (fun c => design.weight c + v) step (pick index)
    rw [mul_div_cancel_left₀ _ hne]
  have hlevel : ∀ index, affineWeight h dt (fun c => design.weight c + v) v step (pick index)
      = affineLevelWeight h dt (fun c => design.weight c + v) step (pick index)
        - (v - affineDeficit h dt (fun c => design.weight c + v) v step / size) := by
    intro index
    simp only [affineWeight, affineRawWeight]
    ring
  have hblock : (affineChart (scaledAtomRows design) h step
        - Matrix.diagonal (affineWeight h dt (fun c => design.weight c + v) v step)).submatrix
          pick pick
      = ((affineRoot h step * scaledAtomRows design).submatrix pick id
          * (affineFrameOperator (scaledAtomRows design) h step)⁻¹
          * ((affineRoot h step * scaledAtomRows design).submatrix pick id)ᵀ
          - Matrix.diagonal (fun index =>
              affineLevelWeight h dt (fun c => design.weight c + v) step (pick index)))
        + (v - affineDeficit h dt (fun c => design.weight c + v) v step / size)
          • (1 : Matrix (Fin rank) (Fin rank) ℝ) := by
    rw [submatrix_sub_eq, affineChart_submatrix, Matrix.submatrix_diagonal _ _ pick.injective]
    ext row col
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply,
      Matrix.one_apply, Function.comp, smul_eq_mul]
    split_ifs with hrc
    · rw [hlevel]; ring
    · ring
  have hform := dotProduct_blockForm_lt (affineFrameOperator (scaledAtomRows design) h step) hunit
    ((affineRoot h step * scaledAtomRows design).submatrix pick id)
    (fun index => affineLevelWeight h dt (fun c => design.weight c + v) step (pick index)) hwt a u
    hsolve hstrict
  -- the design quadratic vanishes by tightness and flatness (as in the weak bound)
  have hquad : ∑ index, ((affineRoot h step * scaledAtomRows design).submatrix pick id *ᵥ a) index ^ 2
        / affineLevelWeight h dt (fun c => design.weight c + v) step (pick index)
      - a ⬝ᵥ (affineFrameOperator (scaledAtomRows design) h step *ᵥ a) = 0 := by
    have hleft : ∀ index,
        ((affineRoot h step * scaledAtomRows design).submatrix pick id *ᵥ a) index ^ 2
          / affineLevelWeight h dt (fun c => design.weight c + v) step (pick index)
        = affineAtomScale h dt (fun c => design.weight c + v) step (pick index)
          * (design.weight (pick index) / (design.weight (pick index) + v))
          * (design.atom (pick index) ⬝ᵥ a) ^ 2 := by
      intro index
      rw [affineRoot_mul_frame_submatrix_mulVec, mul_pow, Real.sq_sqrt (hscale (pick index)).le,
        scaledAtomRows_mulVec_sq, affineLevelWeight]
      have hs := hscale (pick index)
      have hp := hatom (pick index)
      have hwc := hw (pick index)
      field_simp
      try ring
    have hright := dotProduct_affineFrameOperator_mulVec (scaledAtomRows design) h step
      (fun atomIndex => (hscale atomIndex).le) a
    simp only [scaledAtomRows_mulVec_sq] at hright
    rw [hright]
    simp only [hleft]
    rw [sum_selected_eq_sum_pick pick pick.injective (image_orderEmbOfFin hcard)] at htight hflat
    have hexpand : ∀ atomIndex,
        affineAtomScale h dt (fun c => design.weight c + v) step atomIndex
          * (design.weight atomIndex / (design.weight atomIndex + v))
          * (design.atom atomIndex ⬝ᵥ a) ^ 2
        = design.weight atomIndex / (design.weight atomIndex + v)
            * (design.atom atomIndex ⬝ᵥ a) ^ 2
          + step * ((2 * h atomIndex - dt atomIndex / (design.weight atomIndex + v))
            * (design.weight atomIndex / (design.weight atomIndex + v))
            * (design.atom atomIndex ⬝ᵥ a) ^ 2) := by
      intro atomIndex
      simp only [affineAtomScale, affineFrameScale]
      ring
    have hexpandRight : ∀ atomIndex,
        affineFrameScale h step atomIndex * (design.weight atomIndex
          * (design.atom atomIndex ⬝ᵥ a) ^ 2)
        = design.weight atomIndex * (design.atom atomIndex ⬝ᵥ a) ^ 2
          + step * (2 * h atomIndex * design.weight atomIndex
            * (design.atom atomIndex ⬝ᵥ a) ^ 2) := by
      intro atomIndex
      simp only [affineFrameScale]
      ring
    simp only [hexpand, hexpandRight, Finset.sum_add_distrib, ← Finset.mul_sum, htight, hflat]
    ring
  have hbound := lambdaMinMat_mul_dotProduct_self_le
    ((affineChart (scaledAtomRows design) h step
      - Matrix.diagonal (affineWeight h dt (fun c => design.weight c + v) v step)).submatrix
        pick pick) u
  have hsplit : u ⬝ᵥ ((affineChart (scaledAtomRows design) h step
      - Matrix.diagonal (affineWeight h dt (fun c => design.weight c + v) v step)).submatrix
        pick pick *ᵥ u)
      = u ⬝ᵥ (((affineRoot h step * scaledAtomRows design).submatrix pick id
          * (affineFrameOperator (scaledAtomRows design) h step)⁻¹
          * ((affineRoot h step * scaledAtomRows design).submatrix pick id)ᵀ
          - Matrix.diagonal (fun index =>
              affineLevelWeight h dt (fun c => design.weight c + v) step (pick index))) *ᵥ u)
        + (v - affineDeficit h dt (fun c => design.weight c + v) v step / size) * (u ⬝ᵥ u) := by
    rw [hblock, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul]
  rw [hsplit] at hbound
  have hlt : lambdaMinMat ((affineChart (scaledAtomRows design) h step
      - Matrix.diagonal (affineWeight h dt (fun c => design.weight c + v) v step)).submatrix
        pick pick) * (u ⬝ᵥ u)
      < (v - affineDeficit h dt (fun c => design.weight c + v) v step / size) * (u ⬝ᵥ u) := by
    linarith
  exact lt_of_mul_lt_mul_right hlt hnormPos.le

/-! ## The `alpha = 0` ray -/

/-- The share-flat partner `h = dt / (2w)`. -/
noncomputable def shareDirection (dt w : Fin size → ℝ) (atomIndex : Fin size) : ℝ :=
  dt atomIndex / (2 * w atomIndex)

theorem affineAtomScale_shareDirection (dt w : Fin size → ℝ) (step : ℝ) (atomIndex : Fin size)
    (hw : w atomIndex ≠ 0) :
    affineAtomScale (shareDirection dt w) dt w step atomIndex = 1 := by
  simp only [affineAtomScale, affineFrameScale, shareDirection]
  field_simp
  ring

theorem affineFrameScale_shareDirection (dt w : Fin size → ℝ) (step : ℝ) (atomIndex : Fin size)
    (hw : w atomIndex ≠ 0) :
    affineFrameScale (shareDirection dt w) step atomIndex = 1 + step * dt atomIndex / w atomIndex := by
  simp only [affineFrameScale, shareDirection]
  field_simp
  try ring

theorem affineLevelWeight_shareDirection (dt w : Fin size → ℝ) (step : ℝ) (atomIndex : Fin size)
    (hw : w atomIndex ≠ 0) :
    affineLevelWeight (shareDirection dt w) dt w step atomIndex = w atomIndex + step * dt atomIndex := by
  rw [affineLevelWeight, affineAtomScale_shareDirection dt w step atomIndex hw,
    affineFrameScale_shareDirection dt w step atomIndex hw, div_one]
  field_simp

theorem affineRawWeight_shareDirection (dt w : Fin size → ℝ) (v step : ℝ) (atomIndex : Fin size)
    (hw : w atomIndex ≠ 0) :
    affineRawWeight (shareDirection dt w) dt w v step atomIndex
      = w atomIndex - v + step * dt atomIndex := by
  rw [affineRawWeight, affineLevelWeight_shareDirection dt w step atomIndex hw]
  ring

theorem affineDeficit_shareDirection (dt w : Fin size → ℝ) (v step : ℝ)
    (hw : ∀ atomIndex, w atomIndex ≠ 0) (hsum : ∑ atomIndex, w atomIndex = 1 + size * v) :
    affineDeficit (shareDirection dt w) dt w v step = -(step * ∑ atomIndex, dt atomIndex) := by
  simp only [affineDeficit, Finset.sum_congr rfl fun atomIndex _ =>
    affineRawWeight_shareDirection dt w v step atomIndex (hw atomIndex), Finset.sum_add_distrib,
    Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum]
  ring

theorem affineWeight_shareDirection (dt w : Fin size → ℝ) (v step : ℝ)
    (hw : ∀ atomIndex, w atomIndex ≠ 0) (hsum : ∑ atomIndex, w atomIndex = 1 + size * v)
    (atomIndex : Fin size) :
    affineWeight (shareDirection dt w) dt w v step atomIndex
      = w atomIndex - v + step * dt atomIndex - step * (∑ c, dt c) / size := by
  rw [affineWeight, affineRawWeight_shareDirection dt w v step atomIndex (hw atomIndex),
    affineDeficit_shareDirection dt w v step hw hsum]
  ring

/-! ## From a tight direction of the chart to the witness of the design -/

/-- The frame reproduces the chart: `V (Vᵀ y) = P y`. -/
theorem scaledAtomRows_mulVec_transpose_mulVec (design : WeightedDesign size rank)
    (y : Fin size → ℝ) :
    scaledAtomRows design *ᵥ ((scaledAtomRows design)ᵀ *ᵥ y)
      = (chartPointOfDesign design).chart *ᵥ y := by
  rw [Matrix.mulVec_mulVec]
  rfl

/-- Parseval: `Vᵀ (P y) = Vᵀ y`. -/
theorem transpose_mulVec_chart_mulVec (design : WeightedDesign size rank) (y : Fin size → ℝ) :
    (scaledAtomRows design)ᵀ *ᵥ ((chartPointOfDesign design).chart *ᵥ y)
      = (scaledAtomRows design)ᵀ *ᵥ y := by
  show (scaledAtomRows design)ᵀ *ᵥ ((scaledAtomRows design * (scaledAtomRows design)ᵀ) *ᵥ y) = _
  rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, transpose_mul_scaledAtomRows, Matrix.one_mul]

/-- `G a = Vᵀ (s ⊙ V a)` for the frame operator of the curve. -/
theorem affineFrameOperator_mulVec_eq (frame : Matrix (Fin size) (Fin rank) ℝ) (h : Fin size → ℝ)
    (step : ℝ) (hscale : ∀ atomIndex, 0 ≤ affineFrameScale h step atomIndex) (a : Fin rank → ℝ) :
    affineFrameOperator frame h step *ᵥ a
      = frameᵀ *ᵥ (fun atomIndex => affineFrameScale h step atomIndex * (frame *ᵥ a) atomIndex) := by
  rw [affineFrameOperator, affineRoot_mul_self h step hscale, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec]
  congr 1
  funext atomIndex
  exact Matrix.mulVec_diagonal _ _ _

/-- The chart block of a tight direction: `(P y)_c = w_c y_c` on the support. -/
theorem chart_mulVec_tightDir_eq {activeIndex : Type*} {activeSet : Finset activeIndex}
    {activeSubset : activeIndex → Finset (Fin 6)} {activeWeight : activeIndex → ℝ}
    {tightDir : activeIndex → Fin 6 → ℝ} (design : WeightedDesign 6 3)
    (hdata : IsChartStationaryData 3 (chartPointOfDesign design).chart
      (chartPointOfDesign design).weight (chartObjective (chartPointOfDesign design))
      activeSet activeSubset activeWeight tightDir)
    {activeLabel : activeIndex} (hactive : activeLabel ∈ activeSet) {atomIndex : Fin 6}
    (hmem : atomIndex ∈ activeSubset activeLabel) :
    ((chartPointOfDesign design).chart *ᵥ tightDir activeLabel) atomIndex
      = (design.weight atomIndex + chartObjective (chartPointOfDesign design))
        * tightDir activeLabel atomIndex := by
  have htight := hdata.tightDir_isTight activeLabel hactive atomIndex hmem
  rw [chartStationaryGap, Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec_diagonal] at htight
  show ((chartPointOfDesign design).chart *ᵥ tightDir activeLabel) atomIndex = _
  have hweight : (chartPointOfDesign design).weight atomIndex = design.weight atomIndex := rfl
  rw [hweight] at htight
  linarith

/-! ## The curve at a crux -/

/-- **The eventual facts along a curve of the crux**: every scale positive, the frame operator
invertible, every lifted weight positive, and every inactive block below the value, for every
step near zero. -/
theorem SixThreeCrux.exists_radius_affineCurve (crux : SixThreeCrux) (h dt : Fin 6 → ℝ) :
    ∃ radius : ℝ, 0 < radius ∧ ∀ step : ℝ, |step| < radius →
      (∀ atomIndex, 0 < affineFrameScale h step atomIndex) ∧
      (∀ atomIndex, 0 < affineAtomScale h dt
        (fun c => crux.design.weight c + chartObjective (chartPointOfDesign crux.design)) step
        atomIndex) ∧
      IsUnit (affineFrameOperator (scaledAtomRows crux.design) h step).det ∧
      (∀ atomIndex, 0 < affineWeight h dt
        (fun c => crux.design.weight c + chartObjective (chartPointOfDesign crux.design))
        (chartObjective (chartPointOfDesign crux.design)) step atomIndex) ∧
      (∀ selected ∈ chartCandidates 6 3,
        chartBlockValue 3 (((chartPointOfDesign crux.design).chart,
            (chartPointOfDesign crux.design).weight) : (Fin 6 → Fin 6 → ℝ) × (Fin 6 → ℝ)) selected
          < chartObjective (chartPointOfDesign crux.design) →
        chartBlockValue 3 (affineConfig crux.design h dt
            (chartObjective (chartPointOfDesign crux.design)) step) selected
          < chartObjective (chartPointOfDesign crux.design)) := by
  set design := crux.design with hdesign
  set point := chartPointOfDesign design with hpoint
  set v := chartObjective point with hv
  set w : Fin 6 → ℝ := fun c => design.weight c + v with hwdef
  have hwsum : ∑ atomIndex, w atomIndex = 1 + (6 : ℕ) * v := sum_weight_add_chartObjective design
  set frame := scaledAtomRows design with hframe
  have hparseval : frameᵀ * frame = 1 := transpose_mul_scaledAtomRows design
  have hevScale : ∀ᶠ step in 𝓝 (0 : ℝ), ∀ atomIndex, 0 < affineFrameScale h step atomIndex := by
    rw [Filter.eventually_all]
    intro atomIndex
    have hcont := (continuous_affineFrameScale h atomIndex).continuousAt (x := (0 : ℝ))
    rw [ContinuousAt, affineFrameScale_zero] at hcont
    exact hcont.eventually_const_lt zero_lt_one
  have hevAtom : ∀ᶠ step in 𝓝 (0 : ℝ), ∀ atomIndex, 0 < affineAtomScale h dt w step atomIndex := by
    rw [Filter.eventually_all]
    intro atomIndex
    have hcont := continuousAt_affineAtomScale h dt w atomIndex
    rw [ContinuousAt, affineAtomScale_zero] at hcont
    exact hcont.eventually_const_lt zero_lt_one
  have hevUnit : ∀ᶠ step in 𝓝 (0 : ℝ), IsUnit (affineFrameOperator frame h step).det := by
    have hcont := ((continuous_affineFrameOperator frame h).matrix_det).continuousAt (x := (0 : ℝ))
    rw [ContinuousAt, affineFrameOperator_zero frame h hparseval, Matrix.det_one] at hcont
    exact (hcont.eventually_ne one_ne_zero).mono fun step hstep => isUnit_iff_ne_zero.mpr hstep
  have hevWeight : ∀ᶠ step in 𝓝 (0 : ℝ), ∀ atomIndex, 0 < affineWeight h dt w v step atomIndex := by
    rw [Filter.eventually_all]
    intro atomIndex
    have hcont := continuousAt_affineWeight h dt w v atomIndex
    rw [ContinuousAt, affineWeight_zero h dt w v hwsum] at hcont
    have hpos : (0 : ℝ) < w atomIndex - v := by
      simp only [hwdef]
      linarith [design.weight_pos atomIndex]
    exact hcont.eventually_const_lt hpos
  have hevInactive : ∀ᶠ step in 𝓝 (0 : ℝ), ∀ selected ∈ chartCandidates 6 3,
      chartBlockValue 3 ((point.chart, point.weight) :
          (Fin 6 → Fin 6 → ℝ) × (Fin 6 → ℝ)) selected < v →
      chartBlockValue 3 (affineConfig design h dt v step) selected < v := by
    rw [Filter.eventually_all_finset]
    intro selected _
    by_cases hlt : chartBlockValue 3 ((point.chart, point.weight) :
        (Fin 6 → Fin 6 → ℝ) × (Fin 6 → ℝ)) selected < v
    · have hcont : ContinuousAt (fun step => chartBlockValue 3 (affineConfig design h dt v step)
          selected) 0 :=
        (continuous_chartBlockValue 6 3 selected).continuousAt.comp
          (continuousAt_affineConfig design h dt v)
      rw [ContinuousAt, affineConfig_zero design h dt v hwsum] at hcont
      exact (hcont.eventually_lt_const hlt).mono fun step hstep _ => hstep
    · exact Filter.Eventually.of_forall fun step hstep => absurd hstep hlt
  have hev := (((hevScale.and hevAtom).and hevUnit).and hevWeight).and hevInactive
  obtain ⟨radius, hradius, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨radius, hradius, fun step hstep => ?_⟩
  have hnear : dist step 0 < radius := by rwa [Real.dist_eq, sub_zero]
  obtain ⟨⟨⟨⟨hscale, hatom⟩, hunit⟩, hweight⟩, hinactive⟩ := hball hnear
  exact ⟨hscale, hatom, hunit, hweight, hinactive⟩

/-- The chart point of the curve at a step with the eventual facts. -/
noncomputable def affineChartPoint (design : WeightedDesign 6 3) (h dt : Fin 6 → ℝ) (v step : ℝ)
    (hunit : IsUnit (affineFrameOperator (scaledAtomRows design) h step).det)
    (hweight : ∀ atomIndex,
      0 < affineWeight h dt (fun c => design.weight c + v) v step atomIndex) : ChartPoint 6 3 where
  chart := affineChart (scaledAtomRows design) h step
  weight := affineWeight h dt (fun c => design.weight c + v) v step
  isSymmetric := affineChart_transpose _ h step
  isIdempotent := affineChart_mul_self _ h step hunit
  hasTraceRank := trace_affineChart _ h step hunit
  weight_nonneg := fun atomIndex => (hweight atomIndex).le
  weight_sum_one := sum_affineWeight h dt _ v step (by norm_num)

theorem affineChartPoint_config (design : WeightedDesign 6 3) (h dt : Fin 6 → ℝ) (v step : ℝ)
    (hunit : IsUnit (affineFrameOperator (scaledAtomRows design) h step).det)
    (hweight : ∀ atomIndex,
      0 < affineWeight h dt (fun c => design.weight c + v) v step atomIndex) :
    (((affineChartPoint design h dt v step hunit hweight).chart,
        (affineChartPoint design h dt v step hunit hweight).weight) :
      (Fin 6 → Fin 6 → ℝ) × (Fin 6 → ℝ)) = affineConfig design h dt v step := rfl

/-- The block value of an active triple at the curve point, through the weak bound. -/
theorem chartBlockValue_affineChartPoint_le (crux : SixThreeCrux) (h dt : Fin 6 → ℝ) (step : ℝ)
    (hscale : ∀ atomIndex, 0 < affineFrameScale h step atomIndex)
    (hatom : ∀ atomIndex, 0 < affineAtomScale h dt
      (fun c => crux.design.weight c + chartObjective (chartPointOfDesign crux.design)) step
      atomIndex)
    (hunit : IsUnit (affineFrameOperator (scaledAtomRows crux.design) h step).det)
    (hweight : ∀ atomIndex, 0 < affineWeight h dt
      (fun c => crux.design.weight c + chartObjective (chartPointOfDesign crux.design))
      (chartObjective (chartPointOfDesign crux.design)) step atomIndex)
    (hfloor : ∀ atomIndex,
      0 < crux.design.weight atomIndex + chartObjective (chartPointOfDesign crux.design))
    {selected : Finset (Fin 6)} (hcard : selected.card = 3)
    (hactive : chartBlockValue 3 (((chartPointOfDesign crux.design).chart,
        (chartPointOfDesign crux.design).weight) : (Fin 6 → Fin 6 → ℝ) × (Fin 6 → ℝ)) selected
      = chartObjective (chartPointOfDesign crux.design))
    (a : Fin 3 → ℝ) (ha : a ≠ 0)
    (htight : ∑ atomIndex ∈ selected, crux.design.weight atomIndex
        / (crux.design.weight atomIndex + chartObjective (chartPointOfDesign crux.design))
        * (crux.design.atom atomIndex ⬝ᵥ a) ^ 2
      = ∑ atomIndex, crux.design.weight atomIndex * (crux.design.atom atomIndex ⬝ᵥ a) ^ 2)
    (hflat : ∑ atomIndex ∈ selected, (2 * h atomIndex - dt atomIndex
          / (crux.design.weight atomIndex + chartObjective (chartPointOfDesign crux.design)))
        * (crux.design.weight atomIndex
          / (crux.design.weight atomIndex + chartObjective (chartPointOfDesign crux.design)))
        * (crux.design.atom atomIndex ⬝ᵥ a) ^ 2
      = ∑ atomIndex, 2 * h atomIndex * crux.design.weight atomIndex
          * (crux.design.atom atomIndex ⬝ᵥ a) ^ 2) :
    chartBlockValue 3 (((affineChartPoint crux.design h dt
        (chartObjective (chartPointOfDesign crux.design)) step hunit hweight).chart,
        (affineChartPoint crux.design h dt (chartObjective (chartPointOfDesign crux.design)) step
          hunit hweight).weight) : (Fin 6 → Fin 6 → ℝ) × (Fin 6 → ℝ)) selected
      ≤ chartObjective (chartPointOfDesign crux.design)
        - affineDeficit h dt
          (fun c => crux.design.weight c + chartObjective (chartPointOfDesign crux.design))
          (chartObjective (chartPointOfDesign crux.design)) step / ((6 : ℕ) : ℝ) := by
  have hframeDet := det_scaledAtomRows_submatrix_ne_zero crux.design hcard hfloor hactive
  have hbound := lambdaMinMat_affineBlock_le crux.design h dt
    (chartObjective (chartPointOfDesign crux.design)) step hcard hfloor hscale hatom hunit
    hframeDet a ha htight hflat
  rw [chartBlockValue_chartConfig _ hcard]
  exact hbound

/-- The block value of an active triple at the curve point, through the strict bound. -/
theorem chartBlockValue_affineChartPoint_lt (crux : SixThreeCrux) (h dt : Fin 6 → ℝ) (step : ℝ)
    (hscale : ∀ atomIndex, 0 < affineFrameScale h step atomIndex)
    (hatom : ∀ atomIndex, 0 < affineAtomScale h dt
      (fun c => crux.design.weight c + chartObjective (chartPointOfDesign crux.design)) step
      atomIndex)
    (hunit : IsUnit (affineFrameOperator (scaledAtomRows crux.design) h step).det)
    (hweight : ∀ atomIndex, 0 < affineWeight h dt
      (fun c => crux.design.weight c + chartObjective (chartPointOfDesign crux.design))
      (chartObjective (chartPointOfDesign crux.design)) step atomIndex)
    (hfloor : ∀ atomIndex,
      0 < crux.design.weight atomIndex + chartObjective (chartPointOfDesign crux.design))
    {selected : Finset (Fin 6)} (hcard : selected.card = 3)
    (hactive : chartBlockValue 3 (((chartPointOfDesign crux.design).chart,
        (chartPointOfDesign crux.design).weight) : (Fin 6 → Fin 6 → ℝ) × (Fin 6 → ℝ)) selected
      = chartObjective (chartPointOfDesign crux.design))
    (a : Fin 3 → ℝ) (ha : a ≠ 0)
    (htight : ∑ atomIndex ∈ selected, crux.design.weight atomIndex
        / (crux.design.weight atomIndex + chartObjective (chartPointOfDesign crux.design))
        * (crux.design.atom atomIndex ⬝ᵥ a) ^ 2
      = ∑ atomIndex, crux.design.weight atomIndex * (crux.design.atom atomIndex ⬝ᵥ a) ^ 2)
    (hflat : ∑ atomIndex ∈ selected, (2 * h atomIndex - dt atomIndex
          / (crux.design.weight atomIndex + chartObjective (chartPointOfDesign crux.design)))
        * (crux.design.weight atomIndex
          / (crux.design.weight atomIndex + chartObjective (chartPointOfDesign crux.design)))
        * (crux.design.atom atomIndex ⬝ᵥ a) ^ 2
      = ∑ atomIndex, 2 * h atomIndex * crux.design.weight atomIndex
          * (crux.design.atom atomIndex ⬝ᵥ a) ^ 2)
    (hmotion : affineFrameOperator (scaledAtomRows crux.design) h step *ᵥ a
      ≠ (scaledAtomRows crux.design)ᵀ *ᵥ (fun atomIndex => if atomIndex ∈ selected then
          affineAtomScale h dt
              (fun c => crux.design.weight c + chartObjective (chartPointOfDesign crux.design))
              step atomIndex
            * (scaledAtomRows crux.design *ᵥ a) atomIndex
            / (crux.design.weight atomIndex + chartObjective (chartPointOfDesign crux.design))
          else 0)) :
    chartBlockValue 3 (((affineChartPoint crux.design h dt
        (chartObjective (chartPointOfDesign crux.design)) step hunit hweight).chart,
        (affineChartPoint crux.design h dt (chartObjective (chartPointOfDesign crux.design)) step
          hunit hweight).weight) : (Fin 6 → Fin 6 → ℝ) × (Fin 6 → ℝ)) selected
      < chartObjective (chartPointOfDesign crux.design)
        - affineDeficit h dt
          (fun c => crux.design.weight c + chartObjective (chartPointOfDesign crux.design))
          (chartObjective (chartPointOfDesign crux.design)) step / ((6 : ℕ) : ℝ) := by
  have hframeDet := det_scaledAtomRows_submatrix_ne_zero crux.design hcard hfloor hactive
  have hbound := lambdaMinMat_affineBlock_lt crux.design h dt
    (chartObjective (chartPointOfDesign crux.design)) step hcard hfloor hscale hatom hunit
    hframeDet a ha htight hflat hmotion
  rw [chartBlockValue_chartConfig _ hcard]
  exact hbound

/-! ## The witness of a tight direction -/

/-- The design witness of a tight direction `y` of an active triple: `a = Vᵀ y`. It is nonzero,
tight, and share-flat exactly when `dt` is share-flat at `y`. -/
theorem shareFlat_witness {activeSet : Finset (Finset (Fin 6))}
    {activeWeight : Finset (Fin 6) → ℝ} {tightDir : Finset (Fin 6) → Fin 6 → ℝ}
    (crux : SixThreeCrux)
    (hdata : IsChartStationaryData 3 (chartPointOfDesign crux.design).chart
      (chartPointOfDesign crux.design).weight (chartObjective (chartPointOfDesign crux.design))
      activeSet (id : Finset (Fin 6) → Finset (Fin 6)) activeWeight tightDir)
    (hfloor : ∀ atomIndex,
      0 < crux.design.weight atomIndex + chartObjective (chartPointOfDesign crux.design))
    {activeLabel : Finset (Fin 6)} (hactive : activeLabel ∈ activeSet) (dt : Fin 6 → ℝ)
    (hshare : ∑ atomIndex, dt atomIndex
        * ((chartPointOfDesign crux.design).chart *ᵥ tightDir activeLabel) atomIndex ^ 2
        / (crux.design.weight atomIndex + chartObjective (chartPointOfDesign crux.design)) = 0) :
    (scaledAtomRows crux.design)ᵀ *ᵥ tightDir activeLabel ≠ 0 ∧
    (∑ atomIndex ∈ activeLabel, crux.design.weight atomIndex
        / (crux.design.weight atomIndex + chartObjective (chartPointOfDesign crux.design))
        * (crux.design.atom atomIndex ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir activeLabel)) ^ 2
      = ∑ atomIndex, crux.design.weight atomIndex
        * (crux.design.atom atomIndex ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir activeLabel)) ^ 2)
    ∧
    (∑ atomIndex ∈ activeLabel, (2 * shareDirection dt
          (fun c => crux.design.weight c + chartObjective (chartPointOfDesign crux.design)) atomIndex
          - dt atomIndex
            / (crux.design.weight atomIndex + chartObjective (chartPointOfDesign crux.design)))
        * (crux.design.weight atomIndex
          / (crux.design.weight atomIndex + chartObjective (chartPointOfDesign crux.design)))
        * (crux.design.atom atomIndex ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir activeLabel)) ^ 2
      = ∑ atomIndex, 2 * shareDirection dt
          (fun c => crux.design.weight c + chartObjective (chartPointOfDesign crux.design)) atomIndex
          * crux.design.weight atomIndex
          * (crux.design.atom atomIndex ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir activeLabel)) ^ 2) := by
  set design := crux.design with hdesign
  set point := chartPointOfDesign design with hpoint
  set v := chartObjective point with hv
  set y := tightDir activeLabel with hy
  set a := (scaledAtomRows design)ᵀ *ᵥ y with ha
  have hVa : scaledAtomRows design *ᵥ a = point.chart *ᵥ y :=
    scaledAtomRows_mulVec_transpose_mulVec design y
  have hsupport : ∀ atomIndex, atomIndex ∉ activeLabel → y atomIndex = 0 :=
    fun atomIndex hnot => hdata.tightDir_support activeLabel hactive atomIndex hnot
  have honblock : ∀ atomIndex ∈ activeLabel,
      (point.chart *ᵥ y) atomIndex = (design.weight atomIndex + v) * y atomIndex :=
    fun atomIndex hmem => chart_mulVec_tightDir_eq design hdata hactive hmem
  have hunit : y ⬝ᵥ y = 1 := hdata.tightDir_unit activeLabel hactive
  -- the squares `t_c (g_c ⬝ a)^2 = (P y)_c^2`
  have hsq : ∀ atomIndex, design.weight atomIndex * (design.atom atomIndex ⬝ᵥ a) ^ 2
      = (point.chart *ᵥ y) atomIndex ^ 2 := fun atomIndex => by
    rw [← scaledAtomRows_mulVec_sq, hVa]
  have hsqdiv : ∀ atomIndex, design.weight atomIndex / (design.weight atomIndex + v)
      * (design.atom atomIndex ⬝ᵥ a) ^ 2
      = (point.chart *ᵥ y) atomIndex ^ 2 / (design.weight atomIndex + v) := fun atomIndex => by
    rw [div_mul_eq_mul_div, hsq]
  refine ⟨?_, ?_, ?_⟩
  · -- nonzero: `V a = P y` and `(P y)_c = w_c y_c` on the block
    intro hzero
    have hPy : point.chart *ᵥ y = 0 := by rw [← hVa, hzero, Matrix.mulVec_zero]
    have hyzero : y = 0 := by
      funext atomIndex
      by_cases hmem : atomIndex ∈ activeLabel
      · have := honblock atomIndex hmem
        rw [hPy, Pi.zero_apply] at this
        have hw := hfloor atomIndex
        exact (mul_eq_zero.mp this.symm).resolve_left hw.ne'
      · exact hsupport atomIndex hmem
    rw [hyzero, dotProduct_zero] at hunit
    exact one_ne_zero hunit.symm
  · -- tightness: both sides equal `sum_{c in T} w_c y_c^2`
    have hleft : ∑ atomIndex ∈ activeLabel, design.weight atomIndex / (design.weight atomIndex + v)
        * (design.atom atomIndex ⬝ᵥ a) ^ 2
        = ∑ atomIndex ∈ activeLabel, (design.weight atomIndex + v) * y atomIndex ^ 2 := by
      refine Finset.sum_congr rfl fun atomIndex hmem => ?_
      rw [hsqdiv, honblock atomIndex hmem]
      have hw := hfloor atomIndex
      field_simp
      try ring
    have hright : ∑ atomIndex, design.weight atomIndex * (design.atom atomIndex ⬝ᵥ a) ^ 2
        = ∑ atomIndex ∈ activeLabel, (design.weight atomIndex + v) * y atomIndex ^ 2 := by
      simp only [hsq]
      have hsym : point.chartᵀ = point.chart := point.isSymmetric
      have hidem : point.chart * point.chart = point.chart := point.isIdempotent
      have hnorm : ∑ atomIndex, (point.chart *ᵥ y) atomIndex ^ 2 = y ⬝ᵥ (point.chart *ᵥ y) := by
        have hexpand : ∑ atomIndex, (point.chart *ᵥ y) atomIndex ^ 2
            = (point.chart *ᵥ y) ⬝ᵥ (point.chart *ᵥ y) := by
          simp only [dotProduct]
          exact Finset.sum_congr rfl fun atomIndex _ => by ring
        rw [hexpand, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym,
          Matrix.mulVec_mulVec, hidem, dotProduct_comm]
      rw [hnorm]
      simp only [dotProduct]
      rw [sum_eq_sum_of_vanishes_offSubset (selected := activeLabel)
        (fun atomIndex => y atomIndex * (point.chart *ᵥ y) atomIndex)
        (fun atomIndex hnot => by rw [hsupport atomIndex hnot, zero_mul])]
      refine Finset.sum_congr rfl fun atomIndex hmem => ?_
      rw [honblock atomIndex hmem]
      ring
    rw [hleft, hright]
  · -- flatness: `2h - dt/w = 0`, and the right side is the share sum
    have hzero : ∀ atomIndex, 2 * shareDirection dt (fun c => design.weight c + v) atomIndex
        - dt atomIndex / (design.weight atomIndex + v) = 0 := fun atomIndex => by
      have hw := hfloor atomIndex
      simp only [shareDirection]
      field_simp
      ring
    simp only [hzero, zero_mul, Finset.sum_const_zero]
    symm
    have hterm : ∀ atomIndex, 2 * shareDirection dt (fun c => design.weight c + v) atomIndex
        * design.weight atomIndex * (design.atom atomIndex ⬝ᵥ a) ^ 2
        = dt atomIndex * (point.chart *ᵥ y) atomIndex ^ 2 / (design.weight atomIndex + v) := by
      intro atomIndex
      have hw := hfloor atomIndex
      rw [← hsq]
      simp only [shareDirection]
      field_simp
      try ring
    rw [Finset.sum_congr rfl fun atomIndex _ => hterm atomIndex]
    exact hshare

/-- The motion of a tight direction along the `alpha = 0` ray, in the frame: the design motion
`G a - Vᵀ(indicator)` is `step • Vᵀ ((dt/w) ⊙ P y)`. -/
theorem shareFlat_motion {activeSet : Finset (Finset (Fin 6))}
    {activeWeight : Finset (Fin 6) → ℝ} {tightDir : Finset (Fin 6) → Fin 6 → ℝ}
    (crux : SixThreeCrux)
    (hdata : IsChartStationaryData 3 (chartPointOfDesign crux.design).chart
      (chartPointOfDesign crux.design).weight (chartObjective (chartPointOfDesign crux.design))
      activeSet (id : Finset (Fin 6) → Finset (Fin 6)) activeWeight tightDir)
    (hfloor : ∀ atomIndex,
      0 < crux.design.weight atomIndex + chartObjective (chartPointOfDesign crux.design))
    {activeLabel : Finset (Fin 6)} (hactive : activeLabel ∈ activeSet) (dt : Fin 6 → ℝ) (step : ℝ)
    (hstep : step ≠ 0)
    (hscale : ∀ atomIndex, 0 < affineFrameScale (shareDirection dt
      (fun c => crux.design.weight c + chartObjective (chartPointOfDesign crux.design))) step atomIndex)
    (hmotion : (chartPointOfDesign crux.design).chart *ᵥ (fun atomIndex =>
        dt atomIndex / (crux.design.weight atomIndex + chartObjective (chartPointOfDesign crux.design))
          * ((chartPointOfDesign crux.design).chart *ᵥ tightDir activeLabel) atomIndex) ≠ 0) :
    affineFrameOperator (scaledAtomRows crux.design)
        (shareDirection dt (fun c => crux.design.weight c + chartObjective (chartPointOfDesign crux.design)))
        step *ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir activeLabel)
      ≠ (scaledAtomRows crux.design)ᵀ *ᵥ (fun atomIndex => if atomIndex ∈ activeLabel then
          affineAtomScale (shareDirection dt
              (fun c => crux.design.weight c + chartObjective (chartPointOfDesign crux.design))) dt
              (fun c => crux.design.weight c + chartObjective (chartPointOfDesign crux.design))
              step atomIndex
            * (scaledAtomRows crux.design *ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir activeLabel))
              atomIndex
            / (crux.design.weight atomIndex + chartObjective (chartPointOfDesign crux.design))
          else 0) := by
  set design := crux.design with hdesign
  set point := chartPointOfDesign design with hpoint
  set v := chartObjective point with hv
  set w : Fin 6 → ℝ := fun c => design.weight c + v with hwdef
  set y := tightDir activeLabel with hy
  set frame := scaledAtomRows design with hframe
  have hwne : ∀ atomIndex, w atomIndex ≠ 0 := fun atomIndex => (hfloor atomIndex).ne'
  have hVa : frame *ᵥ (frameᵀ *ᵥ y) = point.chart *ᵥ y := scaledAtomRows_mulVec_transpose_mulVec design y
  have hsupport : ∀ atomIndex, atomIndex ∉ activeLabel → y atomIndex = 0 :=
    fun atomIndex hnot => hdata.tightDir_support activeLabel hactive atomIndex hnot
  have honblock : ∀ atomIndex ∈ activeLabel,
      (point.chart *ᵥ y) atomIndex = w atomIndex * y atomIndex :=
    fun atomIndex hmem => chart_mulVec_tightDir_eq design hdata hactive hmem
  -- the right side is `Vᵀ y`
  have hright : (fun atomIndex => if atomIndex ∈ activeLabel then
      affineAtomScale (shareDirection dt w) dt w step atomIndex
        * (frame *ᵥ (frameᵀ *ᵥ y)) atomIndex / w atomIndex else 0) = y := by
    funext atomIndex
    by_cases hmem : atomIndex ∈ activeLabel
    · simp only [hmem, ↓reduceIte]
      rw [affineAtomScale_shareDirection dt w step atomIndex (hwne atomIndex), hVa,
        honblock atomIndex hmem, one_mul, mul_div_cancel_left₀ _ (hwne atomIndex)]
    · simp only [hmem, ↓reduceIte]
      exact (hsupport atomIndex hmem).symm
  -- the left side is `Vᵀ y + step • Vᵀ ((dt/w) ⊙ P y)`
  have hleft : affineFrameOperator frame (shareDirection dt w) step *ᵥ (frameᵀ *ᵥ y)
      = frameᵀ *ᵥ y + step • (frameᵀ *ᵥ (fun atomIndex =>
          dt atomIndex / w atomIndex * (point.chart *ᵥ y) atomIndex)) := by
    rw [affineFrameOperator_mulVec_eq frame _ step (fun atomIndex => (hscale atomIndex).le), hVa]
    have hsplit : (fun atomIndex => affineFrameScale (shareDirection dt w) step atomIndex
        * (point.chart *ᵥ y) atomIndex)
        = (point.chart *ᵥ y) + step • (fun atomIndex =>
            dt atomIndex / w atomIndex * (point.chart *ᵥ y) atomIndex) := by
      funext atomIndex
      rw [affineFrameScale_shareDirection dt w step atomIndex (hwne atomIndex)]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hsplit, Matrix.mulVec_add, Matrix.mulVec_smul, transpose_mulVec_chart_mulVec]
  intro heq
  rw [hright, hleft] at heq
  have hzero : step • (frameᵀ *ᵥ (fun atomIndex =>
      dt atomIndex / w atomIndex * (point.chart *ᵥ y) atomIndex)) = 0 :=
    add_left_cancel (heq.trans (add_zero _).symm)
  have hframeZero : frameᵀ *ᵥ (fun atomIndex =>
      dt atomIndex / w atomIndex * (point.chart *ᵥ y) atomIndex) = 0 :=
    (smul_eq_zero.mp hzero).resolve_left hstep
  apply hmotion
  rw [← scaledAtomRows_mulVec_transpose_mulVec, hframeZero, Matrix.mulVec_zero]

/-! ## The two kills -/

/-- **A share-flat direction with a nonzero weight sum kills the crux at any count.**  One sign
of the step gives a first-order deficit `-step * sum dt > 0`, every active block stays at or
below `v - δ/6`, every inactive block stays below `v`, and the lifted point beats the
minimiser. -/
theorem SixThreeCrux.false_of_shareFlat_of_sum_ne_zero (crux : SixThreeCrux)
    {multiplier : Finset (Fin 6) → ℝ} {selection : Finset (Fin 6) → Fin 6 → ℝ}
    (hdata : IsChartStationaryData 3 (chartPointOfDesign crux.design).chart
      (chartPointOfDesign crux.design).weight (chartObjective (chartPointOfDesign crux.design))
      (chartArgmaxFamily (chartPointOfDesign crux.design)) (id : Finset (Fin 6) → Finset (Fin 6))
      multiplier selection)
    (dt : Fin 6 → ℝ) (hsum : ∑ atomIndex, dt atomIndex ≠ 0)
    (hshare : ∀ selected ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      ∑ atomIndex, dt atomIndex
        * ((chartPointOfDesign crux.design).chart *ᵥ selection selected) atomIndex ^ 2
        / (crux.design.weight atomIndex + chartObjective (chartPointOfDesign crux.design)) = 0) :
    False := by
  set design := crux.design with hdesign
  set point := chartPointOfDesign design with hpoint
  set v := chartObjective point with hv
  set w : Fin 6 → ℝ := fun c => design.weight c + v with hwdef
  have hfloor : ∀ atomIndex, 0 < design.weight atomIndex + v := fun atomIndex =>
    crux.weight_add_value_pos hdata atomIndex
  have hwne : ∀ atomIndex, w atomIndex ≠ 0 := fun atomIndex => (hfloor atomIndex).ne'
  have hwsum : ∑ atomIndex, w atomIndex = 1 + (6 : ℕ) * v := sum_weight_add_chartObjective design
  set h := shareDirection dt w with hh
  obtain ⟨radius, hradius, hfacts⟩ := crux.exists_radius_affineCurve h dt
  -- the sign of the step gives a deficit
  set step : ℝ := if 0 < ∑ atomIndex, dt atomIndex then -(radius / 2) else radius / 2 with hstepdef
  have hstepAbs : |step| < radius := by
    rw [hstepdef]
    split_ifs
    · rw [abs_neg, abs_of_pos (by positivity)]
      linarith
    · rw [abs_of_pos (by positivity)]
      linarith
  have hdeficit : 0 < affineDeficit h dt w v step := by
    rw [affineDeficit_shareDirection dt w v step hwne hwsum, hstepdef]
    rcases lt_or_gt_of_ne hsum with hneg | hpos
    · simp only [not_lt.mpr hneg.le, ↓reduceIte]
      nlinarith
    · simp only [hpos, ↓reduceIte]
      nlinarith
  obtain ⟨hscale, hatom, hunit, hweight, hinactive⟩ := hfacts step hstepAbs
  let curvePoint : ChartPoint 6 3 := affineChartPoint design h dt v step hunit hweight
  have hbelow : chartObjective curvePoint < v := by
    rw [chartObjective, chartObjectiveRaw, Finset.sup'_lt_iff]
    intro selected hselected
    have hcard : selected.card = 3 := (mem_chartCandidates_iff 6 3 selected).mp hselected
    by_cases hactive : selected ∈ chartArgmaxFamily point
    · have hvalue : chartBlockValue 3 ((point.chart, point.weight) :
          (Fin 6 → Fin 6 → ℝ) × (Fin 6 → ℝ)) selected = v :=
        le_antisymm (chartBlockValue_le_chartObjective point hcard)
          ((mem_chartArgmaxFamily_iff point selected).mp hactive).2
      obtain ⟨ha, htight, hflat⟩ := shareFlat_witness crux hdata hfloor hactive dt (hshare selected hactive)
      have hbound := chartBlockValue_affineChartPoint_le crux h dt step hscale hatom hunit hweight
        hfloor hcard hvalue _ ha htight hflat
      have hpos : 0 < affineDeficit h dt w v step / ((6 : ℕ) : ℝ) := div_pos hdeficit (by norm_num)
      linarith
    · have hlt := chartBlockValue_lt_chartObjective_of_notMem_chartArgmaxFamily point hcard hactive
      exact hinactive selected hselected hlt
  exact absurd (crux.isChartMinimiser curvePoint) (not_le.mpr hbelow)

/-- **A share-flat direction with a nonzero motion at an active triple kills a crux with six
active triples.**  Along the `alpha = 0` ray the objective stays at the value, so the curve point
is a crux; the moving triple is strictly below the value there, so the new crux has at most five
active triples, against the count floor. -/
theorem SixThreeCrux.false_of_shareFlat_of_motion_of_card_eq_six (crux : SixThreeCrux)
    {multiplier : Finset (Fin 6) → ℝ} {selection : Finset (Fin 6) → Fin 6 → ℝ}
    (hdata : IsChartStationaryData 3 (chartPointOfDesign crux.design).chart
      (chartPointOfDesign crux.design).weight (chartObjective (chartPointOfDesign crux.design))
      (chartArgmaxFamily (chartPointOfDesign crux.design)) (id : Finset (Fin 6) → Finset (Fin 6))
      multiplier selection)
    (hsix : (chartArgmaxFamily (chartPointOfDesign crux.design)).card = 6)
    (dt : Fin 6 → ℝ) (hsum : ∑ atomIndex, dt atomIndex = 0)
    (hshare : ∀ selected ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      ∑ atomIndex, dt atomIndex
        * ((chartPointOfDesign crux.design).chart *ᵥ selection selected) atomIndex ^ 2
        / (crux.design.weight atomIndex + chartObjective (chartPointOfDesign crux.design)) = 0)
    {moving : Finset (Fin 6)} (hmoving : moving ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    (hmotion : (chartPointOfDesign crux.design).chart *ᵥ (fun atomIndex =>
        dt atomIndex / (crux.design.weight atomIndex + chartObjective (chartPointOfDesign crux.design))
          * ((chartPointOfDesign crux.design).chart *ᵥ selection moving) atomIndex) ≠ 0) :
    False := by
  set design := crux.design with hdesign
  set point := chartPointOfDesign design with hpoint
  set v := chartObjective point with hv
  set w : Fin 6 → ℝ := fun c => design.weight c + v with hwdef
  have hfloor : ∀ atomIndex, 0 < design.weight atomIndex + v := fun atomIndex =>
    crux.weight_add_value_pos hdata atomIndex
  have hwne : ∀ atomIndex, w atomIndex ≠ 0 := fun atomIndex => (hfloor atomIndex).ne'
  have hwsum : ∑ atomIndex, w atomIndex = 1 + (6 : ℕ) * v := sum_weight_add_chartObjective design
  set h := shareDirection dt w with hh
  obtain ⟨radius, hradius, hfacts⟩ := crux.exists_radius_affineCurve h dt
  set step : ℝ := radius / 2 with hstepdef
  have hstepNe : step ≠ 0 := by positivity
  have hstepAbs : |step| < radius := by
    rw [hstepdef, abs_of_pos (by positivity)]
    linarith
  obtain ⟨hscale, hatom, hunit, hweight, hinactive⟩ := hfacts step hstepAbs
  have hdeficit : affineDeficit h dt w v step = 0 := by
    rw [affineDeficit_shareDirection dt w v step hwne hwsum, hsum, mul_zero, neg_zero]
  let curvePoint : ChartPoint 6 3 := affineChartPoint design h dt v step hunit hweight
  have hconfig : ((curvePoint.chart, curvePoint.weight) :
      (Fin 6 → Fin 6 → ℝ) × (Fin 6 → ℝ)) = affineConfig design h dt v step := rfl
  -- the value of a triple at the curve point
  have hactiveValue : ∀ selected ∈ chartArgmaxFamily point,
      chartBlockValue 3 ((point.chart, point.weight) :
        (Fin 6 → Fin 6 → ℝ) × (Fin 6 → ℝ)) selected = v := fun selected hactive =>
    le_antisymm (chartBlockValue_le_chartObjective point
      ((mem_chartArgmaxFamily_iff point selected).mp hactive).1)
      ((mem_chartArgmaxFamily_iff point selected).mp hactive).2
  have hactiveLe : ∀ selected ∈ chartArgmaxFamily point,
      chartBlockValue 3 ((curvePoint.chart, curvePoint.weight) :
        (Fin 6 → Fin 6 → ℝ) × (Fin 6 → ℝ)) selected ≤ v := by
    intro selected hactive
    have hcard := ((mem_chartArgmaxFamily_iff point selected).mp hactive).1
    obtain ⟨ha, htight, hflat⟩ := shareFlat_witness crux hdata hfloor hactive dt (hshare selected hactive)
    have hbound := chartBlockValue_affineChartPoint_le crux h dt step hscale hatom hunit hweight
      hfloor hcard (hactiveValue selected hactive) _ ha htight hflat
    rw [hdeficit, zero_div, sub_zero] at hbound
    exact hbound
  have hmovingLt : chartBlockValue 3 ((curvePoint.chart, curvePoint.weight) :
      (Fin 6 → Fin 6 → ℝ) × (Fin 6 → ℝ)) moving < v := by
    have hcard := ((mem_chartArgmaxFamily_iff point moving).mp hmoving).1
    obtain ⟨ha, htight, hflat⟩ := shareFlat_witness crux hdata hfloor hmoving dt (hshare moving hmoving)
    have hmotion' := shareFlat_motion crux hdata hfloor hmoving dt step hstepNe hscale hmotion
    have hbound := chartBlockValue_affineChartPoint_lt crux h dt step hscale hatom hunit hweight
      hfloor hcard (hactiveValue moving hmoving) _ ha htight hflat hmotion'
    rw [hdeficit, zero_div, sub_zero] at hbound
    exact hbound
  have hinactiveLt : ∀ selected : Finset (Fin 6), selected.card = 3 →
      selected ∉ chartArgmaxFamily point →
      chartBlockValue 3 ((curvePoint.chart, curvePoint.weight) :
        (Fin 6 → Fin 6 → ℝ) × (Fin 6 → ℝ)) selected < v := by
    intro selected hcard hnot
    have hlt := chartBlockValue_lt_chartObjective_of_notMem_chartArgmaxFamily point hcard hnot
    rw [hconfig]
    exact hinactive selected ((mem_chartCandidates_iff 6 3 selected).mpr hcard) hlt
  -- the objective at the curve point is exactly the value
  have hle : chartObjective curvePoint ≤ v := by
    refine chartObjective_le_of_forall_chartBlockValue_le curvePoint v fun selected hcard => ?_
    by_cases hactive : selected ∈ chartArgmaxFamily point
    · exact hactiveLe selected hactive
    · exact (hinactiveLt selected hcard hactive).le
  have hobj : chartObjective curvePoint = v :=
    le_antisymm hle (crux.isChartMinimiser curvePoint)
  -- the curve point is a crux with a smaller argmax family
  obtain ⟨crux', hcrux'⟩ := exists_sixThreeCrux_of_chartPoint curvePoint hweight
    (fun other => by rw [hobj]; exact crux.isChartMinimiser other)
    (by rw [hobj]; exact crux.hasNegativeChartValue)
  have hfloor' := crux'.six_le_card_chartArgmaxFamily
  rw [hcrux'] at hfloor'
  have hsubset : chartArgmaxFamily curvePoint ⊆ (chartArgmaxFamily point).erase moving := by
    intro selected hmem
    obtain ⟨hcard, hge⟩ := (mem_chartArgmaxFamily_iff curvePoint selected).mp hmem
    rw [hobj] at hge
    rw [Finset.mem_erase]
    refine ⟨?_, ?_⟩
    · rintro rfl
      exact absurd hge (not_le.mpr hmovingLt)
    · by_contra hnot
      exact absurd hge (not_le.mpr (hinactiveLt selected hcard hnot))
  have hcardLe := Finset.card_le_card hsubset
  rw [Finset.card_erase_of_mem hmoving, hsix] at hcardLe
  omega

/-- **At a crux with six active triples, every share-flat direction has zero weight sum and zero
motion at every active triple.** -/
theorem SixThreeCrux.shareFlat_sum_eq_zero_and_motion_eq_zero_of_card_eq_six (crux : SixThreeCrux)
    {multiplier : Finset (Fin 6) → ℝ} {selection : Finset (Fin 6) → Fin 6 → ℝ}
    (hdata : IsChartStationaryData 3 (chartPointOfDesign crux.design).chart
      (chartPointOfDesign crux.design).weight (chartObjective (chartPointOfDesign crux.design))
      (chartArgmaxFamily (chartPointOfDesign crux.design)) (id : Finset (Fin 6) → Finset (Fin 6))
      multiplier selection)
    (hsix : (chartArgmaxFamily (chartPointOfDesign crux.design)).card = 6)
    (dt : Fin 6 → ℝ)
    (hshare : ∀ selected ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      ∑ atomIndex, dt atomIndex
        * ((chartPointOfDesign crux.design).chart *ᵥ selection selected) atomIndex ^ 2
        / (crux.design.weight atomIndex + chartObjective (chartPointOfDesign crux.design)) = 0) :
    ∑ atomIndex, dt atomIndex = 0 ∧
    ∀ selected ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      (chartPointOfDesign crux.design).chart *ᵥ (fun atomIndex =>
        dt atomIndex / (crux.design.weight atomIndex + chartObjective (chartPointOfDesign crux.design))
          * ((chartPointOfDesign crux.design).chart *ᵥ selection selected) atomIndex) = 0 := by
  have hsum : ∑ atomIndex, dt atomIndex = 0 := by
    by_contra hne
    exact crux.false_of_shareFlat_of_sum_ne_zero hdata dt hne hshare
  refine ⟨hsum, fun selected hactive => ?_⟩
  by_contra hmotion
  exact crux.false_of_shareFlat_of_motion_of_card_eq_six hdata hsix dt hsum hshare hactive hmotion

end Gtz
