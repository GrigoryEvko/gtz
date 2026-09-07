/-
# The affine descent: a multiplier-free second-order kill at every count

The level-shifted design of a crux has atoms `a~_c = g_c / sqrt(w_c / t_c)`, with
`w_c = t_c + v` and `v < 0` the chart objective, and the frame operator
`sum_c w_c a~_c a~_c^T = 1`. A triple `T` is at or above the level iff
`sum_{c in T} a~_c a~_c^T >= 1`.

Rescale the atoms by `p_c > 0` and put frame weights `r_c > 0`. The block of `T` is
`M_T(p, r) = sum_{c in T} p_c A_c - sum_c r_c A_c`, LINEAR in `(p, r)`. The chart point of the
rescaled design has weights `t'_c = r_c / p_c - v`. When the total `sum_c r_c / p_c` is below
`sum_c w_c`, the lift `t'' = t' + delta` with `delta > 0` lands in the simplex, and a
dominating triple at `t''` gives a STRICTLY positive definite block `M_T(p, r)`.

Along `p_c = 1 + step * alpha_c`, `r_c = w_c (1 + 2 step h_c)` with `alpha_c = 2 h_c - dt_c / w_c`,
a pair `(h, dt)` that is FLAT at every active triple keeps `a_T^T M_T a_T = 0` for the tight
vector `a_T` of that triple, for every `step`. The active blocks are never strictly positive
definite. The weight total drifts by `-step^2 q + O(step^3)`,
`q = 2 h^T dt - sum_c dt_c^2 / w_c`, so `q > 0` gives a deficit and a contradiction with the
global minimality of the crux. No multiplier, no eigenvalue expansion and no rank condition
enter the argument.

This module:

* `affineChart` is the chart point of the rescaled design in closed form, the projector onto
  the range of `diag(sqrt(1 + 2 step h)) V0`;
* `dotProduct_blockForm_le` is the one inequality: at a probe `u` with `B^T u = G a` the block
  form is at most the design quadratic, by a termwise arithmetic-geometric mean;
* `SixThreeCrux.false_of_affineFlatPair` is the kill;
* `AffineDescentLawSixThree` is the Prop, and `gtzWeighted_six_three_of_affineDescentLaw`
  proves the target from it.

Measured at 256 bits (`scratchpad/fakecrux/qcoord_affine.jl`): the closed form of the chart
agrees with the whitened design to `3e-77`, every active block stays at or below the level
along the unlifted curve to `5e-76`, and the lifted active objective is below the level at
every one of the 179 stationary data of counts four to nine that carry a flat pair with
`q > 0`, at four values of the step.
-/
import Gtz.Quantitative.SixThreeCrux
import Gtz.Quantitative.ChartSecondOrderStep
import Gtz.Wave.CruxNoFloorAtom

namespace Gtz

open Matrix Filter Topology

variable {size rank : ℕ}

/-! ## One small helper -/

/-- The compression of a difference is the difference of the compressions. -/
theorem submatrix_sub_eq {m n l o : Type*} (A B : Matrix m n ℝ) (rowMap : l → m)
    (colMap : o → n) :
    (A - B).submatrix rowMap colMap = A.submatrix rowMap colMap - B.submatrix rowMap colMap := by
  ext row col
  rfl

/-! ## The one inequality -/

/-- **The block form at the transported probe is at most the design quadratic.**  With `G`
invertible, `B` square, positive block weights `wt`, and a probe `u` that solves `Bᵀ u = G a`,
the Rayleigh form of `B G⁻¹ Bᵀ - diag wt` at `u` is at most `Σ_i (B a)_i² / wt_i - aᵀ G a`.
The proof is the termwise bound `2 u_i (B a)_i ≤ wt_i u_i² + (B a)_i² / wt_i`. -/
theorem dotProduct_blockForm_le (G : Matrix (Fin rank) (Fin rank) ℝ) (hunit : IsUnit G.det)
    (B : Matrix (Fin rank) (Fin rank) ℝ) (wt : Fin rank → ℝ) (hwt : ∀ index, 0 < wt index)
    (a u : Fin rank → ℝ) (hsolve : Bᵀ *ᵥ u = G *ᵥ a) :
    u ⬝ᵥ ((B * G⁻¹ * Bᵀ - Matrix.diagonal wt) *ᵥ u)
      ≤ ∑ index, (B *ᵥ a) index ^ 2 / wt index - a ⬝ᵥ (G *ᵥ a) := by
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
  have hterm : ∀ index, 2 * (u index * (B *ᵥ a) index)
      ≤ wt index * u index ^ 2 + (B *ᵥ a) index ^ 2 / wt index := by
    intro index
    have hpos := hwt index
    rw [← sub_nonneg]
    have hsq : 0 ≤ (wt index * u index - (B *ᵥ a) index) ^ 2 / wt index :=
      div_nonneg (sq_nonneg _) hpos.le
    have hexpand : wt index * u index ^ 2 + (B *ᵥ a) index ^ 2 / wt index
        - 2 * (u index * (B *ᵥ a) index)
        = (wt index * u index - (B *ᵥ a) index) ^ 2 / wt index := by
      field_simp
      ring
    rw [hexpand]
    exact hsq
  have hsum : 2 * (a ⬝ᵥ (G *ᵥ a))
      ≤ ∑ index, wt index * u index ^ 2 + ∑ index, (B *ᵥ a) index ^ 2 / wt index := by
    rw [hpair, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun index _ => hterm index
  rw [Matrix.sub_mulVec, dotProduct_sub, hfirst, hdiag]
  linarith

/-! ## The affine curve of designs -/

/-- `s_c = 1 + 2 step h_c`: the scale of the level-shifted frame weight of atom `c`. -/
def affineFrameScale (h : Fin size → ℝ) (step : ℝ) (atomIndex : Fin size) : ℝ :=
  1 + 2 * step * h atomIndex

/-- `p_c = s_c - step dt_c / w_c`: the scale of atom `c`. -/
noncomputable def affineAtomScale (h dt w : Fin size → ℝ) (step : ℝ) (atomIndex : Fin size) :
    ℝ :=
  affineFrameScale h step atomIndex - step * dt atomIndex / w atomIndex

/-- `D = diag(√s)`. -/
noncomputable def affineRoot (h : Fin size → ℝ) (step : ℝ) : Matrix (Fin size) (Fin size) ℝ :=
  Matrix.diagonal fun atomIndex => Real.sqrt (affineFrameScale h step atomIndex)

/-- `G = Vᵀ D D V`: the frame operator of the rescaled design. -/
noncomputable def affineFrameOperator (frame : Matrix (Fin size) (Fin rank) ℝ)
    (h : Fin size → ℝ) (step : ℝ) : Matrix (Fin rank) (Fin rank) ℝ :=
  frameᵀ * (affineRoot h step * affineRoot h step) * frame

/-- `P = D V G⁻¹ Vᵀ D`: the projector onto the range of `D V`. -/
noncomputable def affineChart (frame : Matrix (Fin size) (Fin rank) ℝ) (h : Fin size → ℝ)
    (step : ℝ) : Matrix (Fin size) (Fin size) ℝ :=
  affineRoot h step * frame * (affineFrameOperator frame h step)⁻¹ * frameᵀ * affineRoot h step

/-- `w'_c = w_c s_c / p_c`: the level-shifted weight of the rescaled design. -/
noncomputable def affineLevelWeight (h dt w : Fin size → ℝ) (step : ℝ) (atomIndex : Fin size) :
    ℝ :=
  w atomIndex * affineFrameScale h step atomIndex / affineAtomScale h dt w step atomIndex

/-- `t'_c = w'_c - v`: the raw chart weight. -/
noncomputable def affineRawWeight (h dt w : Fin size → ℝ) (v step : ℝ) (atomIndex : Fin size) :
    ℝ :=
  affineLevelWeight h dt w step atomIndex - v

/-- `δ = 1 - Σ t'`: the weight deficit of the raw chart weights. -/
noncomputable def affineDeficit (h dt w : Fin size → ℝ) (v step : ℝ) : ℝ :=
  1 - ∑ atomIndex, affineRawWeight h dt w v step atomIndex

/-- `t''_c = t'_c + δ / size`: the lifted chart weight, in the simplex. -/
noncomputable def affineWeight (h dt w : Fin size → ℝ) (v step : ℝ) (atomIndex : Fin size) :
    ℝ :=
  affineRawWeight h dt w v step atomIndex + affineDeficit h dt w v step / size

/-- `g(step) = Σ_c dt_c α_c / p_c` with `α_c = 2 h_c - dt_c / w_c`.  The deficit is
`step² g(step)`, and `g(0) = q`. -/
noncomputable def affineDriftDensity (h dt w : Fin size → ℝ) (step : ℝ) : ℝ :=
  ∑ atomIndex, dt atomIndex * (2 * h atomIndex - dt atomIndex / w atomIndex)
    / affineAtomScale h dt w step atomIndex

/-- The weight criterion `q(h, dt) = 2 hᵀ dt - Σ_c dt_c² / w_c`. -/
noncomputable def affineDrift (h dt w : Fin size → ℝ) : ℝ :=
  2 * ∑ atomIndex, h atomIndex * dt atomIndex - ∑ atomIndex, dt atomIndex ^ 2 / w atomIndex

@[simp]
theorem affineFrameScale_zero (h : Fin size → ℝ) (atomIndex : Fin size) :
    affineFrameScale h 0 atomIndex = 1 := by
  simp [affineFrameScale]

@[simp]
theorem affineAtomScale_zero (h dt w : Fin size → ℝ) (atomIndex : Fin size) :
    affineAtomScale h dt w 0 atomIndex = 1 := by
  simp [affineAtomScale]

theorem affineRoot_transpose (h : Fin size → ℝ) (step : ℝ) :
    (affineRoot h step)ᵀ = affineRoot h step :=
  Matrix.diagonal_transpose _

@[simp]
theorem affineRoot_zero (h : Fin size → ℝ) : affineRoot h 0 = 1 := by
  simp [affineRoot]

/-- `D D = diag(s)` when every scale is nonnegative. -/
theorem affineRoot_mul_self (h : Fin size → ℝ) (step : ℝ)
    (hscale : ∀ atomIndex, 0 ≤ affineFrameScale h step atomIndex) :
    affineRoot h step * affineRoot h step = Matrix.diagonal (affineFrameScale h step) := by
  rw [affineRoot, Matrix.diagonal_mul_diagonal]
  exact congrArg Matrix.diagonal (funext fun atomIndex => Real.mul_self_sqrt (hscale atomIndex))

theorem affineFrameOperator_transpose (frame : Matrix (Fin size) (Fin rank) ℝ)
    (h : Fin size → ℝ) (step : ℝ) :
    (affineFrameOperator frame h step)ᵀ = affineFrameOperator frame h step := by
  simp only [affineFrameOperator, Matrix.transpose_mul, Matrix.transpose_transpose,
    affineRoot_transpose, Matrix.mul_assoc]

@[simp]
theorem affineFrameOperator_zero (frame : Matrix (Fin size) (Fin rank) ℝ) (h : Fin size → ℝ)
    (hframe : frameᵀ * frame = 1) : affineFrameOperator frame h 0 = 1 := by
  simp [affineFrameOperator, hframe]

theorem affineChart_transpose (frame : Matrix (Fin size) (Fin rank) ℝ) (h : Fin size → ℝ)
    (step : ℝ) : (affineChart frame h step)ᵀ = affineChart frame h step := by
  simp only [affineChart, Matrix.transpose_mul, Matrix.transpose_transpose, affineRoot_transpose,
    Matrix.transpose_nonsing_inv, affineFrameOperator_transpose, Matrix.mul_assoc]

theorem affineChart_mul_self (frame : Matrix (Fin size) (Fin rank) ℝ) (h : Fin size → ℝ)
    (step : ℝ) (hunit : IsUnit (affineFrameOperator frame h step).det) :
    affineChart frame h step * affineChart frame h step = affineChart frame h step := by
  have hcycle : frameᵀ * affineRoot h step * (affineRoot h step * frame)
      = affineFrameOperator frame h step := by
    simp only [affineFrameOperator, Matrix.mul_assoc]
  calc affineChart frame h step * affineChart frame h step
      = affineRoot h step * frame * (affineFrameOperator frame h step)⁻¹
          * (frameᵀ * affineRoot h step * (affineRoot h step * frame))
          * (affineFrameOperator frame h step)⁻¹ * frameᵀ * affineRoot h step := by
        simp only [affineChart, Matrix.mul_assoc]
    _ = affineChart frame h step := by
        rw [hcycle, Matrix.mul_assoc _ (affineFrameOperator frame h step)⁻¹
          (affineFrameOperator frame h step), Matrix.nonsing_inv_mul _ hunit, Matrix.mul_one]
        rfl

theorem trace_affineChart (frame : Matrix (Fin size) (Fin rank) ℝ) (h : Fin size → ℝ)
    (step : ℝ) (hunit : IsUnit (affineFrameOperator frame h step).det) :
    Matrix.trace (affineChart frame h step) = (rank : ℝ) := by
  have hsplit : affineChart frame h step
      = (affineRoot h step * frame * (affineFrameOperator frame h step)⁻¹)
        * (frameᵀ * affineRoot h step) := by
    simp only [affineChart, Matrix.mul_assoc]
  rw [hsplit, Matrix.trace_mul_comm]
  have hcycle : frameᵀ * affineRoot h step
      * (affineRoot h step * frame * (affineFrameOperator frame h step)⁻¹)
      = affineFrameOperator frame h step * (affineFrameOperator frame h step)⁻¹ := by
    simp only [affineFrameOperator, Matrix.mul_assoc]
  rw [hcycle, Matrix.mul_nonsing_inv _ hunit, Matrix.trace_one, Fintype.card_fin]

theorem affineChart_zero (frame : Matrix (Fin size) (Fin rank) ℝ) (h : Fin size → ℝ)
    (hframe : frameᵀ * frame = 1) : affineChart frame h 0 = frame * frameᵀ := by
  simp [affineChart, hframe]

/-- The block of the chart along `pick` is `B G⁻¹ Bᵀ` with `B` the rows of `D V` along
`pick`. -/
theorem affineChart_submatrix (frame : Matrix (Fin size) (Fin rank) ℝ) (h : Fin size → ℝ)
    (step : ℝ) (pick : Fin rank → Fin size) :
    (affineChart frame h step).submatrix pick pick
      = (affineRoot h step * frame).submatrix pick id * (affineFrameOperator frame h step)⁻¹
        * ((affineRoot h step * frame).submatrix pick id)ᵀ := by
  have hsplit : affineChart frame h step
      = affineRoot h step * frame
        * ((affineFrameOperator frame h step)⁻¹ * (affineRoot h step * frame)ᵀ) := by
    simp only [affineChart, Matrix.transpose_mul, affineRoot_transpose, Matrix.mul_assoc]
  rw [hsplit, Matrix.submatrix_mul _ _ pick id pick Function.bijective_id,
    Matrix.submatrix_mul _ _ id id pick Function.bijective_id, Matrix.submatrix_id_id,
    Matrix.transpose_submatrix, Matrix.mul_assoc]

/-! ## The weights -/

theorem affineLevelWeight_zero (h dt w : Fin size → ℝ) (atomIndex : Fin size) :
    affineLevelWeight h dt w 0 atomIndex = w atomIndex := by
  simp [affineLevelWeight]

theorem sum_affineWeight (h dt w : Fin size → ℝ) (v step : ℝ) (hsize : (size : ℝ) ≠ 0) :
    ∑ atomIndex, affineWeight h dt w v step atomIndex = 1 := by
  simp only [affineWeight, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [mul_div_cancel₀ _ hsize, affineDeficit]
  ring

theorem affineDeficit_zero (h dt w : Fin size → ℝ) (v : ℝ)
    (hsum : ∑ atomIndex, w atomIndex = 1 + size * v) : affineDeficit h dt w v 0 = 0 := by
  simp only [affineDeficit, affineRawWeight, affineLevelWeight_zero, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum]
  ring

theorem affineWeight_zero (h dt w : Fin size → ℝ) (v : ℝ)
    (hsum : ∑ atomIndex, w atomIndex = 1 + size * v) (atomIndex : Fin size) :
    affineWeight h dt w v 0 atomIndex = w atomIndex - v := by
  simp [affineWeight, affineRawWeight, affineLevelWeight_zero, affineDeficit_zero h dt w v hsum]

/-- `w_c p_c = w_c s_c - step dt_c`: the cleared form of the atom scale. -/
theorem mul_affineAtomScale (h dt w : Fin size → ℝ) (step : ℝ) (atomIndex : Fin size)
    (hw : w atomIndex ≠ 0) :
    w atomIndex * affineAtomScale h dt w step atomIndex
      = w atomIndex * affineFrameScale h step atomIndex - step * dt atomIndex := by
  unfold affineAtomScale
  field_simp

/-- `1 - p_c = -step α_c`. -/
theorem one_sub_affineAtomScale (h dt w : Fin size → ℝ) (step : ℝ) (atomIndex : Fin size) :
    1 - affineAtomScale h dt w step atomIndex
      = -(step * (2 * h atomIndex - dt atomIndex / w atomIndex)) := by
  unfold affineAtomScale affineFrameScale
  ring

/-- `t'_c = w_c - v + step dt_c / p_c` exactly. -/
theorem affineRawWeight_eq (h dt w : Fin size → ℝ) (v step : ℝ) (atomIndex : Fin size)
    (hw : w atomIndex ≠ 0) (hscale : affineAtomScale h dt w step atomIndex ≠ 0) :
    affineRawWeight h dt w v step atomIndex
      = w atomIndex - v + step * dt atomIndex / affineAtomScale h dt w step atomIndex := by
  have hrel := mul_affineAtomScale h dt w step atomIndex hw
  have hnum : w atomIndex * affineFrameScale h step atomIndex
      = w atomIndex * affineAtomScale h dt w step atomIndex + step * dt atomIndex := by
    linarith
  unfold affineRawWeight affineLevelWeight
  rw [hnum, add_div, mul_div_assoc, div_self hscale, mul_one]
  ring

/-- **The deficit is `step² g(step)`.**  Needs `Σ dt = 0`, `Σ w = 1 + size v`, and nonzero
atom scales and weights. -/
theorem affineDeficit_eq (h dt w : Fin size → ℝ) (v step : ℝ)
    (hdt : ∑ atomIndex, dt atomIndex = 0) (hsum : ∑ atomIndex, w atomIndex = 1 + size * v)
    (hw : ∀ atomIndex, w atomIndex ≠ 0)
    (hscale : ∀ atomIndex, affineAtomScale h dt w step atomIndex ≠ 0) :
    affineDeficit h dt w v step = step ^ 2 * affineDriftDensity h dt w step := by
  have hterm : ∀ atomIndex, dt atomIndex / affineAtomScale h dt w step atomIndex - dt atomIndex
      = -(step * (dt atomIndex * (2 * h atomIndex - dt atomIndex / w atomIndex)
          / affineAtomScale h dt w step atomIndex)) := by
    intro atomIndex
    have hp := hscale atomIndex
    have hfactor : dt atomIndex / affineAtomScale h dt w step atomIndex - dt atomIndex
        = dt atomIndex * (1 - affineAtomScale h dt w step atomIndex)
          / affineAtomScale h dt w step atomIndex := by
      field_simp
      try ring
    rw [hfactor, one_sub_affineAtomScale]
    ring
  have hraw : ∑ atomIndex, affineRawWeight h dt w v step atomIndex
      = 1 + step * ∑ atomIndex, dt atomIndex / affineAtomScale h dt w step atomIndex := by
    rw [Finset.sum_congr rfl fun atomIndex _ =>
      affineRawWeight_eq h dt w v step atomIndex (hw atomIndex) (hscale atomIndex)]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_assoc, ← Finset.mul_sum]
    ring
  have hshift : ∑ atomIndex, dt atomIndex / affineAtomScale h dt w step atomIndex
      = -(step * affineDriftDensity h dt w step) := by
    have hsub : ∑ atomIndex, dt atomIndex / affineAtomScale h dt w step atomIndex
        = ∑ atomIndex, (dt atomIndex / affineAtomScale h dt w step atomIndex - dt atomIndex) := by
      rw [Finset.sum_sub_distrib, hdt, sub_zero]
    rw [hsub, Finset.sum_congr rfl fun atomIndex _ => hterm atomIndex, Finset.sum_neg_distrib,
      ← Finset.mul_sum, affineDriftDensity]
  rw [affineDeficit, hraw, hshift]
  ring

@[simp]
theorem affineDriftDensity_zero (h dt w : Fin size → ℝ) :
    affineDriftDensity h dt w 0 = affineDrift h dt w := by
  simp only [affineDriftDensity, affineAtomScale_zero, div_one, affineDrift, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun atomIndex _ => by ring

/-! ## The design quadratic of a block -/

/-- **The rows of `D V` along `pick` factor through the frame rows.** -/
theorem affineRoot_mul_frame_submatrix (frame : Matrix (Fin size) (Fin rank) ℝ)
    (h : Fin size → ℝ) (step : ℝ) (pick : Fin rank → Fin size) :
    (affineRoot h step * frame).submatrix pick id
      = Matrix.diagonal (fun index => Real.sqrt (affineFrameScale h step (pick index)))
        * frame.submatrix pick id := by
  ext row col
  simp [affineRoot, Matrix.mul_apply, Matrix.diagonal_apply, Finset.sum_ite_eq]

theorem det_affineRoot_mul_frame_submatrix_ne_zero (frame : Matrix (Fin size) (Fin rank) ℝ)
    (h : Fin size → ℝ) (step : ℝ) (pick : Fin rank → Fin size)
    (hscale : ∀ atomIndex, 0 < affineFrameScale h step atomIndex)
    (hframe : (frame.submatrix pick id).det ≠ 0) :
    ((affineRoot h step * frame).submatrix pick id).det ≠ 0 := by
  rw [affineRoot_mul_frame_submatrix, Matrix.det_mul, Matrix.det_diagonal]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun index _ =>
    (Real.sqrt_pos.mpr (hscale (pick index))).ne') hframe

/-- `(B a)_i = √s_{pick i} · (V a)_{pick i}`. -/
theorem affineRoot_mul_frame_submatrix_mulVec (frame : Matrix (Fin size) (Fin rank) ℝ)
    (h : Fin size → ℝ) (step : ℝ) (pick : Fin rank → Fin size) (a : Fin rank → ℝ)
    (index : Fin rank) :
    ((affineRoot h step * frame).submatrix pick id *ᵥ a) index
      = Real.sqrt (affineFrameScale h step (pick index)) * (frame *ᵥ a) (pick index) := by
  rw [affineRoot_mul_frame_submatrix, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
  rfl

/-- `aᵀ G a = Σ_c s_c (V a)_c²`. -/
theorem dotProduct_affineFrameOperator_mulVec (frame : Matrix (Fin size) (Fin rank) ℝ)
    (h : Fin size → ℝ) (step : ℝ)
    (hscale : ∀ atomIndex, 0 ≤ affineFrameScale h step atomIndex) (a : Fin rank → ℝ) :
    a ⬝ᵥ (affineFrameOperator frame h step *ᵥ a)
      = ∑ atomIndex, affineFrameScale h step atomIndex * (frame *ᵥ a) atomIndex ^ 2 := by
  rw [affineFrameOperator, affineRoot_mul_self h step hscale, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.transpose_transpose]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  exact Finset.sum_congr rfl fun atomIndex _ => by ring

/-! ## The frame of a design -/

/-- `(V a)_c = √t_c (g_c ⬝ a)` for the scaled frame of a design. -/
theorem scaledAtomRows_mulVec (design : WeightedDesign size rank) (a : Fin rank → ℝ)
    (atomIndex : Fin size) :
    (scaledAtomRows design *ᵥ a) atomIndex
      = Real.sqrt (design.weight atomIndex) * (design.atom atomIndex ⬝ᵥ a) := by
  simp only [Matrix.mulVec, dotProduct, scaledAtomRows, Matrix.of_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun coord _ => by ring

/-- `(V a)_c² = t_c (g_c ⬝ a)²`. -/
theorem scaledAtomRows_mulVec_sq (design : WeightedDesign size rank) (a : Fin rank → ℝ)
    (atomIndex : Fin size) :
    (scaledAtomRows design *ᵥ a) atomIndex ^ 2
      = design.weight atomIndex * (design.atom atomIndex ⬝ᵥ a) ^ 2 := by
  rw [scaledAtomRows_mulVec, mul_pow, Real.sq_sqrt (design.weight_pos atomIndex).le]

/-- The compressed gap of the chart point of a design, in the frame. -/
theorem chartPointGap_submatrix_eq (design : WeightedDesign size rank)
    (pick : Fin rank → Fin size) (hinj : Function.Injective pick) :
    (chartPointGap (chartPointOfDesign design)).submatrix pick pick
      = (scaledAtomRows design).submatrix pick id
          * ((scaledAtomRows design).submatrix pick id)ᵀ
        - Matrix.diagonal (fun index => design.weight (pick index)) := by
  ext row col
  simp only [chartPointGap, chartPointOfDesign, projectionOfDesign, Matrix.submatrix_apply,
    Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
    hinj.eq_iff, id]

/-- The rows of the scaled frame along an active triple are independent: a dependence gives a
probe with block form `-Σ t u²`, strictly below `v` times the probe norm when every shifted
weight `t_c + v` is positive, against a block value equal to `v`. -/
theorem det_scaledAtomRows_submatrix_ne_zero [Nonempty (Fin rank)]
    (design : WeightedDesign size rank) {selected : Finset (Fin size)}
    (hcard : selected.card = rank)
    (hfloor : ∀ atomIndex, 0 < design.weight atomIndex + chartObjective (chartPointOfDesign design))
    (hactive : chartBlockValue rank
        (((chartPointOfDesign design).chart, (chartPointOfDesign design).weight) :
          (Fin size → Fin size → ℝ) × (Fin size → ℝ)) selected
      = chartObjective (chartPointOfDesign design)) :
    ((scaledAtomRows design).submatrix (selected.orderEmbOfFin hcard) id).det ≠ 0 := by
  intro hdet
  set pick := selected.orderEmbOfFin hcard
  set v := chartObjective (chartPointOfDesign design)
  have hdetT : ((scaledAtomRows design).submatrix pick id)ᵀ.det = 0 := by
    rw [Matrix.det_transpose]; exact hdet
  obtain ⟨u, hu, hkernel⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
  have hform : u ⬝ᵥ ((chartPointGap (chartPointOfDesign design)).submatrix pick pick *ᵥ u)
      = - ∑ index, design.weight (pick index) * u index ^ 2 := by
    rw [chartPointGap_submatrix_eq design pick pick.injective, Matrix.sub_mulVec, dotProduct_sub,
      ← Matrix.mulVec_mulVec,
      hkernel, Matrix.mulVec_zero, dotProduct_zero, zero_sub]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun index _ => by ring)
  have hnormPos : 0 < u ⬝ᵥ u := dotProduct_self_pos_of_ne_zero hu
  have hbelow : - ∑ index, design.weight (pick index) * u index ^ 2 < v * (u ⬝ᵥ u) := by
    have hexpand : v * (u ⬝ᵥ u) = ∑ index, v * u index ^ 2 := by
      simp only [dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun index _ => by ring
    rw [hexpand, neg_lt_iff_pos_add', ← Finset.sum_add_distrib]
    have hnonneg : ∀ index ∈ Finset.univ,
        0 ≤ design.weight (pick index) * u index ^ 2 + v * u index ^ 2 := fun index _ => by
      have := hfloor (pick index)
      nlinarith [sq_nonneg (u index)]
    obtain ⟨index, hindex⟩ : ∃ index, u index ≠ 0 := by
      by_contra hall
      exact hu (funext fun index => by
        by_contra hne
        exact hall ⟨index, hne⟩)
    have hstrict : 0 < design.weight (pick index) * u index ^ 2 + v * u index ^ 2 := by
      have := hfloor (pick index)
      have hsq : 0 < u index ^ 2 := by positivity
      nlinarith
    exact Finset.sum_pos' hnonneg ⟨index, Finset.mem_univ _, hstrict⟩
  have hbound := lambdaMinMat_mul_dotProduct_self_le
    ((chartPointGap (chartPointOfDesign design)).submatrix pick pick) u
  rw [hform] at hbound
  rw [chartBlockValue_chartConfig (chartPointOfDesign design) hcard] at hactive
  have hlt : lambdaMinMat ((chartPointGap (chartPointOfDesign design)).submatrix pick pick) < v :=
    lt_of_mul_lt_mul_right (hbound.trans_lt hbelow) hnormPos.le
  exact absurd hactive hlt.ne

/-! ## The active block along the curve -/

/-- **The active block stays at or below the lifted level.**  For a triple with a tight and
flat witness `a`, the compressed gap block of the curve at `(P(step), t''(step))` has
`λ_min ≤ v - δ / size`, at every step with positive scales and an invertible frame
operator. -/
theorem lambdaMinMat_affineBlock_le [Nonempty (Fin rank)] (design : WeightedDesign size rank)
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
          * (design.atom atomIndex ⬝ᵥ a) ^ 2) :
    lambdaMinMat ((affineChart (scaledAtomRows design) h step
        - Matrix.diagonal (affineWeight h dt (fun c => design.weight c + v) v step)).submatrix
          (selected.orderEmbOfFin hcard) (selected.orderEmbOfFin hcard))
      ≤ v - affineDeficit h dt (fun c => design.weight c + v) v step / size := by
  set pick := selected.orderEmbOfFin hcard with hpickdef
  have hBdet : ((affineRoot h step * scaledAtomRows design).submatrix pick id).det ≠ 0 :=
    det_affineRoot_mul_frame_submatrix_ne_zero (scaledAtomRows design) h step pick hscale hframe
  have hBTunit : IsUnit ((affineRoot h step * scaledAtomRows design).submatrix pick id)ᵀ.det := by
    rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.mpr hBdet
  -- the probe: the solution of `Bᵀ u = G a`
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
  -- the block of the gap along `pick`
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
  -- the block form at the probe
  have hwt : ∀ index, 0 < affineLevelWeight h dt (fun c => design.weight c + v) step (pick index) :=
    fun index => by
      unfold affineLevelWeight
      exact div_pos (mul_pos (hw (pick index)) (hscale (pick index))) (hatom (pick index))
  have hform := dotProduct_blockForm_le (affineFrameOperator (scaledAtomRows design) h step) hunit
    ((affineRoot h step * scaledAtomRows design).submatrix pick id)
    (fun index => affineLevelWeight h dt (fun c => design.weight c + v) step (pick index)) hwt a u
    hsolve
  -- the design quadratic vanishes by tightness and flatness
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
  -- the Rayleigh bound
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
  have hle : lambdaMinMat ((affineChart (scaledAtomRows design) h step
      - Matrix.diagonal (affineWeight h dt (fun c => design.weight c + v) v step)).submatrix
        pick pick) * (u ⬝ᵥ u)
      ≤ (v - affineDeficit h dt (fun c => design.weight c + v) v step / size) * (u ⬝ᵥ u) := by
    linarith
  exact le_of_mul_le_mul_right hle hnormPos

/-! ## The curve is continuous at the crux -/

theorem continuous_affineFrameScale (h : Fin size → ℝ) (atomIndex : Fin size) :
    Continuous fun step => affineFrameScale h step atomIndex := by
  unfold affineFrameScale
  fun_prop

theorem continuous_affineRoot (h : Fin size → ℝ) : Continuous fun step => affineRoot h step := by
  unfold affineRoot
  refine Continuous.matrix_diagonal (continuous_pi fun atomIndex => ?_)
  exact Real.continuous_sqrt.comp (continuous_affineFrameScale h atomIndex)

theorem continuous_affineFrameOperator (frame : Matrix (Fin size) (Fin rank) ℝ)
    (h : Fin size → ℝ) : Continuous fun step => affineFrameOperator frame h step := by
  unfold affineFrameOperator
  exact (continuous_const.matrix_mul
    ((continuous_affineRoot h).matrix_mul (continuous_affineRoot h))).matrix_mul continuous_const

theorem continuousAt_affineFrameOperator_inv (frame : Matrix (Fin size) (Fin rank) ℝ)
    (h : Fin size → ℝ) (hframe : frameᵀ * frame = 1) :
    ContinuousAt (fun step => (affineFrameOperator frame h step)⁻¹) 0 := by
  have hdet : ContinuousAt (Ring.inverse : ℝ → ℝ) (affineFrameOperator frame h 0).det := by
    rw [Ring.inverse_eq_inv', affineFrameOperator_zero frame h hframe, Matrix.det_one]
    exact continuousAt_inv₀ one_ne_zero
  exact (continuousAt_matrix_inv _ hdet).comp (continuous_affineFrameOperator frame h).continuousAt

theorem continuousAt_affineChart (frame : Matrix (Fin size) (Fin rank) ℝ) (h : Fin size → ℝ)
    (hframe : frameᵀ * frame = 1) : ContinuousAt (fun step => affineChart frame h step) 0 := by
  have hform : (fun step => affineChart frame h step)
      = fun step => affineRoot h step
        * (frame * (affineFrameOperator frame h step)⁻¹ * frameᵀ * affineRoot h step) := by
    funext step
    simp only [affineChart, Matrix.mul_assoc]
  have hsandwich : Continuous fun inner : Matrix (Fin rank) (Fin rank) ℝ =>
      frame * inner * frameᵀ :=
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  have hmiddle : ContinuousAt (fun step => frame * (affineFrameOperator frame h step)⁻¹ * frameᵀ) 0 :=
    hsandwich.continuousAt.comp (continuousAt_affineFrameOperator_inv frame h hframe)
  have hroot : ContinuousAt (fun step => affineRoot h step) 0 := (continuous_affineRoot h).continuousAt
  rw [hform]
  exact hroot.mul (hmiddle.mul hroot)

theorem continuousAt_affineAtomScale (h dt w : Fin size → ℝ) (atomIndex : Fin size) :
    ContinuousAt (fun step => affineAtomScale h dt w step atomIndex) 0 := by
  unfold affineAtomScale
  exact ((continuous_affineFrameScale h atomIndex).sub (by fun_prop)).continuousAt

theorem continuousAt_affineLevelWeight (h dt w : Fin size → ℝ) (atomIndex : Fin size) :
    ContinuousAt (fun step => affineLevelWeight h dt w step atomIndex) 0 := by
  unfold affineLevelWeight
  refine ContinuousAt.div
    (continuous_const.mul (continuous_affineFrameScale h atomIndex)).continuousAt
    (continuousAt_affineAtomScale h dt w atomIndex) ?_
  simp

theorem continuousAt_affineWeight (h dt w : Fin size → ℝ) (v : ℝ) (atomIndex : Fin size) :
    ContinuousAt (fun step => affineWeight h dt w v step atomIndex) 0 := by
  unfold affineWeight affineDeficit affineRawWeight
  refine ((continuousAt_affineLevelWeight h dt w atomIndex).sub continuousAt_const).add ?_
  refine (continuousAt_const.sub ?_).div_const _
  exact tendsto_finsetSum _ fun index _ =>
    (continuousAt_affineLevelWeight h dt w index).sub continuousAt_const

theorem continuousAt_affineDriftDensity (h dt w : Fin size → ℝ) :
    ContinuousAt (fun step => affineDriftDensity h dt w step) 0 := by
  unfold affineDriftDensity
  refine tendsto_finsetSum _ fun atomIndex _ => ?_
  refine ContinuousAt.div continuousAt_const (continuousAt_affineAtomScale h dt w atomIndex) ?_
  simp

/-- The configuration curve `(P(step), t''(step))` in the chart domain's raw coordinates. -/
noncomputable def affineConfig (design : WeightedDesign size rank) (h dt : Fin size → ℝ)
    (v step : ℝ) : (Fin size → Fin size → ℝ) × (Fin size → ℝ) :=
  (affineChart (scaledAtomRows design) h step,
    affineWeight h dt (fun c => design.weight c + v) v step)

theorem continuousAt_affineConfig (design : WeightedDesign size rank) (h dt : Fin size → ℝ)
    (v : ℝ) : ContinuousAt (affineConfig design h dt v) 0 := by
  unfold affineConfig
  refine ContinuousAt.prodMk ?_ (continuousAt_pi.mpr fun atomIndex => ?_)
  · exact continuousAt_affineChart _ h (transpose_mul_scaledAtomRows design)
  · exact continuousAt_affineWeight h dt _ v atomIndex

theorem affineConfig_zero (design : WeightedDesign size rank) (h dt : Fin size → ℝ) (v : ℝ)
    (hsum : ∑ atomIndex, (design.weight atomIndex + v) = 1 + size * v) :
    affineConfig design h dt v 0
      = ((chartPointOfDesign design).chart, (chartPointOfDesign design).weight) := by
  unfold affineConfig
  refine Prod.ext ?_ ?_
  · show affineChart (scaledAtomRows design) h 0 = projectionOfDesign design
    rw [affineChart_zero _ h (transpose_mul_scaledAtomRows design)]
    rfl
  · funext atomIndex
    show affineWeight h dt _ _ 0 atomIndex = design.weight atomIndex
    rw [affineWeight_zero _ _ _ _ hsum]
    ring

/-! ## The kill -/

/-- The sum of the shifted weights of a design at its objective. -/
theorem sum_weight_add_chartObjective [Nonempty (Fin rank)] (design : WeightedDesign size rank) :
    ∑ atomIndex, (design.weight atomIndex + chartObjective (chartPointOfDesign design))
      = 1 + size * chartObjective (chartPointOfDesign design) := by
  rw [Finset.sum_add_distrib, design.weight_sum_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

/-- **THE AFFINE FLAT-PAIR KILL.**  A crux admits no pair `(h, dt)` with `Σ dt = 0` and
`q(h, dt) > 0` that is flat, with a tight witness, at every triple at the value. -/
theorem SixThreeCrux.false_of_affineFlatPair (crux : SixThreeCrux) (h dt : Fin 6 → ℝ)
    (hdt : ∑ atomIndex, dt atomIndex = 0)
    (hq : 0 < affineDrift h dt
      (fun c => crux.design.weight c + chartObjective (chartPointOfDesign crux.design)))
    (hactive : ∀ selected : Finset (Fin 6), selected.card = 3 →
      chartBlockValue 3 (((chartPointOfDesign crux.design).chart,
          (chartPointOfDesign crux.design).weight) : (Fin 6 → Fin 6 → ℝ) × (Fin 6 → ℝ)) selected
        = chartObjective (chartPointOfDesign crux.design) →
      ∃ a : Fin 3 → ℝ, a ≠ 0 ∧
        (∑ atomIndex ∈ selected, crux.design.weight atomIndex
            / (crux.design.weight atomIndex + chartObjective (chartPointOfDesign crux.design))
            * (crux.design.atom atomIndex ⬝ᵥ a) ^ 2
          = ∑ atomIndex, crux.design.weight atomIndex * (crux.design.atom atomIndex ⬝ᵥ a) ^ 2) ∧
        (∑ atomIndex ∈ selected, (2 * h atomIndex - dt atomIndex
              / (crux.design.weight atomIndex + chartObjective (chartPointOfDesign crux.design)))
            * (crux.design.weight atomIndex
              / (crux.design.weight atomIndex + chartObjective (chartPointOfDesign crux.design)))
            * (crux.design.atom atomIndex ⬝ᵥ a) ^ 2
          = ∑ atomIndex, 2 * h atomIndex * crux.design.weight atomIndex
              * (crux.design.atom atomIndex ⬝ᵥ a) ^ 2)) : False := by
  set design := crux.design with hdesign
  set point := chartPointOfDesign design with hpoint
  set v := chartObjective point with hv
  set w : Fin 6 → ℝ := fun c => design.weight c + v with hwdef
  -- the strict floor: every shifted weight is positive
  obtain ⟨multiplier, selection, hdata⟩ := crux.exists_multiplier_isChartStationaryData
  have hfloor : ∀ atomIndex, 0 < design.weight atomIndex + v := fun atomIndex =>
    crux.weight_add_value_pos hdata atomIndex
  have hwne : ∀ atomIndex, w atomIndex ≠ 0 := fun atomIndex => (hfloor atomIndex).ne'
  have hwsum : ∑ atomIndex, w atomIndex = 1 + (6 : ℕ) * v := sum_weight_add_chartObjective design
  set frame := scaledAtomRows design with hframe
  have hparseval : frameᵀ * frame = 1 := transpose_mul_scaledAtomRows design
  -- the eventual facts along the curve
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
  have hevWeight : ∀ᶠ step in 𝓝 (0 : ℝ), ∀ atomIndex, 0 ≤ affineWeight h dt w v step atomIndex := by
    rw [Filter.eventually_all]
    intro atomIndex
    have hcont := continuousAt_affineWeight h dt w v atomIndex
    rw [ContinuousAt, affineWeight_zero h dt w v hwsum] at hcont
    have hpos : (0 : ℝ) < w atomIndex - v := by
      simp only [hwdef]
      linarith [design.weight_pos atomIndex]
    exact (hcont.eventually_const_lt hpos).mono fun step hstep => hstep.le
  have hevDrift : ∀ᶠ step in 𝓝 (0 : ℝ), 0 < affineDriftDensity h dt w step := by
    have hcont := continuousAt_affineDriftDensity h dt w
    rw [ContinuousAt, affineDriftDensity_zero] at hcont
    exact hcont.eventually_const_lt hq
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
  have hev := ((((hevScale.and hevAtom).and hevUnit).and hevWeight).and hevDrift).and hevInactive
  obtain ⟨radius, hradius, hball⟩ := Metric.eventually_nhds_iff.mp hev
  set step := radius / 2 with hstep
  have hstepNe : step ≠ 0 := by positivity
  have hnear : dist step 0 < radius := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    linarith
  obtain ⟨⟨⟨⟨⟨hscale, hatom⟩, hunit⟩, hweight⟩, hdrift⟩, hinactive⟩ := hball hnear
  -- the deficit is positive
  have hdeficit : 0 < affineDeficit h dt w v step := by
    rw [affineDeficit_eq h dt w v step hdt hwsum hwne fun atomIndex => (hatom atomIndex).ne']
    exact mul_pos (pow_pos (by positivity) 2) hdrift
  -- the chart point of the curve
  let curvePoint : ChartPoint 6 3 :=
    { chart := affineChart frame h step
      weight := affineWeight h dt w v step
      isSymmetric := affineChart_transpose frame h step
      isIdempotent := affineChart_mul_self frame h step hunit
      hasTraceRank := trace_affineChart frame h step hunit
      weight_nonneg := hweight
      weight_sum_one := sum_affineWeight h dt w v step (by norm_num) }
  have hconfig : ((curvePoint.chart, curvePoint.weight) :
      (Fin 6 → Fin 6 → ℝ) × (Fin 6 → ℝ)) = affineConfig design h dt v step := rfl
  -- every block of the curve point is strictly below the value
  have hbelow : chartObjective curvePoint < v := by
    rw [chartObjective, chartObjectiveRaw, Finset.sup'_lt_iff]
    intro selected hselected
    have hcard : selected.card = 3 := (mem_chartCandidates_iff 6 3 selected).mp hselected
    rcases eq_or_lt_of_le (chartBlockValue_le_chartObjective point hcard) with hequal | hlt
    · -- an active triple: the tight and flat witness bounds the block by `v - δ / 6`
      obtain ⟨a, ha, htight, hflat⟩ := hactive selected hcard hequal
      have hframeDet := det_scaledAtomRows_submatrix_ne_zero design hcard hfloor hequal
      have hbound := lambdaMinMat_affineBlock_le design h dt v step hcard hfloor hscale hatom hunit
        hframeDet a ha htight hflat
      have hpos : 0 < affineDeficit h dt (fun c => design.weight c + v) v step / ((6 : ℕ) : ℝ) :=
        div_pos hdeficit (by norm_num)
      rw [chartBlockValue_chartConfig curvePoint hcard]
      change lambdaMinMat ((affineChart (scaledAtomRows design) h step
        - Matrix.diagonal (affineWeight h dt (fun c => design.weight c + v) v step)).submatrix
          (selected.orderEmbOfFin hcard) (selected.orderEmbOfFin hcard)) < v
      linarith
    · rw [hconfig]
      exact hinactive selected hselected hlt
  exact absurd (crux.isChartMinimiser curvePoint) (not_le.mpr hbelow)

/-- **THE AFFINE DESCENT LAW.**  At every crux there is a pair `(h, dt)` with `Σ dt = 0` and
`q(h, dt) = 2 hᵀ dt - Σ dt_c² / w_c > 0` that is flat at every triple at the value, with a
tight witness of that triple.  Measured: such a pair exists at 179 of 248 stationary data of
counts four to nine, at every datum of counts four and five, and at 70 of 75 data of count
six, the five exceptions being one symmetric orbit with an exact leak kernel and `q = 0`. -/
def AffineDescentLawSixThree : Prop :=
  ∀ crux : SixThreeCrux, ∃ h dt : Fin 6 → ℝ,
    ∑ atomIndex, dt atomIndex = 0 ∧
    0 < affineDrift h dt
      (fun c => crux.design.weight c + chartObjective (chartPointOfDesign crux.design)) ∧
    ∀ selected : Finset (Fin 6), selected.card = 3 →
      chartBlockValue 3 (((chartPointOfDesign crux.design).chart,
          (chartPointOfDesign crux.design).weight) : (Fin 6 → Fin 6 → ℝ) × (Fin 6 → ℝ)) selected
        = chartObjective (chartPointOfDesign crux.design) →
      ∃ a : Fin 3 → ℝ, a ≠ 0 ∧
        (∑ atomIndex ∈ selected, crux.design.weight atomIndex
            / (crux.design.weight atomIndex + chartObjective (chartPointOfDesign crux.design))
            * (crux.design.atom atomIndex ⬝ᵥ a) ^ 2
          = ∑ atomIndex, crux.design.weight atomIndex * (crux.design.atom atomIndex ⬝ᵥ a) ^ 2) ∧
        (∑ atomIndex ∈ selected, (2 * h atomIndex - dt atomIndex
              / (crux.design.weight atomIndex + chartObjective (chartPointOfDesign crux.design)))
            * (crux.design.weight atomIndex
              / (crux.design.weight atomIndex + chartObjective (chartPointOfDesign crux.design)))
            * (crux.design.atom atomIndex ⬝ᵥ a) ^ 2
          = ∑ atomIndex, 2 * h atomIndex * crux.design.weight atomIndex
              * (crux.design.atom atomIndex ⬝ᵥ a) ^ 2)

/-- The affine descent law kills every crux. -/
theorem isEmpty_sixThreeCrux_of_affineDescentLaw (hlaw : AffineDescentLawSixThree) :
    IsEmpty SixThreeCrux :=
  ⟨fun crux => by
    obtain ⟨h, dt, hdt, hq, hactive⟩ := hlaw crux
    exact crux.false_of_affineFlatPair h dt hdt hq hactive⟩

/-- **The target from the affine descent law.** -/
theorem gtzWeighted_six_three_of_affineDescentLaw (hlaw : AffineDescentLawSixThree) :
    GtzWeighted 6 3 :=
  gtzWeighted_six_three_of_isEmpty_sixThreeCrux (isEmpty_sixThreeCrux_of_affineDescentLaw hlaw)

end Gtz
