/-
# The assembly quadric of a crux is regular

Let `W` be the scaled frame of a `(6,3)` crux, with rows `w_c`, chart `P = W Wᵀ` and `Wᵀ W = 1`.
Let `t` be the weights, `v < 0` the chart value and `s_c = t_c + v` the level weights.  The kernel
has ONE symmetric matrix `N` with `w_cᵀ N w_c = s_c / 6` at each label `c` at most
(`Gtz.SixThreeCrux.eq_of_forall_row_form_eq`).  This module proves that `N` is regular, at each
number of the argmax triples: `Gtz.SixThreeCrux.hasRegularAssemblyQuadric`.

## The proof

Let `N n = 0` with `n ≠ 0`.

1. The six dyads `w_c w_cᵀ` are a basis of the symmetric matrices
   (`Gtz.SixThreeCrux.span_veronese_eq_symmetricSubmodule`).  Then
   `n nᵀ = Σ_c coord_c w_c w_cᵀ` for some coordinates.
2. `Σ_c s_c coord_c = 6 tr(N n nᵀ) = 0`.
3. Move the weights along `dt_c = s_c coord_c` on the share ray of
   `Gtz/Wave/ShareFlatExclusion.lean`.  The frame rows become `√(1 + ε coord_c) w_c`, the frame
   operator becomes `G = 1 + ε n nᵀ`, the level weights become `s_c (1 + ε coord_c)`, and the
   weights become `t_c + ε dt_c`.
4. For an argmax triple `T` with the tight direction `y` and the tight vector `a = Wᵀ y`, the
   probe `y_c / √(1 + ε coord_c)` has the Rayleigh value `v - ε (n ⬝ b)² (1 + ε |n|²) / |probe|²`
   with `b = G⁻¹ a`.  The block of `T` stays at or below `v`, and it is strictly below `v`
   when `n ⬝ a ≠ 0`.  The blocks out of the argmax family stay below `v` for a small step.
5. The moved point is a global minimiser with positive weights.  Then it is the chart point of a
   crux.  Each argmax triple of the moved crux is an argmax triple `T` of the crux with
   `n ⬝ a_T = 0`, and the probe of step 4 is a tight vector of `T` at the moved crux.
6. The vector `ζ = D W n` (`D` the diagonal of the square roots) is in the range of the moved
   chart, and `ζ ⬝ P' y' = n ⬝ G a_T = 0` at each argmax triple of the moved crux.  The span
   theorem of the kernel at the moved crux (`Gtz.SixThreeCrux.normal_eq_zero_of_forall_perp`)
   gives `ζ = 0`.  But `ζ ⬝ ζ = n ⬝ G n > 0`.

## What is here

* `Gtz.SixThreeCrux.hasRegularAssemblyQuadric`, `Gtz.regularAssemblyQuadricLawSeven`,
  `Gtz.SixThreeCrux.hasPositiveSpan`: the three forms of the statement, with no hypothesis.
* `Gtz.SixThreeCrux.five_add_degreeDeficit_lt_card`,
  `Gtz.SixThreeCrux.five_add_dualDegreeDeficit_lt_card`,
  `Gtz.SixThreeCrux.degreeLaw_of_card_eq_seven`: the degree laws with no hypothesis.
* `Gtz.SixThreeCrux.exists_slopePair_pos`, `Gtz.SixThreeCrux.exists_slopePair_neg`: the two-sign
  law of a normal and a kernel vector.
* `Gtz.SixThreeCrux.four_le_card_filter_normal_ne_zero`,
  `Gtz.SixThreeCrux.four_le_card_filter_kernelVec_ne_zero`: the four-off law and its dual form.
* `Gtz.SixThreeCrux.shift_eq_zero_of_nonneg_of_trace_eq_zero`: the interior theorem.  A symmetric
  matrix `R` with `a_T ⬝ R a_T ≥ 0` at each tight vector and `tr(N R) = 0` is zero.

## The tools from the kernel

The moved point is the share ray of `Gtz/Wave/ShareFlatExclusion.lean`
(`Gtz.affineChartPoint` with `h = Gtz.shareDirection dt w`).  The radius of the ray is
`Gtz.SixThreeCrux.exists_radius_affineCurve`.  The model of the moved crux is
`Gtz.SixThreeCrux.false_of_shareFlat_of_motion_of_card_eq_six`.  This module adds the divided
probe at a triple with a positive slope, the tight vector of the moved point, and the use of the
span theorem at the moved crux.

Each statement is about `Gtz.SixThreeCrux`.  If the cell `(6,3)` holds, no crux exists and each
statement is empty.
-/
import Mathlib
import Gtz.Quantitative.ComplexVeroneseDichotomy
import Gtz.Wave.FlatWeightExclusion
import Gtz.Wave.ShareFlatExclusion
import Gtz.Wave.GordanDescent

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

namespace MovedCrux

variable {size rank : ℕ}

/-! ## Small tools -/

/-- The pairing of an image vector with a second vector moves the matrix to the second vector. -/
theorem mulVec_dotProduct_eq {rows cols : ℕ} (map : Matrix (Fin rows) (Fin cols) ℝ)
    (vec : Fin cols → ℝ) (other : Fin rows → ℝ) :
    (map *ᵥ vec) ⬝ᵥ other = vec ⬝ᵥ (mapᵀ *ᵥ other) := by
  rw [dotProduct_comm (map *ᵥ vec) other, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  exact dotProduct_comm _ _

/-- A probe with support in the selection gives an upper bound of the block value. -/
theorem chartBlockValue_le_of_probe [Nonempty (Fin rank)] (point : ChartPoint size rank)
    {selected : Finset (Fin size)} (hcard : selected.card = rank) {probe : Fin size → ℝ}
    (hsupport : ∀ atomIndex : Fin size, atomIndex ∉ selected → probe atomIndex = 0)
    (hpos : 0 < probe ⬝ᵥ probe) {level : ℝ}
    (hle : probe ⬝ᵥ (chartStationaryGap point.chart point.weight *ᵥ probe)
      ≤ level * (probe ⬝ᵥ probe)) :
    chartBlockValue rank
        ((point.chart, point.weight) : (Fin size → Fin size → ℝ) × (Fin size → ℝ)) selected
      ≤ level := by
  have hdominates := chartBlockDominatesAtValue_of_le_chartBlockValue point hcard le_rfl probe
    hsupport
  exact le_of_mul_le_mul_right (hdominates.trans hle) hpos

/-- A probe with support in the selection and a strict Rayleigh bound gives a strict upper bound
of the block value. -/
theorem chartBlockValue_lt_of_probe [Nonempty (Fin rank)] (point : ChartPoint size rank)
    {selected : Finset (Fin size)} (hcard : selected.card = rank) {probe : Fin size → ℝ}
    (hsupport : ∀ atomIndex : Fin size, atomIndex ∉ selected → probe atomIndex = 0)
    (hpos : 0 < probe ⬝ᵥ probe) {level : ℝ}
    (hlt : probe ⬝ᵥ (chartStationaryGap point.chart point.weight *ᵥ probe)
      < level * (probe ⬝ᵥ probe)) :
    chartBlockValue rank
        ((point.chart, point.weight) : (Fin size → Fin size → ℝ) × (Fin size → ℝ)) selected
      < level := by
  have hdominates := chartBlockDominatesAtValue_of_le_chartBlockValue point hcard le_rfl probe
    hsupport
  exact lt_of_mul_lt_mul_right (hdominates.trans_lt hlt) hpos.le

/-! ## The frame operator of a rank-one shift -/

/-- The operator `1 + ε n nᵀ` sends `x` to `x + ε (n ⬝ x) n`. -/
theorem rankOne_mulVec {normal : Fin 3 → ℝ} {step : ℝ} {operator : Matrix (Fin 3) (Fin 3) ℝ}
    (hoperator : operator = 1 + step • Matrix.vecMulVec normal normal) (vec : Fin 3 → ℝ) :
    operator *ᵥ vec = vec + (step * (normal ⬝ᵥ vec)) • normal := by
  rw [hoperator, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, vecMulVec_self_mulVec,
    smul_smul]

/-- **THE INVERSE FORM OF A RANK-ONE SHIFT.**  Let `G = 1 + ε n nᵀ` and `G b = a`.  Then
`a ⬝ b - a ⬝ a = - ε (n ⬝ b)² (1 + ε |n|²)` and `n ⬝ a = (n ⬝ b) (1 + ε |n|²)`. -/
theorem rankOne_inverse_form {normal : Fin 3 → ℝ} {step : ℝ}
    {operator : Matrix (Fin 3) (Fin 3) ℝ}
    (hoperator : operator = 1 + step • Matrix.vecMulVec normal normal)
    {image preimage : Fin 3 → ℝ} (himage : operator *ᵥ preimage = image) :
    image ⬝ᵥ preimage - image ⬝ᵥ image
        = -(step * (normal ⬝ᵥ preimage) ^ 2 * (1 + step * (normal ⬝ᵥ normal)))
      ∧ normal ⬝ᵥ image = (normal ⬝ᵥ preimage) * (1 + step * (normal ⬝ᵥ normal)) := by
  have hform : image = preimage + (step * (normal ⬝ᵥ preimage)) • normal :=
    himage.symm.trans (rankOne_mulVec hoperator preimage)
  have hpair : image ⬝ᵥ preimage
      = preimage ⬝ᵥ preimage + step * (normal ⬝ᵥ preimage) * (normal ⬝ᵥ preimage) := by
    rw [hform, add_dotProduct, smul_dotProduct, smul_eq_mul]
  have hnormal : normal ⬝ᵥ image
      = normal ⬝ᵥ preimage + step * (normal ⬝ᵥ preimage) * (normal ⬝ᵥ normal) := by
    rw [hform, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hself : image ⬝ᵥ image
      = image ⬝ᵥ preimage + step * (normal ⬝ᵥ preimage) * (normal ⬝ᵥ image) := by
    calc image ⬝ᵥ image
        = image ⬝ᵥ (preimage + (step * (normal ⬝ᵥ preimage)) • normal) := by rw [← hform]
      _ = image ⬝ᵥ preimage + step * (normal ⬝ᵥ preimage) * (image ⬝ᵥ normal) := by
          rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
      _ = image ⬝ᵥ preimage + step * (normal ⬝ᵥ preimage) * (normal ⬝ᵥ image) := by
          rw [dotProduct_comm image normal]
  refine ⟨?_, ?_⟩
  · rw [hself, hnormal]
    ring
  · rw [hnormal]
    ring

/-! ## The divided probe on the share ray -/

/-- The divided probe: the entry `c` of a vector over the square root of the frame scale of
`c`. -/
noncomputable def dividedDir (h : Fin size → ℝ) (step : ℝ) (vec : Fin size → ℝ) :
    Fin size → ℝ :=
  fun atomIndex => vec atomIndex / Real.sqrt (affineFrameScale h step atomIndex)

/-- The divided probe has the support of the vector. -/
theorem dividedDir_eq_zero (h : Fin size → ℝ) (step : ℝ) {vec : Fin size → ℝ}
    {atomIndex : Fin size} (hzero : vec atomIndex = 0) :
    dividedDir h step vec atomIndex = 0 := by
  rw [dividedDir, hzero, zero_div]

/-- The root matrix sends the divided probe to the vector. -/
theorem affineRoot_mulVec_dividedDir (h : Fin size → ℝ) (step : ℝ)
    (hscale : ∀ atomIndex, 0 < affineFrameScale h step atomIndex) (vec : Fin size → ℝ) :
    affineRoot h step *ᵥ dividedDir h step vec = vec := by
  funext atomIndex
  have hroot : Real.sqrt (affineFrameScale h step atomIndex) ≠ 0 :=
    (Real.sqrt_pos.mpr (hscale atomIndex)).ne'
  rw [affineRoot, Matrix.mulVec_diagonal, dividedDir]
  field_simp

/-- The moved chart at the divided probe: `P' (D⁻¹ y) = D W G⁻¹ Wᵀ y`. -/
theorem affineChart_mulVec_dividedDir (frame : Matrix (Fin size) (Fin rank) ℝ)
    (h : Fin size → ℝ) (step : ℝ)
    (hscale : ∀ atomIndex, 0 < affineFrameScale h step atomIndex) (vec : Fin size → ℝ) :
    affineChart frame h step *ᵥ dividedDir h step vec
      = affineRoot h step
        *ᵥ (frame *ᵥ ((affineFrameOperator frame h step)⁻¹ *ᵥ (frameᵀ *ᵥ vec))) := by
  have hsplit : ∀ other : Fin size → ℝ, affineChart frame h step *ᵥ other
      = affineRoot h step *ᵥ (frame *ᵥ ((affineFrameOperator frame h step)⁻¹
        *ᵥ (frameᵀ *ᵥ (affineRoot h step *ᵥ other)))) := fun other => by
    simp only [affineChart, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hsplit, affineRoot_mulVec_dividedDir h step hscale vec]

/-- The moved chart fixes each vector `D W x` of its range. -/
theorem affineChart_mulVec_root_frame (frame : Matrix (Fin size) (Fin rank) ℝ)
    (h : Fin size → ℝ) (step : ℝ) (hunit : IsUnit (affineFrameOperator frame h step).det)
    (vec : Fin rank → ℝ) :
    affineChart frame h step *ᵥ (affineRoot h step *ᵥ (frame *ᵥ vec))
      = affineRoot h step *ᵥ (frame *ᵥ vec) := by
  have hcycle : frameᵀ * (affineRoot h step * (affineRoot h step * frame))
      = affineFrameOperator frame h step := by
    simp only [affineFrameOperator, Matrix.mul_assoc]
  calc affineChart frame h step *ᵥ (affineRoot h step *ᵥ (frame *ᵥ vec))
      = (affineRoot h step * frame * ((affineFrameOperator frame h step)⁻¹
          * (frameᵀ * (affineRoot h step * (affineRoot h step * frame))))) *ᵥ vec := by
        simp only [affineChart, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = affineRoot h step *ᵥ (frame *ᵥ vec) := by
        rw [hcycle, Matrix.nonsing_inv_mul _ hunit, Matrix.mul_one, Matrix.mulVec_mulVec]

/-- The pairing of two vectors of the range of the moved chart is the form of the frame
operator: `(D W x) ⬝ (D W y) = x ⬝ G y`. -/
theorem root_frame_dotProduct (frame : Matrix (Fin size) (Fin rank) ℝ) (h : Fin size → ℝ)
    (step : ℝ) (first second : Fin rank → ℝ) :
    (affineRoot h step *ᵥ (frame *ᵥ first)) ⬝ᵥ (affineRoot h step *ᵥ (frame *ᵥ second))
      = first ⬝ᵥ (affineFrameOperator frame h step *ᵥ second) := by
  rw [mulVec_dotProduct_eq (affineRoot h step) (frame *ᵥ first),
    mulVec_dotProduct_eq frame first, affineRoot_transpose]
  simp only [affineFrameOperator, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- **THE RAYLEIGH VALUE OF THE DIVIDED PROBE.**  Let the moved weights be
`s_c scale_c - v`, and let `y_c (W Wᵀ y)_c = s_c y_c²` at each label.  With `a = Wᵀ y`, the gap
form of the moved point at the divided probe is `a ⬝ G⁻¹ a - a ⬝ a + v |probe|²`. -/
theorem dotProduct_gap_mulVec_dividedDir (frame : Matrix (Fin size) (Fin rank) ℝ)
    (h : Fin size → ℝ) (step : ℝ)
    (hscale : ∀ atomIndex, 0 < affineFrameScale h step atomIndex)
    {levelWeight movedWeight : Fin size → ℝ} {value : ℝ}
    (hmoved : ∀ atomIndex, movedWeight atomIndex
      = levelWeight atomIndex * affineFrameScale h step atomIndex - value)
    {vec : Fin size → ℝ}
    (hlevel : ∀ atomIndex, vec atomIndex * (frame *ᵥ (frameᵀ *ᵥ vec)) atomIndex
      = levelWeight atomIndex * vec atomIndex ^ 2) :
    dividedDir h step vec
        ⬝ᵥ (chartStationaryGap (affineChart frame h step) movedWeight *ᵥ dividedDir h step vec)
      = (frameᵀ *ᵥ vec) ⬝ᵥ ((affineFrameOperator frame h step)⁻¹ *ᵥ (frameᵀ *ᵥ vec))
        - (frameᵀ *ᵥ vec) ⬝ᵥ (frameᵀ *ᵥ vec)
        + value * (dividedDir h step vec ⬝ᵥ dividedDir h step vec) := by
  have hback := affineRoot_mulVec_dividedDir h step hscale vec
  have hchart : dividedDir h step vec ⬝ᵥ (affineChart frame h step *ᵥ dividedDir h step vec)
      = (frameᵀ *ᵥ vec) ⬝ᵥ ((affineFrameOperator frame h step)⁻¹ *ᵥ (frameᵀ *ᵥ vec)) := by
    rw [affineChart_mulVec_dividedDir frame h step hscale vec,
      dotProduct_comm (dividedDir h step vec), mulVec_dotProduct_eq (affineRoot h step),
      affineRoot_transpose, hback, mulVec_dotProduct_eq frame]
    exact dotProduct_comm _ _
  have hnorm : (frameᵀ *ᵥ vec) ⬝ᵥ (frameᵀ *ᵥ vec)
      = ∑ atomIndex, levelWeight atomIndex * vec atomIndex ^ 2 := by
    rw [mulVec_dotProduct_eq frameᵀ vec, Matrix.transpose_transpose]
    exact Finset.sum_congr rfl fun atomIndex _ => hlevel atomIndex
  have hterm : ∀ atomIndex, dividedDir h step vec atomIndex
        * (movedWeight atomIndex * dividedDir h step vec atomIndex)
      = levelWeight atomIndex * vec atomIndex ^ 2
        - value * (dividedDir h step vec atomIndex * dividedDir h step vec atomIndex) := by
    intro atomIndex
    obtain ⟨root, hrootDef⟩ : ∃ root : ℝ, root = Real.sqrt (affineFrameScale h step atomIndex) :=
      ⟨_, rfl⟩
    have hrootNe : root ≠ 0 := by
      rw [hrootDef]
      exact (Real.sqrt_pos.mpr (hscale atomIndex)).ne'
    have hscaleEq : affineFrameScale h step atomIndex = root * root := by
      rw [hrootDef]
      exact (Real.mul_self_sqrt (hscale atomIndex).le).symm
    have hvec : vec atomIndex = dividedDir h step vec atomIndex * root := by
      rw [dividedDir, ← hrootDef]
      field_simp
    calc dividedDir h step vec atomIndex
          * (movedWeight atomIndex * dividedDir h step vec atomIndex)
        = dividedDir h step vec atomIndex
          * ((levelWeight atomIndex * (root * root) - value)
            * dividedDir h step vec atomIndex) := by rw [hmoved atomIndex, hscaleEq]
      _ = levelWeight atomIndex * (dividedDir h step vec atomIndex * root) ^ 2
          - value * (dividedDir h step vec atomIndex * dividedDir h step vec atomIndex) := by
          ring
      _ = levelWeight atomIndex * vec atomIndex ^ 2
          - value * (dividedDir h step vec atomIndex * dividedDir h step vec atomIndex) := by
          rw [← hvec]
  have hdiag : dividedDir h step vec ⬝ᵥ (Matrix.diagonal movedWeight *ᵥ dividedDir h step vec)
      = (frameᵀ *ᵥ vec) ⬝ᵥ (frameᵀ *ᵥ vec)
        - value * (dividedDir h step vec ⬝ᵥ dividedDir h step vec) := by
    rw [hnorm]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    rw [Finset.sum_congr rfl fun atomIndex _ => hterm atomIndex, Finset.sum_sub_distrib,
      Finset.mul_sum]
  rw [chartStationaryGap, Matrix.sub_mulVec, dotProduct_sub, hchart, hdiag]
  ring

/-- **THE DIVIDED PROBE IS TIGHT AT A FIXED TIGHT VECTOR.**  Let the moved weights be
`s_c scale_c - v`, let `G⁻¹` fix `a = Wᵀ y`, and let `(W a)_c = s_c y_c` at the label `c`.  Then
the gap of the moved point sends the divided probe to `v` times its entry at `c`. -/
theorem gap_mulVec_dividedDir_apply (frame : Matrix (Fin size) (Fin rank) ℝ)
    (h : Fin size → ℝ) (step : ℝ)
    (hscale : ∀ atomIndex, 0 < affineFrameScale h step atomIndex)
    {levelWeight movedWeight : Fin size → ℝ} {value : ℝ}
    (hmoved : ∀ atomIndex, movedWeight atomIndex
      = levelWeight atomIndex * affineFrameScale h step atomIndex - value)
    {vec : Fin size → ℝ}
    (hfixed : (affineFrameOperator frame h step)⁻¹ *ᵥ (frameᵀ *ᵥ vec) = frameᵀ *ᵥ vec)
    {atomIndex : Fin size}
    (hrow : (frame *ᵥ (frameᵀ *ᵥ vec)) atomIndex = levelWeight atomIndex * vec atomIndex) :
    (chartStationaryGap (affineChart frame h step) movedWeight *ᵥ dividedDir h step vec)
        atomIndex
      = value * dividedDir h step vec atomIndex := by
  obtain ⟨root, hrootDef⟩ : ∃ root : ℝ, root = Real.sqrt (affineFrameScale h step atomIndex) :=
    ⟨_, rfl⟩
  have hrootNe : root ≠ 0 := by
    rw [hrootDef]
    exact (Real.sqrt_pos.mpr (hscale atomIndex)).ne'
  have hscaleEq : affineFrameScale h step atomIndex = root * root := by
    rw [hrootDef]
    exact (Real.mul_self_sqrt (hscale atomIndex).le).symm
  have hvec : vec atomIndex = dividedDir h step vec atomIndex * root := by
    rw [dividedDir, ← hrootDef]
    field_simp
  have hchartRow : (affineChart frame h step *ᵥ dividedDir h step vec) atomIndex
      = root * (levelWeight atomIndex * vec atomIndex) := by
    rw [affineChart_mulVec_dividedDir frame h step hscale vec, hfixed, affineRoot,
      Matrix.mulVec_diagonal, hrow, hrootDef]
  have hdiagRow : (Matrix.diagonal movedWeight *ᵥ dividedDir h step vec) atomIndex
      = movedWeight atomIndex * dividedDir h step vec atomIndex :=
    Matrix.mulVec_diagonal _ _ _
  rw [chartStationaryGap, Matrix.sub_mulVec, Pi.sub_apply, hchartRow, hdiagRow, hmoved atomIndex,
    hscaleEq, hvec]
  ring

/-! ## The coordinates of a symmetric matrix in the row dyads -/

/-- **THE COORDINATES OF A KERNEL DYAD HAVE A ZERO LEVEL SUM.**  Let the symmetric form `N` have
the values `w_cᵀ N w_c = s_c / 6` and `N n = 0`.  Let `Σ_c coord_c w_c w_cᵀ = n nᵀ`.  Then
`Σ_c s_c coord_c = 6 tr(N n nᵀ) = 0`. -/
theorem sum_levelWeight_mul_coord_eq_zero {frame : Matrix (Fin 6) (Fin 3) ℝ}
    {form : Matrix (Fin 3) (Fin 3) ℝ} {levelWeight coord : Fin 6 → ℝ} {normal : Fin 3 → ℝ}
    (hrows : ∀ atomIndex : Fin 6,
      frame atomIndex ⬝ᵥ (form *ᵥ frame atomIndex) = levelWeight atomIndex * (6 : ℝ)⁻¹)
    (hkill : form *ᵥ normal = 0)
    (hcoord : frameᵀ * Matrix.diagonal coord * frame = Matrix.vecMulVec normal normal) :
    ∑ atomIndex : Fin 6, levelWeight atomIndex * coord atomIndex = 0 := by
  have hdiag : ∀ atomIndex : Fin 6, (frame * form * frameᵀ) atomIndex atomIndex
      = frame atomIndex ⬝ᵥ (form *ᵥ frame atomIndex) := fun atomIndex => by
    rw [Matrix.dotProduct_mulVec]
    rfl
  have htrace : Matrix.trace (Matrix.diagonal coord * (frame * form * frameᵀ)) = 0 := by
    calc Matrix.trace (Matrix.diagonal coord * (frame * form * frameᵀ))
        = Matrix.trace (Matrix.diagonal coord * frame * (form * frameᵀ)) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.trace (form * frameᵀ * (Matrix.diagonal coord * frame)) :=
          Matrix.trace_mul_comm _ _
      _ = Matrix.trace (form * (frameᵀ * Matrix.diagonal coord * frame)) := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by
          rw [hcoord, Matrix.mul_vecMulVec, hkill, Matrix.zero_vecMulVec, Matrix.trace_zero]
  have hexpand : Matrix.trace (Matrix.diagonal coord * (frame * form * frameᵀ))
      = ∑ atomIndex : Fin 6, coord atomIndex * (levelWeight atomIndex * (6 : ℝ)⁻¹) := by
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun atomIndex _ => ?_
    rw [Matrix.diag_apply, Matrix.diagonal_mul, hdiag, hrows]
  rw [hexpand] at htrace
  have hscaled : ∑ atomIndex : Fin 6, levelWeight atomIndex * coord atomIndex
      = 6 * ∑ atomIndex : Fin 6, coord atomIndex * (levelWeight atomIndex * (6 : ℝ)⁻¹) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun atomIndex _ => by ring
  rw [hscaled, htrace, mul_zero]

end MovedCrux

open MovedCrux

/-- **THE ROW DYADS OF A CRUX ARE A BASIS OF THE SYMMETRIC MATRICES.**  Each symmetric `3 × 3`
matrix is `Wᵀ diag(coord) W = Σ_c coord_c w_c w_cᵀ` for some coordinates.  The six atom dyads of
a crux span the symmetric matrices (`Gtz.SixThreeCrux.span_veronese_eq_symmetricSubmodule`), and
the frame row is the atom times the square root of its weight. -/
theorem SixThreeCrux.exists_rowDyadCoordinates (crux : SixThreeCrux)
    {form : Matrix (Fin 3) (Fin 3) ℝ} (hsymm : formᵀ = form) :
    ∃ coord : Fin 6 → ℝ,
      (scaledAtomRows crux.design)ᵀ * Matrix.diagonal coord * scaledAtomRows crux.design
        = form := by
  have hmem : form ∈ Submodule.span ℝ
      (Set.range fun atomIndex : Fin 6 => atomMatrix (crux.design.atom atomIndex)) := by
    rw [crux.span_veronese_eq_symmetricSubmodule, mem_symmetricSubmodule_iff]
    exact hsymm
  obtain ⟨gamma, hgamma⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hmem
  refine ⟨fun atomIndex => gamma atomIndex / crux.design.weight atomIndex, ?_⟩
  rw [← hgamma]
  ext row col
  rw [Matrix.mul_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun atomIndex _ => ?_
  rw [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul]
  have hpos := crux.design.weight_pos atomIndex
  have hne : crux.design.weight atomIndex ≠ 0 := hpos.ne'
  have hsqrt : Real.sqrt (crux.design.weight atomIndex)
      * Real.sqrt (crux.design.weight atomIndex) = crux.design.weight atomIndex :=
    Real.mul_self_sqrt hpos.le
  show Real.sqrt (crux.design.weight atomIndex) * crux.design.atom atomIndex row
        * (gamma atomIndex / crux.design.weight atomIndex)
        * (Real.sqrt (crux.design.weight atomIndex) * crux.design.atom atomIndex col)
      = gamma atomIndex * (crux.design.atom atomIndex row * crux.design.atom atomIndex col)
  calc Real.sqrt (crux.design.weight atomIndex) * crux.design.atom atomIndex row
        * (gamma atomIndex / crux.design.weight atomIndex)
        * (Real.sqrt (crux.design.weight atomIndex) * crux.design.atom atomIndex col)
      = (Real.sqrt (crux.design.weight atomIndex) * Real.sqrt (crux.design.weight atomIndex))
        * (gamma atomIndex / crux.design.weight atomIndex)
        * (crux.design.atom atomIndex row * crux.design.atom atomIndex col) := by ring
    _ = gamma atomIndex * (crux.design.atom atomIndex row * crux.design.atom atomIndex col) := by
        rw [hsqrt]
        field_simp

/-! ## The moved crux -/

/-- **A KERNEL DYAD WITH A ZERO LEVEL SUM KILLS A CRUX.**  Let `n ≠ 0`, let
`Σ_c coord_c w_c w_cᵀ = n nᵀ` and let `Σ_c (t_c + v) coord_c = 0`.  The share ray along
`dt_c = (t_c + v) coord_c` keeps each argmax block at or below the value, and it puts each argmax
block with `n ⬝ a_T ≠ 0` strictly below the value.  The moved point is the chart point of a
crux.  At this crux the nonzero vector `D W n` of the range of the chart is orthogonal to the
chart image of each tight direction.  The span theorem of the kernel forbids this. -/
theorem SixThreeCrux.false_of_rowDyadCoordinates_vecMulVec (crux : SixThreeCrux)
    {coord : Fin 6 → ℝ} {normal : Fin 3 → ℝ} (hnormal : normal ≠ 0)
    (hcoord : (scaledAtomRows crux.design)ᵀ * Matrix.diagonal coord * scaledAtomRows crux.design
      = Matrix.vecMulVec normal normal)
    (hlevelSum : ∑ atomIndex : Fin 6, ((chartPointOfDesign crux.design).weight atomIndex
        + chartObjective (chartPointOfDesign crux.design)) * coord atomIndex = 0) : False := by
  classical
  obtain ⟨tightDir, _, htight, _⟩ := crux.exists_tightSelection_assembly_annihilator
  set design := crux.design with hdesign
  set point := chartPointOfDesign design with hpoint
  set v := chartObjective point with hv
  set w : Fin 6 → ℝ := fun c => design.weight c + v with hwdef
  set frame := scaledAtomRows design with hframe
  have hparseval : frameᵀ * frame = 1 := transpose_mul_scaledAtomRows design
  have hfloor : ∀ atomIndex, 0 < w atomIndex := fun atomIndex =>
    crux.weight_add_value_pos_of_tightDir htight atomIndex
  have hwne : ∀ atomIndex, w atomIndex ≠ 0 := fun atomIndex => (hfloor atomIndex).ne'
  have hwsum : ∑ atomIndex, w atomIndex = 1 + (6 : ℕ) * v := sum_weight_add_chartObjective design
  set dt : Fin 6 → ℝ := fun c => w c * coord c with hdtdef
  have hdtSum : ∑ atomIndex, dt atomIndex = 0 := hlevelSum
  set h := shareDirection dt w with hh
  obtain ⟨radius, hradius, hfacts⟩ := crux.exists_radius_affineCurve h dt
  set step : ℝ := radius / 2 with hstepdef
  have hstepPos : 0 < step := half_pos hradius
  have hstepAbs : |step| < radius := by
    rw [abs_of_pos hstepPos]
    exact half_lt_self hradius
  obtain ⟨hscale, _, hunitRaw, hweight, hinactive⟩ := hfacts step hstepAbs
  have hunit : IsUnit (affineFrameOperator frame h step).det := hunitRaw
  let curvePoint : ChartPoint 6 3 := affineChartPoint design h dt v step hunitRaw hweight
  have hconfig : ((curvePoint.chart, curvePoint.weight) :
      (Fin 6 → Fin 6 → ℝ) × (Fin 6 → ℝ)) = affineConfig design h dt v step := rfl
  -- the scales, the weights and the frame operator of the moved point
  have hscaleEq : ∀ atomIndex,
      affineFrameScale h step atomIndex = 1 + step * coord atomIndex := by
    intro atomIndex
    have hne := hwne atomIndex
    have hcancel : step * (w atomIndex * coord atomIndex) / w atomIndex
        = step * coord atomIndex := by
      field_simp
    rw [affineFrameScale_shareDirection dt w step atomIndex hne]
    exact congrArg (fun term => 1 + term) hcancel
  have hmovedWeight : ∀ atomIndex, curvePoint.weight atomIndex
      = w atomIndex * affineFrameScale h step atomIndex - v := by
    intro atomIndex
    show affineWeight h dt w v step atomIndex = _
    rw [affineWeight_shareDirection dt w v step hwne hwsum atomIndex, hdtSum,
      hscaleEq atomIndex]
    simp only [hdtdef, mul_zero, zero_div, sub_zero]
    ring
  have hG : affineFrameOperator frame h step = 1 + step • Matrix.vecMulVec normal normal := by
    have hdiag : Matrix.diagonal (affineFrameScale h step)
        = (1 : Matrix (Fin 6) (Fin 6) ℝ) + step • Matrix.diagonal coord := by
      ext rowIndex colIndex
      rcases eq_or_ne rowIndex colIndex with rfl | hne
      · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq,
          Matrix.one_apply_eq, smul_eq_mul]
        exact hscaleEq rowIndex
      · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply_ne _ hne,
          Matrix.one_apply_ne hne, smul_eq_mul, mul_zero, add_zero]
    rw [affineFrameOperator, affineRoot_mul_self h step (fun atomIndex => (hscale atomIndex).le),
      hdiag, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hparseval, Matrix.mul_smul,
      Matrix.smul_mul, hcoord]
  have hGinv : ∀ vec : Fin 3 → ℝ, affineFrameOperator frame h step
      *ᵥ ((affineFrameOperator frame h step)⁻¹ *ᵥ vec) = vec := fun vec => by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  have hnormSq : 0 ≤ normal ⬝ᵥ normal := dotProduct_self_nonneg normal
  have hfactorPos : 0 < 1 + step * (normal ⬝ᵥ normal) := by
    nlinarith [mul_nonneg hstepPos.le hnormSq]
  -- the facts of one argmax triple of the crux
  have hcardOf : ∀ T ∈ chartArgmaxFamily point, T.card = 3 := fun T hT =>
    ((mem_chartArgmaxFamily_iff point T).mp hT).1
  have hframeChart : ∀ vec : Fin 6 → ℝ, frame *ᵥ (frameᵀ *ᵥ vec) = point.chart *ᵥ vec :=
    fun vec => scaledAtomRows_mulVec_transpose_mulVec design vec
  have hrow : ∀ T ∈ chartArgmaxFamily point, ∀ atomIndex ∈ T,
      (frame *ᵥ (frameᵀ *ᵥ tightDir T)) atomIndex = w atomIndex * tightDir T atomIndex := by
    intro T hT atomIndex hmem
    rw [hframeChart]
    exact TransverseAtom.chart_mulVec_apply_of_isChartTightDirection (htight T hT) hmem
  have hlevelRow : ∀ T ∈ chartArgmaxFamily point, ∀ atomIndex,
      tightDir T atomIndex * (frame *ᵥ (frameᵀ *ᵥ tightDir T)) atomIndex
        = w atomIndex * tightDir T atomIndex ^ 2 := by
    intro T hT atomIndex
    by_cases hmem : atomIndex ∈ T
    · rw [hrow T hT atomIndex hmem]
      ring
    · rw [(htight T hT).hasSupport atomIndex hmem]
      ring
  have hprobeSupport : ∀ T ∈ chartArgmaxFamily point, ∀ atomIndex, atomIndex ∉ T →
      dividedDir h step (tightDir T) atomIndex = 0 := fun T hT atomIndex hnot =>
    dividedDir_eq_zero h step ((htight T hT).hasSupport atomIndex hnot)
  have hprobePos : ∀ T ∈ chartArgmaxFamily point,
      0 < dividedDir h step (tightDir T) ⬝ᵥ dividedDir h step (tightDir T) := by
    intro T hT
    refine dotProduct_self_pos fun hzero => ?_
    have hback := affineRoot_mulVec_dividedDir h step hscale (tightDir T)
    rw [hzero, Matrix.mulVec_zero] at hback
    have hunitDir := (htight T hT).isUnit
    rw [← hback, dotProduct_zero] at hunitDir
    exact zero_ne_one hunitDir
  have hrayleigh : ∀ T ∈ chartArgmaxFamily point,
      dividedDir h step (tightDir T)
          ⬝ᵥ (chartStationaryGap curvePoint.chart curvePoint.weight
            *ᵥ dividedDir h step (tightDir T))
        = v * (dividedDir h step (tightDir T) ⬝ᵥ dividedDir h step (tightDir T))
          - step * (normal ⬝ᵥ ((affineFrameOperator frame h step)⁻¹
              *ᵥ (frameᵀ *ᵥ tightDir T))) ^ 2 * (1 + step * (normal ⬝ᵥ normal)) := by
    intro T hT
    have hform : dividedDir h step (tightDir T)
          ⬝ᵥ (chartStationaryGap curvePoint.chart curvePoint.weight
            *ᵥ dividedDir h step (tightDir T))
        = (frameᵀ *ᵥ tightDir T)
            ⬝ᵥ ((affineFrameOperator frame h step)⁻¹ *ᵥ (frameᵀ *ᵥ tightDir T))
          - (frameᵀ *ᵥ tightDir T) ⬝ᵥ (frameᵀ *ᵥ tightDir T)
          + v * (dividedDir h step (tightDir T) ⬝ᵥ dividedDir h step (tightDir T)) :=
      dotProduct_gap_mulVec_dividedDir frame h step hscale hmovedWeight (hlevelRow T hT)
    have halgebra := (rankOne_inverse_form hG (hGinv (frameᵀ *ᵥ tightDir T))).1
    rw [hform]
    linarith
  have hactiveLe : ∀ T ∈ chartArgmaxFamily point,
      chartBlockValue 3 ((curvePoint.chart, curvePoint.weight) :
        (Fin 6 → Fin 6 → ℝ) × (Fin 6 → ℝ)) T ≤ v := by
    intro T hT
    refine chartBlockValue_le_of_probe curvePoint (hcardOf T hT) (hprobeSupport T hT)
      (hprobePos T hT) ?_
    rw [hrayleigh T hT]
    have hdrop : 0 ≤ step * (normal ⬝ᵥ ((affineFrameOperator frame h step)⁻¹
        *ᵥ (frameᵀ *ᵥ tightDir T))) ^ 2 * (1 + step * (normal ⬝ᵥ normal)) :=
      mul_nonneg (mul_nonneg hstepPos.le (sq_nonneg _)) hfactorPos.le
    linarith
  have hactiveLt : ∀ T ∈ chartArgmaxFamily point,
      normal ⬝ᵥ (frameᵀ *ᵥ tightDir T) ≠ 0 →
      chartBlockValue 3 ((curvePoint.chart, curvePoint.weight) :
        (Fin 6 → Fin 6 → ℝ) × (Fin 6 → ℝ)) T < v := by
    intro T hT hne
    refine chartBlockValue_lt_of_probe curvePoint (hcardOf T hT) (hprobeSupport T hT)
      (hprobePos T hT) ?_
    rw [hrayleigh T hT]
    have hpair := (rankOne_inverse_form hG (hGinv (frameᵀ *ᵥ tightDir T))).2
    have hpreNe : normal ⬝ᵥ ((affineFrameOperator frame h step)⁻¹
        *ᵥ (frameᵀ *ᵥ tightDir T)) ≠ 0 := by
      intro hzero
      rw [hzero, zero_mul] at hpair
      exact hne hpair
    have hsqPos : 0 < (normal ⬝ᵥ ((affineFrameOperator frame h step)⁻¹
        *ᵥ (frameᵀ *ᵥ tightDir T))) ^ 2 :=
      lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hpreNe))
    have hdrop : 0 < step * (normal ⬝ᵥ ((affineFrameOperator frame h step)⁻¹
        *ᵥ (frameᵀ *ᵥ tightDir T))) ^ 2 * (1 + step * (normal ⬝ᵥ normal)) :=
      mul_pos (mul_pos hstepPos hsqPos) hfactorPos
    linarith
  have hinactiveLt : ∀ T : Finset (Fin 6), T.card = 3 → T ∉ chartArgmaxFamily point →
      chartBlockValue 3 ((curvePoint.chart, curvePoint.weight) :
        (Fin 6 → Fin 6 → ℝ) × (Fin 6 → ℝ)) T < v := by
    intro T hcard hnot
    have hlt := chartBlockValue_lt_chartObjective_of_notMem_chartArgmaxFamily point hcard hnot
    rw [hconfig]
    exact hinactive T ((mem_chartCandidates_iff 6 3 T).mpr hcard) hlt
  -- the moved point is a global minimiser with the same value
  have hle : chartObjective curvePoint ≤ v := by
    refine chartObjective_le_of_forall_chartBlockValue_le curvePoint v fun T hcard => ?_
    by_cases hT : T ∈ chartArgmaxFamily point
    · exact hactiveLe T hT
    · exact (hinactiveLt T hcard hT).le
  have hobj : chartObjective curvePoint = v :=
    le_antisymm hle (crux.isChartMinimiser curvePoint)
  have hsubset : ∀ T ∈ chartArgmaxFamily curvePoint,
      T ∈ chartArgmaxFamily point ∧ normal ⬝ᵥ (frameᵀ *ᵥ tightDir T) = 0 := by
    intro T hT
    obtain ⟨hcard, hge⟩ := (mem_chartArgmaxFamily_iff curvePoint T).mp hT
    rw [hobj] at hge
    have hTF : T ∈ chartArgmaxFamily point := by
      by_contra hnot
      exact absurd hge (not_le.mpr (hinactiveLt T hcard hnot))
    refine ⟨hTF, ?_⟩
    by_contra hne
    exact absurd hge (not_le.mpr (hactiveLt T hTF hne))
  -- the tight selection of the moved point
  have hfixed : ∀ T : Finset (Fin 6), normal ⬝ᵥ (frameᵀ *ᵥ tightDir T) = 0 →
      (affineFrameOperator frame h step)⁻¹ *ᵥ (frameᵀ *ᵥ tightDir T)
        = frameᵀ *ᵥ tightDir T := by
    intro T hperp
    have himage : affineFrameOperator frame h step *ᵥ (frameᵀ *ᵥ tightDir T)
        = frameᵀ *ᵥ tightDir T := by
      rw [rankOne_mulVec hG, hperp, mul_zero, zero_smul, add_zero]
    calc (affineFrameOperator frame h step)⁻¹ *ᵥ (frameᵀ *ᵥ tightDir T)
        = (affineFrameOperator frame h step)⁻¹
          *ᵥ (affineFrameOperator frame h step *ᵥ (frameᵀ *ᵥ tightDir T)) := by rw [himage]
      _ = frameᵀ *ᵥ tightDir T := by
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
  have hex : ∀ T : Finset (Fin 6), ∃ dir : Fin 6 → ℝ, T ∈ chartArgmaxFamily curvePoint →
      IsChartTightDirection curvePoint.chart curvePoint.weight v T dir
        ∧ ∃ scalar : ℝ, dir = scalar • dividedDir h step (tightDir T) := by
    intro T
    by_cases hT : T ∈ chartArgmaxFamily curvePoint
    · obtain ⟨hTF, hperp⟩ := hsubset T hT
      have hvector : IsChartTightVector curvePoint.chart curvePoint.weight v T
          (dividedDir h step (tightDir T)) :=
        ⟨hprobeSupport T hTF, fun atomIndex hmem =>
          gap_mulVec_dividedDir_apply frame h step hscale hmovedWeight (hfixed T hperp)
            (hrow T hTF atomIndex hmem)⟩
      have hne : dividedDir h step (tightDir T) ≠ 0 := fun hzero => by
        have hpos := hprobePos T hTF
        rw [hzero, dotProduct_zero] at hpos
        exact lt_irrefl 0 hpos
      obtain ⟨scalar, _, hdir⟩ :=
        exists_pos_isChartTightDirection_smul_of_isChartTightVector hvector hne
      exact ⟨scalar • dividedDir h step (tightDir T), fun _ => ⟨hdir, scalar, rfl⟩⟩
    · exact ⟨0, fun hmem => absurd hmem hT⟩
  choose tightDir' htightDir' using hex
  -- the moved crux and the span theorem at this crux
  obtain ⟨crux', hcrux'⟩ := exists_sixThreeCrux_of_chartPoint curvePoint hweight
    (fun other => by rw [hobj]; exact crux.isChartMinimiser other)
    (by rw [hobj]; exact crux.hasNegativeChartValue)
  have hchart' : (chartPointOfDesign crux'.design).chart = affineChart frame h step :=
    congrArg ChartPoint.chart hcrux'
  have hnormalZero : (scaledAtomRows crux'.design)ᵀ
      *ᵥ (affineRoot h step *ᵥ (frame *ᵥ normal)) = 0 := by
    refine crux'.normal_eq_zero_of_forall_perp (tightDir := tightDir') ?_ _ ?_
    · intro T hT
      rw [hcrux'] at hT ⊢
      rw [hobj]
      exact (htightDir' T hT).1
    · intro T hT
      rw [hcrux'] at hT
      obtain ⟨_, scalar, hscalar⟩ := htightDir' T hT
      obtain ⟨_, hperp⟩ := hsubset T hT
      have hmovedChart : affineChart frame h step *ᵥ dividedDir h step (tightDir T)
          = affineRoot h step *ᵥ (frame *ᵥ (frameᵀ *ᵥ tightDir T)) := by
        rw [affineChart_mulVec_dividedDir frame h step hscale (tightDir T), hfixed T hperp]
      rw [mulVec_dotProduct_eq, Matrix.transpose_transpose,
        scaledAtomRows_mulVec_transpose_mulVec, hchart', hscalar, Matrix.mulVec_smul,
        dotProduct_smul, hmovedChart, root_frame_dotProduct, rankOne_mulVec hG, hperp, mul_zero,
        zero_smul, add_zero, hperp, smul_zero]
  -- the vector `D W n` is in the range of the moved chart, and the span theorem makes it zero
  have hzetaZero : affineRoot h step *ᵥ (frame *ᵥ normal) = 0 := by
    have himage : scaledAtomRows crux'.design
        *ᵥ ((scaledAtomRows crux'.design)ᵀ *ᵥ (affineRoot h step *ᵥ (frame *ᵥ normal)))
        = affineRoot h step *ᵥ (frame *ᵥ normal) := by
      rw [scaledAtomRows_mulVec_transpose_mulVec, hchart',
        affineChart_mulVec_root_frame frame h step hunit normal]
    rw [← himage, hnormalZero, Matrix.mulVec_zero]
  have hself := root_frame_dotProduct frame h step normal normal
  rw [hzetaZero, dotProduct_zero, rankOne_mulVec hG, dotProduct_add, dotProduct_smul,
    smul_eq_mul] at hself
  have hq : 0 < normal ⬝ᵥ normal := dotProduct_self_pos hnormal
  nlinarith [mul_pos hstepPos (mul_pos hq hq)]

/-! ## The regular quadric and its corollaries -/

/-- **(O1) THE ASSEMBLY QUADRIC OF A CRUX IS REGULAR.**  Each symmetric matrix `N` with
`w_cᵀ N w_c = (t_c + v) / 6` at each frame row of a crux has a zero kernel.  There is no
hypothesis on the number of the argmax triples.  A kernel vector `n ≠ 0` has the dyad
coordinates `Σ_c coord_c w_c w_cᵀ = n nᵀ` with `Σ_c (t_c + v) coord_c = 6 tr(N n nᵀ) = 0`, and
the moved crux along these coordinates has a common normal. -/
theorem SixThreeCrux.hasRegularAssemblyQuadric (crux : SixThreeCrux) :
    crux.HasRegularAssemblyQuadric := by
  intro form _ hrows normal hkill
  by_contra hnormal
  obtain ⟨coord, hcoord⟩ := crux.exists_rowDyadCoordinates
    (form := Matrix.vecMulVec normal normal) (Matrix.transpose_vecMulVec normal normal)
  exact crux.false_of_rowDyadCoordinates_vecMulVec hnormal hcoord
    (sum_levelWeight_mul_coord_eq_zero hrows hkill hcoord)

/-- **THE REGULAR QUADRIC LAW AT COUNT SEVEN IS A THEOREM.**  The law holds at each count. -/
theorem regularAssemblyQuadricLawSeven : RegularAssemblyQuadricLawSeven :=
  fun crux _ => crux.hasRegularAssemblyQuadric

/-- **THE SPANNING HYPOTHESIS IS A THEOREM.**  For each tight selection of a crux and each
multiplier with the assembly package, the tight vectors of the triples with a positive multiplier
span `ℝ³`. -/
theorem SixThreeCrux.hasPositiveSpan (crux : SixThreeCrux) : crux.HasPositiveSpan :=
  crux.hasPositiveSpan_of_hasRegularAssemblyQuadric crux.hasRegularAssemblyQuadric

/-- **THE DEGREE LAW AT EACH COUNT.**  A crux has `5 + Σ_c (3 - d_c) < k`, with `d_c` the number
of the argmax triples that hold the label `c` and `k` the number of the argmax triples.  There is
no hypothesis. -/
theorem SixThreeCrux.five_add_degreeDeficit_lt_card (crux : SixThreeCrux) :
    5 + ∑ label : Fin 6, (3 - ((chartArgmaxFamily (chartPointOfDesign crux.design)).filter
        fun triple => label ∈ triple).card)
      < (chartArgmaxFamily (chartPointOfDesign crux.design)).card :=
  crux.degreeDeficit_add_five_lt_card_of_hasRegularAssemblyQuadric crux.hasRegularAssemblyQuadric

/-- **THE DUAL DEGREE LAW AT EACH COUNT.**  A crux has `5 + Σ_c (d_c + 3 - k) < k`.  The level
flip of a crux is a crux, and its assembly quadric is regular.  There is no hypothesis. -/
theorem SixThreeCrux.five_add_dualDegreeDeficit_lt_card (crux : SixThreeCrux) :
    5 + ∑ label : Fin 6, (((chartArgmaxFamily (chartPointOfDesign crux.design)).filter
          fun triple => label ∈ triple).card + 3
        - (chartArgmaxFamily (chartPointOfDesign crux.design)).card)
      < (chartArgmaxFamily (chartPointOfDesign crux.design)).card :=
  crux.dualDegreeDeficit_add_five_lt_card_of_hasPositiveSpan (levelFlipCrux crux).hasPositiveSpan

/-- **THE DEGREE LAW AND ITS DUAL AT COUNT SEVEN.**  A crux with seven argmax triples has
`Σ_c (3 - d_c) ≤ 1` and `Σ_c (d_c - 4) ≤ 1`.  There is no open hypothesis. -/
theorem SixThreeCrux.degreeLaw_of_card_eq_seven (crux : SixThreeCrux)
    (hseven : (chartArgmaxFamily (chartPointOfDesign crux.design)).card = 7) :
    ∑ label : Fin 6, (3 - ((chartArgmaxFamily (chartPointOfDesign crux.design)).filter
          fun triple => label ∈ triple).card) ≤ 1
      ∧ ∑ label : Fin 6, (((chartArgmaxFamily (chartPointOfDesign crux.design)).filter
          fun triple => label ∈ triple).card - 4) ≤ 1 :=
  crux.degreeLaw_of_card_eq_seven_of_regularAssemblyQuadricLaw regularAssemblyQuadricLawSeven
    hseven

/-! ## The two-sign law -/

/-- **THE TWO-SIGN LAW, THE POSITIVE SIDE.**  Take a tight selection of a crux, a nonzero vector
`n` of `ℝ³` and a nonzero vector `ζ` in the kernel of the chart.  Then some argmax triple `T` has
`(n ⬝ Wᵀ y_T) (ζ ⬝ y_T) > 0`.  If no triple has a positive product, the normal skew of the kernel
(`Gtz.SixThreeCrux.false_of_normalSkew`) needs a positive triple off the plane of `n` for each
multiplier, and the regular quadric gives it. -/
theorem SixThreeCrux.exists_slopePair_pos (crux : SixThreeCrux)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    {normal : Fin 3 → ℝ} (hnormal : normal ≠ 0)
    {zeta : Fin 6 → ℝ} (hzeta : (chartPointOfDesign crux.design).chart *ᵥ zeta = 0)
    (hzetaNe : zeta ≠ 0) :
    ∃ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      0 < (normal ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple))
        * (zeta ⬝ᵥ tightDir triple) := by
  by_contra hnone
  have hslopePair : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      (normal ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple))
        * (zeta ⬝ᵥ tightDir triple) ≤ 0 := fun triple hmem =>
    not_lt.mp fun hpos => hnone ⟨triple, hmem, hpos⟩
  refine crux.false_of_normalSkew htight hnormal hzeta hslopePair ?_
  intro multiplier hassembly hnonneg _ hcommute _
  by_contra hno
  refine hnormal (crux.hasRegularAssemblyQuadric
    (dyadAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
      (rangeTightVec crux tightDir)) dyadAssembly_transpose
    (fun atomIndex => crux.dotProduct_dyadAssembly_mulVec_row htight hassembly hcommute
      atomIndex) normal
    (crux.dyadAssembly_mulVec_eq_zero_of_perp hnonneg fun triple hmem hpos => ?_))
  by_contra hne
  exact hno ⟨triple, hmem, hpos, Or.inr ⟨hzetaNe, hne⟩⟩

/-- **THE TWO-SIGN LAW, THE NEGATIVE SIDE.**  Take a tight selection of a crux, a nonzero vector
`n` of `ℝ³` and a nonzero vector `ζ` in the kernel of the chart.  Then some argmax triple `T` has
`(n ⬝ Wᵀ y_T) (ζ ⬝ y_T) < 0`.  This is the positive side at `-ζ`. -/
theorem SixThreeCrux.exists_slopePair_neg (crux : SixThreeCrux)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    {normal : Fin 3 → ℝ} (hnormal : normal ≠ 0)
    {zeta : Fin 6 → ℝ} (hzeta : (chartPointOfDesign crux.design).chart *ᵥ zeta = 0)
    (hzetaNe : zeta ≠ 0) :
    ∃ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      (normal ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple))
        * (zeta ⬝ᵥ tightDir triple) < 0 := by
  have hnegZeta : (chartPointOfDesign crux.design).chart *ᵥ (-zeta) = 0 := by
    rw [Matrix.mulVec_neg, hzeta, neg_zero]
  obtain ⟨triple, hmem, hpos⟩ :=
    crux.exists_slopePair_pos htight hnormal hnegZeta (neg_ne_zero.mpr hzetaNe)
  refine ⟨triple, hmem, ?_⟩
  rw [neg_dotProduct, mul_neg] at hpos
  linarith

/-! ## The four-off law -/

namespace MovedCrux

/-- The pairing with a fixed vector, as a linear functional. -/
noncomputable def dotFunctional {dim : ℕ} (fixed : Fin dim → ℝ) : (Fin dim → ℝ) →ₗ[ℝ] ℝ where
  toFun := fun vec => vec ⬝ᵥ fixed
  map_add' := fun first second => add_dotProduct first second fixed
  map_smul' := fun scalar vec => by
    rw [smul_dotProduct]
    rfl

/-- The value of the pairing functional. -/
theorem dotFunctional_apply {dim : ℕ} (fixed vec : Fin dim → ℝ) :
    dotFunctional fixed vec = vec ⬝ᵥ fixed := rfl

/-- **A FEW FUNCTIONALS HAVE A COMMON NONPOSITIVE POINT.**  Let a finite family of linear
functionals on a real space have no more members than the dimension of the space, and let the
dimension be positive.  Then a nonzero point has a nonpositive value at each functional.  If the
joint map is injective, it is surjective and a point has the value `-1` at each functional.  If
it is not injective, a nonzero point has the value zero at each functional. -/
theorem exists_ne_zero_forall_nonpos {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (functional : ι → (V →ₗ[ℝ] ℝ)) (family : Finset ι)
    (hcard : family.card ≤ Module.finrank ℝ V) (hdim : 0 < Module.finrank ℝ V) :
    ∃ point : V, point ≠ 0 ∧ ∀ index ∈ family, functional index point ≤ 0 := by
  set image : V →ₗ[ℝ] (family → ℝ) := LinearMap.pi fun index => functional index.1 with himage
  by_cases hinjective : Function.Injective image
  · have hrank : Module.finrank ℝ (family → ℝ) = family.card := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
    have hle := LinearMap.finrank_le_finrank_of_injective hinjective
    have hfin : Module.finrank ℝ V = Module.finrank ℝ (family → ℝ) := by omega
    have hsurjective : Function.Surjective image :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinjective
    obtain ⟨point, hpoint⟩ := hsurjective fun _ => -1
    have hnonempty : family.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨witness, hwitness⟩ := hnonempty
    refine ⟨point, fun hzero => ?_, fun index hmem => ?_⟩
    · have hvalue := congrFun hpoint ⟨witness, hwitness⟩
      rw [hzero, map_zero, Pi.zero_apply] at hvalue
      norm_num at hvalue
    · have hvalue : functional index point = -1 := congrFun hpoint ⟨index, hmem⟩
      rw [hvalue]
      norm_num
  · have hker : LinearMap.ker image ≠ ⊥ := fun hbot =>
      hinjective (LinearMap.ker_eq_bot.mp hbot)
    obtain ⟨point, hmemKer, hne⟩ := (Submodule.ne_bot_iff _).mp hker
    refine ⟨point, hne, fun index hmem => le_of_eq ?_⟩
    exact congrFun (LinearMap.mem_ker.mp hmemKer) ⟨index, hmem⟩

end MovedCrux

/-- **THE FOUR-OFF LAW OF A NORMAL.**  For each tight selection of a crux and each nonzero vector
`n` of `ℝ³`, four argmax triples or more have `n ⬝ Wᵀ y_T ≠ 0`.  No plane holds all the tight
vectors but three.  If three triples or less are off the plane of `n`, their products with a
kernel vector `ζ` are three linear functionals or less on the kernel of the chart, a space of
dimension three.  A nonzero `ζ` makes each product nonpositive, against the two-sign law. -/
theorem SixThreeCrux.four_le_card_filter_normal_ne_zero (crux : SixThreeCrux)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    {normal : Fin 3 → ℝ} (hnormal : normal ≠ 0) :
    4 ≤ ((chartArgmaxFamily (chartPointOfDesign crux.design)).filter fun triple =>
      normal ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple) ≠ 0).card := by
  by_contra hlt
  have hdim : Module.finrank ℝ (chartKernel crux) = 3 := finrank_chartKernel crux
  obtain ⟨point, hpoint, hnonpos⟩ := exists_ne_zero_forall_nonpos
    (fun triple : Finset (Fin 6) =>
      (normal ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple))
        • (dotFunctional (tightDir triple)).comp (chartKernel crux).subtype)
    ((chartArgmaxFamily (chartPointOfDesign crux.design)).filter fun triple =>
      normal ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple) ≠ 0)
    (by rw [hdim]; omega) (by rw [hdim]; norm_num)
  have hzeta : (chartPointOfDesign crux.design).chart *ᵥ (point : Fin 6 → ℝ) = 0 :=
    (mem_chartKernel_iff crux _).mp point.2
  have hzetaNe : (point : Fin 6 → ℝ) ≠ 0 := fun hzero => hpoint (Subtype.ext hzero)
  obtain ⟨triple, hmem, hpos⟩ := crux.exists_slopePair_pos htight hnormal hzeta hzetaNe
  by_cases hoff : normal ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple) = 0
  · rw [hoff, zero_mul] at hpos
    exact lt_irrefl 0 hpos
  · have hvalue := hnonpos triple (Finset.mem_filter.mpr ⟨hmem, hoff⟩)
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, Submodule.subtype_apply,
      dotFunctional_apply, smul_eq_mul] at hvalue
    exact absurd hpos (not_lt.mpr hvalue)

/-- **THE FOUR-OFF LAW OF A KERNEL VECTOR.**  For each tight selection of a crux and each nonzero
vector `ζ` in the kernel of the chart, four argmax triples or more have `ζ ⬝ y_T ≠ 0`.  If three
triples or less have `ζ ⬝ y_T ≠ 0`, their products with a normal `n` are three linear
functionals or less on `ℝ³`.  A nonzero `n` makes each product nonpositive, against the two-sign
law. -/
theorem SixThreeCrux.four_le_card_filter_kernelVec_ne_zero (crux : SixThreeCrux)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    {zeta : Fin 6 → ℝ} (hzeta : (chartPointOfDesign crux.design).chart *ᵥ zeta = 0)
    (hzetaNe : zeta ≠ 0) :
    4 ≤ ((chartArgmaxFamily (chartPointOfDesign crux.design)).filter fun triple =>
      zeta ⬝ᵥ tightDir triple ≠ 0).card := by
  by_contra hlt
  have hdim : Module.finrank ℝ (Fin 3 → ℝ) = 3 := by rw [Module.finrank_fin_fun]
  obtain ⟨normal, hnormal, hnonpos⟩ := exists_ne_zero_forall_nonpos
    (fun triple : Finset (Fin 6) =>
      (zeta ⬝ᵥ tightDir triple)
        • dotFunctional ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple))
    ((chartArgmaxFamily (chartPointOfDesign crux.design)).filter fun triple =>
      zeta ⬝ᵥ tightDir triple ≠ 0)
    (by rw [hdim]; omega) (by rw [hdim]; norm_num)
  obtain ⟨triple, hmem, hpos⟩ := crux.exists_slopePair_pos htight hnormal hzeta hzetaNe
  by_cases hoff : zeta ⬝ᵥ tightDir triple = 0
  · rw [hoff, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  · have hvalue := hnonpos triple (Finset.mem_filter.mpr ⟨hmem, hoff⟩)
    simp only [LinearMap.smul_apply, dotFunctional_apply, smul_eq_mul] at hvalue
    rw [mul_comm] at hvalue
    exact absurd hpos (not_lt.mpr hvalue)

/-! ## The interior theorem

The same motion with a general symmetric matrix `R` in the place of `n nᵀ`.  The frame operator
of the moved point is `G = 1 + ε R`.  An argmax triple `T` with `a_T ⬝ R a_T > 0` goes strictly
below the value: the divided probe has the Rayleigh value `v - ε (G⁻¹ a ⬝ R a) / |probe|²`, and
`G⁻¹ a ⬝ R a` is positive for a small step.  An argmax triple with `a_T ⬝ R a_T = 0` is a
share-flat triple of the kernel (`Gtz.chartBlockValue_affineChartPoint_le`), and it goes strictly
below the value when `R a_T ≠ 0` (`Gtz.chartBlockValue_affineChartPoint_lt`).  Then each argmax
triple of the moved crux has `R a_T = 0`, and the span theorem at the moved crux says that these
vectors `a_T` span `ℝ³`. -/

namespace MovedCrux

/-- The form of a combination of row dyads:
`x ⬝ (Wᵀ diag(coord) W) y = Σ_c coord_c (W x)_c (W y)_c`. -/
theorem dotProduct_rowDyad_mulVec {size rank : ℕ} (frame : Matrix (Fin size) (Fin rank) ℝ)
    (coord : Fin size → ℝ) (first second : Fin rank → ℝ) :
    first ⬝ᵥ ((frameᵀ * Matrix.diagonal coord * frame) *ᵥ second)
      = ∑ atomIndex, coord atomIndex * (frame *ᵥ first) atomIndex
        * (frame *ᵥ second) atomIndex := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← mulVec_dotProduct_eq]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  exact Finset.sum_congr rfl fun atomIndex _ => by ring

/-- **THE LEVEL SUM OF THE DYAD COORDINATES IS A TRACE.**  Let the form `N` have the values
`w_cᵀ N w_c = s_c / 6`.  Then `Σ_c s_c coord_c = 6 tr(N Wᵀ diag(coord) W)`. -/
theorem sum_levelWeight_mul_coord_eq {frame : Matrix (Fin 6) (Fin 3) ℝ}
    {form : Matrix (Fin 3) (Fin 3) ℝ} {levelWeight : Fin 6 → ℝ}
    (hrows : ∀ atomIndex : Fin 6,
      frame atomIndex ⬝ᵥ (form *ᵥ frame atomIndex) = levelWeight atomIndex * (6 : ℝ)⁻¹)
    (coord : Fin 6 → ℝ) :
    ∑ atomIndex : Fin 6, levelWeight atomIndex * coord atomIndex
      = 6 * Matrix.trace (form * (frameᵀ * Matrix.diagonal coord * frame)) := by
  have hdiag : ∀ atomIndex : Fin 6, (frame * form * frameᵀ) atomIndex atomIndex
      = frame atomIndex ⬝ᵥ (form *ᵥ frame atomIndex) := fun atomIndex => by
    rw [Matrix.dotProduct_mulVec]
    rfl
  have htrace : Matrix.trace (Matrix.diagonal coord * (frame * form * frameᵀ))
      = Matrix.trace (form * (frameᵀ * Matrix.diagonal coord * frame)) := by
    calc Matrix.trace (Matrix.diagonal coord * (frame * form * frameᵀ))
        = Matrix.trace (Matrix.diagonal coord * frame * (form * frameᵀ)) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.trace (form * frameᵀ * (Matrix.diagonal coord * frame)) :=
          Matrix.trace_mul_comm _ _
      _ = Matrix.trace (form * (frameᵀ * Matrix.diagonal coord * frame)) := by
          simp only [Matrix.mul_assoc]
  have hexpand : Matrix.trace (Matrix.diagonal coord * (frame * form * frameᵀ))
      = ∑ atomIndex : Fin 6, coord atomIndex * (levelWeight atomIndex * (6 : ℝ)⁻¹) := by
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun atomIndex _ => ?_
    rw [Matrix.diag_apply, Matrix.diagonal_mul, hdiag, hrows]
  rw [← htrace, hexpand, Finset.mul_sum]
  exact Finset.sum_congr rfl fun atomIndex _ => by ring

/-- **THE INVERSE FORM OF A SYMMETRIC SHIFT.**  Let `R` be symmetric and `b + ε R b = a`.  Then
`a ⬝ b - a ⬝ a = - ε (b ⬝ R a)`. -/
theorem shift_inverse_form {shift : Matrix (Fin 3) (Fin 3) ℝ} (hshift : shiftᵀ = shift)
    {step : ℝ} {image preimage : Fin 3 → ℝ}
    (himage : preimage + step • (shift *ᵥ preimage) = image) :
    image ⬝ᵥ preimage - image ⬝ᵥ image = -(step * (preimage ⬝ᵥ (shift *ᵥ image))) := by
  have hswap : image ⬝ᵥ (shift *ᵥ preimage) = preimage ⬝ᵥ (shift *ᵥ image) :=
    dotProduct_mulVec_swap_of_symmetric hshift image preimage
  have hself : image ⬝ᵥ image
      = image ⬝ᵥ preimage + step * (image ⬝ᵥ (shift *ᵥ preimage)) := by
    calc image ⬝ᵥ image
        = image ⬝ᵥ (preimage + step • (shift *ᵥ preimage)) := by rw [himage]
      _ = image ⬝ᵥ preimage + step * (image ⬝ᵥ (shift *ᵥ preimage)) := by
          rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [hself, hswap]
  ring

end MovedCrux

open Filter Topology in
/-- **A NONNEGATIVE SHIFT WITH A ZERO LEVEL SUM IS ZERO.**  Let `R = Σ_c coord_c w_c w_cᵀ` be a
symmetric matrix with `Σ_c (t_c + v) coord_c = 0`, and let `a_T ⬝ R a_T ≥ 0` at the tight vector
of each argmax triple of one tight selection.  Then `R = 0`.  The share ray along
`dt_c = (t_c + v) coord_c` gives a second crux.  Each argmax triple of the second crux has
`R a_T = 0`, and the span theorem of the kernel at the second crux says that these tight vectors
span `ℝ³`. -/
theorem SixThreeCrux.shift_eq_zero_of_rowDyadCoordinates (crux : SixThreeCrux)
    {coord : Fin 6 → ℝ} {shift : Matrix (Fin 3) (Fin 3) ℝ} (hshift : shiftᵀ = shift)
    (hcoord : (scaledAtomRows crux.design)ᵀ * Matrix.diagonal coord * scaledAtomRows crux.design
      = shift)
    (hlevelSum : ∑ atomIndex : Fin 6, ((chartPointOfDesign crux.design).weight atomIndex
        + chartObjective (chartPointOfDesign crux.design)) * coord atomIndex = 0)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hnonneg : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      0 ≤ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple)
        ⬝ᵥ (shift *ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple))) :
    shift = 0 := by
  obtain ⟨multiplier, hdata⟩ :=
    exists_multiplier_isChartStationaryData_of_isChartStrongStationaryData
      crux.isChartStrongStationaryData tightDir (fun triple hmem => htight triple hmem)
  have hfloorRaw : ∀ atomIndex,
      0 < crux.design.weight atomIndex + chartObjective (chartPointOfDesign crux.design) :=
    fun atomIndex => crux.weight_add_value_pos hdata atomIndex
  set design := crux.design with hdesign
  set point := chartPointOfDesign design with hpoint
  set v := chartObjective point with hv
  set w : Fin 6 → ℝ := fun c => design.weight c + v with hwdef
  set frame := scaledAtomRows design with hframe
  have hparseval : frameᵀ * frame = 1 := transpose_mul_scaledAtomRows design
  have hwne : ∀ atomIndex, w atomIndex ≠ 0 := fun atomIndex => (hfloorRaw atomIndex).ne'
  have hwsum : ∑ atomIndex, w atomIndex = 1 + (6 : ℕ) * v := sum_weight_add_chartObjective design
  set dt : Fin 6 → ℝ := fun c => w c * coord c with hdtdef
  have hdtSum : ∑ atomIndex, dt atomIndex = 0 := hlevelSum
  set h := shareDirection dt w with hh
  -- the step: the radius of the kernel curve, and a positive slope at each positive triple
  obtain ⟨radius, hradius, hfacts⟩ := crux.exists_radius_affineCurve h dt
  have hevSlope : ∀ᶠ step in 𝓝 (0 : ℝ), ∀ T ∈ chartArgmaxFamily point,
      0 < (frameᵀ *ᵥ tightDir T) ⬝ᵥ (shift *ᵥ (frameᵀ *ᵥ tightDir T)) →
      0 < ((affineFrameOperator frame h step)⁻¹ *ᵥ (frameᵀ *ᵥ tightDir T))
        ⬝ᵥ (shift *ᵥ (frameᵀ *ᵥ tightDir T)) := by
    rw [Filter.eventually_all_finset]
    intro T _
    by_cases hpos : 0 < (frameᵀ *ᵥ tightDir T) ⬝ᵥ (shift *ᵥ (frameᵀ *ᵥ tightDir T))
    · have hmap : Continuous fun inverse : Matrix (Fin 3) (Fin 3) ℝ =>
          (inverse *ᵥ (frameᵀ *ᵥ tightDir T)) ⬝ᵥ (shift *ᵥ (frameᵀ *ᵥ tightDir T)) :=
        (continuous_id.matrix_mulVec continuous_const).dotProduct continuous_const
      have hcont : ContinuousAt (fun step => ((affineFrameOperator frame h step)⁻¹
          *ᵥ (frameᵀ *ᵥ tightDir T)) ⬝ᵥ (shift *ᵥ (frameᵀ *ᵥ tightDir T))) 0 :=
        hmap.continuousAt.comp (continuousAt_affineFrameOperator_inv frame h hparseval)
      have hvalue : ((affineFrameOperator frame h 0)⁻¹ *ᵥ (frameᵀ *ᵥ tightDir T))
          ⬝ᵥ (shift *ᵥ (frameᵀ *ᵥ tightDir T))
          = (frameᵀ *ᵥ tightDir T) ⬝ᵥ (shift *ᵥ (frameᵀ *ᵥ tightDir T)) := by
        rw [affineFrameOperator_zero frame h hparseval, inv_one, Matrix.one_mulVec]
      have htendsto : Tendsto (fun step => ((affineFrameOperator frame h step)⁻¹
          *ᵥ (frameᵀ *ᵥ tightDir T)) ⬝ᵥ (shift *ᵥ (frameᵀ *ᵥ tightDir T))) (𝓝 0)
          (𝓝 ((frameᵀ *ᵥ tightDir T) ⬝ᵥ (shift *ᵥ (frameᵀ *ᵥ tightDir T)))) := by
        rw [← hvalue]
        exact hcont.tendsto
      exact (htendsto.eventually_const_lt hpos).mono fun step hstep _ => hstep
    · exact Filter.Eventually.of_forall fun step hstep => absurd hstep hpos
  obtain ⟨radiusSlope, hradiusSlope, hball⟩ := Metric.eventually_nhds_iff.mp hevSlope
  have hminPos : 0 < min radius radiusSlope := lt_min hradius hradiusSlope
  set step : ℝ := min radius radiusSlope / 2 with hstepdef
  have hstepPos : 0 < step := half_pos hminPos
  have hstepLt : step < min radius radiusSlope := half_lt_self hminPos
  have hstepAbs : |step| < radius := by
    rw [abs_of_pos hstepPos]
    exact hstepLt.trans_le (min_le_left _ _)
  have hnear : dist step 0 < radiusSlope := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hstepPos]
    exact hstepLt.trans_le (min_le_right _ _)
  have hslopeStep := hball hnear
  obtain ⟨hscale, hatom, hunitRaw, hweight, hinactive⟩ := hfacts step hstepAbs
  have hunit : IsUnit (affineFrameOperator frame h step).det := hunitRaw
  have hdeficit : affineDeficit h dt w v step = 0 := by
    rw [affineDeficit_shareDirection dt w v step hwne hwsum, hdtSum, mul_zero, neg_zero]
  let curvePoint : ChartPoint 6 3 := affineChartPoint design h dt v step hunitRaw hweight
  have hconfig : ((curvePoint.chart, curvePoint.weight) :
      (Fin 6 → Fin 6 → ℝ) × (Fin 6 → ℝ)) = affineConfig design h dt v step := rfl
  -- the scales, the weights and the frame operator of the moved point
  have hscaleEq : ∀ atomIndex,
      affineFrameScale h step atomIndex = 1 + step * coord atomIndex := by
    intro atomIndex
    have hne := hwne atomIndex
    have hcancel : step * (w atomIndex * coord atomIndex) / w atomIndex
        = step * coord atomIndex := by
      field_simp
    rw [affineFrameScale_shareDirection dt w step atomIndex hne]
    exact congrArg (fun term => 1 + term) hcancel
  have hmovedWeight : ∀ atomIndex, curvePoint.weight atomIndex
      = w atomIndex * affineFrameScale h step atomIndex - v := by
    intro atomIndex
    show affineWeight h dt w v step atomIndex = _
    rw [affineWeight_shareDirection dt w v step hwne hwsum atomIndex, hdtSum,
      hscaleEq atomIndex]
    simp only [hdtdef, mul_zero, zero_div, sub_zero]
    ring
  have hG : affineFrameOperator frame h step = 1 + step • shift := by
    have hdiag : Matrix.diagonal (affineFrameScale h step)
        = (1 : Matrix (Fin 6) (Fin 6) ℝ) + step • Matrix.diagonal coord := by
      ext rowIndex colIndex
      rcases eq_or_ne rowIndex colIndex with rfl | hne
      · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq,
          Matrix.one_apply_eq, smul_eq_mul]
        exact hscaleEq rowIndex
      · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply_ne _ hne,
          Matrix.one_apply_ne hne, smul_eq_mul, mul_zero, add_zero]
    rw [affineFrameOperator, affineRoot_mul_self h step (fun atomIndex => (hscale atomIndex).le),
      hdiag, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hparseval, Matrix.mul_smul,
      Matrix.smul_mul, hcoord]
  have hGvec : ∀ vec : Fin 3 → ℝ,
      affineFrameOperator frame h step *ᵥ vec = vec + step • (shift *ᵥ vec) := fun vec => by
    rw [hG, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  have hGinv : ∀ vec : Fin 3 → ℝ, affineFrameOperator frame h step
      *ᵥ ((affineFrameOperator frame h step)⁻¹ *ᵥ vec) = vec := fun vec => by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  -- the facts of one argmax triple of the crux
  have hcardOf : ∀ T ∈ chartArgmaxFamily point, T.card = 3 := fun T hT =>
    ((mem_chartArgmaxFamily_iff point T).mp hT).1
  have hactiveValue : ∀ T ∈ chartArgmaxFamily point,
      chartBlockValue 3 ((point.chart, point.weight) :
        (Fin 6 → Fin 6 → ℝ) × (Fin 6 → ℝ)) T = v := fun T hT =>
    le_antisymm (chartBlockValue_le_chartObjective point (hcardOf T hT))
      ((mem_chartArgmaxFamily_iff point T).mp hT).2
  have hframeChart : ∀ vec : Fin 6 → ℝ, frame *ᵥ (frameᵀ *ᵥ vec) = point.chart *ᵥ vec :=
    fun vec => scaledAtomRows_mulVec_transpose_mulVec design vec
  have hrow : ∀ T ∈ chartArgmaxFamily point, ∀ atomIndex ∈ T,
      (frame *ᵥ (frameᵀ *ᵥ tightDir T)) atomIndex = w atomIndex * tightDir T atomIndex := by
    intro T hT atomIndex hmem
    rw [hframeChart]
    exact TransverseAtom.chart_mulVec_apply_of_isChartTightDirection (htight T hT) hmem
  have hlevelRow : ∀ T ∈ chartArgmaxFamily point, ∀ atomIndex,
      tightDir T atomIndex * (frame *ᵥ (frameᵀ *ᵥ tightDir T)) atomIndex
        = w atomIndex * tightDir T atomIndex ^ 2 := by
    intro T hT atomIndex
    by_cases hmem : atomIndex ∈ T
    · rw [hrow T hT atomIndex hmem]
      ring
    · rw [(htight T hT).hasSupport atomIndex hmem]
      ring
  have hprobeSupport : ∀ T ∈ chartArgmaxFamily point, ∀ atomIndex, atomIndex ∉ T →
      dividedDir h step (tightDir T) atomIndex = 0 := fun T hT atomIndex hnot =>
    dividedDir_eq_zero h step ((htight T hT).hasSupport atomIndex hnot)
  have hprobePos : ∀ T ∈ chartArgmaxFamily point,
      0 < dividedDir h step (tightDir T) ⬝ᵥ dividedDir h step (tightDir T) := by
    intro T hT
    refine dotProduct_self_pos fun hzero => ?_
    have hback := affineRoot_mulVec_dividedDir h step hscale (tightDir T)
    rw [hzero, Matrix.mulVec_zero] at hback
    have hunitDir := (htight T hT).isUnit
    rw [← hback, dotProduct_zero] at hunitDir
    exact zero_ne_one hunitDir
  have hshareSum : ∀ T : Finset (Fin 6),
      ∑ atomIndex, dt atomIndex * (point.chart *ᵥ tightDir T) atomIndex ^ 2 / w atomIndex
        = (frameᵀ *ᵥ tightDir T) ⬝ᵥ (shift *ᵥ (frameᵀ *ᵥ tightDir T)) := by
    intro T
    rw [← hcoord, dotProduct_rowDyad_mulVec]
    refine Finset.sum_congr rfl fun atomIndex _ => ?_
    have hne := hwne atomIndex
    rw [hframeChart]
    show w atomIndex * coord atomIndex * (point.chart *ᵥ tightDir T) atomIndex ^ 2
        / w atomIndex
      = coord atomIndex * (point.chart *ᵥ tightDir T) atomIndex
        * (point.chart *ᵥ tightDir T) atomIndex
    field_simp
  -- a triple with a positive slope goes strictly below the value
  have hposLt : ∀ T ∈ chartArgmaxFamily point,
      0 < (frameᵀ *ᵥ tightDir T) ⬝ᵥ (shift *ᵥ (frameᵀ *ᵥ tightDir T)) →
      chartBlockValue 3 ((curvePoint.chart, curvePoint.weight) :
        (Fin 6 → Fin 6 → ℝ) × (Fin 6 → ℝ)) T < v := by
    intro T hT hpos
    refine chartBlockValue_lt_of_probe curvePoint (hcardOf T hT) (hprobeSupport T hT)
      (hprobePos T hT) ?_
    have hform : dividedDir h step (tightDir T)
          ⬝ᵥ (chartStationaryGap curvePoint.chart curvePoint.weight
            *ᵥ dividedDir h step (tightDir T))
        = (frameᵀ *ᵥ tightDir T)
            ⬝ᵥ ((affineFrameOperator frame h step)⁻¹ *ᵥ (frameᵀ *ᵥ tightDir T))
          - (frameᵀ *ᵥ tightDir T) ⬝ᵥ (frameᵀ *ᵥ tightDir T)
          + v * (dividedDir h step (tightDir T) ⬝ᵥ dividedDir h step (tightDir T)) :=
      dotProduct_gap_mulVec_dividedDir frame h step hscale hmovedWeight (hlevelRow T hT)
    have himage : (affineFrameOperator frame h step)⁻¹ *ᵥ (frameᵀ *ᵥ tightDir T)
        + step • (shift *ᵥ ((affineFrameOperator frame h step)⁻¹ *ᵥ (frameᵀ *ᵥ tightDir T)))
        = frameᵀ *ᵥ tightDir T :=
      (hGvec _).symm.trans (hGinv (frameᵀ *ᵥ tightDir T))
    have halgebra := shift_inverse_form hshift himage
    have hdrop : 0 < step * (((affineFrameOperator frame h step)⁻¹ *ᵥ (frameᵀ *ᵥ tightDir T))
        ⬝ᵥ (shift *ᵥ (frameᵀ *ᵥ tightDir T))) := mul_pos hstepPos (hslopeStep T hT hpos)
    rw [hform]
    linarith
  -- a triple with a zero slope is a share-flat triple of the kernel
  have hshare : ∀ T : Finset (Fin 6),
      (frameᵀ *ᵥ tightDir T) ⬝ᵥ (shift *ᵥ (frameᵀ *ᵥ tightDir T)) = 0 →
      ∑ atomIndex, dt atomIndex * (point.chart *ᵥ tightDir T) atomIndex ^ 2 / w atomIndex
        = 0 := fun T hzero => by rw [hshareSum T, hzero]
  have hflatLe : ∀ T ∈ chartArgmaxFamily point,
      (frameᵀ *ᵥ tightDir T) ⬝ᵥ (shift *ᵥ (frameᵀ *ᵥ tightDir T)) = 0 →
      chartBlockValue 3 ((curvePoint.chart, curvePoint.weight) :
        (Fin 6 → Fin 6 → ℝ) × (Fin 6 → ℝ)) T ≤ v := by
    intro T hT hzero
    obtain ⟨ha, htightDesign, hflatDesign⟩ :=
      shareFlat_witness crux hdata hfloorRaw hT dt (hshare T hzero)
    have hbound := chartBlockValue_affineChartPoint_le crux h dt step hscale hatom hunitRaw
      hweight hfloorRaw (hcardOf T hT) (hactiveValue T hT) _ ha htightDesign hflatDesign
    rw [hdeficit, zero_div, sub_zero] at hbound
    exact hbound
  have hflatLt : ∀ T ∈ chartArgmaxFamily point,
      (frameᵀ *ᵥ tightDir T) ⬝ᵥ (shift *ᵥ (frameᵀ *ᵥ tightDir T)) = 0 →
      shift *ᵥ (frameᵀ *ᵥ tightDir T) ≠ 0 →
      chartBlockValue 3 ((curvePoint.chart, curvePoint.weight) :
        (Fin 6 → Fin 6 → ℝ) × (Fin 6 → ℝ)) T < v := by
    intro T hT hzero hmove
    obtain ⟨ha, htightDesign, hflatDesign⟩ :=
      shareFlat_witness crux hdata hfloorRaw hT dt (hshare T hzero)
    have hmotion : point.chart *ᵥ (fun atomIndex =>
        dt atomIndex / w atomIndex * (point.chart *ᵥ tightDir T) atomIndex) ≠ 0 := by
      intro hstill
      apply hmove
      have hvecEq : (fun atomIndex =>
          dt atomIndex / w atomIndex * (point.chart *ᵥ tightDir T) atomIndex)
          = Matrix.diagonal coord *ᵥ (frame *ᵥ (frameᵀ *ᵥ tightDir T)) := by
        funext atomIndex
        have hne := hwne atomIndex
        rw [Matrix.mulVec_diagonal, hframeChart]
        show w atomIndex * coord atomIndex / w atomIndex
            * (point.chart *ᵥ tightDir T) atomIndex
          = coord atomIndex * (point.chart *ᵥ tightDir T) atomIndex
        field_simp
      have hshiftVec : shift *ᵥ (frameᵀ *ᵥ tightDir T)
          = frameᵀ *ᵥ (Matrix.diagonal coord *ᵥ (frame *ᵥ (frameᵀ *ᵥ tightDir T))) := by
        rw [← hcoord, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have hpull : frameᵀ *ᵥ (point.chart *ᵥ (fun atomIndex =>
            dt atomIndex / w atomIndex * (point.chart *ᵥ tightDir T) atomIndex))
          = frameᵀ *ᵥ (fun atomIndex =>
            dt atomIndex / w atomIndex * (point.chart *ᵥ tightDir T) atomIndex) :=
        transpose_mulVec_chart_mulVec design _
      rw [hstill, Matrix.mulVec_zero, hvecEq, ← hshiftVec] at hpull
      exact hpull.symm
    have hmotion' := shareFlat_motion crux hdata hfloorRaw hT dt step hstepPos.ne' hscale hmotion
    have hbound := chartBlockValue_affineChartPoint_lt crux h dt step hscale hatom hunitRaw
      hweight hfloorRaw (hcardOf T hT) (hactiveValue T hT) _ ha htightDesign hflatDesign hmotion'
    rw [hdeficit, zero_div, sub_zero] at hbound
    exact hbound
  have hactiveLe : ∀ T ∈ chartArgmaxFamily point,
      chartBlockValue 3 ((curvePoint.chart, curvePoint.weight) :
        (Fin 6 → Fin 6 → ℝ) × (Fin 6 → ℝ)) T ≤ v := by
    intro T hT
    rcases (hnonneg T hT).lt_or_eq with hpos | hzero
    · exact (hposLt T hT hpos).le
    · exact hflatLe T hT hzero.symm
  have hactiveLt : ∀ T ∈ chartArgmaxFamily point, shift *ᵥ (frameᵀ *ᵥ tightDir T) ≠ 0 →
      chartBlockValue 3 ((curvePoint.chart, curvePoint.weight) :
        (Fin 6 → Fin 6 → ℝ) × (Fin 6 → ℝ)) T < v := by
    intro T hT hmove
    rcases (hnonneg T hT).lt_or_eq with hpos | hzero
    · exact hposLt T hT hpos
    · exact hflatLt T hT hzero.symm hmove
  have hinactiveLt : ∀ T : Finset (Fin 6), T.card = 3 → T ∉ chartArgmaxFamily point →
      chartBlockValue 3 ((curvePoint.chart, curvePoint.weight) :
        (Fin 6 → Fin 6 → ℝ) × (Fin 6 → ℝ)) T < v := by
    intro T hcard hnot
    have hlt := chartBlockValue_lt_chartObjective_of_notMem_chartArgmaxFamily point hcard hnot
    rw [hconfig]
    exact hinactive T ((mem_chartCandidates_iff 6 3 T).mpr hcard) hlt
  -- the moved point is a global minimiser with the same value
  have hle : chartObjective curvePoint ≤ v := by
    refine chartObjective_le_of_forall_chartBlockValue_le curvePoint v fun T hcard => ?_
    by_cases hT : T ∈ chartArgmaxFamily point
    · exact hactiveLe T hT
    · exact (hinactiveLt T hcard hT).le
  have hobj : chartObjective curvePoint = v :=
    le_antisymm hle (crux.isChartMinimiser curvePoint)
  have hsubset : ∀ T ∈ chartArgmaxFamily curvePoint,
      T ∈ chartArgmaxFamily point ∧ shift *ᵥ (frameᵀ *ᵥ tightDir T) = 0 := by
    intro T hT
    obtain ⟨hcard, hge⟩ := (mem_chartArgmaxFamily_iff curvePoint T).mp hT
    rw [hobj] at hge
    have hTF : T ∈ chartArgmaxFamily point := by
      by_contra hnot
      exact absurd hge (not_le.mpr (hinactiveLt T hcard hnot))
    refine ⟨hTF, ?_⟩
    by_contra hne
    exact absurd hge (not_le.mpr (hactiveLt T hTF hne))
  -- the tight selection of the moved point
  have hfixedOp : ∀ T : Finset (Fin 6), shift *ᵥ (frameᵀ *ᵥ tightDir T) = 0 →
      affineFrameOperator frame h step *ᵥ (frameᵀ *ᵥ tightDir T) = frameᵀ *ᵥ tightDir T := by
    intro T hzero
    rw [hGvec, hzero, smul_zero, add_zero]
  have hfixed : ∀ T : Finset (Fin 6), shift *ᵥ (frameᵀ *ᵥ tightDir T) = 0 →
      (affineFrameOperator frame h step)⁻¹ *ᵥ (frameᵀ *ᵥ tightDir T)
        = frameᵀ *ᵥ tightDir T := by
    intro T hzero
    calc (affineFrameOperator frame h step)⁻¹ *ᵥ (frameᵀ *ᵥ tightDir T)
        = (affineFrameOperator frame h step)⁻¹
          *ᵥ (affineFrameOperator frame h step *ᵥ (frameᵀ *ᵥ tightDir T)) := by
          rw [hfixedOp T hzero]
      _ = frameᵀ *ᵥ tightDir T := by
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
  have hex : ∀ T : Finset (Fin 6), ∃ dir : Fin 6 → ℝ, T ∈ chartArgmaxFamily curvePoint →
      IsChartTightDirection curvePoint.chart curvePoint.weight v T dir
        ∧ ∃ scalar : ℝ, dir = scalar • dividedDir h step (tightDir T) := by
    intro T
    by_cases hT : T ∈ chartArgmaxFamily curvePoint
    · obtain ⟨hTF, hzero⟩ := hsubset T hT
      have hvector : IsChartTightVector curvePoint.chart curvePoint.weight v T
          (dividedDir h step (tightDir T)) :=
        ⟨hprobeSupport T hTF, fun atomIndex hmem =>
          gap_mulVec_dividedDir_apply frame h step hscale hmovedWeight (hfixed T hzero)
            (hrow T hTF atomIndex hmem)⟩
      have hne : dividedDir h step (tightDir T) ≠ 0 := fun hvanish => by
        have hpos := hprobePos T hTF
        rw [hvanish, dotProduct_zero] at hpos
        exact lt_irrefl 0 hpos
      obtain ⟨scalar, _, hdir⟩ :=
        exists_pos_isChartTightDirection_smul_of_isChartTightVector hvector hne
      exact ⟨scalar • dividedDir h step (tightDir T), fun _ => ⟨hdir, scalar, rfl⟩⟩
    · exact ⟨0, fun hmem => absurd hmem hT⟩
  choose tightDir' htightDir' using hex
  -- the moved crux and the span theorem at this crux
  obtain ⟨crux', hcrux'⟩ := exists_sixThreeCrux_of_chartPoint curvePoint hweight
    (fun other => by rw [hobj]; exact crux.isChartMinimiser other)
    (by rw [hobj]; exact crux.hasNegativeChartValue)
  have hchart' : (chartPointOfDesign crux'.design).chart = affineChart frame h step :=
    congrArg ChartPoint.chart hcrux'
  have hspan : ∀ probe : Fin 3 → ℝ,
      (∀ T ∈ chartArgmaxFamily curvePoint, probe ⬝ᵥ (frameᵀ *ᵥ tightDir T) = 0) →
      probe = 0 := by
    intro probe hprobe
    have hnormalZero : (scaledAtomRows crux'.design)ᵀ
        *ᵥ (affineRoot h step *ᵥ (frame *ᵥ probe)) = 0 := by
      refine crux'.normal_eq_zero_of_forall_perp (tightDir := tightDir') ?_ _ ?_
      · intro T hT
        rw [hcrux'] at hT ⊢
        rw [hobj]
        exact (htightDir' T hT).1
      · intro T hT
        rw [hcrux'] at hT
        obtain ⟨_, scalar, hscalar⟩ := htightDir' T hT
        obtain ⟨_, hzero⟩ := hsubset T hT
        have hmovedChart : affineChart frame h step *ᵥ dividedDir h step (tightDir T)
            = affineRoot h step *ᵥ (frame *ᵥ (frameᵀ *ᵥ tightDir T)) := by
          rw [affineChart_mulVec_dividedDir frame h step hscale (tightDir T), hfixed T hzero]
        rw [mulVec_dotProduct_eq, Matrix.transpose_transpose,
          scaledAtomRows_mulVec_transpose_mulVec, hchart', hscalar, Matrix.mulVec_smul,
          dotProduct_smul, hmovedChart, root_frame_dotProduct, hfixedOp T hzero, hprobe T hT,
          smul_zero]
    have hzetaZero : affineRoot h step *ᵥ (frame *ᵥ probe) = 0 := by
      have himage : scaledAtomRows crux'.design
          *ᵥ ((scaledAtomRows crux'.design)ᵀ *ᵥ (affineRoot h step *ᵥ (frame *ᵥ probe)))
          = affineRoot h step *ᵥ (frame *ᵥ probe) := by
        rw [scaledAtomRows_mulVec_transpose_mulVec, hchart',
          affineChart_mulVec_root_frame frame h step hunit probe]
      rw [← himage, hnormalZero, Matrix.mulVec_zero]
    have hoperatorZero : affineFrameOperator frame h step *ᵥ probe = 0 := by
      have hsplit : affineFrameOperator frame h step *ᵥ probe
          = frameᵀ *ᵥ (affineRoot h step *ᵥ (affineRoot h step *ᵥ (frame *ᵥ probe))) := by
        simp only [affineFrameOperator, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [hsplit, hzetaZero, Matrix.mulVec_zero, Matrix.mulVec_zero]
    calc probe
        = (affineFrameOperator frame h step)⁻¹
          *ᵥ (affineFrameOperator frame h step *ᵥ probe) := by
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
      _ = 0 := by rw [hoperatorZero, Matrix.mulVec_zero]
  -- each row of the shift is orthogonal to the tight vectors of the moved crux
  ext rowIndex colIndex
  have hrowZero : (fun col => shift rowIndex col) = 0 := hspan _ fun T hT =>
    congrFun (hsubset T hT).2 rowIndex
  exact congrFun hrowZero colIndex

/-- **THE INTERIOR THEOREM.**  Let `N` have the values `w_cᵀ N w_c = (t_c + v) / 6` at the frame
rows of a crux.  Let `R` be a symmetric matrix with `a_T ⬝ R a_T ≥ 0` at the tight vector
`a_T = Wᵀ y_T` of each argmax triple of one tight selection, and with `tr(N R) = 0`.  Then
`R = 0`.  The matrix `N` is in the interior of the cone of the tight dyads `a_T a_Tᵀ`.  The case
`R = n nᵀ` is the regular quadric. -/
theorem SixThreeCrux.shift_eq_zero_of_nonneg_of_trace_eq_zero (crux : SixThreeCrux)
    {form shift : Matrix (Fin 3) (Fin 3) ℝ} (hshift : shiftᵀ = shift)
    (hrows : ∀ atomIndex : Fin 6,
      scaledAtomRows crux.design atomIndex ⬝ᵥ (form *ᵥ scaledAtomRows crux.design atomIndex)
        = ((chartPointOfDesign crux.design).weight atomIndex
          + chartObjective (chartPointOfDesign crux.design)) * (6 : ℝ)⁻¹)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hnonneg : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      0 ≤ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple)
        ⬝ᵥ (shift *ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple)))
    (htrace : Matrix.trace (form * shift) = 0) : shift = 0 := by
  obtain ⟨coord, hcoord⟩ := crux.exists_rowDyadCoordinates hshift
  have hsum := sum_levelWeight_mul_coord_eq hrows coord
  rw [hcoord, htrace, mul_zero] at hsum
  exact crux.shift_eq_zero_of_rowDyadCoordinates hshift hcoord hsum htight hnonneg

end Gtz
