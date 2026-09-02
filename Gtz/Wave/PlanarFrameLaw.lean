/-
# The planar frame law

This module lands the law of ledger addendum forty-six. Fix a design of size six
and rank three, a value `v`, an axis atom `c`, and a positive vector `ν` on the five
atoms off the axis. Let `p_e = Π g_e` be the projection of the atom `g_e` on the
plane orthogonal to `g_c`, let `σ_e` be the padded weight of the corner law
(`cornerPaddedWeightRaw`), and put

    F₂ = Σ_e ν_e t_e p_e p_eᵀ,      θ₂ = Σ_e ν_e σ_e.

If `F₂ − λ Π` is positive semidefinite for a level `λ > θ₂`, then the chart
objective is strictly above `v` (`lt_chartObjective_of_planarFrame`). At a crux
the objective equals the value, so every such level satisfies `λ ≤ θ₂`
(`SixThreeCrux.planarFrame_level_le`).

## The argument

The corner law of `Gtz/Wave/CornerThresholdLaw.lean` is the uniform case `ν = 1`:
then `F₂ = Π` and `θ₂` is the padded total. The general `ν` reweights the planar
design. The matrix `M = F₂ + g_c g_cᵀ` is positive definite, so
`exists_congruence_to_one` gives `R` with `Rᵀ M R = 1`. The rows
`√ν_e √t_e (Rᵀ p_e)` form a five-by-three matrix `W` with `Wᵀ W = 1 − (Rᵀ g_c)(Rᵀ g_c)ᵀ`
and `W (Rᵀ g_c) = 0`, so `W Wᵀ` is a symmetric idempotent of trace two. With the
weights `ν_e σ_e / θ₂` it is a chart point of size five and rank two
(`planarFrameChartPoint`), and `chartGtz_five_two` gives a weakly dominating pair.

The pair pulls back through two facts. First, `R Rᵀ` inverts `M`, so
`F₂ (R Rᵀ q) = q` for every planar `q`. Second, the identity
`F₂² − λ F₂ = (F₂ − λ Π)² + λ (F₂ − λ Π)` reads, at the vector `R Rᵀ q`, as
`λ |Rᵀ q|² ≤ |q|²` (`lam_mul_transpose_mulVec_le`). The dominating pair therefore
satisfies `Gram(p)[{a,b}] ⪰ (λ / θ₂) diag(σ_a, σ_b)` with `λ / θ₂ > 1`
(`exists_scaled_pair_of_planarFrame`), and the corner identity of the corner law
turns that strict padded pair into a level block strictly above `v`
(`posDef_gap_triple_sub_smul_of_scaled_pair`).

## What is consumed

The law consumes the argmax condition of the crux on every triple through the axis
at the same time, through the proved rank-two case. The uniform `ν` recovers the
corner slack law (`cornerPaddedTotal_lt_one`); the general `ν` is new.
-/
import Gtz.Wave.CornerThresholdLaw
import Gtz.Wave.FiveAtomFrameLaw

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

variable {activeIndex : Type*}

/-! ### The planar atoms, the plane projector, the planar frame, and its level -/

/-- The planar atom `Π g_e` of the atom `e` off the axis. -/
noncomputable def planarAtom (design : WeightedDesign 6 3) (axisIndex : Fin 6) (index : Fin 5) :
    Fin 3 → ℝ :=
  planeProject (design.atom axisIndex) (design.atom (axisIndex.succAbove index))

/-- The plane projector `1 − g_c g_cᵀ / (g_c ⬝ g_c)`. -/
noncomputable def axisPlaneProjector (design : WeightedDesign 6 3) (axisIndex : Fin 6) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  1 - (1 / (design.atom axisIndex ⬝ᵥ design.atom axisIndex)) • atomMatrix (design.atom axisIndex)

/-- The planar frame `Σ_e ν_e t_e p_e p_eᵀ` of the five planar atoms under `ν`. -/
noncomputable def planarFrame (design : WeightedDesign 6 3) (axisIndex : Fin 6)
    (nu : Fin 5 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ∑ index : Fin 5, (nu index * design.weight (axisIndex.succAbove index))
    • atomMatrix (planarAtom design axisIndex index)

/-- The padded level `Σ_e ν_e σ_e` of the planar frame at the value `v`. -/
noncomputable def planarLevel (design : WeightedDesign 6 3) (axisIndex : Fin 6)
    (nu : Fin 5 → ℝ) (value : ℝ) : ℝ :=
  ∑ index : Fin 5, nu index * cornerPaddedWeightRaw design axisIndex value index

/-- The planar frame plus the axis atom matrix. -/
noncomputable def planarFrameFull (design : WeightedDesign 6 3) (axisIndex : Fin 6)
    (nu : Fin 5 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  planarFrame design axisIndex nu + atomMatrix (design.atom axisIndex)

theorem axisPlaneProjector_transpose (design : WeightedDesign 6 3) (axisIndex : Fin 6) :
    (axisPlaneProjector design axisIndex)ᵀ = axisPlaneProjector design axisIndex := by
  rw [axisPlaneProjector, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul,
    transpose_eq_of_isHermitian (posSemidef_atomMatrix _).1]

theorem planarFrame_transpose (design : WeightedDesign 6 3) (axisIndex : Fin 6)
    (nu : Fin 5 → ℝ) : (planarFrame design axisIndex nu)ᵀ = planarFrame design axisIndex nu := by
  rw [planarFrame, Matrix.transpose_sum]
  exact Finset.sum_congr rfl fun index _ => by
    rw [Matrix.transpose_smul, transpose_eq_of_isHermitian (posSemidef_atomMatrix _).1]

theorem planarFrameFull_transpose (design : WeightedDesign 6 3) (axisIndex : Fin 6)
    (nu : Fin 5 → ℝ) :
    (planarFrameFull design axisIndex nu)ᵀ = planarFrameFull design axisIndex nu := by
  rw [planarFrameFull, Matrix.transpose_add, planarFrame_transpose,
    transpose_eq_of_isHermitian (posSemidef_atomMatrix _).1]

/-- The plane projector acts as the plane projection. -/
theorem axisPlaneProjector_mulVec (design : WeightedDesign 6 3) (axisIndex : Fin 6)
    (probe : Fin 3 → ℝ) :
    axisPlaneProjector design axisIndex *ᵥ probe = planeProject (design.atom axisIndex) probe := by
  rw [axisPlaneProjector, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    atomMatrix_mulVec_eq_dot_smul, smul_smul, planeProject]
  congr 2
  ring

/-- A planar vector is fixed by the plane projector. -/
theorem axisPlaneProjector_mulVec_of_planar (design : WeightedDesign 6 3) (axisIndex : Fin 6)
    {probe : Fin 3 → ℝ} (hprobe : design.atom axisIndex ⬝ᵥ probe = 0) :
    axisPlaneProjector design axisIndex *ᵥ probe = probe := by
  rw [axisPlaneProjector_mulVec, planeProject, hprobe, zero_div, zero_smul, sub_zero]

/-- The quadratic form of the plane projector is the planar Gram entry. -/
theorem dotProduct_axisPlaneProjector_mulVec (design : WeightedDesign 6 3) (axisIndex : Fin 6)
    (haxis : design.atom axisIndex ⬝ᵥ design.atom axisIndex ≠ 0) (left right : Fin 3 → ℝ) :
    left ⬝ᵥ (axisPlaneProjector design axisIndex *ᵥ right)
      = planeProject (design.atom axisIndex) left
        ⬝ᵥ planeProject (design.atom axisIndex) right := by
  rw [axisPlaneProjector_mulVec, dotProduct_planeProject,
    planeProject_dotProduct_planeProject _ _ _ haxis]

theorem axis_dotProduct_planarAtom (design : WeightedDesign 6 3) (axisIndex : Fin 6)
    (haxis : design.atom axisIndex ⬝ᵥ design.atom axisIndex ≠ 0) (index : Fin 5) :
    design.atom axisIndex ⬝ᵥ planarAtom design axisIndex index = 0 :=
  axis_dotProduct_planeProject _ _ haxis

/-- The planar frame applied to a vector. -/
theorem planarFrame_mulVec (design : WeightedDesign 6 3) (axisIndex : Fin 6) (nu : Fin 5 → ℝ)
    (probe : Fin 3 → ℝ) :
    planarFrame design axisIndex nu *ᵥ probe
      = ∑ index : Fin 5, (nu index * design.weight (axisIndex.succAbove index)
          * (planarAtom design axisIndex index ⬝ᵥ probe)) • planarAtom design axisIndex index := by
  rw [planarFrame, Matrix.sum_mulVec]
  exact Finset.sum_congr rfl fun index _ => by
    rw [Matrix.smul_mulVec, atomMatrix_mulVec_eq_dot_smul, smul_smul]

/-- The image of the planar frame is planar. -/
theorem axis_dotProduct_planarFrame_mulVec (design : WeightedDesign 6 3) (axisIndex : Fin 6)
    (haxis : design.atom axisIndex ⬝ᵥ design.atom axisIndex ≠ 0) (nu : Fin 5 → ℝ)
    (probe : Fin 3 → ℝ) :
    design.atom axisIndex ⬝ᵥ (planarFrame design axisIndex nu *ᵥ probe) = 0 := by
  rw [planarFrame_mulVec, dotProduct_sum]
  exact Finset.sum_eq_zero fun index _ => by
    rw [dotProduct_smul, axis_dotProduct_planarAtom design axisIndex haxis, smul_zero]

/-- The planar frame kills the axis. -/
theorem planarFrame_mulVec_axis (design : WeightedDesign 6 3) (axisIndex : Fin 6)
    (haxis : design.atom axisIndex ⬝ᵥ design.atom axisIndex ≠ 0) (nu : Fin 5 → ℝ) :
    planarFrame design axisIndex nu *ᵥ design.atom axisIndex = 0 := by
  rw [planarFrame_mulVec]
  exact Finset.sum_eq_zero fun index _ => by
    rw [dotProduct_comm, axis_dotProduct_planarAtom design axisIndex haxis, mul_zero, zero_smul]

/-! ### The square identity at a planar image -/

/-- **THE SQUARE IDENTITY.** If `F₂ − λ Π` is positive semidefinite and `F₂ z = q` with `q`
planar, then `λ (z ⬝ q) ≤ q ⬝ q`. The identity behind it is
`F₂² − λ F₂ = (F₂ − λ Π)² + λ (F₂ − λ Π)`. -/
theorem planar_norm_bound (design : WeightedDesign 6 3) (axisIndex : Fin 6)
    (haxis : design.atom axisIndex ⬝ᵥ design.atom axisIndex ≠ 0) (nu : Fin 5 → ℝ) {lam : ℝ}
    (hlam : 0 < lam)
    (hpsd : (planarFrame design axisIndex nu - lam • axisPlaneProjector design axisIndex).PosSemidef)
    {image probe : Fin 3 → ℝ} (himage : design.atom axisIndex ⬝ᵥ image = 0)
    (hprobe : planarFrame design axisIndex nu *ᵥ probe = image) :
    lam * (probe ⬝ᵥ image) ≤ image ⬝ᵥ image := by
  set projected := axisPlaneProjector design axisIndex *ᵥ probe with hprojected
  have hform : 0 ≤ probe ⬝ᵥ (image - lam • projected) := by
    have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 probe
    rwa [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, hprobe] at h
  have hsquare : 0 ≤ (image - lam • projected) ⬝ᵥ (image - lam • projected) :=
    dotProduct_self_nonneg _
  have hprojImage : axisPlaneProjector design axisIndex *ᵥ image = image :=
    axisPlaneProjector_mulVec_of_planar design axisIndex himage
  have hprojPlanar : design.atom axisIndex ⬝ᵥ projected = 0 := by
    rw [hprojected, axisPlaneProjector_mulVec]
    exact axis_dotProduct_planeProject _ _ haxis
  have hsym : image ⬝ᵥ projected = probe ⬝ᵥ image := by
    rw [hprojected, dotProduct_mulVec, ← Matrix.mulVec_transpose, axisPlaneProjector_transpose,
      hprojImage, dotProduct_comm]
  have hidem : projected ⬝ᵥ projected = probe ⬝ᵥ projected := by
    conv_lhs => rw [hprojected]
    rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, axisPlaneProjector_transpose,
      axisPlaneProjector_mulVec_of_planar design axisIndex hprojPlanar, dotProduct_comm]
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    at hform hsquare
  rw [dotProduct_comm projected image, hsym, hidem] at hsquare
  nlinarith [mul_nonneg hlam.le hform, hsquare]

/-! ### The congruence -/

/-- The full frame is positive definite when the planar frame dominates a positive multiple
of the plane projector. -/
theorem planarFrameFull_posDef (design : WeightedDesign 6 3) (axisIndex : Fin 6)
    (haxis : design.atom axisIndex ⬝ᵥ design.atom axisIndex ≠ 0) (nu : Fin 5 → ℝ) {lam : ℝ}
    (hlam : 0 < lam)
    (hpsd : (planarFrame design axisIndex nu - lam • axisPlaneProjector design axisIndex).PosSemidef) :
    (planarFrameFull design axisIndex nu).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun probe hprobe => ?_⟩
  · exact isHermitian_of_transpose_eq (planarFrameFull_transpose design axisIndex nu)
  rw [star_trivial, planarFrameFull, Matrix.add_mulVec, dotProduct_add,
    atomMatrix_mulVec_eq_dot_smul, dotProduct_smul, smul_eq_mul,
    dotProduct_comm probe (design.atom axisIndex)]
  have hform : lam * (probe ⬝ᵥ (axisPlaneProjector design axisIndex *ᵥ probe))
      ≤ probe ⬝ᵥ (planarFrame design axisIndex nu *ᵥ probe) := by
    have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 probe
    rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul] at h
    linarith
  have hprojNonneg : 0 ≤ probe ⬝ᵥ (axisPlaneProjector design axisIndex *ᵥ probe) := by
    rw [dotProduct_axisPlaneProjector_mulVec design axisIndex haxis]
    exact dotProduct_self_nonneg _
  by_cases haxisProbe : design.atom axisIndex ⬝ᵥ probe = 0
  · rw [axisPlaneProjector_mulVec_of_planar design axisIndex haxisProbe] at hform
    have hpos : 0 < probe ⬝ᵥ probe :=
      lt_of_le_of_ne (dotProduct_self_nonneg _)
        fun h => hprobe (dotProduct_self_eq_zero.mp h.symm)
    rw [haxisProbe]
    nlinarith [mul_pos hlam hpos]
  · have hsq : 0 < (design.atom axisIndex ⬝ᵥ probe) * (design.atom axisIndex ⬝ᵥ probe) :=
      mul_self_pos.mpr haxisProbe
    nlinarith [mul_nonneg hlam.le hprojNonneg]

theorem planarFrameFull_mulVec_axis (design : WeightedDesign 6 3) (axisIndex : Fin 6)
    (haxis : design.atom axisIndex ⬝ᵥ design.atom axisIndex ≠ 0) (nu : Fin 5 → ℝ) :
    planarFrameFull design axisIndex nu *ᵥ design.atom axisIndex
      = (design.atom axisIndex ⬝ᵥ design.atom axisIndex) • design.atom axisIndex := by
  rw [planarFrameFull, Matrix.add_mulVec, planarFrame_mulVec_axis design axisIndex haxis,
    zero_add, atomMatrix_mulVec_eq_dot_smul]

/-- The congruence inverts the full frame on the left. -/
theorem mul_transpose_mul_planarFrameFull (design : WeightedDesign 6 3) (axisIndex : Fin 6)
    (nu : Fin 5 → ℝ) (congruence : Matrix (Fin 3) (Fin 3) ℝ)
    (hcongruence : congruenceᵀ * planarFrameFull design axisIndex nu * congruence = 1) :
    congruence * congruenceᵀ * planarFrameFull design axisIndex nu = 1 := by
  have h := mul_eq_one_comm.mp hcongruence
  rwa [← Matrix.mul_assoc] at h

/-- The congruence inverts the full frame on the right. -/
theorem planarFrameFull_mul_mul_transpose (design : WeightedDesign 6 3) (axisIndex : Fin 6)
    (nu : Fin 5 → ℝ) (congruence : Matrix (Fin 3) (Fin 3) ℝ)
    (hcongruence : congruenceᵀ * planarFrameFull design axisIndex nu * congruence = 1) :
    planarFrameFull design axisIndex nu * (congruence * congruenceᵀ) = 1 := by
  have h : congruenceᵀ * (planarFrameFull design axisIndex nu * congruence) = 1 := by
    rwa [← Matrix.mul_assoc]
  have h2 := mul_eq_one_comm.mp h
  rwa [Matrix.mul_assoc] at h2

/-- `R Rᵀ` sends the axis to the axis over its norm. -/
theorem mul_transpose_mulVec_axis (design : WeightedDesign 6 3) (axisIndex : Fin 6)
    (haxis : design.atom axisIndex ⬝ᵥ design.atom axisIndex ≠ 0) (nu : Fin 5 → ℝ)
    (congruence : Matrix (Fin 3) (Fin 3) ℝ)
    (hcongruence : congruenceᵀ * planarFrameFull design axisIndex nu * congruence = 1) :
    (congruence * congruenceᵀ) *ᵥ design.atom axisIndex
      = (1 / (design.atom axisIndex ⬝ᵥ design.atom axisIndex)) • design.atom axisIndex := by
  have h := congrArg (fun A => A *ᵥ design.atom axisIndex)
    (mul_transpose_mul_planarFrameFull design axisIndex nu congruence hcongruence)
  simp only [Matrix.one_mulVec] at h
  rw [← Matrix.mulVec_mulVec, planarFrameFull_mulVec_axis design axisIndex haxis nu,
    Matrix.mulVec_smul] at h
  calc (congruence * congruenceᵀ) *ᵥ design.atom axisIndex
      = (1 / (design.atom axisIndex ⬝ᵥ design.atom axisIndex))
          • ((design.atom axisIndex ⬝ᵥ design.atom axisIndex)
            • ((congruence * congruenceᵀ) *ᵥ design.atom axisIndex)) := by
        rw [smul_smul, one_div_mul_cancel haxis, one_smul]
    _ = _ := by rw [h]

/-- The planar frame inverts `R Rᵀ` on planar vectors. -/
theorem planarFrame_mulVec_mul_transpose_mulVec (design : WeightedDesign 6 3) (axisIndex : Fin 6)
    (haxis : design.atom axisIndex ⬝ᵥ design.atom axisIndex ≠ 0) (nu : Fin 5 → ℝ)
    (congruence : Matrix (Fin 3) (Fin 3) ℝ)
    (hcongruence : congruenceᵀ * planarFrameFull design axisIndex nu * congruence = 1)
    {image : Fin 3 → ℝ} (himage : design.atom axisIndex ⬝ᵥ image = 0) :
    planarFrame design axisIndex nu *ᵥ ((congruence * congruenceᵀ) *ᵥ image) = image := by
  have hfull : planarFrameFull design axisIndex nu *ᵥ ((congruence * congruenceᵀ) *ᵥ image)
      = image := by
    rw [Matrix.mulVec_mulVec, planarFrameFull_mul_mul_transpose design axisIndex nu congruence
      hcongruence, Matrix.one_mulVec]
  have haxisZ : design.atom axisIndex ⬝ᵥ ((congruence * congruenceᵀ) *ᵥ image) = 0 := by
    rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_mul,
      Matrix.transpose_transpose, mul_transpose_mulVec_axis design axisIndex haxis nu congruence
      hcongruence, smul_dotProduct, himage, smul_zero]
  rw [planarFrameFull, Matrix.add_mulVec, atomMatrix_mulVec_eq_dot_smul, haxisZ, zero_smul,
    add_zero] at hfull
  exact hfull

/-- **THE KEY BOUND.** For a planar vector `q`, `λ |Rᵀ q|² ≤ |q|²`. -/
theorem lam_mul_transpose_mulVec_le (design : WeightedDesign 6 3) (axisIndex : Fin 6)
    (haxis : design.atom axisIndex ⬝ᵥ design.atom axisIndex ≠ 0) (nu : Fin 5 → ℝ) {lam : ℝ}
    (hlam : 0 < lam)
    (hpsd : (planarFrame design axisIndex nu - lam • axisPlaneProjector design axisIndex).PosSemidef)
    (congruence : Matrix (Fin 3) (Fin 3) ℝ)
    (hcongruence : congruenceᵀ * planarFrameFull design axisIndex nu * congruence = 1)
    {image : Fin 3 → ℝ} (himage : design.atom axisIndex ⬝ᵥ image = 0) :
    lam * ((congruenceᵀ *ᵥ image) ⬝ᵥ (congruenceᵀ *ᵥ image)) ≤ image ⬝ᵥ image := by
  have hkey := planar_norm_bound design axisIndex haxis nu hlam hpsd himage
    (planarFrame_mulVec_mul_transpose_mulVec design axisIndex haxis nu congruence hcongruence
      himage)
  have hsame : ((congruence * congruenceᵀ) *ᵥ image) ⬝ᵥ image
      = (congruenceᵀ *ᵥ image) ⬝ᵥ (congruenceᵀ *ᵥ image) := by
    rw [← Matrix.mulVec_mulVec, dotProduct_comm, dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rwa [hsame] at hkey

/-! ### The reweighted planar chart point -/

/-- The rows `√ν_e √t_e (Rᵀ p_e)` of the reweighted planar chart. -/
noncomputable def planarFrameRows (design : WeightedDesign 6 3) (axisIndex : Fin 6)
    (nu : Fin 5 → ℝ) (congruence : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 5) (Fin 3) ℝ :=
  Matrix.of fun index coord =>
    Real.sqrt (nu index) * Real.sqrt (design.weight (axisIndex.succAbove index))
      * (congruenceᵀ *ᵥ planarAtom design axisIndex index) coord

/-- The Gram matrix of the rows is the congruated planar frame. -/
theorem transpose_mul_planarFrameRows (design : WeightedDesign 6 3) (axisIndex : Fin 6)
    (nu : Fin 5 → ℝ) (congruence : Matrix (Fin 3) (Fin 3) ℝ) (hnu : ∀ index, 0 ≤ nu index) :
    (planarFrameRows design axisIndex nu congruence)ᵀ * planarFrameRows design axisIndex nu congruence
      = congruenceᵀ * planarFrame design axisIndex nu * congruence := by
  have hconj : congruenceᵀ * planarFrame design axisIndex nu * congruence
      = ∑ index : Fin 5, (nu index * design.weight (axisIndex.succAbove index))
          • atomMatrix (congruenceᵀ *ᵥ planarAtom design axisIndex index) := by
    rw [planarFrame, Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun index _ => by
      rw [Matrix.mul_smul, Matrix.smul_mul, transpose_mul_atomMatrix_mul]
  rw [hconj]
  ext left right
  simp only [Matrix.mul_apply, Matrix.transpose_apply, planarFrameRows, Matrix.of_apply,
    Matrix.sum_apply, Matrix.smul_apply, atomMatrix, Matrix.vecMulVec_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun index _ => ?_
  have hnuSq := Real.mul_self_sqrt (hnu index)
  have hweightSq := Real.mul_self_sqrt (design.weight_pos (axisIndex.succAbove index)).le
  linear_combination (congruenceᵀ *ᵥ planarAtom design axisIndex index) left
    * (congruenceᵀ *ᵥ planarAtom design axisIndex index) right
    * (Real.sqrt (design.weight (axisIndex.succAbove index))
        * Real.sqrt (design.weight (axisIndex.succAbove index)) * hnuSq
      + nu index * hweightSq)

/-- The congruated planar frame is the identity minus the congruated axis. -/
theorem transpose_mul_planarFrame_mul (design : WeightedDesign 6 3) (axisIndex : Fin 6)
    (nu : Fin 5 → ℝ) (congruence : Matrix (Fin 3) (Fin 3) ℝ)
    (hcongruence : congruenceᵀ * planarFrameFull design axisIndex nu * congruence = 1) :
    congruenceᵀ * planarFrame design axisIndex nu * congruence
      = 1 - atomMatrix (congruenceᵀ *ᵥ design.atom axisIndex) := by
  have h : planarFrame design axisIndex nu
      = planarFrameFull design axisIndex nu - atomMatrix (design.atom axisIndex) := by
    rw [planarFrameFull, add_sub_cancel_right]
  rw [h, Matrix.mul_sub, Matrix.sub_mul, hcongruence, transpose_mul_atomMatrix_mul]

/-- The rows kill the congruated axis. -/
theorem planarFrameRows_mulVec_axis (design : WeightedDesign 6 3) (axisIndex : Fin 6)
    (haxis : design.atom axisIndex ⬝ᵥ design.atom axisIndex ≠ 0) (nu : Fin 5 → ℝ)
    (congruence : Matrix (Fin 3) (Fin 3) ℝ)
    (hcongruence : congruenceᵀ * planarFrameFull design axisIndex nu * congruence = 1) :
    planarFrameRows design axisIndex nu congruence *ᵥ (congruenceᵀ *ᵥ design.atom axisIndex)
      = 0 := by
  funext index
  have hzero : (congruenceᵀ *ᵥ planarAtom design axisIndex index)
      ⬝ᵥ (congruenceᵀ *ᵥ design.atom axisIndex) = 0 := by
    rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
      Matrix.mulVec_mulVec, dotProduct_comm, dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.transpose_mul, Matrix.transpose_transpose, mul_transpose_mulVec_axis design axisIndex
      haxis nu congruence hcongruence, smul_dotProduct,
      axis_dotProduct_planarAtom design axisIndex haxis, smul_zero]
  have hrow : (fun coord => planarFrameRows design axisIndex nu congruence index coord)
      = (Real.sqrt (nu index) * Real.sqrt (design.weight (axisIndex.succAbove index)))
        • (congruenceᵀ *ᵥ planarAtom design axisIndex index) := by
    funext coord
    simp only [planarFrameRows, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
  change (fun coord => planarFrameRows design axisIndex nu congruence index coord)
    ⬝ᵥ (congruenceᵀ *ᵥ design.atom axisIndex) = 0
  rw [hrow, smul_dotProduct, hzero, smul_zero]

/-- The congruated axis is a unit vector. -/
theorem transpose_mulVec_axis_dotProduct_self (design : WeightedDesign 6 3) (axisIndex : Fin 6)
    (haxis : design.atom axisIndex ⬝ᵥ design.atom axisIndex ≠ 0) (nu : Fin 5 → ℝ)
    (congruence : Matrix (Fin 3) (Fin 3) ℝ)
    (hcongruence : congruenceᵀ * planarFrameFull design axisIndex nu * congruence = 1) :
    (congruenceᵀ *ᵥ design.atom axisIndex) ⬝ᵥ (congruenceᵀ *ᵥ design.atom axisIndex) = 1 := by
  rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
    Matrix.mulVec_mulVec, mul_transpose_mulVec_axis design axisIndex haxis nu congruence
    hcongruence, smul_dotProduct, smul_eq_mul, one_div_mul_cancel haxis]

/-- The entries of the reweighted planar chart. -/
theorem planarFrameRows_mul_transpose_apply (design : WeightedDesign 6 3) (axisIndex : Fin 6)
    (nu : Fin 5 → ℝ) (congruence : Matrix (Fin 3) (Fin 3) ℝ) (left right : Fin 5) :
    (planarFrameRows design axisIndex nu congruence
        * (planarFrameRows design axisIndex nu congruence)ᵀ) left right
      = Real.sqrt (nu left) * Real.sqrt (design.weight (axisIndex.succAbove left))
        * (Real.sqrt (nu right) * Real.sqrt (design.weight (axisIndex.succAbove right)))
        * ((congruenceᵀ *ᵥ planarAtom design axisIndex left)
          ⬝ᵥ (congruenceᵀ *ᵥ planarAtom design axisIndex right)) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, planarFrameRows, Matrix.of_apply,
    dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The padded level is positive. -/
theorem planarLevel_pos (design : WeightedDesign 6 3) (axisIndex : Fin 6) (nu : Fin 5 → ℝ)
    (value : ℝ) (hcorner : 0 < cornerEntry design axisIndex value)
    (hshift : 0 ≤ design.weight axisIndex + value)
    (hothers : ∀ index : Fin 5, 0 < design.weight (axisIndex.succAbove index) + value)
    (hnuPos : ∀ index, 0 < nu index) : 0 < planarLevel design axisIndex nu value :=
  Finset.sum_pos (fun index _ => mul_pos (hnuPos index)
    (cornerPaddedWeightRaw_pos design axisIndex value hcorner hshift hothers index))
    Finset.univ_nonempty

/-- **THE REWEIGHTED PLANAR CHART POINT.** The chart `W Wᵀ` with the weights
`ν_e σ_e / θ₂`. -/
noncomputable def planarFrameChartPoint (design : WeightedDesign 6 3) (axisIndex : Fin 6)
    (nu : Fin 5 → ℝ) (value : ℝ) (congruence : Matrix (Fin 3) (Fin 3) ℝ)
    (haxis : design.atom axisIndex ⬝ᵥ design.atom axisIndex ≠ 0)
    (hcorner : 0 < cornerEntry design axisIndex value)
    (hshift : 0 ≤ design.weight axisIndex + value)
    (hothers : ∀ index : Fin 5, 0 < design.weight (axisIndex.succAbove index) + value)
    (hnuPos : ∀ index, 0 < nu index)
    (hcongruence : congruenceᵀ * planarFrameFull design axisIndex nu * congruence = 1) :
    ChartPoint 5 2 where
  chart := planarFrameRows design axisIndex nu congruence
    * (planarFrameRows design axisIndex nu congruence)ᵀ
  weight index := nu index * cornerPaddedWeightRaw design axisIndex value index
    / planarLevel design axisIndex nu value
  isSymmetric := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  isIdempotent := by
    have hgram : (planarFrameRows design axisIndex nu congruence)ᵀ
          * planarFrameRows design axisIndex nu congruence
        = 1 - atomMatrix (congruenceᵀ *ᵥ design.atom axisIndex) := by
      rw [transpose_mul_planarFrameRows design axisIndex nu congruence fun index =>
        (hnuPos index).le, transpose_mul_planarFrame_mul design axisIndex nu congruence hcongruence]
    have hkill : planarFrameRows design axisIndex nu congruence
        * atomMatrix (congruenceᵀ *ᵥ design.atom axisIndex) = 0 := by
      ext left right
      have h : (fun coord => planarFrameRows design axisIndex nu congruence left coord)
          ⬝ᵥ (congruenceᵀ *ᵥ design.atom axisIndex) = 0 :=
        congrFun (planarFrameRows_mulVec_axis design axisIndex haxis nu congruence hcongruence)
          left
      simp only [dotProduct] at h
      simp only [Matrix.mul_apply, atomMatrix, Matrix.vecMulVec_apply, Matrix.zero_apply,
        ← mul_assoc, ← Finset.sum_mul, h, zero_mul]
    calc planarFrameRows design axisIndex nu congruence
          * (planarFrameRows design axisIndex nu congruence)ᵀ
          * (planarFrameRows design axisIndex nu congruence
            * (planarFrameRows design axisIndex nu congruence)ᵀ)
        = planarFrameRows design axisIndex nu congruence
            * ((planarFrameRows design axisIndex nu congruence)ᵀ
              * planarFrameRows design axisIndex nu congruence)
            * (planarFrameRows design axisIndex nu congruence)ᵀ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hgram, Matrix.mul_sub, Matrix.mul_one, hkill, sub_zero]
  hasTraceRank := by
    rw [Matrix.trace_mul_comm, transpose_mul_planarFrameRows design axisIndex nu congruence
      fun index => (hnuPos index).le, transpose_mul_planarFrame_mul design axisIndex nu congruence
      hcongruence, Matrix.trace_sub, Matrix.trace_one, trace_atomMatrix, leverageOf_eq_dotProduct,
      transpose_mulVec_axis_dotProduct_self design axisIndex haxis nu congruence hcongruence,
      Fintype.card_fin]
    norm_num
  weight_nonneg index := div_nonneg (mul_nonneg (hnuPos index).le
    (cornerPaddedWeightRaw_pos design axisIndex value hcorner hshift hothers index).le)
    (planarLevel_pos design axisIndex nu value hcorner hshift hothers hnuPos).le
  weight_sum_one := by
    rw [← Finset.sum_div]
    exact div_self (planarLevel_pos design axisIndex nu value hcorner hshift hothers hnuPos).ne'

/-! ### The pullback of the dominating pair -/

/-- The planar Gram form of a pair, in the shape of the corner identity. -/
theorem planarAtom_dotProduct (design : WeightedDesign 6 3) (axisIndex : Fin 6)
    (haxis : design.atom axisIndex ⬝ᵥ design.atom axisIndex ≠ 0) (left right : Fin 5) :
    planarAtom design axisIndex left ⬝ᵥ planarAtom design axisIndex right
      = design.atom (axisIndex.succAbove left) ⬝ᵥ design.atom (axisIndex.succAbove right)
        - (design.atom axisIndex ⬝ᵥ design.atom (axisIndex.succAbove left))
          * (design.atom axisIndex ⬝ᵥ design.atom (axisIndex.succAbove right))
          / (design.atom axisIndex ⬝ᵥ design.atom axisIndex) :=
  planeProject_dotProduct_planeProject _ _ _ haxis

/-- **THE SCALED PAIR.** A positive semidefinite `F₂ − λ Π` with `θ₂ < λ` gives a pair off the
axis whose planar Gram form is at least `λ / θ₂` times the padded weight form. -/
theorem exists_scaled_pair_of_planarFrame (design : WeightedDesign 6 3) (axisIndex : Fin 6)
    (nu : Fin 5 → ℝ) (value : ℝ) {lam : ℝ}
    (haxis : design.atom axisIndex ⬝ᵥ design.atom axisIndex ≠ 0)
    (hcorner : 0 < cornerEntry design axisIndex value)
    (hshift : 0 ≤ design.weight axisIndex + value)
    (hothers : ∀ index : Fin 5, 0 < design.weight (axisIndex.succAbove index) + value)
    (hnuPos : ∀ index, 0 < nu index) (hgap : planarLevel design axisIndex nu value < lam)
    (hpsd : (planarFrame design axisIndex nu - lam • axisPlaneProjector design axisIndex).PosSemidef) :
    ∃ pick : Fin 2 → Fin 5, Function.Injective pick ∧ ∀ probe : Fin 2 → ℝ,
      lam / planarLevel design axisIndex nu value
          * (cornerPaddedWeightRaw design axisIndex value (pick 0) * probe 0 ^ 2
            + cornerPaddedWeightRaw design axisIndex value (pick 1) * probe 1 ^ 2)
        ≤ design.weight (axisIndex.succAbove (pick 0))
              * (planarAtom design axisIndex (pick 0) ⬝ᵥ planarAtom design axisIndex (pick 0))
              * probe 0 ^ 2
            + 2 * (Real.sqrt (design.weight (axisIndex.succAbove (pick 0)))
              * Real.sqrt (design.weight (axisIndex.succAbove (pick 1)))
              * (planarAtom design axisIndex (pick 0) ⬝ᵥ planarAtom design axisIndex (pick 1)))
              * probe 0 * probe 1
            + design.weight (axisIndex.succAbove (pick 1))
              * (planarAtom design axisIndex (pick 1) ⬝ᵥ planarAtom design axisIndex (pick 1))
              * probe 1 ^ 2 := by
  have hlevel := planarLevel_pos design axisIndex nu value hcorner hshift hothers hnuPos
  have hlam : 0 < lam := lt_trans hlevel hgap
  obtain ⟨congruence, hdet, hcongruence⟩ :=
    exists_congruence_to_one (planarFrameFull_posDef design axisIndex haxis nu hlam hpsd)
  obtain ⟨selected, hcard, hdominates⟩ := chartGtz_five_two
    (planarFrameChartPoint design axisIndex nu value congruence haxis hcorner hshift hothers hnuPos
      hcongruence)
  have hpair := (chartDominates_iff_posSemidef_submatrix _ selected hcard).mp hdominates
  set pick := selected.orderEmbOfFin hcard with hpickDef
  refine ⟨pick, pick.injective, fun probe => ?_⟩
  have hne : pick 0 ≠ pick 1 := fun heq => absurd (pick.injective heq) (by decide)
  -- the scalar atoms
  set leftAtom := planarAtom design axisIndex (pick 0) with hleftAtom
  set rightAtom := planarAtom design axisIndex (pick 1) with hrightAtom
  set leftWeight := design.weight (axisIndex.succAbove (pick 0)) with hleftWeight
  set rightWeight := design.weight (axisIndex.succAbove (pick 1)) with hrightWeight
  set leftRoot := Real.sqrt leftWeight with hleftRoot
  set rightRoot := Real.sqrt rightWeight with hrightRoot
  set leftNu := Real.sqrt (nu (pick 0)) with hleftNu
  set rightNu := Real.sqrt (nu (pick 1)) with hrightNu
  set leftRaw := cornerPaddedWeightRaw design axisIndex value (pick 0) with hleftRaw
  set rightRaw := cornerPaddedWeightRaw design axisIndex value (pick 1) with hrightRaw
  set level := planarLevel design axisIndex nu value with hlevelDef
  set leftImage := congruenceᵀ *ᵥ leftAtom with hleftImage
  set rightImage := congruenceᵀ *ᵥ rightAtom with hrightImage
  have hleftNuPos : 0 < leftNu := Real.sqrt_pos.mpr (hnuPos (pick 0))
  have hrightNuPos : 0 < rightNu := Real.sqrt_pos.mpr (hnuPos (pick 1))
  have hleftNuSq : leftNu * leftNu = nu (pick 0) := Real.mul_self_sqrt (hnuPos (pick 0)).le
  have hrightNuSq : rightNu * rightNu = nu (pick 1) := Real.mul_self_sqrt (hnuPos (pick 1)).le
  have hleftRootSq : leftRoot * leftRoot = leftWeight :=
    Real.mul_self_sqrt (design.weight_pos _).le
  have hrightRootSq : rightRoot * rightRoot = rightWeight :=
    Real.mul_self_sqrt (design.weight_pos _).le
  -- the dominating pair, read at the probe divided by the square roots of ν
  have hform := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpair).2
    ![probe 0 / leftNu, probe 1 / rightNu]
  rw [star_trivial, dotProduct_mulVec_two] at hform
  have hchart : ∀ first second : Fin 5,
      (planarFrameChartPoint design axisIndex nu value congruence haxis hcorner hshift hothers
        hnuPos hcongruence).chart first second
      = (planarFrameRows design axisIndex nu congruence
          * (planarFrameRows design axisIndex nu congruence)ᵀ) first second := fun _ _ => rfl
  have hweight : ∀ index : Fin 5,
      (planarFrameChartPoint design axisIndex nu value congruence haxis hcorner hshift hothers
        hnuPos hcongruence).weight index
      = nu index * cornerPaddedWeightRaw design axisIndex value index / level :=
    fun _ => rfl
  simp only [chartPointGap, Matrix.sub_apply, Matrix.submatrix_apply, Matrix.diagonal_apply,
    hchart, hweight, planarFrameRows_mul_transpose_apply, pick.injective.eq_iff,
    Matrix.cons_val_zero, Matrix.cons_val_one, show (0 : Fin 2) ≠ 1 from by decide,
    show (1 : Fin 2) ≠ 0 from by decide, ↓reduceIte, sub_zero] at hform
  have hcomm : rightImage ⬝ᵥ leftImage = leftImage ⬝ᵥ rightImage := dotProduct_comm _ _
  rw [hcomm] at hform
  have hleftCancel : leftNu * (probe 0 / leftNu) = probe 0 := mul_div_cancel₀ _ hleftNuPos.ne'
  have hrightCancel : rightNu * (probe 1 / rightNu) = probe 1 := mul_div_cancel₀ _ hrightNuPos.ne'
  have hformClean : leftRaw * probe 0 ^ 2 / level + rightRaw * probe 1 ^ 2 / level
      ≤ leftWeight * (leftImage ⬝ᵥ leftImage) * probe 0 ^ 2
        + 2 * (leftRoot * rightRoot * (leftImage ⬝ᵥ rightImage)) * probe 0 * probe 1
        + rightWeight * (rightImage ⬝ᵥ rightImage) * probe 1 ^ 2 := by
    have hexpand : probe 0 / leftNu * ((leftNu * leftRoot * (leftNu * leftRoot)
            * (leftImage ⬝ᵥ leftImage) - nu (pick 0) * leftRaw / level) * (probe 0 / leftNu)
          + leftNu * leftRoot * (rightNu * rightRoot) * (leftImage ⬝ᵥ rightImage)
            * (probe 1 / rightNu))
        + probe 1 / rightNu * (rightNu * rightRoot * (leftNu * leftRoot)
            * (leftImage ⬝ᵥ rightImage) * (probe 0 / leftNu)
          + (rightNu * rightRoot * (rightNu * rightRoot) * (rightImage ⬝ᵥ rightImage)
            - nu (pick 1) * rightRaw / level) * (probe 1 / rightNu))
        = (leftRoot * leftRoot) * (leftImage ⬝ᵥ leftImage)
              * (leftNu * (probe 0 / leftNu)) ^ 2
            + 2 * (leftRoot * rightRoot * (leftImage ⬝ᵥ rightImage))
              * (leftNu * (probe 0 / leftNu)) * (rightNu * (probe 1 / rightNu))
            + (rightRoot * rightRoot) * (rightImage ⬝ᵥ rightImage)
              * (rightNu * (probe 1 / rightNu)) ^ 2
            - (leftRaw * (leftNu * (probe 0 / leftNu)) ^ 2 / level
              + rightRaw * (rightNu * (probe 1 / rightNu)) ^ 2 / level) := by
      rw [← hleftNuSq, ← hrightNuSq]
      ring
    rw [hexpand, hleftCancel, hrightCancel, hleftRootSq, hrightRootSq] at hform
    linarith
  -- the key bound at the planar vector of the probe
  set image := (probe 0 * leftRoot) • leftAtom + (probe 1 * rightRoot) • rightAtom
    with himageDef
  have himagePlanar : design.atom axisIndex ⬝ᵥ image = 0 := by
    rw [himageDef, dotProduct_add, dotProduct_smul, dotProduct_smul,
      axis_dotProduct_planarAtom design axisIndex haxis, axis_dotProduct_planarAtom design axisIndex
      haxis, smul_zero, smul_zero, add_zero]
  have hkey := lam_mul_transpose_mulVec_le design axisIndex haxis nu hlam hpsd congruence
    hcongruence himagePlanar
  have hleftRightAtom : rightAtom ⬝ᵥ leftAtom = leftAtom ⬝ᵥ rightAtom := dotProduct_comm _ _
  have htransportForm : (congruenceᵀ *ᵥ image) ⬝ᵥ (congruenceᵀ *ᵥ image)
      = leftWeight * (leftImage ⬝ᵥ leftImage) * probe 0 ^ 2
        + 2 * (leftRoot * rightRoot * (leftImage ⬝ᵥ rightImage)) * probe 0 * probe 1
        + rightWeight * (rightImage ⬝ᵥ rightImage) * probe 1 ^ 2 := by
    rw [himageDef, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, ← hleftImage,
      ← hrightImage, dotProduct_add, add_dotProduct, add_dotProduct, dotProduct_smul,
      dotProduct_smul, dotProduct_smul, dotProduct_smul, smul_dotProduct, smul_dotProduct,
      smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hcomm, ← hleftRootSq, ← hrightRootSq]
    ring
  have himageForm : image ⬝ᵥ image
      = leftWeight * (leftAtom ⬝ᵥ leftAtom) * probe 0 ^ 2
        + 2 * (leftRoot * rightRoot * (leftAtom ⬝ᵥ rightAtom)) * probe 0 * probe 1
        + rightWeight * (rightAtom ⬝ᵥ rightAtom) * probe 1 ^ 2 := by
    rw [himageDef, dotProduct_add, add_dotProduct, add_dotProduct, dotProduct_smul,
      dotProduct_smul, dotProduct_smul, dotProduct_smul, smul_dotProduct, smul_dotProduct,
      smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hleftRightAtom, ← hleftRootSq,
      ← hrightRootSq]
    ring
  rw [htransportForm, himageForm] at hkey
  have hscaled := mul_le_mul_of_nonneg_left hformClean hlam.le
  have hgoal : lam / level * (leftRaw * probe 0 ^ 2 + rightRaw * probe 1 ^ 2)
      = lam * (leftRaw * probe 0 ^ 2 / level + rightRaw * probe 1 ^ 2 / level) := by ring
  rw [hgoal]
  linarith

/-- **A SCALED PADDED PAIR GIVES A TRIPLE STRICTLY ABOVE THE LEVEL.** The planar Gram form
of the pair is at least `κ > 1` times the padded weight form, so the corner identity makes
the level block of the triple through the axis positive definite. -/
theorem posDef_gap_triple_sub_smul_of_scaled_pair (design : WeightedDesign 6 3)
    (axisIndex : Fin 6) (value : ℝ)
    (haxis : design.atom axisIndex ⬝ᵥ design.atom axisIndex ≠ 0)
    (hcorner : 0 < cornerEntry design axisIndex value)
    (hshift : 0 ≤ design.weight axisIndex + value)
    (hothers : ∀ index : Fin 5, 0 < design.weight (axisIndex.succAbove index) + value)
    {pick : Fin 2 → Fin 5} (hinjective : Function.Injective pick) {kappa : ℝ} (hkappa : 1 < kappa)
    (hpair : ∀ probe : Fin 2 → ℝ,
      kappa * (cornerPaddedWeightRaw design axisIndex value (pick 0) * probe 0 ^ 2
          + cornerPaddedWeightRaw design axisIndex value (pick 1) * probe 1 ^ 2)
        ≤ design.weight (axisIndex.succAbove (pick 0))
              * (planarAtom design axisIndex (pick 0) ⬝ᵥ planarAtom design axisIndex (pick 0))
              * probe 0 ^ 2
            + 2 * (Real.sqrt (design.weight (axisIndex.succAbove (pick 0)))
              * Real.sqrt (design.weight (axisIndex.succAbove (pick 1)))
              * (planarAtom design axisIndex (pick 0) ⬝ᵥ planarAtom design axisIndex (pick 1)))
              * probe 0 * probe 1
            + design.weight (axisIndex.succAbove (pick 1))
              * (planarAtom design axisIndex (pick 1) ⬝ᵥ planarAtom design axisIndex (pick 1))
              * probe 1 ^ 2) :
    (((chartPointGap (chartPointOfDesign design)).submatrix
        ![axisIndex, axisIndex.succAbove (pick 0), axisIndex.succAbove (pick 1)]
        ![axisIndex, axisIndex.succAbove (pick 0), axisIndex.succAbove (pick 1)]
      - value • (1 : Matrix (Fin 3) (Fin 3) ℝ))).PosDef := by
  have haxisLeft : axisIndex ≠ axisIndex.succAbove (pick 0) := (Fin.succAbove_ne _ _).symm
  have haxisRight : axisIndex ≠ axisIndex.succAbove (pick 1) := (Fin.succAbove_ne _ _).symm
  have hleftRight : axisIndex.succAbove (pick 0) ≠ axisIndex.succAbove (pick 1) := by
    intro heq
    have h01 := hinjective (Fin.succAbove_right_injective heq)
    exact absurd h01 (by decide)
  have hfactor : 0 ≤ cornerFactor design axisIndex value :=
    cornerFactor_nonneg design axisIndex value hcorner hshift
  have hleftPos : 0 < cornerPaddedWeightRaw design axisIndex value (pick 0) :=
    cornerPaddedWeightRaw_pos design axisIndex value hcorner hshift hothers (pick 0)
  have hrightPos : 0 < cornerPaddedWeightRaw design axisIndex value (pick 1) :=
    cornerPaddedWeightRaw_pos design axisIndex value hcorner hshift hothers (pick 1)
  have hrawLeft : cornerPaddedWeightRaw design axisIndex value (pick 0)
      = design.weight (axisIndex.succAbove (pick 0)) + value
        + 2 * design.weight (axisIndex.succAbove (pick 0))
          * (design.atom axisIndex ⬝ᵥ design.atom (axisIndex.succAbove (pick 0))) ^ 2
          * cornerFactor design axisIndex value := rfl
  have hrawRight : cornerPaddedWeightRaw design axisIndex value (pick 1)
      = design.weight (axisIndex.succAbove (pick 1)) + value
        + 2 * design.weight (axisIndex.succAbove (pick 1))
          * (design.atom axisIndex ⬝ᵥ design.atom (axisIndex.succAbove (pick 1))) ^ 2
          * cornerFactor design axisIndex value := rfl
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun probe hprobe => ?_⟩
  · refine isHermitian_of_transpose_eq ?_
    rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.transpose_submatrix, chartPointGap_transpose]
  rw [star_trivial, quadForm_gap_triple_sub_smul design haxisLeft haxisRight hleftRight]
  have hplanar := hpair ![probe 1, probe 2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    planarAtom_dotProduct design axisIndex haxis] at hplanar
  have hidentity := corner_level_identity (design.atom axisIndex ⬝ᵥ design.atom axisIndex)
    (Real.sqrt (design.weight axisIndex)) (Real.sqrt (design.weight (axisIndex.succAbove (pick 0))))
    (Real.sqrt (design.weight (axisIndex.succAbove (pick 1))))
    (design.atom axisIndex ⬝ᵥ design.atom (axisIndex.succAbove (pick 0)))
    (design.atom axisIndex ⬝ᵥ design.atom (axisIndex.succAbove (pick 1)))
    (design.atom (axisIndex.succAbove (pick 0)) ⬝ᵥ design.atom (axisIndex.succAbove (pick 1)))
    (design.atom (axisIndex.succAbove (pick 0)) ⬝ᵥ design.atom (axisIndex.succAbove (pick 0)))
    (design.atom (axisIndex.succAbove (pick 1)) ⬝ᵥ design.atom (axisIndex.succAbove (pick 1)))
    value (cornerEntry design axisIndex value) (probe 0) (probe 1) (probe 2) haxis
    (by rw [cornerEntry, Real.mul_self_sqrt (design.weight_pos axisIndex).le]) hcorner.ne'
  rw [Real.mul_self_sqrt (design.weight_pos axisIndex).le,
    Real.mul_self_sqrt (design.weight_pos (axisIndex.succAbove (pick 0))).le,
    Real.mul_self_sqrt (design.weight_pos (axisIndex.succAbove (pick 1))).le] at hidentity
  have hfactorEq : (design.weight axisIndex + value)
      / ((design.atom axisIndex ⬝ᵥ design.atom axisIndex) * cornerEntry design axisIndex value)
      = cornerFactor design axisIndex value := rfl
  rw [hfactorEq] at hidentity
  have hcornerForm : cornerEntry design axisIndex value
      = design.weight axisIndex * (design.atom axisIndex ⬝ᵥ design.atom axisIndex)
        - design.weight axisIndex - value := rfl
  rw [← hcornerForm]
  have hrankOne := sq_add_le_two_mul
    (Real.sqrt (design.weight (axisIndex.succAbove (pick 0)))
      * (design.atom axisIndex ⬝ᵥ design.atom (axisIndex.succAbove (pick 0))) * probe 1)
    (Real.sqrt (design.weight (axisIndex.succAbove (pick 1)))
      * (design.atom axisIndex ⬝ᵥ design.atom (axisIndex.succAbove (pick 1))) * probe 2)
  have hleftSq : (Real.sqrt (design.weight (axisIndex.succAbove (pick 0)))
      * (design.atom axisIndex ⬝ᵥ design.atom (axisIndex.succAbove (pick 0))) * probe 1) ^ 2
      = design.weight (axisIndex.succAbove (pick 0))
        * (design.atom axisIndex ⬝ᵥ design.atom (axisIndex.succAbove (pick 0))) ^ 2
        * probe 1 ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (design.weight_pos (axisIndex.succAbove (pick 0))).le]
  have hrightSq : (Real.sqrt (design.weight (axisIndex.succAbove (pick 1)))
      * (design.atom axisIndex ⬝ᵥ design.atom (axisIndex.succAbove (pick 1))) * probe 2) ^ 2
      = design.weight (axisIndex.succAbove (pick 1))
        * (design.atom axisIndex ⬝ᵥ design.atom (axisIndex.succAbove (pick 1))) ^ 2
        * probe 2 ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (design.weight_pos (axisIndex.succAbove (pick 1))).le]
  rw [hleftSq, hrightSq] at hrankOne
  have hpadding := mul_le_mul_of_nonneg_left hrankOne hfactor
  set corner := cornerEntry design axisIndex value with hcornerDef
  set factor := cornerFactor design axisIndex value with hfactorDef
  set leftRaw := cornerPaddedWeightRaw design axisIndex value (pick 0) with hleftRawDef
  set rightRaw := cornerPaddedWeightRaw design axisIndex value (pick 1) with hrightRawDef
  set axisWeight := design.weight axisIndex with haxisWeight
  set leftWeight := design.weight (axisIndex.succAbove (pick 0)) with hleftWeight
  set rightWeight := design.weight (axisIndex.succAbove (pick 1)) with hrightWeight
  set axisRoot := Real.sqrt axisWeight with haxisRoot
  set leftRoot := Real.sqrt leftWeight with hleftRoot
  set rightRoot := Real.sqrt rightWeight with hrightRoot
  set axisNorm := design.atom axisIndex ⬝ᵥ design.atom axisIndex with haxisNorm
  set leftNorm := design.atom (axisIndex.succAbove (pick 0))
    ⬝ᵥ design.atom (axisIndex.succAbove (pick 0)) with hleftNorm
  set rightNorm := design.atom (axisIndex.succAbove (pick 1))
    ⬝ᵥ design.atom (axisIndex.succAbove (pick 1)) with hrightNorm
  set axisLeft := design.atom axisIndex ⬝ᵥ design.atom (axisIndex.succAbove (pick 0))
    with haxisLeftDef
  set axisRight := design.atom axisIndex ⬝ᵥ design.atom (axisIndex.succAbove (pick 1))
    with haxisRightDef
  set leftRight := design.atom (axisIndex.succAbove (pick 0))
    ⬝ᵥ design.atom (axisIndex.succAbove (pick 1)) with hleftRightDef
  clear_value axisRoot leftRoot rightRoot corner factor leftRaw rightRaw axisWeight leftWeight
    rightWeight axisNorm leftNorm rightNorm axisLeft axisRight leftRight
  clear hcornerDef hfactorDef hleftRawDef hrightRawDef haxisWeight hleftWeight hrightWeight
    haxisRoot hleftRoot hrightRoot haxisNorm hleftNorm hrightNorm haxisLeftDef haxisRightDef
    hleftRightDef
  have hslackPos : 0 < kappa - 1 := by linarith
  have hrawLeftSq : leftRaw * probe 1 ^ 2
      = (leftWeight + value + 2 * leftWeight * axisLeft ^ 2 * factor) * probe 1 ^ 2 := by
    rw [hrawLeft]
  have hrawRightSq : rightRaw * probe 2 ^ 2
      = (rightWeight + value + 2 * rightWeight * axisRight ^ 2 * factor) * probe 2 ^ 2 := by
    rw [hrawRight]
  have hschurGe : (kappa - 1) * (leftRaw * probe 1 ^ 2 + rightRaw * probe 2 ^ 2)
      ≤ (leftWeight * (leftNorm - axisLeft * axisLeft / axisNorm) - (leftWeight + value))
          * probe 1 ^ 2
        + 2 * (leftRoot * rightRoot * (leftRight - axisLeft * axisRight / axisNorm))
          * probe 1 * probe 2
        + (rightWeight * (rightNorm - axisRight * axisRight / axisNorm) - (rightWeight + value))
          * probe 2 ^ 2
        - factor * (leftRoot * axisLeft * probe 1 + rightRoot * axisRight * probe 2) ^ 2 := by
    linarith [hpadding, hplanar, hrawLeftSq, hrawRightSq]
  have hscaled := mul_le_mul_of_nonneg_left hschurGe hcorner.le
  have hsquare : 0 ≤ (corner * probe 0 + axisRoot * leftRoot * axisLeft * probe 1
      + axisRoot * rightRoot * axisRight * probe 2) ^ 2 := sq_nonneg _
  by_cases hplanarZero : probe 1 = 0 ∧ probe 2 = 0
  · obtain ⟨hone, htwo⟩ := hplanarZero
    have hzero : probe 0 ≠ 0 := by
      intro hzero
      apply hprobe
      funext index
      fin_cases index
      · simpa using hzero
      · simpa using hone
      · simpa using htwo
    rw [hone, htwo] at hidentity hscaled ⊢
    have hpos : 0 < (corner * probe 0) ^ 2 := by positivity
    rw [← mul_pos_iff_of_pos_left hcorner, hidentity]
    linarith [hpos, hscaled]
  · have hcoordPos : 0 < leftRaw * probe 1 ^ 2 + rightRaw * probe 2 ^ 2 := by
      rcases em (probe 1 = 0) with hone | hone
      · have htwo : probe 2 ≠ 0 := fun htwo => hplanarZero ⟨hone, htwo⟩
        have hsqPos : 0 < probe 2 ^ 2 := by positivity
        exact add_pos_of_nonneg_of_pos (mul_nonneg hleftPos.le (sq_nonneg _))
          (mul_pos hrightPos hsqPos)
      · have hsqPos : 0 < probe 1 ^ 2 := by positivity
        exact add_pos_of_pos_of_nonneg (mul_pos hleftPos hsqPos)
          (mul_nonneg hrightPos.le (sq_nonneg _))
    have hproductPos : 0 < corner * ((kappa - 1)
        * (leftRaw * probe 1 ^ 2 + rightRaw * probe 2 ^ 2)) :=
      mul_pos hcorner (mul_pos hslackPos hcoordPos)
    rw [← mul_pos_iff_of_pos_left hcorner]
    linarith [hidentity, hsquare, hproductPos, hscaled]

/-! ### The law -/

/-- **THE PLANAR FRAME LAW, EXISTENCE FORM.** A planar frame that dominates `λ Π` at a level
`λ` above the padded level gives a triple through the axis strictly above the value. -/
theorem exists_posDef_gap_triple_sub_smul_of_planarFrame (design : WeightedDesign 6 3)
    (axisIndex : Fin 6) (nu : Fin 5 → ℝ) (value : ℝ) {lam : ℝ}
    (haxis : design.atom axisIndex ⬝ᵥ design.atom axisIndex ≠ 0)
    (hcorner : 0 < cornerEntry design axisIndex value)
    (hshift : 0 ≤ design.weight axisIndex + value)
    (hothers : ∀ index : Fin 5, 0 < design.weight (axisIndex.succAbove index) + value)
    (hnuPos : ∀ index, 0 < nu index) (hgap : planarLevel design axisIndex nu value < lam)
    (hpsd : (planarFrame design axisIndex nu - lam • axisPlaneProjector design axisIndex).PosSemidef) :
    ∃ pick : Fin 2 → Fin 5, Function.Injective pick ∧
      (((chartPointGap (chartPointOfDesign design)).submatrix
          ![axisIndex, axisIndex.succAbove (pick 0), axisIndex.succAbove (pick 1)]
          ![axisIndex, axisIndex.succAbove (pick 0), axisIndex.succAbove (pick 1)]
        - value • (1 : Matrix (Fin 3) (Fin 3) ℝ))).PosDef := by
  obtain ⟨pick, hinjective, hpair⟩ := exists_scaled_pair_of_planarFrame design axisIndex nu value
    haxis hcorner hshift hothers hnuPos hgap hpsd
  have hlevel := planarLevel_pos design axisIndex nu value hcorner hshift hothers hnuPos
  have hkappa : 1 < lam / planarLevel design axisIndex nu value :=
    (one_lt_div hlevel).mpr hgap
  exact ⟨pick, hinjective, posDef_gap_triple_sub_smul_of_scaled_pair design axisIndex value haxis
    hcorner hshift hothers hinjective hkappa hpair⟩

/-- **THE PLANAR FRAME LAW.** If the planar frame at the axis dominates `λ Π` for a level `λ`
above the padded level `θ₂`, the chart objective is strictly above the value. -/
theorem lt_chartObjective_of_planarFrame (design : WeightedDesign 6 3) (axisIndex : Fin 6)
    (nu : Fin 5 → ℝ) (value : ℝ) {lam : ℝ}
    (haxis : design.atom axisIndex ⬝ᵥ design.atom axisIndex ≠ 0)
    (hcorner : 0 < cornerEntry design axisIndex value)
    (hshift : 0 ≤ design.weight axisIndex + value)
    (hothers : ∀ index : Fin 5, 0 < design.weight (axisIndex.succAbove index) + value)
    (hnuPos : ∀ index, 0 < nu index) (hgap : planarLevel design axisIndex nu value < lam)
    (hpsd : (planarFrame design axisIndex nu - lam • axisPlaneProjector design axisIndex).PosSemidef) :
    value < chartObjective (chartPointOfDesign design) := by
  obtain ⟨pick, hinjective, hpd⟩ := exists_posDef_gap_triple_sub_smul_of_planarFrame design
    axisIndex nu value haxis hcorner hshift hothers hnuPos hgap hpsd
  exact value_lt_chartObjective_of_posDef_gap_submatrix_sub_smul_of_injective _
    (injective_axis_triple axisIndex hinjective) hpd

/-! ### The crux consumers -/

/-- **A CRUX HAS NO PLANAR FRAME ABOVE ITS PADDED LEVEL.** At a crux, for every axis `c`,
every positive `ν`, and every level `λ` with `F₂ − λ Π` positive semidefinite, `λ ≤ θ₂`. -/
theorem SixThreeCrux.planarFrame_level_le (crux : SixThreeCrux)
    {activeSet : Finset activeIndex} {activeSubset : activeIndex → Finset (Fin 6)}
    {activeWeight : activeIndex → ℝ} {tightDir : activeIndex → Fin 6 → ℝ}
    (hdata : IsChartStationaryData 3 (chartPointOfDesign crux.design).chart
      (chartPointOfDesign crux.design).weight (chartObjective (chartPointOfDesign crux.design))
      activeSet activeSubset activeWeight tightDir)
    (axisIndex : Fin 6) (nu : Fin 5 → ℝ) (hnuPos : ∀ index, 0 < nu index) {lam : ℝ}
    (hpsd : (planarFrame crux.design axisIndex nu
      - lam • axisPlaneProjector crux.design axisIndex).PosSemidef) :
    lam ≤ planarLevel crux.design axisIndex nu (chartObjective (chartPointOfDesign crux.design)) := by
  by_contra hcon
  rw [not_le] at hcon
  exact lt_irrefl _ (lt_chartObjective_of_planarFrame crux.design axisIndex nu _
    (crux.atom_dotProduct_self_ne_zero axisIndex) (crux.cornerEntry_pos axisIndex)
    (crux.weight_add_value_pos hdata axisIndex).le
    (fun index => crux.weight_add_value_pos hdata _) hnuPos hcon hpsd)

/-- **THE SAME LAW AS A NEGATION.** At a crux, no planar frame minus a level above the padded
level times the plane projector is positive semidefinite. -/
theorem SixThreeCrux.planarFrame_not_posSemidef (crux : SixThreeCrux)
    {activeSet : Finset activeIndex} {activeSubset : activeIndex → Finset (Fin 6)}
    {activeWeight : activeIndex → ℝ} {tightDir : activeIndex → Fin 6 → ℝ}
    (hdata : IsChartStationaryData 3 (chartPointOfDesign crux.design).chart
      (chartPointOfDesign crux.design).weight (chartObjective (chartPointOfDesign crux.design))
      activeSet activeSubset activeWeight tightDir)
    (axisIndex : Fin 6) (nu : Fin 5 → ℝ) (hnuPos : ∀ index, 0 < nu index) {lam : ℝ}
    (hgap : planarLevel crux.design axisIndex nu (chartObjective (chartPointOfDesign crux.design))
      < lam) :
    ¬ (planarFrame crux.design axisIndex nu - lam • axisPlaneProjector crux.design axisIndex).PosSemidef :=
  fun hpsd => absurd (crux.planarFrame_level_le hdata axisIndex nu hnuPos hpsd) (not_le.mpr hgap)

/-! ### The uniform case is the corner law -/

/-- The plane projector is idempotent. -/
theorem axisPlaneProjector_mul_self (design : WeightedDesign 6 3) (axisIndex : Fin 6)
    (haxis : design.atom axisIndex ⬝ᵥ design.atom axisIndex ≠ 0) :
    axisPlaneProjector design axisIndex * axisPlaneProjector design axisIndex
      = axisPlaneProjector design axisIndex := by
  have hsq : atomMatrix (design.atom axisIndex) * atomMatrix (design.atom axisIndex)
      = (design.atom axisIndex ⬝ᵥ design.atom axisIndex) • atomMatrix (design.atom axisIndex) := by
    rw [atomMatrix, Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul]
  have hscale : 1 / (design.atom axisIndex ⬝ᵥ design.atom axisIndex)
      * (1 / (design.atom axisIndex ⬝ᵥ design.atom axisIndex)
        * (design.atom axisIndex ⬝ᵥ design.atom axisIndex))
      = 1 / (design.atom axisIndex ⬝ᵥ design.atom axisIndex) := by
    rw [one_div_mul_cancel haxis, mul_one]
  rw [axisPlaneProjector, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, hsq, smul_smul,
    hscale, sub_self, sub_zero]

/-- The uniform planar frame is the plane projector, by the Parseval identity. -/
theorem planarFrame_one (design : WeightedDesign 6 3) (axisIndex : Fin 6)
    (haxis : design.atom axisIndex ⬝ᵥ design.atom axisIndex ≠ 0) :
    planarFrame design axisIndex (fun _ => 1) = axisPlaneProjector design axisIndex := by
  have hconj : ∀ probe : Fin 3 → ℝ, atomMatrix (planeProject (design.atom axisIndex) probe)
      = axisPlaneProjector design axisIndex * atomMatrix probe * (axisPlaneProjector design axisIndex)ᵀ := by
    intro probe
    rw [← axisPlaneProjector_mulVec, atomMatrix_conj]
  have haxisTerm : atomMatrix (planeProject (design.atom axisIndex) (design.atom axisIndex)) = 0 := by
    rw [planeProject, div_self haxis, one_smul, sub_self, atomMatrix, Matrix.vecMulVec_zero]
  have hfull : ∑ index : Fin 6, design.weight index
        • atomMatrix (planeProject (design.atom axisIndex) (design.atom index))
      = axisPlaneProjector design axisIndex := by
    calc ∑ index : Fin 6, design.weight index
          • atomMatrix (planeProject (design.atom axisIndex) (design.atom index))
        = axisPlaneProjector design axisIndex
            * (∑ index : Fin 6, design.weight index • atomMatrix (design.atom index))
            * (axisPlaneProjector design axisIndex)ᵀ := by
          rw [Matrix.mul_sum, Matrix.sum_mul]
          exact Finset.sum_congr rfl fun index _ => by
            rw [hconj, Matrix.mul_smul, Matrix.smul_mul]
      _ = axisPlaneProjector design axisIndex := by
          rw [design.isParseval, Matrix.mul_one, axisPlaneProjector_transpose,
            axisPlaneProjector_mul_self design axisIndex haxis]
  rw [Fin.sum_univ_succAbove _ axisIndex, haxisTerm, smul_zero, zero_add] at hfull
  rw [planarFrame]
  simp only [one_mul]
  exact hfull

/-- The uniform padded level is the padded total of the corner law. -/
theorem planarLevel_one (design : WeightedDesign 6 3) (axisIndex : Fin 6) (value : ℝ) :
    planarLevel design axisIndex (fun _ => 1) value = cornerPaddedTotal design axisIndex value := by
  simp only [planarLevel, cornerPaddedTotal, one_mul]

/-- **THE UNIFORM CASE IS THE CORNER LAW.** At a crux the padded total at every axis is at
least one. -/
theorem SixThreeCrux.one_le_cornerPaddedTotal (crux : SixThreeCrux)
    {activeSet : Finset activeIndex} {activeSubset : activeIndex → Finset (Fin 6)}
    {activeWeight : activeIndex → ℝ} {tightDir : activeIndex → Fin 6 → ℝ}
    (hdata : IsChartStationaryData 3 (chartPointOfDesign crux.design).chart
      (chartPointOfDesign crux.design).weight (chartObjective (chartPointOfDesign crux.design))
      activeSet activeSubset activeWeight tightDir)
    (axisIndex : Fin 6) :
    1 ≤ cornerPaddedTotal crux.design axisIndex (chartObjective (chartPointOfDesign crux.design)) := by
  have h := crux.planarFrame_level_le hdata axisIndex (fun _ => 1) (fun _ => one_pos) (lam := 1) (by
    rw [planarFrame_one crux.design axisIndex (crux.atom_dotProduct_self_ne_zero axisIndex),
      one_smul, sub_self]
    exact Matrix.PosSemidef.zero)
  rwa [planarLevel_one] at h

end Gtz

