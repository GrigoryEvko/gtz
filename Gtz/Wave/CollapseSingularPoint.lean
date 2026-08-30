/-
# The singular point of the `(6,3)` problem, in exact coordinates

Every closest approach to a primitive tie measured so far (the shared-pair
cell, the pair family, the `(5,3)` family boundary, and the graphic `K_4`
chart) collapses to one configuration up to symmetry.  This module writes
that configuration exactly and proves its degeneracy table.

In an orthonormal frame `(p, q, n)` with `p` along `u + v` and `q` along
`u - v`:

* the spike directions `u = (sqrt 3 / 2, 1/2, 0)` and `v = (sqrt 3 / 2, -1/2, 0)`
  at sixty degrees, each of share `2/3`;
* the heavy atoms `w = (0, sqrt 6 / 3, 1)` and `g = (0, sqrt 6 / 3, -1)` of weight
  one half and leverage `5/3`;
* the ghost atoms `a = (sqrt 2, 0, 1)` and `e = (sqrt 2, 0, -1)` of vanishing
  weight and leverage `3`.

The heavy pair carries the two-spike defect moment of `TwoSpikeCollapse`, so
the share relation `sigma (1 + |c|) = 1` holds with `sigma = 2/3`, `c = 1/2`.
The four triples `{a,u,g}`, `{a,w,v}`, `{u,w,e}`, `{e,v,g}` are dependent: the
six directions are the pairwise intersections of four planes, which is the
`K_4` configuration.  The table of the triple gaps is exact for every spike
leverage `L`:

* `{a, e, u}` has determinant `-3`, `{a, w, u}`, `{w, g, u}` and `{e, g, u}` have
  determinant `-1/3`, and `{a, g, u}` has determinant `-(6L + 1)/3`;
* with two spikes `{w, u, v}` has determinant `-(3 L_b + 3 L_f - 4)/6` and
  `{a, u, v}` has determinant `-(L_b + L_f - 4)/2`;
* `{w, g, a}` is a weak dominator with null vector `e`, `{w, g, e}` the same
  with null vector `a`, and `{w, a, e}` has determinant `-4`.

Every non-spike atom reads the spike normal exactly at unit level, so the
two-spike triples are exactly critical, and the heavy pair with one spike sits
exactly at the threshold `2 sigma (1 - c^2) = 1`.  So the singular point is a
configuration where no triple is strict at any spike leverage and two triples
are exactly weak: a tie at infinity.
-/
import Gtz.Wave.TwoSpikeCollapse

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000

namespace Gtz

open Matrix

/-- The first spike direction. -/
noncomputable def collapseSpikeU : Fin 3 → ℝ := ![Real.sqrt 3 / 2, 1 / 2, 0]

/-- The second spike direction. -/
noncomputable def collapseSpikeV : Fin 3 → ℝ := ![Real.sqrt 3 / 2, -(1 / 2), 0]

/-- The first heavy atom. -/
noncomputable def collapseHeavyW : Fin 3 → ℝ := ![0, Real.sqrt 2 * Real.sqrt 3 / 3, 1]

/-- The second heavy atom. -/
noncomputable def collapseHeavyG : Fin 3 → ℝ := ![0, Real.sqrt 2 * Real.sqrt 3 / 3, -1]

/-- The first ghost atom. -/
noncomputable def collapseGhostA : Fin 3 → ℝ := ![Real.sqrt 2, 0, 1]

/-- The second ghost atom. -/
noncomputable def collapseGhostE : Fin 3 → ℝ := ![Real.sqrt 2, 0, -1]

theorem collapse_sq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

theorem collapse_sq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

/-! ## Norms and pairings -/

theorem collapseSpikeU_unit : collapseSpikeU ⬝ᵥ collapseSpikeU = 1 := by
  have sq3 := collapse_sq3
  simp only [collapseSpikeU, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  linear_combination (1 / 4) * sq3

theorem collapseSpikeV_unit : collapseSpikeV ⬝ᵥ collapseSpikeV = 1 := by
  have sq3 := collapse_sq3
  simp only [collapseSpikeV, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  linear_combination (1 / 4) * sq3

/-- The spikes are at sixty degrees. -/
theorem collapseSpike_pairing : collapseSpikeU ⬝ᵥ collapseSpikeV = 1 / 2 := by
  have sq3 := collapse_sq3
  simp only [collapseSpikeU, collapseSpikeV, dotProduct, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons]
  linear_combination (1 / 4) * sq3

theorem collapseHeavyW_leverage : collapseHeavyW ⬝ᵥ collapseHeavyW = 5 / 3 := by
  have sq2 := collapse_sq2
  have sq3 := collapse_sq3
  simp only [collapseHeavyW, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  linear_combination ((Real.sqrt 3) ^ 2 / 9) * sq2 + (2 / 9) * sq3

theorem collapseGhostA_leverage : collapseGhostA ⬝ᵥ collapseGhostA = 3 := by
  have sq2 := collapse_sq2
  simp only [collapseGhostA, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  linear_combination (1 : ℝ) * sq2

/-! ## The defect identity and the share relation -/

/-- **THE HEAVY PAIR CARRIES THE TWO-SPIKE DEFECT.**  The limit Parseval
identity of the collapse, with share `2/3`. -/
theorem collapse_defect_identity :
    (1 / 2 : ℝ) • (atomMatrix collapseHeavyW + atomMatrix collapseHeavyG)
      = twoSpikeDefect (2 / 3) collapseSpikeU collapseSpikeV := by
  have sq2 := collapse_sq2
  have sq3 := collapse_sq3
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [twoSpikeDefect, atomMatrix, Matrix.vecMulVec_apply, Matrix.smul_apply,
      Matrix.add_apply, Matrix.sub_apply, smul_eq_mul, Matrix.one_fin_three, Matrix.of_apply,
      collapseHeavyW, collapseHeavyG, collapseSpikeU, collapseSpikeV,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    first
      | linear_combination (1 / 3) * sq3
      | linear_combination ((Real.sqrt 3) ^ 2 / 9) * sq2 + (2 / 9) * sq3
      | linear_combination (0 : ℝ) * sq2

/-- The share relation of `TwoSpikeCollapse` at the singular point. -/
theorem collapse_share_relation :
    (2 / 3 : ℝ) * (1 + |collapseSpikeU ⬝ᵥ collapseSpikeV|) = 1 :=
  share_mul_one_add_abs_eq_one_of_twoAtom_defect collapseSpikeU_unit collapseSpikeV_unit
    (by rw [collapseSpike_pairing]; norm_num) (by norm_num) collapse_defect_identity

/-! ## The four dependencies -/

theorem collapse_bracket_aug :
    collapseGhostA ⬝ᵥ crossProduct collapseSpikeU collapseHeavyG = 0 := by
  have sq3 := collapse_sq3
  simp only [collapseGhostA, collapseSpikeU, collapseHeavyG, cross_apply, dotProduct,
    Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  linear_combination ((Real.sqrt 2) / 6) * sq3

theorem collapse_bracket_awv :
    collapseGhostA ⬝ᵥ crossProduct collapseHeavyW collapseSpikeV = 0 := by
  have sq3 := collapse_sq3
  simp only [collapseGhostA, collapseHeavyW, collapseSpikeV, cross_apply, dotProduct,
    Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  linear_combination (-(Real.sqrt 2) / 6) * sq3

theorem collapse_bracket_uwe :
    collapseSpikeU ⬝ᵥ crossProduct collapseHeavyW collapseGhostE = 0 := by
  have sq3 := collapse_sq3
  simp only [collapseSpikeU, collapseHeavyW, collapseGhostE, cross_apply, dotProduct,
    Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  linear_combination (-(Real.sqrt 2) / 6) * sq3

theorem collapse_bracket_evg :
    collapseGhostE ⬝ᵥ crossProduct collapseSpikeV collapseHeavyG = 0 := by
  have sq3 := collapse_sq3
  simp only [collapseGhostE, collapseSpikeV, collapseHeavyG, cross_apply, dotProduct,
    Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  linear_combination (-(Real.sqrt 2) / 6) * sq3

/-! ## The gap determinants, exact in the spike leverage -/

/-- The gap of a triple with one spike of leverage `L` in direction `u`. -/
noncomputable def collapseGapOne (x y : Fin 3 → ℝ) (L : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  atomMatrix x + atomMatrix y + L • atomMatrix collapseSpikeU - 1

/-- The gap of a triple with the two spikes of leverages `Lb` and `Lf`. -/
noncomputable def collapseGapTwo (x : Fin 3 → ℝ) (Lb Lf : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  atomMatrix x + Lb • atomMatrix collapseSpikeU + Lf • atomMatrix collapseSpikeV - 1

/-- **THE FAILING TRIPLE OF THE CELL.**  The two ghosts with one spike have
determinant `-3` at every spike leverage. -/
theorem collapse_det_ghostPair_spike (L : ℝ) :
    (collapseGapOne collapseGhostA collapseGhostE L).det = -3 := by
  have sq2 := collapse_sq2
  have sq3 := collapse_sq3
  rw [Matrix.det_fin_three]
  simp only [collapseGapOne, atomMatrix, Matrix.vecMulVec_apply, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_fin_three, Matrix.of_apply,
    collapseGhostA, collapseGhostE, collapseSpikeU, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  linear_combination (L / 2 - 2) * sq2 + (-L / 4) * sq3

/-- A ghost with a heavy atom and one spike has determinant `-1/3` at every
spike leverage. -/
theorem collapse_det_ghostHeavy_spike (L : ℝ) :
    (collapseGapOne collapseGhostA collapseHeavyW L).det = -(1 / 3) := by
  have sq2 := collapse_sq2
  have sq3 := collapse_sq3
  rw [Matrix.det_fin_three]
  simp only [collapseGapOne, atomMatrix, Matrix.vecMulVec_apply, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_fin_three, Matrix.of_apply,
    collapseGhostA, collapseHeavyW, collapseSpikeU, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  linear_combination (L * (Real.sqrt 3) ^ 2 / 6 - (Real.sqrt 2) ^ 2 * (Real.sqrt 3) ^ 2 / 9
    - 2 * (Real.sqrt 3) ^ 2 / 9) * sq2 + (L / 12 - 4 / 9) * sq3

/-- The heavy pair with one spike has determinant `-1/3` at every spike
leverage: it sits exactly at the threshold of `TwoSpikeCollapse`. -/
theorem collapse_det_heavyPair_spike (L : ℝ) :
    (collapseGapOne collapseHeavyW collapseHeavyG L).det = -(1 / 3) := by
  have sq2 := collapse_sq2
  have sq3 := collapse_sq3
  rw [Matrix.det_fin_three]
  simp only [collapseGapOne, atomMatrix, Matrix.vecMulVec_apply, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_fin_three, Matrix.of_apply,
    collapseHeavyW, collapseHeavyG, collapseSpikeU, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  linear_combination (L * (Real.sqrt 3) ^ 4 / 18 - 2 * (Real.sqrt 3) ^ 2 / 9) * sq2
    + (L * (Real.sqrt 3) ^ 2 / 9 + L / 12 - 4 / 9) * sq3

/-- The dependent triple `{a, g, u}` has determinant `-(6L + 1)/3`. -/
theorem collapse_det_dependent_spike (L : ℝ) :
    (collapseGapOne collapseGhostA collapseHeavyG L).det = -((6 * L + 1) / 3) := by
  have sq2 := collapse_sq2
  have sq3 := collapse_sq3
  rw [Matrix.det_fin_three]
  simp only [collapseGapOne, atomMatrix, Matrix.vecMulVec_apply, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_fin_three, Matrix.of_apply,
    collapseGhostA, collapseHeavyG, collapseSpikeU, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  linear_combination (-L * (Real.sqrt 3) ^ 2 / 6 - (Real.sqrt 2) ^ 2 * (Real.sqrt 3) ^ 2 / 9
    - 2 * (Real.sqrt 3) ^ 2 / 9) * sq2 + (-7 * L / 12 - 4 / 9) * sq3

/-- A heavy atom with the two spikes has determinant `-(3 Lb + 3 Lf - 4)/6`. -/
theorem collapse_det_heavy_twoSpikes (Lb Lf : ℝ) :
    (collapseGapTwo collapseHeavyW Lb Lf).det = -((3 * Lb + 3 * Lf - 4) / 6) := by
  have sq2 := collapse_sq2
  have sq3 := collapse_sq3
  rw [Matrix.det_fin_three]
  simp only [collapseGapTwo, atomMatrix, Matrix.vecMulVec_apply, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_fin_three, Matrix.of_apply,
    collapseHeavyW, collapseSpikeU, collapseSpikeV, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  linear_combination (-Lb * (Real.sqrt 3) ^ 4 / 36 - Lf * (Real.sqrt 3) ^ 4 / 36
    + (Real.sqrt 3) ^ 2 / 9) * sq2 + (-Lb * (Real.sqrt 3) ^ 2 / 18 - Lb / 6
    - Lf * (Real.sqrt 3) ^ 2 / 18 - Lf / 6 + 2 / 9) * sq3

/-- A ghost with the two spikes has determinant `-(Lb + Lf - 4)/2`. -/
theorem collapse_det_ghost_twoSpikes (Lb Lf : ℝ) :
    (collapseGapTwo collapseGhostA Lb Lf).det = -((Lb + Lf - 4) / 2) := by
  have sq2 := collapse_sq2
  have sq3 := collapse_sq3
  rw [Matrix.det_fin_three]
  simp only [collapseGapTwo, atomMatrix, Matrix.vecMulVec_apply, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_fin_three, Matrix.of_apply,
    collapseGhostA, collapseSpikeU, collapseSpikeV, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  linear_combination (-Lb / 4 - Lf / 4 + 1) * sq2 + (0 : ℝ) * sq3

/-! ## The spike-free triples -/

/-- The gap of the heavy pair with the first ghost. -/
noncomputable def collapseGapHeavyGhost : Matrix (Fin 3) (Fin 3) ℝ :=
  atomMatrix collapseHeavyW + atomMatrix collapseHeavyG + atomMatrix collapseGhostA - 1

/-- The heavy pair with a ghost has determinant zero. -/
theorem collapse_det_heavyPair_ghost : collapseGapHeavyGhost.det = 0 := by
  have sq2 := collapse_sq2
  have sq3 := collapse_sq3
  rw [Matrix.det_fin_three]
  simp only [collapseGapHeavyGhost, atomMatrix, Matrix.vecMulVec_apply, Matrix.add_apply,
    Matrix.sub_apply, Matrix.one_fin_three, Matrix.of_apply, collapseHeavyW, collapseHeavyG,
    collapseGhostA, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  linear_combination (2 * (Real.sqrt 2) ^ 2 * (Real.sqrt 3) ^ 2 / 9 - 1) * sq2 + (0 : ℝ) * sq3

/-- **THE WEAK DOMINATOR OF THE COLLAPSE.**  The other ghost is a null vector of
the heavy pair with the first ghost. -/
theorem collapse_heavyPair_ghost_null : collapseGapHeavyGhost *ᵥ collapseGhostE = 0 := by
  have sq2 := collapse_sq2
  have sq3 := collapse_sq3
  ext i
  fin_cases i <;>
    simp only [collapseGapHeavyGhost, Matrix.mulVec, dotProduct, Fin.sum_univ_three, atomMatrix,
      Matrix.vecMulVec_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_fin_three,
      Matrix.of_apply, collapseHeavyW, collapseHeavyG, collapseGhostA, collapseGhostE,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons, Pi.zero_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    first
      | linear_combination (Real.sqrt 2) * sq2
      | linear_combination (0 : ℝ) * sq2
      | linear_combination (1 : ℝ) * sq2

/-- The quadratic form of the heavy pair with the first ghost is a sum of two
squares, so the triple is a weak dominator. -/
theorem collapse_heavyPair_ghost_form (x : Fin 3 → ℝ) :
    x ⬝ᵥ (collapseGapHeavyGhost *ᵥ x)
      = (x 0 + Real.sqrt 2 * x 2) ^ 2 + (x 1) ^ 2 / 3 := by
  have sq2 := collapse_sq2
  have sq3 := collapse_sq3
  simp only [collapseGapHeavyGhost, Matrix.mulVec, dotProduct, Fin.sum_univ_three, atomMatrix,
    Matrix.vecMulVec_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_fin_three,
    Matrix.of_apply, collapseHeavyW, collapseHeavyG, collapseGhostA, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  linear_combination ((x 0) ^ 2 - (x 2) ^ 2 + (2 / 3) * (x 1) ^ 2) * sq2
    + (2 * (Real.sqrt 2) ^ 2 / 9 * (x 1) ^ 2) * sq3

theorem collapse_heavyPair_ghost_posSemidef : collapseGapHeavyGhost.PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x => ?_⟩
  · refine Matrix.IsHermitian.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;>
      simp only [star_trivial, collapseGapHeavyGhost, atomMatrix, Matrix.vecMulVec_apply,
        Matrix.add_apply, Matrix.sub_apply, Matrix.one_fin_three, Matrix.of_apply,
        collapseHeavyW, collapseHeavyG, collapseGhostA, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk] <;>
      ring
  · rw [star_trivial, collapse_heavyPair_ghost_form]
    positivity

/-- The heavy atom with the two ghosts has determinant `-4`: it fails. -/
theorem collapse_det_heavy_ghostPair :
    (atomMatrix collapseHeavyW + atomMatrix collapseGhostA + atomMatrix collapseGhostE - 1).det
      = -4 := by
  have sq2 := collapse_sq2
  have sq3 := collapse_sq3
  rw [Matrix.det_fin_three]
  simp only [atomMatrix, Matrix.vecMulVec_apply, Matrix.add_apply, Matrix.sub_apply,
    Matrix.one_fin_three, Matrix.of_apply, collapseHeavyW, collapseGhostA, collapseGhostE,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons]
  linear_combination (2 * (Real.sqrt 2) ^ 2 * (Real.sqrt 3) ^ 2 / 9 + (Real.sqrt 3) ^ 2 / 3 - 4)
    * sq2 + (2 / 3) * sq3

/-! ## The refusals -/

/-- A matrix with negative determinant is not positive definite. -/
theorem not_posDef_of_det_neg {M : Matrix (Fin 3) (Fin 3) ℝ} (hdet : M.det < 0) :
    ¬ M.PosDef := fun hpd => absurd hpd.det_pos (not_lt.mpr hdet.le)

theorem collapse_ghostPair_spike_refused (L : ℝ) :
    ¬ (collapseGapOne collapseGhostA collapseGhostE L).PosDef :=
  not_posDef_of_det_neg (by rw [collapse_det_ghostPair_spike]; norm_num)

theorem collapse_ghostHeavy_spike_refused (L : ℝ) :
    ¬ (collapseGapOne collapseGhostA collapseHeavyW L).PosDef :=
  not_posDef_of_det_neg (by rw [collapse_det_ghostHeavy_spike]; norm_num)

/-- The heavy pair with one spike is refused at every spike leverage: the
threshold theorem of `TwoSpikeCollapse` at equality. -/
theorem collapse_heavyPair_spike_refused (L : ℝ) :
    ¬ (collapseGapOne collapseHeavyW collapseHeavyG L).PosDef := by
  rw [collapseGapOne, tripleGap_heavyPair_spike_eq collapse_defect_identity]
  refine not_posDef_heavyPairSpikeGap_of_one_le collapseSpikeU_unit collapseSpikeV_unit
    (by rw [collapseSpike_pairing]; norm_num) ?_
  rw [collapseSpike_pairing]
  norm_num

/-- The spike normal has squared length `3/4`. -/
theorem collapse_normal_energy :
    crossProduct collapseSpikeU collapseSpikeV ⬝ᵥ crossProduct collapseSpikeU collapseSpikeV
      = 3 / 4 := by
  have sq3 := collapse_sq3
  rw [planarCross_self_dot, collapseSpikeU_unit, collapseSpikeV_unit, collapseSpike_pairing]
  norm_num

/-- The ghost reads the spike normal exactly at unit level. -/
theorem collapse_ghost_normal_reading :
    (collapseGhostA ⬝ᵥ crossProduct collapseSpikeU collapseSpikeV) ^ 2
      = crossProduct collapseSpikeU collapseSpikeV ⬝ᵥ crossProduct collapseSpikeU collapseSpikeV := by
  have sq3 := collapse_sq3
  rw [collapse_normal_energy]
  simp only [collapseGhostA, collapseSpikeU, collapseSpikeV, cross_apply, dotProduct,
    Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  linear_combination (1 / 4) * sq3

/-- The heavy atom reads the spike normal exactly at unit level. -/
theorem collapse_heavy_normal_reading :
    (collapseHeavyW ⬝ᵥ crossProduct collapseSpikeU collapseSpikeV) ^ 2
      = crossProduct collapseSpikeU collapseSpikeV ⬝ᵥ crossProduct collapseSpikeU collapseSpikeV := by
  have sq3 := collapse_sq3
  rw [collapse_normal_energy]
  simp only [collapseHeavyW, collapseSpikeU, collapseSpikeV, cross_apply, dotProduct,
    Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  linear_combination (1 / 4) * sq3

/-- The ghost with the two spikes is refused at every pair of spike leverages. -/
theorem collapse_ghost_twoSpikes_refused (Lb Lf : ℝ) :
    ¬ (collapseGapTwo collapseGhostA Lb Lf).PosDef :=
  not_posDef_moderate_twoSpikes_of_normal_reading_le
    (by rw [collapseSpikeU_unit, collapseSpikeV_unit, collapseSpike_pairing]; norm_num)
    collapse_ghost_normal_reading.le

/-- The heavy atom with the two spikes is refused at every pair of spike leverages. -/
theorem collapse_heavy_twoSpikes_refused (Lb Lf : ℝ) :
    ¬ (collapseGapTwo collapseHeavyW Lb Lf).PosDef :=
  not_posDef_moderate_twoSpikes_of_normal_reading_le
    (by rw [collapseSpikeU_unit, collapseSpikeV_unit, collapseSpike_pairing]; norm_num)
    collapse_heavy_normal_reading.le

theorem collapse_heavy_ghostPair_refused :
    ¬ (atomMatrix collapseHeavyW + atomMatrix collapseGhostA + atomMatrix collapseGhostE
        - 1).PosDef :=
  not_posDef_of_det_neg (by rw [collapse_det_heavy_ghostPair]; norm_num)

/-- The heavy pair with a ghost is not strict: its determinant is zero. -/
theorem collapse_heavyPair_ghost_not_posDef : ¬ collapseGapHeavyGhost.PosDef := fun hpd =>
  absurd hpd.det_pos (by rw [collapse_det_heavyPair_ghost]; exact lt_irrefl 0)

end Gtz
