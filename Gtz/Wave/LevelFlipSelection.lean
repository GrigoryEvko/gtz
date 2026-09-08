import Gtz.Wave.LevelFlip
import Gtz.Wave.FivePositiveMultipliers
import Gtz.Wave.AffineDescent
import Gtz.Wave.CommonNormalDescent

/-!
# The stationary selection transports through the level flip

`Gtz/Wave/LevelFlip.lean` shows that the flip `P_E = -N M⁻¹ N + D_w` of a crux is a crux with the
same weights, the same objective and the family of complements.  This module transports the
stationary selection.  With `σ_T = M y_T` (the spill of the tight direction `y_T`, supported on
the complement of `T`), `ρ_T = |N⁻¹ σ_T|`, the flipped selection is

    y^E_{Tᶜ} = N⁻¹ σ_T / ρ_T,      μ^E_{Tᶜ} = μ_T ρ_T².

Every clause of the selection package transports:

* `y^E_U` is a unit tight direction of the flip point on `U` (`flipTightDir_isChartTightDirection`),
  because `M_E N⁻¹ σ_T = -N y_T` is supported on `T`.
* The flipped assembly is `Ξ_E = N⁻¹ M Ξ M N⁻¹` (`flipAssembly_eq`).
* Its diagonal is `1/6` (`flipAssembly_diagonal`): `(P Ξ P)_cc = (Ξ P)_cc = w_c / 6` from
  tightness and the commutation, so `(M Ξ M)_cc = w_c (1 - w_c) / 6`.
* The flipped multipliers are nonnegative and sum to one (`sum_flipMultiplier`).
* The flipped assembly commutes with the flipped chart (`flipChart_mul_flipAssembly`): after
  conjugation by `N`, the commutator is a polynomial identity in `Θ = P Ξ`, `Ξ` and `D_w`.
* The annihilator clause transports through the AFFINE KILL (`flip_annihilator`): a zero-sum
  direction `d ≠ 0` that the flipped squares annihilate is the primal flat pair
  `(d / (2 n²), d)` with drift `Σ d_c² / (1 - w_c) > 0`.

So the flipped crux carries an explicit selection with the full package
(`levelFlipCrux_selection`), and every count-six kill applies to it.  The first pulled-back
condition: the DUAL SHARE-FLAT EXCLUSION, `Y'(1 - W) + S'(1 - W)⁻¹` is injective at every
count-six crux (`SixThreeCrux.dualShareFlat_eq_zero_of_card_eq_six`).
-/

namespace Gtz

open Matrix

variable (crux : SixThreeCrux)

/-! ## 1. The spill and the flipped selection -/

/-- The spill `σ_T = M y_T` of a tight direction. -/
noncomputable def levelSpill (tightDir : Finset (Fin 6) → (Fin 6 → ℝ)) (triple : Finset (Fin 6)) :
    Fin 6 → ℝ :=
  levelGap crux *ᵥ tightDir triple

/-- The scaled spill `N⁻¹ σ_T`. -/
noncomputable def scaledSpill (tightDir : Finset (Fin 6) → (Fin 6 → ℝ))
    (triple : Finset (Fin 6)) : Fin 6 → ℝ :=
  levelScalingInv crux *ᵥ levelSpill crux tightDir triple

/-- The spill norm `ρ_T = |N⁻¹ σ_T|`. -/
noncomputable def spillNorm (tightDir : Finset (Fin 6) → (Fin 6 → ℝ)) (triple : Finset (Fin 6)) :
    ℝ :=
  Real.sqrt (scaledSpill crux tightDir triple ⬝ᵥ scaledSpill crux tightDir triple)

/-- The flipped tight direction of `U` is `N⁻¹ σ_{Uᶜ} / ρ_{Uᶜ}`. -/
noncomputable def flipTightDir (tightDir : Finset (Fin 6) → (Fin 6 → ℝ))
    (selected : Finset (Fin 6)) : Fin 6 → ℝ :=
  (spillNorm crux tightDir selectedᶜ)⁻¹ • scaledSpill crux tightDir selectedᶜ

/-- The flipped multiplier of `U` is `μ_{Uᶜ} ρ_{Uᶜ}²`. -/
noncomputable def flipMultiplier (tightDir : Finset (Fin 6) → (Fin 6 → ℝ))
    (multiplier : Finset (Fin 6) → ℝ) (selected : Finset (Fin 6)) : ℝ :=
  multiplier selectedᶜ * spillNorm crux tightDir selectedᶜ ^ 2

section Selection

variable {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)} {multiplier : Finset (Fin 6) → ℝ}

/-- The chart image of a tight direction on its block is the level weight times the direction. -/
theorem chart_mulVec_tightDir_eq_levelWeight_mul
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    {triple : Finset (Fin 6)} (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    {c : Fin 6} (hc : c ∈ triple) :
    ((chartPointOfDesign crux.design).chart *ᵥ tightDir triple) c
      = levelWeight crux c * tightDir triple c :=
  chart_mulVec_tightDir_apply_of_mem (chartPointOfDesign crux.design) htight hmem hc

/-- The spill vanishes on the block. -/
theorem levelSpill_apply_of_mem
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    {triple : Finset (Fin 6)} (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    {c : Fin 6} (hc : c ∈ triple) :
    levelSpill crux tightDir triple c = 0 := by
  rw [levelSpill, levelGap, Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec_diagonal,
    chart_mulVec_tightDir_eq_levelWeight_mul crux htight hmem hc, sub_self]

/-- Off the block the spill is the chart image. -/
theorem levelSpill_apply_of_notMem
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    {triple : Finset (Fin 6)} (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    {c : Fin 6} (hc : c ∉ triple) :
    levelSpill crux tightDir triple c = ((chartPointOfDesign crux.design).chart *ᵥ tightDir triple) c := by
  rw [levelSpill, levelGap, Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec_diagonal,
    (htight triple hmem).hasSupport c hc, mul_zero, sub_zero]

/-- The direction times its chart image is the level weight times the square, at every atom. -/
theorem tightDir_mul_chart_mulVec
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    {triple : Finset (Fin 6)} (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    (c : Fin 6) :
    tightDir triple c * ((chartPointOfDesign crux.design).chart *ᵥ tightDir triple) c
      = levelWeight crux c * tightDir triple c ^ 2 := by
  by_cases hc : c ∈ triple
  · rw [chart_mulVec_tightDir_eq_levelWeight_mul crux htight hmem hc]
    ring
  · rw [(htight triple hmem).hasSupport c hc]
    ring

/-- The direction times its spill vanishes at every atom. -/
theorem tightDir_mul_levelSpill
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    {triple : Finset (Fin 6)} (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    (c : Fin 6) :
    tightDir triple c * levelSpill crux tightDir triple c = 0 := by
  by_cases hc : c ∈ triple
  · rw [levelSpill_apply_of_mem crux htight hmem hc, mul_zero]
  · rw [(htight triple hmem).hasSupport c hc, zero_mul]

/-- The spill is nonzero. -/
theorem levelSpill_ne_zero
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    {triple : Finset (Fin 6)} (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design)) :
    levelSpill crux tightDir triple ≠ 0 := by
  intro hzero
  have hy : tightDir triple = 0 := levelGap_mulVec_eq_zero_imp crux _ hzero
  have hunit := (htight triple hmem).isUnit
  rw [hy, dotProduct_zero] at hunit
  exact zero_ne_one hunit

theorem scaledSpill_ne_zero
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    {triple : Finset (Fin 6)} (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design)) :
    scaledSpill crux tightDir triple ≠ 0 :=
  levelScalingInv_mulVec_ne_zero crux (levelSpill_ne_zero crux htight hmem)

/-- The scaled spill vanishes on the block. -/
theorem scaledSpill_apply_of_mem
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    {triple : Finset (Fin 6)} (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    {c : Fin 6} (hc : c ∈ triple) :
    scaledSpill crux tightDir triple c = 0 := by
  rw [scaledSpill, levelScalingInv, Matrix.mulVec_diagonal,
    levelSpill_apply_of_mem crux htight hmem hc, mul_zero]

/-- The scaled spill entry is the spill entry over the scaling. -/
theorem scaledSpill_apply (triple : Finset (Fin 6)) (c : Fin 6) :
    scaledSpill crux tightDir triple c
      = (Real.sqrt (levelWeight crux c * (1 - levelWeight crux c)))⁻¹
        * levelSpill crux tightDir triple c := by
  rw [scaledSpill, levelScalingInv, Matrix.mulVec_diagonal]

/-- The square of a scaled spill entry. -/
theorem scaledSpill_apply_sq (triple : Finset (Fin 6)) (c : Fin 6) :
    scaledSpill crux tightDir triple c ^ 2
      = levelSpill crux tightDir triple c ^ 2
        / (levelWeight crux c * (1 - levelWeight crux c)) := by
  rw [scaledSpill_apply, mul_pow, inv_pow,
    Real.sq_sqrt (mul_pos (levelWeight_pos crux c) (sub_pos.mpr (levelWeight_lt_one crux c))).le]
  ring

theorem spillNorm_sq (triple : Finset (Fin 6)) :
    spillNorm crux tightDir triple ^ 2
      = scaledSpill crux tightDir triple ⬝ᵥ scaledSpill crux tightDir triple := by
  rw [spillNorm, Real.sq_sqrt]
  exact Finset.sum_nonneg fun c _ => mul_self_nonneg _

theorem spillNorm_pos
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    {triple : Finset (Fin 6)} (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design)) :
    0 < spillNorm crux tightDir triple := by
  rw [spillNorm]
  refine Real.sqrt_pos.mpr ?_
  have hne := scaledSpill_ne_zero crux htight hmem
  have hnonneg : 0 ≤ scaledSpill crux tightDir triple ⬝ᵥ scaledSpill crux tightDir triple :=
    Finset.sum_nonneg fun c _ => mul_self_nonneg _
  refine lt_of_le_of_ne hnonneg fun heq => hne ?_
  exact dotProduct_self_eq_zero.mp heq.symm

theorem spillNorm_ne_zero
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    {triple : Finset (Fin 6)} (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design)) :
    spillNorm crux tightDir triple ≠ 0 :=
  (spillNorm_pos crux htight hmem).ne'

/-- A member of the family of complements is the complement of a member of the family. -/
theorem compl_mem_of_mem_image_compl {family : Finset (Finset (Fin 6))} {selected : Finset (Fin 6)}
    (hmem : selected ∈ family.image (·ᶜ)) : selectedᶜ ∈ family := by
  obtain ⟨triple, htriple, rfl⟩ := Finset.mem_image.mp hmem
  rw [compl_compl]
  exact htriple

/-! ## 2. The flipped gap on the scaled spill -/

/-- `M_E N⁻¹ σ_T = -N y_T`. -/
theorem levelFlipGap_mulVec_scaledSpill (triple : Finset (Fin 6)) :
    levelFlipGap crux *ᵥ scaledSpill crux tightDir triple
      = -(levelScaling crux *ᵥ tightDir triple) := by
  rw [scaledSpill, levelSpill, levelFlipGap, Matrix.neg_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc,
    ← Matrix.mul_assoc (levelScaling crux) (levelScalingInv crux), levelScaling_mul_levelScalingInv,
    Matrix.one_mul, Matrix.nonsing_inv_mul _ (levelGap_det_isUnit crux), Matrix.mul_one]

/-- The flipped chart on the scaled spill: `P_E N⁻¹ σ_T = -N y_T + D_w N⁻¹ σ_T`. -/
theorem levelFlipChart_mulVec_scaledSpill (triple : Finset (Fin 6)) :
    levelFlipChart crux *ᵥ scaledSpill crux tightDir triple
      = -(levelScaling crux *ᵥ tightDir triple)
        + Matrix.diagonal (levelWeight crux) *ᵥ scaledSpill crux tightDir triple := by
  rw [levelFlipChart, Matrix.add_mulVec, levelFlipGap_mulVec_scaledSpill]

/-! ## 3. The flipped direction is a tight direction of the flip point -/

/-- **THE FLIPPED DIRECTION IS TIGHT AT THE FLIP POINT ON THE COMPLEMENT.** -/
theorem flipTightDir_isChartTightDirection
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    {selected : Finset (Fin 6)}
    (hmem : selected ∈ (chartArgmaxFamily (chartPointOfDesign crux.design)).image (·ᶜ)) :
    IsChartTightDirection (levelFlipPoint crux).chart (levelFlipPoint crux).weight
      (chartObjective (levelFlipPoint crux)) selected (flipTightDir crux tightDir selected) := by
  have hT : selectedᶜ ∈ chartArgmaxFamily (chartPointOfDesign crux.design) :=
    compl_mem_of_mem_image_compl hmem
  have hrho := spillNorm_ne_zero crux htight hT
  refine ⟨?_, ?_, ?_⟩
  · rw [flipTightDir, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      ← spillNorm_sq]
    field_simp
  · intro c hc
    have hcT : c ∈ selectedᶜ := Finset.mem_compl.mpr hc
    rw [flipTightDir, Pi.smul_apply, scaledSpill_apply_of_mem crux htight hT hcT, smul_zero]
  · intro c hc
    have hcT : c ∉ selectedᶜ := fun h => (Finset.mem_compl.mp h) hc
    show ((chartPointGap (levelFlipPoint crux)) *ᵥ flipTightDir crux tightDir selected) c
      = chartObjective (levelFlipPoint crux) * flipTightDir crux tightDir selected c
    rw [chartPointGap_levelFlipPoint, chartObjective_levelFlipPoint, Matrix.add_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      flipTightDir, Matrix.mulVec_smul, Pi.smul_apply, levelFlipGap_mulVec_scaledSpill,
      Pi.neg_apply, levelScaling, Matrix.mulVec_diagonal,
      (htight selectedᶜ hT).hasSupport c hcT, mul_zero, neg_zero, smul_zero, zero_add]

/-! ## 4. The flipped assembly -/

theorem levelScalingInv_transpose : (levelScalingInv crux)ᵀ = levelScalingInv crux :=
  Matrix.diagonal_transpose _

/-- The atom matrix of a matrix image is the conjugate of the atom matrix. -/
theorem atomMatrix_matrix_mulVec (A : Matrix (Fin 6) (Fin 6) ℝ) (y : Fin 6 → ℝ) :
    atomMatrix (A *ᵥ y) = A * atomMatrix y * Aᵀ := by
  rw [atomMatrix, atomMatrix, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose]

/-- The conjugate of an assembly is the assembly of the images. -/
theorem assembly_conj (A : Matrix (Fin 6) (Fin 6) ℝ) (family : Finset (Finset (Fin 6)))
    (coeff : Finset (Fin 6) → ℝ) (dir : Finset (Fin 6) → (Fin 6 → ℝ)) :
    A * chartMultiplierAssembly family coeff dir * Aᵀ
      = chartMultiplierAssembly family coeff (fun triple => A *ᵥ dir triple) := by
  rw [chartMultiplierAssembly, chartMultiplierAssembly, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun triple _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, atomMatrix_matrix_mulVec]

/-- **THE FLIPPED ASSEMBLY IS `N⁻¹ M Ξ M N⁻¹`.** -/
theorem flipAssembly_eq
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple)) :
    chartMultiplierAssembly ((chartArgmaxFamily (chartPointOfDesign crux.design)).image (·ᶜ))
        (flipMultiplier crux tightDir multiplier) (flipTightDir crux tightDir)
      = levelScalingInv crux * levelGap crux
        * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir
        * levelGap crux * levelScalingInv crux := by
  have hconj := assembly_conj (levelScalingInv crux * levelGap crux)
    (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier tightDir
  rw [Matrix.transpose_mul, levelGap_transpose, levelScalingInv_transpose] at hconj
  rw [Matrix.mul_assoc _ (levelGap crux) (levelScalingInv crux), hconj, chartMultiplierAssembly,
    chartMultiplierAssembly, Finset.sum_image (fun _ _ _ _ heq => compl_injective heq)]
  refine Finset.sum_congr rfl fun triple hmem => ?_
  rw [flipMultiplier, flipTightDir, compl_compl, atomMatrix_smul, smul_smul, scaledSpill,
    levelSpill, Matrix.mulVec_mulVec]
  congr 1
  have hrho := spillNorm_ne_zero crux htight hmem
  field_simp

/-! ## 5. The diagonal law of the conjugated assembly -/

/-- `(Ξ P)_cc = w_c / 6`: the diagonal of the assembly times the chart. -/
theorem assembly_mul_chart_apply
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (c : Fin 6) :
    (chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
        tightDir * (chartPointOfDesign crux.design).chart) c c
      = levelWeight crux c * (6 : ℝ)⁻¹ := by
  rw [Matrix.mul_apply]
  simp only [chartMultiplierAssembly_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hrow : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      ∑ j, multiplier triple * (tightDir triple c * tightDir triple j)
          * (chartPointOfDesign crux.design).chart j c
        = multiplier triple * (levelWeight crux c * tightDir triple c ^ 2) := by
    intro triple hmem
    have hsymm : ∀ j, (chartPointOfDesign crux.design).chart j c
        = (chartPointOfDesign crux.design).chart c j := fun j => by
      have := congrFun (congrFun (chartPointOfDesign crux.design).isSymmetric c) j
      rw [Matrix.transpose_apply] at this
      exact this
    have hmv : ((chartPointOfDesign crux.design).chart *ᵥ tightDir triple) c
        = ∑ j, (chartPointOfDesign crux.design).chart c j * tightDir triple j := rfl
    calc ∑ j, multiplier triple * (tightDir triple c * tightDir triple j)
          * (chartPointOfDesign crux.design).chart j c
        = multiplier triple * (tightDir triple c
            * ∑ j, (chartPointOfDesign crux.design).chart c j * tightDir triple j) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hsymm j]
          ring
      _ = multiplier triple * (levelWeight crux c * tightDir triple c ^ 2) := by
          rw [← hmv, tightDir_mul_chart_mulVec crux htight hmem c]
  rw [Finset.sum_congr rfl hrow]
  have := hassembly c
  calc ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * (levelWeight crux c * tightDir triple c ^ 2)
      = levelWeight crux c * ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
          multiplier triple * tightDir triple c ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun triple _ => ?_
        ring
    _ = levelWeight crux c * (6 : ℝ)⁻¹ := by rw [this]

/-- `(P Ξ)_cc = w_c / 6`, by the commutation. -/
theorem chart_mul_assembly_apply
    (hcommute : (chartPointOfDesign crux.design).chart
        * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir
        = chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir * (chartPointOfDesign crux.design).chart)
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (c : Fin 6) :
    ((chartPointOfDesign crux.design).chart
        * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir) c c
      = levelWeight crux c * (6 : ℝ)⁻¹ := by
  rw [hcommute]
  exact assembly_mul_chart_apply crux htight hassembly c

/-- `P Ξ P = P Ξ` under the commutation. -/
theorem chart_mul_assembly_mul_chart
    (hcommute : (chartPointOfDesign crux.design).chart
        * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir
        = chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir * (chartPointOfDesign crux.design).chart)
    :
    (chartPointOfDesign crux.design).chart
        * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir * (chartPointOfDesign crux.design).chart
      = (chartPointOfDesign crux.design).chart
        * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir := by
  rw [Matrix.mul_assoc, ← hcommute, ← Matrix.mul_assoc, (chartPointOfDesign crux.design).isIdempotent]

/-- The assembly's diagonal entry. -/
theorem assembly_apply_self
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (c : Fin 6) :
    chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
      tightDir c c = (6 : ℝ)⁻¹ := by
  rw [chartMultiplierAssembly_apply]
  simp only [← sq]
  exact hassembly c

/-- **THE DIAGONAL LAW OF THE CONJUGATED ASSEMBLY**: `(M Ξ M)_cc = w_c (1 - w_c) / 6`. -/
theorem levelGap_mul_assembly_mul_levelGap_apply
    (hcommute : (chartPointOfDesign crux.design).chart
        * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir
        = chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir * (chartPointOfDesign crux.design).chart)
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (c : Fin 6) :
    (levelGap crux
        * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir * levelGap crux) c c
      = levelWeight crux c * (1 - levelWeight crux c) * (6 : ℝ)⁻¹ := by
  have hexpand : levelGap crux
      * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
        tightDir * levelGap crux
      = (chartPointOfDesign crux.design).chart
          * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
            tightDir * (chartPointOfDesign crux.design).chart
        - (chartPointOfDesign crux.design).chart
          * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
            tightDir * Matrix.diagonal (levelWeight crux)
        - Matrix.diagonal (levelWeight crux)
          * (chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
            tightDir * (chartPointOfDesign crux.design).chart)
        + Matrix.diagonal (levelWeight crux)
          * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
            tightDir * Matrix.diagonal (levelWeight crux) := by
    rw [levelGap]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  rw [hexpand, Matrix.add_apply, Matrix.sub_apply, Matrix.sub_apply,
    chart_mul_assembly_mul_chart crux hcommute, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.mul_diagonal, Matrix.diagonal_mul, chart_mul_assembly_apply crux hcommute htight hassembly c,
    assembly_mul_chart_apply crux htight hassembly c, assembly_apply_self crux hassembly c]
  ring

/-! ## 6. The flipped assembly's diagonal and the flipped multiplier sum -/

/-- The diagonal of the conjugated assembly is the multiplier sum of the squared spills. -/
theorem levelGap_mul_assembly_mul_levelGap_apply_eq_sum (c : Fin 6) :
    (levelGap crux
        * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir * levelGap crux) c c
      = ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
          multiplier triple * levelSpill crux tightDir triple c ^ 2 := by
  have hconj := assembly_conj (levelGap crux)
    (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier tightDir
  rw [levelGap_transpose] at hconj
  rw [hconj, chartMultiplierAssembly_apply]
  refine Finset.sum_congr rfl fun triple _ => ?_
  rw [levelSpill, sq]

/-- **THE FLIPPED ASSEMBLY HAS DIAGONAL `1/6`.** -/
theorem flipAssembly_diagonal
    (hcommute : (chartPointOfDesign crux.design).chart
        * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir
        = chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir * (chartPointOfDesign crux.design).chart)
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (c : Fin 6) :
    ∑ selected ∈ (chartArgmaxFamily (chartPointOfDesign crux.design)).image (·ᶜ),
        flipMultiplier crux tightDir multiplier selected * flipTightDir crux tightDir selected c ^ 2
      = (6 : ℝ)⁻¹ := by
  have hdiag : chartMultiplierAssembly
      ((chartArgmaxFamily (chartPointOfDesign crux.design)).image (·ᶜ))
      (flipMultiplier crux tightDir multiplier) (flipTightDir crux tightDir) c c
      = ∑ selected ∈ (chartArgmaxFamily (chartPointOfDesign crux.design)).image (·ᶜ),
          flipMultiplier crux tightDir multiplier selected
            * flipTightDir crux tightDir selected c ^ 2 := by
    rw [chartMultiplierAssembly_apply]
    simp only [← sq]
  have hassoc : levelScalingInv crux * levelGap crux
      * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
        tightDir * levelGap crux * levelScalingInv crux
      = levelScalingInv crux * (levelGap crux
        * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir * levelGap crux) * levelScalingInv crux := by
    simp only [Matrix.mul_assoc]
  have hn := (mul_pos (levelWeight_pos crux c) (sub_pos.mpr (levelWeight_lt_one crux c)))
  have hsq := Real.sq_sqrt hn.le
  have hne := (Real.sqrt_pos.mpr hn).ne'
  rw [← hdiag, flipAssembly_eq crux htight, hassoc, levelScalingInv, Matrix.mul_diagonal,
    Matrix.diagonal_mul, levelGap_mul_assembly_mul_levelGap_apply crux hcommute htight hassembly c]
  calc (Real.sqrt (levelWeight crux c * (1 - levelWeight crux c)))⁻¹
        * (levelWeight crux c * (1 - levelWeight crux c) * (6 : ℝ)⁻¹)
        * (Real.sqrt (levelWeight crux c * (1 - levelWeight crux c)))⁻¹
      = levelWeight crux c * (1 - levelWeight crux c)
        / Real.sqrt (levelWeight crux c * (1 - levelWeight crux c)) ^ 2 * (6 : ℝ)⁻¹ := by ring
    _ = (6 : ℝ)⁻¹ := by
      rw [hsq, div_self hn.ne', one_mul]

/-- The flipped multipliers are nonnegative. -/
theorem flipMultiplier_nonneg
    (hnonneg : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      0 ≤ multiplier triple)
    {selected : Finset (Fin 6)}
    (hmem : selected ∈ (chartArgmaxFamily (chartPointOfDesign crux.design)).image (·ᶜ)) :
    0 ≤ flipMultiplier crux tightDir multiplier selected :=
  mul_nonneg (hnonneg _ (compl_mem_of_mem_image_compl hmem)) (sq_nonneg _)

/-- **THE FLIPPED MULTIPLIERS SUM TO ONE.** -/
theorem sum_flipMultiplier
    (hcommute : (chartPointOfDesign crux.design).chart
        * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir
        = chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir * (chartPointOfDesign crux.design).chart)
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    :
    ∑ selected ∈ (chartArgmaxFamily (chartPointOfDesign crux.design)).image (·ᶜ),
        flipMultiplier crux tightDir multiplier selected = 1 := by
  rw [Finset.sum_image (fun _ _ _ _ heq => compl_injective heq)]
  simp only [flipMultiplier, compl_compl, spillNorm_sq]
  have hnorm : ∀ triple, scaledSpill crux tightDir triple ⬝ᵥ scaledSpill crux tightDir triple
      = ∑ c, levelSpill crux tightDir triple c ^ 2
          / (levelWeight crux c * (1 - levelWeight crux c)) := by
    intro triple
    rw [dotProduct]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← sq, scaledSpill_apply_sq]
  simp only [hnorm, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hcol : ∀ c : Fin 6, ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      multiplier triple * (levelSpill crux tightDir triple c ^ 2
        / (levelWeight crux c * (1 - levelWeight crux c))) = (6 : ℝ)⁻¹ := by
    intro c
    have hn := (mul_pos (levelWeight_pos crux c) (sub_pos.mpr (levelWeight_lt_one crux c)))
    have hkey := levelGap_mul_assembly_mul_levelGap_apply crux hcommute htight hassembly c
    rw [levelGap_mul_assembly_mul_levelGap_apply_eq_sum] at hkey
    calc ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
          multiplier triple * (levelSpill crux tightDir triple c ^ 2
            / (levelWeight crux c * (1 - levelWeight crux c)))
        = (∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
            multiplier triple * levelSpill crux tightDir triple c ^ 2)
            / (levelWeight crux c * (1 - levelWeight crux c)) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun triple _ => ?_
          ring
      _ = (6 : ℝ)⁻¹ := by
          rw [hkey, mul_div_right_comm, div_self hn.ne', one_mul]
  rw [Finset.sum_congr rfl fun c _ => hcol c, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-! ## 7. The flipped assembly commutes with the flipped chart -/

/-- The bracket identity behind the dual commutation, for a projector `P` that commutes with
`Ξ`, in the right-associated form of the products. -/
theorem flip_bracket_identity (P Ξ D : Matrix (Fin 6) (Fin 6) ℝ) (hidem : P * P = P)
    (hcomm : P * Ξ = Ξ * P) :
    -((D - D * D) * (Ξ * (P - D))) + D * ((P - D) * (Ξ * (P - D)))
      = -((P - D) * (Ξ * (D - D * D))) + (P - D) * (Ξ * ((P - D) * D)) := by
  have hΞP : Ξ * P = P * Ξ := hcomm.symm
  have hΞPX : ∀ X : Matrix (Fin 6) (Fin 6) ℝ, Ξ * (P * X) = P * (Ξ * X) := fun X => by
    rw [← Matrix.mul_assoc, hΞP, Matrix.mul_assoc]
  have hPPX : ∀ X : Matrix (Fin 6) (Fin 6) ℝ, P * (P * X) = P * X := fun X => by
    rw [← Matrix.mul_assoc, hidem]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, hΞP, hΞPX, hPPX]
  abel

/-- The scaling and the level diagonal commute. -/
theorem diagonal_mul_levelScaling_comm :
    Matrix.diagonal (levelWeight crux) * levelScaling crux
      = levelScaling crux * Matrix.diagonal (levelWeight crux) := by
  rw [levelScaling, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  ext c
  ring

theorem diagonal_mul_levelScalingInv_comm :
    Matrix.diagonal (levelWeight crux) * levelScalingInv crux
      = levelScalingInv crux * Matrix.diagonal (levelWeight crux) := by
  rw [levelScalingInv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  ext c
  ring

/-- **THE FLIPPED CHART COMMUTES WITH THE FLIPPED ASSEMBLY.** -/
theorem flipChart_mul_flipAssembly
    (hcommute : (chartPointOfDesign crux.design).chart
        * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir
        = chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir * (chartPointOfDesign crux.design).chart)
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    :
    levelFlipChart crux
        * chartMultiplierAssembly ((chartArgmaxFamily (chartPointOfDesign crux.design)).image (·ᶜ))
          (flipMultiplier crux tightDir multiplier) (flipTightDir crux tightDir)
      = chartMultiplierAssembly ((chartArgmaxFamily (chartPointOfDesign crux.design)).image (·ᶜ))
          (flipMultiplier crux tightDir multiplier) (flipTightDir crux tightDir)
        * levelFlipChart crux := by
  rw [flipAssembly_eq crux htight]
  set Ξ := chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
    tightDir with hΞ
  set N := levelScaling crux with hN
  set Ni := levelScalingInv crux with hNi
  set M := levelGap crux with hM
  set Mi := (levelGap crux)⁻¹ with hMi
  set D := Matrix.diagonal (levelWeight crux) with hD
  set P := (chartPointOfDesign crux.design).chart with hP
  have hNNi : ∀ X : Matrix (Fin 6) (Fin 6) ℝ, N * (Ni * X) = X := fun X => by
    rw [← Matrix.mul_assoc, levelScaling_mul_levelScalingInv, Matrix.one_mul]
  have hNiN : ∀ X : Matrix (Fin 6) (Fin 6) ℝ, Ni * (N * X) = X := fun X => by
    rw [← Matrix.mul_assoc, levelScalingInv_mul_levelScaling, Matrix.one_mul]
  have hMiM : ∀ X : Matrix (Fin 6) (Fin 6) ℝ, Mi * (M * X) = X := fun X => by
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (levelGap_det_isUnit crux), Matrix.one_mul]
  have hMMi : ∀ X : Matrix (Fin 6) (Fin 6) ℝ, M * (Mi * X) = X := fun X => by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (levelGap_det_isUnit crux), Matrix.one_mul]
  have hNiN1 : Ni * N = 1 := levelScalingInv_mul_levelScaling crux
  have hDNiX : ∀ X : Matrix (Fin 6) (Fin 6) ℝ, D * (Ni * X) = Ni * (D * X) := fun X => by
    rw [← Matrix.mul_assoc, diagonal_mul_levelScalingInv_comm, Matrix.mul_assoc]
  have hDN : D * N = N * D := diagonal_mul_levelScaling_comm crux
  have hPE : levelFlipChart crux = -(N * Mi * N) + D := rfl
  have hMPD : M = P - D := rfl
  have hN2 : N * N = D - D * D := levelScaling_mul_self crux
  -- the two products conjugated by `N`
  have hleft : N * ((-(N * Mi * N) + D) * (Ni * M * Ξ * M * Ni)) * N
      = -((D - D * D) * (Ξ * M)) + D * (M * (Ξ * M)) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc,
      hNiN1, Matrix.mul_one, hNNi, hMiM, hDNiX]
    rw [← Matrix.mul_assoc N N, hN2]
  have hright : N * ((Ni * M * Ξ * M * Ni) * (-(N * Mi * N) + D)) * N
      = -(M * (Ξ * (D - D * D))) + M * (Ξ * (M * D)) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc,
      hNNi, hNiN, hMMi, hDN]
    rw [hN2]
  have hbracket := flip_bracket_identity P Ξ D (chartPointOfDesign crux.design).isIdempotent
    hcommute
  rw [← hMPD] at hbracket
  have hconj : N * (levelFlipChart crux * (Ni * M * Ξ * M * Ni)) * N
      = N * ((Ni * M * Ξ * M * Ni) * levelFlipChart crux) * N := by
    rw [hPE, hleft, hright, hbracket]
  have hcancel : ∀ X Y : Matrix (Fin 6) (Fin 6) ℝ, N * X * N = N * Y * N → X = Y := by
    intro X Y hXY
    have := congrArg (fun Z => Ni * Z * Ni) hXY
    have hNNi1 : N * Ni = 1 := levelScaling_mul_levelScalingInv crux
    simp only [Matrix.mul_assoc, hNiN, hNNi1, Matrix.mul_one] at this
    exact this
  exact hcancel _ _ hconj

/-! ## 8. The annihilator clause transports through the affine kill -/

/-- The square norm of a chart image is the chart form of the vector. -/
theorem chart_mulVec_dotProduct_self_eq (y : Fin 6 → ℝ) :
    ((chartPointOfDesign crux.design).chart *ᵥ y) ⬝ᵥ ((chartPointOfDesign crux.design).chart *ᵥ y)
      = y ⬝ᵥ ((chartPointOfDesign crux.design).chart *ᵥ y) := by
  rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, (chartPointOfDesign crux.design).isSymmetric,
    Matrix.mulVec_mulVec, (chartPointOfDesign crux.design).isIdempotent, dotProduct_comm]

/-- The chart image at an atom is the square-rooted weight times the atom form of the range part. -/
theorem chart_mulVec_apply_eq_sqrt_mul (y : Fin 6 → ℝ) (c : Fin 6) :
    ((chartPointOfDesign crux.design).chart *ᵥ y) c
      = Real.sqrt (crux.design.weight c)
        * (crux.design.atom c ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ y)) := by
  rw [chart_mulVec_eq_row_dotProduct, scaledAtomRows_row, smul_dotProduct, smul_eq_mul]

/-- The weight times the squared atom form is the squared chart image. -/
theorem weight_mul_atom_dotProduct_sq (y : Fin 6 → ℝ) (c : Fin 6) :
    crux.design.weight c * (crux.design.atom c ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ y)) ^ 2
      = ((chartPointOfDesign crux.design).chart *ᵥ y) c ^ 2 := by
  rw [chart_mulVec_apply_eq_sqrt_mul, mul_pow,
    Real.sq_sqrt (show (0 : ℝ) ≤ crux.design.weight c from (crux.weight_pos c).le)]

/-- **THE ANNIHILATOR CLAUSE OF THE FLIPPED SELECTION.**  A zero-sum direction that the flipped
squares annihilate is a primal flat pair `(d / (2 n²), d)` with positive drift, which the affine
kill forbids. -/
theorem flip_annihilator
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (direction : Fin 6 → ℝ) (hsum : ∑ atomIndex : Fin 6, direction atomIndex = 0)
    (hflat : ∀ selected ∈ (chartArgmaxFamily (chartPointOfDesign crux.design)).image (·ᶜ),
      ∑ atomIndex : Fin 6, direction atomIndex * flipTightDir crux tightDir selected atomIndex ^ 2
        = 0) :
    direction = 0 := by
  by_contra hne
  have hwl : ∀ c, crux.design.weight c + chartObjective (chartPointOfDesign crux.design)
      = levelWeight crux c := fun c => rfl
  have hwpos : ∀ c, 0 < levelWeight crux c := fun c => levelWeight_pos crux c
  have hwlt : ∀ c, levelWeight crux c < 1 := fun c => levelWeight_lt_one crux c
  have hn2pos : ∀ c, 0 < levelWeight crux c * (1 - levelWeight crux c) :=
    fun c => mul_pos (hwpos c) (sub_pos.mpr (hwlt c))
  -- the spill squares annihilate the direction at every active triple
  have hspill : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      ∑ c, direction c * levelSpill crux tightDir triple c ^ 2
        / (levelWeight crux c * (1 - levelWeight crux c)) = 0 := by
    intro triple hmem
    have hmemc : tripleᶜ ∈ (chartArgmaxFamily (chartPointOfDesign crux.design)).image (·ᶜ) :=
      Finset.mem_image_of_mem _ hmem
    have hzero := hflat tripleᶜ hmemc
    have hrho := spillNorm_ne_zero crux htight hmem
    simp only [flipTightDir, compl_compl, Pi.smul_apply, smul_eq_mul, mul_pow,
      scaledSpill_apply_sq] at hzero
    have hfactor : ∑ c, direction c * ((spillNorm crux tightDir triple)⁻¹ ^ 2
        * (levelSpill crux tightDir triple c ^ 2 / (levelWeight crux c * (1 - levelWeight crux c))))
        = (spillNorm crux tightDir triple)⁻¹ ^ 2
          * ∑ c, direction c * levelSpill crux tightDir triple c ^ 2
            / (levelWeight crux c * (1 - levelWeight crux c)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      ring
    rw [hfactor] at hzero
    rcases mul_eq_zero.mp hzero with hinv | hsumz
    · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hinv) (inv_ne_zero hrho)
    · exact hsumz
  refine crux.false_of_affineFlatPair
    (fun c => direction c / (2 * (levelWeight crux c * (1 - levelWeight crux c)))) direction hsum
    ?_ ?_
  · -- the drift is `Σ d_c² / (1 - w_c) > 0`
    have hdrift : affineDrift
        (fun c => direction c / (2 * (levelWeight crux c * (1 - levelWeight crux c)))) direction
        (fun c => crux.design.weight c + chartObjective (chartPointOfDesign crux.design))
        = ∑ c, direction c ^ 2 / (1 - levelWeight crux c) := by
      simp only [affineDrift, hwl]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      have h1 := (hwpos c).ne'
      have h2 := (sub_pos.mpr (hwlt c)).ne'
      field_simp
      ring
    rw [hdrift]
    obtain ⟨c0, hc0⟩ := Function.ne_iff.mp hne
    refine Finset.sum_pos' (fun c _ => div_nonneg (sq_nonneg _) (sub_pos.mpr (hwlt c)).le)
      ⟨c0, Finset.mem_univ _, div_pos (sq_pos_iff.mpr hc0) (sub_pos.mpr (hwlt c0))⟩
  · -- every active triple is flat with its own tight direction as the witness
    intro selected hcard hval
    have hmem : selected ∈ chartArgmaxFamily (chartPointOfDesign crux.design) :=
      (mem_chartArgmaxFamily_iff _ _).mpr ⟨hcard, hval.ge⟩
    refine ⟨(scaledAtomRows crux.design)ᵀ *ᵥ tightDir selected,
      crux.tightVec_frame_ne_zero htight hmem, ?_, ?_⟩
    · -- tightness in the atom form
      have hoff : ∀ c, c ∉ selected → levelWeight crux c * tightDir selected c ^ 2 = 0 :=
        fun c hc => by
          rw [(htight selected hmem).hasSupport c hc]
          ring
      have hleft : ∑ c ∈ selected, crux.design.weight c
          / (crux.design.weight c + chartObjective (chartPointOfDesign crux.design))
          * (crux.design.atom c ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir selected)) ^ 2
          = ∑ c ∈ selected, levelWeight crux c * tightDir selected c ^ 2 := by
        refine Finset.sum_congr rfl fun c hc => ?_
        rw [hwl, div_mul_eq_mul_div, weight_mul_atom_dotProduct_sq,
          chart_mulVec_tightDir_eq_levelWeight_mul crux htight hmem hc]
        have h1 := (hwpos c).ne'
        field_simp
      have hright : ∑ c, crux.design.weight c
          * (crux.design.atom c ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir selected)) ^ 2
          = ∑ c, levelWeight crux c * tightDir selected c ^ 2 := by
        have hnorm : ∑ c, crux.design.weight c
            * (crux.design.atom c ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir selected)) ^ 2
            = ((chartPointOfDesign crux.design).chart *ᵥ tightDir selected)
              ⬝ᵥ ((chartPointOfDesign crux.design).chart *ᵥ tightDir selected) := by
          rw [dotProduct]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [weight_mul_atom_dotProduct_sq, sq]
        rw [hnorm, chart_mulVec_dotProduct_self_eq, dotProduct]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [tightDir_mul_chart_mulVec crux htight hmem c]
      rw [hleft, hright]
      exact Finset.sum_subset (Finset.subset_univ _) fun c _ hc => hoff c hc
    · -- flatness in the atom form
      have hS : ∀ c, ((chartPointOfDesign crux.design).chart *ᵥ tightDir selected) c
          = levelSpill crux tightDir selected c + levelWeight crux c * tightDir selected c :=
        fun c => by
          rw [levelSpill, levelGap, Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec_diagonal]
          ring
      have hyS : ∀ c, tightDir selected c * levelSpill crux tightDir selected c = 0 := fun c =>
        tightDir_mul_levelSpill crux htight hmem c
      have hleft : ∑ c ∈ selected,
          (2 * (direction c / (2 * (levelWeight crux c * (1 - levelWeight crux c))))
            - direction c / (crux.design.weight c + chartObjective (chartPointOfDesign crux.design)))
          * (crux.design.weight c
            / (crux.design.weight c + chartObjective (chartPointOfDesign crux.design)))
          * (crux.design.atom c ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir selected)) ^ 2
          = ∑ c ∈ selected, direction c / (levelWeight crux c * (1 - levelWeight crux c))
              * levelWeight crux c ^ 2 * tightDir selected c ^ 2 := by
        refine Finset.sum_congr rfl fun c hc => ?_
        have hBc := chart_mulVec_tightDir_eq_levelWeight_mul crux htight hmem hc
        have h1 := (hwpos c).ne'
        have h2 := (sub_pos.mpr (hwlt c)).ne'
        rw [hwl]
        calc (2 * (direction c / (2 * (levelWeight crux c * (1 - levelWeight crux c))))
              - direction c / levelWeight crux c)
              * (crux.design.weight c / levelWeight crux c)
              * (crux.design.atom c ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir selected)) ^ 2
            = (2 * (direction c / (2 * (levelWeight crux c * (1 - levelWeight crux c))))
              - direction c / levelWeight crux c)
              * (crux.design.weight c
                * (crux.design.atom c ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir selected)) ^ 2)
              / levelWeight crux c := by ring
          _ = (2 * (direction c / (2 * (levelWeight crux c * (1 - levelWeight crux c))))
              - direction c / levelWeight crux c)
              * (levelWeight crux c * tightDir selected c) ^ 2 / levelWeight crux c := by
              rw [weight_mul_atom_dotProduct_sq, hBc]
          _ = direction c / (levelWeight crux c * (1 - levelWeight crux c))
              * levelWeight crux c ^ 2 * tightDir selected c ^ 2 := by
              field_simp
              ring
      have hright : ∑ c, 2 * (direction c / (2 * (levelWeight crux c * (1 - levelWeight crux c))))
          * crux.design.weight c
          * (crux.design.atom c ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir selected)) ^ 2
          = ∑ c, direction c / (levelWeight crux c * (1 - levelWeight crux c))
              * levelWeight crux c ^ 2 * tightDir selected c ^ 2 := by
        have hsplit : ∀ c, 2 * (direction c / (2 * (levelWeight crux c * (1 - levelWeight crux c))))
            * crux.design.weight c
            * (crux.design.atom c ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir selected)) ^ 2
            = direction c * levelSpill crux tightDir selected c ^ 2
                / (levelWeight crux c * (1 - levelWeight crux c))
              + direction c / (levelWeight crux c * (1 - levelWeight crux c))
                * levelWeight crux c ^ 2 * tightDir selected c ^ 2 := fun c => by
          have h3 := (hn2pos c).ne'
          have hmid : levelSpill crux tightDir selected c
              * (levelWeight crux c * tightDir selected c) = 0 := by
            rw [mul_comm (levelSpill crux tightDir selected c), mul_assoc, hyS c, mul_zero]
          have hmid2 : 2 * levelSpill crux tightDir selected c
              * (levelWeight crux c * tightDir selected c) = 0 := by
            rw [mul_assoc, hmid, mul_zero]
          rw [mul_assoc (2 * (direction c / (2 * (levelWeight crux c * (1 - levelWeight crux c))))),
            weight_mul_atom_dotProduct_sq, hS c, add_sq, hmid2, add_zero]
          field_simp
        rw [Finset.sum_congr rfl fun c _ => hsplit c, Finset.sum_add_distrib, hspill selected hmem,
          zero_add]
      rw [hleft, hright]
      exact Finset.sum_subset (Finset.subset_univ _) fun c _ hc => by
        rw [(htight selected hmem).hasSupport c hc]
        ring

/-! ## 9. The selection package at the flipped crux -/

/-- **THE FLIPPED SELECTION IS A FULL SELECTION OF THE FLIPPED CRUX.**  Tight directions,
assembly diagonal `1/6`, the annihilator clause, nonnegative multipliers that sum to one, the
weight sum, and the commutation, all with the explicit transported data. -/
theorem levelFlipCrux_selection
    (hcommute : (chartPointOfDesign crux.design).chart
        * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir
        = chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir * (chartPointOfDesign crux.design).chart)
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hnonneg : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      0 ≤ multiplier triple) :
    (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign (levelFlipCrux crux).design),
        IsChartTightDirection (chartPointOfDesign (levelFlipCrux crux).design).chart
          (chartPointOfDesign (levelFlipCrux crux).design).weight
          (chartObjective (chartPointOfDesign (levelFlipCrux crux).design)) triple
          (flipTightDir crux tightDir triple))
      ∧ (∀ atomIndex : Fin 6,
        ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign (levelFlipCrux crux).design),
          flipMultiplier crux tightDir multiplier triple
            * flipTightDir crux tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
      ∧ (∀ direction : Fin 6 → ℝ, (∑ atomIndex : Fin 6, direction atomIndex = 0) →
        (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign (levelFlipCrux crux).design),
          ∑ atomIndex : Fin 6, direction atomIndex * flipTightDir crux tightDir triple atomIndex ^ 2
            = 0) →
        direction = 0)
      ∧ (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign (levelFlipCrux crux).design),
        0 ≤ flipMultiplier crux tightDir multiplier triple)
      ∧ (∑ triple ∈ chartArgmaxFamily (chartPointOfDesign (levelFlipCrux crux).design),
        flipMultiplier crux tightDir multiplier triple = 1)
      ∧ (∑ atomIndex : Fin 6, (chartPointOfDesign (levelFlipCrux crux).design).weight atomIndex = 1)
      ∧ (chartPointOfDesign (levelFlipCrux crux).design).chart
          * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign (levelFlipCrux crux).design))
            (flipMultiplier crux tightDir multiplier) (flipTightDir crux tightDir)
        = chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign (levelFlipCrux crux).design))
            (flipMultiplier crux tightDir multiplier) (flipTightDir crux tightDir)
          * (chartPointOfDesign (levelFlipCrux crux).design).chart := by
  rw [chartPointOfDesign_levelFlipCrux, chartArgmaxFamily_levelFlipPoint]
  exact ⟨fun triple hmem => flipTightDir_isChartTightDirection crux htight hmem,
    flipAssembly_diagonal crux hcommute htight hassembly,
    flip_annihilator crux htight,
    fun triple hmem => flipMultiplier_nonneg crux hnonneg hmem,
    sum_flipMultiplier crux hcommute htight hassembly,
    (levelFlipPoint crux).weight_sum_one,
    flipChart_mul_flipAssembly crux hcommute htight⟩

/-! ## 10. The first pulled-back condition: the dual share-flat exclusion -/

/-- The flipped chart image of the flipped direction, atom by atom. -/
theorem levelFlipChart_mulVec_flipTightDir_apply
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    {triple : Finset (Fin 6)} (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    (c : Fin 6) :
    (levelFlipChart crux *ᵥ flipTightDir crux tightDir tripleᶜ) c ^ 2
      / levelWeight crux c
      = (spillNorm crux tightDir triple)⁻¹ ^ 2
        * (if c ∈ triple then (1 - levelWeight crux c) * tightDir triple c ^ 2
          else levelSpill crux tightDir triple c ^ 2 / (1 - levelWeight crux c)) := by
  have hn := (mul_pos (levelWeight_pos crux c) (sub_pos.mpr (levelWeight_lt_one crux c)))
  have hsq := Real.sq_sqrt hn.le
  have hwne := (levelWeight_pos crux c).ne'
  have h1ne := (sub_pos.mpr (levelWeight_lt_one crux c)).ne'
  have hrho := spillNorm_ne_zero crux htight hmem
  rw [flipTightDir, compl_compl, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
    levelFlipChart_mulVec_scaledSpill, Pi.add_apply, Pi.neg_apply, levelScaling,
    Matrix.mulVec_diagonal, Matrix.mulVec_diagonal, scaledSpill_apply]
  by_cases hc : c ∈ triple
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc), levelSpill_apply_of_mem crux htight hmem hc,
      mul_zero, mul_zero, add_zero, mul_pow, neg_sq, mul_pow, hsq]
    field_simp
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hc), (htight triple hmem).hasSupport c hc,
      mul_zero, neg_zero, zero_add]
    have hn' := hn.ne'
    simp only [mul_pow, inv_pow, hsq]
    field_simp

/-- **THE DUAL SHARE-FLAT EXCLUSION.**  At a count-six crux, a weight direction with
`Σ_{c ∈ T} (1 - w_c) y_{T,c}² dt_c + Σ_{c ∉ T} dt_c (P y_T)_c² / (1 - w_c) = 0` at every active
triple is zero: the matrix `Y'(1 - W) + S'(1 - W)⁻¹` is injective.  This is the share-flat
exclusion of the flipped crux, pulled back through the transported selection. -/
theorem SixThreeCrux.dualShareFlat_eq_zero_of_card_eq_six
    (hcommute : (chartPointOfDesign crux.design).chart
        * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir
        = chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir * (chartPointOfDesign crux.design).chart)
    (hsix : (chartArgmaxFamily (chartPointOfDesign crux.design)).card = 6)
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hnonneg : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      0 ≤ multiplier triple)
    (dt : Fin 6 → ℝ)
    (hdual : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      ∑ c, dt c * (if c ∈ triple then (1 - levelWeight crux c) * tightDir triple c ^ 2
        else ((chartPointOfDesign crux.design).chart *ᵥ tightDir triple) c ^ 2
          / (1 - levelWeight crux c)) = 0) :
    dt = 0 := by
  obtain ⟨htightE, hassemblyE, hannihilatorE, hnonnegE, hmulSumE, _, _⟩ :=
    levelFlipCrux_selection crux hcommute htight hassembly hnonneg
  have hsixE : (chartArgmaxFamily (chartPointOfDesign (levelFlipCrux crux).design)).card = 6 := by
    rw [card_chartArgmaxFamily_levelFlipCrux]
    exact hsix
  refine (levelFlipCrux crux).shareFlat_eq_zero_of_card_eq_six hsixE htightE hassemblyE
    hannihilatorE hnonnegE hmulSumE dt ?_
  intro selected hmemE
  rw [chartPointOfDesign_levelFlipCrux] at hmemE ⊢
  rw [chartArgmaxFamily_levelFlipPoint] at hmemE
  obtain ⟨triple, hmem, hsel⟩ := Finset.mem_image.mp hmemE
  have hsel' : selected = tripleᶜ := hsel.symm
  subst hsel'
  have hweight : ∀ c, (levelFlipCrux crux).design.weight c + chartObjective (levelFlipPoint crux)
      = levelWeight crux c := fun c => by
    rw [weight_levelFlipCrux, chartObjective_levelFlipPoint]
    rfl
  have hshape : ∀ c, dt c * ((levelFlipPoint crux).chart *ᵥ flipTightDir crux tightDir tripleᶜ) c ^ 2
      / ((levelFlipCrux crux).design.weight c + chartObjective (levelFlipPoint crux))
      = (spillNorm crux tightDir triple)⁻¹ ^ 2
        * (dt c * (if c ∈ triple then (1 - levelWeight crux c) * tightDir triple c ^ 2
          else ((chartPointOfDesign crux.design).chart *ᵥ tightDir triple) c ^ 2
            / (1 - levelWeight crux c))) := fun c => by
    rw [hweight, mul_div_assoc]
    show dt c * ((levelFlipChart crux *ᵥ flipTightDir crux tightDir tripleᶜ) c ^ 2
      / levelWeight crux c) = _
    rw [levelFlipChart_mulVec_flipTightDir_apply crux htight hmem c]
    by_cases hc : c ∈ triple
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hc), ite_eq_left_of_eq_true _ _ (eq_true hc)]
      ring
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hc), ite_eq_right_of_eq_false _ _ (eq_false hc),
        levelSpill_apply_of_notMem crux htight hmem hc]
      ring
  rw [Finset.sum_congr rfl fun c _ => hshape c, ← Finset.mul_sum, hdual triple hmem, mul_zero]

end Selection

end Gtz
