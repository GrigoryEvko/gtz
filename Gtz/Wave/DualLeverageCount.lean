import Gtz.Wave.SixPositiveMultipliers
import Gtz.Wave.LeakResolvent
import Gtz.Wave.KTwoFrameChart

/-!
# The two leverages under the level flip

`Gtz/Wave/SixPositiveMultipliers.lean` counts the leverages `θ_T = μ_T a_Tᵀ Ra⁻¹ a_T` of the
tight vectors `a_T = Vᵀ y_T` in the range frame of a crux, with `Ra = Σ_T μ_T a_T a_Tᵀ` the
dyad assembly.  They sum to three, the rank.  The flipped crux of `Gtz/Wave/LevelFlip.lean`
carries the same count on the complementary family.  This module gives the exact relation
between the two counts, and the count of positive multipliers that follows from it.

## The dual tight vector

The flipped selection of `Gtz/Wave/LevelFlipSelection.lean` sends the block `T` to its
complement with the tight direction `N⁻¹ σ_T / ρ_T` and the multiplier `μ_T ρ_T²`, where
`σ_T = M y_T` is the spill and `ρ_T` its scaled norm.  In a leverage the spill norm cancels
between the multiplier and the two directions, so the dual leverage is the leverage of the
unnormalized vector

    b_T = V_Eᵀ (N⁻¹ σ_T)      (`dualTightVec`)

against the assembly `Σ_T μ_T b_T b_Tᵀ`, with the SAME family and the SAME multipliers as the
primal count.

## The cross assembly vanishes

`M N⁻¹ P_E = (P - 1) N⁻¹ D_w` by the definition of the flipped chart and `n² + w² = w`, and
`Vᵀ Ξ (P - 1) = 0` by the commutation of the assembly with the chart.  So

    Σ_T μ_T a_T b_Tᵀ = Vᵀ Ξ M N⁻¹ V_E = 0     (`crossDyadAssembly_eq_zero`).

## The complementary projector

Two dyad assemblies with a vanishing cross assembly give two symmetric idempotent matrices on
the family, of trace three each, whose product is zero.  At six blocks their sum is the
identity (`complementary_leverage`), so

    θ_T + θ^E_{Tᶜ} = 1

at every active block of a count-six crux.  A block with multiplier zero has both leverages
zero, so no multiplier vanishes: `SixThreeCrux.six_le_card_filter_pos_multiplier`.  This is the
statement that the first-order package cannot reach (`logs/qsix_frame5b.log`), and the flip
reaches it, because the flip is not in that package.

## What is named

`SixThreeCrux.leverage_add_dualLeverage_eq_one` is the identity with the dual vector, and
`SixThreeCrux.leverage_add_leverage_levelFlipCrux_eq_one` is the same identity with the
leverage of the flipped crux itself, through `dualLeverage_eq_leverage_levelFlipCrux`.
`SixThreeCrux.card_filter_pos_multiplier_eq_six` and
`SixThreeCrux.six_le_card_filter_pos_multiplier` carry the count of positive multipliers, and
`SixThreeCrux.exists_tightSelection_card_filter_pos_eq_six` carries it for the kernel's own
selection.

Measured at 256 bits (`scratchpad/fakecrux/qdualleverage.jl`,
`scratchpad/fakecrux/logs/qdualleverage.log`, 88 stationary data of counts five to nine): the
cross assembly vanishes at 88 of 88 (worst entry `3.3e-72`), the pair sums to one at the 17
count-six data (worst deviation `4.4e-70`), and the pair is at most one at every other count,
with the value zero exactly at the blocks of multiplier zero.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

/-! ## 1. Two dyad assemblies with a vanishing cross assembly -/

section CrossAssembly

variable {family : Finset (Finset (Fin 6))} {mult : Finset (Fin 6) → ℝ}
  {vec vecOne vecTwo : Finset (Fin 6) → (Fin 3 → ℝ)}

/-- The cross assembly `Σ_T μ_T a_T b_Tᵀ` of two families of vectors. -/
noncomputable def crossDyadAssembly (family : Finset (Finset (Fin 6)))
    (mult : Finset (Fin 6) → ℝ) (vecA vecB : Finset (Fin 6) → (Fin 3 → ℝ)) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  ∑ triple ∈ family, mult triple • vecMulVec (vecA triple) (vecB triple)

/-- The cross assembly of one family with itself is the dyad assembly. -/
theorem crossDyadAssembly_self :
    crossDyadAssembly family mult vec vec = dyadAssembly family mult vec := rfl

/-- The dyad assembly is symmetric. -/
theorem dyadAssembly_transpose :
    (dyadAssembly family mult vec)ᵀ = dyadAssembly family mult vec := by
  ext rowIndex colIndex
  simp only [Matrix.transpose_apply, dyadAssembly, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun triple _ => by ring

/-- The inverse of the dyad assembly is symmetric. -/
theorem dyadAssembly_inv_transpose :
    ((dyadAssembly family mult vec)⁻¹)ᵀ = (dyadAssembly family mult vec)⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, dyadAssembly_transpose]

/-- The inverse assembly moves across the dot product. -/
theorem dotProduct_dyadAssembly_inv_left (probe other : Fin 3 → ℝ) :
    probe ⬝ᵥ ((dyadAssembly family mult vec)⁻¹ *ᵥ other)
      = ((dyadAssembly family mult vec)⁻¹ *ᵥ probe) ⬝ᵥ other := by
  rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, dyadAssembly_inv_transpose]

/-- The pairing through the inverse assembly is symmetric. -/
theorem dotProduct_dyadAssembly_inv_comm (probe other : Fin 3 → ℝ) :
    probe ⬝ᵥ ((dyadAssembly family mult vec)⁻¹ *ᵥ other)
      = other ⬝ᵥ ((dyadAssembly family mult vec)⁻¹ *ᵥ probe) := by
  rw [dotProduct_dyadAssembly_inv_left, dotProduct_comm]

/-- The bilinear form of the cross assembly. -/
theorem dotProduct_crossDyadAssembly_mulVec (probe other : Fin 3 → ℝ) :
    probe ⬝ᵥ (crossDyadAssembly family mult vecOne vecTwo *ᵥ other)
      = ∑ triple ∈ family,
          mult triple * (probe ⬝ᵥ vecOne triple) * (vecTwo triple ⬝ᵥ other) := by
  rw [crossDyadAssembly, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun triple _ => ?_
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_vecMulVec_mulVec_pair]
  ring

/-- The hat matrix of a dyad assembly, indexed by the family.  Its diagonal is the leverage. -/
noncomputable def leverageHat (family : Finset (Finset (Fin 6))) (mult : Finset (Fin 6) → ℝ)
    (vec : Finset (Fin 6) → (Fin 3 → ℝ)) :
    Matrix {x // x ∈ family} {x // x ∈ family} ℝ :=
  Matrix.of fun rowBlock colBlock =>
    Real.sqrt (mult rowBlock.1) * Real.sqrt (mult colBlock.1)
      * (vec rowBlock.1 ⬝ᵥ ((dyadAssembly family mult vec)⁻¹ *ᵥ vec colBlock.1))

theorem leverageHat_apply (rowBlock colBlock : {x // x ∈ family}) :
    leverageHat family mult vec rowBlock colBlock
      = Real.sqrt (mult rowBlock.1) * Real.sqrt (mult colBlock.1)
        * (vec rowBlock.1 ⬝ᵥ ((dyadAssembly family mult vec)⁻¹ *ᵥ vec colBlock.1)) := rfl

/-- The diagonal of the hat matrix is the leverage of the block. -/
theorem leverageHat_diag (hnonneg : ∀ triple ∈ family, 0 ≤ mult triple)
    (rowBlock : {x // x ∈ family}) :
    leverageHat family mult vec rowBlock rowBlock
      = mult rowBlock.1
        * (vec rowBlock.1 ⬝ᵥ ((dyadAssembly family mult vec)⁻¹ *ᵥ vec rowBlock.1)) := by
  rw [leverageHat_apply, Real.mul_self_sqrt (hnonneg rowBlock.1 rowBlock.2)]

/-- The hat matrix is symmetric. -/
theorem leverageHat_transpose :
    (leverageHat family mult vec)ᵀ = leverageHat family mult vec := by
  ext rowBlock colBlock
  rw [Matrix.transpose_apply, leverageHat_apply, leverageHat_apply,
    dotProduct_dyadAssembly_inv_comm]
  ring

/-- A sum over the family, read on the subtype. -/
theorem sum_subtype_family (summand : Finset (Fin 6) → ℝ) :
    ∑ blockIndex : {x // x ∈ family}, summand blockIndex.1
      = ∑ triple ∈ family, summand triple :=
  Finset.sum_coe_sort family summand

/-- **THE PRODUCT OF TWO HAT MATRICES** passes through the cross assembly. -/
theorem leverageHat_mul_apply (hnonneg : ∀ triple ∈ family, 0 ≤ mult triple)
    (rowBlock colBlock : {x // x ∈ family}) :
    (leverageHat family mult vecOne * leverageHat family mult vecTwo) rowBlock colBlock
      = Real.sqrt (mult rowBlock.1) * Real.sqrt (mult colBlock.1)
        * (((dyadAssembly family mult vecOne)⁻¹ *ᵥ vecOne rowBlock.1) ⬝ᵥ
            (crossDyadAssembly family mult vecOne vecTwo
              *ᵥ ((dyadAssembly family mult vecTwo)⁻¹ *ᵥ vecTwo colBlock.1))) := by
  classical
  have hterm : ∀ midBlock : {x // x ∈ family},
      leverageHat family mult vecOne rowBlock midBlock
          * leverageHat family mult vecTwo midBlock colBlock
        = Real.sqrt (mult rowBlock.1) * Real.sqrt (mult colBlock.1)
          * (mult midBlock.1
              * (((dyadAssembly family mult vecOne)⁻¹ *ᵥ vecOne rowBlock.1) ⬝ᵥ vecOne midBlock.1)
              * (vecTwo midBlock.1
                  ⬝ᵥ ((dyadAssembly family mult vecTwo)⁻¹ *ᵥ vecTwo colBlock.1))) := by
    intro midBlock
    have hsq : Real.sqrt (mult midBlock.1) * Real.sqrt (mult midBlock.1) = mult midBlock.1 :=
      Real.mul_self_sqrt (hnonneg midBlock.1 midBlock.2)
    rw [leverageHat_apply, leverageHat_apply,
      dotProduct_dyadAssembly_inv_left (vec := vecOne) (vecOne rowBlock.1) (vecOne midBlock.1)]
    linear_combination (Real.sqrt (mult rowBlock.1) * Real.sqrt (mult colBlock.1)
      * (((dyadAssembly family mult vecOne)⁻¹ *ᵥ vecOne rowBlock.1) ⬝ᵥ vecOne midBlock.1)
      * (vecTwo midBlock.1
          ⬝ᵥ ((dyadAssembly family mult vecTwo)⁻¹ *ᵥ vecTwo colBlock.1))) * hsq
  rw [Matrix.mul_apply, Finset.sum_congr rfl fun midBlock _ => hterm midBlock,
    sum_subtype_family (family := family) fun triple =>
      Real.sqrt (mult rowBlock.1) * Real.sqrt (mult colBlock.1)
        * (mult triple
            * (((dyadAssembly family mult vecOne)⁻¹ *ᵥ vecOne rowBlock.1) ⬝ᵥ vecOne triple)
            * (vecTwo triple ⬝ᵥ ((dyadAssembly family mult vecTwo)⁻¹ *ᵥ vecTwo colBlock.1))),
    ← Finset.mul_sum, dotProduct_crossDyadAssembly_mulVec]

/-- The hat matrix is idempotent. -/
theorem leverageHat_mul_self (hnonneg : ∀ triple ∈ family, 0 ≤ mult triple)
    (hunit : IsUnit (dyadAssembly family mult vec).det) :
    leverageHat family mult vec * leverageHat family mult vec
      = leverageHat family mult vec := by
  ext rowBlock colBlock
  rw [leverageHat_mul_apply hnonneg, crossDyadAssembly_self, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec,
    ← dotProduct_dyadAssembly_inv_left (vec := vec) (vec rowBlock.1) (vec colBlock.1),
    leverageHat_apply]

/-- Two hat matrices with a vanishing cross assembly annihilate each other. -/
theorem leverageHat_mul_eq_zero (hnonneg : ∀ triple ∈ family, 0 ≤ mult triple)
    (hcross : crossDyadAssembly family mult vecOne vecTwo = 0) :
    leverageHat family mult vecOne * leverageHat family mult vecTwo = 0 := by
  ext rowBlock colBlock
  rw [leverageHat_mul_apply hnonneg, hcross, Matrix.zero_mulVec, dotProduct_zero, mul_zero,
    Matrix.zero_apply]

/-- The trace of the hat matrix is the rank. -/
theorem trace_leverageHat (hnonneg : ∀ triple ∈ family, 0 ≤ mult triple)
    (hunit : IsUnit (dyadAssembly family mult vec).det) :
    Matrix.trace (leverageHat family mult vec) = 3 := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply]
  rw [Finset.sum_congr rfl fun rowBlock _ => leverageHat_diag hnonneg rowBlock,
    sum_subtype_family (family := family) fun triple =>
      mult triple * (vec triple ⬝ᵥ ((dyadAssembly family mult vec)⁻¹ *ᵥ vec triple))]
  exact sum_leverage_eq_three hunit

/-- **THE COMPLEMENTARY LEVERAGE IDENTITY.**  Six blocks, two dyad assemblies of rank three
with a vanishing cross assembly: the two leverages of a block add to one. -/
theorem complementary_leverage (hcard : family.card = 6)
    (hnonneg : ∀ triple ∈ family, 0 ≤ mult triple)
    (hunitA : IsUnit (dyadAssembly family mult vecOne).det)
    (hunitB : IsUnit (dyadAssembly family mult vecTwo).det)
    (hcross : crossDyadAssembly family mult vecOne vecTwo = 0)
    {triple : Finset (Fin 6)} (hmem : triple ∈ family) :
    mult triple * (vecOne triple ⬝ᵥ ((dyadAssembly family mult vecOne)⁻¹ *ᵥ vecOne triple))
        + mult triple * (vecTwo triple ⬝ᵥ ((dyadAssembly family mult vecTwo)⁻¹ *ᵥ vecTwo triple))
      = 1 := by
  classical
  set hatA := leverageHat family mult vecOne with hhatA
  set hatB := leverageHat family mult vecTwo with hhatB
  set slack : Matrix {x // x ∈ family} {x // x ∈ family} ℝ := 1 - hatA - hatB with hslack
  have hAA : hatA * hatA = hatA := leverageHat_mul_self hnonneg hunitA
  have hBB : hatB * hatB = hatB := leverageHat_mul_self hnonneg hunitB
  have hAB : hatA * hatB = 0 := leverageHat_mul_eq_zero hnonneg hcross
  have hBA : hatB * hatA = 0 := by
    have hT := congrArg Matrix.transpose hAB
    rw [Matrix.transpose_mul, hhatA, hhatB, leverageHat_transpose, leverageHat_transpose,
      Matrix.transpose_zero] at hT
    exact hT
  have hslackT : slackᵀ = slack := by
    rw [hslack, Matrix.transpose_sub, Matrix.transpose_sub, Matrix.transpose_one, hhatA, hhatB,
      leverageHat_transpose, leverageHat_transpose]
  have hslackSq : slack * slack = slack := by
    simp only [hslack, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hAA, hBB,
      hAB, hBA]
    abel
  have htrace : Matrix.trace slack = 0 := by
    rw [hslack, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_one,
      trace_leverageHat hnonneg hunitA, trace_leverageHat hnonneg hunitB, Fintype.card_coe, hcard]
    norm_num
  have hdiag : ∀ colBlock : {x // x ∈ family},
      slack colBlock colBlock = ∑ rowBlock : {x // x ∈ family}, slack rowBlock colBlock ^ 2 := by
    intro colBlock
    have hstep : slack colBlock colBlock = (slackᵀ * slack) colBlock colBlock := by
      rw [hslackT, hslackSq]
    rw [hstep, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun rowBlock _ => by rw [Matrix.transpose_apply]; ring
  have hsum : ∑ colBlock : {x // x ∈ family},
      ∑ rowBlock : {x // x ∈ family}, slack rowBlock colBlock ^ 2 = 0 := by
    have hdiagSum : ∑ colBlock : {x // x ∈ family}, slack colBlock colBlock
        = ∑ colBlock : {x // x ∈ family},
          ∑ rowBlock : {x // x ∈ family}, slack rowBlock colBlock ^ 2 :=
      Finset.sum_congr rfl fun colBlock _ => hdiag colBlock
    rw [← hdiagSum]
    simpa only [Matrix.trace, Matrix.diag_apply] using htrace
  have hzero : ∀ rowBlock colBlock : {x // x ∈ family}, slack rowBlock colBlock = 0 := by
    intro rowBlock colBlock
    have hinner := (Finset.sum_eq_zero_iff_of_nonneg fun colB _ =>
      Finset.sum_nonneg fun rowB _ => sq_nonneg (slack rowB colB)).mp hsum colBlock
      (Finset.mem_univ colBlock)
    have := (Finset.sum_eq_zero_iff_of_nonneg fun rowB _ =>
      sq_nonneg (slack rowB colBlock)).mp hinner rowBlock (Finset.mem_univ rowBlock)
    exact pow_eq_zero_iff two_ne_zero |>.mp this
  have hentry := hzero ⟨triple, hmem⟩ ⟨triple, hmem⟩
  rw [hslack] at hentry
  simp only [Matrix.sub_apply, Matrix.one_apply_eq] at hentry
  rw [hhatA, hhatB, leverageHat_diag hnonneg ⟨triple, hmem⟩,
    leverageHat_diag hnonneg ⟨triple, hmem⟩] at hentry
  linarith

/-- A block of zero multiplier has both leverages zero, so the complementary identity fails
there.  Hence every multiplier is positive. -/
theorem pos_mult_of_complementary_leverage (hcard : family.card = 6)
    (hnonneg : ∀ triple ∈ family, 0 ≤ mult triple)
    (hunitA : IsUnit (dyadAssembly family mult vecOne).det)
    (hunitB : IsUnit (dyadAssembly family mult vecTwo).det)
    (hcross : crossDyadAssembly family mult vecOne vecTwo = 0)
    {triple : Finset (Fin 6)} (hmem : triple ∈ family) :
    0 < mult triple := by
  rcases lt_or_eq_of_le (hnonneg triple hmem) with hpos | hzero
  · exact hpos
  · exfalso
    have hid := complementary_leverage hcard hnonneg hunitA hunitB hcross hmem
    rw [← hzero] at hid
    simp only [zero_mul, add_zero] at hid
    exact zero_ne_one hid

end CrossAssembly

/-! ## 2. The two vectors of a block at a crux -/

section Vectors

variable (crux : SixThreeCrux)

/-- The tight vector of a block in the range frame of the crux.  This is the vector whose
leverage `Gtz/Wave/SixPositiveMultipliers.lean` counts, there under a local name only. -/
noncomputable def rangeTightVec (tightDir : Finset (Fin 6) → (Fin 6 → ℝ))
    (triple : Finset (Fin 6)) : Fin 3 → ℝ :=
  (scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple

/-- The dual tight vector of a block: the scaled spill in the range frame of the flipped crux.
It is the flipped tight vector of the complement, times the spill norm. -/
noncomputable def dualTightVec (tightDir : Finset (Fin 6) → (Fin 6 → ℝ))
    (triple : Finset (Fin 6)) : Fin 3 → ℝ :=
  (scaledAtomRows (levelFlipCrux crux).design)ᵀ *ᵥ scaledSpill crux tightDir triple

variable {crux}

/-- The frame kills the chart on the left: `Vᵀ P = Vᵀ`. -/
theorem transpose_scaledAtomRows_mul_chart (design : WeightedDesign 6 3) :
    (scaledAtomRows design)ᵀ * (chartPointOfDesign design).chart = (scaledAtomRows design)ᵀ := by
  have hsplit : (chartPointOfDesign design).chart
      = scaledAtomRows design * (scaledAtomRows design)ᵀ :=
    (scaledAtomRows_mul_transpose design).symm
  rw [hsplit, ← Matrix.mul_assoc, transpose_mul_scaledAtomRows, Matrix.one_mul]

/-- The chart fixes the frame: `P V = V`. -/
theorem chart_mul_scaledAtomRows (design : WeightedDesign 6 3) :
    (chartPointOfDesign design).chart * scaledAtomRows design = scaledAtomRows design := by
  have hsplit : (chartPointOfDesign design).chart
      = scaledAtomRows design * (scaledAtomRows design)ᵀ :=
    (scaledAtomRows_mul_transpose design).symm
  rw [hsplit, Matrix.mul_assoc, transpose_mul_scaledAtomRows, Matrix.mul_one]

/-- The chart of the flipped crux is the flipped chart. -/
theorem chart_chartPointOfDesign_levelFlipCrux (crux : SixThreeCrux) :
    (chartPointOfDesign (levelFlipCrux crux).design).chart = levelFlipChart crux := by
  rw [chartPointOfDesign_levelFlipCrux]
  rfl

/-- The flipped chart fixes the flipped frame. -/
theorem levelFlipChart_mul_scaledAtomRows_levelFlipCrux (crux : SixThreeCrux) :
    levelFlipChart crux * scaledAtomRows (levelFlipCrux crux).design
      = scaledAtomRows (levelFlipCrux crux).design := by
  rw [← chart_chartPointOfDesign_levelFlipCrux, chart_mul_scaledAtomRows]

/-- The scaling identity `N + D_w N⁻¹ D_w = N⁻¹ D_w`, from `n² + w² = w`. -/
theorem levelScaling_add_diag_mul_levelScalingInv_mul_diag (crux : SixThreeCrux) :
    levelScaling crux + Matrix.diagonal (levelWeight crux) * levelScalingInv crux
        * Matrix.diagonal (levelWeight crux)
      = levelScalingInv crux * Matrix.diagonal (levelWeight crux) := by
  have hentry : ∀ atomIndex : Fin 6,
      Real.sqrt (levelWeight crux atomIndex * (1 - levelWeight crux atomIndex))
          + levelWeight crux atomIndex
            * (Real.sqrt (levelWeight crux atomIndex * (1 - levelWeight crux atomIndex)))⁻¹
            * levelWeight crux atomIndex
        = (Real.sqrt (levelWeight crux atomIndex * (1 - levelWeight crux atomIndex)))⁻¹
            * levelWeight crux atomIndex := by
    intro atomIndex
    have hpos : 0 < levelWeight crux atomIndex * (1 - levelWeight crux atomIndex) :=
      mul_pos (levelWeight_pos crux atomIndex)
        (sub_pos.mpr (levelWeight_lt_one crux atomIndex))
    have hsq : Real.sqrt (levelWeight crux atomIndex * (1 - levelWeight crux atomIndex))
        * Real.sqrt (levelWeight crux atomIndex * (1 - levelWeight crux atomIndex))
        = levelWeight crux atomIndex * (1 - levelWeight crux atomIndex) :=
      Real.mul_self_sqrt hpos.le
    have hne : Real.sqrt (levelWeight crux atomIndex * (1 - levelWeight crux atomIndex)) ≠ 0 :=
      (levelScaling_apply_pos crux atomIndex).ne'
    field_simp
    linear_combination hsq
  rw [levelScaling, levelScalingInv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_add]
  congr 1
  funext atomIndex
  exact hentry atomIndex

/-- **THE KEY MATRIX IDENTITY.**  `M N⁻¹ P_E = (P - 1) N⁻¹ D_w`. -/
theorem levelGap_mul_levelScalingInv_mul_levelFlipChart (crux : SixThreeCrux) :
    levelGap crux * levelScalingInv crux * levelFlipChart crux
      = ((chartPointOfDesign crux.design).chart - 1)
        * (levelScalingInv crux * Matrix.diagonal (levelWeight crux)) := by
  have hinv : levelGap crux * (levelGap crux)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (levelGap_det_isUnit crux)
  have hscale : levelScalingInv crux * levelScaling crux = 1 := levelScalingInv_mul_levelScaling crux
  have hgap : levelGap crux
      = (chartPointOfDesign crux.design).chart - Matrix.diagonal (levelWeight crux) := rfl
  have hleft : levelGap crux * levelScalingInv crux
        * (-(levelScaling crux * (levelGap crux)⁻¹ * levelScaling crux))
      = -levelScaling crux := by
    rw [Matrix.mul_neg]
    congr 1
    calc levelGap crux * levelScalingInv crux
          * (levelScaling crux * (levelGap crux)⁻¹ * levelScaling crux)
        = levelGap crux * (levelScalingInv crux * levelScaling crux)
            * ((levelGap crux)⁻¹ * levelScaling crux) := by
          simp only [Matrix.mul_assoc]
      _ = levelGap crux * ((levelGap crux)⁻¹ * levelScaling crux) := by
          rw [hscale, Matrix.mul_one]
      _ = levelGap crux * (levelGap crux)⁻¹ * levelScaling crux := by
          rw [Matrix.mul_assoc]
      _ = levelScaling crux := by rw [hinv, Matrix.one_mul]
  have hright : levelGap crux * levelScalingInv crux * Matrix.diagonal (levelWeight crux)
      = (chartPointOfDesign crux.design).chart
          * (levelScalingInv crux * Matrix.diagonal (levelWeight crux))
        - Matrix.diagonal (levelWeight crux)
          * (levelScalingInv crux * Matrix.diagonal (levelWeight crux)) := by
    rw [hgap, Matrix.sub_mul, Matrix.sub_mul]
    simp only [Matrix.mul_assoc]
  calc levelGap crux * levelScalingInv crux * levelFlipChart crux
      = levelGap crux * levelScalingInv crux
            * (-(levelScaling crux * (levelGap crux)⁻¹ * levelScaling crux))
          + levelGap crux * levelScalingInv crux * Matrix.diagonal (levelWeight crux) := by
        rw [levelFlipChart, levelFlipGap, Matrix.mul_add]
    _ = -levelScaling crux
          + ((chartPointOfDesign crux.design).chart
              * (levelScalingInv crux * Matrix.diagonal (levelWeight crux))
            - Matrix.diagonal (levelWeight crux)
              * (levelScalingInv crux * Matrix.diagonal (levelWeight crux))) := by
        rw [hleft, hright]
    _ = (chartPointOfDesign crux.design).chart
            * (levelScalingInv crux * Matrix.diagonal (levelWeight crux))
          - (levelScaling crux
            + Matrix.diagonal (levelWeight crux)
              * (levelScalingInv crux * Matrix.diagonal (levelWeight crux))) := by
        abel
    _ = (chartPointOfDesign crux.design).chart
            * (levelScalingInv crux * Matrix.diagonal (levelWeight crux))
          - levelScalingInv crux * Matrix.diagonal (levelWeight crux) := by
        rw [← Matrix.mul_assoc (Matrix.diagonal (levelWeight crux)),
          levelScaling_add_diag_mul_levelScalingInv_mul_diag]
    _ = ((chartPointOfDesign crux.design).chart - 1)
          * (levelScalingInv crux * Matrix.diagonal (levelWeight crux)) := by
        rw [Matrix.sub_mul, Matrix.one_mul]

end Vectors

/-! ## 3. The cross assembly of the two vectors vanishes -/

section Cross

variable {crux : SixThreeCrux} {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
  {multiplier : Finset (Fin 6) → ℝ}

/-- The scaled spill is a matrix image of the tight direction. -/
theorem scaledSpill_eq_mulVec (crux : SixThreeCrux)
    (tightDir : Finset (Fin 6) → (Fin 6 → ℝ)) (triple : Finset (Fin 6)) :
    scaledSpill crux tightDir triple
      = (levelScalingInv crux * levelGap crux) *ᵥ tightDir triple := by
  rw [scaledSpill, levelSpill, Matrix.mulVec_mulVec]

/-- A dyad of two frame images is the conjugate of the ambient dyad. -/
theorem vecMulVec_transpose_mulVec (frameLeft frameRight : Matrix (Fin 6) (Fin 3) ℝ)
    (vecLeft vecRight : Fin 6 → ℝ) :
    vecMulVec (frameLeftᵀ *ᵥ vecLeft) (frameRightᵀ *ᵥ vecRight)
      = frameLeftᵀ * vecMulVec vecLeft vecRight * frameRight := by
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.mulVec_transpose]

/-- A dyad against a matrix image on the right. -/
theorem vecMulVec_self_mulVec_right (ambient : Matrix (Fin 6) (Fin 6) ℝ) (vec : Fin 6 → ℝ) :
    vecMulVec vec (ambient *ᵥ vec) = atomMatrix vec * ambientᵀ := by
  rw [atomMatrix, Matrix.vecMulVec_mul, Matrix.vecMul_transpose]

/-- The cross assembly of the two vectors, in matrix form. -/
theorem crossDyadAssembly_eq_frames :
    crossDyadAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
        (rangeTightVec crux tightDir) (dualTightVec crux tightDir)
      = (scaledAtomRows crux.design)ᵀ
        * (chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design))
            multiplier tightDir * (levelGap crux * levelScalingInv crux))
        * scaledAtomRows (levelFlipCrux crux).design := by
  rw [crossDyadAssembly, chartMultiplierAssembly, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun triple _ => ?_
  have htranspose : (levelScalingInv crux * levelGap crux)ᵀ
      = levelGap crux * levelScalingInv crux := by
    rw [Matrix.transpose_mul, levelGap_transpose, levelScalingInv_transpose]
  rw [rangeTightVec, dualTightVec, scaledSpill_eq_mulVec, vecMulVec_transpose_mulVec,
    vecMulVec_self_mulVec_right, htranspose, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_assoc]

/-- **THE CROSS ASSEMBLY VANISHES.**  The tight vectors and the dual tight vectors are
orthogonal in the multiplier pairing, at every count. -/
theorem crossDyadAssembly_eq_zero
    (hcommute : (chartPointOfDesign crux.design).chart
        * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir
      = chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir * (chartPointOfDesign crux.design).chart) :
    crossDyadAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
      (rangeTightVec crux tightDir) (dualTightVec crux tightDir) = 0 := by
  set frame := scaledAtomRows crux.design with hframe
  set frameE := scaledAtomRows (levelFlipCrux crux).design with hframeE
  set assembly := chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design))
    multiplier tightDir with hassembly
  have hkill : frameᵀ * assembly * ((chartPointOfDesign crux.design).chart - 1) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc, ← hcommute, ← Matrix.mul_assoc,
      hframe, transpose_scaledAtomRows_mul_chart, sub_self]
  have hfix : levelFlipChart crux * frameE = frameE := by
    rw [hframeE]
    exact levelFlipChart_mul_scaledAtomRows_levelFlipCrux crux
  rw [crossDyadAssembly_eq_frames, ← hframe, ← hframeE, ← hassembly]
  calc frameᵀ * (assembly * (levelGap crux * levelScalingInv crux)) * frameE
      = frameᵀ * assembly
          * (levelGap crux * levelScalingInv crux * (levelFlipChart crux * frameE)) := by
        rw [hfix]
        simp only [Matrix.mul_assoc]
    _ = frameᵀ * assembly
          * (levelGap crux * levelScalingInv crux * levelFlipChart crux * frameE) := by
        simp only [Matrix.mul_assoc]
    _ = frameᵀ * assembly
          * (((chartPointOfDesign crux.design).chart - 1)
            * (levelScalingInv crux * Matrix.diagonal (levelWeight crux)) * frameE) := by
        rw [levelGap_mul_levelScalingInv_mul_levelFlipChart]
    _ = frameᵀ * assembly * ((chartPointOfDesign crux.design).chart - 1)
          * (levelScalingInv crux * Matrix.diagonal (levelWeight crux) * frameE) := by
        simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hkill, Matrix.zero_mul]

end Cross

/-! ## 4. Both assemblies are units at a count-six crux -/

section Units

variable {crux : SixThreeCrux} {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
  {multiplier : Finset (Fin 6) → ℝ}

/-- A spanning family of positive blocks makes the dyad assembly a unit. -/
theorem dyadAssembly_det_isUnit_of_span
    {vec : Finset (Fin 6) → (Fin 3 → ℝ)}
    (hnonneg : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      0 ≤ multiplier triple)
    (hspan : ∀ normal : Fin 3 → ℝ,
      (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design), 0 < multiplier triple →
        normal ⬝ᵥ vec triple = 0) → normal = 0) :
    IsUnit (dyadAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier vec).det := by
  classical
  set family := chartArgmaxFamily (chartPointOfDesign crux.design) with hfamily
  have hinj : ∀ probe : Fin 3 → ℝ,
      dyadAssembly family multiplier vec *ᵥ probe = 0 → probe = 0 := by
    intro probe hzero
    have hquad : probe ⬝ᵥ (dyadAssembly family multiplier vec *ᵥ probe)
        = ∑ triple ∈ family, multiplier triple * (vec triple ⬝ᵥ probe) ^ 2 :=
      dotProduct_dyadAssembly_mulVec probe
    rw [hzero, dotProduct_zero] at hquad
    have hterms : ∀ triple ∈ family, multiplier triple * (vec triple ⬝ᵥ probe) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun triple hmem =>
        mul_nonneg (hnonneg triple hmem) (sq_nonneg _)).mp hquad.symm
    refine hspan probe fun triple hmem hpos => ?_
    rcases mul_eq_zero.mp (hterms triple hmem) with hmul | hsq
    · exact absurd hmul hpos.ne'
    · rw [dotProduct_comm]
      exact pow_eq_zero_iff two_ne_zero |>.mp hsq
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨probe, hne, hzero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  exact hne (hinj probe hzero)

/-- The primal assembly of a count-six crux is a unit, by the landed spanning law. -/
theorem dyadAssembly_rangeTightVec_det_isUnit
    (hsix : (chartArgmaxFamily (chartPointOfDesign crux.design)).card = 6)
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hannihilator : ∀ direction : Fin 6 → ℝ, (∑ atomIndex : Fin 6, direction atomIndex = 0) →
      (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        ∑ atomIndex : Fin 6, direction atomIndex * tightDir triple atomIndex ^ 2 = 0) →
      direction = 0)
    (hnonneg : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      0 ≤ multiplier triple)
    (hmulSum : ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      multiplier triple = 1)
    (hweightSum : ∑ atomIndex : Fin 6, (chartPointOfDesign crux.design).weight atomIndex = 1)
    (hcommute : (chartPointOfDesign crux.design).chart
        * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir
      = chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir * (chartPointOfDesign crux.design).chart) :
    IsUnit (dyadAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
      (rangeTightVec crux tightDir)).det :=
  dyadAssembly_det_isUnit_of_span hnonneg fun normal hperp =>
    positiveSpanSixThree crux tightDir multiplier htight hassembly hannihilator hnonneg hmulSum
      hweightSum hcommute hsix normal fun triple hmem hpos => hperp triple hmem hpos

/-- The dual assembly of a count-six crux is a unit, by the landed spanning law at the flipped
crux. -/
theorem dyadAssembly_dualTightVec_det_isUnit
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
    (hcommute : (chartPointOfDesign crux.design).chart
        * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir
      = chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir * (chartPointOfDesign crux.design).chart) :
    IsUnit (dyadAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
      (dualTightVec crux tightDir)).det := by
  classical
  obtain ⟨htightE, hassemblyE, hannihilatorE, hnonnegE, hmulSumE, hweightSumE, hcommuteE⟩ :=
    levelFlipCrux_selection crux hcommute htight hassembly hnonneg
  have hsixE : (chartArgmaxFamily (chartPointOfDesign (levelFlipCrux crux).design)).card = 6 := by
    rw [card_chartArgmaxFamily_levelFlipCrux]
    exact hsix
  refine dyadAssembly_det_isUnit_of_span hnonneg fun normal hperp => ?_
  refine positiveSpanSixThree (levelFlipCrux crux) (flipTightDir crux tightDir)
    (flipMultiplier crux tightDir multiplier) htightE hassemblyE hannihilatorE hnonnegE
    hmulSumE hweightSumE hcommuteE hsixE normal ?_
  intro selected hmemE hposE
  rw [chartArgmaxFamily_levelFlipCrux] at hmemE
  obtain ⟨triple, hmem, hsel⟩ := Finset.mem_image.mp hmemE
  subst hsel
  have hpos : 0 < multiplier triple := (flipMultiplier_pos_iff crux htight hmem).mp hposE
  rw [flipTightDir, compl_compl, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
  have hvec : (scaledAtomRows (levelFlipCrux crux).design)ᵀ *ᵥ scaledSpill crux tightDir triple
      = dualTightVec crux tightDir triple := rfl
  rw [hvec, hperp triple hmem hpos, mul_zero]

end Units

/-! ## 5. The identity at a count-six crux, and six positive multipliers -/

section Crux

variable {crux : SixThreeCrux} {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
  {multiplier : Finset (Fin 6) → ℝ}

/-- **THE TWO LEVERAGES ADD TO ONE.**  At a count-six crux the leverage of a block against the
tight assembly and its leverage against the dual assembly add to one. -/
theorem SixThreeCrux.leverage_add_dualLeverage_eq_one
    (hsix : (chartArgmaxFamily (chartPointOfDesign crux.design)).card = 6)
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hannihilator : ∀ direction : Fin 6 → ℝ, (∑ atomIndex : Fin 6, direction atomIndex = 0) →
      (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        ∑ atomIndex : Fin 6, direction atomIndex * tightDir triple atomIndex ^ 2 = 0) →
      direction = 0)
    (hnonneg : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      0 ≤ multiplier triple)
    (hmulSum : ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      multiplier triple = 1)
    (hweightSum : ∑ atomIndex : Fin 6, (chartPointOfDesign crux.design).weight atomIndex = 1)
    (hcommute : (chartPointOfDesign crux.design).chart
        * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir
      = chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir * (chartPointOfDesign crux.design).chart)
    {triple : Finset (Fin 6)}
    (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design)) :
    multiplier triple * (rangeTightVec crux tightDir triple ⬝ᵥ
        ((dyadAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
            (rangeTightVec crux tightDir))⁻¹ *ᵥ rangeTightVec crux tightDir triple))
      + multiplier triple * (dualTightVec crux tightDir triple ⬝ᵥ
        ((dyadAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
            (dualTightVec crux tightDir))⁻¹ *ᵥ dualTightVec crux tightDir triple))
      = 1 :=
  complementary_leverage hsix hnonneg
    (dyadAssembly_rangeTightVec_det_isUnit hsix htight hassembly hannihilator hnonneg hmulSum
      hweightSum hcommute)
    (dyadAssembly_dualTightVec_det_isUnit hsix htight hassembly hnonneg hcommute)
    (crossDyadAssembly_eq_zero hcommute) hmem

/-- **EVERY MULTIPLIER OF A COUNT-SIX CRUX IS POSITIVE.**  A block of multiplier zero has both
leverages zero, against the identity. -/
theorem SixThreeCrux.pos_multiplier_of_card_eq_six
    (hsix : (chartArgmaxFamily (chartPointOfDesign crux.design)).card = 6)
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hannihilator : ∀ direction : Fin 6 → ℝ, (∑ atomIndex : Fin 6, direction atomIndex = 0) →
      (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        ∑ atomIndex : Fin 6, direction atomIndex * tightDir triple atomIndex ^ 2 = 0) →
      direction = 0)
    (hnonneg : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      0 ≤ multiplier triple)
    (hmulSum : ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      multiplier triple = 1)
    (hweightSum : ∑ atomIndex : Fin 6, (chartPointOfDesign crux.design).weight atomIndex = 1)
    (hcommute : (chartPointOfDesign crux.design).chart
        * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir
      = chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir * (chartPointOfDesign crux.design).chart)
    {triple : Finset (Fin 6)}
    (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design)) :
    0 < multiplier triple :=
  pos_mult_of_complementary_leverage hsix hnonneg
    (dyadAssembly_rangeTightVec_det_isUnit hsix htight hassembly hannihilator hnonneg hmulSum
      hweightSum hcommute)
    (dyadAssembly_dualTightVec_det_isUnit hsix htight hassembly hnonneg hcommute)
    (crossDyadAssembly_eq_zero hcommute) hmem

/-- **SIX POSITIVE MULTIPLIERS.**  Every block of the argmax family of a count-six crux carries
a positive multiplier, so the positive support is the whole family. -/
theorem SixThreeCrux.card_filter_pos_multiplier_eq_six
    (hsix : (chartArgmaxFamily (chartPointOfDesign crux.design)).card = 6)
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hannihilator : ∀ direction : Fin 6 → ℝ, (∑ atomIndex : Fin 6, direction atomIndex = 0) →
      (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        ∑ atomIndex : Fin 6, direction atomIndex * tightDir triple atomIndex ^ 2 = 0) →
      direction = 0)
    (hnonneg : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      0 ≤ multiplier triple)
    (hmulSum : ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      multiplier triple = 1)
    (hweightSum : ∑ atomIndex : Fin 6, (chartPointOfDesign crux.design).weight atomIndex = 1)
    (hcommute : (chartPointOfDesign crux.design).chart
        * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir
      = chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir * (chartPointOfDesign crux.design).chart) :
    ((chartArgmaxFamily (chartPointOfDesign crux.design)).filter
      fun triple => 0 < multiplier triple).card = 6 := by
  classical
  have hfilter : (chartArgmaxFamily (chartPointOfDesign crux.design)).filter
      (fun triple => 0 < multiplier triple)
      = chartArgmaxFamily (chartPointOfDesign crux.design) :=
    Finset.filter_true_of_mem fun triple hmem =>
      crux.pos_multiplier_of_card_eq_six hsix htight hassembly hannihilator hnonneg hmulSum
        hweightSum hcommute hmem
  rw [hfilter, hsix]

/-- **THE FLOOR OF SIX**, in the shape of the landed floor of five
(`Gtz.SixThreeCrux.five_le_card_filter_pos_multiplier`), which it strictly strengthens. -/
theorem SixThreeCrux.six_le_card_filter_pos_multiplier
    (hsix : (chartArgmaxFamily (chartPointOfDesign crux.design)).card = 6)
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hannihilator : ∀ direction : Fin 6 → ℝ, (∑ atomIndex : Fin 6, direction atomIndex = 0) →
      (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        ∑ atomIndex : Fin 6, direction atomIndex * tightDir triple atomIndex ^ 2 = 0) →
      direction = 0)
    (hnonneg : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      0 ≤ multiplier triple)
    (hmulSum : ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      multiplier triple = 1)
    (hweightSum : ∑ atomIndex : Fin 6, (chartPointOfDesign crux.design).weight atomIndex = 1)
    (hcommute : (chartPointOfDesign crux.design).chart
        * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir
      = chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir * (chartPointOfDesign crux.design).chart) :
    6 ≤ ((chartArgmaxFamily (chartPointOfDesign crux.design)).filter
      fun triple => 0 < multiplier triple).card :=
  (crux.card_filter_pos_multiplier_eq_six hsix htight hassembly hannihilator hnonneg hmulSum
    hweightSum hcommute).ge

/-- **SIX POSITIVE MULTIPLIERS, FOR THE KERNEL'S OWN SELECTION.**  This is the floor that the
first-order package cannot reach.  The flip supplies it. -/
theorem SixThreeCrux.exists_tightSelection_card_filter_pos_eq_six (crux : SixThreeCrux)
    (hsix : (chartArgmaxFamily (chartPointOfDesign crux.design)).card = 6) :
    ∃ tightDir : Finset (Fin 6) → (Fin 6 → ℝ), ∃ multiplier : Finset (Fin 6) → ℝ,
      (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        IsChartTightDirection (chartPointOfDesign crux.design).chart
          (chartPointOfDesign crux.design).weight
          (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
      ∧ (∀ atomIndex : Fin 6,
        ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
          multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
      ∧ (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design), 0 ≤ multiplier triple)
      ∧ (∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design), multiplier triple = 1)
      ∧ ((chartArgmaxFamily (chartPointOfDesign crux.design)).filter
          fun triple => 0 < multiplier triple).card = 6 := by
  obtain ⟨tightDir, multiplier, htight, hassembly, hannihilator, hnonneg, hmulSum, hweightSum,
    hcommute⟩ := crux.exists_tightSelection_assembly_annihilator
  exact ⟨tightDir, multiplier, htight, hassembly, hnonneg, hmulSum,
    crux.card_filter_pos_multiplier_eq_six hsix htight hassembly hannihilator hnonneg hmulSum
      hweightSum hcommute⟩

end Crux

/-! ## 6. The dual leverage is the leverage of the complement at the flipped crux -/

section Identification

variable {crux : SixThreeCrux} {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
  {multiplier : Finset (Fin 6) → ℝ}

/-- A dyad of two scaled vectors. -/
theorem vecMulVec_smul_smul (scale : ℝ) (rowVec colVec : Fin 3 → ℝ) :
    vecMulVec (scale • rowVec) (scale • colVec) = (scale * scale) • vecMulVec rowVec colVec := by
  ext rowIndex colIndex
  simp only [Matrix.vecMulVec_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- The range vector of the flipped crux at a complement is the dual tight vector, scaled by
the inverse spill norm. -/
theorem rangeTightVec_levelFlipCrux_compl (triple : Finset (Fin 6)) :
    rangeTightVec (levelFlipCrux crux) (flipTightDir crux tightDir) tripleᶜ
      = (spillNorm crux tightDir triple)⁻¹ • dualTightVec crux tightDir triple := by
  rw [rangeTightVec, flipTightDir, compl_compl, Matrix.mulVec_smul, dualTightVec]

/-- The flipped multiplier at a complement. -/
theorem flipMultiplier_compl (triple : Finset (Fin 6)) :
    flipMultiplier crux tightDir multiplier tripleᶜ
      = multiplier triple * spillNorm crux tightDir triple ^ 2 := by
  rw [flipMultiplier, compl_compl]

/-- **THE TWO DYAD ASSEMBLIES AGREE.**  The assembly of the flipped crux, built from the
flipped selection, is the assembly of the dual tight vectors with the primal multipliers. -/
theorem dyadAssembly_levelFlipCrux_eq
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple)) :
    dyadAssembly (chartArgmaxFamily (chartPointOfDesign (levelFlipCrux crux).design))
        (flipMultiplier crux tightDir multiplier)
        (rangeTightVec (levelFlipCrux crux) (flipTightDir crux tightDir))
      = dyadAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          (dualTightVec crux tightDir) := by
  classical
  have hinj : ∀ leftBlock ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      ∀ rightBlock ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        leftBlockᶜ = rightBlockᶜ → leftBlock = rightBlock := by
    intro leftBlock _ rightBlock _ hcompl
    have hstep := congrArg (fun selected : Finset (Fin 6) => selectedᶜ) hcompl
    simpa only [compl_compl] using hstep
  rw [dyadAssembly, dyadAssembly, chartArgmaxFamily_levelFlipCrux, Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun triple hmem => ?_
  have hrho : spillNorm crux tightDir triple ≠ 0 := spillNorm_ne_zero crux htight hmem
  rw [rangeTightVec_levelFlipCrux_compl, flipMultiplier_compl, vecMulVec_smul_smul, smul_smul]
  congr 1
  field_simp

/-- **THE DUAL LEVERAGE IS THE FLIPPED LEVERAGE.**  The leverage of a block against the dual
assembly is the leverage of its complement at the flipped crux, with the flipped multiplier and
the flipped tight direction. -/
theorem dualLeverage_eq_leverage_levelFlipCrux
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    {triple : Finset (Fin 6)}
    (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design)) :
    flipMultiplier crux tightDir multiplier tripleᶜ
        * (rangeTightVec (levelFlipCrux crux) (flipTightDir crux tightDir) tripleᶜ ⬝ᵥ
          ((dyadAssembly (chartArgmaxFamily (chartPointOfDesign (levelFlipCrux crux).design))
              (flipMultiplier crux tightDir multiplier)
              (rangeTightVec (levelFlipCrux crux) (flipTightDir crux tightDir)))⁻¹
            *ᵥ rangeTightVec (levelFlipCrux crux) (flipTightDir crux tightDir) tripleᶜ))
      = multiplier triple * (dualTightVec crux tightDir triple ⬝ᵥ
          ((dyadAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
              (dualTightVec crux tightDir))⁻¹ *ᵥ dualTightVec crux tightDir triple)) := by
  have hrho : spillNorm crux tightDir triple ≠ 0 := spillNorm_ne_zero crux htight hmem
  rw [dyadAssembly_levelFlipCrux_eq htight, rangeTightVec_levelFlipCrux_compl,
    flipMultiplier_compl, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    smul_eq_mul]
  field_simp

/-- **THE TWO LEVERAGES OF A COUNT-SIX CRUX ADD TO ONE**, in the form that names the flipped
crux: the leverage of the block `T` at the crux plus the leverage of the block `Tᶜ` at the
flipped crux. -/
theorem SixThreeCrux.leverage_add_leverage_levelFlipCrux_eq_one
    (hsix : (chartArgmaxFamily (chartPointOfDesign crux.design)).card = 6)
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hannihilator : ∀ direction : Fin 6 → ℝ, (∑ atomIndex : Fin 6, direction atomIndex = 0) →
      (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        ∑ atomIndex : Fin 6, direction atomIndex * tightDir triple atomIndex ^ 2 = 0) →
      direction = 0)
    (hnonneg : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      0 ≤ multiplier triple)
    (hmulSum : ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      multiplier triple = 1)
    (hweightSum : ∑ atomIndex : Fin 6, (chartPointOfDesign crux.design).weight atomIndex = 1)
    (hcommute : (chartPointOfDesign crux.design).chart
        * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir
      = chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir * (chartPointOfDesign crux.design).chart)
    {triple : Finset (Fin 6)}
    (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design)) :
    multiplier triple * (rangeTightVec crux tightDir triple ⬝ᵥ
        ((dyadAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
            (rangeTightVec crux tightDir))⁻¹ *ᵥ rangeTightVec crux tightDir triple))
      + flipMultiplier crux tightDir multiplier tripleᶜ
        * (rangeTightVec (levelFlipCrux crux) (flipTightDir crux tightDir) tripleᶜ ⬝ᵥ
          ((dyadAssembly (chartArgmaxFamily (chartPointOfDesign (levelFlipCrux crux).design))
              (flipMultiplier crux tightDir multiplier)
              (rangeTightVec (levelFlipCrux crux) (flipTightDir crux tightDir)))⁻¹
            *ᵥ rangeTightVec (levelFlipCrux crux) (flipTightDir crux tightDir) tripleᶜ))
      = 1 := by
  rw [dualLeverage_eq_leverage_levelFlipCrux htight hmem]
  exact crux.leverage_add_dualLeverage_eq_one hsix htight hassembly hannihilator hnonneg hmulSum
    hweightSum hcommute hmem

end Identification

end Gtz

