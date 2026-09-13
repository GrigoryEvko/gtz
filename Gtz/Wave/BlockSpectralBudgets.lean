/-
Copyright (c) 2026 Grigory Evko. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Gtz.Wave.GaleInvolution
import Gtz.Wave.TripleComplementReindex
import Gtz.Reduction.ExchangeInvariant
import Gtz.Quantitative.ChartHadamard

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

/-!
# The layer budgets of the twenty triples

`Gtz.det_projectionBlock_compl_sub_smul_one` (`Gtz/Wave/GaleInvolution.lean`) reflects the
shifted determinant of a triple onto the shifted determinant of its complement.  The
docstring of that module reads the reflection on ordered eigenvalues and records one exact
consequence in prose only:

    the twenty middle eigenvalues of a `(6,3)` chart add to exactly `10` .

This file turns that prose into a theorem, and it adds the two shift budgets of the same
family that no module states.

## 1.  The three spectral readings of a triple block

`Gtz.hermitianLeast`, `Gtz.hermitianLargest` and `Gtz.hermitianMiddle` read a `3 x 3`
Hermitian form.  The first two are the extreme values of Mathlib's unordered eigenvalue
family, and the third is the trace minus the two.  At a `3 x 3` form that third value IS an
eigenvalue (`Gtz.exists_eigenvalue_eq_hermitianMiddle`), so the name is honest and no sorted
eigenvalue family is necessary.

The campaign already owns `Gtz.leastEigenvalue` (`Gtz/Reduction/ExchangeInvariant.lean`),
which reads the SUBSET SUM of a design and not the projection block.  The two objects are
different and the names here stay clear of it.

## 2.  The mirror on the spectrum

`Gtz.exists_eigenvalue_iff_det_eq_zero` turns the landed characteristic dictionary
`Gtz.prod_level_sub_eigenvalues` into a membership test.  The landed complementary
determinant law then gives the spectral mirror in the form the budget needs:

    `level` is an eigenvalue of `P[Cᶜ]`  exactly when  `1 - level` is an eigenvalue of `P[C]`.

That is `Gtz.exists_eigenvalue_compl_iff`, and it carries NO bound on the level.  The landed
Loewner twin `Gtz.posSemidef_projectionBlock_compl_iff` asks `0 < level` and `level < 1`, so
it cannot reach an eigenvalue that sits at an endpoint.  The determinant form is the one this
file spends.

## 3.  The middle layer budget

`Gtz.hermitianMiddle_add_hermitianMiddle_compl` is the per-pair law, and
`Gtz.sum_middleLayer_eq_ten` totals it over the twenty triples through the landed reindex
`Gtz.sum_compl_powersetCard_three_six`.

CAVEAT, and the reason this budget is a tool and not a lever.  The value `10` is design blind.
It holds at the equal-share profile, where every block of the trine carries the middle
eigenvalue `1/2`, and it holds at every other chart.  No averaging argument over the twenty
triples separates one frame from another with it.  The outer two layers are free.  The
companion sum `Σ_C λ_min(P[C]) ≥ 10/3` is FALSE: two hundred thousand random projections put
that minimum at `1.00437`, three times below the target, and the `Gtz/Wave/GaleInvolution.lean`
docstring records the measurement.  Only the middle layer is pinned.

## 4.  The two shift budgets

`Gtz.sum_trace_projectionBlock_eq_thirty` is the first moment: every label lies in ten of the
twenty triples, so the traces add to `30`.  Centred at the half level that reads
`Gtz.sum_trace_halfShift_eq_zero`.

`Gtz.sum_det_shiftedChartMinors_half` is the third moment at the same level: the twenty
determinants of `P[C] - (1/2) 1` add to exactly ZERO at every `(6,3)` design.  It is the value
of the landed general law `Gtz.sum_det_shiftedChartMinors_eq` at the self-reflecting shift, and
that shift is the fixed point of `level ↦ 1 - level`.  The two together are the vanishing of the
campaign's mirror-odd aggregate, which is the source of the offset law `Σ φ = -2 Σ τ`.

## 5.  What is NOT here, and where it is

The uniform total `Σ_C det(P[C] - (1/6) 1) = -7/27` is LANDED, twice, and this file does not
repeat it.  The general-weight form is `Gtz.sum_det_shiftedChartMinors_eq`
(`Gtz/Quantitative/ChartHadamard.lean`) and the value at one sixth is
`Gtz.sum_det_shiftedChartMinors_sixThree`.  The atom-side twin is
`Gtz.atomTripleDet_familySum_uniform` with `Gtz.atomTripleDet_familySum_uniform_sixth`
(`Gtz/Wave/SpectralSupplyCell.lean`).

The triangle-product budget `Σ_C τ_C = (1/6) Σ_c s_c (1 - s_c)(1 - 2 s_c)` is LANDED in its
ordered-trace form as `Gtz.trace_hollowPart_projection_eq_sum_leverageCubic`
(`Gtz/Wave/HollowCubeTrace.lean`), where `Gtz.leverageCubic t = t (t - 1)(2 t - 1)` is the same
cubic, and the ordered sum is `Gtz.trace_hollowPart_cube_eq_orderedSum`.  Only the factor of six
between the ordered sum and the unordered triple family is absent, and it is a counting
statement about six permutations, not a spectral one.
-/

namespace Gtz

open Matrix Finset

/-! ## 0.  The projection block of a selected triple -/

section SelectedBlock

/-- **THE BLOCK OF A SELECTED TRIPLE.**  The `3 x 3` principal block of the projection form
of a `(6,3)` design, read through the order embedding of the selected labels.  This is the
indexing the landed complementary block law uses. -/
noncomputable def selectedProjectionBlock (design : WeightedDesign 6 3)
    {selected : Finset (Fin 6)} (hcard : selected.card = 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  (projectionOfDesign design).submatrix (selected.orderEmbOfFin hcard)
    (selected.orderEmbOfFin hcard)

/-- The block of a selected triple is symmetric, because the projection form is. -/
theorem isSymm_selectedProjectionBlock (design : WeightedDesign 6 3)
    {selected : Finset (Fin 6)} (hcard : selected.card = 3) :
    (selectedProjectionBlock design hcard).IsSymm := by
  ext rowIndex colIndex
  rw [Matrix.transpose_apply, selectedProjectionBlock, Matrix.submatrix_apply,
    Matrix.submatrix_apply]
  exact congrFun (congrFun (isSymm_projectionOfDesign design) _) _

/-- The block of a selected triple is Hermitian.  Over the reals Hermitian and symmetric
agree. -/
theorem isHermitian_selectedProjectionBlock (design : WeightedDesign 6 3)
    {selected : Finset (Fin 6)} (hcard : selected.card = 3) :
    (selectedProjectionBlock design hcard).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_selectedProjectionBlock design hcard)

/-- The trace of a selected block is the leverage total over the selected labels. -/
theorem trace_selectedProjectionBlock (design : WeightedDesign 6 3)
    {selected : Finset (Fin 6)} (hcard : selected.card = 3) :
    (selectedProjectionBlock design hcard).trace
      = ∑ label ∈ selected, projectionOfDesign design label label := by
  have hinj : Set.InjOn (selected.orderEmbOfFin hcard)
      ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)) :=
    (selected.orderEmbOfFin hcard).injective.injOn
  have himage := image_orderEmbOfFin_eq (rank := 3) hcard
  calc (selectedProjectionBlock design hcard).trace
      = ∑ index : Fin 3, projectionOfDesign design (selected.orderEmbOfFin hcard index)
          (selected.orderEmbOfFin hcard index) := by
        simp [Matrix.trace, Matrix.diag, selectedProjectionBlock]
    _ = ∑ label ∈ Finset.image (selected.orderEmbOfFin hcard) Finset.univ,
          projectionOfDesign design label label :=
        (Finset.sum_image (f := fun label => projectionOfDesign design label label) hinj).symm
    _ = ∑ label ∈ selected, projectionOfDesign design label label := by rw [himage]

/-- A selected block and its complementary block have traces that add to the rank. -/
theorem trace_selectedProjectionBlock_add_compl (design : WeightedDesign 6 3)
    {selected : Finset (Fin 6)} (hcard : selected.card = 3) :
    (selectedProjectionBlock design hcard).trace
        + (selectedProjectionBlock design (card_compl_three hcard)).trace = 3 := by
  rw [trace_selectedProjectionBlock, trace_selectedProjectionBlock,
    sum_add_sum_compl_eq (indexType := Fin 6) (targetType := ℝ) selected
      (fun label => projectionOfDesign design label label)]
  have htrace := trace_projectionOfDesign design
  rw [Matrix.trace] at htrace
  simpa using htrace

end SelectedBlock

/-! ## 1.  The three spectral readings of a `3 x 3` Hermitian form -/

section SpectralReadings

variable {form : Matrix (Fin 3) (Fin 3) ℝ}

/-- **THE LEAST READING** of a `3 x 3` Hermitian form: the smallest value of Mathlib's
unordered eigenvalue family. -/
noncomputable def hermitianLeast (hHermitian : form.IsHermitian) : ℝ :=
  Finset.univ.inf' ⟨0, Finset.mem_univ 0⟩ hHermitian.eigenvalues

/-- **THE LARGEST READING** of a `3 x 3` Hermitian form. -/
noncomputable def hermitianLargest (hHermitian : form.IsHermitian) : ℝ :=
  Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ hHermitian.eigenvalues

/-- **THE MIDDLE READING** of a `3 x 3` Hermitian form: the trace minus the two extremes.
`Gtz.exists_eigenvalue_eq_hermitianMiddle` shows this value is an eigenvalue, so the name is
honest. -/
noncomputable def hermitianMiddle (hHermitian : form.IsHermitian) : ℝ :=
  form.trace - hermitianLeast hHermitian - hermitianLargest hHermitian

/-- The three readings add to the trace, by definition. -/
theorem hermitianLeast_add_hermitianMiddle_add_hermitianLargest
    (hHermitian : form.IsHermitian) :
    hermitianLeast hHermitian + hermitianMiddle hHermitian + hermitianLargest hHermitian
      = form.trace := by
  simp only [hermitianMiddle]; ring

/-- The least reading is attained by some index. -/
theorem exists_eigenvalue_eq_hermitianLeast (hHermitian : form.IsHermitian) :
    ∃ index, hHermitian.eigenvalues index = hermitianLeast hHermitian := by
  obtain ⟨index, _, hvalue⟩ :=
    Finset.exists_mem_eq_inf' (⟨0, Finset.mem_univ 0⟩ : (Finset.univ : Finset (Fin 3)).Nonempty)
      hHermitian.eigenvalues
  exact ⟨index, hvalue.symm⟩

/-- The largest reading is attained by some index. -/
theorem exists_eigenvalue_eq_hermitianLargest (hHermitian : form.IsHermitian) :
    ∃ index, hHermitian.eigenvalues index = hermitianLargest hHermitian := by
  obtain ⟨index, _, hvalue⟩ :=
    Finset.exists_mem_eq_sup' (⟨0, Finset.mem_univ 0⟩ : (Finset.univ : Finset (Fin 3)).Nonempty)
      hHermitian.eigenvalues
  exact ⟨index, hvalue.symm⟩

/-- Every eigenvalue sits at or above the least reading. -/
theorem hermitianLeast_le (hHermitian : form.IsHermitian) (index : Fin 3) :
    hermitianLeast hHermitian ≤ hHermitian.eigenvalues index :=
  Finset.inf'_le _ (Finset.mem_univ index)

/-- Every eigenvalue sits at or below the largest reading. -/
theorem le_hermitianLargest (hHermitian : form.IsHermitian) (index : Fin 3) :
    hHermitian.eigenvalues index ≤ hermitianLargest hHermitian :=
  Finset.le_sup' _ (Finset.mem_univ index)

/-- **THE MIDDLE READING IS AN EIGENVALUE.**  At a `3 x 3` Hermitian form the trace minus the
least and the largest reading is itself a member of the eigenvalue family.  So the name
`Gtz.hermitianMiddle` is honest and this file needs no sorted eigenvalue family. -/
theorem exists_eigenvalue_eq_hermitianMiddle (hHermitian : form.IsHermitian) :
    ∃ index, hHermitian.eigenvalues index = hermitianMiddle hHermitian := by
  obtain ⟨lowIndex, hlow⟩ := exists_eigenvalue_eq_hermitianLeast hHermitian
  obtain ⟨highIndex, hhigh⟩ := exists_eigenvalue_eq_hermitianLargest hHermitian
  have htraceSum : form.trace = ∑ index, hHermitian.eigenvalues index := by
    simpa using hHermitian.trace_eq_sum_eigenvalues
  by_cases hsame : lowIndex = highIndex
  · have hextremes : hermitianLeast hHermitian = hermitianLargest hHermitian := by
      rw [← hlow, ← hhigh, hsame]
    have hflat : ∀ index, hHermitian.eigenvalues index = hermitianLeast hHermitian := by
      intro index
      refine le_antisymm ?_ (hermitianLeast_le hHermitian index)
      have hbound := le_hermitianLargest hHermitian index
      linarith
    refine ⟨lowIndex, ?_⟩
    have hflatSum : form.trace = 3 * hermitianLeast hHermitian := by
      rw [htraceSum, Finset.sum_congr rfl fun index _ => hflat index, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin]
      ring
    rw [hlow]
    simp only [hermitianMiddle]
    rw [hflatSum, ← hextremes]
    ring
  · have hmemHigh : highIndex ∈ (Finset.univ : Finset (Fin 3)).erase lowIndex :=
      Finset.mem_erase.mpr ⟨fun hclash => hsame hclash.symm, Finset.mem_univ _⟩
    have hcardOne :
        (((Finset.univ : Finset (Fin 3)).erase lowIndex).erase highIndex).card = 1 := by
      rw [Finset.card_erase_of_mem hmemHigh,
        Finset.card_erase_of_mem (Finset.mem_univ lowIndex), Finset.card_univ,
        Fintype.card_fin]
    obtain ⟨thirdIndex, hsingleton⟩ := Finset.card_eq_one.mp hcardOne
    refine ⟨thirdIndex, ?_⟩
    have hsplitLow := Finset.add_sum_erase (Finset.univ : Finset (Fin 3))
      hHermitian.eigenvalues (Finset.mem_univ lowIndex)
    have hsplitHigh := Finset.add_sum_erase ((Finset.univ : Finset (Fin 3)).erase lowIndex)
      hHermitian.eigenvalues hmemHigh
    rw [hsingleton, Finset.sum_singleton] at hsplitHigh
    simp only [hermitianMiddle, ← hlow, ← hhigh]
    rw [htraceSum, ← hsplitLow, ← hsplitHigh]
    ring

end SpectralReadings

/-! ## 2.  The membership test and the spectral mirror -/

section SpectralMirror

/-- **THE MEMBERSHIP TEST.**  A real number is an eigenvalue of a `3 x 3` Hermitian form
exactly when the shifted determinant vanishes.  The landed characteristic dictionary
`Gtz.prod_level_sub_eigenvalues` factors the shifted determinant over the eigenvalues, and a
real product vanishes exactly when one factor does. -/
theorem exists_eigenvalue_iff_det_eq_zero {form : Matrix (Fin 3) (Fin 3) ℝ}
    (hHermitian : form.IsHermitian) (level : ℝ) :
    (∃ index, hHermitian.eigenvalues index = level)
      ↔ (level • (1 : Matrix (Fin 3) (Fin 3) ℝ) - form).det = 0 := by
  rw [← prod_level_sub_eigenvalues hHermitian level, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨index, hindex⟩
    exact ⟨index, Finset.mem_univ index, by rw [hindex]; ring⟩
  · rintro ⟨index, _, hzero⟩
    exact ⟨index, (sub_eq_zero.mp hzero).symm⟩

/-- **THE SPECTRAL MIRROR.**  At a `(6,3)` design a level is an eigenvalue of the complementary
block exactly when the reflected level is an eigenvalue of the block.  The statement carries no
bound on the level, so it reaches the endpoints `0` and `1` that the Loewner twin
`Gtz.posSemidef_projectionBlock_compl_iff` cannot. -/
theorem exists_eigenvalue_compl_iff (design : WeightedDesign 6 3) {selected : Finset (Fin 6)}
    (hcard : selected.card = 3) (level : ℝ) :
    (∃ index,
        (isHermitian_selectedProjectionBlock design (card_compl_three hcard)).eigenvalues index
          = level)
      ↔ (∃ index,
        (isHermitian_selectedProjectionBlock design hcard).eigenvalues index = 1 - level) := by
  rw [exists_eigenvalue_iff_det_eq_zero, exists_eigenvalue_iff_det_eq_zero]
  have hlaw := det_projectionBlock_compl_sub_smul_one design hcard (1 - level)
  have hlevel : (1 : ℝ) - (1 - level) = level := by ring
  rw [hlevel] at hlaw
  have hneg : selectedProjectionBlock design hcard
        - (1 - level) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
      = -((1 - level) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
        - selectedProjectionBlock design hcard) := by
    abel
  have hmirror : (level • (1 : Matrix (Fin 3) (Fin 3) ℝ)
        - selectedProjectionBlock design (card_compl_three hcard)).det
      = -((1 - level) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
        - selectedProjectionBlock design hcard).det := by
    rw [selectedProjectionBlock, selectedProjectionBlock, hlaw]
    rw [show (projectionOfDesign design).submatrix (selected.orderEmbOfFin hcard)
          (selected.orderEmbOfFin hcard) - (1 - level) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
        = -((1 - level) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
          - (projectionOfDesign design).submatrix (selected.orderEmbOfFin hcard)
            (selected.orderEmbOfFin hcard)) from by abel,
      Matrix.det_neg, Fintype.card_fin]
    ring
  rw [hmirror, neg_eq_zero]

end SpectralMirror

/-! ## 3.  The middle layer budget -/

section MiddleLayerBudget

/-- **THE EXTREME READINGS REFLECT.**  The least reading of the complementary block is one
minus the largest reading of the block. -/
theorem hermitianLeast_compl (design : WeightedDesign 6 3) {selected : Finset (Fin 6)}
    (hcard : selected.card = 3) :
    hermitianLeast (isHermitian_selectedProjectionBlock design (card_compl_three hcard))
      = 1 - hermitianLargest (isHermitian_selectedProjectionBlock design hcard) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨index, hindex⟩ :=
      exists_eigenvalue_eq_hermitianLargest (isHermitian_selectedProjectionBlock design hcard)
    obtain ⟨mirrorIndex, hmirror⟩ :=
      (exists_eigenvalue_compl_iff design hcard
        (1 - hermitianLargest (isHermitian_selectedProjectionBlock design hcard))).mpr
        ⟨index, by rw [hindex]; ring⟩
    calc hermitianLeast
          (isHermitian_selectedProjectionBlock design (card_compl_three hcard))
        ≤ (isHermitian_selectedProjectionBlock design
            (card_compl_three hcard)).eigenvalues mirrorIndex := hermitianLeast_le _ _
      _ = 1 - hermitianLargest (isHermitian_selectedProjectionBlock design hcard) := hmirror
  · obtain ⟨index, hindex⟩ :=
      exists_eigenvalue_eq_hermitianLeast
        (isHermitian_selectedProjectionBlock design (card_compl_three hcard))
    obtain ⟨mirrorIndex, hmirror⟩ :=
      (exists_eigenvalue_compl_iff design hcard _).mp ⟨index, hindex⟩
    have hle : (isHermitian_selectedProjectionBlock design hcard).eigenvalues mirrorIndex
        ≤ hermitianLargest (isHermitian_selectedProjectionBlock design hcard) :=
      le_hermitianLargest _ _
    rw [hmirror] at hle
    linarith

/-- **THE EXTREME READINGS REFLECT, SECOND HALF.**  The largest reading of the complementary
block is one minus the least reading of the block. -/
theorem hermitianLargest_compl (design : WeightedDesign 6 3) {selected : Finset (Fin 6)}
    (hcard : selected.card = 3) :
    hermitianLargest (isHermitian_selectedProjectionBlock design (card_compl_three hcard))
      = 1 - hermitianLeast (isHermitian_selectedProjectionBlock design hcard) := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun index _ => ?_
    obtain ⟨mirrorIndex, hmirror⟩ :=
      (exists_eigenvalue_compl_iff design hcard _).mp ⟨index, rfl⟩
    have hle : hermitianLeast (isHermitian_selectedProjectionBlock design hcard)
        ≤ (isHermitian_selectedProjectionBlock design hcard).eigenvalues mirrorIndex :=
      hermitianLeast_le _ _
    rw [hmirror] at hle
    linarith
  · obtain ⟨index, hindex⟩ :=
      exists_eigenvalue_eq_hermitianLeast (isHermitian_selectedProjectionBlock design hcard)
    obtain ⟨mirrorIndex, hmirror⟩ :=
      (exists_eigenvalue_compl_iff design hcard
        (1 - hermitianLeast (isHermitian_selectedProjectionBlock design hcard))).mpr
        ⟨index, by rw [hindex]; ring⟩
    calc 1 - hermitianLeast (isHermitian_selectedProjectionBlock design hcard)
        = (isHermitian_selectedProjectionBlock design
            (card_compl_three hcard)).eigenvalues mirrorIndex := hmirror.symm
      _ ≤ hermitianLargest
            (isHermitian_selectedProjectionBlock design (card_compl_three hcard)) :=
          le_hermitianLargest _ _

/-- **THE PER-PAIR MIDDLE LAW.**  At every `(6,3)` design the middle reading of a triple and
the middle reading of its complementary triple add to exactly one. -/
theorem hermitianMiddle_add_hermitianMiddle_compl (design : WeightedDesign 6 3)
    {selected : Finset (Fin 6)} (hcard : selected.card = 3) :
    hermitianMiddle (isHermitian_selectedProjectionBlock design hcard)
        + hermitianMiddle
            (isHermitian_selectedProjectionBlock design (card_compl_three hcard)) = 1 := by
  simp only [hermitianMiddle]
  rw [hermitianLeast_compl design hcard, hermitianLargest_compl design hcard]
  have htrace := trace_selectedProjectionBlock_add_compl design hcard
  linarith

/-- **THE MIDDLE LAYER OF A LABEL SET.**  The middle reading of the projection block when the
label set is a triple, and zero otherwise.  The total form lets the budget run over
`Finset.powersetCard` without carrying a cardinality proof in the summand. -/
noncomputable def middleLayer (design : WeightedDesign 6 3) (selected : Finset (Fin 6)) : ℝ :=
  if hcard : selected.card = 3 then
    hermitianMiddle (isHermitian_selectedProjectionBlock design hcard)
  else 0

/-- At a triple the middle layer is the middle reading of the block. -/
theorem middleLayer_of_card (design : WeightedDesign 6 3) {selected : Finset (Fin 6)}
    (hcard : selected.card = 3) :
    middleLayer design selected
      = hermitianMiddle (isHermitian_selectedProjectionBlock design hcard) := by
  rw [middleLayer]
  split
  · rfl
  · next hno => exact absurd hcard hno

/-- The per-pair law in the total form. -/
theorem middleLayer_add_middleLayer_compl (design : WeightedDesign 6 3)
    {selected : Finset (Fin 6)} (hcard : selected.card = 3) :
    middleLayer design selected + middleLayer design selectedᶜ = 1 := by
  rw [middleLayer_of_card design hcard,
    middleLayer_of_card design (card_compl_three hcard)]
  exact hermitianMiddle_add_hermitianMiddle_compl design hcard

/-- **THE MIDDLE LAYER BUDGET.**  At EVERY `(6,3)` weighted design the twenty middle
eigenvalues of the twenty triple blocks add to exactly `10`.

The proof pairs each triple with its complement.  Complementation is a fixed-point-free
involution on the twenty triples, the two middle readings of a pair add to one by
`Gtz.hermitianMiddle_add_hermitianMiddle_compl`, and there are ten pairs.

The value is DESIGN BLIND, so the budget is a tool and not a lever.  The companion statement
for the least layer, `Σ_C λ_min(P[C]) ≥ 10/3`, is false: the measured minimum is `1.00437`. -/
theorem sum_middleLayer_eq_ten (design : WeightedDesign 6 3) :
    ∑ selected ∈ (Finset.univ : Finset (Fin 6)).powersetCard 3, middleLayer design selected
      = 10 := by
  have hcongr : ∀ selected ∈ (Finset.univ : Finset (Fin 6)).powersetCard 3,
      middleLayer design selected + middleLayer design selectedᶜ = 1 := fun selected hmem =>
    middleLayer_add_middleLayer_compl design (Finset.mem_powersetCard_univ.mp hmem)
  have hpair : ∑ selected ∈ (Finset.univ : Finset (Fin 6)).powersetCard 3,
      (middleLayer design selected + middleLayer design selectedᶜ) = 20 := by
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    norm_num [Nat.choose]
  rw [Finset.sum_add_distrib,
    sum_compl_powersetCard_three_six (fun selected => middleLayer design selected)] at hpair
  linarith

end MiddleLayerBudget

/-! ## 4.  The two shift budgets -/

section ShiftBudgets

/-- **THE FIRST MOMENT.**  The traces of the twenty triple blocks add to thirty: every label
lies in ten of the twenty triples, and the leverages add to the rank. -/
theorem sum_trace_projectionBlock_eq_thirty (design : WeightedDesign 6 3) :
    ∑ selected ∈ (Finset.univ : Finset (Fin 6)).powersetCard 3,
        ∑ label ∈ selected, projectionOfDesign design label label = 30 := by
  have hcount := sum_powersetCard_sum_mem_eq_choose_mul_sum (size := 6) 3 (by norm_num)
    (fun label => projectionOfDesign design label label)
  have htrace := trace_projectionOfDesign design
  rw [Matrix.trace] at htrace
  have hsum : ∑ label, projectionOfDesign design label label = 3 := by simpa using htrace
  rw [hcount, hsum]
  norm_num [Nat.choose]

/-- **THE CENTRED FIRST MOMENT.**  The twenty traces centred at the half level cancel.  The
half level is the fixed point of the reflection `level ↦ 1 - level` that the complementary
block law carries. -/
theorem sum_trace_halfShift_eq_zero (design : WeightedDesign 6 3) :
    ∑ selected ∈ (Finset.univ : Finset (Fin 6)).powersetCard 3,
        ((∑ label ∈ selected, projectionOfDesign design label label) - 3 / 2) = 0 := by
  rw [Finset.sum_sub_distrib, sum_trace_projectionBlock_eq_thirty design, Finset.sum_const,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  norm_num [Nat.choose]

/-- **THE THIRD MOMENT AT THE HALF LEVEL.**  The twenty determinants of `P[C] - (1/2) 1` add
to exactly ZERO, at every `(6,3)` design.

This is the value of the landed general law `Gtz.sum_det_shiftedChartMinors_eq` at the shift
that the complementary block law fixes.  The uniform-weight shift `1/6` gives `-7/27`
(`Gtz.sum_det_shiftedChartMinors_sixThree`), so the vanishing is a property of the half level
alone and not of the family. -/
theorem sum_det_shiftedChartMinors_half (design : WeightedDesign 6 3) :
    ∑ selected ∈ (Finset.univ : Finset (Fin 6)).powersetCard 3,
        ((projectionOfDesign design - ((2 : ℝ)⁻¹) • 1).submatrix
            (Subtype.val : { c // c ∈ selected } → Fin 6)
            (Subtype.val : { c // c ∈ selected } → Fin 6)).det = 0 := by
  rw [sum_det_shiftedChartMinors_eq design ((2 : ℝ)⁻¹)]
  norm_num [Finset.sum_range_succ]

end ShiftBudgets

end Gtz
