/-
# The pole leverage cover: a field-blind reduction of the cell `(6,3)`

This module states the cell `(6,3)` in the leverage form of the lead (ledger section XVI.65,
script `scratchpad/fakecrux/fresh/leverage_form.jl`).  It proves that the two statements are
equivalent (`Gtz.gtzWeighted_six_three_iff_poleLeverageCover`).  It does not prove
`Gtz.GtzWeighted 6 3`.

## The data at a pole

Let `P` be the chart, `t` the weights and `K = P - diag t` the gap.  Let `x` be a pole with
`0 < s = P_xx < 1`, and let `Q = P - P e_x e_xᵀ P / s` be the deflated chart
(`Gtz.deflatedChartMatrix`, prior art).  The module uses these objects:
* The pole direction `h = P e_x / √(s (1 - s))` (`Gtz.poleDirection`)
* The dead-pole block `N = Q + h hᵀ - diag t` (`Gtz.deadPoleGap`)
* The leverage `λ_S = h_Sᵀ N_SS⁻¹ h_S` of a selection `S` (`Gtz.poleLeverage`)
* A leverage bound of `h` on `S`: a number `a` with `0 ≤ z ⬝ N z` and `(h ⬝ z)^2 ≤ a (z ⬝ N z)`
  at each probe `z` on `S` (`Gtz.LeverageBound`).

The identity `N = K + s h hᵀ` is true at all entries (`Gtz.deadPoleGap_eq`).  At a positive
definite block `N_SS`, a number `a ≥ 0` is a leverage bound if and only if `λ_S ≤ a`
(`Gtz.leverageBound_iff_selectionLeverage_le`).  The proof is Cauchy-Schwarz in the inner product
of `N_SS`.

## The results

* The two criteria.  Let `N_CC` be positive definite.  Then a triple `C` dominates if and only if
  `s λ_C ≤ 1` (`Gtz.chartDominates_iff_mul_poleLeverage_le_one`).  Let `N_uv` be positive definite
  and let `u`, `v` be different from `x`.  Then `{x, u, v}` dominates if and only if `t_x ≤ s` and
  `s (1 - t_x) λ_uv ≤ s - t_x` (`Gtz.chartDominates_insert_iff_poleLeverage`).  The bound forms
  have no hypothesis on the blocks (`Gtz.chartDominates_iff_leverageBound`,
  `Gtz.chartDominates_insert_iff_leverageBound`).
* The leverage inequality.  If `t_x λ_C + (1 - t_x) λ_uv ≤ 1`, then `C` or `{x, u, v}` dominates
  (`Gtz.chartDominates_or_of_poleLeverage`, `Gtz.hasDominatingSubset_of_poleLeverage`).
* The reduction `Gtz.gtzWeighted_six_three_of_poleLeverageCover`.  A design with no pole
  `0 < P_xx < 1` has three labels with `P_xx = 1`, and these labels dominate
  (`Gtz.exists_chartDominates_of_no_interior_pole`).
* The converse at one pole, with the pole family `Gtz.poleFamilyPoint`.  The family keeps `Q`, `h`
  and the weights, and it changes the pole entry to `s'`.  If the cover is false at a pole, then no
  triple dominates a member of the family
  (`Gtz.exists_design_not_hasDominatingSubset_of_not_poleLeverageCoverAt`).
* The equivalence `Gtz.gtzWeighted_six_three_iff_poleLeverageCover`.

## A deviation from the brief: the cover uses leverage bounds

The brief states the cover with the leverages of positive definite blocks.  That form is
`Gtz.PoleLeverageCoverDefinite`.  The converse needs a different form.  At a block `N_SS` that is
positive semidefinite and singular, a triple can dominate, and the leverage `λ_S` has no
definition.  Because of this, the cover `Gtz.PoleLeverageCover` uses leverage bounds and not
leverages.  The minimum leverage bound `Gtz.leastLeverageBound` is the leverage at a positive
definite block (`Gtz.leastLeverageBound_eq_selectionLeverage`).  The positive definite form gives
the bound form (`Gtz.poleLeverageCover_of_definite`).

OPEN: the converse of this last implication.  It is not in this module.

The cover also has the disjunct `a ≤ 1`: a triple with no pole that dominates at each level `s'`.
The converse needs this disjunct.

## Prior art

* The Schur step at a pole: `Gtz.chartDominates_insert_of_deflate` (the weight at the pole is
  zero), `Gtz.dominates_insert_iff_loewnerSlack` and `Gtz.orthCell_chartDominates_of_schur` (other
  forms of the same step).  `Gtz.chartDominates_insert_iff_leverageBound` is the Schur complement
  of the entry `K_xx = s - t_x`, in the form of a discriminant.
* The chart layer: `Gtz.ChartPoint`, `Gtz.deflatedChartMatrix` and its lemmas,
  `Gtz.dotProduct_mulVec_add_spike`, `Gtz.selectionInjection`, `Gtz.dominates_iff_chartDominates`,
  `Gtz.chartGtz_iff_gtzWeighted`, `Gtz.chartPointHasDesign`.
* The statements come from the leverage form of the lead (ledger section XVI.65).  It is the same
  inequality as the form `F` of the agent PF1 (section XVI.62), in other variables.  The agent EC1
  has the affine fact of the family and the cone criterion in the unwired file
  `scratchpad/fakecrux/lean_unwired/PoleFamilyCone.lean`.  This module does not use that file.

## What this module adds

The definitions of the pole data and of leverage bounds, the two criteria in the leverage form, the
leverage inequality, the pole family as a chart point, the transport of the leverage bounds along
the family, the minimum leverage bound, the one-dimensional step
(`Gtz.leverageCover_of_forall_level`), and the equivalence.

## The field and the weights

FIELD.  This module is a field-blind REDUCTION.  Each step is also true for a Hermitian chart over
the complex numbers (by hand, the module proves the real statements only).  No step uses a fact
that is true over the reals and false over the complex numbers.  All of the real input of the cell
is in `Gtz.PoleLeverageCover`.

WEIGHTS.  General weights.  The hypotheses are `0 < P_xx < 1` at the pole, and `0 < t_x < 1` in the
converse.

## The open statements

This module is not a step on the open statements of the chain, `Gtz.WeightedCaseOneStrict` and
`Gtz.WeightedSomeDeterminantNonneg`.  `Gtz.PoleLeverageCover` is equivalent to
`Gtz.GtzWeighted 6 3`.  It is as hard as the cell.

The module is not wired into `Gtz.lean`.  It makes no change to a declaration of the tree.
-/
import Mathlib
import Gtz.Reduction.ChartPointFactorisation
import Gtz.Reduction.ConnectednessRoute

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

/-! ## 1. Leverage bounds and the leverage on a selection -/

section Leverage

variable {ambient : ℕ}

/-- **A leverage bound.**  Let `form` be a matrix, `direction` a vector and `selected` a selection
of labels.  The number `bound` is a leverage bound of `direction` on `selected` if each probe with
its support in `selected` obeys these two conditions:
* The form at the probe is nonnegative
* `(direction ⬝ probe)^2 ≤ bound * (probe ⬝ form probe)`.

At a positive definite block `N_SS`, the minimum leverage bound is the leverage `h_Sᵀ N_SS⁻¹ h_S`
(`Gtz.leverageBound_iff_selectionLeverage_le`, `Gtz.leastLeverageBound_eq_selectionLeverage`). -/
def LeverageBound (form : Matrix (Fin ambient) (Fin ambient) ℝ) (direction : Fin ambient → ℝ)
    (selected : Finset (Fin ambient)) (bound : ℝ) : Prop :=
  ∀ probe : Fin ambient → ℝ, (∀ atomIndex, atomIndex ∉ selected → probe atomIndex = 0) →
    0 ≤ probe ⬝ᵥ (form *ᵥ probe) ∧
      (direction ⬝ᵥ probe) ^ 2 ≤ bound * (probe ⬝ᵥ (form *ᵥ probe))

/-- A larger number is also a leverage bound. -/
theorem LeverageBound.mono {form : Matrix (Fin ambient) (Fin ambient) ℝ}
    {direction : Fin ambient → ℝ} {selected : Finset (Fin ambient)} {bound largerBound : ℝ}
    (hbound : LeverageBound form direction selected bound) (hle : bound ≤ largerBound) :
    LeverageBound form direction selected largerBound := by
  intro probe hsupport
  obtain ⟨hnonneg, hlev⟩ := hbound probe hsupport
  exact ⟨hnonneg, hlev.trans (mul_le_mul_of_nonneg_right hle hnonneg)⟩

/-- The block `N_SS` of a form on a selection.  The order of the labels of the selection is the
order of `Fin`. -/
noncomputable def selectionBlock (form : Matrix (Fin ambient) (Fin ambient) ℝ)
    (selected : Finset (Fin ambient)) : Matrix (Fin selected.card) (Fin selected.card) ℝ :=
  form.submatrix (selected.orderEmbOfFin rfl) (selected.orderEmbOfFin rfl)

/-- The part `h_S` of a vector on a selection, in the order of `Gtz.selectionBlock`. -/
noncomputable def selectionPart (direction : Fin ambient → ℝ) (selected : Finset (Fin ambient)) :
    Fin selected.card → ℝ :=
  fun selectedIndex => direction (selected.orderEmbOfFin rfl selectedIndex)

/-- **The leverage** `h_Sᵀ N_SS⁻¹ h_S` of a vector on a selection. -/
noncomputable def selectionLeverage (form : Matrix (Fin ambient) (Fin ambient) ℝ)
    (direction : Fin ambient → ℝ) (selected : Finset (Fin ambient)) : ℝ :=
  selectionPart direction selected
    ⬝ᵥ ((selectionBlock form selected)⁻¹ *ᵥ selectionPart direction selected)

/-- The transpose of the injection of a selection gives the entries of a vector at the selected
labels. -/
theorem transpose_selectionInjection_mulVec {selectionSize : ℕ}
    (pick : Fin selectionSize → Fin ambient) (vector : Fin ambient → ℝ) :
    (selectionInjection pick)ᵀ *ᵥ vector = fun selectedIndex => vector (pick selectedIndex) := by
  funext selectedIndex
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, selectionInjection,
    Matrix.of_apply]
  rw [Finset.sum_eq_single_of_mem (pick selectedIndex) (Finset.mem_univ _)
      (fun other _ hother => by rw [ite_eq_right fun heq => hother heq.symm, zero_mul]),
    ite_eq_left rfl, one_mul]

/-- The dot product of a vector with a spread probe is the dot product of its selected entries
with the probe. -/
theorem dotProduct_selectionInjection_mulVec_eq {selectionSize : ℕ}
    (direction : Fin ambient → ℝ) (pick : Fin selectionSize → Fin ambient)
    (probe : Fin selectionSize → ℝ) :
    direction ⬝ᵥ (selectionInjection pick *ᵥ probe)
      = (fun selectedIndex => direction (pick selectedIndex)) ⬝ᵥ probe := by
  rw [dotProduct_comm, mulVec_dotProduct_transpose, transpose_selectionInjection_mulVec,
    dotProduct_comm]

end Leverage

/-- For a symmetric form `M`, `u ⬝ M v = v ⬝ M u`. -/
theorem dotProduct_mulVec_symm_of_transpose_eq {ι : Type*} [Fintype ι] {form : Matrix ι ι ℝ}
    (hsymm : formᵀ = form) (left right : ι → ℝ) :
    left ⬝ᵥ (form *ᵥ right) = right ⬝ᵥ (form *ᵥ left) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm, dotProduct_comm]

/-- The expansion of a symmetric form along a line. -/
theorem dotProduct_mulVec_add_smul_of_transpose_eq {ι : Type*} [Fintype ι]
    {form : Matrix ι ι ℝ} (hsymm : formᵀ = form) (base shift : ι → ℝ) (height : ℝ) :
    (base + height • shift) ⬝ᵥ (form *ᵥ (base + height • shift))
      = base ⬝ᵥ (form *ᵥ base) + 2 * height * (base ⬝ᵥ (form *ᵥ shift))
        + height ^ 2 * (shift ⬝ᵥ (form *ᵥ shift)) := by
  have hswap := dotProduct_mulVec_symm_of_transpose_eq hsymm shift base
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
    dotProduct_smul, smul_dotProduct, smul_eq_mul]
  rw [hswap]
  ring

/-- A quadratic function `c + 2 r b + r^2 d` with `d ≥ 0`, `c ≥ 0` and `b^2 ≤ c d` is
nonnegative. -/
theorem quadratic_nonneg_of_sq_le_mul {c b d : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c)
    (hdisc : b ^ 2 ≤ c * d) (height : ℝ) : 0 ≤ c + 2 * height * b + height ^ 2 * d := by
  rcases hd.eq_or_lt with hzero | hpos
  · have hb : b = 0 := by
      rw [← hzero, mul_zero] at hdisc
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (le_antisymm hdisc (sq_nonneg b))
    rw [hb, ← hzero]
    linarith
  · have hscaled : d * 0 ≤ d * (c + 2 * height * b + height ^ 2 * d) := by
      nlinarith [sq_nonneg (d * height + b)]
    exact le_of_mul_le_mul_left hscaled hpos

section Leverage

variable {ambient : ℕ} {form : Matrix (Fin ambient) (Fin ambient) ℝ}
  {direction : Fin ambient → ℝ} {selected : Finset (Fin ambient)}

/-- A positive definite block is symmetric. -/
theorem selectionBlock_transpose_of_posDef (hdef : (selectionBlock form selected).PosDef) :
    (selectionBlock form selected)ᵀ = selectionBlock form selected := by
  have hherm := hdef.isHermitian
  rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hherm

/-- The vector `y = N_SS⁻¹ h_S` is the solution of `N_SS y = h_S`. -/
theorem selectionBlock_mulVec_solution (hdef : (selectionBlock form selected).PosDef) :
    selectionBlock form selected
        *ᵥ ((selectionBlock form selected)⁻¹ *ᵥ selectionPart direction selected)
      = selectionPart direction selected := by
  have hunit : IsUnit (selectionBlock form selected).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hdef.isUnit
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]

/-- The leverage is the form of the block at the solution `y = N_SS⁻¹ h_S`. -/
theorem selectionLeverage_eq_solution (hdef : (selectionBlock form selected).PosDef) :
    selectionLeverage form direction selected
      = ((selectionBlock form selected)⁻¹ *ᵥ selectionPart direction selected)
        ⬝ᵥ (selectionBlock form selected
          *ᵥ ((selectionBlock form selected)⁻¹ *ᵥ selectionPart direction selected)) := by
  rw [selectionBlock_mulVec_solution hdef, dotProduct_comm]
  rfl

/-- The leverage on a positive definite block is nonnegative. -/
theorem selectionLeverage_nonneg (hdef : (selectionBlock form selected).PosDef) :
    0 ≤ selectionLeverage form direction selected := by
  rw [selectionLeverage_eq_solution hdef]
  have hnonneg := hdef.posSemidef.dotProduct_mulVec_nonneg
    ((selectionBlock form selected)⁻¹ *ᵥ selectionPart direction selected)
  rwa [star_trivial] at hnonneg

/-- **Cauchy-Schwarz in the block inner product.**  For each vector `w` on the selection,
`(h_S ⬝ w)^2 ≤ λ_S (w ⬝ N_SS w)`.  The proof is the discriminant of the form on the line
`w + r y` with `y = N_SS⁻¹ h_S`. -/
theorem sq_selectionPart_dotProduct_le (hdef : (selectionBlock form selected).PosDef)
    (vector : Fin selected.card → ℝ) :
    (selectionPart direction selected ⬝ᵥ vector) ^ 2
      ≤ selectionLeverage form direction selected
        * (vector ⬝ᵥ (selectionBlock form selected *ᵥ vector)) := by
  set block := selectionBlock form selected with hblock
  set solution := block⁻¹ *ᵥ selectionPart direction selected with hsolution
  have hsymm : blockᵀ = block := selectionBlock_transpose_of_posDef hdef
  have hsolve : block *ᵥ solution = selectionPart direction selected :=
    selectionBlock_mulVec_solution hdef
  have hlev : selectionLeverage form direction selected = solution ⬝ᵥ (block *ᵥ solution) :=
    selectionLeverage_eq_solution hdef
  have hline : ∀ height : ℝ, 0 ≤ (solution ⬝ᵥ (block *ᵥ solution)) * (height * height)
      + (2 * (selectionPart direction selected ⬝ᵥ vector)) * height
      + vector ⬝ᵥ (block *ᵥ vector) := by
    intro height
    have hnonneg := hdef.posSemidef.dotProduct_mulVec_nonneg (vector + height • solution)
    have hcross : vector ⬝ᵥ (block *ᵥ solution) = selectionPart direction selected ⬝ᵥ vector := by
      rw [hsolve, dotProduct_comm]
    rw [star_trivial, dotProduct_mulVec_add_smul_of_transpose_eq hsymm, hcross] at hnonneg
    linarith [hnonneg]
  have hdisc := discrim_le_zero hline
  rw [discrim, ← hlev] at hdisc
  nlinarith [hdisc]

/-- **THE LEVERAGE CRITERION.**  Let the block `N_SS` be positive definite and let `bound ≥ 0`.
Then `bound` is a leverage bound of `h` on `S` if and only if `h_Sᵀ N_SS⁻¹ h_S ≤ bound`. -/
theorem leverageBound_iff_selectionLeverage_le (hdef : (selectionBlock form selected).PosDef)
    {bound : ℝ} (hbound : 0 ≤ bound) :
    LeverageBound form direction selected bound
      ↔ selectionLeverage form direction selected ≤ bound := by
  classical
  set pick := selected.orderEmbOfFin rfl with hpick
  have hblockEq : selectionBlock form selected = form.submatrix pick pick := rfl
  have hpartEq : selectionPart direction selected
      = fun selectedIndex => direction (pick selectedIndex) := rfl
  constructor
  · intro hlevBound
    set solution := (selectionBlock form selected)⁻¹ *ᵥ selectionPart direction selected
      with hsolution
    have hsupport : ∀ atomIndex, atomIndex ∉ selected →
        (selectionInjection pick *ᵥ solution) atomIndex = 0 := by
      intro atomIndex hnot
      refine selectionInjection_mulVec_eq_zero_of_notMem _ _ fun selectedIndex heq => hnot ?_
      rw [← heq]
      exact Finset.orderEmbOfFin_mem selected rfl selectedIndex
    obtain ⟨_, hsq⟩ := hlevBound _ hsupport
    rw [dotProduct_selectionInjection_mulVec_eq, dotProduct_selectionInjection_mulVec,
      ← hpartEq, ← hblockEq, ← selectionLeverage_eq_solution hdef] at hsq
    have hlevEq : selectionPart direction selected ⬝ᵥ solution
        = selectionLeverage form direction selected := rfl
    rw [hlevEq] at hsq
    have hnonneg := selectionLeverage_nonneg (direction := direction) hdef
    by_contra hgt
    push Not at hgt
    have hlt : bound * selectionLeverage form direction selected
        < selectionLeverage form direction selected * selectionLeverage form direction selected :=
      mul_lt_mul_of_pos_right hgt (lt_of_le_of_lt hbound hgt)
    nlinarith
  · intro hle probe hsupport
    rw [eq_selectionInjection_mulVec_of_support selected rfl hsupport,
      dotProduct_selectionInjection_mulVec, dotProduct_selectionInjection_mulVec_eq]
    have hnonneg := hdef.posSemidef.dotProduct_mulVec_nonneg
      (fun selectedIndex => probe (selected.orderEmbOfFin rfl selectedIndex))
    rw [star_trivial] at hnonneg
    have hcs := sq_selectionPart_dotProduct_le (direction := direction) hdef
      (fun selectedIndex => probe (selected.orderEmbOfFin rfl selectedIndex))
    refine ⟨hnonneg, hcs.trans (mul_le_mul_of_nonneg_right hle hnonneg)⟩

end Leverage

/-! ## 2. The pole data of a chart point -/

section PoleData

variable {size rank : ℕ}

/-- A weight of a chart point is at most one. -/
theorem chartPoint_weight_le_one (point : ChartPoint size rank) (atomIndex : Fin size) :
    point.weight atomIndex ≤ 1 := by
  calc point.weight atomIndex ≤ ∑ otherIndex, point.weight otherIndex :=
        Finset.single_le_sum (fun otherIndex _ => point.weight_nonneg otherIndex)
          (Finset.mem_univ atomIndex)
    _ = 1 := point.weight_sum_one

/-- **The pole scale** `σ = √(s (1 - s))`, with `s = P_xx` the chart entry at the pole. -/
noncomputable def poleScale (point : ChartPoint size rank) (pole : Fin size) : ℝ :=
  Real.sqrt (point.chart pole pole * (1 - point.chart pole pole))

/-- **The pole direction** `h = P e_x / √(s (1 - s))`.  On the labels other than the pole it is
the column `h` of the dead-pole data. -/
noncomputable def poleDirection (point : ChartPoint size rank) (pole : Fin size) :
    Fin size → ℝ :=
  (poleScale point pole)⁻¹ • chartPointColumn point pole

/-- **The dead-pole block** `N = Q + h hᵀ - diag t`, with `Q = P - P e_x e_xᵀ P / s` the
deflated chart (`Gtz.deflatedChartMatrix`).  On the labels other than the pole, `N` is the gap of
the dead-pole design.  In that design the other atoms have the weight sum `1 - t_x`, and the atom
of the pole is zero.  The module does not use the entries in the row and in the column of the
pole. -/
noncomputable def deadPoleGap (point : ChartPoint size rank) (pole : Fin size) :
    Matrix (Fin size) (Fin size) ℝ :=
  deflatedChartMatrix point pole
    + vecMulVec (poleDirection point pole) (poleDirection point pole)
    - Matrix.diagonal point.weight

/-- **The pole leverage** `λ_S = h_Sᵀ N_SS⁻¹ h_S` of a selection. -/
noncomputable def poleLeverage (point : ChartPoint size rank) (pole : Fin size)
    (selected : Finset (Fin size)) : ℝ :=
  selectionLeverage (deadPoleGap point pole) (poleDirection point pole) selected

variable (point : ChartPoint size rank) {pole : Fin size}

/-- The square of the pole scale is `s (1 - s)`. -/
theorem poleScale_sq (hs : 0 < point.chart pole pole) (hs1 : point.chart pole pole < 1) :
    poleScale point pole ^ 2 = point.chart pole pole * (1 - point.chart pole pole) :=
  Real.sq_sqrt (mul_nonneg hs.le (by linarith))

/-- The pole scale is positive. -/
theorem poleScale_pos (hs : 0 < point.chart pole pole) (hs1 : point.chart pole pole < 1) :
    0 < poleScale point pole :=
  Real.sqrt_pos.mpr (mul_pos hs (by linarith))

/-- **The dead-pole identity** `N = K + s h hᵀ`, with `K = P - diag t` the chart gap.  The
identity is true at all entries. -/
theorem deadPoleGap_eq (hs : 0 < point.chart pole pole) (hs1 : point.chart pole pole < 1) :
    deadPoleGap point pole = chartPointGap point
      + point.chart pole pole
        • vecMulVec (poleDirection point pole) (poleDirection point pole) := by
  have hsq := poleScale_sq point hs hs1
  have hscale := (poleScale_pos point hs hs1).ne'
  have hs0 := hs.ne'
  have hs10 : 1 - point.chart pole pole ≠ 0 := by linarith
  have hinv : (poleScale point pole)⁻¹ * (poleScale point pole)⁻¹
      = (point.chart pole pole * (1 - point.chart pole pole))⁻¹ := by
    rw [← mul_inv, ← sq, hsq]
  have hkey : ∀ value : ℝ, -((point.chart pole pole)⁻¹ * value)
      + (poleScale point pole)⁻¹ * (poleScale point pole)⁻¹ * value
      = point.chart pole pole
        * ((poleScale point pole)⁻¹ * (poleScale point pole)⁻¹ * value) := by
    intro value
    rw [hinv]
    field_simp
    ring
  ext rowIndex colIndex
  simp only [deadPoleGap, deflatedChartMatrix, chartPointGap, poleDirection, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    chartPointColumn]
  linear_combination hkey (point.chart rowIndex pole * point.chart colIndex pole)

/-- **The gap at a probe through the dead-pole block**: `z ⬝ K z = z ⬝ N z - s (h ⬝ z)^2`. -/
theorem dotProduct_chartPointGap_eq_deadPole (hs : 0 < point.chart pole pole)
    (hs1 : point.chart pole pole < 1) (probe : Fin size → ℝ) :
    probe ⬝ᵥ (chartPointGap point *ᵥ probe)
      = probe ⬝ᵥ (deadPoleGap point pole *ᵥ probe)
        - point.chart pole pole * (poleDirection point pole ⬝ᵥ probe) ^ 2 := by
  rw [deadPoleGap_eq point hs hs1, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul, dotProduct_vecMulVec_mulVec]
  ring

/-- The pole column at a probe is `σ (h ⬝ z)`. -/
theorem chartPointColumn_dotProduct_eq_poleScale_mul (hs : 0 < point.chart pole pole)
    (hs1 : point.chart pole pole < 1) (probe : Fin size → ℝ) :
    chartPointColumn point pole ⬝ᵥ probe
      = poleScale point pole * (poleDirection point pole ⬝ᵥ probe) := by
  rw [poleDirection, smul_dotProduct, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (poleScale_pos point hs hs1).ne', one_mul]

end PoleData

/-! ## 3. The two criteria -/

section Criteria

variable {size rank : ℕ} (point : ChartPoint size rank) {pole : Fin size}

/-- **THE CRITERION FOR A SELECTION, BOUND FORM.**  A selection dominates if and only if `1/s` is a
leverage bound of `h` on the selection for the dead-pole block.  The statement has no hypothesis
on the selection.  The module uses it for selections with no pole. -/
theorem chartDominates_iff_leverageBound (hs : 0 < point.chart pole pole)
    (hs1 : point.chart pole pole < 1) (selected : Finset (Fin size)) :
    ChartDominates point selected
      ↔ LeverageBound (deadPoleGap point pole) (poleDirection point pole) selected
          (point.chart pole pole)⁻¹ := by
  constructor
  · intro hdom probe hsupport
    have hvalue := hdom probe hsupport
    rw [dotProduct_chartPointGap_eq_deadPole point hs hs1] at hvalue
    have hsq := sq_nonneg (poleDirection point pole ⬝ᵥ probe)
    refine ⟨by nlinarith, ?_⟩
    rw [inv_mul_eq_div, le_div_iff₀ hs]
    linarith
  · intro hlev probe hsupport
    obtain ⟨_, hbound⟩ := hlev probe hsupport
    rw [dotProduct_chartPointGap_eq_deadPole point hs hs1]
    rw [inv_mul_eq_div, le_div_iff₀ hs] at hbound
    linarith

/-- The value of the gap at a probe `base + r e_x` with `base` zero at the pole. -/
theorem dotProduct_chartPointGap_add_spike (hs : 0 < point.chart pole pole)
    (hs1 : point.chart pole pole < 1) {base : Fin size → ℝ} (hbase : base pole = 0)
    (height : ℝ) :
    (base + height • Pi.single pole (1 : ℝ))
        ⬝ᵥ (chartPointGap point *ᵥ (base + height • Pi.single pole (1 : ℝ)))
      = (base ⬝ᵥ (deadPoleGap point pole *ᵥ base)
          - point.chart pole pole * (poleDirection point pole ⬝ᵥ base) ^ 2)
        + 2 * height * (poleScale point pole * (poleDirection point pole ⬝ᵥ base))
        + height ^ 2 * (point.chart pole pole - point.weight pole) := by
  have hcross : (chartPointGap point *ᵥ base) pole
      = poleScale point pole * (poleDirection point pole ⬝ᵥ base) := by
    rw [← chartPointColumn_dotProduct_eq_poleScale_mul point hs hs1,
      chartPointColumn_dotProduct, chartPointGap, Matrix.sub_mulVec, Pi.sub_apply,
      Matrix.mulVec_diagonal, hbase, mul_zero, sub_zero]
  have hdiag : chartPointGap point pole pole = point.chart pole pole - point.weight pole := by
    rw [chartPointGap, Matrix.sub_apply, Matrix.diagonal_apply_eq]
  rw [dotProduct_mulVec_add_spike (chartPointGap point) (chartPointGap_transpose point),
    dotProduct_chartPointGap_eq_deadPole point hs hs1, hcross, hdiag]

/-- **THE CRITERION FOR A SELECTION THROUGH THE POLE, BOUND FORM.**  Let `S` have no pole.  Then
`insert x S` dominates if and only if `t_x ≤ s` and `(s - t_x) / (s (1 - t_x))` is a leverage
bound of `h` on `S`.  The proof is the Schur step at the entry `K_xx = s - t_x`, in the form of a
discriminant. -/
theorem chartDominates_insert_iff_leverageBound (hs : 0 < point.chart pole pole)
    (hs1 : point.chart pole pole < 1) {selected : Finset (Fin size)} (hpole : pole ∉ selected) :
    ChartDominates point (insert pole selected)
      ↔ point.weight pole ≤ point.chart pole pole
        ∧ LeverageBound (deadPoleGap point pole) (poleDirection point pole) selected
          ((point.chart pole pole - point.weight pole)
            / (point.chart pole pole * (1 - point.weight pole))) := by
  classical
  have hσsq := poleScale_sq point hs hs1
  have hsupportSpike : ∀ base : Fin size → ℝ,
      (∀ atomIndex, atomIndex ∉ selected → base atomIndex = 0) → ∀ height : ℝ,
        ∀ atomIndex, atomIndex ∉ insert pole selected →
          ((base + height • Pi.single pole (1 : ℝ) : Fin size → ℝ)) atomIndex = 0 := by
    intro base hbase height atomIndex hnot
    have hne : atomIndex ≠ pole := fun heq => hnot (heq ▸ Finset.mem_insert_self pole selected)
    have hnotSel : atomIndex ∉ selected := fun hmem => hnot (Finset.mem_insert_of_mem hmem)
    rw [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hne, hbase atomIndex hnotSel, smul_zero,
      add_zero]
  constructor
  · intro hdom
    have hspike := hdom _ (hsupportSpike 0 (fun _ _ => rfl) 1)
    rw [dotProduct_chartPointGap_add_spike point hs hs1 (base := 0) rfl 1] at hspike
    simp only [Matrix.mulVec_zero, dotProduct_zero] at hspike
    -- The spike `e_x` gives `0 ≤ s - t_x`.
    have hts : point.weight pole ≤ point.chart pole pole := by nlinarith
    have ht1 : point.weight pole < 1 := lt_of_le_of_lt hts hs1
    have hpos : 0 < point.chart pole pole * (1 - point.weight pole) := mul_pos hs (by linarith)
    refine ⟨hts, fun base hbase => ?_⟩
    have hbasePole : base pole = 0 := hbase pole hpole
    have hline : ∀ height : ℝ, 0 ≤ (point.chart pole pole - point.weight pole) * (height * height)
        + (2 * (poleScale point pole * (poleDirection point pole ⬝ᵥ base))) * height
        + (base ⬝ᵥ (deadPoleGap point pole *ᵥ base)
          - point.chart pole pole * (poleDirection point pole ⬝ᵥ base) ^ 2) := by
      intro height
      have hvalue := hdom _ (hsupportSpike base hbase height)
      rw [dotProduct_chartPointGap_add_spike point hs hs1 hbasePole height] at hvalue
      nlinarith [hvalue]
    have hdisc := discrim_le_zero hline
    rw [discrim] at hdisc
    have hexpand : (2 * (poleScale point pole * (poleDirection point pole ⬝ᵥ base))) ^ 2
        = 4 * (point.chart pole pole * (1 - point.chart pole pole))
          * (poleDirection point pole ⬝ᵥ base) ^ 2 := by
      rw [show (2 * (poleScale point pole * (poleDirection point pole ⬝ᵥ base))) ^ 2
          = 4 * poleScale point pole ^ 2 * (poleDirection point pole ⬝ᵥ base) ^ 2 by ring, hσsq]
    rw [hexpand] at hdisc
    have hzero := hline 0
    simp only [mul_zero, add_zero, zero_add] at hzero
    have hsq := sq_nonneg (poleDirection point pole ⬝ᵥ base)
    refine ⟨by nlinarith, ?_⟩
    rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
    nlinarith
  · rintro ⟨hts, hlev⟩ probe hsupport
    have ht1 : point.weight pole < 1 := lt_of_le_of_lt hts hs1
    have hpos : 0 < point.chart pole pole * (1 - point.weight pole) := mul_pos hs (by linarith)
    set base : Fin size → ℝ := fun atomIndex => if atomIndex = pole then 0 else probe atomIndex
      with hbaseDef
    have hbasePole : base pole = 0 := by rw [hbaseDef]; simp
    have hbaseSupport : ∀ atomIndex, atomIndex ∉ selected → base atomIndex = 0 := by
      intro atomIndex hnot
      rw [hbaseDef]
      simp only
      split_ifs with heq
      · rfl
      · exact hsupport atomIndex fun hmem =>
          hnot ((Finset.mem_insert.mp hmem).resolve_left heq)
    have hdecomp : probe = base + probe pole • Pi.single pole (1 : ℝ) := by
      funext atomIndex
      rw [hbaseDef]
      rcases eq_or_ne atomIndex pole with rfl | hne
      · simp
      · simp [hne]
    obtain ⟨hnonneg, hbound⟩ := hlev base hbaseSupport
    rw [div_mul_eq_mul_div, le_div_iff₀ hpos] at hbound
    rw [hdecomp, dotProduct_chartPointGap_add_spike point hs hs1 hbasePole]
    have hsq := sq_nonneg (poleDirection point pole ⬝ᵥ base)
    have hsmallSlack : point.chart pole pole - point.weight pole ≤ 1 - point.weight pole := by
      linarith
    have hfree : point.chart pole pole * (poleDirection point pole ⬝ᵥ base) ^ 2
        ≤ base ⬝ᵥ (deadPoleGap point pole *ᵥ base) := by
      have hscaled : (1 - point.weight pole)
            * (point.chart pole pole * (poleDirection point pole ⬝ᵥ base) ^ 2)
          ≤ (1 - point.weight pole) * (base ⬝ᵥ (deadPoleGap point pole *ᵥ base)) := by
        nlinarith [mul_le_mul_of_nonneg_right hsmallSlack hnonneg]
      exact le_of_mul_le_mul_left hscaled (by linarith)
    have hdisc : (poleScale point pole * (poleDirection point pole ⬝ᵥ base)) ^ 2
        ≤ (base ⬝ᵥ (deadPoleGap point pole *ᵥ base)
            - point.chart pole pole * (poleDirection point pole ⬝ᵥ base) ^ 2)
          * (point.chart pole pole - point.weight pole) := by
      rw [mul_pow, hσsq]
      nlinarith [hbound]
    exact quadratic_nonneg_of_sq_le_mul (by linarith) (by linarith) hdisc (probe pole)

/-- **THE CRITERION FOR A SELECTION, LEVERAGE FORM.**  Let the block `N_CC` be positive definite.
Then `C` dominates if and only if `s λ_C ≤ 1`. -/
theorem chartDominates_iff_mul_poleLeverage_le_one (hs : 0 < point.chart pole pole)
    (hs1 : point.chart pole pole < 1) {selected : Finset (Fin size)}
    (hdef : (selectionBlock (deadPoleGap point pole) selected).PosDef) :
    ChartDominates point selected
      ↔ point.chart pole pole * poleLeverage point pole selected ≤ 1 := by
  rw [chartDominates_iff_leverageBound point hs hs1,
    leverageBound_iff_selectionLeverage_le hdef (inv_nonneg.mpr hs.le), ← poleLeverage]
  constructor
  · intro hle
    calc point.chart pole pole * poleLeverage point pole selected
        ≤ point.chart pole pole * (point.chart pole pole)⁻¹ :=
          mul_le_mul_of_nonneg_left hle hs.le
      _ = 1 := mul_inv_cancel₀ hs.ne'
  · intro hle
    calc poleLeverage point pole selected
        = (point.chart pole pole)⁻¹
          * (point.chart pole pole * poleLeverage point pole selected) := by
          rw [← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
      _ ≤ (point.chart pole pole)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hs.le)
      _ = (point.chart pole pole)⁻¹ := mul_one _

/-- **THE CRITERION FOR A SELECTION THROUGH THE POLE, LEVERAGE FORM.**  Let `S` have no pole and
let the block `N_SS` be positive definite.  Then `insert x S` dominates if and only if `t_x ≤ s`
and `s (1 - t_x) λ_S ≤ s - t_x`. -/
theorem chartDominates_insert_iff_poleLeverage (hs : 0 < point.chart pole pole)
    (hs1 : point.chart pole pole < 1) {selected : Finset (Fin size)} (hpole : pole ∉ selected)
    (hdef : (selectionBlock (deadPoleGap point pole) selected).PosDef) :
    ChartDominates point (insert pole selected)
      ↔ point.weight pole ≤ point.chart pole pole
        ∧ point.chart pole pole * (1 - point.weight pole) * poleLeverage point pole selected
          ≤ point.chart pole pole - point.weight pole := by
  rw [chartDominates_insert_iff_leverageBound point hs hs1 hpole]
  constructor
  · rintro ⟨hts, hlev⟩
    have hpos : 0 < point.chart pole pole * (1 - point.weight pole) :=
      mul_pos hs (by linarith [lt_of_le_of_lt hts hs1])
    have hbound : 0 ≤ (point.chart pole pole - point.weight pole)
        / (point.chart pole pole * (1 - point.weight pole)) := div_nonneg (by linarith) hpos.le
    have hle := (leverageBound_iff_selectionLeverage_le hdef hbound).mp hlev
    rw [← poleLeverage, le_div_iff₀ hpos] at hle
    exact ⟨hts, by linarith⟩
  · rintro ⟨hts, hle⟩
    have hpos : 0 < point.chart pole pole * (1 - point.weight pole) :=
      mul_pos hs (by linarith [lt_of_le_of_lt hts hs1])
    have hbound : 0 ≤ (point.chart pole pole - point.weight pole)
        / (point.chart pole pole * (1 - point.weight pole)) := div_nonneg (by linarith) hpos.le
    refine ⟨hts, (leverageBound_iff_selectionLeverage_le hdef hbound).mpr ?_⟩
    rw [← poleLeverage, le_div_iff₀ hpos]
    linarith

/-- The dead-pole block is symmetric. -/
theorem deadPoleGap_transpose : (deadPoleGap point pole)ᵀ = deadPoleGap point pole := by
  rw [deadPoleGap, Matrix.transpose_sub, Matrix.transpose_add, deflatedChartMatrix_transpose,
    Matrix.transpose_vecMulVec, Matrix.diagonal_transpose]

/-- **A selection that dominates has a positive semidefinite dead-pole block.**  If the block
`N_CC` is not positive semidefinite, then `C` does not dominate. -/
theorem posSemidef_selectionBlock_of_chartDominates (hs : 0 < point.chart pole pole)
    (hs1 : point.chart pole pole < 1) {selected : Finset (Fin size)}
    (hdom : ChartDominates point selected) :
    (selectionBlock (deadPoleGap point pole) selected).PosSemidef := by
  have hlev := (chartDominates_iff_leverageBound point hs hs1 selected).mp hdom
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun vector => ?_⟩
  · show (selectionBlock (deadPoleGap point pole) selected)ᴴ = _
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, selectionBlock, Matrix.transpose_submatrix,
      deadPoleGap_transpose]
  · rw [star_trivial, selectionBlock, ← dotProduct_selectionInjection_mulVec]
    refine (hlev _ fun atomIndex hnot => ?_).1
    refine selectionInjection_mulVec_eq_zero_of_notMem _ _ fun selectedIndex heq => hnot ?_
    rw [← heq]
    exact Finset.orderEmbOfFin_mem selected rfl selectedIndex

end Criteria

/-! ## 4. The leverage inequality gives a dominating selection -/

section Cover

variable {size rank : ℕ} (point : ChartPoint size rank) {pole : Fin size}

/-- **THE LEVERAGE INEQUALITY, BOUND FORM.**  Let `0 < s < 1`, let `pair` have no pole, let `a` be
a leverage bound of `h` on `cover`, and let `b ≥ 0` be a leverage bound of `h` on `pair`.  If
`t_x a + (1 - t_x) b ≤ 1`, then `cover` or `insert x pair` dominates.  For `s a ≤ 1` the
selection `cover` dominates.  For `s a > 1` the inequality gives `s (1 - t_x) b ≤ s - t_x`.
The proof uses the sign `b ≥ 0` to get `t_x ≤ s`. -/
theorem chartDominates_or_of_leverageBound (hs : 0 < point.chart pole pole)
    (hs1 : point.chart pole pole < 1) {cover pair : Finset (Fin size)} (hpole : pole ∉ pair)
    {coverBound pairBound : ℝ} (hpairBound : 0 ≤ pairBound)
    (hcover : LeverageBound (deadPoleGap point pole) (poleDirection point pole) cover coverBound)
    (hpair : LeverageBound (deadPoleGap point pole) (poleDirection point pole) pair pairBound)
    (hineq : point.weight pole * coverBound + (1 - point.weight pole) * pairBound ≤ 1) :
    ChartDominates point cover ∨ ChartDominates point (insert pole pair) := by
  have ht0 := point.weight_nonneg pole
  have ht1 := chartPoint_weight_le_one point pole
  by_cases hsmall : point.chart pole pole * coverBound ≤ 1
  · left
    rw [chartDominates_iff_leverageBound point hs hs1]
    refine hcover.mono ?_
    calc coverBound
        = (point.chart pole pole)⁻¹ * (point.chart pole pole * coverBound) := by
          rw [← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
      _ ≤ (point.chart pole pole)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left hsmall (inv_nonneg.mpr hs.le)
      _ = (point.chart pole pole)⁻¹ := mul_one _
  · right
    push Not at hsmall
    rw [chartDominates_insert_iff_leverageBound point hs hs1 hpole]
    have htlt : point.weight pole < 1 := by
      by_contra hge
      push Not at hge
      have heq : point.weight pole = 1 := le_antisymm ht1 hge
      rw [heq] at hineq
      have hcoverOne : coverBound ≤ 1 := by linarith
      nlinarith
    have hkey : point.chart pole pole * (1 - point.weight pole) * pairBound
        ≤ point.chart pole pole - point.weight pole := by
      nlinarith [mul_le_mul_of_nonneg_left hineq hs.le,
        mul_le_mul_of_nonneg_left hsmall.le ht0]
    have hprod : 0 ≤ point.chart pole pole * (1 - point.weight pole) * pairBound :=
      mul_nonneg (mul_nonneg hs.le (by linarith)) hpairBound
    have hts : point.weight pole ≤ point.chart pole pole := by linarith
    have hpos : 0 < point.chart pole pole * (1 - point.weight pole) := mul_pos hs (by linarith)
    refine ⟨hts, hpair.mono ?_⟩
    rw [le_div_iff₀ hpos]
    linarith

/-- **THE LEVERAGE INEQUALITY, LEVERAGE FORM.**  Let `0 < s < 1`, let `pair` have no pole, and let
the blocks `N_CC` and `N_SS` be positive definite.  If `t_x λ_C + (1 - t_x) λ_S ≤ 1`, then `C` or
`insert x S` dominates. -/
theorem chartDominates_or_of_poleLeverage (hs : 0 < point.chart pole pole)
    (hs1 : point.chart pole pole < 1) {cover pair : Finset (Fin size)} (hpole : pole ∉ pair)
    (hcoverDef : (selectionBlock (deadPoleGap point pole) cover).PosDef)
    (hpairDef : (selectionBlock (deadPoleGap point pole) pair).PosDef)
    (hineq : point.weight pole * poleLeverage point pole cover
      + (1 - point.weight pole) * poleLeverage point pole pair ≤ 1) :
    ChartDominates point cover ∨ ChartDominates point (insert pole pair) :=
  chartDominates_or_of_leverageBound point hs hs1 hpole (selectionLeverage_nonneg hpairDef)
    ((leverageBound_iff_selectionLeverage_le hcoverDef (selectionLeverage_nonneg hcoverDef)).mpr
      le_rfl)
    ((leverageBound_iff_selectionLeverage_le hpairDef (selectionLeverage_nonneg hpairDef)).mpr
      le_rfl)
    hineq

/-- **The degenerate chart.**  A selection of labels with the chart entry one dominates.  The
column of such a label is the unit vector of the label.  Then the chart keeps each probe on the
selection, and the gap form is `Σ (1 - t_c) z_c^2`. -/
theorem chartDominates_of_chart_diag_eq_one {selected : Finset (Fin size)}
    (hone : ∀ atomIndex ∈ selected, point.chart atomIndex atomIndex = 1) :
    ChartDominates point selected := by
  have hcolumn : ∀ label ∈ selected, ∀ other, other ≠ label → point.chart other label = 0 := by
    intro label hlabel other hne
    have hnorm := chartPointColumn_dotProduct_self point label
    rw [hone label hlabel, dotProduct,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ label)] at hnorm
    simp only [chartPointColumn, hone label hlabel, mul_one] at hnorm
    have hrest : ∑ index ∈ Finset.univ.erase label,
        point.chart index label * point.chart index label = 0 := by linarith
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg
      (fun index _ => mul_self_nonneg (point.chart index label))).mp hrest other
      (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ other⟩)
    exact mul_self_eq_zero.mp hterm
  intro probe hsupport
  have hfix : point.chart *ᵥ probe = probe := by
    funext row
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single row]
    · by_cases hrow : row ∈ selected
      · rw [hone row hrow, one_mul]
      · rw [hsupport row hrow, mul_zero]
    · intro col _ hne
      by_cases hcol : col ∈ selected
      · rw [hcolumn col hcol row (fun heq => hne heq.symm), zero_mul]
      · rw [hsupport col hcol, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_univ row) hnot
  rw [chartPointGap, Matrix.sub_mulVec, hfix]
  simp only [dotProduct, Pi.sub_apply, Matrix.mulVec_diagonal]
  refine Finset.sum_nonneg fun index _ => ?_
  have hweight := chartPoint_weight_le_one point index
  nlinarith [sq_nonneg (probe index), point.weight_nonneg index]

/-- **A chart with no interior pole.**  If no label has `0 < P_xx < 1`, then the labels with
`P_xx = 1` are a selection of `rank` labels, and this selection dominates. -/
theorem exists_chartDominates_of_no_interior_pole
    (hnone : ∀ label, 0 < point.chart label label → 1 ≤ point.chart label label) :
    ∃ selected : Finset (Fin size), selected.card = rank ∧ ChartDominates point selected := by
  classical
  have hdiagLeOne : ∀ label, point.chart label label ≤ 1 := by
    intro label
    have hnorm := chartPointColumn_dotProduct_self point label
    have hsingle : point.chart label label * point.chart label label
        ≤ chartPointColumn point label ⬝ᵥ chartPointColumn point label := by
      rw [dotProduct]
      exact Finset.single_le_sum (f := fun index =>
          chartPointColumn point label index * chartPointColumn point label index)
        (fun index _ => mul_self_nonneg _) (Finset.mem_univ label)
    rw [hnorm] at hsingle
    nlinarith [chartPoint_diag_nonneg point label]
  have hdichotomy : ∀ label, point.chart label label
      = if point.chart label label = 1 then 1 else 0 := by
    intro label
    split_ifs with hone
    · exact hone
    · rcases (chartPoint_diag_nonneg point label).eq_or_lt with hzero | hpos
      · exact hzero.symm
      · exact absurd (le_antisymm (hdiagLeOne label) (hnone label hpos)) hone
  refine ⟨Finset.univ.filter (fun label => point.chart label label = 1), ?_,
    chartDominates_of_chart_diag_eq_one point fun label hlabel => (Finset.mem_filter.mp hlabel).2⟩
  have htrace := point.hasTraceRank
  simp only [Matrix.trace, Matrix.diag] at htrace
  rw [Finset.sum_congr rfl fun label _ => hdichotomy label, Finset.sum_boole] at htrace
  exact_mod_cast htrace

end Cover

/-! ## 5. The cover statements of the cell `(6,3)` -/

/-- **THE POLE LEVERAGE COVER AT ONE POLE.**  This is the statement at a `(6,3)` chart point and a
pole `x`.  A triple `C` with no pole has a leverage bound `a ≥ 0` of `h`.  And `a ≤ 1`, or a pair
`S` with no pole has a leverage bound `b ≥ 0` with `t_x a + (1 - t_x) b ≤ 1`.  This is the
leverage inequality `t_x λ_C + (1 - t_x) λ_S ≤ 1`, in which an upper bound replaces each leverage.
The positive definite form gives this form (`Gtz.poleLeverageCoverAt_of_definiteAt`).  This form
also applies to a block that is only positive semidefinite. -/
def PoleLeverageCoverAt (point : ChartPoint 6 3) (pole : Fin 6) : Prop :=
  ∃ cover : Finset (Fin 6), cover.card = 3 ∧ pole ∉ cover ∧
    ∃ coverBound : ℝ, 0 ≤ coverBound ∧
      LeverageBound (deadPoleGap point pole) (poleDirection point pole) cover coverBound ∧
      (coverBound ≤ 1 ∨
        ∃ pair : Finset (Fin 6), pair.card = 2 ∧ pole ∉ pair ∧
          ∃ pairBound : ℝ, 0 ≤ pairBound ∧
            LeverageBound (deadPoleGap point pole) (poleDirection point pole) pair pairBound ∧
            point.weight pole * coverBound + (1 - point.weight pole) * pairBound ≤ 1)

/-- **THE POLE LEVERAGE COVER.**  At each weighted `(6,3)` design and at each pole `x` with
`0 < P_xx < 1`, the pole leverage cover is true (`Gtz.PoleLeverageCoverAt`).  This Prop is
equivalent to `Gtz.GtzWeighted 6 3` (`Gtz.gtzWeighted_six_three_iff_poleLeverageCover`). -/
def PoleLeverageCover : Prop :=
  ∀ D : WeightedDesign 6 3, ∀ pole : Fin 6,
    0 < (chartPointOfDesign D).chart pole pole → (chartPointOfDesign D).chart pole pole < 1 →
      PoleLeverageCoverAt (chartPointOfDesign D) pole

/-- **THE POLE LEVERAGE INEQUALITY AT ONE POLE, POSITIVE DEFINITE FORM.**  A triple `C` with no
pole has a positive definite block `N_CC`, and `λ_C ≤ 1`, or a pair `S` with no pole has a
positive definite block `N_SS` and `t_x λ_C + (1 - t_x) λ_S ≤ 1`. -/
def PoleLeverageCoverDefiniteAt (point : ChartPoint 6 3) (pole : Fin 6) : Prop :=
  ∃ cover : Finset (Fin 6), cover.card = 3 ∧ pole ∉ cover ∧
    (selectionBlock (deadPoleGap point pole) cover).PosDef ∧
    (poleLeverage point pole cover ≤ 1 ∨
      ∃ pair : Finset (Fin 6), pair.card = 2 ∧ pole ∉ pair ∧
        (selectionBlock (deadPoleGap point pole) pair).PosDef ∧
        point.weight pole * poleLeverage point pole cover
          + (1 - point.weight pole) * poleLeverage point pole pair ≤ 1)

/-- **THE POLE LEVERAGE COVER, POSITIVE DEFINITE FORM.**  The form of `Gtz.PoleLeverageCover`
with the leverages of positive definite blocks.  It gives `Gtz.PoleLeverageCover`
(`Gtz.poleLeverageCover_of_definite`).  The converse is not in this module. -/
def PoleLeverageCoverDefinite : Prop :=
  ∀ D : WeightedDesign 6 3, ∀ pole : Fin 6,
    0 < (chartPointOfDesign D).chart pole pole → (chartPointOfDesign D).chart pole pole < 1 →
      PoleLeverageCoverDefiniteAt (chartPointOfDesign D) pole

/-- The positive definite form of the cover at one pole gives the bound form.  The leverage of a
positive definite block is a leverage bound. -/
theorem poleLeverageCoverAt_of_definiteAt {point : ChartPoint 6 3} {pole : Fin 6}
    (hdefinite : PoleLeverageCoverDefiniteAt point pole) : PoleLeverageCoverAt point pole := by
  obtain ⟨cover, hcard, hpole, hdef, hor⟩ := hdefinite
  have hbound : LeverageBound (deadPoleGap point pole) (poleDirection point pole) cover
      (poleLeverage point pole cover) :=
    (leverageBound_iff_selectionLeverage_le hdef (selectionLeverage_nonneg hdef)).mpr le_rfl
  refine ⟨cover, hcard, hpole, _, selectionLeverage_nonneg hdef, hbound, ?_⟩
  rcases hor with hle | ⟨pair, hpcard, hppole, hpdef, hineq⟩
  · exact Or.inl hle
  · refine Or.inr ⟨pair, hpcard, hppole, _, selectionLeverage_nonneg hpdef, ?_, hineq⟩
    exact (leverageBound_iff_selectionLeverage_le hpdef (selectionLeverage_nonneg hpdef)).mpr
      le_rfl

/-- The positive definite form of the cover gives the bound form. -/
theorem poleLeverageCover_of_definite (hdefinite : PoleLeverageCoverDefinite) :
    PoleLeverageCover := fun D pole hs hs1 =>
  poleLeverageCoverAt_of_definiteAt (hdefinite D pole hs hs1)

/-- **The cover at one pole gives a dominating triple.** -/
theorem exists_chartDominates_of_poleLeverageCoverAt (point : ChartPoint 6 3) {pole : Fin 6}
    (hs : 0 < point.chart pole pole) (hs1 : point.chart pole pole < 1)
    (hcover : PoleLeverageCoverAt point pole) :
    ∃ selected : Finset (Fin 6), selected.card = 3 ∧ ChartDominates point selected := by
  obtain ⟨cover, hcard, _, coverBound, _, hlev, hor⟩ := hcover
  rcases hor with hle | ⟨pair, hpcard, hppole, pairBound, hpairBound, hplev, hineq⟩
  · refine ⟨cover, hcard, (chartDominates_iff_leverageBound point hs hs1 cover).mpr
      (hlev.mono ?_)⟩
    exact hle.trans ((one_le_inv₀ hs).mpr hs1.le)
  · rcases chartDominates_or_of_leverageBound point hs hs1 hppole hpairBound hlev hplev
      hineq with hdom | hdom
    · exact ⟨cover, hcard, hdom⟩
    · refine ⟨insert pole pair, ?_, hdom⟩
      rw [Finset.card_insert_of_notMem hppole, hpcard]

/-- **THE MAIN DIRECTION AT ONE DESIGN AND ONE POLE.**  Let `D` be a weighted `(6,3)` design and
let `x` be a pole with `0 < P_xx < 1`.  Let a triple `C` and a pair `S` have positive definite
blocks `N_CC` and `N_SS`, and let `S` have no pole.  If `t_x λ_C + (1 - t_x) λ_S ≤ 1`, then a
triple dominates `D`. -/
theorem hasDominatingSubset_of_poleLeverage (D : WeightedDesign 6 3) {pole : Fin 6}
    (hs : 0 < (chartPointOfDesign D).chart pole pole)
    (hs1 : (chartPointOfDesign D).chart pole pole < 1) {cover pair : Finset (Fin 6)}
    (hcard : cover.card = 3) (hpcard : pair.card = 2) (hpole : pole ∉ pair)
    (hcoverDef : (selectionBlock (deadPoleGap (chartPointOfDesign D) pole) cover).PosDef)
    (hpairDef : (selectionBlock (deadPoleGap (chartPointOfDesign D) pole) pair).PosDef)
    (hineq : D.weight pole * poleLeverage (chartPointOfDesign D) pole cover
      + (1 - D.weight pole) * poleLeverage (chartPointOfDesign D) pole pair ≤ 1) :
    HasDominatingSubset D := by
  rcases chartDominates_or_of_poleLeverage (chartPointOfDesign D) hs hs1 hpole hcoverDef hpairDef
      hineq with hdom | hdom
  · exact ⟨cover, hcard, (dominates_iff_chartDominates D cover hcard).mpr hdom⟩
  · have hinsert : (insert pole pair).card = 3 := by
      rw [Finset.card_insert_of_notMem hpole, hpcard]
    exact ⟨insert pole pair, hinsert,
      (dominates_iff_chartDominates D (insert pole pair) hinsert).mpr hdom⟩

/-- **THE REDUCTION.**  The pole leverage cover gives the cell `(6,3)`.  At a design with a pole
`0 < P_xx < 1`, the proof uses the cover at that pole.  A design with no such pole has three
labels with `P_xx = 1`, and these three labels dominate. -/
theorem gtzWeighted_six_three_of_poleLeverageCover (hcover : PoleLeverageCover) :
    GtzWeighted 6 3 := by
  intro D
  by_cases hinterior : ∃ pole, 0 < (chartPointOfDesign D).chart pole pole
      ∧ (chartPointOfDesign D).chart pole pole < 1
  · obtain ⟨pole, hs, hs1⟩ := hinterior
    obtain ⟨selected, hcard, hdom⟩ :=
      exists_chartDominates_of_poleLeverageCoverAt _ hs hs1 (hcover D pole hs hs1)
    exact ⟨selected, hcard, (dominates_iff_chartDominates D selected hcard).mpr hdom⟩
  · push Not at hinterior
    obtain ⟨selected, hcard, hdom⟩ :=
      exists_chartDominates_of_no_interior_pole (chartPointOfDesign D) hinterior
    exact ⟨selected, hcard, (dominates_iff_chartDominates D selected hcard).mpr hdom⟩

/-- The positive definite form of the cover gives the cell `(6,3)`. -/
theorem gtzWeighted_six_three_of_poleLeverageCoverDefinite
    (hdefinite : PoleLeverageCoverDefinite) : GtzWeighted 6 3 :=
  gtzWeighted_six_three_of_poleLeverageCover (poleLeverageCover_of_definite hdefinite)

/-! ## 6. The converse: the pole family -/

section FamilyVector

variable {size rank : ℕ}

/-- **The unit pole direction** `ĥ`: the pole direction with the pole entry zero.  It is a unit
vector in the kernel of the deflated chart (`Gtz.poleUnitDirection_dotProduct_self`,
`Gtz.deflatedChartMatrix_mulVec_poleUnitDirection`). -/
noncomputable def poleUnitDirection (point : ChartPoint size rank) (pole : Fin size) :
    Fin size → ℝ :=
  poleDirection point pole - poleDirection point pole pole • Pi.single pole (1 : ℝ)

/-- **The pole family vector** `u = √(1 - s') ĥ + √s' e_x` at the level `s'`. -/
noncomputable def poleFamilyVector (point : ChartPoint size rank) (pole : Fin size) (level : ℝ) :
    Fin size → ℝ :=
  Real.sqrt (1 - level) • poleUnitDirection point pole + Real.sqrt level • Pi.single pole (1 : ℝ)

variable (point : ChartPoint size rank) {pole : Fin size}

/-- The unit pole direction is zero at the pole. -/
theorem poleUnitDirection_apply_pole : poleUnitDirection point pole pole = 0 := by
  simp only [poleUnitDirection, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
    mul_one, sub_self]

/-- If a probe is zero at the pole, the unit pole direction and the pole direction have the same
dot product with the probe. -/
theorem poleUnitDirection_dotProduct {probe : Fin size → ℝ} (hprobe : probe pole = 0) :
    poleUnitDirection point pole ⬝ᵥ probe = poleDirection point pole ⬝ᵥ probe := by
  rw [poleUnitDirection, sub_dotProduct, smul_dotProduct, single_dotProduct, hprobe, mul_zero,
    smul_zero, sub_zero]

/-- The product of the deflated chart and the unit vector of the pole is zero. -/
theorem deflatedChartMatrix_mulVec_single (hs : 0 < point.chart pole pole) :
    deflatedChartMatrix point pole *ᵥ Pi.single pole (1 : ℝ) = 0 := by
  funext atomIndex
  rw [Matrix.mulVec_single_one]
  exact deflatedChartMatrix_column_eq_zero point hs.ne' atomIndex

/-- The product of the deflated chart and the pole column `P e_x` is zero. -/
theorem deflatedChartMatrix_mulVec_column (hs : 0 < point.chart pole pole) :
    deflatedChartMatrix point pole *ᵥ chartPointColumn point pole = 0 := by
  rw [deflatedChartMatrix, Matrix.sub_mulVec, Matrix.smul_mulVec, vecMulVec_mulVec_eq,
    chartPointColumn_dotProduct_self, chartPoint_mulVec_column, smul_smul,
    inv_mul_cancel₀ hs.ne', one_smul, sub_self]

/-- The product of the deflated chart and the unit pole direction is zero. -/
theorem deflatedChartMatrix_mulVec_poleUnitDirection (hs : 0 < point.chart pole pole) :
    deflatedChartMatrix point pole *ᵥ poleUnitDirection point pole = 0 := by
  rw [poleUnitDirection, Matrix.mulVec_sub, Matrix.mulVec_smul,
    deflatedChartMatrix_mulVec_single point hs, smul_zero, sub_zero, poleDirection,
    Matrix.mulVec_smul, deflatedChartMatrix_mulVec_column point hs, smul_zero]

/-- The unit pole direction is a unit vector: `ĥ ⬝ ĥ = (s - s^2) / σ^2 = 1`. -/
theorem poleUnitDirection_dotProduct_self (hs : 0 < point.chart pole pole)
    (hs1 : point.chart pole pole < 1) :
    poleUnitDirection point pole ⬝ᵥ poleUnitDirection point pole = 1 := by
  have hsq := poleScale_sq point hs hs1
  have hscale := (poleScale_pos point hs hs1).ne'
  have hnorm := chartPointColumn_dotProduct_self point pole
  rw [poleUnitDirection_dotProduct point (poleUnitDirection_apply_pole point)]
  simp only [poleUnitDirection, poleDirection, dotProduct_sub, dotProduct_smul, smul_dotProduct,
    dotProduct_single, Pi.smul_apply, smul_eq_mul, mul_one, hnorm]
  simp only [chartPointColumn]
  field_simp
  linear_combination -hsq

/-- The pole family vector is `√s'` at the pole. -/
theorem poleFamilyVector_apply_pole (level : ℝ) :
    poleFamilyVector point pole level pole = Real.sqrt level := by
  simp only [poleFamilyVector, Pi.add_apply, Pi.smul_apply, poleUnitDirection_apply_pole,
    Pi.single_eq_same, smul_eq_mul, mul_zero, mul_one, zero_add]

/-- If a probe `z` is zero at the pole, then `u ⬝ z = √(1 - s') (h ⬝ z)`. -/
theorem poleFamilyVector_dotProduct (level : ℝ) {probe : Fin size → ℝ} (hprobe : probe pole = 0) :
    poleFamilyVector point pole level ⬝ᵥ probe
      = Real.sqrt (1 - level) * (poleDirection point pole ⬝ᵥ probe) := by
  rw [poleFamilyVector, add_dotProduct, smul_dotProduct, smul_dotProduct, single_dotProduct,
    hprobe, mul_zero, smul_zero, add_zero, poleUnitDirection_dotProduct point hprobe, smul_eq_mul]

/-- The product of the deflated chart and the pole family vector is zero. -/
theorem deflatedChartMatrix_mulVec_poleFamilyVector (hs : 0 < point.chart pole pole)
    (level : ℝ) : deflatedChartMatrix point pole *ᵥ poleFamilyVector point pole level = 0 := by
  rw [poleFamilyVector, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    deflatedChartMatrix_mulVec_poleUnitDirection point hs,
    deflatedChartMatrix_mulVec_single point hs, smul_zero, smul_zero, add_zero]

/-- The pole family vector is a unit vector for `0 ≤ s' ≤ 1`. -/
theorem poleFamilyVector_dotProduct_self (hs : 0 < point.chart pole pole)
    (hs1 : point.chart pole pole < 1) {level : ℝ} (h0 : 0 ≤ level) (h1 : level ≤ 1) :
    poleFamilyVector point pole level ⬝ᵥ poleFamilyVector point pole level = 1 := by
  have hunit := poleUnitDirection_dotProduct_self point hs hs1
  have hpole := poleUnitDirection_apply_pole point (pole := pole)
  have hcomp := Real.mul_self_sqrt (show (0 : ℝ) ≤ 1 - level by linarith)
  have hroot := Real.mul_self_sqrt h0
  simp only [poleFamilyVector, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    single_dotProduct, dotProduct_single, hunit, Pi.add_apply, Pi.smul_apply, hpole,
    Pi.single_eq_same, smul_eq_mul]
  linear_combination hcomp + hroot

end FamilyVector

section FamilyPoint

variable {size rank : ℕ}

/-- **THE POLE FAMILY.**  The chart `Q + u uᵀ` with the weights of the point, at a level `s'` in
`[0, 1]`.  It is a chart point of the same rank, because `Q` has the rank `rank` and `u` is a unit
vector in the kernel of `Q`.  Its pole entry is `s'` (`Gtz.poleFamilyPoint_chart_pole`).  On the
labels other than the pole, its dead-pole data are the data of the point
(`Gtz.poleFamilyPoint_transport`).  At `s' = s` the member is the point (by hand, not in Lean). -/
noncomputable def poleFamilyPoint (point : ChartPoint size (rank + 1)) (pole : Fin size)
    (hs : 0 < point.chart pole pole) (hs1 : point.chart pole pole < 1) (level : ℝ)
    (h0 : 0 ≤ level) (h1 : level ≤ 1) : ChartPoint size (rank + 1) where
  chart := deflatedChartMatrix point pole
    + vecMulVec (poleFamilyVector point pole level) (poleFamilyVector point pole level)
  weight := point.weight
  isSymmetric := by
    rw [Matrix.transpose_add, deflatedChartMatrix_transpose, Matrix.transpose_vecMulVec]
  isIdempotent := by
    have hkernel := deflatedChartMatrix_mulVec_poleFamilyVector point hs level
    have hkernelT : (deflatedChartMatrix point pole)ᵀ *ᵥ poleFamilyVector point pole level = 0 := by
      rw [deflatedChartMatrix_transpose]
      exact hkernel
    have hnorm := poleFamilyVector_dotProduct_self point hs hs1 h0 h1
    rw [add_mul, mul_add, mul_add, deflatedChartMatrix_mul_self point hs.ne', matrix_mul_vecMulVec,
      hkernel, vecMulVec_mul_matrix, hkernelT, Matrix.vecMulVec_mul_vecMulVec, hnorm, one_smul,
      Matrix.zero_vecMulVec, Matrix.vecMulVec_zero, add_zero, zero_add]
  hasTraceRank := by
    rw [Matrix.trace_add, trace_deflatedChartMatrix point hs.ne', Matrix.trace_vecMulVec,
      poleFamilyVector_dotProduct_self point hs hs1 h0 h1]
    ring
  weight_nonneg := point.weight_nonneg
  weight_sum_one := point.weight_sum_one

variable (point : ChartPoint size (rank + 1)) {pole : Fin size}
  (hs : 0 < point.chart pole pole) (hs1 : point.chart pole pole < 1)

/-- The chart gap of a member of the pole family. -/
theorem chartPointGap_poleFamilyPoint {level : ℝ} (h0 : 0 ≤ level) (h1 : level ≤ 1) :
    chartPointGap (poleFamilyPoint point pole hs hs1 level h0 h1)
      = deflatedChartMatrix point pole
        + vecMulVec (poleFamilyVector point pole level) (poleFamilyVector point pole level)
        - Matrix.diagonal point.weight := rfl

/-- The pole entry of a member of the pole family is its level. -/
theorem poleFamilyPoint_chart_pole {level : ℝ} (h0 : 0 ≤ level) (h1 : level ≤ 1) :
    (poleFamilyPoint point pole hs hs1 level h0 h1).chart pole pole = level := by
  show (deflatedChartMatrix point pole
      + vecMulVec (poleFamilyVector point pole level) (poleFamilyVector point pole level))
        pole pole = level
  rw [Matrix.add_apply, Matrix.vecMulVec_apply, poleFamilyVector_apply_pole,
    deflatedChartMatrix_column_eq_zero point hs.ne' pole, zero_add, Real.mul_self_sqrt h0]

/-- The pole column of a member of the pole family is `√s' u`. -/
theorem chartPointColumn_poleFamilyPoint {level : ℝ} (h0 : 0 ≤ level) (h1 : level ≤ 1) :
    chartPointColumn (poleFamilyPoint point pole hs hs1 level h0 h1) pole
      = Real.sqrt level • poleFamilyVector point pole level := by
  funext atomIndex
  show (deflatedChartMatrix point pole
      + vecMulVec (poleFamilyVector point pole level) (poleFamilyVector point pole level))
        atomIndex pole = _
  rw [Matrix.add_apply, Matrix.vecMulVec_apply, poleFamilyVector_apply_pole,
    deflatedChartMatrix_column_eq_zero point hs.ne' atomIndex, zero_add, Pi.smul_apply,
    smul_eq_mul, mul_comm]

/-- **THE TRANSPORT.**  For `0 < s' < 1` and a probe that is zero at the pole, the member of the
pole family at the level `s'` has the same pairing with the pole direction and the same form of the
dead-pole block as the point. -/
theorem poleFamilyPoint_transport {level : ℝ} (h0 : 0 < level) (h1 : level < 1)
    {probe : Fin size → ℝ} (hprobe : probe pole = 0) :
    poleDirection (poleFamilyPoint point pole hs hs1 level h0.le h1.le) pole ⬝ᵥ probe
        = poleDirection point pole ⬝ᵥ probe
      ∧ probe ⬝ᵥ (deadPoleGap (poleFamilyPoint point pole hs hs1 level h0.le h1.le) pole *ᵥ probe)
        = probe ⬝ᵥ (deadPoleGap point pole *ᵥ probe) := by
  have hlevel := poleFamilyPoint_chart_pole point hs hs1 h0.le h1.le
  have hsm : 0 < (poleFamilyPoint point pole hs hs1 level h0.le h1.le).chart pole pole := by
    rw [hlevel]
    exact h0
  have hsm1 : (poleFamilyPoint point pole hs hs1 level h0.le h1.le).chart pole pole < 1 := by
    rw [hlevel]
    exact h1
  have hroot := Real.sqrt_pos.mpr h0
  have hrootComp := Real.sqrt_pos.mpr (show (0 : ℝ) < 1 - level by linarith)
  have hscale : poleScale (poleFamilyPoint point pole hs hs1 level h0.le h1.le) pole
      = Real.sqrt level * Real.sqrt (1 - level) := by
    rw [poleScale, hlevel, Real.sqrt_mul h0.le]
  have hdir : poleDirection (poleFamilyPoint point pole hs hs1 level h0.le h1.le) pole ⬝ᵥ probe
      = poleDirection point pole ⬝ᵥ probe := by
    rw [poleDirection, chartPointColumn_poleFamilyPoint point hs hs1 h0.le h1.le, hscale,
      smul_dotProduct, smul_dotProduct, poleFamilyVector_dotProduct point level hprobe,
      smul_eq_mul, smul_eq_mul]
    field_simp
  refine ⟨hdir, ?_⟩
  have hmemberGap := dotProduct_chartPointGap_eq_deadPole
    (poleFamilyPoint point pole hs hs1 level h0.le h1.le) hsm hsm1 probe
  rw [hlevel, hdir, chartPointGap_poleFamilyPoint, Matrix.sub_mulVec, Matrix.add_mulVec,
    dotProduct_sub, dotProduct_add, dotProduct_vecMulVec_mulVec,
    poleFamilyVector_dotProduct point level hprobe, mul_pow,
    Real.sq_sqrt (show (0 : ℝ) ≤ 1 - level by linarith)] at hmemberGap
  have hgapPoint : probe ⬝ᵥ (deadPoleGap point pole *ᵥ probe)
      = probe ⬝ᵥ (deflatedChartMatrix point pole *ᵥ probe)
        + (poleDirection point pole ⬝ᵥ probe) ^ 2
        - probe ⬝ᵥ (Matrix.diagonal point.weight *ᵥ probe) := by
    rw [deadPoleGap, Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_sub, dotProduct_add,
      dotProduct_vecMulVec_mulVec]
  rw [hgapPoint]
  linarith

/-- **Leverage bounds are the same along the pole family**, on each selection with no pole. -/
theorem leverageBound_poleFamilyPoint_iff {level : ℝ} (h0 : 0 < level) (h1 : level < 1)
    {selected : Finset (Fin size)} (hpole : pole ∉ selected) {bound : ℝ} :
    LeverageBound (deadPoleGap (poleFamilyPoint point pole hs hs1 level h0.le h1.le) pole)
        (poleDirection (poleFamilyPoint point pole hs hs1 level h0.le h1.le) pole) selected bound
      ↔ LeverageBound (deadPoleGap point pole) (poleDirection point pole) selected bound := by
  constructor
  · intro hlev probe hsupport
    obtain ⟨hdir, hform⟩ := poleFamilyPoint_transport point hs hs1 h0 h1 (hsupport pole hpole)
    rw [← hdir, ← hform]
    exact hlev probe hsupport
  · intro hlev probe hsupport
    obtain ⟨hdir, hform⟩ := poleFamilyPoint_transport point hs hs1 h0 h1 (hsupport pole hpole)
    rw [hdir, hform]
    exact hlev probe hsupport

end FamilyPoint

/-! ## 7. The least leverage bound -/

section Least

variable {ambient : ℕ} {form : Matrix (Fin ambient) (Fin ambient) ℝ}
  {direction : Fin ambient → ℝ} {selected : Finset (Fin ambient)}

/-- **The minimum leverage bound** of a vector on a selection: the infimum of the nonnegative
leverage bounds.  If there is a nonnegative leverage bound, the infimum is a leverage bound
(`Gtz.leverageBound_leastLeverageBound`).  At a positive definite block it is the leverage
(`Gtz.leastLeverageBound_eq_selectionLeverage`). -/
noncomputable def leastLeverageBound (form : Matrix (Fin ambient) (Fin ambient) ℝ)
    (direction : Fin ambient → ℝ) (selected : Finset (Fin ambient)) : ℝ :=
  sInf {bound : ℝ | 0 ≤ bound ∧ LeverageBound form direction selected bound}

/-- The closure step for one probe.  If each number more than `least` has a smaller bound, then
`least` is a bound. -/
theorem le_mul_of_forall_lt_exists_le {square value least firstBound : ℝ} (hvalue : 0 ≤ value)
    (hfirst : square ≤ firstBound * value)
    (hall : ∀ upper, least < upper → ∃ bound, bound < upper ∧ square ≤ bound * value) :
    square ≤ least * value := by
  by_contra hlt
  push Not at hlt
  rcases hvalue.eq_or_lt with hzero | hpos
  · rw [← hzero, mul_zero] at hfirst hlt
    linarith
  · have hratio : least < square / value := by
      rw [lt_div_iff₀ hpos]
      exact hlt
    obtain ⟨bound, hboundLt, hbound⟩ := hall ((least + square / value) / 2) (by linarith)
    have hmid : (least + square / value) / 2 * value = (least * value + square) / 2 := by
      rw [div_mul_eq_mul_div, add_mul, div_mul_cancel₀ _ hpos.ne']
    have hstep := mul_lt_mul_of_pos_right hboundLt hpos
    linarith

/-- The minimum leverage bound is nonnegative. -/
theorem leastLeverageBound_nonneg
    (hfeasible : ∃ bound, 0 ≤ bound ∧ LeverageBound form direction selected bound) :
    0 ≤ leastLeverageBound form direction selected :=
  le_csInf hfeasible fun _ hbound => hbound.1

/-- **The minimum leverage bound is a leverage bound.** -/
theorem leverageBound_leastLeverageBound
    (hfeasible : ∃ bound, 0 ≤ bound ∧ LeverageBound form direction selected bound) :
    LeverageBound form direction selected (leastLeverageBound form direction selected) := by
  obtain ⟨firstBound, hfirst, hfirstLev⟩ := hfeasible
  intro probe hsupport
  obtain ⟨hnonneg, hfirstBound⟩ := hfirstLev probe hsupport
  refine ⟨hnonneg, le_mul_of_forall_lt_exists_le hnonneg hfirstBound fun upper hupper => ?_⟩
  obtain ⟨bound, ⟨_, hboundLev⟩, hboundLt⟩ :=
    exists_lt_of_csInf_lt
      (s := {bound : ℝ | 0 ≤ bound ∧ LeverageBound form direction selected bound})
      ⟨firstBound, hfirst, hfirstLev⟩ hupper
  exact ⟨bound, hboundLt, (hboundLev probe hsupport).2⟩

/-- **A nonnegative number is a leverage bound if and only if it is not less than the minimum
leverage bound.** -/
theorem leverageBound_iff_leastLeverageBound_le
    (hfeasible : ∃ bound, 0 ≤ bound ∧ LeverageBound form direction selected bound) {bound : ℝ}
    (hbound : 0 ≤ bound) :
    LeverageBound form direction selected bound
      ↔ leastLeverageBound form direction selected ≤ bound :=
  ⟨fun hlev => by
      unfold leastLeverageBound
      refine csInf_le ?_ ?_
      · exact ⟨0, fun _ hmem => hmem.1⟩
      · exact ⟨hbound, hlev⟩,
    fun hle => (leverageBound_leastLeverageBound hfeasible).mono hle⟩

/-- At a positive definite block the minimum leverage bound is the leverage `h_Sᵀ N_SS⁻¹ h_S`. -/
theorem leastLeverageBound_eq_selectionLeverage (hdef : (selectionBlock form selected).PosDef) :
    leastLeverageBound form direction selected = selectionLeverage form direction selected := by
  have hnonneg := selectionLeverage_nonneg (direction := direction) hdef
  have hself : LeverageBound form direction selected (selectionLeverage form direction selected) :=
    (leverageBound_iff_selectionLeverage_le hdef hnonneg).mpr le_rfl
  have hfeasible : ∃ bound, 0 ≤ bound ∧ LeverageBound form direction selected bound :=
    ⟨_, hnonneg, hself⟩
  refine le_antisymm ((leverageBound_iff_leastLeverageBound_le hfeasible hnonneg).mp hself) ?_
  exact (leverageBound_iff_selectionLeverage_le hdef (leastLeverageBound_nonneg hfeasible)).mp
    (leverageBound_leastLeverageBound hfeasible)

end Least

/-! ## 8. The converse at one pole, and the equivalence -/

section Converse

/-- **THE ONE-DIMENSIONAL STEP.**  Let `form` be a form, `direction` a vector, `pole` a label and
`t` a weight with `0 < t < 1`.  The hypothesis is about each level `s'` in `(0, 1)`.  At that level,
a selection of `coverCard` labels with no pole has the leverage bound `1/s'`.  Or a selection of
`pairCard` labels with no pole has `t ≤ s'` and the leverage bound `(s' - t) / (s' (1 - t))`.
Then the leverage cover is true.  A selection of `coverCard` labels with no pole has a bound
`a ≥ 0`.  And `a ≤ 1`, or a selection of `pairCard` labels with no pole has a bound `b ≥ 0` with
`t a + (1 - t) b ≤ 1`.

The proof uses the minimum leverage bounds.  `G` is the minimum over the selections of
`coverCard` labels, and `H` is the minimum over the selections of `pairCard` labels.  If the cover
is false, then `G > 1` and `t G + (1 - t) H > 1`.  Then the hypothesis is false at the level
`s' = 1 / G'`, with `max(1, (1 - (1 - t) H) / t) < G' < G`.  If no selection has a bound, the
proof uses the level `t / 2` or the level `2 / (1 + G)`. -/
theorem leverageCover_of_forall_level {ambient coverCard pairCard : ℕ}
    {form : Matrix (Fin ambient) (Fin ambient) ℝ} {direction : Fin ambient → ℝ}
    {pole : Fin ambient} {weight : ℝ} (ht0 : 0 < weight) (ht1 : weight < 1)
    (hcovered : ∀ level : ℝ, 0 < level → level < 1 →
      (∃ cover : Finset (Fin ambient), cover.card = coverCard ∧ pole ∉ cover ∧
          LeverageBound form direction cover level⁻¹) ∨
        (∃ pair : Finset (Fin ambient), pair.card = pairCard ∧ pole ∉ pair ∧ weight ≤ level ∧
          LeverageBound form direction pair ((level - weight) / (level * (1 - weight))))) :
    ∃ cover : Finset (Fin ambient), cover.card = coverCard ∧ pole ∉ cover ∧
      ∃ coverBound : ℝ, 0 ≤ coverBound ∧ LeverageBound form direction cover coverBound ∧
        (coverBound ≤ 1 ∨
          ∃ pair : Finset (Fin ambient), pair.card = pairCard ∧ pole ∉ pair ∧
            ∃ pairBound : ℝ, 0 ≤ pairBound ∧ LeverageBound form direction pair pairBound ∧
              weight * coverBound + (1 - weight) * pairBound ≤ 1) := by
  classical
  by_contra hnot
  have hcoverGt : ∀ cover : Finset (Fin ambient), cover.card = coverCard → pole ∉ cover →
      ∀ bound : ℝ, 0 ≤ bound → LeverageBound form direction cover bound → 1 < bound := by
    intro cover hcard hpole bound hbound hlev
    by_contra hle
    push Not at hle
    exact hnot ⟨cover, hcard, hpole, bound, hbound, hlev, Or.inl hle⟩
  have hpairGt : ∀ cover : Finset (Fin ambient), cover.card = coverCard → pole ∉ cover →
      ∀ bound : ℝ, 0 ≤ bound → LeverageBound form direction cover bound →
      ∀ pair : Finset (Fin ambient), pair.card = pairCard → pole ∉ pair →
      ∀ pairBound : ℝ, 0 ≤ pairBound → LeverageBound form direction pair pairBound →
      1 < weight * bound + (1 - weight) * pairBound := by
    intro cover hcard hpole bound hbound hlev pair hpcard hppole pairBound hpairBound hplev
    by_contra hle
    push Not at hle
    exact hnot ⟨cover, hcard, hpole, bound, hbound, hlev,
      Or.inr ⟨pair, hpcard, hppole, pairBound, hpairBound, hplev, hle⟩⟩
  -- The selections with a nonnegative leverage bound.
  let feasibleCovers : Finset (Finset (Fin ambient)) := Finset.univ.filter fun cover =>
    cover.card = coverCard ∧ pole ∉ cover ∧
      ∃ bound : ℝ, 0 ≤ bound ∧ LeverageBound form direction cover bound
  let feasiblePairs : Finset (Finset (Fin ambient)) := Finset.univ.filter fun pair =>
    pair.card = pairCard ∧ pole ∉ pair ∧
      ∃ bound : ℝ, 0 ≤ bound ∧ LeverageBound form direction pair bound
  have hcoverMem : ∀ cover : Finset (Fin ambient), cover.card = coverCard → pole ∉ cover →
      ∀ bound : ℝ, 0 ≤ bound → LeverageBound form direction cover bound →
      cover ∈ feasibleCovers ∧ leastLeverageBound form direction cover ≤ bound := by
    intro cover hcard hpole bound hbound hlev
    have hfeasible : ∃ bound, 0 ≤ bound ∧ LeverageBound form direction cover bound :=
      ⟨bound, hbound, hlev⟩
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard, hpole, hfeasible⟩,
      (leverageBound_iff_leastLeverageBound_le hfeasible hbound).mp hlev⟩
  have hpairMem : ∀ pair : Finset (Fin ambient), pair.card = pairCard → pole ∉ pair →
      ∀ bound : ℝ, 0 ≤ bound → LeverageBound form direction pair bound →
      pair ∈ feasiblePairs ∧ leastLeverageBound form direction pair ≤ bound := by
    intro pair hcard hpole bound hbound hlev
    have hfeasible : ∃ bound, 0 ≤ bound ∧ LeverageBound form direction pair bound :=
      ⟨bound, hbound, hlev⟩
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard, hpole, hfeasible⟩,
      (leverageBound_iff_leastLeverageBound_le hfeasible hbound).mp hlev⟩
  have hcoverLeast : ∀ cover ∈ feasibleCovers, cover.card = coverCard ∧ pole ∉ cover ∧
      0 ≤ leastLeverageBound form direction cover ∧
      LeverageBound form direction cover (leastLeverageBound form direction cover) := by
    intro cover hmem
    obtain ⟨_, hcard, hpole, hfeasible⟩ := Finset.mem_filter.mp hmem
    exact ⟨hcard, hpole, leastLeverageBound_nonneg hfeasible,
      leverageBound_leastLeverageBound hfeasible⟩
  have hpairLeast : ∀ pair ∈ feasiblePairs, pair.card = pairCard ∧ pole ∉ pair ∧
      0 ≤ leastLeverageBound form direction pair ∧
      LeverageBound form direction pair (leastLeverageBound form direction pair) := by
    intro pair hmem
    obtain ⟨_, hcard, hpole, hfeasible⟩ := Finset.mem_filter.mp hmem
    exact ⟨hcard, hpole, leastLeverageBound_nonneg hfeasible,
      leverageBound_leastLeverageBound hfeasible⟩
  have hlevelBound : ∀ level : ℝ, 0 < level → weight ≤ level →
      0 ≤ (level - weight) / (level * (1 - weight)) := fun level h0 hle =>
    div_nonneg (by linarith) (mul_nonneg h0.le (by linarith))
  rcases feasibleCovers.eq_empty_or_nonempty with hnoCover | hsomeCover
  · -- No selection of `coverCard` labels has a bound.  The hypothesis is false at `t / 2`.
    rcases hcovered (weight / 2) (by positivity) (by linarith) with
      ⟨cover, hcard, hpole, hlev⟩ | ⟨_, _, _, hle, _⟩
    · have hmem := (hcoverMem cover hcard hpole _ (inv_nonneg.mpr (by positivity)) hlev).1
      rw [hnoCover] at hmem
      exact Finset.notMem_empty _ hmem
    · linarith
  · obtain ⟨cover0, hcover0, hmin0⟩ :=
      feasibleCovers.exists_min_image (leastLeverageBound form direction) hsomeCover
    obtain ⟨hcard0, hpole0, hleast0, hlev0⟩ := hcoverLeast cover0 hcover0
    have hgt0 := hcoverGt cover0 hcard0 hpole0 _ hleast0 hlev0
    have hcoverFail : ∀ target : ℝ, target < leastLeverageBound form direction cover0 →
        0 ≤ target → ∀ cover : Finset (Fin ambient), cover.card = coverCard → pole ∉ cover →
        ¬ LeverageBound form direction cover target := by
      intro target hlt hnonneg cover hcard hpole hlev
      obtain ⟨hmem, hle⟩ := hcoverMem cover hcard hpole target hnonneg hlev
      have hmin := hmin0 cover hmem
      linarith
    rcases feasiblePairs.eq_empty_or_nonempty with hnoPair | hsomePair
    · -- No selection of `pairCard` labels has a bound.  The hypothesis is false at
      -- the level `2 / (1 + G)`.
      have htarget1 : 1 < (1 + leastLeverageBound form direction cover0) / 2 := by linarith
      have htargetLt : (1 + leastLeverageBound form direction cover0) / 2
          < leastLeverageBound form direction cover0 := by linarith
      have htargetPos : 0 < (1 + leastLeverageBound form direction cover0) / 2 := by linarith
      rcases hcovered _ (inv_pos.mpr htargetPos) (inv_lt_one_of_one_lt₀ htarget1) with
        ⟨cover, hcard, hpole, hlev⟩ | ⟨pair, hpcard, hppole, hle, hplev⟩
      · rw [inv_inv] at hlev
        exact hcoverFail _ htargetLt htargetPos.le cover hcard hpole hlev
      · have hmem := (hpairMem pair hpcard hppole _
          (hlevelBound _ (inv_pos.mpr htargetPos) hle) hplev).1
        rw [hnoPair] at hmem
        exact Finset.notMem_empty _ hmem
    · obtain ⟨pair0, hpair0, hminPair⟩ :=
        feasiblePairs.exists_min_image (leastLeverageBound form direction) hsomePair
      obtain ⟨hpcard0, hppole0, hpleast0, hplev0⟩ := hpairLeast pair0 hpair0
      have hcross := hpairGt cover0 hcard0 hpole0 _ hleast0 hlev0 pair0 hpcard0 hppole0 _
        hpleast0 hplev0
      have hratioLt : (1 - (1 - weight) * leastLeverageBound form direction pair0) / weight
          < leastLeverageBound form direction cover0 := by
        rw [div_lt_iff₀ ht0]
        linarith
      have hfloorLt : max 1 ((1 - (1 - weight) * leastLeverageBound form direction pair0) / weight)
          < leastLeverageBound form direction cover0 := max_lt hgt0 hratioLt
      set floor := max 1 ((1 - (1 - weight) * leastLeverageBound form direction pair0) / weight)
        with hfloor
      set target := (floor + leastLeverageBound form direction cover0) / 2 with htarget
      have htargetFloor : floor < target := by linarith
      have htargetLt : target < leastLeverageBound form direction cover0 := by linarith
      have htarget1 : 1 < target := lt_of_le_of_lt (le_max_left _ _) htargetFloor
      have htargetRatio : (1 - (1 - weight) * leastLeverageBound form direction pair0) / weight
          < target := lt_of_le_of_lt (le_max_right _ _) htargetFloor
      have htargetPos : 0 < target := by linarith
      rcases hcovered target⁻¹ (inv_pos.mpr htargetPos) (inv_lt_one_of_one_lt₀ htarget1) with
        ⟨cover, hcard, hpole, hlev⟩ | ⟨pair, hpcard, hppole, hle, hplev⟩
      · rw [inv_inv] at hlev
        exact hcoverFail target htargetLt htargetPos.le cover hcard hpole hlev
      · obtain ⟨hmem, hleastLe⟩ := hpairMem pair hpcard hppole _
          (hlevelBound _ (inv_pos.mpr htargetPos) hle) hplev
        have hminLe := hminPair pair hmem
        have hpos : 0 < target⁻¹ * (1 - weight) := mul_pos (inv_pos.mpr htargetPos) (by linarith)
        rw [le_div_iff₀ hpos] at hleastLe
        have hcancel : target * target⁻¹ = 1 := mul_inv_cancel₀ htargetPos.ne'
        have hkey : leastLeverageBound form direction pair * (1 - weight)
            ≤ 1 - weight * target := by
          have hmul := mul_le_mul_of_nonneg_left hleastLe htargetPos.le
          calc leastLeverageBound form direction pair * (1 - weight)
              = target * (leastLeverageBound form direction pair * (target⁻¹ * (1 - weight))) := by
                rw [show target * (leastLeverageBound form direction pair
                      * (target⁻¹ * (1 - weight)))
                    = (target * target⁻¹) * (leastLeverageBound form direction pair
                      * (1 - weight)) by ring, hcancel, one_mul]
            _ ≤ target * (target⁻¹ - weight) := hmul
            _ = 1 - weight * target := by rw [mul_sub, hcancel]; ring
        rw [div_lt_iff₀ ht0] at htargetRatio
        nlinarith [mul_le_mul_of_nonneg_right hminLe (show 0 ≤ 1 - weight by linarith)]

/-- **The leverage form of "a triple dominates at the level `s'`".** -/
def PoleLevelCovered (point : ChartPoint 6 3) (pole : Fin 6) (level : ℝ) : Prop :=
  (∃ cover : Finset (Fin 6), cover.card = 3 ∧ pole ∉ cover ∧
      LeverageBound (deadPoleGap point pole) (poleDirection point pole) cover level⁻¹) ∨
    (∃ pair : Finset (Fin 6), pair.card = 2 ∧ pole ∉ pair ∧ point.weight pole ≤ level ∧
      LeverageBound (deadPoleGap point pole) (poleDirection point pole) pair
        ((level - point.weight pole) / (level * (1 - point.weight pole))))

/-- **If a triple dominates a member of the pole family, the leverage form at its level is true.**
The proof uses the two criteria at the member and the transport of the leverage bounds. -/
theorem poleLevelCovered_of_chartDominates (point : ChartPoint 6 3) {pole : Fin 6}
    (hs : 0 < point.chart pole pole) (hs1 : point.chart pole pole < 1) {level : ℝ}
    (h0 : 0 < level) (h1 : level < 1) {selected : Finset (Fin 6)} (hcard : selected.card = 3)
    (hdom : ChartDominates (poleFamilyPoint point pole hs hs1 level h0.le h1.le) selected) :
    PoleLevelCovered point pole level := by
  classical
  have hlevel := poleFamilyPoint_chart_pole point hs hs1 h0.le h1.le
  have hsm : 0 < (poleFamilyPoint point pole hs hs1 level h0.le h1.le).chart pole pole := by
    rw [hlevel]
    exact h0
  have hsm1 : (poleFamilyPoint point pole hs hs1 level h0.le h1.le).chart pole pole < 1 := by
    rw [hlevel]
    exact h1
  by_cases hpole : pole ∈ selected
  · right
    have hnot : pole ∉ selected.erase pole := Finset.notMem_erase pole selected
    rw [← Finset.insert_erase hpole] at hdom
    obtain ⟨hts, hlev⟩ := (chartDominates_insert_iff_leverageBound _ hsm hsm1 hnot).mp hdom
    rw [hlevel] at hts hlev
    refine ⟨selected.erase pole, ?_, hnot, hts, ?_⟩
    · rw [Finset.card_erase_of_mem hpole, hcard]
    · exact (leverageBound_poleFamilyPoint_iff point hs hs1 h0 h1 hnot).mp hlev
  · left
    have hlev := (chartDominates_iff_leverageBound _ hsm hsm1 selected).mp hdom
    rw [hlevel] at hlev
    exact ⟨selected, hcard, hpole,
      (leverageBound_poleFamilyPoint_iff point hs hs1 h0 h1 hpole).mp hlev⟩

/-- **THE CONVERSE AT ONE POLE.**  Let `0 < s < 1` and `0 < t_x < 1`.  If the pole leverage cover
is false at the pole, then no triple dominates a member of the pole family.  The member has the
same `Q`, `h` and weights, and a pole entry `s'` in `(0, 1)`. -/
theorem exists_poleFamilyPoint_not_chartDominates (point : ChartPoint 6 3) {pole : Fin 6}
    (hs : 0 < point.chart pole pole) (hs1 : point.chart pole pole < 1)
    (ht0 : 0 < point.weight pole) (ht1 : point.weight pole < 1)
    (hnot : ¬ PoleLeverageCoverAt point pole) :
    ∃ level : ℝ, ∃ h0 : 0 < level, ∃ h1 : level < 1, ∀ selected : Finset (Fin 6),
      selected.card = 3 →
        ¬ ChartDominates (poleFamilyPoint point pole hs hs1 level h0.le h1.le) selected := by
  by_contra hall
  push Not at hall
  exact hnot (leverageCover_of_forall_level ht0 ht1 fun level h0 h1 => by
    obtain ⟨selected, hcard, hdom⟩ := hall level h0 h1
    exact poleLevelCovered_of_chartDominates point hs hs1 h0 h1 hcard hdom)

/-- A weight of a weighted `(6,3)` design is less than one. -/
theorem weightedDesign_weight_lt_one (D : WeightedDesign 6 3) (pole : Fin 6) :
    D.weight pole < 1 := by
  obtain ⟨other, hother⟩ := exists_ne pole
  have hsplit := Finset.add_sum_erase Finset.univ D.weight (Finset.mem_univ pole)
  rw [D.weight_sum_one] at hsplit
  have hpos : 0 < ∑ index ∈ Finset.univ.erase pole, D.weight index :=
    Finset.sum_pos (fun index _ => D.weight_pos index)
      ⟨other, Finset.mem_erase.mpr ⟨hother, Finset.mem_univ other⟩⟩
  linarith

/-- **THE CONVERSE AT ONE DESIGN AND ONE POLE, DESIGN FORM.**  Let `x` be a pole of a weighted
`(6,3)` design with `0 < P_xx < 1`.  If the pole leverage cover is false at `x`, then there is a
weighted `(6,3)` design that no triple dominates.  Its chart point is a member of the pole
family. -/
theorem exists_design_not_hasDominatingSubset_of_not_poleLeverageCoverAt
    (D : WeightedDesign 6 3) {pole : Fin 6} (hs : 0 < (chartPointOfDesign D).chart pole pole)
    (hs1 : (chartPointOfDesign D).chart pole pole < 1)
    (hnot : ¬ PoleLeverageCoverAt (chartPointOfDesign D) pole) :
    ∃ level : ℝ, ∃ h0 : 0 < level, ∃ h1 : level < 1, ∃ familyDesign : WeightedDesign 6 3,
      chartPointOfDesign familyDesign
          = poleFamilyPoint (chartPointOfDesign D) pole hs hs1 level h0.le h1.le
        ∧ ¬ HasDominatingSubset familyDesign := by
  obtain ⟨level, h0, h1, hnone⟩ := exists_poleFamilyPoint_not_chartDominates _ hs hs1
    (D.weight_pos pole) (weightedDesign_weight_lt_one D pole) hnot
  obtain ⟨familyDesign, hfamily⟩ := chartPointHasDesign 6 3
    (poleFamilyPoint (chartPointOfDesign D) pole hs hs1 level h0.le h1.le)
    fun atomIndex => D.weight_pos atomIndex
  refine ⟨level, h0, h1, familyDesign, hfamily, ?_⟩
  rintro ⟨selected, hcard, hdominates⟩
  have hchart := (dominates_iff_chartDominates familyDesign selected hcard).mp hdominates
  rw [hfamily] at hchart
  exact hnone selected hcard hchart

/-- **THE CONVERSE.**  The cell `(6,3)` gives the pole leverage cover. -/
theorem poleLeverageCover_of_gtzWeighted (hweighted : GtzWeighted 6 3) : PoleLeverageCover := by
  intro D pole hs hs1
  by_contra hnot
  obtain ⟨level, h0, h1, familyDesign, _, hnone⟩ :=
    exists_design_not_hasDominatingSubset_of_not_poleLeverageCoverAt D hs hs1 hnot
  exact hnone (hweighted familyDesign)

/-- **THE EQUIVALENCE.**  The cell `(6,3)` is true if and only if the pole leverage cover is
true. -/
theorem gtzWeighted_six_three_iff_poleLeverageCover : GtzWeighted 6 3 ↔ PoleLeverageCover :=
  ⟨poleLeverageCover_of_gtzWeighted, gtzWeighted_six_three_of_poleLeverageCover⟩

end Converse

end Gtz
