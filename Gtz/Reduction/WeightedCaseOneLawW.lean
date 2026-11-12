/-
# Weighted Case I from the window law LAW-W

`Gtz.WeightedCaseOne` is open (`Gtz/Reduction/WeightedCaseOne.lean`).  This module gives the kernel
chain from the window law `Gtz.LawW` to the strict form `Gtz.WeightedCaseOneStrict`.  It does not
prove `Gtz.LawW`.

## Notation

`T` is a triple of the six atoms, and `Tᶜ` is its complement.  `S_C = subsetSum D C`.  The two gaps
are `A = S_T - 1` and `A' = S_{Tᶜ} - 1`.  For `c` in `T` and `d` in `Tᶜ` the pair `e_d` is `Tᶜ - d`.

* `Gtz.doubleGapDet D T c d` is `det (S_{c + e_d} - 1)`: the determinant of the gap of the double
  exchange.
* `Gtz.columnSide D T d` is `det (1 - S_{e_d})`.  The column `d` is valid if it is positive.
* `Gtz.rowSide D T c` is `det (S_{c + Tᶜ} - 1)`.  The row `c` is valid if it is positive.
* `Gtz.columnSurplus D T c d` is `X[c,d] = doubleGapDet / columnSide` on a valid column, and `-1` on
  the other columns.
* `Gtz.rowSurplus D T c d` is `Y[c,d] = ((1 - t_d) / t_d) * (doubleGapDet / rowSide)` on a valid row,
  and `-1` on the other rows.
* `Gtz.bestColumnSurplus D T c` is `x_c = max (-1, max_d X[c,d])`, and `Gtz.bestRowSurplus D T d` is
  `y_d = max (-1, max_c Y[c,d])`.
* The four certificate values: `Gtz.lawWPhiA = Σ_T t_c x_c`, `Gtz.lawWPhiOne = Σ_T x_c`,
  `Gtz.lawWPsiA = Σ_{Tᶜ} t_d y_d`, `Gtz.lawWPsiOne = Σ_{Tᶜ} y_d`.

These are the values `PHI_A`, `PHI_1`, `PSI_A`, `PSI_1` of the fork reports
`scratchpad/fakecrux/logs/fresh/forks/k1_pp_report.txt` (sections 1.1, 1.2, 3.2) and
`ca1_report.txt` (sections 3.5, 6).  The reports write them with the principal minors of the chart
gap `K = P - diag(t)`.  Section 7 of this module proves that the two forms agree.

## What is new in this module

* **Two planes of `ℝ³`.**  `Gtz.exists_common_combination`, and the inertia step on a plane that is
  a span: `Gtz.posSemidef_of_det_nonneg_of_pos_on_span`.
* **The positive plane of the complement gap.**  `Gtz.exists_positive_plane_compl_of_det_nonneg`:
  if `det A ≥ 0` and `T` does not dominate, `A'` is positive on a plane.
* **Soundness of one pair.**  `Gtz.dominates_doubleExchange_of_columnSide_pos` and
  `Gtz.dominates_doubleExchange_of_rowSide_pos`: on a valid column, or on a valid row, a nonnegative
  `doubleGapDet` gives a double exchange that dominates.  The surplus forms are
  `Gtz.dominates_doubleExchange_of_columnSurplus_nonneg` and
  `Gtz.dominates_doubleExchange_of_rowSurplus_nonneg`.
* **Soundness of the four values.**  `Gtz.exists_doubleExchange_of_lawWPhiA_nonneg`,
  `Gtz.exists_doubleExchange_of_lawWPhiOne_nonneg`, `Gtz.exists_doubleExchange_of_lawWPsiA_nonneg`,
  `Gtz.exists_doubleExchange_of_lawWPsiOne_nonneg`.  The side conditions are `det A ≥ 0` and
  "`T` does not dominate".  The condition "the column is valid" is a part of each value.
* **The window.**  `Gtz.InWeightedWindow`, the open window of `Gtz/Reduction/PinWeightLaw.lean`.
* **The law and the chain.**  `Gtz.LawW`, `Gtz.weightedCaseOneStrict_of_lawW`,
  `Gtz.WeightedCaseOneClosed`, `Gtz.weightedCaseOne_of_lawW`, `Gtz.gtzWeighted_six_three_of_lawW`.
* **The agreement with the reports.**  `Gtz.chartMinor_eq` is the identity of Sylvester for a
  principal minor of the chart gap.  `Gtz.columnSurplus_eq_chartMinor` and
  `Gtz.rowSurplus_eq_chartMinor` give the two surplus values in the form of the reports:
  `N[c,d] / (t_c side[d])` and `(1 - t_d) N[c,d] / (-Del[c])`.  `Gtz.columnSurplus_eq_columnForm`
  gives the column form `g_cᵀ Γ_d g_c - 1`.

## What is prior art

* The inertia lemmas of a symmetric `3 × 3` matrix: `Gtz.posSemidef_of_det_nonneg_of_pos_on_plane`,
  `Gtz.exists_negative_pair_of_not_posSemidef`, `Gtz.dotProduct_mulVec_eigen_combination`,
  `Gtz.eigen_combination_ne_zero`, `Gtz.exists_negative_plane_of_det_pos_of_not_posSemidef`.
* The inertia bound of a bisection: `Gtz.eq_zero_of_gapForm_nonpos_bisection`.
* The window: `Gtz.hasDominatingSubset_of_outside_weightedWindow`.  Section 5 is a corollary of it
  and of `Gtz.not_dominates_singleExchange_of_twoLow`.  The two theorems of section 5 come from the
  file `scratchpad/fakecrux/lean_unwired/WeightedCaseOneWindow.lean` of the agent CA1, with the same
  names.  Do not wire the two files together.
* The chain `Gtz.gtzWeighted_six_three_of_weightedCaseOne_of_someDeterminantNonneg`.

## What is open

* `Gtz.LawW` is OPEN.  The numerical record is in `ca1_report.txt`, section 6: no witness at 8062
  strict Case I end points in the open window.
* `Gtz.WeightedCaseOneClosed` is OPEN.  It is the case `det A = 0` of `Gtz.WeightedCaseOne`.  The
  reports have no numerical record for it.  For the cell `Gtz.GtzWeighted 6 3` the weaker statement
  `Gtz.WeightedBoundaryCell` is sufficient, and the cell gives that statement.
* `Gtz.WeightedSomeDeterminantNonneg` is OPEN (prior art, not a subject of this module).

## Field and weights

* Sections 1, 2, 3, 4 and 7 are field-blind.  The proofs use the Parseval identity and the law of
  inertia.  The same steps are valid for a Hermitian design.  Each statement holds at general
  weights.
* Section 5 is real-only.  `Gtz.hasDominatingSubset_of_outside_weightedWindow` uses the lower cells
  `Gtz.gtz_rank_two` and `Gtz.GtzWeighted 5 3`, which are false for Hermitian charts.
* `Gtz.LawW` is real-only as a law.  The record says that each of the four values is negative at
  the complex foil, and that the foil is in the open window (`ca1_report.txt`, section 3.5).

## One step that is not in Lean

The reports give `PSI` as the value `PHI` of the sharp dual design `Gtz.naimarkSharpDesign` with `T`
and `Tᶜ` interchanged.  This module uses the row form `Y[c,d] = (1 - t_d) N[c,d] / (-Del[c])` of
`k1_pp_report.txt`, section 1.1.  The equality of the two forms is the Jacobi identity of
complementary minors.  It is PROVED BY HAND in that report and it is not in Lean.  The soundness
proof of the row form uses no sharp dual design, and no transport lemma is necessary.
-/
import Mathlib
import Gtz.Reduction.WeightedCaseOne
import Gtz.Reduction.WeightedCaseOneCertificates
import Gtz.Reduction.PinWeightLaw

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

/-! ## 1. Two planes of `ℝ³` and the inertia step on a span -/

/-- **Two planes of `ℝ³` have a common vector.**  For four vectors `u`, `v`, `u'`, `v'` of `ℝ³`
there are four coefficients, not all zero, with `α u + β v = α' u' + β' v'`.  Four vectors of a
space of dimension three are linearly dependent. -/
theorem exists_common_combination (u v u' v' : Fin 3 → ℝ) :
    ∃ α β α' β' : ℝ, (α ≠ 0 ∨ β ≠ 0 ∨ α' ≠ 0 ∨ β' ≠ 0)
      ∧ α • u + β • v = α' • u' + β' • v' := by
  have hdep : ¬ LinearIndependent ℝ ![u, v, u', v'] := by
    intro hind
    have := hind.fintype_card_le_finrank
    simp at this
  obtain ⟨g, hg0, idx, hidx⟩ := Fintype.not_linearIndependent_iff.mp hdep
  simp only [Fin.sum_univ_four] at hg0
  have hg : g 0 • u + g 1 • v + g 2 • u' + g 3 • v' = 0 := hg0
  refine ⟨g 0, g 1, -g 2, -g 3, ?_, ?_⟩
  · by_contra hall
    push Not at hall
    have h0 : g 0 = 0 := hall.1
    have h1 : g 1 = 0 := hall.2.1
    have h2 : g 2 = 0 := by linarith [hall.2.2.1]
    have h3 : g 3 = 0 := by linarith [hall.2.2.2]
    fin_cases idx <;> simp_all
  · rw [neg_smul, neg_smul]
    linear_combination (norm := module) hg

/-- **The inertia step on a plane that is a span.**  Let a symmetric `3 × 3` matrix have a
nonnegative determinant.  Let its form be positive at each nonzero combination of two vectors `u`
and `v`.  Then the matrix is positive semidefinite.  If it is not, it has a plane of eigenvectors
on which the form is nonpositive, and the two planes have a common nonzero vector.  The form with
a normal vector in the place of the span is `Gtz.posSemidef_of_det_nonneg_of_pos_on_plane`. -/
theorem posSemidef_of_det_nonneg_of_pos_on_span {form : Matrix (Fin 3) (Fin 3) ℝ}
    (hherm : form.IsHermitian) (hdet : 0 ≤ form.det) {u v : Fin 3 → ℝ}
    (hplane : ∀ α β : ℝ, (α ≠ 0 ∨ β ≠ 0) →
      α • u + β • v ≠ 0 ∧ 0 < (α • u + β • v) ⬝ᵥ (form *ᵥ (α • u + β • v))) :
    form.PosSemidef := by
  by_contra hnot
  obtain ⟨i, j, hij, hi, hj⟩ := exists_negative_pair_of_not_posSemidef hherm hnot hdet
  obtain ⟨α, β, α', β', hcoeff, hsame⟩ := exists_common_combination u v
    (⇑(hherm.eigenvectorBasis i) : Fin 3 → ℝ) (⇑(hherm.eigenvectorBasis j) : Fin 3 → ℝ)
  have hvalue : (α • u + β • v) ⬝ᵥ (form *ᵥ (α • u + β • v))
      = hherm.eigenvalues i * α' ^ 2 + hherm.eigenvalues j * β' ^ 2 := by
    rw [hsame, dotProduct_mulVec_eigen_combination hherm hij]
  have hnonpos : hherm.eigenvalues i * α' ^ 2 + hherm.eigenvalues j * β' ^ 2 ≤ 0 :=
    add_nonpos (mul_nonpos_iff.mpr (Or.inr ⟨hi.le, sq_nonneg α'⟩))
      (mul_nonpos_iff.mpr (Or.inr ⟨hj, sq_nonneg β'⟩))
  by_cases hfirst : α ≠ 0 ∨ β ≠ 0
  · have hpos := (hplane α β hfirst).2
    rw [hvalue] at hpos
    linarith
  · have hα : α = 0 := by
      by_contra hne
      exact hfirst (Or.inl hne)
    have hβ : β = 0 := by
      by_contra hne
      exact hfirst (Or.inr hne)
    have hsecond : α' ≠ 0 ∨ β' ≠ 0 := by
      rcases hcoeff with h | h | h | h
      · exact absurd hα h
      · exact absurd hβ h
      · exact Or.inl h
      · exact Or.inr h
    refine eigen_combination_ne_zero hherm hij hsecond ?_
    rw [← hsame, hα, hβ, zero_smul, zero_smul, add_zero]

/-! ## 2. The positive plane of the complement gap -/

/-- **The positive plane of the complement gap.**  At a `(6,3)` design, let the gap `A = S_T - 1`
of the triple `T` have a nonnegative determinant, and let `T` not dominate.  Then the gap
`A' = S_{Tᶜ} - 1` of the complement is positive at each nonzero vector of some plane.  The gap `A`
has a plane of eigenvectors on which its form is nonpositive, and the inertia bound
`Gtz.eq_zero_of_gapForm_nonpos_bisection` gives the sign of `A'` there. -/
theorem exists_positive_plane_compl_of_det_nonneg (D : WeightedDesign 6 3) {T : Finset (Fin 6)}
    (hT : T.card = 3) (hdet : 0 ≤ (subsetSum D T - 1).det) (hnot : ¬ Dominates D T) :
    ∃ u v : Fin 3 → ℝ, ∀ α β : ℝ, (α ≠ 0 ∨ β ≠ 0) →
      α • u + β • v ≠ 0
        ∧ 0 < (α • u + β • v) ⬝ᵥ ((subsetSum D Tᶜ - 1) *ᵥ (α • u + β • v)) := by
  have hherm := subsetSum_sub_one_isHermitian D T
  obtain ⟨i, j, hij, hi, hj⟩ := exists_negative_pair_of_not_posSemidef hherm hnot hdet
  refine ⟨(⇑(hherm.eigenvectorBasis i) : Fin 3 → ℝ), (⇑(hherm.eigenvectorBasis j) : Fin 3 → ℝ),
    fun α β hcoeff => ?_⟩
  have hne := eigen_combination_ne_zero hherm hij hcoeff
  refine ⟨hne, ?_⟩
  by_contra hle
  push Not at hle
  refine hne (eq_zero_of_gapForm_nonpos_bisection D hT ?_ hle)
  rw [dotProduct_mulVec_eigen_combination hherm hij]
  exact add_nonpos (mul_nonpos_iff.mpr (Or.inr ⟨hi.le, sq_nonneg α⟩))
    (mul_nonpos_iff.mpr (Or.inr ⟨hj, sq_nonneg β⟩))

/-! ## 3. The definitions and the soundness of one pair -/

/-- The determinant of the gap of the double exchange `c + Tᶜ - d`.  In the P scale of the reports
it is `N[c,d]` divided by the weights of its three atoms (`Gtz.chartMinor_doubleExchange`). -/
noncomputable def doubleGapDet (D : WeightedDesign 6 3) (T : Finset (Fin 6)) (c d : Fin 6) : ℝ :=
  (subsetSum D (insert c (Tᶜ.erase d)) - 1).det

/-- The side value of the column `d`: the determinant of `1 - S_{Tᶜ - d}`.  The column is valid if
this number is positive.  In the P scale of the reports it is `side[d]` divided by the weights of
the pair `Tᶜ - d` (`Gtz.chartMinor_columnPair`). -/
noncomputable def columnSide (D : WeightedDesign 6 3) (T : Finset (Fin 6)) (d : Fin 6) : ℝ :=
  (1 - subsetSum D (Tᶜ.erase d)).det

/-- The side value of the row `c`: the determinant of the gap `S_{c + Tᶜ} - 1` of four atoms.  The
row is valid if this number is positive.  In the P scale of the reports it is `-Del[c]` divided by
the weights of the four atoms (`Gtz.chartMinor_rowQuad`). -/
noncomputable def rowSide (D : WeightedDesign 6 3) (T : Finset (Fin 6)) (c : Fin 6) : ℝ :=
  (subsetSum D (insert c Tᶜ) - 1).det

/-- **The column surplus `X[c,d]`.**  On a valid column it is `doubleGapDet / columnSide`.  On a
column that is not valid it is `-1`.  On a valid column it is `g_cᵀ Γ_d g_c - 1` with `Γ_d` the
inverse of `1 - S_{Tᶜ - d}` (`Gtz.columnSurplus_eq_columnForm`). -/
noncomputable def columnSurplus (D : WeightedDesign 6 3) (T : Finset (Fin 6)) (c d : Fin 6) : ℝ :=
  if 0 < columnSide D T d then doubleGapDet D T c d / columnSide D T d else -1

/-- **The row surplus `Y[c,d]`.**  On a valid row it is
`((1 - t_d) / t_d) * (doubleGapDet / rowSide)`.  On a row that is not valid it is `-1`.  The reports
give this number as the column surplus of the sharp dual design. -/
noncomputable def rowSurplus (D : WeightedDesign 6 3) (T : Finset (Fin 6)) (c d : Fin 6) : ℝ :=
  if 0 < rowSide D T c
    then (1 - D.weight d) / D.weight d * (doubleGapDet D T c d / rowSide D T c) else -1

/-- **Soundness of one pair on a valid column.**  At a `(6,3)` design, let `det (S_T - 1) ≥ 0`
and let `T` not dominate.  Let `c` be in `T` and `d` in `Tᶜ`.  If `det (1 - S_{Tᶜ - d}) > 0` and the
determinant of the gap of the double exchange `c + Tᶜ - d` is nonnegative, the double exchange
dominates.  The matrix `N = 1 - S_{Tᶜ - d}` is `G_d - A'`.  It is negative at a vector of the positive
plane of `A'` that is normal to `g_d`.  With a positive determinant it is negative on a plane.  The
gap `G_c - N` is positive on that plane. -/
theorem dominates_doubleExchange_of_columnSide_pos (D : WeightedDesign 6 3) {T : Finset (Fin 6)}
    (hT : T.card = 3) (hdet : 0 ≤ (subsetSum D T - 1).det) (hnot : ¬ Dominates D T)
    {c d : Fin 6} (hc : c ∈ T) (hd : d ∈ Tᶜ)
    (hcol : 0 < (1 - subsetSum D (Tᶜ.erase d)).det)
    (hgap : 0 ≤ (subsetSum D (insert c (Tᶜ.erase d)) - 1).det) :
    Dominates D (insert c (Tᶜ.erase d)) := by
  obtain ⟨u, v, hplane⟩ := exists_positive_plane_compl_of_det_nonneg D hT hdet hnot
  have hcT : c ∉ Tᶜ := fun hmem => (Finset.mem_compl.mp hmem) hc
  have hNform : ∀ x : Fin 3 → ℝ, x ⬝ᵥ ((1 - subsetSum D (Tᶜ.erase d)) *ᵥ x)
      = (D.atom d ⬝ᵥ x) ^ 2 - x ⬝ᵥ ((subsetSum D Tᶜ - 1) *ᵥ x) := by
    intro x
    rw [dominationGap_form, Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec,
      subsetSum_form_eq_sum_sq, Finset.sum_erase_eq_sub hd]
    ring
  have hNherm : (1 - subsetSum D (Tᶜ.erase d)).IsHermitian := isHermitian_of_transpose_eq (by
    rw [Matrix.transpose_sub, Matrix.transpose_one, subsetSum_transpose])
  have hNnot : ¬ (1 - subsetSum D (Tᶜ.erase d)).PosSemidef := by
    intro hpsd
    obtain ⟨α, β, hcoeff, horth⟩ :
        ∃ α β : ℝ, (α ≠ 0 ∨ β ≠ 0) ∧ D.atom d ⬝ᵥ (α • u + β • v) = 0 := by
      by_cases hboth : D.atom d ⬝ᵥ u = 0 ∧ D.atom d ⬝ᵥ v = 0
      · refine ⟨1, 0, Or.inl one_ne_zero, ?_⟩
        rw [one_smul, zero_smul, add_zero]
        exact hboth.1
      · refine ⟨D.atom d ⬝ᵥ v, -(D.atom d ⬝ᵥ u), ?_, ?_⟩
        · by_contra hzero
          have hv : D.atom d ⬝ᵥ v = 0 := by
            by_contra hne
            exact hzero (Or.inl hne)
          have hu : D.atom d ⬝ᵥ u = 0 := by
            by_contra hne
            exact hzero (Or.inr (neg_ne_zero.mpr hne))
          exact hboth ⟨hu, hv⟩
        · rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
          ring
    have hform := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 (α • u + β • v)
    rw [star_trivial, hNform, horth, zero_pow two_ne_zero, zero_sub] at hform
    have hpos := (hplane α β hcoeff).2
    linarith
  obtain ⟨p, q, hNplane⟩ := exists_negative_plane_of_det_pos_of_not_posSemidef hNherm hcol hNnot
  have hGform : ∀ x : Fin 3 → ℝ, x ⬝ᵥ ((subsetSum D (insert c (Tᶜ.erase d)) - 1) *ᵥ x)
      = (D.atom c ⬝ᵥ x) ^ 2 - x ⬝ᵥ ((1 - subsetSum D (Tᶜ.erase d)) *ᵥ x) := by
    intro x
    rw [hNform, gapForm_insert_erase D hcT hd x]
    ring
  rw [Dominates]
  refine posSemidef_of_det_nonneg_of_pos_on_span (subsetSum_sub_one_isHermitian D _) hgap
    fun α β hcoeff => ⟨(hNplane α β hcoeff).1, ?_⟩
  rw [hGform]
  have hneg := (hNplane α β hcoeff).2
  have hsq := sq_nonneg (D.atom c ⬝ᵥ (α • p + β • q))
  linarith

/-- **Soundness of one pair on a valid row.**  At a `(6,3)` design, let `det (S_T - 1) ≥ 0` and
let `T` not dominate.  Let `c` be in `T` and `d` in `Tᶜ`.  If `det (S_{c + Tᶜ} - 1) > 0` and the
determinant of the gap of the double exchange `c + Tᶜ - d` is nonnegative, the double exchange
dominates.  The gap `M = A' + G_c` of the four atoms is positive on the positive plane of `A'`.  With
a positive determinant it is positive definite.  The gap `M - G_d` of the double exchange is then
positive on the plane normal to `g_d`.  The proof uses no sharp dual design. -/
theorem dominates_doubleExchange_of_rowSide_pos (D : WeightedDesign 6 3) {T : Finset (Fin 6)}
    (hT : T.card = 3) (hdet : 0 ≤ (subsetSum D T - 1).det) (hnot : ¬ Dominates D T)
    {c d : Fin 6} (hc : c ∈ T) (hd : d ∈ Tᶜ)
    (hrow : 0 < (subsetSum D (insert c Tᶜ) - 1).det)
    (hgap : 0 ≤ (subsetSum D (insert c (Tᶜ.erase d)) - 1).det) :
    Dominates D (insert c (Tᶜ.erase d)) := by
  obtain ⟨u, v, hplane⟩ := exists_positive_plane_compl_of_det_nonneg D hT hdet hnot
  have hcT : c ∉ Tᶜ := fun hmem => (Finset.mem_compl.mp hmem) hc
  have hMform : ∀ x : Fin 3 → ℝ, x ⬝ᵥ ((subsetSum D (insert c Tᶜ) - 1) *ᵥ x)
      = x ⬝ᵥ ((subsetSum D Tᶜ - 1) *ᵥ x) + (D.atom c ⬝ᵥ x) ^ 2 := by
    intro x
    rw [dominationGap_form, dominationGap_form, Finset.sum_insert hcT]
    ring
  have hMpsd : (subsetSum D (insert c Tᶜ) - 1).PosSemidef := by
    refine posSemidef_of_det_nonneg_of_pos_on_span (subsetSum_sub_one_isHermitian D _) hrow.le
      fun α β hcoeff => ⟨(hplane α β hcoeff).1, ?_⟩
    rw [hMform]
    have hpos := (hplane α β hcoeff).2
    have hsq := sq_nonneg (D.atom c ⬝ᵥ (α • u + β • v))
    linarith
  have hMpos : ∀ x : Fin 3 → ℝ, x ≠ 0 →
      0 < x ⬝ᵥ ((subsetSum D (insert c Tᶜ) - 1) *ᵥ x) := by
    intro x hx
    have hnonneg := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hMpsd).2 x
    rw [star_trivial] at hnonneg
    rcases hnonneg.lt_or_eq with hlt | heq
    · exact hlt
    · exfalso
      have hker : (subsetSum D (insert c Tᶜ) - 1) *ᵥ x = 0 :=
        (hMpsd.dotProduct_mulVec_zero_iff x).mp (by rw [star_trivial]; exact heq.symm)
      exact hx (Matrix.eq_zero_of_mulVec_eq_zero hrow.ne' hker)
  have hGform : ∀ x : Fin 3 → ℝ, x ⬝ᵥ ((subsetSum D (insert c (Tᶜ.erase d)) - 1) *ᵥ x)
      = x ⬝ᵥ ((subsetSum D (insert c Tᶜ) - 1) *ᵥ x) - (D.atom d ⬝ᵥ x) ^ 2 := by
    intro x
    rw [hMform, gapForm_insert_erase D hcT hd x]
  rw [Dominates]
  refine posSemidef_of_det_nonneg_of_pos_on_plane (subsetSum_sub_one_isHermitian D _) hgap
    (D.atom d) fun z hz hzne => ?_
  rw [hGform, dotProduct_comm (D.atom d) z, hz, zero_pow two_ne_zero, sub_zero]
  exact hMpos z hzne

/-- **Soundness of the column surplus.**  In the conditions of
`Gtz.dominates_doubleExchange_of_columnSide_pos`, a nonnegative column surplus `X[c,d]` gives a
double exchange `c + Tᶜ - d` that dominates.  A nonnegative value is not the value `-1`.  The
column is then valid. -/
theorem dominates_doubleExchange_of_columnSurplus_nonneg (D : WeightedDesign 6 3)
    {T : Finset (Fin 6)} (hT : T.card = 3) (hdet : 0 ≤ (subsetSum D T - 1).det)
    (hnot : ¬ Dominates D T) {c d : Fin 6} (hc : c ∈ T) (hd : d ∈ Tᶜ)
    (hval : 0 ≤ columnSurplus D T c d) : Dominates D (insert c (Tᶜ.erase d)) := by
  rw [columnSurplus] at hval
  split_ifs at hval with hside
  · refine dominates_doubleExchange_of_columnSide_pos D hT hdet hnot hc hd hside ?_
    by_contra hneg
    have hlt : doubleGapDet D T c d < 0 := not_le.mp hneg
    have hdiv := div_neg_of_neg_of_pos hlt hside
    linarith
  · norm_num at hval

/-- **Soundness of the row surplus.**  In the conditions of
`Gtz.dominates_doubleExchange_of_rowSide_pos`, a nonnegative row surplus `Y[c,d]` gives a double
exchange `c + Tᶜ - d` that dominates.  The factor `(1 - t_d) / t_d` is positive. -/
theorem dominates_doubleExchange_of_rowSurplus_nonneg (D : WeightedDesign 6 3)
    {T : Finset (Fin 6)} (hT : T.card = 3) (hdet : 0 ≤ (subsetSum D T - 1).det)
    (hnot : ¬ Dominates D T) {c d : Fin 6} (hc : c ∈ T) (hd : d ∈ Tᶜ)
    (hval : 0 ≤ rowSurplus D T c d) : Dominates D (insert c (Tᶜ.erase d)) := by
  rw [rowSurplus] at hval
  split_ifs at hval with hside
  · refine dominates_doubleExchange_of_rowSide_pos D hT hdet hnot hc hd hside ?_
    by_contra hneg
    have hlt : doubleGapDet D T c d < 0 := not_le.mp hneg
    have hdiv := div_neg_of_neg_of_pos hlt hside
    have hweight : 0 < (1 - D.weight d) / D.weight d :=
      div_pos (by linarith [weight_lt_one D (by norm_num) d]) (D.weight_pos d)
    have hprod := mul_neg_of_pos_of_neg hweight hdiv
    linarith
  · norm_num at hval

/-! ## 4. The four certificate values and their soundness -/

/-- **The best column surplus `x_c` of an atom of `T`.**  It is the largest of `-1` and the column
surplus values `X[c,d]` over the three atoms `d` of `Tᶜ`. -/
noncomputable def bestColumnSurplus (D : WeightedDesign 6 3) (T : Finset (Fin 6)) (c : Fin 6) : ℝ :=
  Tᶜ.fold max (-1) (columnSurplus D T c)

/-- **The best row surplus `y_d` of an atom of `Tᶜ`.**  It is the largest of `-1` and the row
surplus values `Y[c,d]` over the three atoms `c` of `T`. -/
noncomputable def bestRowSurplus (D : WeightedDesign 6 3) (T : Finset (Fin 6)) (d : Fin 6) : ℝ :=
  T.fold max (-1) (fun c => rowSurplus D T c d)

/-- **The certificate value `PHI_A`.**  The sum over the atoms `c` of `T` of `t_c x_c`.  The reports
write it as `Σ_c max (0, max_d phi[c,d]) - Σ_T t_c` with `phi[c,d] = t_c (1 + X[c,d])`. -/
noncomputable def lawWPhiA (D : WeightedDesign 6 3) (T : Finset (Fin 6)) : ℝ :=
  ∑ c ∈ T, D.weight c * bestColumnSurplus D T c

/-- **The certificate value `PHI_1`.**  The sum over the atoms `c` of `T` of `x_c`, with the weight
one in the place of `t_c`. -/
noncomputable def lawWPhiOne (D : WeightedDesign 6 3) (T : Finset (Fin 6)) : ℝ :=
  ∑ c ∈ T, bestColumnSurplus D T c

/-- **The certificate value `PSI_A`.**  The sum over the atoms `d` of `Tᶜ` of `t_d y_d`.  It is the
row form of the value `PHI_A` of the sharp dual design. -/
noncomputable def lawWPsiA (D : WeightedDesign 6 3) (T : Finset (Fin 6)) : ℝ :=
  ∑ d ∈ Tᶜ, D.weight d * bestRowSurplus D T d

/-- **The certificate value `PSI_1`.**  The sum over the atoms `d` of `Tᶜ` of `y_d`, with the weight
one in the place of `t_d`. -/
noncomputable def lawWPsiOne (D : WeightedDesign 6 3) (T : Finset (Fin 6)) : ℝ :=
  ∑ d ∈ Tᶜ, bestRowSurplus D T d

/-- A sum of real numbers over a set that is not empty has a nonnegative term if the sum is
nonnegative. -/
theorem exists_nonneg_of_sum_nonneg {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {f : ι → ℝ}
    (hsum : 0 ≤ ∑ i ∈ s, f i) : ∃ i ∈ s, 0 ≤ f i := by
  by_contra hnone
  push Not at hnone
  have hneg : ∑ i ∈ s, f i < 0 := Finset.sum_neg hnone hs
  linarith

/-- A sum with positive weights over a set that is not empty has a nonnegative term if the sum is
nonnegative. -/
theorem exists_nonneg_of_weighted_sum_nonneg {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {w f : ι → ℝ} (hw : ∀ i ∈ s, 0 < w i) (hsum : 0 ≤ ∑ i ∈ s, w i * f i) :
    ∃ i ∈ s, 0 ≤ f i := by
  by_contra hnone
  push Not at hnone
  have hneg : ∑ i ∈ s, w i * f i < 0 :=
    Finset.sum_neg (fun i hi => mul_neg_of_pos_of_neg (hw i hi) (hnone i hi)) hs
  linarith

/-- A nonnegative best column surplus of the atom `c` gives a column `d` with a nonnegative column
surplus `X[c,d]`. -/
theorem exists_columnSurplus_nonneg_of_bestColumnSurplus_nonneg (D : WeightedDesign 6 3)
    {T : Finset (Fin 6)} {c : Fin 6} (hbest : 0 ≤ bestColumnSurplus D T c) :
    ∃ d ∈ Tᶜ, 0 ≤ columnSurplus D T c d := by
  rw [bestColumnSurplus, Finset.le_fold_max] at hbest
  rcases hbest with hbase | hsome
  · norm_num at hbase
  · exact hsome

/-- A nonnegative best row surplus of the atom `d` gives a row `c` with a nonnegative row surplus
`Y[c,d]`. -/
theorem exists_rowSurplus_nonneg_of_bestRowSurplus_nonneg (D : WeightedDesign 6 3)
    {T : Finset (Fin 6)} {d : Fin 6} (hbest : 0 ≤ bestRowSurplus D T d) :
    ∃ c ∈ T, 0 ≤ rowSurplus D T c d := by
  rw [bestRowSurplus, Finset.le_fold_max] at hbest
  rcases hbest with hbase | hsome
  · norm_num at hbase
  · exact hsome

/-- **SOUNDNESS OF `PHI_A`.**  At a `(6,3)` design, let `det (S_T - 1) ≥ 0` and let `T` not
dominate.  If the value `PHI_A` is nonnegative, some double exchange `c + Tᶜ - d` dominates.  The
sum has the positive weights `t_c` and it is nonnegative.  Some atom `c` of `T` then has
`x_c ≥ 0`. -/
theorem exists_doubleExchange_of_lawWPhiA_nonneg (D : WeightedDesign 6 3) {T : Finset (Fin 6)}
    (hT : T.card = 3) (hdet : 0 ≤ (subsetSum D T - 1).det) (hnot : ¬ Dominates D T)
    (hval : 0 ≤ lawWPhiA D T) :
    ∃ c ∈ T, ∃ d ∈ Tᶜ, Dominates D (insert c (Tᶜ.erase d)) := by
  obtain ⟨c, hc, hbest⟩ := exists_nonneg_of_weighted_sum_nonneg (nonempty_of_card_three hT)
    (fun c _ => D.weight_pos c) hval
  obtain ⟨d, hd, hpair⟩ := exists_columnSurplus_nonneg_of_bestColumnSurplus_nonneg D hbest
  exact ⟨c, hc, d, hd, dominates_doubleExchange_of_columnSurplus_nonneg D hT hdet hnot hc hd hpair⟩

/-- **SOUNDNESS OF `PHI_1`.**  At a `(6,3)` design, let `det (S_T - 1) ≥ 0` and let `T` not
dominate.  If the value `PHI_1` is nonnegative, some double exchange `c + Tᶜ - d` dominates. -/
theorem exists_doubleExchange_of_lawWPhiOne_nonneg (D : WeightedDesign 6 3) {T : Finset (Fin 6)}
    (hT : T.card = 3) (hdet : 0 ≤ (subsetSum D T - 1).det) (hnot : ¬ Dominates D T)
    (hval : 0 ≤ lawWPhiOne D T) :
    ∃ c ∈ T, ∃ d ∈ Tᶜ, Dominates D (insert c (Tᶜ.erase d)) := by
  obtain ⟨c, hc, hbest⟩ := exists_nonneg_of_sum_nonneg (nonempty_of_card_three hT) hval
  obtain ⟨d, hd, hpair⟩ := exists_columnSurplus_nonneg_of_bestColumnSurplus_nonneg D hbest
  exact ⟨c, hc, d, hd, dominates_doubleExchange_of_columnSurplus_nonneg D hT hdet hnot hc hd hpair⟩

/-- **SOUNDNESS OF `PSI_A`.**  At a `(6,3)` design, let `det (S_T - 1) ≥ 0` and let `T` not
dominate.  If the value `PSI_A` is nonnegative, some double exchange `c + Tᶜ - d` dominates.  The
proof is in the design, and it uses no transport lemma of the sharp dual design. -/
theorem exists_doubleExchange_of_lawWPsiA_nonneg (D : WeightedDesign 6 3) {T : Finset (Fin 6)}
    (hT : T.card = 3) (hdet : 0 ≤ (subsetSum D T - 1).det) (hnot : ¬ Dominates D T)
    (hval : 0 ≤ lawWPsiA D T) :
    ∃ c ∈ T, ∃ d ∈ Tᶜ, Dominates D (insert c (Tᶜ.erase d)) := by
  obtain ⟨d, hd, hbest⟩ := exists_nonneg_of_weighted_sum_nonneg
    (nonempty_of_card_three (card_compl_three hT)) (fun d _ => D.weight_pos d) hval
  obtain ⟨c, hc, hpair⟩ := exists_rowSurplus_nonneg_of_bestRowSurplus_nonneg D hbest
  exact ⟨c, hc, d, hd, dominates_doubleExchange_of_rowSurplus_nonneg D hT hdet hnot hc hd hpair⟩

/-- **SOUNDNESS OF `PSI_1`.**  At a `(6,3)` design, let `det (S_T - 1) ≥ 0` and let `T` not
dominate.  If the value `PSI_1` is nonnegative, some double exchange `c + Tᶜ - d` dominates. -/
theorem exists_doubleExchange_of_lawWPsiOne_nonneg (D : WeightedDesign 6 3) {T : Finset (Fin 6)}
    (hT : T.card = 3) (hdet : 0 ≤ (subsetSum D T - 1).det) (hnot : ¬ Dominates D T)
    (hval : 0 ≤ lawWPsiOne D T) :
    ∃ c ∈ T, ∃ d ∈ Tᶜ, Dominates D (insert c (Tᶜ.erase d)) := by
  obtain ⟨d, hd, hbest⟩ := exists_nonneg_of_sum_nonneg
    (nonempty_of_card_three (card_compl_three hT)) hval
  obtain ⟨c, hc, hpair⟩ := exists_rowSurplus_nonneg_of_bestRowSurplus_nonneg D hbest
  exact ⟨c, hc, d, hd, dominates_doubleExchange_of_rowSurplus_nonneg D hT hdet hnot hc hd hpair⟩

/-! ## 5. Weighted Case I out of the weighted window

The two theorems of this section are corollaries of prior art.  They come from the file
`scratchpad/fakecrux/lean_unwired/WeightedCaseOneWindow.lean` of the agent CA1. -/

/-- **The pointwise form of the converse.**  At one `(6,3)` design, let the gap of the triple `T`
have a positive determinant, and let `T` and its complement not dominate.  If some triple
dominates, some double exchange `c + Tᶜ - d` dominates.  A dominating triple `Q` is not `T` and
not the complement.  It does not have two labels in `T`, because the single exchanges of a two-low
triple fail (`Gtz.not_dominates_singleExchange_of_twoLow`).  It has one label in `T`.  This is
the pointwise form of the prior theorem `Gtz.weightedCaseOneStrict_of_gtzWeighted`. -/
theorem exists_doubleExchange_of_hasDominatingSubset (D : WeightedDesign 6 3)
    {T : Finset (Fin 6)} (hT : T.card = 3) (hdom : ¬ Dominates D T)
    (hdomCompl : ¬ Dominates D Tᶜ) (hdet : 0 < (subsetSum D T - 1).det)
    (hsome : HasDominatingSubset D) :
    ∃ c ∈ T, ∃ d ∈ Tᶜ, Dominates D (insert c (Tᶜ.erase d)) := by
  obtain ⟨Q, hQ, hQdom⟩ := hsome
  have hTc : Tᶜ.card = 3 := card_compl_three hT
  have hsplit : (Q ∩ T).card + (Q ∩ Tᶜ).card = 3 := by
    rw [← hQ, ← Finset.sdiff_eq_inter_compl, add_comm]
    exact Finset.card_sdiff_add_card_inter Q T
  have hcases : (Q ∩ T).card = 0 ∨ (Q ∩ T).card = 1 ∨ (Q ∩ T).card = 2 ∨ (Q ∩ T).card = 3 := by
    omega
  rcases hcases with h0 | h1 | h2 | h3
  · -- `Q` is the complement.
    have hsub : Q ⊆ Tᶜ := by
      intro y hy
      rw [Finset.mem_compl]
      intro hyT
      have hmem : y ∈ Q ∩ T := Finset.mem_inter.mpr ⟨hy, hyT⟩
      rw [Finset.card_eq_zero.mp h0] at hmem
      exact absurd hmem (Finset.notMem_empty y)
    have heq : Q = Tᶜ := Finset.eq_of_subset_of_card_le hsub (by rw [hTc, hQ])
    exact absurd (heq ▸ hQdom) hdomCompl
  · -- `Q` is a double exchange.
    have hinter : (Tᶜ ∩ Q).card = 2 := by
      rw [Finset.inter_comm]
      omega
    obtain ⟨d, hd, c, hc, hQeq⟩ := exists_exchange_of_inter_card_two hTc hQ hinter
    have hcT : c ∈ T := by
      by_contra hnotT
      exact hc (Finset.mem_compl.mpr hnotT)
    exact ⟨c, hcT, d, hd, hQeq ▸ hQdom⟩
  · -- `Q` is a single exchange.
    have hinter : (T ∩ Q).card = 2 := by
      rw [Finset.inter_comm]
      exact h2
    obtain ⟨c, hc, d, hd, hQeq⟩ := exists_exchange_of_inter_card_two hT hQ hinter
    exact absurd (hQeq ▸ hQdom) (not_dominates_singleExchange_of_twoLow D hc hd hdet hdom)
  · -- `Q` is `T`.
    have hsub : Q ⊆ T := by
      intro y hy
      have heq : Q ∩ T = Q :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [h3, hQ])
      rw [← heq] at hy
      exact (Finset.mem_inter.mp hy).2
    have heq : Q = T := Finset.eq_of_subset_of_card_le hsub (by rw [hT, hQ])
    exact absurd (heq ▸ hQdom) hdom

/-- **WEIGHTED CASE I OUT OF THE WEIGHTED WINDOW.**  At a `(6,3)` design, let the gap of the triple
`T` have a positive determinant, and let `T` and its complement not dominate.  If one atom has a
leverage below one, or is in the polar budget `(2 + t)/3 ≤ t l`, or has a co-atom reading of `1/3`
or less, or has a co-atom reading of one or more, some double exchange `c + Tᶜ - d` dominates.
The prior theorem `Gtz.hasDominatingSubset_of_outside_weightedWindow` gives a dominating triple. -/
theorem exists_doubleExchange_of_outside_weightedWindow (D : WeightedDesign 6 3)
    {T : Finset (Fin 6)} (hT : T.card = 3) (hdom : ¬ Dominates D T)
    (hdomCompl : ¬ Dominates D Tᶜ) (hdet : 0 < (subsetSum D T - 1).det) (label : Fin 6)
    (hout : leverageOf (D.atom label) < 1
      ∨ (2 + D.weight label) / 3 ≤ D.weight label * leverageOf (D.atom label)
      ∨ totalGapReading D label ≤ 1 / 3 ∨ 1 ≤ totalGapReading D label) :
    ∃ c ∈ T, ∃ d ∈ Tᶜ, Dominates D (insert c (Tᶜ.erase d)) :=
  exists_doubleExchange_of_hasDominatingSubset D hT hdom hdomCompl hdet
    (hasDominatingSubset_of_outside_weightedWindow D label hout)

/-- **THE OPEN WEIGHTED WINDOW.**  A `(6,3)` design is in the open window if each atom has
`1 ≤ l`, `t l < (2 + t)/3` and `1/3 < rho < 1`.  Here `l` is the leverage, `t` is the weight and
`rho` is the co-atom reading `Gtz.totalGapReading`.  This is the negation at each atom of the
hypothesis of `Gtz.hasDominatingSubset_of_outside_weightedWindow`. -/
def InWeightedWindow (D : WeightedDesign 6 3) : Prop :=
  ∀ label : Fin 6, 1 ≤ leverageOf (D.atom label)
    ∧ D.weight label * leverageOf (D.atom label) < (2 + D.weight label) / 3
    ∧ 1 / 3 < totalGapReading D label ∧ totalGapReading D label < 1

/-- A `(6,3)` design that is not in the open window has an atom with one of the four conditions of
`Gtz.hasDominatingSubset_of_outside_weightedWindow`. -/
theorem exists_outside_of_not_inWeightedWindow (D : WeightedDesign 6 3)
    (hwin : ¬ InWeightedWindow D) :
    ∃ label : Fin 6, leverageOf (D.atom label) < 1
      ∨ (2 + D.weight label) / 3 ≤ D.weight label * leverageOf (D.atom label)
      ∨ totalGapReading D label ≤ 1 / 3 ∨ 1 ≤ totalGapReading D label := by
  by_contra hnone
  refine hwin fun label => ⟨?_, ?_, ?_, ?_⟩
  · by_contra hlt
    exact hnone ⟨label, Or.inl (not_le.mp hlt)⟩
  · by_contra hge
    exact hnone ⟨label, Or.inr (Or.inl (not_lt.mp hge))⟩
  · by_contra hle
    exact hnone ⟨label, Or.inr (Or.inr (Or.inl (not_lt.mp hle)))⟩
  · by_contra hge
    exact hnone ⟨label, Or.inr (Or.inr (Or.inr (not_lt.mp hge)))⟩

/-- A `(6,3)` design that is not in the open window has a dominating triple.  This is the
prior theorem `Gtz.hasDominatingSubset_of_outside_weightedWindow` with the window as one
predicate. -/
theorem hasDominatingSubset_of_not_inWeightedWindow (D : WeightedDesign 6 3)
    (hwin : ¬ InWeightedWindow D) : HasDominatingSubset D := by
  obtain ⟨label, hout⟩ := exists_outside_of_not_inWeightedWindow D hwin
  exact hasDominatingSubset_of_outside_weightedWindow D label hout

/-! ## 6. The window law LAW-W and the chain to weighted Case I -/

/-- **THE WINDOW LAW LAW-W.**  At each `(6,3)` design in the open window, let the gap `S_T - 1` of
a triple `T` have a positive determinant, and let `T` and its complement not dominate.  Then one of
the four certificate values `PHI_A`, `PSI_A`, `PHI_1`, `PSI_1` is nonnegative.  OPEN.  The numerical
record is in the fork report `ca1_report.txt`, section 6: no witness at 8062 end points.  The law
is real-only: the record says that it is false at the complex foil. -/
def LawW : Prop :=
  ∀ D : WeightedDesign 6 3, ∀ T : Finset (Fin 6), T.card = 3 → ¬ Dominates D T →
    ¬ Dominates D Tᶜ → 0 < (subsetSum D T - 1).det → InWeightedWindow D →
      0 ≤ lawWPhiA D T ∨ 0 ≤ lawWPsiA D T ∨ 0 ≤ lawWPhiOne D T ∨ 0 ≤ lawWPsiOne D T

/-- **LAW-W GIVES THE STRICT FORM OF WEIGHTED CASE I.**  In the open window the law gives a
nonnegative certificate value, and the soundness theorem of that value gives a double exchange that
dominates.  Out of the open window the tree has a dominating triple, and
`Gtz.exists_doubleExchange_of_outside_weightedWindow` gives the double exchange. -/
theorem weightedCaseOneStrict_of_lawW (hlaw : LawW) : WeightedCaseOneStrict := by
  intro D T hT hdom hdomCompl hdet
  by_cases hwin : InWeightedWindow D
  · rcases hlaw D T hT hdom hdomCompl hdet hwin with hval | hval | hval | hval
    · exact exists_doubleExchange_of_lawWPhiA_nonneg D hT hdet.le hdom hval
    · exact exists_doubleExchange_of_lawWPsiA_nonneg D hT hdet.le hdom hval
    · exact exists_doubleExchange_of_lawWPhiOne_nonneg D hT hdet.le hdom hval
    · exact exists_doubleExchange_of_lawWPsiOne_nonneg D hT hdet.le hdom hval
  · obtain ⟨label, hout⟩ := exists_outside_of_not_inWeightedWindow D hwin
    exact exists_doubleExchange_of_outside_weightedWindow D hT hdom hdomCompl hdet label hout

/-- **The closed case of weighted Case I.**  The statement `Gtz.WeightedCaseOne` for a determinant
that is zero.  OPEN.  The window step of the strict form does not apply: the prior theorem
`Gtz.not_dominates_singleExchange_of_twoLow` is for a positive determinant.  This module does not
show that a single exchange `T - c + d` does not dominate when the determinant is zero.  The
reports have no numerical record for this case. -/
def WeightedCaseOneClosed : Prop :=
  ∀ D : WeightedDesign 6 3, ∀ T : Finset (Fin 6), T.card = 3 → ¬ Dominates D T →
    ¬ Dominates D Tᶜ → (subsetSum D T - 1).det = 0 →
      ∃ c ∈ T, ∃ d ∈ Tᶜ, Dominates D (insert c (Tᶜ.erase d))

/-- Weighted Case I is its strict form together with its closed case. -/
theorem weightedCaseOne_iff_strict_and_closed :
    WeightedCaseOne ↔ WeightedCaseOneStrict ∧ WeightedCaseOneClosed := by
  constructor
  · intro hI
    exact ⟨weightedCaseOneStrict_of_weightedCaseOne hI,
      fun D T hT hdom hdomCompl hzero => hI D T hT hdom hdomCompl hzero.ge⟩
  · rintro ⟨hstrict, hclosed⟩ D T hT hdom hdomCompl hdet
    rcases hdet.lt_or_eq with hpos | hzero
    · exact hstrict D T hT hdom hdomCompl hpos
    · exact hclosed D T hT hdom hdomCompl hzero.symm

/-- **LAW-W AND THE CLOSED CASE GIVE WEIGHTED CASE I.**  The law gives the strict form
(`Gtz.weightedCaseOneStrict_of_lawW`).  The closed case is a hypothesis. -/
theorem weightedCaseOne_of_lawW (hlaw : LawW) (hclosed : WeightedCaseOneClosed) :
    WeightedCaseOne :=
  weightedCaseOne_iff_strict_and_closed.mpr ⟨weightedCaseOneStrict_of_lawW hlaw, hclosed⟩

/-- **THE CHAIN TO THE CELL.**  The law LAW-W, the closed case and the weighted determinant
statement give `Gtz.GtzWeighted 6 3`, through the prior chain
`Gtz.gtzWeighted_six_three_of_weightedCaseOne_of_someDeterminantNonneg`. -/
theorem gtzWeighted_six_three_of_lawW (hlaw : LawW) (hclosed : WeightedCaseOneClosed)
    (hW : WeightedSomeDeterminantNonneg) : GtzWeighted 6 3 :=
  gtzWeighted_six_three_of_weightedCaseOne_of_someDeterminantNonneg
    (weightedCaseOne_of_lawW hlaw hclosed) hW

/-- **The boundary cell.**  At a `(6,3)` design, let the gap of a triple `T` have the determinant
zero, and let `T` and its complement not dominate.  Then some triple dominates.  This statement is
weaker than `Gtz.WeightedCaseOneClosed`: it does not say that the triple is a double exchange.  The
cell statement `Gtz.GtzWeighted 6 3` gives it.  OPEN. -/
def WeightedBoundaryCell : Prop :=
  ∀ D : WeightedDesign 6 3, ∀ T : Finset (Fin 6), T.card = 3 → ¬ Dominates D T →
    ¬ Dominates D Tᶜ → (subsetSum D T - 1).det = 0 → HasDominatingSubset D

/-- The closed case of weighted Case I gives the boundary cell. -/
theorem weightedBoundaryCell_of_weightedCaseOneClosed (hclosed : WeightedCaseOneClosed) :
    WeightedBoundaryCell := by
  intro D T hT hdom hdomCompl hzero
  obtain ⟨c, hc, d, hd, hdouble⟩ := hclosed D T hT hdom hdomCompl hzero
  have hnotMem : c ∉ Tᶜ := fun hmem => (Finset.mem_compl.mp hmem) hc
  exact ⟨insert c (Tᶜ.erase d), card_insert_erase_eq_three (card_compl_three hT) hnotMem hd,
    hdouble⟩

/-- The cell statement gives the boundary cell. -/
theorem weightedBoundaryCell_of_gtzWeighted (hcell : GtzWeighted 6 3) : WeightedBoundaryCell :=
  fun D _ _ _ _ _ => hcell D

/-- **THE CHAIN TO THE CELL WITH THE BOUNDARY CELL.**  The law LAW-W, the boundary cell and the
weighted determinant statement give `Gtz.GtzWeighted 6 3`.  Take a triple `C` with a nonnegative
determinant.  If `C` or its complement dominates, the proof is complete.  With a positive
determinant the law gives a double exchange that dominates.  With the determinant zero the boundary
cell gives a dominating triple.  The boundary cell is a consequence of the cell.  On the boundary
this chain has no hypothesis that is stronger than its conclusion. -/
theorem gtzWeighted_six_three_of_lawW_of_boundaryCell (hlaw : LawW)
    (hboundary : WeightedBoundaryCell) (hW : WeightedSomeDeterminantNonneg) :
    GtzWeighted 6 3 := by
  intro D
  obtain ⟨C, hC, hdet⟩ := hW D
  by_cases hdom : Dominates D C
  · exact ⟨C, hC, hdom⟩
  by_cases hdomCompl : Dominates D Cᶜ
  · exact ⟨Cᶜ, card_compl_three hC, hdomCompl⟩
  rcases hdet.lt_or_eq with hpos | hzero
  · obtain ⟨c, hc, d, hd, hdouble⟩ :=
      weightedCaseOneStrict_of_lawW hlaw D C hC hdom hdomCompl hpos
    have hnotMem : c ∉ Cᶜ := fun hmem => (Finset.mem_compl.mp hmem) hc
    exact ⟨insert c (Cᶜ.erase d), card_insert_erase_eq_three (card_compl_three hC) hnotMem hd,
      hdouble⟩
  · exact hboundary D C hC hdom hdomCompl hzero.symm

/-! ## 7. The agreement with the forms of the reports

The reports use the P scale: `K = P - diag(t)` is the chart gap `Gtz.chartGapOfDesign`, and
`N[c,d] = det K[c + e_d]`, `side[d] = det K[e_d]`, `Del[c] = det K[c + Tᶜ]` are principal minors.
The identity of Sylvester `det (1 - B Bᵀ) = det (1 - Bᵀ B)` changes a principal minor of `K` into a
determinant of a gap of the design. -/

/-- The principal minor of the chart gap `K = P - diag(t)` of a design on the rows and the columns
of a subset `S` of the atoms. -/
noncomputable def chartMinor {m k : ℕ} (D : WeightedDesign m k) (S : Finset (Fin m)) : ℝ :=
  ((chartGapOfDesign D).submatrix (fun a : S => (a : Fin m)) (fun a : S => (a : Fin m))).det

/-- The matrix whose rows are the atoms of a subset `S`. -/
noncomputable def atomRows {m k : ℕ} (D : WeightedDesign m k) (S : Finset (Fin m)) :
    Matrix S (Fin k) ℝ :=
  Matrix.of fun a j => D.atom a j

/-- The Gram matrix of the rows of `Gtz.atomRows` has the dot products of the atoms as entries. -/
theorem atomRows_mul_transpose_apply {m k : ℕ} (D : WeightedDesign m k) (S : Finset (Fin m))
    (a b : S) : (atomRows D S * (atomRows D S)ᵀ) a b = D.atom a ⬝ᵥ D.atom b := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, atomRows, Matrix.of_apply, dotProduct]

/-- The transposed product of `Gtz.atomRows` is the atom sum of the subset. -/
theorem transpose_atomRows_mul {m k : ℕ} (D : WeightedDesign m k) (S : Finset (Fin m)) :
    (atomRows D S)ᵀ * atomRows D S = subsetSum D S := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, atomRows, Matrix.of_apply, subsetSum,
    Matrix.sum_apply, atomMatrix, Matrix.vecMulVec_apply]
  exact Finset.sum_coe_sort S (fun c => D.atom c i * D.atom c j)

/-- **THE IDENTITY OF SYLVESTER FOR A PRINCIPAL MINOR OF THE CHART GAP.**  For each subset `S` of
the atoms, the principal minor of `K = P - diag(t)` on `S` is the product of the weights of `S`,
times `(-1)^|S|`, times `det (1 - S_S)`.  The block of `K` is `Δ (B Bᵀ - 1) Δ` with the rows `B` of
the atoms and `Δ = diag (√t)`.  The statement holds for each size and each rank. -/
theorem chartMinor_eq {m k : ℕ} (D : WeightedDesign m k) (S : Finset (Fin m)) :
    chartMinor D S = (∏ a ∈ S, D.weight a) * ((-1) ^ S.card * (1 - subsetSum D S).det) := by
  have hfactor : (chartGapOfDesign D).submatrix (fun a : S => (a : Fin m))
        (fun a : S => (a : Fin m))
      = Matrix.diagonal (fun a : S => Real.sqrt (D.weight a))
          * (-(1 - atomRows D S * (atomRows D S)ᵀ))
          * Matrix.diagonal (fun a : S => Real.sqrt (D.weight a)) := by
    ext a b
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.neg_apply, Matrix.sub_apply,
      atomRows_mul_transpose_apply, Matrix.submatrix_apply, chartGapOfDesign, Matrix.sub_apply,
      projectionOfDesign_apply]
    have hsqrt : Real.sqrt (D.weight a) * Real.sqrt (D.weight a) = D.weight a :=
      Real.mul_self_sqrt (D.weight_pos a).le
    by_cases hab : a = b
    · subst hab
      rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      linear_combination hsqrt
    · have hval : (a : Fin m) ≠ (b : Fin m) := fun h => hab (Subtype.ext h)
      rw [Matrix.diagonal_apply_ne _ hval, Matrix.one_apply_ne hab]
      ring
  have hprod : (∏ a : S, Real.sqrt (D.weight a)) * (∏ a : S, Real.sqrt (D.weight a))
      = ∏ a ∈ S, D.weight a := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_coe_sort S D.weight]
    exact Finset.prod_congr rfl fun a _ => Real.mul_self_sqrt (D.weight_pos a).le
  rw [chartMinor, hfactor, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_neg,
    Fintype.card_coe, Matrix.det_one_sub_mul_comm, transpose_atomRows_mul, ← hprod]
  ring

/-- For a `3 × 3` matrix `X`, `det (1 - X) = -det (X - 1)`. -/
theorem det_one_sub_eq_neg_det_sub_one (X : Matrix (Fin 3) (Fin 3) ℝ) :
    (1 - X).det = -(X - 1).det := by
  rw [← neg_sub X 1, Matrix.det_neg, Fintype.card_fin]
  ring

/-- **The minor `side[d]` of the reports.**  The principal minor of the chart gap on the pair
`Tᶜ - d` is the product of the two weights times `Gtz.columnSide`. -/
theorem chartMinor_columnPair (D : WeightedDesign 6 3) {T : Finset (Fin 6)} (hT : T.card = 3)
    {d : Fin 6} (hd : d ∈ Tᶜ) :
    chartMinor D (Tᶜ.erase d) = (∏ a ∈ Tᶜ.erase d, D.weight a) * columnSide D T d := by
  rw [chartMinor_eq, Finset.card_erase_of_mem hd, card_compl_three hT, columnSide]
  norm_num

/-- **The minor `N[c,d]` of the reports.**  The principal minor of the chart gap on the triple
`c + Tᶜ - d` is the product of the three weights times `Gtz.doubleGapDet`. -/
theorem chartMinor_doubleExchange (D : WeightedDesign 6 3) {T : Finset (Fin 6)} (hT : T.card = 3)
    {c d : Fin 6} (hc : c ∈ T) (hd : d ∈ Tᶜ) :
    chartMinor D (insert c (Tᶜ.erase d))
      = D.weight c * (∏ a ∈ Tᶜ.erase d, D.weight a) * doubleGapDet D T c d := by
  have hcT : c ∉ Tᶜ := fun hmem => (Finset.mem_compl.mp hmem) hc
  have hcE : c ∉ Tᶜ.erase d := fun hmem => hcT (Finset.mem_of_mem_erase hmem)
  rw [chartMinor_eq, card_insert_erase_eq_three (card_compl_three hT) hcT hd,
    Finset.prod_insert hcE, det_one_sub_eq_neg_det_sub_one, doubleGapDet]
  ring

/-- **The minor `Del[c]` of the reports.**  The principal minor of the chart gap on the four atoms
`c + Tᶜ` is minus the product of the four weights times `Gtz.rowSide`. -/
theorem chartMinor_rowQuad (D : WeightedDesign 6 3) {T : Finset (Fin 6)} (hT : T.card = 3)
    {c : Fin 6} (hc : c ∈ T) :
    chartMinor D (insert c Tᶜ) = -(D.weight c * (∏ a ∈ Tᶜ, D.weight a) * rowSide D T c) := by
  have hcT : c ∉ Tᶜ := fun hmem => (Finset.mem_compl.mp hmem) hc
  rw [chartMinor_eq, Finset.card_insert_of_notMem hcT, card_compl_three hT,
    Finset.prod_insert hcT, det_one_sub_eq_neg_det_sub_one, rowSide]
  ring

/-- **The column is valid in the two scales.**  `Gtz.columnSide` is positive if and only if the
minor `side[d]` of the chart gap is positive. -/
theorem columnSide_pos_iff_chartMinor_pos (D : WeightedDesign 6 3) {T : Finset (Fin 6)}
    (hT : T.card = 3) {d : Fin 6} (hd : d ∈ Tᶜ) :
    0 < columnSide D T d ↔ 0 < chartMinor D (Tᶜ.erase d) := by
  have hprod : 0 < ∏ a ∈ Tᶜ.erase d, D.weight a := Finset.prod_pos fun a _ => D.weight_pos a
  rw [chartMinor_columnPair D hT hd]
  exact (mul_pos_iff_of_pos_left hprod).symm

/-- **The row is valid in the two scales.**  `Gtz.rowSide` is positive if and only if the minor
`Del[c]` of the chart gap is negative. -/
theorem rowSide_pos_iff_chartMinor_neg (D : WeightedDesign 6 3) {T : Finset (Fin 6)}
    (hT : T.card = 3) {c : Fin 6} (hc : c ∈ T) :
    0 < rowSide D T c ↔ chartMinor D (insert c Tᶜ) < 0 := by
  have hprod : 0 < D.weight c * ∏ a ∈ Tᶜ, D.weight a :=
    mul_pos (D.weight_pos c) (Finset.prod_pos fun a _ => D.weight_pos a)
  rw [chartMinor_rowQuad D hT hc, neg_lt_zero]
  exact (mul_pos_iff_of_pos_left hprod).symm

/-- **THE COLUMN SURPLUS IN THE FORM OF THE REPORTS.**  On a valid column, the column surplus is
`N[c,d] / (t_c side[d])` with the principal minors `N[c,d]` and `side[d]` of the chart gap.  This is
the value `X[c,d]` of the function `pp_surplus` of the fork script `k1_pp_lib.jl`. -/
theorem columnSurplus_eq_chartMinor (D : WeightedDesign 6 3) {T : Finset (Fin 6)}
    (hT : T.card = 3) {c d : Fin 6} (hc : c ∈ T) (hd : d ∈ Tᶜ)
    (hside : 0 < chartMinor D (Tᶜ.erase d)) :
    columnSurplus D T c d
      = chartMinor D (insert c (Tᶜ.erase d)) / (D.weight c * chartMinor D (Tᶜ.erase d)) := by
  have hcol : 0 < columnSide D T d := (columnSide_pos_iff_chartMinor_pos D hT hd).mpr hside
  have hprod : 0 < ∏ a ∈ Tᶜ.erase d, D.weight a := Finset.prod_pos fun a _ => D.weight_pos a
  have hweight := D.weight_pos c
  rw [columnSurplus, ite_eq_left hcol, chartMinor_doubleExchange D hT hc hd,
    chartMinor_columnPair D hT hd,
    div_eq_div_iff hcol.ne' (mul_ne_zero hweight.ne' (mul_ne_zero hprod.ne' hcol.ne'))]
  ring

/-- **THE ROW SURPLUS IN THE FORM OF THE REPORTS.**  On a valid row, the row surplus is
`(1 - t_d) N[c,d] / (-Del[c])` with the principal minors `N[c,d]` and `Del[c]` of the chart gap.
This is the value `Y[c,d]` of the function `pp_surplus` of the fork script `k1_pp_lib.jl`. -/
theorem rowSurplus_eq_chartMinor (D : WeightedDesign 6 3) {T : Finset (Fin 6)}
    (hT : T.card = 3) {c d : Fin 6} (hc : c ∈ T) (hd : d ∈ Tᶜ)
    (hDel : chartMinor D (insert c Tᶜ) < 0) :
    rowSurplus D T c d
      = (1 - D.weight d) * chartMinor D (insert c (Tᶜ.erase d))
          / (-chartMinor D (insert c Tᶜ)) := by
  have hrow : 0 < rowSide D T c := (rowSide_pos_iff_chartMinor_neg D hT hc).mpr hDel
  have hprod : 0 < ∏ a ∈ Tᶜ.erase d, D.weight a := Finset.prod_pos fun a _ => D.weight_pos a
  have hweightC := D.weight_pos c
  have hweightD := D.weight_pos d
  rw [rowSurplus, ite_eq_left hrow, chartMinor_doubleExchange D hT hc hd,
    chartMinor_rowQuad D hT hc,
    ← Finset.mul_prod_erase Tᶜ D.weight hd, neg_neg, div_mul_div_comm,
    div_eq_div_iff (mul_ne_zero hweightD.ne' hrow.ne')
      (mul_ne_zero (mul_ne_zero hweightC.ne' (mul_ne_zero hweightD.ne' hprod.ne')) hrow.ne')]
  ring

/-- **The determinant of the identity minus a rank-one matrix of two vectors.**  For two vectors
`a` and `g` of `ℝ³`, `det (1 - a gᵀ) = 1 - g · a`.  The proof is the expansion of the `3 × 3`
determinant.  The prior lemma `Gtz.det_one_sub_vecMulVec` is the case `a = g`. -/
theorem det_one_sub_vecMulVec_pair (a g : Fin 3 → ℝ) :
    (1 - Matrix.vecMulVec a g).det = 1 - g ⬝ᵥ a := by
  simp [Matrix.det_fin_three, Matrix.vecMulVec_apply, dotProduct, Fin.sum_univ_three]
  ring

/-- **The determinant of a rank-one update with a right inverse.**  Let `N Γ = 1` for two `3 × 3`
matrices.  Then `det (g gᵀ - N) = det N · (gᵀ Γ g - 1)`. -/
theorem det_atomMatrix_sub_eq_of_rightInverse {N Γ : Matrix (Fin 3) (Fin 3) ℝ} (hinv : N * Γ = 1)
    (g : Fin 3 → ℝ) : (atomMatrix g - N).det = N.det * (g ⬝ᵥ (Γ *ᵥ g) - 1) := by
  have hfactor : atomMatrix g - N = -(N * (1 - Matrix.vecMulVec (Γ *ᵥ g) g)) := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_vecMulVec, Matrix.mulVec_mulVec, hinv,
      Matrix.one_mulVec, atomMatrix, neg_sub]
  rw [hfactor, Matrix.det_neg, Matrix.det_mul, det_one_sub_vecMulVec_pair, Fintype.card_fin]
  ring

/-- **The column form of the determinant of the double exchange.**  Let `Γ` be a right inverse of
`N = 1 - S_{Tᶜ - d}`, and let `c` be in `T`.  Then
`doubleGapDet = columnSide · (g_cᵀ Γ g_c - 1)`. -/
theorem doubleGapDet_eq_columnSide_mul (D : WeightedDesign 6 3) {T : Finset (Fin 6)}
    {c d : Fin 6} (hc : c ∈ T) {Γ : Matrix (Fin 3) (Fin 3) ℝ}
    (hinv : (1 - subsetSum D (Tᶜ.erase d)) * Γ = 1) :
    doubleGapDet D T c d = columnSide D T d * (D.atom c ⬝ᵥ (Γ *ᵥ D.atom c) - 1) := by
  have hcE : c ∉ Tᶜ.erase d :=
    fun hmem => (Finset.mem_compl.mp (Finset.mem_of_mem_erase hmem)) hc
  have heq : subsetSum D (insert c (Tᶜ.erase d)) - 1
      = atomMatrix (D.atom c) - (1 - subsetSum D (Tᶜ.erase d)) := by
    rw [subsetSum, Finset.sum_insert hcE, subsetSum]
    abel
  rw [doubleGapDet, heq, det_atomMatrix_sub_eq_of_rightInverse hinv, columnSide]

/-- **THE COLUMN SURPLUS IN THE COLUMN FORM.**  On a valid column, with a right inverse `Γ_d` of
`1 - S_{Tᶜ - d}`, the column surplus is `g_cᵀ Γ_d g_c - 1`.  This is the form `X[c,d] = f[c,d] - 1`
of the fork report `k1_pp_report.txt`, section 1.2.  The number `g_cᵀ Γ_d g_c` is the number of the
prior column lemma `Gtz.dominates_insert_of_columnForm`. -/
theorem columnSurplus_eq_columnForm (D : WeightedDesign 6 3) {T : Finset (Fin 6)}
    {c d : Fin 6} (hc : c ∈ T) {Γ : Matrix (Fin 3) (Fin 3) ℝ}
    (hinv : (1 - subsetSum D (Tᶜ.erase d)) * Γ = 1) (hside : 0 < columnSide D T d) :
    columnSurplus D T c d = D.atom c ⬝ᵥ (Γ *ᵥ D.atom c) - 1 := by
  rw [columnSurplus, ite_eq_left hside, doubleGapDet_eq_columnSide_mul D hc hinv,
    mul_div_cancel_left₀ _ hside.ne']

end Gtz
