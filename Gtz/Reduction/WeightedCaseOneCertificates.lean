/-
# Weighted Case I: the exact column certificate at the level of a design

`Gtz/Reduction/WeightedCaseOne.lean` has the exact row lemma of weighted Case I in the eigen-chart
of the complement gap.  This module gives the exact column lemma at the level of a design, with no
chart and no spectral theorem.

## Notation

`E` is a subset of the atoms (the pair `Tᶜ - d` in Case I), `N = 1 - S_E`, and `g` is an atom that
is not in `E`.  The gap of the subset `E + g` is `g gᵀ - N`.

## The results

* **The trace form of the Parseval identity.**  `Gtz.sum_weight_mul_atomForm_eq_trace`: for each
  matrix `Γ`, `Σ_a t_a g_aᵀ Γ g_a = tr Γ`.
* **The column inequality.**  `Gtz.exists_atomForm_ge_one_of_column`: if
  `Σ_{c ∈ C} t_c ≤ tr Γ - Σ_{d ∉ C} t_d g_dᵀ Γ g_d`, some atom `c` of `C` has `g_cᵀ Γ g_c ≥ 1`.
  The proof uses the weight sum only through the weights of `C`.
* **The Lorentz step.**  `Gtz.posSemidef_atomMatrix_sub_of_lorentz`: let `N` be symmetric with
  `N ≤ z zᵀ` for some vector `z` (so `N` has one positive direction at most), let `N y = g`, and
  let `yᵀ g ≥ 1`.  Then `g gᵀ - N` is positive semidefinite.  This is the reverse Cauchy-Schwarz
  inequality of a form with one positive direction.  The statement has no dimension hypothesis.
* **The converse of the Lorentz step.**  `Gtz.one_le_or_nonpos_of_posSemidef_atomMatrix_sub`.
* **The exact column lemma.**  `Gtz.exists_dominates_insert_of_column` and its `(6,3)` form
  `Gtz.exists_doubleExchange_of_column`: with `Γ` a right inverse of `N = 1 - S_E`, `N ≤ z zᵀ`, and
  the column inequality for `Γ` on the triple `T`, some `c` of `T` gives a dominating subset
  `E + c`.
* **The six-point form.**  `Gtz.sixPoint_form_eq_neg_gapForm_compl`: the form of the complement gap
  is `Σ_T t_c (g_c · x)² - Σ_{Tᶜ} (1 - t_d) (g_d · x)²` with the sign minus.

## Field and weights

Each statement is field-blind: the same proof is valid for a Hermitian design.  The column
inequality uses the Parseval identity with the weights.  The module does not prove weighted Case I.
The fork X5 report `scratchpad/fakecrux/logs/fresh/forks/x5_report.txt` has the numerical record:
the column certificate and the row certificate together do not cover each Case I design.
-/
import Mathlib
import Gtz.Reduction.WeightedCaseOne

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

/-! ## 1. The trace form of the Parseval identity and the column inequality -/

/-- The trace of a matrix times an atom matrix is the quadratic form of the matrix at the atom. -/
theorem trace_mul_atomMatrix_eq_atomForm {k : ℕ} (Γ : Matrix (Fin k) (Fin k) ℝ)
    (g : Fin k → ℝ) : Matrix.trace (Γ * atomMatrix g) = g ⬝ᵥ (Γ *ᵥ g) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, atomMatrix,
    Matrix.vecMulVec_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **The trace form of the Parseval identity.**  For each matrix `Γ`, the weighted sum of the
quadratic forms `g_aᵀ Γ g_a` over all atoms is the trace of `Γ`. -/
theorem sum_weight_mul_atomForm_eq_trace {m k : ℕ} (D : WeightedDesign m k)
    (Γ : Matrix (Fin k) (Fin k) ℝ) :
    ∑ a, D.weight a * (D.atom a ⬝ᵥ (Γ *ᵥ D.atom a)) = Matrix.trace Γ := by
  have h : Matrix.trace (Γ * ∑ a, D.weight a • atomMatrix (D.atom a)) = Matrix.trace Γ := by
    rw [D.isParseval, mul_one]
  rw [Finset.mul_sum, Matrix.trace_sum] at h
  rw [← h]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_mul_atomMatrix_eq_atomForm]

/-- **THE COLUMN INEQUALITY.**  Let `C` be a subset of the atoms with one atom or more, and let `Γ`
be a matrix.  If the weight of `C` is at most `tr Γ` minus the weighted sum of the forms
`g_dᵀ Γ g_d` over the complement, some atom `c` of `C` has `g_cᵀ Γ g_c ≥ 1`.  The weighted mean of
the forms over `C` is at least one, by the trace form of the Parseval identity. -/
theorem exists_atomForm_ge_one_of_column {m k : ℕ} (D : WeightedDesign m k) {C : Finset (Fin m)}
    (hC : C.Nonempty) (Γ : Matrix (Fin k) (Fin k) ℝ)
    (hcol : ∑ c ∈ C, D.weight c
      ≤ Matrix.trace Γ - ∑ d ∈ Cᶜ, D.weight d * (D.atom d ⬝ᵥ (Γ *ᵥ D.atom d))) :
    ∃ c ∈ C, 1 ≤ D.atom c ⬝ᵥ (Γ *ᵥ D.atom c) := by
  by_contra hnone
  push Not at hnone
  have hsplit := Finset.sum_add_sum_compl C
    (fun a => D.weight a * (D.atom a ⬝ᵥ (Γ *ᵥ D.atom a)))
  rw [sum_weight_mul_atomForm_eq_trace D Γ] at hsplit
  have hlt : ∑ c ∈ C, D.weight c * (D.atom c ⬝ᵥ (Γ *ᵥ D.atom c)) < ∑ c ∈ C, D.weight c := by
    refine Finset.sum_lt_sum_of_nonempty hC fun c hc => ?_
    have hform := hnone c hc
    have hpos := D.weight_pos c
    nlinarith
  linarith

/-! ## 2. The Lorentz step -/

/-- The bilinear form of a symmetric matrix is symmetric. -/
private theorem form_swap_of_transpose {k : ℕ} {N : Matrix (Fin k) (Fin k) ℝ} (hN : Nᵀ = N)
    (x y : Fin k → ℝ) : x ⬝ᵥ (N *ᵥ y) = y ⬝ᵥ (N *ᵥ x) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  have hqp : N q p = N p q := congrFun (congrFun hN p) q
  rw [hqp]
  ring

/-- **The form is nonpositive on the plane normal to the atom.**  Let `N` be symmetric with
`xᵀ N x ≤ (x · z)²` for each `x`, let `N y = g`, and let `yᵀ g ≥ 1`.  Then `xᵀ N x ≤ 0` for each
`x` with `x · g = 0`.  If not, `N` is positive on the span of `x` and `y`, and this span has a
vector normal to `z`. -/
theorem form_nonpos_of_lorentz {k : ℕ} {N : Matrix (Fin k) (Fin k) ℝ} (hN : Nᵀ = N)
    {g y z : Fin k → ℝ} (hy : N *ᵥ y = g) (hone : 1 ≤ y ⬝ᵥ g)
    (hz : ∀ x : Fin k → ℝ, x ⬝ᵥ (N *ᵥ x) ≤ (x ⬝ᵥ z) ^ 2)
    {x : Fin k → ℝ} (hx : x ⬝ᵥ g = 0) : x ⬝ᵥ (N *ᵥ x) ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have hxy : x ⬝ᵥ (N *ᵥ y) = 0 := by rw [hy, hx]
  have hyx : y ⬝ᵥ (N *ᵥ x) = 0 := by rw [form_swap_of_transpose hN y x, hxy]
  have hyy : y ⬝ᵥ (N *ᵥ y) = y ⬝ᵥ g := by rw [hy]
  have hv := hz ((y ⬝ᵥ z) • x - (x ⬝ᵥ z) • y)
  have hx0 := hz x
  have hexp : ((y ⬝ᵥ z) • x - (x ⬝ᵥ z) • y) ⬝ᵥ (N *ᵥ ((y ⬝ᵥ z) • x - (x ⬝ᵥ z) • y))
      = (y ⬝ᵥ z) ^ 2 * (x ⬝ᵥ (N *ᵥ x)) + (x ⬝ᵥ z) ^ 2 * (y ⬝ᵥ g) := by
    simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, hxy, hyx, hyy]
    ring
  have hzsq : (((y ⬝ᵥ z) • x - (x ⬝ᵥ z) • y) ⬝ᵥ z) ^ 2 = 0 := by
    simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul]
    ring
  rw [hexp, hzsq] at hv
  have h1 : 0 ≤ (y ⬝ᵥ z) ^ 2 * (x ⬝ᵥ (N *ᵥ x)) := mul_nonneg (sq_nonneg _) hpos.le
  have h2 : (x ⬝ᵥ z) ^ 2 * 1 ≤ (x ⬝ᵥ z) ^ 2 * (y ⬝ᵥ g) :=
    mul_le_mul_of_nonneg_left hone (sq_nonneg _)
  linarith

/-- **THE LORENTZ STEP.**  Let `N` be symmetric with `xᵀ N x ≤ (x · z)²` for each `x`: the form
of `N` has one positive direction at most.  Let `N y = g` and `yᵀ g ≥ 1`.  Then `g gᵀ - N` is
positive semidefinite.  The proof is the reverse Cauchy-Schwarz inequality
`(yᵀ g) · xᵀ N x ≤ (x · g)²`, from the probe `(yᵀ g) x - (x · g) y`, which is normal to `g`. -/
theorem posSemidef_atomMatrix_sub_of_lorentz {k : ℕ} {N : Matrix (Fin k) (Fin k) ℝ}
    (hN : Nᵀ = N) {g y z : Fin k → ℝ} (hy : N *ᵥ y = g) (hone : 1 ≤ y ⬝ᵥ g)
    (hz : ∀ x : Fin k → ℝ, x ⬝ᵥ (N *ᵥ x) ≤ (x ⬝ᵥ z) ^ 2) :
    (atomMatrix g - N).PosSemidef := by
  have hherm : (atomMatrix g - N).IsHermitian := isHermitian_of_transpose_eq (by
    rw [Matrix.transpose_sub, transpose_eq_of_isHermitian (posSemidef_atomMatrix g).1, hN])
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hherm, fun x => ?_⟩
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, atom_form_eq_sq, dotProduct_comm g x]
  have hxy : x ⬝ᵥ (N *ᵥ y) = x ⬝ᵥ g := by rw [hy]
  have hyx : y ⬝ᵥ (N *ᵥ x) = x ⬝ᵥ g := by rw [form_swap_of_transpose hN y x, hxy]
  have hyy : y ⬝ᵥ (N *ᵥ y) = y ⬝ᵥ g := by rw [hy]
  have horth : ((y ⬝ᵥ g) • x - (x ⬝ᵥ g) • y) ⬝ᵥ g = 0 := by
    simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul]
    ring
  have hle := form_nonpos_of_lorentz hN hy hone hz horth
  have hexp : ((y ⬝ᵥ g) • x - (x ⬝ᵥ g) • y) ⬝ᵥ (N *ᵥ ((y ⬝ᵥ g) • x - (x ⬝ᵥ g) • y))
      = (y ⬝ᵥ g) * ((y ⬝ᵥ g) * (x ⬝ᵥ (N *ᵥ x)) - (x ⬝ᵥ g) ^ 2) := by
    simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, hxy, hyx, hyy]
    ring
  rw [hexp] at hle
  have hspos : 0 < y ⬝ᵥ g := by linarith
  have hinner : (y ⬝ᵥ g) * (x ⬝ᵥ (N *ᵥ x)) - (x ⬝ᵥ g) ^ 2 ≤ 0 := by
    by_contra hgt
    push Not at hgt
    have := mul_pos hspos hgt
    linarith
  by_cases hneg : x ⬝ᵥ (N *ᵥ x) ≤ 0
  · have := sq_nonneg (x ⬝ᵥ g)
    linarith
  · push Not at hneg
    have hmono : 1 * (x ⬝ᵥ (N *ᵥ x)) ≤ (y ⬝ᵥ g) * (x ⬝ᵥ (N *ᵥ x)) :=
      mul_le_mul_of_nonneg_right hone hneg.le
    linarith

/-- **The converse of the Lorentz step.**  If `g gᵀ - N` is positive semidefinite and `N y = g`,
the number `s = yᵀ g` has `s ≥ 1` or `s ≤ 0`.  The probe is `y`: `s² - s ≥ 0`. -/
theorem one_le_or_nonpos_of_posSemidef_atomMatrix_sub {k : ℕ} {N : Matrix (Fin k) (Fin k) ℝ}
    {g y : Fin k → ℝ} (hy : N *ᵥ y = g) (hpsd : (atomMatrix g - N).PosSemidef) :
    1 ≤ y ⬝ᵥ g ∨ y ⬝ᵥ g ≤ 0 := by
  have hform := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 y
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, atom_form_eq_sq, hy,
    dotProduct_comm g y] at hform
  by_contra hno
  push Not at hno
  nlinarith [mul_pos hno.2 (sub_pos.mpr hno.1)]

/-! ## 3. The exact column lemma at the level of a design -/

/-- **The column form gives domination.**  Let the atom `c` be outside the subset `E`, and let
`N = 1 - S_E` have one positive direction at most (`N ≤ z zᵀ`).  If `N y = g_c` and
`yᵀ g_c ≥ 1`, the subset `E + c` dominates.  In Case I the subset `E` is the pair `Tᶜ - d`, the
vector `y` is `Γ_d g_c` with `Γ_d = N⁻¹`, and the condition is `g_cᵀ Γ_d g_c ≥ 1`. -/
theorem dominates_insert_of_columnForm {m k : ℕ} (D : WeightedDesign m k) {E : Finset (Fin m)}
    {c : Fin m} (hc : c ∉ E) {y z : Fin k → ℝ}
    (hy : (1 - subsetSum D E) *ᵥ y = D.atom c) (hone : 1 ≤ y ⬝ᵥ D.atom c)
    (hz : ∀ x : Fin k → ℝ, x ⬝ᵥ ((1 - subsetSum D E) *ᵥ x) ≤ (x ⬝ᵥ z) ^ 2) :
    Dominates D (insert c E) := by
  have hN : (1 - subsetSum D E)ᵀ = 1 - subsetSum D E := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, subsetSum_transpose]
  have hpsd := posSemidef_atomMatrix_sub_of_lorentz hN hy hone hz
  have heq : subsetSum D (insert c E) - 1 = atomMatrix (D.atom c) - (1 - subsetSum D E) := by
    rw [subsetSum, Finset.sum_insert hc, subsetSum]
    abel
  rw [Dominates, heq]
  exact hpsd

/-- **THE EXACT COLUMN LEMMA.**  Let `T` be a subset with one atom or more, and let `E` be a subset
with no atom of `T`.  Let `Γ` be a right inverse of `N = 1 - S_E`, let `N ≤ z zᵀ`, and let the
column inequality hold: `Σ_{c ∈ T} t_c ≤ tr Γ - Σ_{d ∉ T} t_d g_dᵀ Γ g_d`.  Then some atom `c` of
`T` gives a dominating subset `E + c`.  This is the lemma W-C of the fork W2 report with no chart.
It uses the weight sum through the Parseval identity.  It is field-blind. -/
theorem exists_dominates_insert_of_column {m k : ℕ} (D : WeightedDesign m k)
    {T E : Finset (Fin m)} (hT : T.Nonempty) (hdisj : ∀ c ∈ T, c ∉ E)
    {Γ : Matrix (Fin k) (Fin k) ℝ} {z : Fin k → ℝ} (hinv : (1 - subsetSum D E) * Γ = 1)
    (hz : ∀ x : Fin k → ℝ, x ⬝ᵥ ((1 - subsetSum D E) *ᵥ x) ≤ (x ⬝ᵥ z) ^ 2)
    (hcol : ∑ c ∈ T, D.weight c
      ≤ Matrix.trace Γ - ∑ d ∈ Tᶜ, D.weight d * (D.atom d ⬝ᵥ (Γ *ᵥ D.atom d))) :
    ∃ c ∈ T, Dominates D (insert c E) := by
  obtain ⟨c, hc, hge⟩ := exists_atomForm_ge_one_of_column D hT Γ hcol
  refine ⟨c, hc, dominates_insert_of_columnForm D (hdisj c hc) (y := Γ *ᵥ D.atom c) ?_ ?_ hz⟩
  · rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  · rw [dotProduct_comm]
    exact hge

/-- **THE EXACT COLUMN LEMMA OF WEIGHTED CASE I.**  At a `(6,3)` design, let `d` be an atom of the
complement of the triple `T`, and let `N = 1 - S_{Tᶜ - d}`.  With a right inverse `Γ` of `N`, the
bound `N ≤ z zᵀ`, and the column inequality on `T`, some double exchange `c + Tᶜ - d` dominates.
The conclusion has the shape of the conclusion of `Gtz.WeightedCaseOne`. -/
theorem exists_doubleExchange_of_column (D : WeightedDesign 6 3) {T : Finset (Fin 6)}
    (hT : T.Nonempty) {d : Fin 6} (hd : d ∈ Tᶜ) {Γ : Matrix (Fin 3) (Fin 3) ℝ} {z : Fin 3 → ℝ}
    (hinv : (1 - subsetSum D (Tᶜ.erase d)) * Γ = 1)
    (hz : ∀ x : Fin 3 → ℝ, x ⬝ᵥ ((1 - subsetSum D (Tᶜ.erase d)) *ᵥ x) ≤ (x ⬝ᵥ z) ^ 2)
    (hcol : ∑ c ∈ T, D.weight c
      ≤ Matrix.trace Γ - ∑ d' ∈ Tᶜ, D.weight d' * (D.atom d' ⬝ᵥ (Γ *ᵥ D.atom d'))) :
    ∃ c ∈ T, ∃ d' ∈ Tᶜ, Dominates D (insert c (Tᶜ.erase d')) := by
  obtain ⟨c, hc, hdom⟩ := exists_dominates_insert_of_column D hT
    (fun c hc hmem => (Finset.mem_compl.mp (Finset.mem_of_mem_erase hmem)) hc) hinv hz hcol
  exact ⟨c, hc, d, hd, hdom⟩

/-! ## 4. The six-point form of the complement gap -/

/-- **THE SIX-POINT FORM.**  For each subset `T` and each vector `x`,
`Σ_{c ∈ T} t_c (g_c · x)² - Σ_{d ∉ T} (1 - t_d) (g_d · x)² = -xᵀ (S_{Tᶜ} - 1) x`.  The form of the
complement gap is a signed combination of the squared readings of all atoms, with the weights `t_c`
on `T` and `-(1 - t_d)` on the complement.  In Case I the right side is a form with one positive
direction, and the statement of Case I has no other datum than the atoms and the weights.  The
proof is the Parseval identity at `x`. -/
theorem sixPoint_form_eq_neg_gapForm_compl {m k : ℕ} (D : WeightedDesign m k) (T : Finset (Fin m))
    (x : Fin k → ℝ) :
    ∑ c ∈ T, D.weight c * (D.atom c ⬝ᵥ x) ^ 2
        - ∑ d ∈ Tᶜ, (1 - D.weight d) * (D.atom d ⬝ᵥ x) ^ 2
      = -(x ⬝ᵥ ((subsetSum D Tᶜ - 1) *ᵥ x)) := by
  rw [dominationGap_form]
  have hpars := parseval_weighted_sum_sq D x
  have hsplit := Finset.sum_add_sum_compl T (fun c => D.weight c * (D.atom c ⬝ᵥ x) ^ 2)
  have hexp : ∑ d ∈ Tᶜ, (1 - D.weight d) * (D.atom d ⬝ᵥ x) ^ 2
      = ∑ d ∈ Tᶜ, (D.atom d ⬝ᵥ x) ^ 2 - ∑ d ∈ Tᶜ, D.weight d * (D.atom d ⬝ᵥ x) ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun d _ => by ring
  rw [hexp]
  linarith

end Gtz
