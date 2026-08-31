/-
# The four explicit null rows of a four-three tie

For a corank-one `(4,3)` tie write `1-P = c c^T`.  The diagonal law is
`3 c_i^2 = 1-t_i`.  The weak triple omitting `i` has an unnormalised null row

`q_i(j) = 0` if `j=i`, and `q_i(j)=1/(3c_j)` otherwise.

The exact balance `sum_i t_i q_i = c` makes four one-sided readings rigid:
if `v` is orthogonal to `c` and every `v.q_i <= 0`, then all four readings
vanish and the four rows force `v=0`.
-/
import Gtz.Wave.FourThreeTieSectionRecentering

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3200000

namespace Gtz

open Matrix Finset

/-- The unnormalised null row of the triple omitting `excluded`. -/
noncomputable def fourThreeNullRow
    (coVector : Fin 4 → ℝ) (excluded : Fin 4) : Fin 4 → ℝ :=
  fun label => if label = excluded then 0 else 1/(3*coVector label)

theorem fourThree_coVector_ne_zero
    (weight coVector : Fin 4 → ℝ)
    (hpos : ∀ label, 0 < weight label)
    (hsum : ∑ label, weight label = 1)
    (hsq : ∀ label, 3*coVector label^2 = 1-weight label)
    (label : Fin 4) : coVector label ≠ 0 := by
  have hlt := weight_lt_one_of_simplex (k := 3) (by norm_num) hpos hsum label
  intro hzero
  have h := hsq label
  rw [hzero, zero_pow (by norm_num), mul_zero] at h
  linarith

/-- Each null row reads the co-vector as one. -/
theorem dotProduct_fourThreeNullRow_coVector
    (weight coVector : Fin 4 → ℝ)
    (hpos : ∀ label, 0 < weight label)
    (hsum : ∑ label, weight label = 1)
    (hsq : ∀ label, 3*coVector label^2 = 1-weight label)
    (excluded : Fin 4) :
    coVector ⬝ᵥ fourThreeNullRow coVector excluded = 1 := by
  have hc0 := fourThree_coVector_ne_zero weight coVector hpos hsum hsq 0
  have hc1 := fourThree_coVector_ne_zero weight coVector hpos hsum hsq 1
  have hc2 := fourThree_coVector_ne_zero weight coVector hpos hsum hsq 2
  have hc3 := fourThree_coVector_ne_zero weight coVector hpos hsum hsq 3
  fin_cases excluded <;>
    simp [fourThreeNullRow, dotProduct, Fin.sum_univ_four] <;>
    field_simp [hc0, hc1, hc2, hc3] <;> ring

/-- The positive-weight average of the four null rows is the co-vector. -/
theorem sum_weight_smul_fourThreeNullRow
    (weight coVector : Fin 4 → ℝ)
    (hpos : ∀ label, 0 < weight label)
    (hsum : ∑ label, weight label = 1)
    (hsq : ∀ label, 3*coVector label^2 = 1-weight label) :
    ∑ excluded, weight excluded • fourThreeNullRow coVector excluded
      = coVector := by
  have hc0 := fourThree_coVector_ne_zero weight coVector hpos hsum hsq 0
  have hc1 := fourThree_coVector_ne_zero weight coVector hpos hsum hsq 1
  have hc2 := fourThree_coVector_ne_zero weight coVector hpos hsum hsq 2
  have hc3 := fourThree_coVector_ne_zero weight coVector hpos hsum hsq 3
  have hs0 := hsq 0
  have hs1 := hsq 1
  have hs2 := hsq 2
  have hs3 := hsq 3
  have hsum' := hsum
  rw [Fin.sum_univ_four] at hsum'
  funext label
  fin_cases label <;>
    simp [fourThreeNullRow, Fin.sum_univ_four] <;>
    field_simp [hc0, hc1, hc2, hc3] <;> nlinarith

/-- **THE FOUR NULL ROWS HAVE A TRIVIAL ONE-SIDED KERNEL.** -/
theorem eq_zero_of_fourThreeNullRow_readings_nonpos
    (weight coVector vector : Fin 4 → ℝ)
    (hpos : ∀ label, 0 < weight label)
    (hsum : ∑ label, weight label = 1)
    (hsq : ∀ label, 3*coVector label^2 = 1-weight label)
    (horth : coVector ⬝ᵥ vector = 0)
    (hread : ∀ excluded,
      vector ⬝ᵥ fourThreeNullRow coVector excluded ≤ 0) :
    vector = 0 := by
  have hrowSum := sum_weight_smul_fourThreeNullRow
    weight coVector hpos hsum hsq
  have hbalance : ∑ excluded,
      weight excluded
        * (vector ⬝ᵥ fourThreeNullRow coVector excluded) = 0 := by
    calc
      ∑ excluded, weight excluded
          * (vector ⬝ᵥ fourThreeNullRow coVector excluded)
        = vector ⬝ᵥ
            (∑ excluded, weight excluded •
              fourThreeNullRow coVector excluded) := by
                rw [dotProduct_sum]
                apply Finset.sum_congr rfl
                intro excluded _
                rw [dotProduct_smul]
                simp only [smul_eq_mul]
      _ = vector ⬝ᵥ coVector := by rw [hrowSum]
      _ = 0 := by rw [dotProduct_comm, horth]
  have htermNonpos : ∀ excluded ∈ (Finset.univ : Finset (Fin 4)),
      weight excluded
        * (vector ⬝ᵥ fourThreeNullRow coVector excluded) ≤ 0 := by
    intro excluded _
    exact mul_nonpos_of_nonneg_of_nonpos (hpos excluded).le (hread excluded)
  have htermZero := (Finset.sum_eq_zero_iff_of_nonpos htermNonpos).mp hbalance
  have hreadZero (excluded : Fin 4) :
      vector ⬝ᵥ fourThreeNullRow coVector excluded = 0 := by
    have hproduct := htermZero excluded (Finset.mem_univ excluded)
    exact (mul_eq_zero.mp hproduct).resolve_left (hpos excluded).ne'
  have h0 := hreadZero 0
  have h1 := hreadZero 1
  have h2 := hreadZero 2
  have h3 := hreadZero 3
  simp [fourThreeNullRow, dotProduct, Fin.sum_univ_four] at h0 h1 h2 h3
  let x0 := vector 0*((coVector 0)⁻¹*3⁻¹)
  let x1 := vector 1*((coVector 1)⁻¹*3⁻¹)
  let x2 := vector 2*((coVector 2)⁻¹*3⁻¹)
  let x3 := vector 3*((coVector 3)⁻¹*3⁻¹)
  have hx0 : x0 = 0 := by dsimp only [x0, x1, x2, x3] at *; linarith
  have hx1 : x1 = 0 := by dsimp only [x0, x1, x2, x3] at *; linarith
  have hx2 : x2 = 0 := by dsimp only [x0, x1, x2, x3] at *; linarith
  have hx3 : x3 = 0 := by dsimp only [x0, x1, x2, x3] at *; linarith
  have hc0 := fourThree_coVector_ne_zero weight coVector hpos hsum hsq 0
  have hc1 := fourThree_coVector_ne_zero weight coVector hpos hsum hsq 1
  have hc2 := fourThree_coVector_ne_zero weight coVector hpos hsum hsq 2
  have hc3 := fourThree_coVector_ne_zero weight coVector hpos hsum hsq 3
  have hv0 : vector 0 = 0 :=
    (mul_eq_zero.mp hx0).resolve_right
      (mul_ne_zero (inv_ne_zero hc0) (by norm_num))
  have hv1 : vector 1 = 0 :=
    (mul_eq_zero.mp hx1).resolve_right
      (mul_ne_zero (inv_ne_zero hc1) (by norm_num))
  have hv2 : vector 2 = 0 :=
    (mul_eq_zero.mp hx2).resolve_right
      (mul_ne_zero (inv_ne_zero hc2) (by norm_num))
  have hv3 : vector 3 = 0 :=
    (mul_eq_zero.mp hx3).resolve_right
      (mul_ne_zero (inv_ne_zero hc3) (by norm_num))
  funext label
  fin_cases label
  · exact hv0
  · exact hv1
  · exact hv2
  · exact hv3

/-- Three rows through one split target already kill a range vector: the
weighted row identity recovers the omitted fourth reading. -/
theorem eq_zero_of_fourThreeNullRow_three_readings
    (weight coVector vector : Fin 4 → ℝ)
    (hpos : ∀ label, 0 < weight label)
    (hsum : ∑ label, weight label = 1)
    (hsq : ∀ label, 3*coVector label^2 = 1-weight label)
    (horth : coVector ⬝ᵥ vector = 0)
    (target : Fin 4)
    (hread : ∀ excluded, excluded ≠ target →
      vector ⬝ᵥ fourThreeNullRow coVector excluded = 0) :
    vector = 0 := by
  have hrowSum := sum_weight_smul_fourThreeNullRow
    weight coVector hpos hsum hsq
  have hbalance : ∑ excluded,
      weight excluded
        * (vector ⬝ᵥ fourThreeNullRow coVector excluded) = 0 := by
    calc
      _ = vector ⬝ᵥ (∑ excluded,
          weight excluded • fourThreeNullRow coVector excluded) := by
            rw [dotProduct_sum]
            apply Finset.sum_congr rfl
            intro excluded _
            rw [dotProduct_smul]
            simp only [smul_eq_mul]
      _ = vector ⬝ᵥ coVector := by rw [hrowSum]
      _ = 0 := by rw [dotProduct_comm, horth]
  have hsingle : ∑ excluded,
      weight excluded
        * (vector ⬝ᵥ fourThreeNullRow coVector excluded)
      = weight target
          * (vector ⬝ᵥ fourThreeNullRow coVector target) := by
    rw [Finset.sum_eq_single target]
    · intro excluded _ hne
      rw [hread excluded hne, mul_zero]
    · simp
  rw [hsingle] at hbalance
  have htarget : vector ⬝ᵥ fourThreeNullRow coVector target = 0 :=
    (mul_eq_zero.mp hbalance).resolve_left (hpos target).ne'
  apply eq_zero_of_fourThreeNullRow_readings_nonpos
    weight coVector vector hpos hsum hsq horth
  intro excluded
  by_cases h : excluded = target
  · rw [h, htarget]
  · rw [hread excluded h]

end Gtz
