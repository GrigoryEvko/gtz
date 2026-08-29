/-
# The spike domination bridge

A spike atom is an atom of the form `sqrt(L) d` with `d` a unit vector.  The
subset sum of a pair plus the spike atom is the abstract spike-triple matrix
`S + L d d^T`.  With a positive defect entry, the strict domination of the
spiked triple is EQUIVALENT to the strict Schur condition of the base pair on
the plane orthogonal to `d`:

```
  (x^T S d)^2 < (s + L - 1) * x^T (S - 1) x   for all nonzero x with x . d = 0 .
```

This is the exact finite criterion of the spike face.  It replaces the
first-order slope analysis at the boundary of Target A: no epsilon and no
limit appears in the statement.
-/
import Gtz.Wave.SpikeCompressionInvariance
import Gtz.Reduction.StressMassGap
import Gtz.LinAlg.PsdKit

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

variable {m : ℕ}

/-- **STRICT DOMINATION GIVES THE STRICT SCHUR CONDITION.**  The minimizer of
the split form over the defect coordinate is the completed square. -/
theorem perp_schur_strict_of_posDef {S : Matrix (Fin 3) (Fin 3) ℝ}
    (hsym : Sᵀ = S) {d : Fin 3 → ℝ} (hunit : d ⬝ᵥ d = 1) {spikeLev : ℝ}
    (hentry : 0 < d ⬝ᵥ (S *ᵥ d) + spikeLev - 1)
    (hpos : (S + spikeLev • atomMatrix d - 1).PosDef)
    {x : Fin 3 → ℝ} (hx : x ≠ 0) (hperp : x ⬝ᵥ d = 0) :
    (x ⬝ᵥ (S *ᵥ d)) ^ 2
      < (d ⬝ᵥ (S *ᵥ d) + spikeLev - 1) * (x ⬝ᵥ ((S - 1) *ᵥ x)) := by
  have hne : x + (-((x ⬝ᵥ (S *ᵥ d)) / (d ⬝ᵥ (S *ᵥ d) + spikeLev - 1))) • d
      ≠ 0 := by
    intro hzero
    apply hx
    have hdot : x ⬝ᵥ (x
        + (-((x ⬝ᵥ (S *ᵥ d)) / (d ⬝ᵥ (S *ᵥ d) + spikeLev - 1))) • d) = 0 := by
      rw [hzero, dotProduct_zero]
    rw [dotProduct_add, dotProduct_smul, hperp, smul_eq_mul, mul_zero,
      add_zero] at hdot
    exact eq_zero_of_dotProduct_self_eq_zero hdot
  have hval := (Matrix.posDef_iff_dotProduct_mulVec.mp hpos).2 hne
  rw [star_trivial,
    spikeGap_form_split hsym hunit spikeLev x hperp
      (-((x ⬝ᵥ (S *ᵥ d)) / (d ⬝ᵥ (S *ᵥ d) + spikeLev - 1)))] at hval
  have hcancel : -((x ⬝ᵥ (S *ᵥ d)) / (d ⬝ᵥ (S *ᵥ d) + spikeLev - 1))
      * (d ⬝ᵥ (S *ᵥ d) + spikeLev - 1) = -(x ⬝ᵥ (S *ᵥ d)) := by
    rw [neg_mul, div_mul_cancel₀ _ (ne_of_gt hentry)]
  have hcross : -((x ⬝ᵥ (S *ᵥ d)) / (d ⬝ᵥ (S *ᵥ d) + spikeLev - 1))
      * (x ⬝ᵥ (S *ᵥ d)) * (d ⬝ᵥ (S *ᵥ d) + spikeLev - 1)
      = -((x ⬝ᵥ (S *ᵥ d)) ^ 2) := by
    calc -((x ⬝ᵥ (S *ᵥ d)) / (d ⬝ᵥ (S *ᵥ d) + spikeLev - 1))
          * (x ⬝ᵥ (S *ᵥ d)) * (d ⬝ᵥ (S *ᵥ d) + spikeLev - 1)
        = -((x ⬝ᵥ (S *ᵥ d)) / (d ⬝ᵥ (S *ᵥ d) + spikeLev - 1))
          * (d ⬝ᵥ (S *ᵥ d) + spikeLev - 1) * (x ⬝ᵥ (S *ᵥ d)) := by ring
      _ = -(x ⬝ᵥ (S *ᵥ d)) * (x ⬝ᵥ (S *ᵥ d)) := by rw [hcancel]
      _ = -((x ⬝ᵥ (S *ᵥ d)) ^ 2) := by ring
  have hsq : (-((x ⬝ᵥ (S *ᵥ d)) / (d ⬝ᵥ (S *ᵥ d) + spikeLev - 1))) ^ 2
      * (d ⬝ᵥ (S *ᵥ d) + spikeLev - 1) ^ 2 = (x ⬝ᵥ (S *ᵥ d)) ^ 2 := by
    calc (-((x ⬝ᵥ (S *ᵥ d)) / (d ⬝ᵥ (S *ᵥ d) + spikeLev - 1))) ^ 2
          * (d ⬝ᵥ (S *ᵥ d) + spikeLev - 1) ^ 2
        = (-((x ⬝ᵥ (S *ᵥ d)) / (d ⬝ᵥ (S *ᵥ d) + spikeLev - 1))
          * (d ⬝ᵥ (S *ᵥ d) + spikeLev - 1)) ^ 2 := by ring
      _ = (-(x ⬝ᵥ (S *ᵥ d))) ^ 2 := by rw [hcancel]
      _ = (x ⬝ᵥ (S *ᵥ d)) ^ 2 := by ring
  nlinarith [mul_pos hentry hval, hcross, hsq]

/-- **THE SPIKE-TRIPLE CRITERION.**  With a positive defect entry, strict
domination of the spiked triple is equivalent to the strict Schur condition
on the orthogonal plane. -/
theorem spike_posDef_iff_perp_schur_strict {S : Matrix (Fin 3) (Fin 3) ℝ}
    (hsym : Sᵀ = S) {d : Fin 3 → ℝ} (hunit : d ⬝ᵥ d = 1) {spikeLev : ℝ}
    (hentry : 0 < d ⬝ᵥ (S *ᵥ d) + spikeLev - 1) :
    (S + spikeLev • atomMatrix d - 1).PosDef
      ↔ ∀ x : Fin 3 → ℝ, x ≠ 0 → x ⬝ᵥ d = 0 →
          (x ⬝ᵥ (S *ᵥ d)) ^ 2
            < (d ⬝ᵥ (S *ᵥ d) + spikeLev - 1) * (x ⬝ᵥ ((S - 1) *ᵥ x)) := by
  constructor
  · intro hpos x hx hperp
    exact perp_schur_strict_of_posDef hsym hunit hentry hpos hx hperp
  · intro hall
    by_contra hnot
    obtain ⟨x, hx, hperp, hbound⟩ :=
      exists_perp_schur_refusal_of_not_posDef hsym hunit hentry hnot
    exact absurd hbound (not_le.mpr (hall x hx hperp))

/-- A spike atom adds one rank-one defect term to the subset sum. -/
theorem subsetSum_insert_spike {k : ℕ} (D : WeightedDesign m k)
    {T : Finset (Fin m)} {e : Fin m} (he : e ∉ T) {spikeLev : ℝ}
    (hlev : 0 ≤ spikeLev) {d : Fin k → ℝ}
    (hatom : D.atom e = Real.sqrt spikeLev • d) :
    subsetSum D (insert e T) = subsetSum D T + spikeLev • atomMatrix d := by
  rw [subsetSum, Finset.sum_insert he, hatom, atomMatrix_smul,
    Real.sq_sqrt hlev, ← subsetSum]
  exact add_comm _ _

/-- **THE EXACT FINITE CRITERION OF THE SPIKE FACE.**  At a design with a
spike atom, the strict domination of a spiked set is the strict Schur
condition of the base set on the plane orthogonal to the defect direction.
No epsilon and no limit appears. -/
theorem dominatesStrict_insert_spike_iff (D : WeightedDesign m 3)
    {T : Finset (Fin m)} {e : Fin m} (he : e ∉ T) {spikeLev : ℝ}
    (hlev : 0 ≤ spikeLev) {d : Fin 3 → ℝ} (hunit : d ⬝ᵥ d = 1)
    (hatom : D.atom e = Real.sqrt spikeLev • d)
    (hentry : 0 < d ⬝ᵥ (subsetSum D T *ᵥ d) + spikeLev - 1) :
    (subsetSum D (insert e T) - 1).PosDef
      ↔ ∀ x : Fin 3 → ℝ, x ≠ 0 → x ⬝ᵥ d = 0 →
          (x ⬝ᵥ (subsetSum D T *ᵥ d)) ^ 2
            < (d ⬝ᵥ (subsetSum D T *ᵥ d) + spikeLev - 1)
              * (x ⬝ᵥ ((subsetSum D T - 1) *ᵥ x)) := by
  rw [subsetSum_insert_spike D he hlev hatom]
  exact spike_posDef_iff_perp_schur_strict (transpose_subsetSum D T) hunit
    hentry

/-- **THE COMPRESSION BOUND AT A DESIGN.**  A spiked set that does not
strictly dominate gives an orthogonal probe whose compression form is at
most the squared cross reading over the defect entry. -/
theorem exists_compression_bound_of_spike_not_posDef (D : WeightedDesign m 3)
    {T : Finset (Fin m)} {e : Fin m} (he : e ∉ T) {spikeLev : ℝ}
    (hlev : 0 ≤ spikeLev) {d : Fin 3 → ℝ} (hunit : d ⬝ᵥ d = 1)
    (hatom : D.atom e = Real.sqrt spikeLev • d)
    (hentry : 0 < d ⬝ᵥ (subsetSum D T *ᵥ d) + spikeLev - 1)
    (hnot : ¬ (subsetSum D (insert e T) - 1).PosDef) :
    ∃ x : Fin 3 → ℝ, x ≠ 0 ∧ x ⬝ᵥ d = 0
      ∧ x ⬝ᵥ ((subsetSum D T - 1) *ᵥ x)
          ≤ (x ⬝ᵥ (subsetSum D T *ᵥ d)) ^ 2
            / (d ⬝ᵥ (subsetSum D T *ᵥ d) + spikeLev - 1) := by
  rw [subsetSum_insert_spike D he hlev hatom] at hnot
  exact compression_form_le_of_spike_refusal (transpose_subsetSum D T) hunit
    hentry hnot

end Gtz
