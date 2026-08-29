/-
# The Schur criterion of a spike triple

A spike triple adds one rank-one term `L d d^T` to a pair sum.  Along the
defect direction the entry is `s + L - 1`, and the strict domination of the
triple is a Schur condition on the orthogonal slice: for every nonzero `x`
orthogonal to `d`,

```
  (s + L - 1) * x^T (S - 1) x > (x^T S d)^2 .
```

The proof is one completed square in the split `y = x + alpha d`.  At large
`L` the condition tends to positivity of the compression of `S - 1` on
`d^perp`, and the correction carries the factor `(x^T S d)^2`, the numerator
of the spike-face slope.
-/
import Gtz.Wave.FiniteDeflationCriterion

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

/-- The quadratic form of the spike-triple gap, in the split `y = x + a d`
with `x` orthogonal to the unit defect direction `d`. -/
theorem spikeGap_form_split {S : Matrix (Fin 3) (Fin 3) ℝ}
    (hsym : Sᵀ = S) {d : Fin 3 → ℝ} (hunit : d ⬝ᵥ d = 1) (spikeLev : ℝ)
    (x : Fin 3 → ℝ) (hperp : x ⬝ᵥ d = 0) (a : ℝ) :
    (x + a • d) ⬝ᵥ ((S + spikeLev • atomMatrix d - 1) *ᵥ (x + a • d))
      = x ⬝ᵥ ((S - 1) *ᵥ x) + 2 * a * (x ⬝ᵥ (S *ᵥ d))
        + a ^ 2 * (d ⬝ᵥ (S *ᵥ d) + spikeLev - 1) := by
  have hdx : d ⬝ᵥ x = 0 := by rw [dotProduct_comm]; exact hperp
  have hSxd : d ⬝ᵥ (S *ᵥ x) = x ⬝ᵥ (S *ᵥ d) := by
    calc d ⬝ᵥ (S *ᵥ x) = (d ᵥ* S) ⬝ᵥ x := Matrix.dotProduct_mulVec d S x
      _ = (d ᵥ* Sᵀ) ⬝ᵥ x := by rw [hsym]
      _ = (S *ᵥ d) ⬝ᵥ x := by rw [Matrix.vecMul_transpose]
      _ = x ⬝ᵥ (S *ᵥ d) := dotProduct_comm _ _
  have hAtom : atomMatrix d *ᵥ (x + a • d) = a • d := by
    rw [atomMatrix_mulVec, dotProduct_add, dotProduct_smul, hdx, hunit]
    simp
  rw [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, hAtom,
    Matrix.one_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul,
    Matrix.sub_mulVec, Matrix.one_mulVec]
  simp only [dotProduct_add, add_dotProduct, dotProduct_sub, sub_dotProduct,
    dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_smul]
  rw [hSxd, hdx, hperp, hunit]
  ring

/-- **THE SPIKE-TRIPLE SCHUR REFUSAL.**  If the spike triple does not
strictly dominate and the defect entry is positive, then some nonzero `x`
orthogonal to `d` has

`(s + L - 1) * x^T (S - 1) x <= (x^T S d)^2`. -/
theorem exists_perp_schur_refusal_of_not_posDef {S : Matrix (Fin 3) (Fin 3) ℝ}
    (hsym : Sᵀ = S) {d : Fin 3 → ℝ} (hunit : d ⬝ᵥ d = 1) {spikeLev : ℝ}
    (hentry : 0 < d ⬝ᵥ (S *ᵥ d) + spikeLev - 1)
    (hnot : ¬ (S + spikeLev • atomMatrix d - 1).PosDef) :
    ∃ x : Fin 3 → ℝ, x ≠ 0 ∧ x ⬝ᵥ d = 0
      ∧ (d ⬝ᵥ (S *ᵥ d) + spikeLev - 1) * (x ⬝ᵥ ((S - 1) *ᵥ x))
          ≤ (x ⬝ᵥ (S *ᵥ d)) ^ 2 := by
  by_contra hall
  push Not at hall
  apply hnot
  have hgapSym : (S + spikeLev • atomMatrix d - 1).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_smul,
      Matrix.transpose_one, hsym,
      transpose_eq_of_isHermitian (posSemidef_atomMatrix d).1]
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hgapSym, fun y hy => ?_⟩
  rw [star_trivial]
  set a : ℝ := y ⬝ᵥ d with ha
  set x : Fin 3 → ℝ := y - a • d with hx
  have hperp : x ⬝ᵥ d = 0 := by
    rw [hx, sub_dotProduct, smul_dotProduct, hunit, smul_eq_mul, mul_one,
      ← ha, sub_self]
  have hsplit : y = x + a • d := by
    rw [hx]
    abel
  rw [hsplit, spikeGap_form_split hsym hunit spikeLev x hperp a]
  set entry : ℝ := d ⬝ᵥ (S *ᵥ d) + spikeLev - 1 with hentryDef
  set cross : ℝ := x ⬝ᵥ (S *ᵥ d) with hcross
  set base : ℝ := x ⬝ᵥ ((S - 1) *ᵥ x) with hbase
  rcases eq_or_ne x 0 with hxzero | hxne
  · have hazero : a ≠ 0 := by
      intro haz
      apply hy
      rw [hsplit, hxzero, haz, zero_smul, add_zero]
    have hbase0 : base = 0 := by
      rw [hbase, hxzero]
      simp
    have hcross0 : cross = 0 := by
      rw [hcross, hxzero]
      simp
    rw [hbase0, hcross0]
    have hsq : 0 < a ^ 2 :=
      lt_of_le_of_ne (sq_nonneg a) (Ne.symm (pow_ne_zero 2 hazero))
    nlinarith [hsq, hentry]
  · have hstrict := hall x hxne hperp
    -- entry * base > cross ^ 2; minimize the quadratic in `a`
    nlinarith [sq_nonneg (entry * a + cross), hentry,
      mul_pos hentry hentry, hstrict, sq_nonneg a]

end Gtz
