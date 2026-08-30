/-
# The exact gap-to-parallel identity behind reverse Lorentz Cauchy

For an invertible symmetric form `K` and two vectors on its `-1` shell, put

```
  q = x^T K⁻¹ y,
  r = K⁻¹ (y + q x).
```

Then `r` is `K⁻¹`-orthogonal to `x`, and the rank-one completed form satisfies

```
  (K + xx^T) r = y + q x,
  r^T (K + xx^T) r = q^2 - 1.
```

If the completed form is positive semidefinite, equality in reverse Cauchy is
therefore EXACTLY the parallel relation `y = -q x`.  This exports the local
calculation previously buried inside `one_lt_sq_inv_cross_reading` and gives
the circuit-plane Lorentz excesses a concrete merge residual.
-/
import Gtz.Wave.FourSetPsdLayer

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

open Matrix

/-- The cleared parallel residual for two vectors in an invertible form. -/
noncomputable def lorentzParallelResidual {k : ℕ}
    (K : Matrix (Fin k) (Fin k) ℝ) (x y : Fin k → ℝ) : Fin k → ℝ :=
  K⁻¹ *ᵥ (y + (x ⬝ᵥ (K⁻¹ *ᵥ y)) • x)

/-- The cleared residual is inverse-orthogonal to its first shell vector. -/
theorem lorentzParallelResidual_orthogonal {k : ℕ}
    {K : Matrix (Fin k) (Fin k) ℝ}
    {x y : Fin k → ℝ} (hrx : x ⬝ᵥ (K⁻¹ *ᵥ x) = -1) :
    x ⬝ᵥ lorentzParallelResidual K x y = 0 := by
  simp only [lorentzParallelResidual, Matrix.mulVec_add, Matrix.mulVec_smul,
    dotProduct_add, dotProduct_smul, smul_eq_mul, hrx]
  ring

/-- **THE PARALLEL RESIDUAL IMAGE.**  The completed form sends the residual
to the literal failure of `y` to be `-q x`. -/
theorem pairShift_mulVec_lorentzParallelResidual {k : ℕ}
    {K : Matrix (Fin k) (Fin k) ℝ}
    (hKunit : IsUnit K.det) {x y : Fin k → ℝ}
    (hrx : x ⬝ᵥ (K⁻¹ *ᵥ x) = -1) :
    (K + atomMatrix x) *ᵥ lorentzParallelResidual K x y
      = y + (x ⬝ᵥ (K⁻¹ *ᵥ y)) • x := by
  have horth := lorentzParallelResidual_orthogonal hrx (y := y)
  have hKmul : K *ᵥ lorentzParallelResidual K x y
      = y + (x ⬝ᵥ (K⁻¹ *ᵥ y)) • x := by
    simp only [lorentzParallelResidual, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv K hKunit, Matrix.one_mulVec]
  rw [Matrix.add_mulVec, hKmul, atomMatrix_mulVec_eq_smul, horth, zero_smul,
    add_zero]

/-- **THE REVERSE-CAUCHY GAP IS RESIDUAL ENERGY.** -/
theorem lorentzParallelResidual_energy_eq_sq_sub_one {k : ℕ}
    {K : Matrix (Fin k) (Fin k) ℝ} (hKsymm : Kᵀ = K)
    (hKunit : IsUnit K.det) {x y : Fin k → ℝ}
    (hrx : x ⬝ᵥ (K⁻¹ *ᵥ x) = -1)
    (hry : y ⬝ᵥ (K⁻¹ *ᵥ y) = -1) :
    lorentzParallelResidual K x y ⬝ᵥ
        ((K + atomMatrix x) *ᵥ lorentzParallelResidual K x y)
      = (x ⬝ᵥ (K⁻¹ *ᵥ y)) ^ 2 - 1 := by
  have hKinvsymm : (K⁻¹)ᵀ = K⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hKsymm]
  have hflip : y ⬝ᵥ (K⁻¹ *ᵥ x) = x ⬝ᵥ (K⁻¹ *ᵥ y) :=
    dot_mulVec_comm hKinvsymm y x
  rw [pairShift_mulVec_lorentzParallelResidual hKunit hrx]
  have hself : (y + (x ⬝ᵥ (K⁻¹ *ᵥ y)) • x) ⬝ᵥ
      (K⁻¹ *ᵥ (y + (x ⬝ᵥ (K⁻¹ *ᵥ y)) • x))
        = (x ⬝ᵥ (K⁻¹ *ᵥ y)) ^ 2 - 1 := by
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add,
      add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [hry, hflip, hrx]
    ring
  rw [dotProduct_comm]
  change (y + (x ⬝ᵥ (K⁻¹ *ᵥ y)) • x) ⬝ᵥ
      (K⁻¹ *ᵥ (y + (x ⬝ᵥ (K⁻¹ *ᵥ y)) • x))
    = (x ⬝ᵥ (K⁻¹ *ᵥ y)) ^ 2 - 1
  exact hself

/-- **EQUALITY IN REVERSE CAUCHY IS EXACTLY PARALLELISM.** -/
theorem invCross_sq_eq_one_iff_eq_neg_smul {k : ℕ}
    {K : Matrix (Fin k) (Fin k) ℝ} (hKsymm : Kᵀ = K)
    (hKunit : IsUnit K.det) {x y : Fin k → ℝ}
    (hrx : x ⬝ᵥ (K⁻¹ *ᵥ x) = -1)
    (hry : y ⬝ᵥ (K⁻¹ *ᵥ y) = -1)
    (hpsd : (K + atomMatrix x).PosSemidef) :
    (x ⬝ᵥ (K⁻¹ *ᵥ y)) ^ 2 = 1
      ↔ y = -(x ⬝ᵥ (K⁻¹ *ᵥ y)) • x := by
  constructor
  · intro heq
    have henergy := lorentzParallelResidual_energy_eq_sq_sub_one
      hKsymm hKunit hrx hry
    rw [heq, sub_self] at henergy
    have hnull := mulVec_eq_zero_of_posSemidef_of_dotProduct_zero hpsd henergy
    have himage := pairShift_mulVec_lorentzParallelResidual hKunit hrx
      (y := y)
    rw [hnull] at himage
    simpa only [neg_smul] using eq_neg_of_add_eq_zero_left himage.symm
  · intro hparallel
    let q := x ⬝ᵥ (K⁻¹ *ᵥ y)
    have hparallel' : y = (-q) • x := by
      simpa only [q] using hparallel
    have hsum : y + q • x = 0 := by
      calc
        y + q • x = (-q) • x + q • x := by rw [hparallel']
        _ = 0 := by rw [← add_smul]; simp
    have hresidual : lorentzParallelResidual K x y = 0 := by
      rw [lorentzParallelResidual, show x ⬝ᵥ (K⁻¹ *ᵥ y) = q from rfl,
        hsum, Matrix.mulVec_zero]
    have henergy := lorentzParallelResidual_energy_eq_sq_sub_one
      hKsymm hKunit hrx hry
    rw [hresidual, zero_dotProduct] at henergy
    linarith

/-! ## The design-side consumer -/

/-- For two weak completions of a positive pair, the inverse-cross excess is
the PSD energy of their explicit cleared parallel residual. -/
theorem pairInvCross_sq_sub_one_eq_parallelResidual_energy
    (D : WeightedDesign 6 3) (htie : IsTie D)
    {first second completionOne completionTwo : Fin 6}
    (hfirstSecond : first ≠ second)
    (hOneFirst : completionOne ≠ first) (hOneSecond : completionOne ≠ second)
    (hTwoFirst : completionTwo ≠ first) (hTwoSecond : completionTwo ≠ second)
    (hminor : 0 < pairGapMinor (D.atom first) (D.atom second))
    (hdomOne : Dominates D {first, second, completionOne})
    (hdomTwo : Dominates D {first, second, completionTwo}) :
    let pairGap := subsetSum D {first, second} - 1
    lorentzParallelResidual pairGap (D.atom completionOne) (D.atom completionTwo)
        ⬝ᵥ ((pairGap + atomMatrix (D.atom completionOne)) *ᵥ
          lorentzParallelResidual pairGap (D.atom completionOne) (D.atom completionTwo))
      = (D.atom completionOne ⬝ᵥ (pairGap⁻¹ *ᵥ D.atom completionTwo)) ^ 2 - 1 := by
  let pairGap := subsetSum D {first, second} - 1
  have hsymm : pairGapᵀ = pairGap := by
    dsimp only [pairGap]
    rw [Matrix.transpose_sub, subsetSum_transpose, Matrix.transpose_one]
  have hunit : IsUnit pairGap.det := by
    dsimp only [pairGap]
    rw [det_subsetSum_pair_sub_one_eq_neg_pairGapMinor D hfirstSecond]
    exact isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr (ne_of_gt hminor))
  have hselfOne := pairInv_reading_eq_neg_one_of_dominates_of_isTie
    D htie hfirstSecond hOneFirst hOneSecond hminor hdomOne
  have hselfTwo := pairInv_reading_eq_neg_one_of_dominates_of_isTie
    D htie hfirstSecond hTwoFirst hTwoSecond hminor hdomTwo
  exact lorentzParallelResidual_energy_eq_sq_sub_one hsymm hunit hselfOne hselfTwo

/-- At a primitive tie, zero inverse-cross excess of two weak completions is
equivalent to an actual parallel pair, and is therefore impossible. -/
theorem pairInvCross_sq_eq_one_iff_parallel
    (D : WeightedDesign 6 3) (htie : IsTie D)
    {first second completionOne completionTwo : Fin 6}
    (hfirstSecond : first ≠ second)
    (hOneFirst : completionOne ≠ first) (hOneSecond : completionOne ≠ second)
    (hTwoFirst : completionTwo ≠ first) (hTwoSecond : completionTwo ≠ second)
    (hminor : 0 < pairGapMinor (D.atom first) (D.atom second))
    (hdomOne : Dominates D {first, second, completionOne})
    (hdomTwo : Dominates D {first, second, completionTwo}) :
    let pairGap := subsetSum D {first, second} - 1
    (D.atom completionOne ⬝ᵥ (pairGap⁻¹ *ᵥ D.atom completionTwo)) ^ 2 = 1
      ↔ ∃ ratio : ℝ, D.atom completionTwo = ratio • D.atom completionOne := by
  let pairGap := subsetSum D {first, second} - 1
  have hsymm : pairGapᵀ = pairGap := by
    dsimp only [pairGap]
    rw [Matrix.transpose_sub, subsetSum_transpose, Matrix.transpose_one]
  have hunit : IsUnit pairGap.det := by
    dsimp only [pairGap]
    rw [det_subsetSum_pair_sub_one_eq_neg_pairGapMinor D hfirstSecond]
    exact isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr (ne_of_gt hminor))
  have hselfOne := pairInv_reading_eq_neg_one_of_dominates_of_isTie
    D htie hfirstSecond hOneFirst hOneSecond hminor hdomOne
  have hselfTwo := pairInv_reading_eq_neg_one_of_dominates_of_isTie
    D htie hfirstSecond hTwoFirst hTwoSecond hminor hdomTwo
  have hpsd := posSemidef_pairShift_add_atom_of_dominates
    D hOneFirst hOneSecond hdomOne
  constructor
  · intro heq
    have hparallel := (invCross_sq_eq_one_iff_eq_neg_smul
      hsymm hunit hselfOne hselfTwo hpsd).mp heq
    exact ⟨-(D.atom completionOne ⬝ᵥ (pairGap⁻¹ *ᵥ D.atom completionTwo)),
      by simpa only [neg_smul] using hparallel⟩
  · rintro ⟨ratio, hparallel⟩
    have hcross : D.atom completionOne ⬝ᵥ
        (pairGap⁻¹ *ᵥ D.atom completionTwo) = -ratio := by
      rw [hparallel, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, hselfOne]
      ring
    apply (invCross_sq_eq_one_iff_eq_neg_smul
      hsymm hunit hselfOne hselfTwo hpsd).mpr
    calc
      D.atom completionTwo = ratio • D.atom completionOne := hparallel
      _ = -(-ratio) • D.atom completionOne := by simp
      _ = -(D.atom completionOne ⬝ᵥ
          (pairGap⁻¹ *ᵥ D.atom completionTwo)) • D.atom completionOne := by
            rw [hcross]

end Gtz
