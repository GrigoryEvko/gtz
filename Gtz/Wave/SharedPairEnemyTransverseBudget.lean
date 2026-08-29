/-
# The finite transverse budget of a shared-pair enemy

Let `M` be the singular positive-semidefinite gap of the dominator in the
deflated frame, with null vector `u`.  Put

```
  A = M + v v^T,
  N = A - w w^T.
```

The nonblind reading `alpha = v.u != 0` makes `A` positive definite in the
Target-A application.  Instead of introducing a global pseudoinverse, choose
the unique transverse solution `z` of

```
  M z = alpha w - beta v,   beta = w.u.
```

The inverse reading then splits exactly into the null currency `beta^2` and
the transverse currency `(alpha w-beta v).z`.  If the downdate `N` is an
enemy, rank-one Schur forces the transverse currency above
`alpha^2-beta^2`.  The final theorem rewrites that difference using the null
equation of the shared-pair block.
-/
import Gtz.LinAlg.SchurRankOne
import Gtz.Wave.StrictPairLeverageFloor

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

variable {k : ℕ}

/-- The repaired inverse produces the transverse solution automatically.  The
proof only uses symmetry of the singular base and its named null vector. -/
theorem repairedInverse_is_kernelSolution
    (M : Matrix (Fin k) (Fin k) ℝ) (u v w : Fin k → ℝ) (alpha beta : ℝ)
    (hMsymm : Mᵀ = M) (hnull : M *ᵥ u = 0)
    (halpha : v ⬝ᵥ u = alpha) (hbeta : w ⬝ᵥ u = beta)
    (hbase : (M + atomMatrix v).PosDef) :
    M *ᵥ (alpha • ((M + atomMatrix v)⁻¹ *ᵥ w))
      = alpha • w - beta • v := by
  let base := M + atomMatrix v
  let inverseRead := base⁻¹ *ᵥ w
  have hunit : IsUnit base.det :=
    isUnit_iff_ne_zero.mpr (ne_of_gt hbase.det_pos)
  have hbaseSolve : base *ᵥ inverseRead = w := by
    dsimp only [inverseRead]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv base hunit,
      Matrix.one_mulVec]
  have hsplit : M *ᵥ inverseRead + (v ⬝ᵥ inverseRead) • v = w := by
    simpa only [base, Matrix.add_mulVec, atomMatrix_mulVec_eq_smul] using hbaseSolve
  have horth : u ⬝ᵥ (M *ᵥ inverseRead) = 0 := by
    rw [dot_mulVec_comm hMsymm u inverseRead, hnull, dotProduct_zero]
  have hreading : alpha * (v ⬝ᵥ inverseRead) = beta := by
    have hdot := congrArg (fun value => u ⬝ᵥ value) hsplit
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, horth,
      zero_add] at hdot
    rw [dotProduct_comm u v, dotProduct_comm u w, halpha, hbeta] at hdot
    nlinarith
  change M *ᵥ (alpha • inverseRead) = alpha • w - beta • v
  rw [Matrix.mulVec_smul]
  funext coordinate
  have hcoordinate := congrFun hsplit coordinate
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hcoordinate ⊢
  linear_combination alpha * hcoordinate - v coordinate * hreading

/-- **THE INVERSE/TRANSVERSE SPLIT.**  A transverse solution for the singular
base computes the inverse reading of its rank-one repair exactly. -/
theorem invReading_sq_mul_eq_sq_add_transverse_of_kernel_solution
    (M : Matrix (Fin k) (Fin k) ℝ) (u v w z : Fin k → ℝ) (alpha beta : ℝ)
    (hnull : M *ᵥ u = 0)
    (halpha : v ⬝ᵥ u = alpha) (hbeta : w ⬝ᵥ u = beta)
    (halphaNe : alpha ≠ 0)
    (hsolve : M *ᵥ z = alpha • w - beta • v)
    (hbase : (M + atomMatrix v).PosDef) :
    alpha ^ 2 * (w ⬝ᵥ ((M + atomMatrix v)⁻¹ *ᵥ w))
      = beta ^ 2 + (alpha • w - beta • v) ⬝ᵥ z := by
  let candidate : Fin k → ℝ :=
    ((1 : ℝ) / alpha) • z + ((beta - v ⬝ᵥ z) / alpha ^ 2) • u
  have hcandidateReading : v ⬝ᵥ candidate = beta / alpha := by
    dsimp only [candidate]
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul,
      halpha]
    field_simp [halphaNe]
    simp only [smul_eq_mul]
    field_simp [halphaNe]
    ring
  have hMcandidate : M *ᵥ candidate = alpha⁻¹ • (alpha • w - beta • v) := by
    dsimp only [candidate]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hsolve,
      hnull, smul_zero, add_zero]
    simp only [one_div]
  have hcandidateSolves : (M + atomMatrix v) *ᵥ candidate = w := by
    rw [Matrix.add_mulVec, hMcandidate, atomMatrix_mulVec_eq_smul,
      hcandidateReading]
    funext coordinate
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    field_simp [halphaNe]
    ring
  have hunit : IsUnit (M + atomMatrix v).det :=
    isUnit_iff_ne_zero.mpr (ne_of_gt hbase.det_pos)
  have hinverse : (M + atomMatrix v)⁻¹ *ᵥ w = candidate := by
    rw [← hcandidateSolves, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
  rw [hinverse]
  dsimp only [candidate]
  simp only [dotProduct_add, dotProduct_smul, sub_dotProduct,
    smul_dotProduct, smul_eq_mul, hbeta]
  field_simp [halphaNe]
  ring

/-- **AN ENEMY MUST PAY TRANSVERSE CURRENCY.**  If the repaired positive base
loses positive semidefiniteness after downdating by `w`, then the transverse
solution costs strictly more than `alpha^2-beta^2`. -/
theorem sq_sub_sq_lt_transverse_of_enemy_downdate
    (M : Matrix (Fin k) (Fin k) ℝ) (u v w z : Fin k → ℝ) (alpha beta : ℝ)
    (hnull : M *ᵥ u = 0)
    (halpha : v ⬝ᵥ u = alpha) (hbeta : w ⬝ᵥ u = beta)
    (halphaNe : alpha ≠ 0)
    (hsolve : M *ᵥ z = alpha • w - beta • v)
    (hbase : (M + atomMatrix v).PosDef)
    (henemy : ¬ ((M + atomMatrix v) - atomMatrix w).PosSemidef) :
    alpha ^ 2 - beta ^ 2 < (alpha • w - beta • v) ⬝ᵥ z := by
  have hnotLe : ¬ w ⬝ᵥ ((M + atomMatrix v)⁻¹ *ᵥ w) ≤ 1 := by
    intro hle
    apply henemy
    simpa only [atomMatrix] using
      (posSemidef_sub_vecMulVec_iff (M + atomMatrix v) hbase w).mpr hle
  have hreading : 1 < w ⬝ᵥ ((M + atomMatrix v)⁻¹ *ᵥ w) :=
    lt_of_not_ge hnotLe
  have hsplit := invReading_sq_mul_eq_sq_add_transverse_of_kernel_solution
    M u v w z alpha beta hnull halpha hbeta halphaNe hsolve hbase
  have halphaSq : 0 < alpha ^ 2 := sq_pos_of_ne_zero halphaNe
  nlinarith

/-- **THE NULL-EQUATION CONVERSION.**  In the finite deflation shared-pair
block, `alpha^2-beta^2` is exactly the inserted overshoot excess plus the two
shared-pair readings of the dominator null vector. -/
theorem nullReading_sq_sub_sq_eq_overshootExcess_add_pairReadings
    (M : Matrix (Fin k) (Fin k) ℝ) (u a b v w : Fin k → ℝ)
    (insertWeight alpha beta : ℝ)
    (hshape : M = atomMatrix a + atomMatrix b + atomMatrix w
      - (1 - insertWeight) • 1 - insertWeight • atomMatrix v)
    (hnull : M *ᵥ u = 0) (hunit : u ⬝ᵥ u = 1)
    (halpha : v ⬝ᵥ u = alpha) (hbeta : w ⬝ᵥ u = beta) :
    alpha ^ 2 - beta ^ 2
      = (1 - insertWeight) * (alpha ^ 2 - 1)
          + (a ⬝ᵥ u) ^ 2 + (b ⬝ᵥ u) ^ 2 := by
  have hquad := congrArg (fun value => u ⬝ᵥ value) hnull
  rw [hshape] at hquad
  simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, atomMatrix_mulVec_eq_smul, dotProduct_sub,
    dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_zero] at hquad
  rw [dotProduct_comm u a, dotProduct_comm u b, dotProduct_comm u w,
    dotProduct_comm u v, hunit, halpha, hbeta] at hquad
  nlinarith

/-- **THE FINITE SHARED-PAIR ENEMY BUDGET.**  In the actual finite-deflation
shape, an enemy pays for the inserted overshoot excess and both readings of
the shared pair by one transverse solve. -/
theorem overshootExcess_add_pairReadings_lt_transverse_of_enemy_downdate
    (M : Matrix (Fin k) (Fin k) ℝ) (u a b v w z : Fin k → ℝ)
    (insertWeight alpha beta : ℝ)
    (hshape : M = atomMatrix a + atomMatrix b + atomMatrix w
      - (1 - insertWeight) • 1 - insertWeight • atomMatrix v)
    (hnull : M *ᵥ u = 0) (hunit : u ⬝ᵥ u = 1)
    (halpha : v ⬝ᵥ u = alpha) (hbeta : w ⬝ᵥ u = beta)
    (halphaNe : alpha ≠ 0)
    (hsolve : M *ᵥ z = alpha • w - beta • v)
    (hbase : (M + atomMatrix v).PosDef)
    (henemy : ¬ ((M + atomMatrix v) - atomMatrix w).PosSemidef) :
    (1 - insertWeight) * (alpha ^ 2 - 1)
        + (a ⬝ᵥ u) ^ 2 + (b ⬝ᵥ u) ^ 2
      < (alpha • w - beta • v) ⬝ᵥ z := by
  have hbudget := sq_sub_sq_lt_transverse_of_enemy_downdate
    M u v w z alpha beta hnull halpha hbeta halphaNe hsolve hbase henemy
  have hcurrency := nullReading_sq_sub_sq_eq_overshootExcess_add_pairReadings
    M u a b v w insertWeight alpha beta hshape hnull hunit halpha hbeta
  rw [← hcurrency]
  exact hbudget

/-- The preceding finite enemy budget with its transverse solution supplied
canonically by the repaired inverse.  This is the form consumed by Target A. -/
theorem overshootExcess_add_pairReadings_lt_repairedInverseCurrency
    (M : Matrix (Fin k) (Fin k) ℝ) (u a b v w : Fin k → ℝ)
    (insertWeight alpha beta : ℝ)
    (hshape : M = atomMatrix a + atomMatrix b + atomMatrix w
      - (1 - insertWeight) • 1 - insertWeight • atomMatrix v)
    (hMsymm : Mᵀ = M) (hnull : M *ᵥ u = 0) (hunit : u ⬝ᵥ u = 1)
    (halpha : v ⬝ᵥ u = alpha) (hbeta : w ⬝ᵥ u = beta)
    (halphaNe : alpha ≠ 0)
    (hbase : (M + atomMatrix v).PosDef)
    (henemy : ¬ ((M + atomMatrix v) - atomMatrix w).PosSemidef) :
    (1 - insertWeight) * (alpha ^ 2 - 1)
        + (a ⬝ᵥ u) ^ 2 + (b ⬝ᵥ u) ^ 2
      < (alpha • w - beta • v) ⬝ᵥ
          (alpha • ((M + atomMatrix v)⁻¹ *ᵥ w)) := by
  have hsolve := repairedInverse_is_kernelSolution
    M u v w alpha beta hMsymm hnull halpha hbeta hbase
  exact overshootExcess_add_pairReadings_lt_transverse_of_enemy_downdate
    M u a b v w (alpha • ((M + atomMatrix v)⁻¹ *ᵥ w))
      insertWeight alpha beta hshape hnull hunit halpha hbeta halphaNe hsolve
      hbase henemy

end Gtz
