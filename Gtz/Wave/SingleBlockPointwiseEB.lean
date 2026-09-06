/-
# The `E_B` half of the block form is nonpositive at every direction

`Gtz/Wave/SingleBlockFlatTrace.lean` reads one active triple of a crux. On the flat plane
`b^T X a = 0` the block form `q_T` lives on `E_A + E_B`, with `E_A` the directions `c a^T`
(`c` orthogonal to `b`) and `E_B` the directions `b d^T` (`d` orthogonal to `a`). On `E_A`
the form is nonpositive at every direction (`blockSecondForm_vecMulVec_left`). On `E_B` the
form is `q(b d^T) = |b|^4 (|d|^2 - (V d)^T N (V d))`, and that module says that it "has no
fixed sign". Its `E_B` half of the trace law comes from a plane criterion.

**This module shows that the `E_B` form is nonpositive at every direction too**, when the
three atoms of the triple are linearly independent (`V` invertible). The argument is the
Löwner inequality for the level block. Write `A = V V^T`, positive definite, and
`B = A - diag w`, the level block, with `B y = 0` and `N B = 1 - y y^T`. For `d` orthogonal
to `a = V^T y`, the vector `xi = V d` is orthogonal to `y`, so `xi = B eta` with `eta = N xi`.
With `f = (V^T)^{-1} d` one has `A f = xi` and `f^T A f = |d|^2`. Then
`B (eta - f) = xi - (xi - diag(w) f) = diag(w) f`, and the positive semidefiniteness of `B`
gives `0 <= (eta - f)^T diag(w) f`. So

    xi^T N xi = eta^T xi = f^T xi + (eta - f)^T B eta = |d|^2 + (diag(w) f)^T eta
             >= |d|^2 + f^T diag(w) f >= |d|^2.

The inequality is strict for `d` nonzero when the level weights are positive. The
hypothesis on `V` is necessary: a `d0` with `V d0 = 0` is orthogonal to `a` and gives
`q(b d0^T) = |b|^4 > 0`. Under the strict floor the hypothesis is automatic:
`V V^T = B + diag w` is positive definite when `B` is positive semidefinite and `w > 0`
(`isUnit_det_frameV_of_floor`), so `blockSecondForm_vecMulVec_right_nonpos_of_floor` and
`blockSecondForm_vecMulVec_right_neg_of_floor` need only the floor.

**Consequence.** On the flat plane every positive direction of the block form goes through
the cross block `q(c a^T, b d^T) = - 2 s (1 - s) (K c)^T N (V d)`, because the two diagonal
blocks `E_A` and `E_B` are nonpositive.

**The measured record.** The `E_B` form is nonpositive at 3000 of 3000 random tight blocks
with negative level and strict floor and at 1566 of 1566 active blocks of the population
r2..r6 at 256 bits, with largest eigenvalue `-1.03e-5` and `-2.18e-7`. The population
extremum sits at a datum with `w_min = 1.8e-7` and `lambda_min P[T] = 3.3e-7`, the light-atom
boundary, where the inequality becomes an equality
(`scratchpad/fakecrux/logs/qmain_blocklaws.log`, `qmain_blocklaws2.log`).

The proof uses only the four properties of the pseudo-inverse that the parent module uses:
symmetry, positive semidefiniteness, `N y = 0`, and `N B = 1 - y y^T`.
-/
import Mathlib
import Gtz.Wave.SingleBlockFlatTrace

namespace Gtz

open Matrix

/-- The level block `B = V V^T - diag w` of a tight triple. -/
noncomputable def levelBlockOf (frameV : Matrix (Fin 3) (Fin 3) ℝ) (weight : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  frameV * frameVᵀ - Matrix.diagonal weight

/-- The level block is symmetric. -/
theorem levelBlockOf_transpose (frameV : Matrix (Fin 3) (Fin 3) ℝ) (weight : Fin 3 → ℝ) :
    (levelBlockOf frameV weight)ᵀ = levelBlockOf frameV weight := by
  rw [levelBlockOf, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.diagonal_transpose]

/-- The level block kills the tight vector. -/
theorem levelBlockOf_mulVec_tightVec {frameV : Matrix (Fin 3) (Fin 3) ℝ}
    {weight tightVec : Fin 3 → ℝ}
    (htight : (frameV * frameVᵀ) *ᵥ tightVec
      = fun atomIndex => weight atomIndex * tightVec atomIndex) :
    levelBlockOf frameV weight *ᵥ tightVec = 0 := by
  rw [levelBlockOf, Matrix.sub_mulVec, htight]
  funext atomIndex
  simp [Matrix.mulVec_diagonal]

/-- The level block against the range vector of a chart direction: `B f = V (V^T f) - diag(w) f`. -/
theorem levelBlockOf_mulVec (frameV : Matrix (Fin 3) (Fin 3) ℝ) (weight probe : Fin 3 → ℝ) :
    levelBlockOf frameV weight *ᵥ probe
      = frameV *ᵥ (frameVᵀ *ᵥ probe) - Matrix.diagonal weight *ᵥ probe := by
  rw [levelBlockOf, Matrix.sub_mulVec, Matrix.mulVec_mulVec]

/-- **`B N = 1 - y y^T`**, the transpose of the pseudo-inverse identity. -/
theorem levelBlockOf_mul_pseudoInverse {frameV : Matrix (Fin 3) (Fin 3) ℝ}
    {weight tightVec : Fin 3 → ℝ} {pseudoInverse : Matrix (Fin 3) (Fin 3) ℝ}
    (hsymm : pseudoInverseᵀ = pseudoInverse)
    (hinverse : pseudoInverse * levelBlockOf frameV weight = 1 - atomMatrix tightVec) :
    levelBlockOf frameV weight * pseudoInverse = 1 - atomMatrix tightVec := by
  have htrans := congrArg Matrix.transpose hinverse
  rw [Matrix.transpose_mul, hsymm, levelBlockOf_transpose, Matrix.transpose_sub,
    Matrix.transpose_one, atomMatrix, Matrix.transpose_vecMulVec] at htrans
  exact htrans

/-- **Reconstruction on the plane**: `B (N xi) = xi` for `xi` orthogonal to `y`. -/
theorem levelBlockOf_mulVec_pseudoInverse_mulVec {frameV : Matrix (Fin 3) (Fin 3) ℝ}
    {weight tightVec : Fin 3 → ℝ} {pseudoInverse : Matrix (Fin 3) (Fin 3) ℝ}
    (hsymm : pseudoInverseᵀ = pseudoInverse)
    (hinverse : pseudoInverse * levelBlockOf frameV weight = 1 - atomMatrix tightVec)
    {planeVec : Fin 3 → ℝ} (hplane : tightVec ⬝ᵥ planeVec = 0) :
    levelBlockOf frameV weight *ᵥ (pseudoInverse *ᵥ planeVec) = planeVec := by
  rw [Matrix.mulVec_mulVec, levelBlockOf_mul_pseudoInverse hsymm hinverse, Matrix.sub_mulVec,
    Matrix.one_mulVec, atomMatrix, vecMulVec_mulVec_eq, hplane, zero_smul, sub_zero]

/-- **Reconstruction on the plane, the other way**: `N (B r) = r` for `r` orthogonal to `y`. -/
theorem pseudoInverse_mulVec_levelBlockOf_mulVec {frameV : Matrix (Fin 3) (Fin 3) ℝ}
    {weight tightVec : Fin 3 → ℝ} {pseudoInverse : Matrix (Fin 3) (Fin 3) ℝ}
    (hinverse : pseudoInverse * levelBlockOf frameV weight = 1 - atomMatrix tightVec)
    {planeVec : Fin 3 → ℝ} (hplane : tightVec ⬝ᵥ planeVec = 0) :
    pseudoInverse *ᵥ (levelBlockOf frameV weight *ᵥ planeVec) = planeVec := by
  rw [Matrix.mulVec_mulVec, hinverse, Matrix.sub_mulVec, Matrix.one_mulVec, atomMatrix,
    vecMulVec_mulVec_eq, hplane, zero_smul, sub_zero]

/-- **The level block is positive semidefinite**, from the pseudo-inverse. For any `r`, the
plane part `r' = r - (r . y) y` has `B r = B r'` and `r' = N (B r')`, so
`r^T B r = (B r')^T N (B r') >= 0`. -/
theorem levelBlockOf_dotProduct_mulVec_nonneg {frameV : Matrix (Fin 3) (Fin 3) ℝ}
    {weight tightVec : Fin 3 → ℝ} {pseudoInverse : Matrix (Fin 3) (Fin 3) ℝ}
    (htight : (frameV * frameVᵀ) *ᵥ tightVec
      = fun atomIndex => weight atomIndex * tightVec atomIndex)
    (hunit : tightVec ⬝ᵥ tightVec = 1)
    (hpsd : pseudoInverse.PosSemidef)
    (hinverse : pseudoInverse * levelBlockOf frameV weight = 1 - atomMatrix tightVec)
    (probe : Fin 3 → ℝ) :
    0 ≤ probe ⬝ᵥ (levelBlockOf frameV weight *ᵥ probe) := by
  set B := levelBlockOf frameV weight with hBdef
  have hB0 : B *ᵥ tightVec = 0 := levelBlockOf_mulVec_tightVec htight
  have hBsymm : Bᵀ = B := levelBlockOf_transpose frameV weight
  set planeVec : Fin 3 → ℝ := probe - (probe ⬝ᵥ tightVec) • tightVec with hplaneDef
  have hplane : tightVec ⬝ᵥ planeVec = 0 := by
    rw [hplaneDef, dotProduct_sub, dotProduct_smul, hunit, smul_eq_mul, mul_one,
      dotProduct_comm, sub_self]
  have hBplane : B *ᵥ probe = B *ᵥ planeVec := by
    rw [hplaneDef, Matrix.mulVec_sub, Matrix.mulVec_smul, hB0, smul_zero, sub_zero]
  have hyB : tightVec ⬝ᵥ (B *ᵥ planeVec) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hBsymm, hB0, zero_dotProduct]
  have hquad : probe ⬝ᵥ (B *ᵥ probe) = planeVec ⬝ᵥ (B *ᵥ planeVec) := by
    rw [hBplane]
    conv_lhs => rw [show probe = planeVec + (probe ⬝ᵥ tightVec) • tightVec by
      rw [hplaneDef, sub_add_cancel]]
    rw [add_dotProduct, smul_dotProduct, hyB, smul_zero, add_zero]
  have hrec : pseudoInverse *ᵥ (B *ᵥ planeVec) = planeVec :=
    pseudoInverse_mulVec_levelBlockOf_mulVec hinverse hplane
  have hpsd' := hpsd.dotProduct_mulVec_nonneg (B *ᵥ planeVec)
  rw [star_trivial, hrec, dotProduct_comm] at hpsd'
  rw [hquad]
  exact hpsd'

/-- **THE LÖWNER LOWER BOUND OF THE LEVEL BLOCK.**  For `d` orthogonal to `a` and `V`
invertible, with `f = (V^T)^{-1} d`:

    |d|^2 + f^T diag(w) f <= (V d)^T N (V d).

Proof: `xi = V d` is orthogonal to `y`, `eta = N xi` has `B eta = xi`, `A f = xi`, and
`B (eta - f) = diag(w) f`. The positive semidefiniteness of `B` at `eta - f` gives
`f^T diag(w) f <= eta^T diag(w) f = (eta - f)^T B eta = eta^T xi - f^T xi`, and
`f^T xi = |d|^2`, `eta^T xi = xi^T N xi`. -/
theorem loewner_lower_bound {frameV : Matrix (Fin 3) (Fin 3) ℝ}
    {weight tightVec : Fin 3 → ℝ} {pseudoInverse : Matrix (Fin 3) (Fin 3) ℝ}
    (htight : (frameV * frameVᵀ) *ᵥ tightVec
      = fun atomIndex => weight atomIndex * tightVec atomIndex)
    (hunit : tightVec ⬝ᵥ tightVec = 1)
    (hsymm : pseudoInverseᵀ = pseudoInverse) (hpsd : pseudoInverse.PosSemidef)
    (hinverse : pseudoInverse * (frameV * frameVᵀ - Matrix.diagonal weight)
      = 1 - atomMatrix tightVec)
    (hdet : IsUnit frameV.det)
    {probe : Fin 3 → ℝ} (hprobe : probe ⬝ᵥ (frameVᵀ *ᵥ tightVec) = 0) :
    probe ⬝ᵥ probe
      + ((frameVᵀ)⁻¹ *ᵥ probe) ⬝ᵥ (Matrix.diagonal weight *ᵥ ((frameVᵀ)⁻¹ *ᵥ probe))
      ≤ (frameV *ᵥ probe) ⬝ᵥ (pseudoInverse *ᵥ (frameV *ᵥ probe)) := by
  have hinv : pseudoInverse * levelBlockOf frameV weight = 1 - atomMatrix tightVec := hinverse
  have hBsymm : (levelBlockOf frameV weight)ᵀ = levelBlockOf frameV weight :=
    levelBlockOf_transpose frameV weight
  obtain ⟨rangeVec, hrangeDef⟩ : ∃ r : Fin 3 → ℝ, r = frameV *ᵥ probe := ⟨_, rfl⟩
  obtain ⟨eta, hetaDef⟩ : ∃ e : Fin 3 → ℝ, e = pseudoInverse *ᵥ rangeVec := ⟨_, rfl⟩
  obtain ⟨lift, hliftDef⟩ : ∃ f : Fin 3 → ℝ, f = (frameVᵀ)⁻¹ *ᵥ probe := ⟨_, rfl⟩
  rw [← hrangeDef, ← hliftDef]
  -- the range vector `xi = V d` is orthogonal to the tight vector
  have hrangePlane : tightVec ⬝ᵥ rangeVec = 0 := by
    have h1 := dotProduct_mulVec_transpose frameVᵀ probe tightVec
    rw [Matrix.transpose_transpose] at h1
    rw [dotProduct_comm, hrangeDef, h1]
    exact hprobe
  -- `B eta = xi`
  have hBeta : levelBlockOf frameV weight *ᵥ eta = rangeVec := by
    rw [hetaDef]
    exact levelBlockOf_mulVec_pseudoInverse_mulVec hsymm hinv hrangePlane
  -- `V^T f = d` and `A f = xi`
  have hdetT : IsUnit (frameVᵀ).det := by rwa [Matrix.det_transpose]
  have hliftBack : frameVᵀ *ᵥ lift = probe := by
    rw [hliftDef, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetT, Matrix.one_mulVec]
  have hAlift : frameV *ᵥ (frameVᵀ *ᵥ lift) = rangeVec := by rw [hliftBack, hrangeDef]
  have hBlift : levelBlockOf frameV weight *ᵥ lift
      = rangeVec - Matrix.diagonal weight *ᵥ lift := by
    rw [levelBlockOf_mulVec, hAlift]
  -- `|d|^2 = f . xi`
  have hnorm : probe ⬝ᵥ probe = lift ⬝ᵥ rangeVec := by
    rw [← hAlift, ← dotProduct_mulVec_transpose frameV lift (frameVᵀ *ᵥ lift), hliftBack]
  -- `B (eta - f) = diag(w) f`
  have hBdiff : levelBlockOf frameV weight *ᵥ (eta - lift) = Matrix.diagonal weight *ᵥ lift := by
    rw [Matrix.mulVec_sub, hBeta, hBlift, sub_sub_cancel]
  -- positive semidefiniteness of `B` at `eta - f`
  have hpsdB : 0 ≤ (eta - lift) ⬝ᵥ (levelBlockOf frameV weight *ᵥ (eta - lift)) :=
    levelBlockOf_dotProduct_mulVec_nonneg htight hunit hpsd hinv (eta - lift)
  rw [hBdiff, sub_dotProduct] at hpsdB
  -- `eta . xi - f . xi = (diag(w) f) . eta`
  have hcross : eta ⬝ᵥ rangeVec - lift ⬝ᵥ rangeVec
      = (Matrix.diagonal weight *ᵥ lift) ⬝ᵥ eta := by
    rw [← sub_dotProduct, ← hBeta, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hBsymm,
      hBdiff]
  have hetaForm : rangeVec ⬝ᵥ (pseudoInverse *ᵥ rangeVec) = eta ⬝ᵥ rangeVec := by
    rw [hetaDef, dotProduct_comm]
  have hdot : eta ⬝ᵥ (Matrix.diagonal weight *ᵥ lift)
      = (Matrix.diagonal weight *ᵥ lift) ⬝ᵥ eta := dotProduct_comm _ _
  rw [hetaForm, hnorm]
  linarith

/-- `f^T diag(w) f` is nonnegative for nonnegative weights. -/
theorem dotProduct_diagonal_mulVec_nonneg {weight probe : Fin 3 → ℝ}
    (hweight0 : ∀ atomIndex, 0 ≤ weight atomIndex) :
    0 ≤ probe ⬝ᵥ (Matrix.diagonal weight *ᵥ probe) := by
  rw [dotProduct]
  refine Finset.sum_nonneg fun atomIndex _ => ?_
  rw [Matrix.mulVec_diagonal,
    show probe atomIndex * (weight atomIndex * probe atomIndex)
      = weight atomIndex * (probe atomIndex * probe atomIndex) by ring]
  exact mul_nonneg (hweight0 atomIndex) (mul_self_nonneg _)

/-- `f^T diag(w) f` is positive for positive weights and `f` nonzero. -/
theorem dotProduct_diagonal_mulVec_pos {weight probe : Fin 3 → ℝ}
    (hweight0 : ∀ atomIndex, 0 < weight atomIndex) (hne : probe ≠ 0) :
    0 < probe ⬝ᵥ (Matrix.diagonal weight *ᵥ probe) := by
  obtain ⟨atomIndex, hatom⟩ := Function.ne_iff.mp hne
  rw [dotProduct]
  refine Finset.sum_pos' (fun other _ => ?_) ⟨atomIndex, Finset.mem_univ _, ?_⟩
  · rw [Matrix.mulVec_diagonal,
      show probe other * (weight other * probe other)
        = weight other * (probe other * probe other) by ring]
    exact mul_nonneg (le_of_lt (hweight0 other)) (mul_self_nonneg _)
  · rw [Matrix.mulVec_diagonal,
      show probe atomIndex * (weight atomIndex * probe atomIndex)
        = weight atomIndex * (probe atomIndex * probe atomIndex) by ring]
    exact mul_pos (hweight0 atomIndex) (mul_self_pos.mpr hatom)

/-- **THE `E_B` FORM IS NONPOSITIVE AT EVERY DIRECTION.**  For `d` orthogonal to `a` and `V`
invertible, `q(b d^T) = |b|^4 (|d|^2 - (V d)^T N (V d)) <= 0`, by the Löwner lower bound
`(V d)^T N (V d) >= |d|^2` of the level block. -/
theorem blockSecondForm_vecMulVec_right_nonpos {frameV frameK : Matrix (Fin 3) (Fin 3) ℝ}
    {weight tightVec : Fin 3 → ℝ} {pseudoInverse : Matrix (Fin 3) (Fin 3) ℝ}
    (htight : (frameV * frameVᵀ) *ᵥ tightVec
      = fun atomIndex => weight atomIndex * tightVec atomIndex)
    (hunit : tightVec ⬝ᵥ tightVec = 1)
    (hweight0 : ∀ atomIndex, 0 ≤ weight atomIndex)
    (hsymm : pseudoInverseᵀ = pseudoInverse) (hpsd : pseudoInverse.PosSemidef)
    (hinverse : pseudoInverse * (frameV * frameVᵀ - Matrix.diagonal weight)
      = 1 - atomMatrix tightVec)
    (hdet : IsUnit frameV.det)
    {probe : Fin 3 → ℝ} (hprobe : probe ⬝ᵥ (frameVᵀ *ᵥ tightVec) = 0) :
    blockSecondForm frameV frameK (frameVᵀ *ᵥ tightVec) (frameKᵀ *ᵥ tightVec) pseudoInverse
        (Matrix.vecMulVec (frameKᵀ *ᵥ tightVec) probe) ≤ 0 := by
  rw [blockSecondForm_vecMulVec_right frameV frameK _ _ pseudoInverse hprobe]
  have hbound := loewner_lower_bound htight hunit hsymm hpsd hinverse hdet hprobe
  have hterm := dotProduct_diagonal_mulVec_nonneg (probe := (frameVᵀ)⁻¹ *ᵥ probe) hweight0
  have hkey : probe ⬝ᵥ probe ≤ (frameV *ᵥ probe) ⬝ᵥ (pseudoInverse *ᵥ (frameV *ᵥ probe)) := by
    linarith
  have hprod := mul_nonneg (sq_nonneg ((frameKᵀ *ᵥ tightVec) ⬝ᵥ (frameKᵀ *ᵥ tightVec)))
    (sub_nonneg.mpr hkey)
  rw [mul_sub] at hprod
  linarith

/-- **THE `E_B` FORM IS NEGATIVE AT EVERY NONZERO DIRECTION** under the strict floor
`0 < w < 1`: the weight term `f^T diag(w) f` of the Löwner bound is positive, and `|b|^2 = 1 - s`
is positive. -/
theorem blockSecondForm_vecMulVec_right_neg {frameV frameK : Matrix (Fin 3) (Fin 3) ℝ}
    {weight tightVec : Fin 3 → ℝ} {pseudoInverse : Matrix (Fin 3) (Fin 3) ℝ}
    (hframe : frameV * frameVᵀ + frameK * frameKᵀ = 1)
    (htight : (frameV * frameVᵀ) *ᵥ tightVec
      = fun atomIndex => weight atomIndex * tightVec atomIndex)
    (hunit : tightVec ⬝ᵥ tightVec = 1)
    (hweight0 : ∀ atomIndex, 0 < weight atomIndex) (hweight1 : ∀ atomIndex, weight atomIndex < 1)
    (hsymm : pseudoInverseᵀ = pseudoInverse) (hpsd : pseudoInverse.PosSemidef)
    (hinverse : pseudoInverse * (frameV * frameVᵀ - Matrix.diagonal weight)
      = 1 - atomMatrix tightVec)
    (hdet : IsUnit frameV.det)
    {probe : Fin 3 → ℝ} (hprobe : probe ⬝ᵥ (frameVᵀ *ᵥ tightVec) = 0) (hne : probe ≠ 0) :
    blockSecondForm frameV frameK (frameVᵀ *ᵥ tightVec) (frameKᵀ *ᵥ tightVec) pseudoInverse
        (Matrix.vecMulVec (frameKᵀ *ᵥ tightVec) probe) < 0 := by
  rw [blockSecondForm_vecMulVec_right frameV frameK _ _ pseudoInverse hprobe]
  have hbound := loewner_lower_bound htight hunit hsymm hpsd hinverse hdet hprobe
  have hliftNe : (frameVᵀ)⁻¹ *ᵥ probe ≠ 0 := by
    intro hzero
    have hdetT : IsUnit (frameVᵀ).det := by rwa [Matrix.det_transpose]
    have hback : frameVᵀ *ᵥ ((frameVᵀ)⁻¹ *ᵥ probe) = probe := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetT, Matrix.one_mulVec]
    rw [hzero, Matrix.mulVec_zero] at hback
    exact hne hback.symm
  have hterm := dotProduct_diagonal_mulVec_pos hweight0 hliftNe
  have hkey : probe ⬝ᵥ probe < (frameV *ᵥ probe) ⬝ᵥ (pseudoInverse *ᵥ (frameV *ᵥ probe)) := by
    linarith
  have hbb : (frameKᵀ *ᵥ tightVec) ⬝ᵥ (frameKᵀ *ᵥ tightVec) = 1 - chartMassOf weight tightVec :=
    dotProduct_complementPart_self hframe htight hunit
  have hmass1 : chartMassOf weight tightVec < 1 :=
    chartMass_lt_one hweight1 (sum_sq_eq_one_of_dotProduct hunit)
  have hbpos : 0 < (frameKᵀ *ᵥ tightVec) ⬝ᵥ (frameKᵀ *ᵥ tightVec) := by rw [hbb]; linarith
  have hprod := mul_pos (pow_pos hbpos 2) (sub_pos.mpr hkey)
  rw [mul_sub] at hprod
  linarith

/-- **THE CHART BLOCK IS INVERTIBLE UNDER THE STRICT FLOOR.**  `V V^T = B + diag w` with `B`
positive semidefinite and `w > 0`, so `V^T x = 0` forces `x^T diag(w) x <= 0`, hence `x = 0`.
The invertibility hypothesis of the pointwise law is therefore automatic at a tight block
with positive level weights. -/
theorem isUnit_det_frameV_of_floor {frameV : Matrix (Fin 3) (Fin 3) ℝ}
    {weight tightVec : Fin 3 → ℝ} {pseudoInverse : Matrix (Fin 3) (Fin 3) ℝ}
    (htight : (frameV * frameVᵀ) *ᵥ tightVec
      = fun atomIndex => weight atomIndex * tightVec atomIndex)
    (hunit : tightVec ⬝ᵥ tightVec = 1)
    (hweight0 : ∀ atomIndex, 0 < weight atomIndex)
    (hpsd : pseudoInverse.PosSemidef)
    (hinverse : pseudoInverse * (frameV * frameVᵀ - Matrix.diagonal weight)
      = 1 - atomMatrix tightVec) :
    IsUnit frameV.det := by
  rw [isUnit_iff_ne_zero]
  intro hdet
  have hdetT : (frameVᵀ).det = 0 := by rw [Matrix.det_transpose]; exact hdet
  obtain ⟨probe, hne, hVx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
  have hinv : pseudoInverse * levelBlockOf frameV weight = 1 - atomMatrix tightVec := hinverse
  have hB := levelBlockOf_dotProduct_mulVec_nonneg htight hunit hpsd hinv probe
  have hw := dotProduct_diagonal_mulVec_pos hweight0 hne
  have hA : probe ⬝ᵥ ((frameV * frameVᵀ) *ᵥ probe) = 0 := by
    rw [← Matrix.mulVec_mulVec, hVx, Matrix.mulVec_zero, dotProduct_zero]
  have hsplit : probe ⬝ᵥ (levelBlockOf frameV weight *ᵥ probe)
      = probe ⬝ᵥ ((frameV * frameVᵀ) *ᵥ probe)
        - probe ⬝ᵥ (Matrix.diagonal weight *ᵥ probe) := by
    rw [levelBlockOf, Matrix.sub_mulVec, dotProduct_sub]
  linarith

/-- **THE `E_B` FORM IS NONPOSITIVE AT EVERY DIRECTION, UNDER THE STRICT FLOOR ALONE.**  The
invertibility of `V` comes from the floor. -/
theorem blockSecondForm_vecMulVec_right_nonpos_of_floor {frameV frameK : Matrix (Fin 3) (Fin 3) ℝ}
    {weight tightVec : Fin 3 → ℝ} {pseudoInverse : Matrix (Fin 3) (Fin 3) ℝ}
    (htight : (frameV * frameVᵀ) *ᵥ tightVec
      = fun atomIndex => weight atomIndex * tightVec atomIndex)
    (hunit : tightVec ⬝ᵥ tightVec = 1)
    (hweight0 : ∀ atomIndex, 0 < weight atomIndex)
    (hsymm : pseudoInverseᵀ = pseudoInverse) (hpsd : pseudoInverse.PosSemidef)
    (hinverse : pseudoInverse * (frameV * frameVᵀ - Matrix.diagonal weight)
      = 1 - atomMatrix tightVec)
    {probe : Fin 3 → ℝ} (hprobe : probe ⬝ᵥ (frameVᵀ *ᵥ tightVec) = 0) :
    blockSecondForm frameV frameK (frameVᵀ *ᵥ tightVec) (frameKᵀ *ᵥ tightVec) pseudoInverse
        (Matrix.vecMulVec (frameKᵀ *ᵥ tightVec) probe) ≤ 0 :=
  blockSecondForm_vecMulVec_right_nonpos htight hunit (fun atomIndex => le_of_lt (hweight0 atomIndex))
    hsymm hpsd hinverse (isUnit_det_frameV_of_floor htight hunit hweight0 hpsd hinverse) hprobe

/-- **THE `E_B` FORM IS NEGATIVE AT EVERY NONZERO DIRECTION, UNDER THE STRICT FLOOR ALONE.** -/
theorem blockSecondForm_vecMulVec_right_neg_of_floor {frameV frameK : Matrix (Fin 3) (Fin 3) ℝ}
    {weight tightVec : Fin 3 → ℝ} {pseudoInverse : Matrix (Fin 3) (Fin 3) ℝ}
    (hframe : frameV * frameVᵀ + frameK * frameKᵀ = 1)
    (htight : (frameV * frameVᵀ) *ᵥ tightVec
      = fun atomIndex => weight atomIndex * tightVec atomIndex)
    (hunit : tightVec ⬝ᵥ tightVec = 1)
    (hweight0 : ∀ atomIndex, 0 < weight atomIndex) (hweight1 : ∀ atomIndex, weight atomIndex < 1)
    (hsymm : pseudoInverseᵀ = pseudoInverse) (hpsd : pseudoInverse.PosSemidef)
    (hinverse : pseudoInverse * (frameV * frameVᵀ - Matrix.diagonal weight)
      = 1 - atomMatrix tightVec)
    {probe : Fin 3 → ℝ} (hprobe : probe ⬝ᵥ (frameVᵀ *ᵥ tightVec) = 0) (hne : probe ≠ 0) :
    blockSecondForm frameV frameK (frameVᵀ *ᵥ tightVec) (frameKᵀ *ᵥ tightVec) pseudoInverse
        (Matrix.vecMulVec (frameKᵀ *ᵥ tightVec) probe) < 0 :=
  blockSecondForm_vecMulVec_right_neg hframe htight hunit hweight0 hweight1 hsymm hpsd hinverse
    (isUnit_det_frameV_of_floor htight hunit hweight0 hpsd hinverse) hprobe hne

end Gtz
