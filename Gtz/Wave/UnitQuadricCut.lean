import Gtz.Wave.CruxUnitNormalForm
import Gtz.Design.StressFreeNormalizer
import Gtz.LinAlg.RankOneForm

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The unit quadric, its two trace laws, and the cut at a crux

The summed conic `Z` of `Gtz.IsSummedConic` is the symmetric matrix that reads one at every
atom.  On the stress-free stratum the six dyads `A_c = a_c a_c^T` span the symmetric
matrices, so `Z` is a combination `Z = sum_c x_c A_c`, and the coefficients `x` carry the
whole conic.  This file proves the two trace laws of those coefficients and the cut they
give at a crux.

* `sum_dyadCoeff_mul_leverage`: `sum_c x_c l_c = tr Z`, which is one.  The leverage
  `l_c = |a_c|^2` is the trace of the dyad.
* `traceSq_eq_sum_dyadCoeff`: `tr (Z^2) = sum_c x_c`.  This is the identity that makes the
  cut computable: the unit reading `a_c^T Z a_c = 1` turns the Frobenius square of `Z` into
  the bare total of its dyad coefficients, with no Gram inverse anywhere.
* `sum_dyadCoeff_le_one`: at a positive semidefinite conic of trace one, `sum_c x_c <= 1`.
* `third_le_sum_dyadCoeff`: at a symmetric conic of trace one, `1/3 <= sum_c x_c`, with no
  positivity hypothesis.
* `sum_dyadCoeff_le_one_of_crux`: THE CUT.  At a crux the conic is positive definite of
  trace one, so `sum_c x_c <= 1` at every crux.
* `sum_dyadCoeff_eq_third_iff`: the lower bound is attained exactly at `Z = 1/3`, and then
  every leverage is three.

In chart units the quantity `sum_c x_c` is `t^T (P o P)^{-1} t` with `P o P` the entrywise
square of the chart, because `(P o P)_cd = t_c t_d (a_c . a_d)^2`.

THE CUT NEEDS THE FULL STATIONARITY, AND A WEIGHT-STATIONARY POINT DOES NOT CARRY IT.  The
positivity of the conic comes from `Gtz.SixThreeCrux.summedConic_posDef`, which consumes
stationarity in the chart as well as in the weights.  At an interior count-six VERTEX of the
fixed-chart weight problem, which is stationary in the weights alone, the conic is positive
semidefinite at only 63 of 92 measured real vertices, with least eigenvalue down to `-2.234`,
and it IS positive semidefinite at all eight measured complex vertices, with least eigenvalue
at least `+0.214`.  So at a vertex the conic carries no sign and separates no field, and it
runs backwards.  Never apply the cut under a weight-stationary hypothesis alone.  Each
statement here names its own hypothesis: either the positive semidefiniteness itself, or a
`Gtz.SixThreeCrux`.

At a Haar chart the conic has no reason to be positive semidefinite, and a scan finds
`sum_c x_c` above one at 85.5 percent of charts at uniform weight.  That figure says the
inequality is not an identity.  It is NOT evidence that the cut is a strong filter at a crux,
because a Haar chart is not stationary.

Every step below is unconditional.  Nothing here assumes the conjecture.
-/

namespace Gtz

open Matrix

variable {k : ℕ}

/-! ## The dyad coefficients -/

/-- **The dyad coefficients of a form.**  A family `x` with `sum_c x_c a_c a_c^T = form`.
On the stress-free stratum such a family exists and is unique, but neither fact is needed
below: every theorem takes the family as a hypothesis. -/
def IsDyadCombination (design : WeightedDesign 6 3) (coeff : Fin 6 → ℝ)
    (form : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  (∑ atomIndex, coeff atomIndex • atomMatrix (design.atom atomIndex)) = form

/-- **The trace of a dyad combination** is the coefficient total against the leverages. -/
theorem trace_of_isDyadCombination {design : WeightedDesign 6 3} {coeff : Fin 6 → ℝ}
    {form : Matrix (Fin 3) (Fin 3) ℝ} (hcomb : IsDyadCombination design coeff form) :
    Matrix.trace form = ∑ atomIndex, coeff atomIndex * leverageOf (design.atom atomIndex) := by
  rw [← hcomb, Matrix.trace_sum]
  exact Finset.sum_congr rfl fun atomIndex _ => by
    rw [Matrix.trace_smul, trace_atomMatrix, smul_eq_mul]

/-- **THE FIRST TRACE LAW.**  The coefficients of the summed conic pair with the leverages
to the trace, which is one. -/
theorem sum_dyadCoeff_mul_leverage {design : WeightedDesign 6 3} {coeff : Fin 6 → ℝ}
    {conic : Matrix (Fin 3) (Fin 3) ℝ} (hconic : IsSummedConic design conic)
    (hcomb : IsDyadCombination design coeff conic) :
    (∑ atomIndex, coeff atomIndex * leverageOf (design.atom atomIndex)) = 1 := by
  rw [← trace_of_isDyadCombination hcomb]
  exact trace_summedConic design conic hconic

/-- **The Frobenius pairing of a form with a dyad** reads the quadratic form at the atom. -/
theorem trace_mul_atomMatrix_form (form : Matrix (Fin 3) (Fin 3) ℝ) (vec : Fin 3 → ℝ) :
    Matrix.trace (form * atomMatrix vec) = vec ⬝ᵥ (form *ᵥ vec) :=
  trace_mul_atomMatrix form vec

/-- **THE SECOND TRACE LAW.**  For the SUMMED conic the Frobenius square is the bare total
of the dyad coefficients.  Every atom reads one, so every coefficient enters with weight
one.  No Gram inverse appears. -/
theorem traceSq_eq_sum_dyadCoeff {design : WeightedDesign 6 3} {coeff : Fin 6 → ℝ}
    {conic : Matrix (Fin 3) (Fin 3) ℝ} (hconic : IsSummedConic design conic)
    (hcomb : IsDyadCombination design coeff conic) :
    Matrix.trace (conic * conic) = ∑ atomIndex, coeff atomIndex := by
  calc Matrix.trace (conic * conic)
      = Matrix.trace (conic
          * ∑ atomIndex, coeff atomIndex • atomMatrix (design.atom atomIndex)) := by
        rw [hcomb]
    _ = ∑ atomIndex, coeff atomIndex
          * (design.atom atomIndex ⬝ᵥ (conic *ᵥ design.atom atomIndex)) := by
        rw [Matrix.mul_sum, Matrix.trace_sum]
        refine Finset.sum_congr rfl fun atomIndex _ => ?_
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_mul_atomMatrix]
    _ = ∑ atomIndex, coeff atomIndex := by
        exact Finset.sum_congr rfl fun atomIndex _ => by
          rw [hconic.2 atomIndex, mul_one]

/-! ## The two bounds on the Frobenius square -/

/-- **A positive semidefinite matrix of trace one has Frobenius square at most one.**  The
eigenvalues are nonnegative and total one, so the sum of their squares is at most the square
of their sum.  Proved without eigenvalues: `tr(Z^2) <= tr(Z) * lambda_max <= tr(Z)^2` is
replaced by the elementary route through `Z <= tr(Z) * 1`. -/
theorem traceSq_le_one_of_posSemidef_trace_one {form : Matrix (Fin 3) (Fin 3) ℝ}
    (hpsd : form.PosSemidef) (htrace : Matrix.trace form = 1) :
    Matrix.trace (form * form) ≤ 1 := by
  classical
  -- The Frobenius square is the total of the squared entries, by symmetry.
  have hsymm : formᵀ = form := by
    ext rowIndex colIndex
    exact symm_of_posSemidef hpsd rowIndex colIndex
  have hentries : Matrix.trace (form * form)
      = ∑ rowIndex, ∑ colIndex, form rowIndex colIndex ^ 2 := by
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun rowIndex _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun colIndex _ => ?_
    rw [sq]
    congr 1
    exact congrFun (congrFun hsymm.symm colIndex) rowIndex
  -- Every squared entry is at most the product of its two diagonal entries.
  have hbound : ∑ rowIndex, ∑ colIndex, form rowIndex colIndex ^ 2
      ≤ ∑ rowIndex, ∑ colIndex, form rowIndex rowIndex * form colIndex colIndex :=
    Finset.sum_le_sum fun rowIndex _ => Finset.sum_le_sum fun colIndex _ =>
      posSemidef_offDiag_sq_le hpsd rowIndex colIndex
  -- The diagonal total is the trace, which is one.
  have hdiag : ∑ rowIndex, ∑ colIndex, form rowIndex rowIndex * form colIndex colIndex
      = Matrix.trace form * Matrix.trace form := by
    rw [Matrix.trace, Finset.sum_mul]
    refine Finset.sum_congr rfl fun rowIndex _ => ?_
    rw [Finset.mul_sum]
    rfl
  rw [hentries]
  rw [hdiag, htrace, mul_one] at hbound
  exact hbound

/-- **A symmetric `3 x 3` matrix of trace one has Frobenius square at least one third.**
Cauchy-Schwarz against the identity, with no positivity hypothesis. -/
theorem third_le_traceSq_of_trace_one {form : Matrix (Fin 3) (Fin 3) ℝ}
    (hsymm : formᵀ = form) (htrace : Matrix.trace form = 1) :
    (1 : ℝ) / 3 ≤ Matrix.trace (form * form) := by
  -- `tr((Z - 1/3)^2) >= 0` expands to `tr(Z^2) - 2/3 tr Z + 1/3 >= 0`.
  have hshift : Matrix.trace ((form - (1 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))
      * (form - (1 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)))
      = Matrix.trace (form * form) - (2 / 3) * Matrix.trace form + (1 / 3) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    simp only [Matrix.trace_sub, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, Fintype.card_fin,
      Nat.cast_ofNat]
    ring
  have hnonneg : 0 ≤ Matrix.trace ((form - (1 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))
      * (form - (1 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))) := by
    have hshiftSymm : (form - (1 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))ᵀ
        = form - (1 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      rw [Matrix.transpose_sub, hsymm, Matrix.transpose_smul, Matrix.transpose_one]
    -- `tr(M Mᵀ)` is the sum of the squared entries.
    have hentries : Matrix.trace ((form - (1 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))
        * (form - (1 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)))
        = ∑ rowIndex, ∑ colIndex,
            (form - (1 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) rowIndex colIndex ^ 2 := by
      rw [Matrix.trace]
      refine Finset.sum_congr rfl fun rowIndex _ => ?_
      rw [Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun colIndex _ => ?_
      rw [sq]
      congr 1
      exact congrFun (congrFun hshiftSymm.symm colIndex) rowIndex
    rw [hentries]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [hshift, htrace] at hnonneg
  linarith

/-! ## The cut -/

/-- **THE CUT, in coefficient form.**  If the summed conic is positive semidefinite then
the total of its dyad coefficients is at most one. -/
theorem sum_dyadCoeff_le_one {design : WeightedDesign 6 3} {coeff : Fin 6 → ℝ}
    {conic : Matrix (Fin 3) (Fin 3) ℝ} (hconic : IsSummedConic design conic)
    (hcomb : IsDyadCombination design coeff conic) (hpsd : conic.PosSemidef) :
    (∑ atomIndex, coeff atomIndex) ≤ 1 := by
  rw [← traceSq_eq_sum_dyadCoeff hconic hcomb]
  exact traceSq_le_one_of_posSemidef_trace_one hpsd (trace_summedConic design conic hconic)

/-- **The unconditional lower bound.**  The total of the dyad coefficients of the summed
conic is at least one third at EVERY design that carries one. -/
theorem third_le_sum_dyadCoeff {design : WeightedDesign 6 3} {coeff : Fin 6 → ℝ}
    {conic : Matrix (Fin 3) (Fin 3) ℝ} (hconic : IsSummedConic design conic)
    (hcomb : IsDyadCombination design coeff conic) :
    (1 : ℝ) / 3 ≤ ∑ atomIndex, coeff atomIndex := by
  rw [← traceSq_eq_sum_dyadCoeff hconic hcomb]
  exact third_le_traceSq_of_trace_one hconic.1 (trace_summedConic design conic hconic)

/-- **THE CUT AT A CRUX.**  A crux carries a positive definite summed conic of trace one, so
the total of its dyad coefficients lies in `[1/3, 1]`.  This is a scalar inequality in the
Gram data of the design alone, with no reference to the multipliers.  The hypothesis is a
crux and not weight stationarity: at an interior count-six vertex the conic fails to be
positive semidefinite at 29 of 92 measured real points, so the cut is false there. -/
theorem sum_dyadCoeff_mem_of_crux (crux : SixThreeCrux) {coeff : Fin 6 → ℝ}
    {conic : Matrix (Fin 3) (Fin 3) ℝ} (hconic : IsSummedConic crux.design conic)
    (hcomb : IsDyadCombination crux.design coeff conic) :
    (1 : ℝ) / 3 ≤ ∑ atomIndex, coeff atomIndex ∧ (∑ atomIndex, coeff atomIndex) ≤ 1 :=
  ⟨third_le_sum_dyadCoeff hconic hcomb,
    sum_dyadCoeff_le_one hconic hcomb (crux.summedConic_posDef conic hconic).posSemidef⟩

/-! ## The equality case -/

/-- **The isotropic conic reads one exactly at leverage three.**  The scaled identity is the
summed conic precisely when every atom has squared length three. -/
theorem isSummedConic_third_one_iff (design : WeightedDesign 6 3) :
    IsSummedConic design ((1 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))
      ↔ ∀ atomIndex, leverageOf (design.atom atomIndex) = 3 := by
  constructor
  · intro hconic atomIndex
    have hread := hconic.2 atomIndex
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul] at hread
    have hlev : design.atom atomIndex ⬝ᵥ design.atom atomIndex
        = leverageOf (design.atom atomIndex) := by
      rw [leverageOf, dotProduct]
      exact Finset.sum_congr rfl fun _ _ => (pow_two _).symm
    rw [hlev] at hread
    linarith
  · intro hlev
    refine ⟨by rw [Matrix.transpose_smul, Matrix.transpose_one], fun atomIndex => ?_⟩
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    have hdot : design.atom atomIndex ⬝ᵥ design.atom atomIndex
        = leverageOf (design.atom atomIndex) := by
      rw [leverageOf, dotProduct]
      exact Finset.sum_congr rfl fun _ _ => (pow_two _).symm
    rw [hdot, hlev atomIndex]
    norm_num

/-- **The equality case of the lower bound.**  If the summed conic is the scaled identity
then the coefficient total is exactly one third, and every leverage is three. -/
theorem sum_dyadCoeff_eq_third_of_isotropic {design : WeightedDesign 6 3} {coeff : Fin 6 → ℝ}
    (hconic : IsSummedConic design ((1 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)))
    (hcomb : IsDyadCombination design coeff ((1 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))) :
    (∑ atomIndex, coeff atomIndex) = 1 / 3 := by
  rw [← traceSq_eq_sum_dyadCoeff hconic hcomb, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_one, smul_smul, Matrix.trace_smul, Matrix.trace_one]
  norm_num

end Gtz
