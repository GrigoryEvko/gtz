/-
# Exact norms of the explicit five-three tight rows

The selected tight directions are normalized versions of co-root-descaled,
signed canonical rows.  Their signs square away, so the raw norm and every
unit coordinate square have weight-rational formulas.  These identities let
the balanced unit multipliers be rescaled into the linear unnormalized
variables used by the dead-face elimination.
-/
import Gtz.Wave.FiveThreeExplicitTightRows

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3200000

namespace Gtz

open Matrix

/-- The unnormalized primal row before `normalizedDirection`. -/
noncomputable def selectionRawTightRow
    (sharp : WeightedDesign 5 2) (relabel : Equiv.Perm (Fin 5))
    (signBeta signGamma betaMemberSign gammaMemberSign : ℝ)
    (vector : Fin 5 → ℝ) : Fin 5 → ℝ :=
  coRootDescale sharp (selectionRelabeledOrientedVector relabel
    signBeta signGamma betaMemberSign gammaMemberSign vector)

/-- Its sign-free squared norm in canonical label order. -/
noncomputable def selectionRawTightNormSq
    (sharp : WeightedDesign 5 2) (relabel : Equiv.Perm (Fin 5))
    (vector : Fin 5 → ℝ) : ℝ :=
  ∑ slot : Fin 5, vector slot ^ 2 / (1-sharp.weight (relabel slot))

/-- A normalized vector's coordinate square is the raw coordinate square
divided by the raw squared norm. -/
theorem normalizedDirection_apply_sq
    {size : ℕ} (raw : Fin size → ℝ) (hrawNe : raw ≠ 0) (label : Fin size) :
    normalizedDirection raw label ^ 2
      = raw label ^ 2 / (raw ⬝ᵥ raw) := by
  have hnormPos : 0 < raw ⬝ᵥ raw := dotProduct_self_pos hrawNe
  have hrootSq : Real.sqrt (raw ⬝ᵥ raw) ^ 2 = raw ⬝ᵥ raw :=
    Real.sq_sqrt hnormPos.le
  rw [normalizedDirection, Pi.smul_apply, smul_eq_mul, mul_pow, inv_pow,
    hrootSq]
  ring

/-- **THE RAW ROW NORM IS THE SUM OF `z_i^2/(1-t_i)`.** -/
theorem selectionRawTightRow_dot_self
    (sharp : WeightedDesign 5 2) (relabel : Equiv.Perm (Fin 5))
    (signBeta signGamma betaMemberSign gammaMemberSign : ℝ)
    (hsBeta : signBeta^2 = 1) (hsGamma : signGamma^2 = 1)
    (hbetaMemberSq : betaMemberSign^2 = 1)
    (hgammaMemberSq : gammaMemberSign^2 = 1)
    (vector : Fin 5 → ℝ) :
    selectionRawTightRow sharp relabel signBeta signGamma
        betaMemberSign gammaMemberSign vector
      ⬝ᵥ selectionRawTightRow sharp relabel signBeta signGamma
        betaMemberSign gammaMemberSign vector
      = selectionRawTightNormSq sharp relabel vector := by
  rw [dotProduct, selectionRawTightNormSq, ← Equiv.sum_comp relabel]
  refine Finset.sum_congr rfl fun slot _ => ?_
  have hfactorSq := selectionClassOrientationFactor_sq
    hsBeta hsGamma hbetaMemberSq hgammaMemberSq slot
  have hrootSq := coRoot_sq sharp (by norm_num) (relabel slot)
  simp only [selectionRawTightRow, coRootDescale,
    selectionRelabeledOrientedVector, Equiv.symm_apply_apply]
  calc
    (selectionClassOrientationFactor signBeta signGamma
          betaMemberSign gammaMemberSign slot * vector slot
        / coRoot sharp (relabel slot))
      * (selectionClassOrientationFactor signBeta signGamma
          betaMemberSign gammaMemberSign slot * vector slot
        / coRoot sharp (relabel slot))
        = (selectionClassOrientationFactor signBeta signGamma
            betaMemberSign gammaMemberSign slot * vector slot)^2
          / coRoot sharp (relabel slot)^2 := by ring
    _ = (selectionClassOrientationFactor signBeta signGamma
            betaMemberSign gammaMemberSign slot)^2 * vector slot^2
          / (1-sharp.weight (relabel slot)) := by
            rw [mul_pow, hrootSq]
    _ = vector slot^2 / (1-sharp.weight (relabel slot)) := by
          rw [hfactorSq, one_mul]

/-- Every raw coordinate square has the corresponding single-term formula. -/
theorem selectionRawTightRow_apply_sq
    (sharp : WeightedDesign 5 2) (relabel : Equiv.Perm (Fin 5))
    (signBeta signGamma betaMemberSign gammaMemberSign : ℝ)
    (hsBeta : signBeta^2 = 1) (hsGamma : signGamma^2 = 1)
    (hbetaMemberSq : betaMemberSign^2 = 1)
    (hgammaMemberSq : gammaMemberSign^2 = 1)
    (vector : Fin 5 → ℝ) (slot : Fin 5) :
    selectionRawTightRow sharp relabel signBeta signGamma
        betaMemberSign gammaMemberSign vector (relabel slot)^2
      = vector slot^2 / (1-sharp.weight (relabel slot)) := by
  have hfactorSq := selectionClassOrientationFactor_sq
    hsBeta hsGamma hbetaMemberSq hgammaMemberSq slot
  rw [selectionRawTightRow, coRootDescale,
    selectionRelabeledOrientedVector, Equiv.symm_apply_apply,
    div_pow, mul_pow, hfactorSq, one_mul, coRoot_sq sharp (by norm_num)]

/-- The raw norm is strictly positive as soon as one canonical slot is
nonzero. -/
theorem selectionRawTightNormSq_pos
    (sharp : WeightedDesign 5 2) (relabel : Equiv.Perm (Fin 5))
    (signBeta signGamma betaMemberSign gammaMemberSign : ℝ)
    (hsBeta : signBeta^2 = 1) (hsGamma : signGamma^2 = 1)
    (hbetaMemberSq : betaMemberSign^2 = 1)
    (hgammaMemberSq : gammaMemberSign^2 = 1)
    (vector : Fin 5 → ℝ) (slot : Fin 5) (hslot : vector slot ≠ 0) :
    0 < selectionRawTightNormSq sharp relabel vector := by
  have hrawNe := coRootDescale_selectionRelabeledOrientedVector_ne_zero
    sharp relabel signBeta signGamma betaMemberSign gammaMemberSign
    hsBeta hsGamma hbetaMemberSq hgammaMemberSq vector slot hslot
  have hdotPos : 0 < selectionRawTightRow sharp relabel signBeta signGamma
      betaMemberSign gammaMemberSign vector
        ⬝ᵥ selectionRawTightRow sharp relabel signBeta signGamma
          betaMemberSign gammaMemberSign vector :=
    dotProduct_self_pos hrawNe
  rwa [selectionRawTightRow_dot_self sharp relabel
    signBeta signGamma betaMemberSign gammaMemberSign
    hsBeta hsGamma hbetaMemberSq hgammaMemberSq vector] at hdotPos

/-- **THE UNIT TIGHT ROW COORDINATE SQUARE.** -/
theorem selectionExplicitTightRow_apply_sq
    (sharp : WeightedDesign 5 2) (relabel : Equiv.Perm (Fin 5))
    (signBeta signGamma betaMemberSign gammaMemberSign : ℝ)
    (hsBeta : signBeta^2 = 1) (hsGamma : signGamma^2 = 1)
    (hbetaMemberSq : betaMemberSign^2 = 1)
    (hgammaMemberSq : gammaMemberSign^2 = 1)
    (vector : Fin 5 → ℝ) (nonzeroSlot : Fin 5)
    (hnonzero : vector nonzeroSlot ≠ 0) (slot : Fin 5) :
    selectionExplicitTightRow sharp relabel signBeta signGamma
        betaMemberSign gammaMemberSign vector (relabel slot)^2
      = (vector slot^2 / (1-sharp.weight (relabel slot)))
          / selectionRawTightNormSq sharp relabel vector := by
  let raw := selectionRawTightRow sharp relabel signBeta signGamma
    betaMemberSign gammaMemberSign vector
  have hrawNe : raw ≠ 0 :=
    coRootDescale_selectionRelabeledOrientedVector_ne_zero
      sharp relabel signBeta signGamma betaMemberSign gammaMemberSign
      hsBeta hsGamma hbetaMemberSq hgammaMemberSq vector nonzeroSlot hnonzero
  rw [selectionExplicitTightRow]
  change normalizedDirection raw (relabel slot)^2 = _
  rw [normalizedDirection_apply_sq raw hrawNe,
    selectionRawTightRow_apply_sq sharp relabel
      signBeta signGamma betaMemberSign gammaMemberSign
      hsBeta hsGamma hbetaMemberSq hgammaMemberSq vector slot,
    selectionRawTightRow_dot_self sharp relabel
      signBeta signGamma betaMemberSign gammaMemberSign
      hsBeta hsGamma hbetaMemberSq hgammaMemberSq vector]

end Gtz
