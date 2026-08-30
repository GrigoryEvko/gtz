/-
# Balanced two-sided split germs

A genuine split path has two first-order pieces.  The five-atom base moves by
a common direction, while the two copies of the split atom contribute
opposite positive multiples of one split direction.  Refusal of either copy
alone can be paid for by the common motion.  Refusal of both copies makes the
common null slope nonpositive.  A strictly positive stationary multiplier
then forces every common slope to vanish, after which the two refusals force
every split slope to vanish as well.

This is the exact finite-family mechanism that prevents a moving base from
hiding the `(5,3)` split obstruction.
-/
import Gtz.Wave.FiveThreeSplitGermExclusion

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix Filter Topology

/-- **STRICT BALANCE EXPOSES ONE OF THE TWO SPLIT SIGNS.**

This is the scalar heart of the moving split argument.  A balanced common
slope cannot make both unequal split signs nonpositive at every active block
unless every split slope vanishes. -/
theorem exists_positive_twoSidedSlope_of_strictBalance
    {index : Type*} [Fintype index]
    (multiplier commonSlope splitSlope : index → ℝ)
    (hmultiplierPos : ∀ active, 0 < multiplier active)
    (hbalance : ∑ active, multiplier active * commonSlope active = 0)
    (hlive : ∃ active, splitSlope active ≠ 0)
    {plusFactor minusFactor : ℝ}
    (hplusFactor : 0 < plusFactor) (hminusFactor : 0 < minusFactor) :
    ∃ active,
      0 < commonSlope active + plusFactor * splitSlope active
        ∨ 0 < commonSlope active - minusFactor * splitSlope active := by
  by_contra hnone
  push Not at hnone
  have hcommonNonpos : ∀ active, commonSlope active ≤ 0 := by
    intro active
    have hp := (hnone active).1
    have hm := (hnone active).2
    nlinarith [mul_pos hplusFactor hminusFactor]
  have htermNonpos : ∀ active ∈ (Finset.univ : Finset index),
      multiplier active * commonSlope active ≤ 0 := by
    intro active _
    exact mul_nonpos_of_nonneg_of_nonpos (hmultiplierPos active).le
      (hcommonNonpos active)
  have htermZero : ∀ active, multiplier active * commonSlope active = 0 := by
    intro active
    exact (Finset.sum_eq_zero_iff_of_nonpos htermNonpos).mp hbalance
      active (Finset.mem_univ active)
  have hcommonZero : ∀ active, commonSlope active = 0 := by
    intro active
    exact (mul_eq_zero.mp (htermZero active)).resolve_left
      (ne_of_gt (hmultiplierPos active))
  obtain ⟨active, hlive⟩ := hlive
  have hp := (hnone active).1
  have hm := (hnone active).2
  have hc := hcommonZero active
  apply hlive
  nlinarith

/-- **BALANCED TWO-SIDED REFUSALS KILL EVERY SPLIT SLOPE.** -/
theorem splitSlope_eq_zero_of_balanced_twoSided_refusals
    {index : Type*} [Fintype index]
    (base : index → Matrix (Fin 3) (Fin 3) ℝ)
    (hbase : ∀ active, (base active).PosSemidef)
    (nullProbe : index → Fin 3 → ℝ)
    (hnullUnit : ∀ active, nullProbe active ⬝ᵥ nullProbe active = 1)
    (hkernelLine : ∀ active, KernelIsLine (base active) (nullProbe active))
    (multiplier : index → ℝ) (hmultiplierPos : ∀ active, 0 < multiplier active)
    (commonDirection splitDirection : index → Matrix (Fin 3) (Fin 3) ℝ)
    (hbalance : ∑ active, multiplier active
        * (nullProbe active ⬝ᵥ (commonDirection active *ᵥ nullProbe active)) = 0)
    {plusFactor minusFactor : ℝ}
    (hplusFactor : 0 < plusFactor) (hminusFactor : 0 < minusFactor)
    {scale : ℕ → ℝ} (hscalePos : ∀ n, 0 < scale n)
    (hscale : Tendsto scale atTop (nhds 0))
    {plusDirection minusDirection : ℕ → index → Matrix (Fin 3) (Fin 3) ℝ}
    (hplusDirection : ∀ active, Tendsto (fun n => plusDirection n active) atTop
      (nhds (commonDirection active + plusFactor • splitDirection active)))
    (hminusDirection : ∀ active, Tendsto (fun n => minusDirection n active) atTop
      (nhds (commonDirection active - minusFactor • splitDirection active)))
    (hplusSymm : ∀ n active,
      (base active + scale n • plusDirection n active).IsHermitian)
    (hminusSymm : ∀ n active,
      (base active + scale n • minusDirection n active).IsHermitian)
    (hplusRefused : ∀ n active,
      ¬ (base active + scale n • plusDirection n active).PosDef)
    (hminusRefused : ∀ n active,
      ¬ (base active + scale n • minusDirection n active).PosDef) :
    ∀ active,
      nullProbe active ⬝ᵥ (splitDirection active *ᵥ nullProbe active) = 0 := by
  let commonSlope : index → ℝ := fun active =>
    nullProbe active ⬝ᵥ (commonDirection active *ᵥ nullProbe active)
  let splitSlope : index → ℝ := fun active =>
    nullProbe active ⬝ᵥ (splitDirection active *ᵥ nullProbe active)
  have hplus : ∀ active,
      commonSlope active + plusFactor * splitSlope active ≤ 0 := by
    intro active
    have hraw := nullProbe_slope_nonpos_of_refused_firstOrder
      (hbase active) (hnullUnit active) (hkernelLine active)
      hscalePos hscale (hplusDirection active)
      (fun n => hplusSymm n active) (fun n => hplusRefused n active)
    simpa only [commonSlope, splitSlope, Matrix.add_mulVec,
      Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul] using hraw
  have hminus : ∀ active,
      commonSlope active - minusFactor * splitSlope active ≤ 0 := by
    intro active
    have hraw := nullProbe_slope_nonpos_of_refused_firstOrder
      (hbase active) (hnullUnit active) (hkernelLine active)
      hscalePos hscale (hminusDirection active)
      (fun n => hminusSymm n active) (fun n => hminusRefused n active)
    simpa only [commonSlope, splitSlope, Matrix.sub_mulVec,
      Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul] using hraw
  have hcommonNonpos : ∀ active, commonSlope active ≤ 0 := by
    intro active
    have hp := hplus active
    have hm := hminus active
    nlinarith [mul_pos hplusFactor hminusFactor]
  have htermNonpos : ∀ active ∈ (Finset.univ : Finset index),
      multiplier active * commonSlope active ≤ 0 := by
    intro active _
    exact mul_nonpos_of_nonneg_of_nonpos (hmultiplierPos active).le
      (hcommonNonpos active)
  have hbalance' : ∑ active, multiplier active * commonSlope active = 0 := by
    simpa only [commonSlope] using hbalance
  have htermZero : ∀ active, multiplier active * commonSlope active = 0 := by
    intro active
    exact (Finset.sum_eq_zero_iff_of_nonpos htermNonpos).mp hbalance'
      active (Finset.mem_univ active)
  have hcommonZero : ∀ active, commonSlope active = 0 := by
    intro active
    exact (mul_eq_zero.mp (htermZero active)).resolve_left
      (ne_of_gt (hmultiplierPos active))
  intro active
  have hp := hplus active
  have hm := hminus active
  have hc := hcommonZero active
  dsimp only [splitSlope] at *
  nlinarith

/-- **A LIVE BALANCED SPLIT FORCES A FINITE STRICT BLOCK.**

If one split null slope is nonzero, it is impossible for both copies of every
active block to remain refused.  Hence some actual positive-scale block is
positive definite. -/
theorem exists_posDef_of_balanced_twoSided_split_firstOrder
    {index : Type*} [Fintype index]
    (base : index → Matrix (Fin 3) (Fin 3) ℝ)
    (hbase : ∀ active, (base active).PosSemidef)
    (nullProbe : index → Fin 3 → ℝ)
    (hnullUnit : ∀ active, nullProbe active ⬝ᵥ nullProbe active = 1)
    (hkernelLine : ∀ active, KernelIsLine (base active) (nullProbe active))
    (multiplier : index → ℝ) (hmultiplierPos : ∀ active, 0 < multiplier active)
    (commonDirection splitDirection : index → Matrix (Fin 3) (Fin 3) ℝ)
    (hbalance : ∑ active, multiplier active
        * (nullProbe active ⬝ᵥ (commonDirection active *ᵥ nullProbe active)) = 0)
    (hlive : ∃ active,
      nullProbe active ⬝ᵥ (splitDirection active *ᵥ nullProbe active) ≠ 0)
    {plusFactor minusFactor : ℝ}
    (hplusFactor : 0 < plusFactor) (hminusFactor : 0 < minusFactor)
    {scale : ℕ → ℝ} (hscalePos : ∀ n, 0 < scale n)
    (hscale : Tendsto scale atTop (nhds 0))
    {plusDirection minusDirection : ℕ → index → Matrix (Fin 3) (Fin 3) ℝ}
    (hplusDirection : ∀ active, Tendsto (fun n => plusDirection n active) atTop
      (nhds (commonDirection active + plusFactor • splitDirection active)))
    (hminusDirection : ∀ active, Tendsto (fun n => minusDirection n active) atTop
      (nhds (commonDirection active - minusFactor • splitDirection active)))
    (hplusSymm : ∀ n active,
      (base active + scale n • plusDirection n active).IsHermitian)
    (hminusSymm : ∀ n active,
      (base active + scale n • minusDirection n active).IsHermitian) :
    ∃ n active,
      (base active + scale n • plusDirection n active).PosDef
        ∨ (base active + scale n • minusDirection n active).PosDef := by
  by_contra hnone
  push Not at hnone
  obtain ⟨live, hlive⟩ := hlive
  have hzero := splitSlope_eq_zero_of_balanced_twoSided_refusals
    base hbase nullProbe hnullUnit hkernelLine multiplier hmultiplierPos
    commonDirection splitDirection hbalance hplusFactor hminusFactor
    hscalePos hscale hplusDirection hminusDirection hplusSymm hminusSymm
    (fun n active => (hnone n active).1)
    (fun n active => (hnone n active).2)
  exact hlive (hzero live)

end Gtz
