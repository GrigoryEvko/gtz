/-
# Recentering near a primitive five-three tie

The explicit primal tie section has the same weights as the design it is
paired with.  The base-identification theorem supplies one fixed relabel/sign
gauge in which the section passes through the chosen primitive tie.  Therefore
every convergent design sequence admits an exact same-weight tie sequence whose
projection differs by a quantity tending to zero.
-/
import Gtz.Wave.FiveThreeSharpTieBaseIdentification

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 6400000

namespace Gtz

open Matrix Finset Filter Topology

/-- Signed relabeling preserves matrix convergence. -/
theorem Tendsto.signedRelabelMatrix
    {size : ℕ} {matrix : ℕ → Matrix (Fin size) (Fin size) ℝ}
    {limit : Matrix (Fin size) (Fin size) ℝ}
    (hmatrix : Tendsto matrix atTop (nhds limit))
    (relabel : Equiv.Perm (Fin size)) (sign : Fin size → ℝ) :
    Tendsto (fun n => signedRelabelMatrix relabel sign (matrix n))
      atTop (nhds (signedRelabelMatrix relabel sign limit)) := by
  apply tendsto_pi_nhds.mpr
  intro row
  apply tendsto_pi_nhds.mpr
  intro column
  have hentry := tendsto_pi_nhds.mp
    (tendsto_pi_nhds.mp hmatrix (relabel row)) (relabel column)
  change Tendsto
    (fun n => sign row * sign column
      * matrix n (relabel row) (relabel column)) atTop
    (nhds (sign row * sign column
      * limit (relabel row) (relabel column)))
  exact (tendsto_const_nhds.mul tendsto_const_nhds).mul hentry

/-- **EVERY CONVERGENT SEQUENCE CAN BE RECENTERED BY EXACT SAME-WEIGHT
TIES.** -/
theorem FiveThreeOrientedCheckerboardData.exists_sameWeightTie_recenter
    {base : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData base)
    (next : ℕ → WeightedDesign 5 3)
    (hweight : Tendsto (fun n => (next n).weight)
      atTop (nhds base.weight))
    (hprojection : Tendsto (fun n => projectionOfDesign (next n))
      atTop (nhds (projectionOfDesign base))) :
    ∃ (sign : Fin 5 → ℝ) (hsign : ∀ slot, sign slot ^ 2 = 1)
      (tiePath : ℕ → WeightedDesign 5 3),
      (∀ n, IsTie (tiePath n))
        ∧ (∀ n, (tiePath n).weight
          = (relabelDesign (next n) data.relabel).weight)
        ∧ Tendsto
          (fun n => projectionOfDesign
              (signFlipDesign (relabelDesign (next n) data.relabel) sign hsign)
            - projectionOfDesign (tiePath n))
          atTop (nhds 0) := by
  obtain ⟨sign, hsign, hbaseProjection⟩ := data.exists_primalSectionSign
  let canonicalWeight : ℕ → Fin 5 → ℝ := fun n slot =>
    (next n).weight (data.relabel slot)
  have hcanonicalPos : ∀ n slot, 0 < canonicalWeight n slot := by
    intro n slot
    exact (next n).weight_pos (data.relabel slot)
  have hcanonicalSum : ∀ n, ∑ slot, canonicalWeight n slot = 1 := by
    intro n
    dsimp only [canonicalWeight]
    rw [Equiv.sum_comp]
    exact (next n).weight_sum_one
  let tiePath : ℕ → WeightedDesign 5 3 := fun n =>
    fiveThreePrimalTieSection (canonicalWeight n)
      (hcanonicalPos n) (hcanonicalSum n)
  have hcanonicalWeight : Tendsto canonicalWeight atTop
      (nhds data.canonicalSharpWeight) := by
    apply tendsto_pi_nhds.mpr
    intro slot
    change Tendsto (fun n => (next n).weight (data.relabel slot)) atTop
      (nhds (base.weight (data.relabel slot)))
    exact hweight.apply_nhds (data.relabel slot)
  have htiePath : ∀ n, IsTie (tiePath n) := by
    intro n
    exact fiveThreePrimalTieSection_isTie
      (canonicalWeight n) (hcanonicalPos n) (hcanonicalSum n)
  have hsectionProjection : Tendsto
      (fun n => projectionOfDesign (tiePath n)) atTop
      (nhds (projectionOfDesign
        (fiveThreePrimalTieSection data.canonicalSharpWeight
          data.canonicalSharpWeight_pos data.canonicalSharpWeight_sum))) := by
    simpa only [tiePath] using
      tendsto_projectionOfDesign_fiveThreePrimalTieSection
        hcanonicalWeight hcanonicalPos hcanonicalSum
          data.canonicalSharpWeight_pos data.canonicalSharpWeight_sum
  have hgaugedProjection : Tendsto
      (fun n => projectionOfDesign
        (signFlipDesign (relabelDesign (next n) data.relabel) sign hsign))
      atTop
      (nhds (projectionOfDesign
        (fiveThreePrimalTieSection data.canonicalSharpWeight
          data.canonicalSharpWeight_pos data.canonicalSharpWeight_sum))) := by
    have hraw := Gtz.Tendsto.signedRelabelMatrix
      hprojection data.relabel sign
    rw [hbaseProjection] at hraw
    simpa only [projectionOfDesign_signFlip_relabelDesign] using hraw
  refine ⟨sign, hsign, tiePath, htiePath, ?_, ?_⟩
  · intro n
    rfl
  · simpa only [sub_self] using hgaugedProjection.sub hsectionProjection

end Gtz
