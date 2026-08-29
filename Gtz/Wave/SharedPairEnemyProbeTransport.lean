/-
# Transporting the nonblind null probe through deflation

The finite shared-pair budget consumes a unit null vector in the deflated
coordinates.  A dominator in the original design supplies a nonzero probe
`p` with `G p = 0`.  Under an invertible congruence `R`, the raw transported
probe is `R⁻¹ p`; normalizing it preserves both the kernel equation and every
nonzero transformed reading.
-/
import Gtz.Wave.SharedPairEnemyDeflationBridge
import Gtz.Design.TightAntecedentMining

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

variable {rank : ℕ}

/-- The transport calculation when a preimage of the original probe has
already been supplied. -/
theorem normalized_congrNullProbe_of_preimage
    (gap congruence : Matrix (Fin rank) (Fin rank) ℝ)
    (source probe rawProbe : Fin rank → ℝ) (scale : ℝ)
    (hscale : 0 < scale) (hrawNe : rawProbe ≠ 0)
    (hrecover : congruence *ᵥ rawProbe = probe)
    (hnull : gap *ᵥ probe = 0) (hread : source ⬝ᵥ probe ≠ 0) :
    normalizedDirection rawProbe ⬝ᵥ normalizedDirection rawProbe = 1
      ∧ (scale • (congruenceᵀ * gap * congruence)) *ᵥ
          normalizedDirection rawProbe = 0
      ∧ (Real.sqrt scale • (congruenceᵀ *ᵥ source)) ⬝ᵥ
          normalizedDirection rawProbe ≠ 0 := by
  refine ⟨normalizedDirection_isUnit rawProbe hrawNe, ?_, ?_⟩
  · rw [normalizedDirection, Matrix.mulVec_smul]
    have hrawKernel : (scale • (congruenceᵀ * gap * congruence)) *ᵥ rawProbe = 0 := by
      rw [Matrix.smul_mulVec]
      rw [← Matrix.mulVec_mulVec, hrecover]
      rw [← Matrix.mulVec_mulVec, hnull, Matrix.mulVec_zero, smul_zero]
    rw [hrawKernel, smul_zero]
  · rw [normalizedDirection, dotProduct_smul, smul_eq_mul,
      smul_dotProduct, smul_eq_mul, Matrix.mulVec_transpose,
      ← Matrix.dotProduct_mulVec, hrecover]
    have hroot : Real.sqrt scale ≠ 0 := (Real.sqrt_pos.mpr hscale).ne'
    have hnorm : (Real.sqrt (rawProbe ⬝ᵥ rawProbe))⁻¹ ≠ 0 := by
      exact inv_ne_zero (Real.sqrt_pos.mpr (dotProduct_self_pos hrawNe)).ne'
    exact mul_ne_zero hnorm (mul_ne_zero hroot hread)

/-- **UNIT NULL-PROBE TRANSPORT THROUGH A CONGRUENCE.**  A nonzero source
reading remains nonzero after the same square-root congruence used by finite
deflation. -/
theorem exists_unit_congrNullProbe
    (gap congruence : Matrix (Fin rank) (Fin rank) ℝ)
    (source probe : Fin rank → ℝ) (scale : ℝ)
    (hcongruence : IsUnit congruence.det) (hscale : 0 < scale)
    (hprobe : probe ≠ 0) (hnull : gap *ᵥ probe = 0)
    (hread : source ⬝ᵥ probe ≠ 0) :
    ∃ unitNull : Fin rank → ℝ,
      unitNull ⬝ᵥ unitNull = 1
        ∧ (scale • (congruenceᵀ * gap * congruence)) *ᵥ unitNull = 0
        ∧ (Real.sqrt scale • (congruenceᵀ *ᵥ source)) ⬝ᵥ unitNull ≠ 0 := by
  let rawProbe := congruence⁻¹ *ᵥ probe
  have hrecover : congruence *ᵥ rawProbe = probe := by
    dsimp only [rawProbe]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv congruence hcongruence,
      Matrix.one_mulVec]
  have hrawNe : rawProbe ≠ 0 := by
    intro hzero
    apply hprobe
    rw [← hrecover, hzero, Matrix.mulVec_zero]
  have htransport := normalized_congrNullProbe_of_preimage
    gap congruence source probe rawProbe scale hscale hrawNe hrecover hnull hread
  exact ⟨normalizedDirection rawProbe, htransport⟩

/-! ## The exact finite-deflation block -/

/-- The finite shared-pair dominator gap is precisely the scaled congruence of
the corresponding original triple gap. -/
theorem finiteSharedPairDominatorGap_eq_smul_congr_originalTripleGap
    {atoms : ℕ} (design : WeightedDesign (atoms + 1) 3)
    (dropped : Fin (atoms + 1)) (congruence : Matrix (Fin 3) (Fin 3) ℝ)
    (hslack : 0 < 1 - design.weight dropped)
    (hcongruence : congruenceᵀ
      * (1 - design.weight dropped • atomMatrix (design.atom dropped))
      * congruence = 1)
    {a b w : Fin atoms} (hab : a ≠ b) (haw : a ≠ w) (hbw : b ≠ w) :
    finiteSharedPairDominatorGap
        (deflatedDesign design dropped congruence hslack hcongruence)
        (design.weight dropped) (deflatedDroppedAtom design dropped congruence)
        a b w
      = (1 - design.weight dropped) •
          (congruenceᵀ
            * (subsetSum design
                ((insert w ({a, b} : Finset (Fin atoms))).image dropped.succAbove)
                - 1)
            * congruence) := by
  have hthird : w ∉ ({a, b} : Finset (Fin atoms)) := by
    simp [Ne.symm haw, Ne.symm hbw]
  have hbridge := smul_congr_tripleGap_eq_mixedGap_add_atom_sub_atom
    design dropped congruence hslack hcongruence
      ({a, b} : Finset (Fin atoms)) w hthird
  calc
    finiteSharedPairDominatorGap
        (deflatedDesign design dropped congruence hslack hcongruence)
        (design.weight dropped) (deflatedDroppedAtom design dropped congruence)
        a b w
        = finiteDeflationMixedGap
            (subsetSum (deflatedDesign design dropped congruence hslack hcongruence)
              ({a, b} : Finset (Fin atoms)))
            (design.weight dropped) (deflatedDroppedAtom design dropped congruence)
          + atomMatrix
              ((deflatedDesign design dropped congruence hslack hcongruence).atom w)
          - atomMatrix (deflatedDroppedAtom design dropped congruence) := by
            rw [finiteSharedPairDominatorGap, finiteDeflationMixedGap,
              subsetSum_pair _ hab]
            module
    _ = _ := hbridge.symm

/-- **THE ORIGINAL NONBLIND PROBE ENTERS THE FINITE CHART.**  A nonzero null
probe of the original dominator, read nontrivially by the erased atom, yields
a unit nonblind null probe for the exact finite shared-pair gap. -/
theorem exists_unit_deflatedSharedPair_nullProbe
    {atoms : ℕ} (design : WeightedDesign (atoms + 1) 3)
    (dropped : Fin (atoms + 1)) (congruence : Matrix (Fin 3) (Fin 3) ℝ)
    (hunitCongruence : IsUnit congruence.det)
    (hslack : 0 < 1 - design.weight dropped)
    (hcongruence : congruenceᵀ
      * (1 - design.weight dropped • atomMatrix (design.atom dropped))
      * congruence = 1)
    {a b w : Fin atoms} (hab : a ≠ b) (haw : a ≠ w) (hbw : b ≠ w)
    (probe : Fin 3 → ℝ) (hprobe : probe ≠ 0)
    (hnull : (subsetSum design
      ((insert w ({a, b} : Finset (Fin atoms))).image dropped.succAbove) - 1)
        *ᵥ probe = 0)
    (hread : design.atom dropped ⬝ᵥ probe ≠ 0) :
    ∃ unitNull : Fin 3 → ℝ,
      unitNull ⬝ᵥ unitNull = 1
        ∧ finiteSharedPairDominatorGap
            (deflatedDesign design dropped congruence hslack hcongruence)
            (design.weight dropped) (deflatedDroppedAtom design dropped congruence)
            a b w *ᵥ unitNull = 0
        ∧ deflatedDroppedAtom design dropped congruence ⬝ᵥ unitNull ≠ 0 := by
  let originalGap := subsetSum design
    ((insert w ({a, b} : Finset (Fin atoms))).image dropped.succAbove) - 1
  obtain ⟨unitNull, hunitNull, hnullTransport, hreadTransport⟩ :=
    exists_unit_congrNullProbe originalGap congruence (design.atom dropped) probe
      (1 - design.weight dropped) hunitCongruence hslack hprobe hnull hread
  have hgap := finiteSharedPairDominatorGap_eq_smul_congr_originalTripleGap
    design dropped congruence hslack hcongruence hab haw hbw
  refine ⟨unitNull, hunitNull, ?_, ?_⟩
  · rw [hgap]
    exact hnullTransport
  · exact hreadTransport

/-! ## Transporting the enemy sign -/

/-- A negative original mixed-triple determinant makes the exact finite mixed
matrix non-PSD. -/
theorem not_posSemidef_finiteDeflationMixedGap_of_original_det_neg
    {atoms : ℕ} (design : WeightedDesign (atoms + 1) 3)
    (dropped : Fin (atoms + 1)) (congruence : Matrix (Fin 3) (Fin 3) ℝ)
    (hunitCongruence : IsUnit congruence.det)
    (hslack : 0 < 1 - design.weight dropped)
    (hcongruence : congruenceᵀ
      * (1 - design.weight dropped • atomMatrix (design.atom dropped))
      * congruence = 1)
    (chosen : Finset (Fin atoms))
    (hneg : (subsetSum design (chosen.image dropped.succAbove)
      + atomMatrix (design.atom dropped) - 1).det < 0) :
    ¬ (finiteDeflationMixedGap
      (subsetSum (deflatedDesign design dropped congruence hslack hcongruence) chosen)
      (design.weight dropped) (deflatedDroppedAtom design dropped congruence)).PosSemidef := by
  have hframe := smul_congr_mixedGap_eq_finiteDeflationMixedGap
    design dropped congruence hslack hcongruence chosen
  have hdet := congrArg Matrix.det hframe
  rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose] at hdet
  have hscaleCube : 0 < (1 - design.weight dropped) ^ 3 := pow_pos hslack 3
  have hcongruenceSq : 0 < congruence.det ^ 2 :=
    sq_pos_of_ne_zero (isUnit_iff_ne_zero.mp hunitCongruence)
  have hfactor : congruence.det
        * (subsetSum design (chosen.image dropped.succAbove)
            + atomMatrix (design.atom dropped) - 1).det
        * congruence.det
      = (subsetSum design (chosen.image dropped.succAbove)
            + atomMatrix (design.atom dropped) - 1).det * congruence.det ^ 2 := by
    ring
  rw [hfactor] at hdet
  have hinnerNeg :
      (subsetSum design (chosen.image dropped.succAbove)
            + atomMatrix (design.atom dropped) - 1).det * congruence.det ^ 2 < 0 :=
    mul_neg_of_neg_of_pos hneg hcongruenceSq
  have hfiniteNeg :
      (finiteDeflationMixedGap
        (subsetSum (deflatedDesign design dropped congruence hslack hcongruence) chosen)
        (design.weight dropped) (deflatedDroppedAtom design dropped congruence)).det < 0 := by
    rw [← hdet]
    exact mul_neg_of_pos_of_neg hscaleCube hinnerNeg
  intro hpsd
  have hnonneg := hpsd.det_nonneg
  linarith

/-! ## The full original-to-finite consumer -/

/-- The repaired-inverse currency exposed to the outer-triple caps. -/
noncomputable def finiteSharedPairEnemyCurrency
    {atoms : ℕ} (D : WeightedDesign atoms 3) (insertWeight : ℝ)
    (inserted unitNull : Fin 3 → ℝ)
    (a b w : Fin atoms) : ℝ :=
  (((inserted ⬝ᵥ unitNull) • D.atom w)
      - ((D.atom w ⬝ᵥ unitNull) • inserted)) ⬝ᵥ
    ((inserted ⬝ᵥ unitNull) •
      ((finiteDeflationMixedGap (subsetSum D ({a, b, w} : Finset (Fin atoms)))
        insertWeight inserted)⁻¹ *ᵥ D.atom w))

/-- **AN ORIGINAL NONBLIND COEXISTENCE PAYS THE FINITE ENEMY BUDGET.**
All hypotheses are direct outputs of Target A: the original dominator probe,
the strict four-set containing both private atoms, and the negative enemy
determinant. -/
theorem exists_unit_finiteSharedPair_enemyBudget_of_original
    {atoms : ℕ} (design : WeightedDesign (atoms + 1) 3)
    (dropped : Fin (atoms + 1)) (congruence : Matrix (Fin 3) (Fin 3) ℝ)
    (hunitCongruence : IsUnit congruence.det)
    (hslack : 0 < 1 - design.weight dropped)
    (hcongruence : congruenceᵀ
      * (1 - design.weight dropped • atomMatrix (design.atom dropped))
      * congruence = 1)
    {a b w : Fin atoms} (hab : a ≠ b) (haw : a ≠ w) (hbw : b ≠ w)
    (probe : Fin 3 → ℝ) (hprobe : probe ≠ 0)
    (hnull : (subsetSum design
      ((insert w ({a, b} : Finset (Fin atoms))).image dropped.succAbove) - 1)
        *ᵥ probe = 0)
    (hread : design.atom dropped ⬝ᵥ probe ≠ 0)
    (hfour : (subsetSum design
      ((insert w ({a, b} : Finset (Fin atoms))).image dropped.succAbove)
        + atomMatrix (design.atom dropped) - 1).PosDef)
    (henemy : (subsetSum design
      (({a, b} : Finset (Fin atoms)).image dropped.succAbove)
        + atomMatrix (design.atom dropped) - 1).det < 0) :
    ∃ unitNull : Fin 3 → ℝ,
      unitNull ⬝ᵥ unitNull = 1
        ∧ finiteSharedPairDominatorGap
            (deflatedDesign design dropped congruence hslack hcongruence)
            (design.weight dropped) (deflatedDroppedAtom design dropped congruence)
            a b w *ᵥ unitNull = 0
        ∧ deflatedDroppedAtom design dropped congruence ⬝ᵥ unitNull ≠ 0
        ∧ (1 - design.weight dropped)
              * ((deflatedDroppedAtom design dropped congruence ⬝ᵥ unitNull) ^ 2 - 1)
            + ((deflatedDesign design dropped congruence hslack hcongruence).atom a
                ⬝ᵥ unitNull) ^ 2
            + ((deflatedDesign design dropped congruence hslack hcongruence).atom b
                ⬝ᵥ unitNull) ^ 2
          < finiteSharedPairEnemyCurrency
              (deflatedDesign design dropped congruence hslack hcongruence)
              (design.weight dropped) (deflatedDroppedAtom design dropped congruence)
              unitNull a b w := by
  let deflated := deflatedDesign design dropped congruence hslack hcongruence
  let inserted := deflatedDroppedAtom design dropped congruence
  let tripleSet : Finset (Fin atoms) := {a, b, w}
  let pairSet : Finset (Fin atoms) := {a, b}
  obtain ⟨unitNull, hunitNull, hnullFinite, hreadFinite⟩ :=
    exists_unit_deflatedSharedPair_nullProbe design dropped congruence
      hunitCongruence hslack hcongruence hab haw hbw probe hprobe hnull hread
  have hfourFinite :
      (finiteDeflationMixedGap (subsetSum deflated tripleSet)
        (design.weight dropped) inserted).PosDef := by
    have htripleEq : insert w ({a, b} : Finset (Fin atoms)) = {a, b, w} := by
      ext label
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    apply (posDef_mixedSubset_iff_finiteDeflationMixedGap
      design dropped congruence hunitCongruence hslack hcongruence tripleSet).mp
    dsimp only [tripleSet]
    rw [← htripleEq]
    exact hfour
  have henemyFinite :
      ¬ (finiteDeflationMixedGap (subsetSum deflated pairSet)
        (design.weight dropped) inserted).PosSemidef := by
    exact not_posSemidef_finiteDeflationMixedGap_of_original_det_neg
      design dropped congruence hunitCongruence hslack hcongruence pairSet henemy
  have hbudget := finiteSharedPair_enemyBudget deflated (design.weight dropped)
    inserted unitNull hab haw hbw (inserted ⬝ᵥ unitNull)
      (deflated.atom w ⬝ᵥ unitNull) hnullFinite hunitNull rfl rfl hreadFinite
      hfourFinite henemyFinite
  refine ⟨unitNull, hunitNull, hnullFinite, hreadFinite, ?_⟩
  simpa only [finiteSharedPairEnemyCurrency, deflated, inserted, tripleSet] using hbudget

end Gtz
