/-
# The finite cap through a deflated dominator

Let `T` dominate weakly in the deflated design and erase one member `k`.
After reinserting the dropped atom `v` with weight `t`, the corresponding
mixed triple gap is

```
  (S_T - I + t I) + (1-t) v vᵀ - g_k g_kᵀ.
```

The first two terms form a positive-definite rank-one update.  The strict
rank-one downdate criterion and Sherman--Morrison therefore turn refusal of
the mixed triple into one exact, division-free scalar cap.  This is the
finite-weight version of the cap-through-a-dominator law used by the
shared-pair branch.
-/
import Gtz.Wave.FiniteDeflationCriterion
import Gtz.Wave.SeesawExchangeFloor

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

variable {m : ℕ}

/-- The positive base obtained by adding the insertion weight to a weak
deflated dominator gap. -/
noncomputable def finiteDeflationDominatorBase
    (D : WeightedDesign m 3) (T : Finset (Fin m)) (insertWeight : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  subsetSum D T - 1 + insertWeight • 1

/-- Erasing one member of a deflated dominator and inserting the dropped atom
is a rank-one update followed by a rank-one downdate. -/
theorem finiteDeflationMixedGap_erase_eq_dominatorBase_add_sub
    (D : WeightedDesign m 3) {T : Finset (Fin m)} {member : Fin m}
    (hmember : member ∈ T) (insertWeight : ℝ) (inserted : Fin 3 → ℝ) :
    finiteDeflationMixedGap (subsetSum D (T.erase member)) insertWeight inserted
      = finiteDeflationDominatorBase D T insertWeight
          + (1 - insertWeight) • atomMatrix inserted
          - atomMatrix (D.atom member) := by
  have hsum := Finset.sum_erase_add T (fun c => atomMatrix (D.atom c)) hmember
  rw [finiteDeflationMixedGap, finiteDeflationDominatorBase, subsetSum, subsetSum,
    ← hsum]
  module

/-- **THE EXACT FINITE DOMINATOR CAP.**  For a weak deflated dominator `T`,
refusal of the mixed triple obtained by deleting `member` is equivalent to the
division-free Sherman--Morrison cap

```
  1 + (1-t) q_vv
    ≤ (1 + (1-t) q_vv) q_kk - (1-t) q_kv²,
```

where all readings are taken in `B⁻¹` for
`B = S_T - I + t I`. -/
theorem not_posDef_finiteDeflationMixedGap_erase_member_iff_clearedCap
    (D : WeightedDesign m 3) {T : Finset (Fin m)} {member : Fin m}
    (hmember : member ∈ T) {insertWeight : ℝ}
    (hweightPos : 0 < insertWeight) (hweightLt : insertWeight < 1)
    (inserted : Fin 3 → ℝ)
    (hdom : (subsetSum D T - 1).PosSemidef) :
    ¬ (finiteDeflationMixedGap (subsetSum D (T.erase member))
        insertWeight inserted).PosDef
      ↔
        1 + (1 - insertWeight) *
              (inserted ⬝ᵥ
                ((finiteDeflationDominatorBase D T insertWeight)⁻¹ *ᵥ inserted))
          ≤ (1 + (1 - insertWeight) *
                (inserted ⬝ᵥ
                  ((finiteDeflationDominatorBase D T insertWeight)⁻¹ *ᵥ inserted)))
              * (D.atom member ⬝ᵥ
                ((finiteDeflationDominatorBase D T insertWeight)⁻¹ *ᵥ
                  D.atom member))
            - (1 - insertWeight) *
                (D.atom member ⬝ᵥ
                  ((finiteDeflationDominatorBase D T insertWeight)⁻¹ *ᵥ inserted)) ^ 2 := by
  let base := finiteDeflationDominatorBase D T insertWeight
  let scale : ℝ := 1 - insertWeight
  let update : Fin 3 → ℝ := Real.sqrt scale • inserted
  have hscalePos : 0 < scale := by
    dsimp only [scale]
    linarith
  have hbasePos : base.PosDef := by
    dsimp only [base, finiteDeflationDominatorBase]
    rw [add_comm]
    exact Matrix.PosDef.add_posSemidef
      (Matrix.PosDef.smul Matrix.PosDef.one hweightPos) hdom
  have hupdateAtom : atomMatrix update = scale • atomMatrix inserted := by
    dsimp only [update]
    rw [atomMatrix_smul, Real.sq_sqrt hscalePos.le]
  have hupdatedPos : (base + atomMatrix update).PosDef :=
    hbasePos.add_posSemidef (posSemidef_atomMatrix update)
  have hmixed :
      finiteDeflationMixedGap (subsetSum D (T.erase member)) insertWeight inserted
        = (base + atomMatrix update) - atomMatrix (D.atom member) := by
    rw [finiteDeflationMixedGap_erase_eq_dominatorBase_add_sub
      D hmember insertWeight inserted, hupdateAtom]
  have hqvv : 0 ≤ inserted ⬝ᵥ (base⁻¹ *ᵥ inserted) := by
    have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp
      hbasePos.inv.posSemidef).2 inserted
    rwa [star_trivial] at h
  have hdenPos : 0 < 1 + scale * (inserted ⬝ᵥ (base⁻¹ *ᵥ inserted)) := by
    nlinarith [mul_nonneg hscalePos.le hqvv]
  have hupdateReading := update_cross_reading hbasePos update
    (D.atom member) (D.atom member)
  have hupdateSelf : update ⬝ᵥ (base⁻¹ *ᵥ update)
      = scale * (inserted ⬝ᵥ (base⁻¹ *ᵥ inserted)) := by
    dsimp only [update]
    simp only [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    calc
      Real.sqrt scale *
            (Real.sqrt scale * (inserted ⬝ᵥ (base⁻¹ *ᵥ inserted)))
          = (Real.sqrt scale) ^ 2 *
              (inserted ⬝ᵥ (base⁻¹ *ᵥ inserted)) := by ring
      _ = scale * (inserted ⬝ᵥ (base⁻¹ *ᵥ inserted)) := by
        rw [Real.sq_sqrt hscalePos.le]
  have hmemberUpdate : D.atom member ⬝ᵥ (base⁻¹ *ᵥ update)
      = Real.sqrt scale *
          (D.atom member ⬝ᵥ (base⁻¹ *ᵥ inserted)) := by
    dsimp only [update]
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
  have hupdateMember : update ⬝ᵥ (base⁻¹ *ᵥ D.atom member)
      = Real.sqrt scale *
          (D.atom member ⬝ᵥ (base⁻¹ *ᵥ inserted)) := by
    dsimp only [update]
    rw [smul_dotProduct, smul_eq_mul]
    have hinvT : (base⁻¹)ᵀ = base⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, PosDef.transpose_eq hbasePos]
    rw [dot_mulVec_comm hinvT inserted (D.atom member)]
  have hsqrtCross :
      (Real.sqrt scale *
          (D.atom member ⬝ᵥ (base⁻¹ *ᵥ inserted))) *
          (Real.sqrt scale *
            (D.atom member ⬝ᵥ (base⁻¹ *ᵥ inserted)))
        = scale *
            (D.atom member ⬝ᵥ (base⁻¹ *ᵥ inserted)) ^ 2 := by
    calc
      _ = (Real.sqrt scale) ^ 2 *
          (D.atom member ⬝ᵥ (base⁻¹ *ᵥ inserted)) ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt hscalePos.le]
  rw [hupdateSelf, hmemberUpdate, hupdateMember, hsqrtCross] at hupdateReading
  have hcriterion :
      (finiteDeflationMixedGap (subsetSum D (T.erase member))
          insertWeight inserted).PosDef
        ↔ D.atom member ⬝ᵥ
            ((base + atomMatrix update)⁻¹ *ᵥ D.atom member) < 1 := by
    rw [hmixed]
    simpa only [atomMatrix] using
      (posDef_sub_vecMulVec_iff
        (base + atomMatrix update) hupdatedPos (D.atom member))
  constructor
  · intro hnot
    have hreading : 1 ≤ D.atom member ⬝ᵥ
        ((base + atomMatrix update)⁻¹ *ᵥ D.atom member) := by
      by_contra hlt
      push Not at hlt
      exact hnot (hcriterion.mpr hlt)
    have hmul := mul_le_mul_of_nonneg_left hreading hdenPos.le
    rw [mul_one, hupdateReading] at hmul
    simpa only [base, scale] using hmul
  · intro hcap hpos
    have hreading := hcriterion.mp hpos
    have hmul := mul_lt_mul_of_pos_left hreading hdenPos
    rw [mul_one, hupdateReading] at hmul
    have hcap' := hcap
    simpa only [base, scale] using (not_lt_of_ge hcap' hmul)

/-- **EVERY MEMBER OF A DEFLATED DOMINATOR CARRIES THE FINITE CAP.**

At an actual `(6,3)` tie, deleting any member from any weakly dominating
deflated triple produces a refused mixed triple upstairs.  The exact iff above
therefore supplies its cleared repaired-inverse cap, simultaneously for all
three members.  No enemy, coexistence pattern, or open family hypothesis is
used. -/
theorem finiteDeflationDominator_member_clearedCap_of_isTie
    (design : WeightedDesign 6 3) (htie : IsTie design) (dropped : Fin 6)
    (congruence : Matrix (Fin 3) (Fin 3) ℝ) (hunit : IsUnit congruence.det)
    (hslack : (0 : ℝ) < 1 - design.weight dropped)
    (hcongruence : congruenceᵀ
      * (1 - design.weight dropped • atomMatrix (design.atom dropped))
      * congruence = 1)
    {dominator : Finset (Fin 5)} (hcard : dominator.card = 3)
    (hdom : (subsetSum
      (deflatedDesign design dropped congruence hslack hcongruence) dominator - 1).PosSemidef)
    {member : Fin 5} (hmember : member ∈ dominator) :
    1 + (1 - design.weight dropped) *
          (deflatedDroppedAtom design dropped congruence ⬝ᵥ
            ((finiteDeflationDominatorBase
              (deflatedDesign design dropped congruence hslack hcongruence)
              dominator (design.weight dropped))⁻¹ *ᵥ
                deflatedDroppedAtom design dropped congruence))
      ≤ (1 + (1 - design.weight dropped) *
            (deflatedDroppedAtom design dropped congruence ⬝ᵥ
              ((finiteDeflationDominatorBase
                (deflatedDesign design dropped congruence hslack hcongruence)
                dominator (design.weight dropped))⁻¹ *ᵥ
                  deflatedDroppedAtom design dropped congruence)))
          * ((deflatedDesign design dropped congruence hslack hcongruence).atom member
              ⬝ᵥ ((finiteDeflationDominatorBase
                (deflatedDesign design dropped congruence hslack hcongruence)
                dominator (design.weight dropped))⁻¹ *ᵥ
                  (deflatedDesign design dropped congruence hslack hcongruence).atom member))
        - (1 - design.weight dropped) *
            ((deflatedDesign design dropped congruence hslack hcongruence).atom member
              ⬝ᵥ ((finiteDeflationDominatorBase
                (deflatedDesign design dropped congruence hslack hcongruence)
                dominator (design.weight dropped))⁻¹ *ᵥ
                  deflatedDroppedAtom design dropped congruence)) ^ 2 := by
  have hweightPos : 0 < design.weight dropped := design.weight_pos dropped
  have hweightLt : design.weight dropped < 1 := by linarith
  have heraseCard : (dominator.erase member).card = 2 := by
    rw [Finset.card_erase_of_mem hmember, hcard]
  have hnot := not_posDef_finiteDeflationMixedGap_of_isTie
    design htie dropped congruence hunit hslack hcongruence
      (dominator.erase member) heraseCard
  exact (not_posDef_finiteDeflationMixedGap_erase_member_iff_clearedCap
    (deflatedDesign design dropped congruence hslack hcongruence)
    hmember hweightPos hweightLt (deflatedDroppedAtom design dropped congruence)
    hdom).mp hnot

end Gtz
