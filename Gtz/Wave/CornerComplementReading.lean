/-
Copyright (c) 2026 Grigory Evko. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Gtz.Wave.CornerCoweightCeiling
import Gtz.LinAlg.DepthTwoDowndate

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

/-!
# Law A in the complement metric

`Gtz.corner_backgroundLaw_of_isTie` floors the gap scale of a corner through the
BACKGROUND `S_all − 2·1`.  That matrix is a six-atom sum, and its inverse is the
only place the law mentions the atoms outside the corner.

This module removes it.  The corner splits the background exactly,
`P = Q + lam·u uᵀ` with `Q = S_out − 1`, so Sherman and Morrison carry the axis
reading from one metric to the other:

  `u ⬝ᵥ (P⁻¹ u) = q / (1 + lam·q)`,  `q := u ⬝ᵥ (Q⁻¹ u)`.

Law A then reads, at every corner of every tie whose complement gap is
invertible,

  `lam · (u ⬝ᵥ ((S_out − 1)⁻¹ u)) < −1`.

The complement gap reads the axis STRICTLY NEGATIVELY, and no six-atom inverse
survives.

## Two scalars, one letter

The prose of `Gtz/Wave/CornerCoweightCeiling.lean` writes `kappa` for
`u ⬝ᵥ (adj(S_out) u) / det(S_out)`, the axis reading in the complement MOMENT
metric.  Law A's scalar is `u ⬝ᵥ (P⁻¹ u)`, the axis reading in the background
metric, and the scalar below is the axis reading in the complement GAP metric.
The three are different objects.  The first two differ by the identity matrix,
which does not commute with the passage to an adjugate, so no short relation
between them exists and none is claimed here.
-/

namespace Gtz

open Matrix Finset

variable {m : ℕ}

/-! ## Part 1 — the rank-one sandwich -/

/-- **A SYMMETRIC RANK-ONE SANDWICH IS A SQUARE.**  For a symmetric `A` the
reading of `A · (g gᵀ) · A` at `u` is the square of the reading of `A` between
`g` and `u`. -/
theorem dotProduct_sandwich_vecMulVec {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : Aᵀ = A)
    (g u : Fin 3 → ℝ) :
    u ⬝ᵥ ((A * Matrix.vecMulVec g g * A) *ᵥ u) = (g ⬝ᵥ (A *ᵥ u)) ^ 2 := by
  have hstep : (A * Matrix.vecMulVec g g * A) *ᵥ u
      = (g ⬝ᵥ (A *ᵥ u)) • (A *ᵥ g) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, vecMulVec_mulVec_eq,
      Matrix.mulVec_smul]
  rw [hstep, dotProduct_smul, smul_eq_mul, ← dotProduct_symm_mulVec_comm hA u g,
    dotProduct_comm (A *ᵥ u) g]
  ring

/-! ## Part 2 — the axis reading in the complement gap metric -/

/-- **THE AXIS READING TRANSPORTS BY SHERMAN AND MORRISON.**  At a corner the
complement gap is a rank-one downdate of the background, so its axis reading is
the background reading divided by one minus the scaled reading. -/
theorem corner_complement_axis_reading (D : WeightedDesign m 3) (C : Finset (Fin m))
    (hbg : (cornerBackground D).PosDef) {lam : ℝ} (hlam : 0 ≤ lam) {u : Fin 3 → ℝ}
    (hgap : subsetSum D C - 1 = lam • atomMatrix u)
    (hne : lam * (u ⬝ᵥ ((cornerBackground D)⁻¹ *ᵥ u)) ≠ 1) :
    u ⬝ᵥ ((subsetSum D Cᶜ - 1)⁻¹ *ᵥ u)
      = (1 - lam * (u ⬝ᵥ ((cornerBackground D)⁻¹ *ᵥ u)))⁻¹
        * (u ⬝ᵥ ((cornerBackground D)⁻¹ *ᵥ u)) := by
  classical
  have hsymInv : ((cornerBackground D)⁻¹)ᵀ = (cornerBackground D)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, PosDef.transpose_eq hbg]
  have hscaled : (Real.sqrt lam • u) ⬝ᵥ ((cornerBackground D)⁻¹ *ᵥ (Real.sqrt lam • u))
      = lam * (u ⬝ᵥ ((cornerBackground D)⁻¹ *ᵥ u)) := by
    rw [dotProduct_smul_mulVec_smul, Real.mul_self_sqrt hlam]
  have hsplit : subsetSum D Cᶜ - 1
      = cornerBackground D
        - Matrix.vecMulVec (Real.sqrt lam • u) (Real.sqrt lam • u) := by
    rw [subsetSum_compl_sub_one_eq_cornerBackground_sub D C hgap,
      smul_atomMatrix_eq_vecMulVec hlam u]
  have hsm := shermanMorrison_downdate_inv (cornerBackground D) hbg (Real.sqrt lam • u)
    (by rw [hscaled]; exact hne)
  rw [hsplit, hsm, hscaled, Matrix.add_mulVec, dotProduct_add,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    dotProduct_sandwich_vecMulVec hsymInv]
  have hread : (Real.sqrt lam • u) ⬝ᵥ ((cornerBackground D)⁻¹ *ᵥ u)
      = Real.sqrt lam * (u ⬝ᵥ ((cornerBackground D)⁻¹ *ᵥ u)) := by
    rw [smul_dotProduct, smul_eq_mul]
  rw [hread, mul_pow, Real.sq_sqrt hlam]
  set base : ℝ := u ⬝ᵥ ((cornerBackground D)⁻¹ *ᵥ u) with hbase
  have hden : (1 : ℝ) - base * lam ≠ 0 := by
    rw [mul_comm base lam]
    exact sub_ne_zero.mpr (Ne.symm hne)
  field_simp
  ring

/-! ## Part 3 — Law A with no background matrix -/

/-- **LAW A IN THE COMPLEMENT METRIC.**  At every corner of every tie whose
complement gap is invertible, the complement gap reads the corner axis strictly
negatively, and strongly:

  `lam · (u ⬝ᵥ ((S_out − 1)⁻¹ u)) < −1`.

Law A floors the same gap scale through the inverse of the six-atom background.
Here no six-atom sum appears.  The hypothesis is the invertibility of the
complement gap, written as the background reading away from one.  At the excluded
value the complement gap is singular and its inverse carries no information. -/
theorem corner_complement_reading_lt_neg_one (D : WeightedDesign m 3) (htie : IsTie D)
    (C : Finset (Fin m)) (hcompl : (Cᶜ : Finset (Fin m)).card = 3)
    (hbg : (cornerBackground D).PosDef) {lam : ℝ} (hlam : 0 ≤ lam) {u : Fin 3 → ℝ}
    (hgap : subsetSum D C - 1 = lam • atomMatrix u)
    (hne : lam * (u ⬝ᵥ ((cornerBackground D)⁻¹ *ᵥ u)) ≠ 1) :
    lam * (u ⬝ᵥ ((subsetSum D Cᶜ - 1)⁻¹ *ᵥ u)) < -1 := by
  classical
  have hlaw := corner_backgroundLaw_of_isTie D htie C hcompl hbg hlam hgap
  rw [corner_complement_axis_reading D C hbg hlam hgap hne]
  set scaled : ℝ := lam * (u ⬝ᵥ ((cornerBackground D)⁻¹ *ᵥ u)) with hscaled
  have hgt : 1 < scaled := lt_of_le_of_ne hlaw (Ne.symm hne)
  have hden : (1 : ℝ) - scaled < 0 := by linarith
  have hdenNe : (1 : ℝ) - scaled ≠ 0 := ne_of_lt hden
  have hinvNeg : (1 - scaled)⁻¹ < 0 := inv_lt_zero.mpr hden
  have hcancel : (1 - scaled)⁻¹ * (1 - scaled) = 1 := inv_mul_cancel₀ hdenNe
  have hrewrite : lam * ((1 - scaled)⁻¹ * (u ⬝ᵥ ((cornerBackground D)⁻¹ *ᵥ u)))
      = (1 - scaled)⁻¹ * scaled := by rw [hscaled]; ring
  rw [hrewrite]
  nlinarith [hcancel, hinvNeg]

/-! ## Part 4 — the gap scale, determined -/

/-- **THE GAP SCALE OF A CORNER IS DETERMINED, NOT BRACKETED.**  Given a family
of isolating pair functionals, one for each inside atom, the compatibility scalar
of `Gtz.corner_coweight_traceLaw` collapses:

  `lam · (Σ_a c_a · φ_aa − uᵀ adj(S_out) u) = det(S_out) · Σ_{d outside} t_d`.

Every occurrence of `Σ_a c_a` cancels against the co-rank term.  The isolate law
turns each inside co-weight into `lam · c_a`, and the inside co-weights total
`2 + Σ_{d outside} t_d` because the weights of the whole design total one.

This is strictly stronger than a floor on the gap scale, and it is the first
consumer of the trace law. -/
theorem corner_gapScale_exact (D : WeightedDesign m 3) (C : Finset (Fin m))
    (hcard : C.card = 3) (hcompl : (Cᶜ : Finset (Fin m)).card = 3) {lam : ℝ}
    {u : Fin 3 → ℝ} (hgap : subsetSum D C - 1 = lam • atomMatrix u)
    (hdet : (subsetSum D Cᶜ).det ≠ 0)
    (Y : Fin m → Fin m → Fin m → ℝ) (hdiag : ∀ a ∈ C, ∀ d ∈ Cᶜ, Y a d d = 0)
    (hiso : ∀ a ∈ C, ∀ b ∈ C,
      cornerPairForm D C (Y a) (D.atom b) = if b = a then 1 else 0) :
    lam * ((∑ a ∈ C, cornerPairForm D C (Y a) u
          * (D.atom a ⬝ᵥ ((subsetSum D Cᶜ).adjugate *ᵥ D.atom a)))
        - u ⬝ᵥ ((subsetSum D Cᶜ).adjugate *ᵥ u))
      = (subsetSum D Cᶜ).det * ∑ d ∈ Cᶜ, D.weight d := by
  classical
  have hisolate : ∀ a ∈ C, 1 - D.weight a = lam * cornerPairForm D C (Y a) u :=
    fun a ha => corner_coweight_isolate D C hcompl hgap (Y a) (hdiag a ha) ha (hiso a ha)
  have htrace := corner_coweight_traceLaw D C hcard hcompl hgap hdet
  have hsplit : ∑ a ∈ C, (1 - D.weight a)
        * (D.atom a ⬝ᵥ ((subsetSum D Cᶜ).adjugate *ᵥ D.atom a) - (subsetSum D Cᶜ).det)
      = (∑ a ∈ C, (1 - D.weight a)
          * (D.atom a ⬝ᵥ ((subsetSum D Cᶜ).adjugate *ᵥ D.atom a)))
        - (subsetSum D Cᶜ).det * ∑ a ∈ C, (1 - D.weight a) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  have hlead : ∑ a ∈ C, (1 - D.weight a)
        * (D.atom a ⬝ᵥ ((subsetSum D Cᶜ).adjugate *ᵥ D.atom a))
      = lam * ∑ a ∈ C, cornerPairForm D C (Y a) u
        * (D.atom a ⬝ᵥ ((subsetSum D Cᶜ).adjugate *ᵥ D.atom a)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [hisolate a ha]
    ring
  have hcosum : ∑ a ∈ C, (1 - D.weight a) = 2 + ∑ d ∈ Cᶜ, D.weight d := by
    have htot := sum_weight_add_compl D C
    have hthree : ∑ a ∈ C, (1 - D.weight a) = 3 - ∑ a ∈ C, D.weight a := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, hcard]
      norm_num
    linarith
  rw [hsplit, hlead, hcosum] at htrace
  rw [mul_sub]
  linarith
