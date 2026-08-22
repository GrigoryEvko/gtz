import Gtz.LinAlg.SchurRankOne
import Gtz.Wave.CornerRefusalCensus
import Gtz.Wave.TotalGapSpectralFloor
import Gtz.Wave.GaleSelfDualCell

/-!
# The corner background law

A **corner** of a design is a `k`-subset `C` whose gap is rank one,
`S_C − 1 = lam • atomMatrix u`.  Its complement carries the whole refusal
burden that the census does not already discharge.

Two facts about a corner are already in the tree and are NOT re-proved here:

* `Gtz.corner_census_not_posDef` and `Gtz.isTie_iff_corner_refusals`
  (`Gtz/Wave/CornerRefusalCensus.lean`) — ten of the twenty triples of a `(6,3)`
  corner refuse with no tie hypothesis, so a tie is ten refusals, not twenty;
* `Gtz.outside_leverage_adj` (`Gtz/Wave/OutsideFrameLaws.lean`) — the complement
  triple is orthonormal in its own dual metric.

What this file adds is the **background law**.  Write

  `cornerBackground D = S_all − 2·1`.

Then the complement gap is a rank-one DOWNDATE of that one matrix,

  `S_{Cᶜ} − 1 = cornerBackground D − lam • atomMatrix u`   (`Gtz.subsetSum_compl_sub_one_eq_cornerBackground_sub`),

so the strict rank-one Schur step prices the complement's refusal exactly:

  `S_{Cᶜ} − 1 ≻ 0  ↔  lam · (u ⬝ᵥ (cornerBackground D)⁻¹ u) < 1`.

At a tie the complement refuses, and the inequality turns around:

  **`1 ≤ lam · (u ⬝ᵥ (cornerBackground D)⁻¹ u)`**   (`Gtz.corner_backgroundLaw_of_isTie`).

The gap scale of a corner is floored by the GLOBAL design, through the inverse of
a matrix that mentions neither the corner nor its complement.  This is a
different statement from the landed weight window
`Gtz.corner_gapScale_window`, whose two ends are weight expressions; here no
weight appears at all.

At `(6,3)` the background is positive definite at every primitive tie
(`Gtz.posDef_subsetSum_univ_sub_two_of_isPrimitiveDesign_of_isTie`), so the law
is unconditional there: `Gtz.corner_backgroundLaw_of_isPrimitiveDesign_of_isTie`.
-/

namespace Gtz

open Matrix

variable {m k : ℕ}

/-! ## 1. The background matrix -/

/-- **The corner background** `S_all − 2·1`.  The complement gap of a corner is a
rank-one downdate of it. -/
noncomputable def cornerBackground (D : WeightedDesign m k) :
    Matrix (Fin k) (Fin k) ℝ :=
  subsetSum D Finset.univ - 2 • (1 : Matrix (Fin k) (Fin k) ℝ)

/-- **The complement gap of a corner is a rank-one downdate of the background.**
Splitting `S_all` at `C` and substituting the rank-one gap leaves one subtraction. -/
theorem subsetSum_compl_sub_one_eq_cornerBackground_sub (D : WeightedDesign m k)
    (C : Finset (Fin m)) {lam : ℝ} {u : Fin k → ℝ}
    (hgap : subsetSum D C - 1 = lam • atomMatrix u) :
    subsetSum D Cᶜ - 1 = cornerBackground D - lam • atomMatrix u := by
  have hsplit := subsetSum_add_compl D C
  have hC : subsetSum D C = 1 + lam • atomMatrix u := by
    rw [← hgap]; abel
  rw [cornerBackground, ← hsplit, hC, two_smul]
  abel

/-! ## 2. The rank-one rescaling -/

/-- A nonnegative multiple of an atom matrix is the atom matrix of the rescaled
vector, in `vecMulVec` form — the shape the strict Schur step consumes. -/
theorem smul_atomMatrix_eq_vecMulVec {lam : ℝ} (hlam : 0 ≤ lam) (u : Fin k → ℝ) :
    lam • atomMatrix u
      = Matrix.vecMulVec (Real.sqrt lam • u) (Real.sqrt lam • u) := by
  ext i j
  simp only [atomMatrix, Matrix.vecMulVec_apply, Matrix.smul_apply, Pi.smul_apply,
    smul_eq_mul]
  have hsq : Real.sqrt lam * Real.sqrt lam = lam := Real.mul_self_sqrt hlam
  calc lam * (u i * u j)
      = (Real.sqrt lam * Real.sqrt lam) * (u i * u j) := by rw [hsq]
    _ = Real.sqrt lam * u i * (Real.sqrt lam * u j) := by ring

/-- The reading of a rescaled vector against a form rescales by the square. -/
theorem dotProduct_smul_mulVec_smul (c : ℝ) (N : Matrix (Fin k) (Fin k) ℝ)
    (u : Fin k → ℝ) :
    (c • u) ⬝ᵥ (N *ᵥ (c • u)) = (c * c) * (u ⬝ᵥ (N *ᵥ u)) := by
  rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  ring

/-! ## 3. The background law -/

/-- **The complement of a corner dominates strictly exactly when the background
reads the axis below one.**  A rank-one downdate of a positive definite matrix is
positive definite precisely when its reading is under one, and the complement gap
IS that downdate. -/
theorem corner_compl_posDef_iff (D : WeightedDesign m k) (C : Finset (Fin m))
    (hbg : (cornerBackground D).PosDef) {lam : ℝ} (hlam : 0 ≤ lam) {u : Fin k → ℝ}
    (hgap : subsetSum D C - 1 = lam • atomMatrix u) :
    (subsetSum D Cᶜ - 1).PosDef
      ↔ lam * (u ⬝ᵥ ((cornerBackground D)⁻¹ *ᵥ u)) < 1 := by
  rw [subsetSum_compl_sub_one_eq_cornerBackground_sub D C hgap,
    smul_atomMatrix_eq_vecMulVec hlam u,
    posDef_sub_vecMulVec_iff _ hbg,
    dotProduct_smul_mulVec_smul, Real.mul_self_sqrt hlam]

/-- **THE BACKGROUND LAW.**  At a tie, the complement of a corner refuses, so the
gap scale of the corner is floored by the background reading of its axis:

  `1 ≤ lam · (u ⬝ᵥ (S_all − 2·1)⁻¹ u)`.

No weight appears on either side. -/
theorem corner_backgroundLaw_of_isTie (D : WeightedDesign m k) (htie : IsTie D)
    (C : Finset (Fin m)) (hcompl : (Cᶜ : Finset (Fin m)).card = k)
    (hbg : (cornerBackground D).PosDef) {lam : ℝ} (hlam : 0 ≤ lam) {u : Fin k → ℝ}
    (hgap : subsetSum D C - 1 = lam • atomMatrix u) :
    1 ≤ lam * (u ⬝ᵥ ((cornerBackground D)⁻¹ *ᵥ u)) := by
  by_contra hcon
  push_neg at hcon
  exact htie.2 Cᶜ hcompl
    ((corner_compl_posDef_iff D C hbg hlam hgap).mpr hcon)

/-- **The gap scale of a corner of a tie is strictly positive.**  A vanishing
scale would make the background law read `1 ≤ 0`. -/
theorem corner_gapScale_pos_of_isTie (D : WeightedDesign m k) (htie : IsTie D)
    (C : Finset (Fin m)) (hcompl : (Cᶜ : Finset (Fin m)).card = k)
    (hbg : (cornerBackground D).PosDef) {lam : ℝ} (hlam : 0 ≤ lam) {u : Fin k → ℝ}
    (hgap : subsetSum D C - 1 = lam • atomMatrix u) :
    0 < lam := by
  rcases hlam.lt_or_eq with h | h
  · exact h
  · exfalso
    have hlaw := corner_backgroundLaw_of_isTie D htie C hcompl hbg hlam hgap
    rw [← h, zero_mul] at hlaw
    linarith

/-- **The axis is read strictly by the background at a tie.**  The corner axis is
never in the kernel of the background reading. -/
theorem corner_axis_backgroundReading_pos_of_isTie (D : WeightedDesign m k)
    (htie : IsTie D) (C : Finset (Fin m)) (hcompl : (Cᶜ : Finset (Fin m)).card = k)
    (hbg : (cornerBackground D).PosDef) {lam : ℝ} (hlam : 0 ≤ lam) {u : Fin k → ℝ}
    (hgap : subsetSum D C - 1 = lam • atomMatrix u) :
    0 < u ⬝ᵥ ((cornerBackground D)⁻¹ *ᵥ u) := by
  have hlaw := corner_backgroundLaw_of_isTie D htie C hcompl hbg hlam hgap
  by_contra hcon
  push_neg at hcon
  nlinarith [hlaw, mul_nonpos_of_nonneg_of_nonpos hlam hcon]

/-! ## 4. The `(6,3)` instance, unconditional -/

/-- **The background law at `(6,3)`, with no side hypothesis.**  A primitive tie
has `S_all ≻ 2·1`, so the background is positive definite for free and the law
holds outright. -/
theorem corner_backgroundLaw_of_isPrimitiveDesign_of_isTie (D : WeightedDesign 6 3)
    (hprimitive : IsPrimitiveDesign D) (htie : IsTie D) (C : Finset (Fin 6))
    (hcard : C.card = 3) {lam : ℝ} (hlam : 0 ≤ lam) {u : Fin 3 → ℝ}
    (hgap : subsetSum D C - 1 = lam • atomMatrix u) :
    1 ≤ lam * (u ⬝ᵥ ((cornerBackground D)⁻¹ *ᵥ u)) := by
  have hcompl : (Cᶜ : Finset (Fin 6)).card = 3 := by
    rw [Finset.card_compl, hcard]; simp
  have hbg : (cornerBackground D).PosDef :=
    posDef_subsetSum_univ_sub_two_of_isPrimitiveDesign_of_isTie D hprimitive htie
  exact corner_backgroundLaw_of_isTie D htie C hcompl hbg hlam hgap

/-- **A corner of a primitive `(6,3)` tie has a strictly positive gap scale.** -/
theorem corner_gapScale_pos_of_isPrimitiveDesign_of_isTie (D : WeightedDesign 6 3)
    (hprimitive : IsPrimitiveDesign D) (htie : IsTie D) (C : Finset (Fin 6))
    (hcard : C.card = 3) {lam : ℝ} (hlam : 0 ≤ lam) {u : Fin 3 → ℝ}
    (hgap : subsetSum D C - 1 = lam • atomMatrix u) :
    0 < lam := by
  have hcompl : (Cᶜ : Finset (Fin 6)).card = 3 := by
    rw [Finset.card_compl, hcard]; simp
  have hbg : (cornerBackground D).PosDef :=
    posDef_subsetSum_univ_sub_two_of_isPrimitiveDesign_of_isTie D hprimitive htie
  exact corner_gapScale_pos_of_isTie D htie C hcompl hbg hlam hgap


/-! ## 5. The four-set lever

A primitive `(6,3)` tie carries a strictly dominating FOUR-set
(`Gtz.CoReadingDowndate`, the squeeze).  A corner forbids that four-set from
containing the corner: adding one atom to a rank-one gap leaves a rank-two
matrix, and rank two never fills three dimensions.  So the strict four-set of a
corner tie omits at least one atom of the corner — an EXISTENCE constraint
pointing the opposite way to all ten refusals. -/

/-- **A corner plus one atom is never strictly dominating.**  The gap of
`insert d C` is a scaled atom plus an atom, which is singular. -/
theorem corner_insert_not_posDef (D : WeightedDesign m 3) (C : Finset (Fin m))
    {lam : ℝ} {u : Fin 3 → ℝ} (hgap : subsetSum D C - 1 = lam • atomMatrix u)
    {d : Fin m} (hd : d ∉ C) :
    ¬ (subsetSum D (insert d C) - 1).PosDef := by
  classical
  have hins : subsetSum D (insert d C)
      = atomMatrix (D.atom d) + subsetSum D C := by
    rw [subsetSum, subsetSum, Finset.sum_insert hd]
  have hshape : subsetSum D (insert d C) - 1
      = lam • atomMatrix u + atomMatrix (D.atom d) := by
    rw [hins]
    have : atomMatrix (D.atom d) + subsetSum D C - 1
        = atomMatrix (D.atom d) + (subsetSum D C - 1) := by abel
    rw [this, hgap]; abel
  have hdet : (subsetSum D (insert d C) - 1).det = 0 := by
    rw [hshape]; exact det_atomPair_eq_zero lam u (D.atom d)
  obtain ⟨z, hz, hker⟩ := exists_kernel_of_det_eq_zero hdet
  refine not_posDef_of_nonpos_reading hz ?_
  rw [hker, dotProduct_zero]

/-- **The strict four-set of a corner omits an atom of the corner.**  No superset
of a corner with one more atom dominates strictly. -/
theorem strict_superset_of_corner_not_subset (D : WeightedDesign m 3)
    (C : Finset (Fin m)) {lam : ℝ} {u : Fin 3 → ℝ}
    (hgap : subsetSum D C - 1 = lam • atomMatrix u)
    (T : Finset (Fin m)) (hcard : T.card = C.card + 1)
    (hstrict : (subsetSum D T - 1).PosDef) :
    ¬ (C ⊆ T) := by
  classical
  intro hsub
  obtain ⟨d, hdT, hdC⟩ : ∃ d ∈ T, d ∉ C := by
    by_contra hcon
    push_neg at hcon
    have hTC : T ⊆ C := fun x hx => hcon x hx
    have := Finset.card_le_card hTC
    omega
  have hTeq : insert d C = T := by
    refine Finset.eq_of_subset_of_card_le (Finset.insert_subset hdT hsub) ?_
    rw [Finset.card_insert_of_notMem hdC]; omega
  rw [← hTeq] at hstrict
  exact corner_insert_not_posDef D C hgap hdC hstrict

end Gtz
