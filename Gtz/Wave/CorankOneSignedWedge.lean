/-
# The signed wedge balance at a corank-one gap

The landed signed-wedge law identifies the signed bracket total of the gap
coefficient family with twice the adjugate quadratic form.  The landed
unit-null law identifies that adjugate quadratic form with one squared normal
reading.  Combining them gives, for every subset gap killing a unit vector
`u`,

  `signedWedge = 2 * e₂(gap) * (probe · u)²`.

After splitting the gap coefficients into labels inside and outside the
subset, this becomes an exact direction-wise balance.  On the null plane
`uᗮ` the correction vanishes, so the like-pair wedge mass equals the mixed-pair
wedge mass.  Unlike the older corner balance, the gap may have rank two; only
the probe is required to lie in its null plane.
-/
import Gtz.Wave.SignedWedgeAdjugateLaw
import Gtz.Wave.NullProbeFourSetLaw
import Gtz.Wave.CoexistenceSharedPair

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix Finset

variable {m : ℕ}

/-- **THE SIGNED WEDGE OF A UNIT-NULL GAP IS ONE SQUARED READING.**
If a subset gap kills a unit vector, its entire signed wedge family is the
second invariant of the gap times the squared reading of the probe on that
null vector.  No positivity or rank hypothesis is needed. -/
theorem signedWedge_gapFamily_eq_secondInvariant_mul_sq_of_unitNull
    (D : WeightedDesign m 3) (C : Finset (Fin m)) {unitNormal : Fin 3 → ℝ}
    (hnull : (subsetSum D C - 1) *ᵥ unitNormal = 0)
    (hunit : unitNormal ⬝ᵥ unitNormal = 1) (probe : Fin 3 → ℝ) :
    (∑ leftLabel, ∑ rightLabel,
        cornerCoef D C leftLabel * cornerCoef D C rightLabel
          * tripleBracket (D.atom leftLabel) (D.atom rightLabel) probe ^ 2)
      = 2 * secondInvariantOfThree (subsetSum D C - 1)
          * (probe ⬝ᵥ unitNormal) ^ 2 := by
  rw [signedWedge_gapFamily_eq_adjugate D C probe,
    adjugate_reading_of_unit_null (transpose_subsetSum_sub_one D C) hnull hunit]
  ring

/-- **THE SIGNED WEDGE VANISHES ON THE NULL PLANE.**  This is the corank-one
analogue of the corner's identically vanishing wedge total. -/
theorem signedWedge_gapFamily_eq_zero_of_unitNull_of_perp
    (D : WeightedDesign m 3) (C : Finset (Fin m)) {unitNormal : Fin 3 → ℝ}
    (hnull : (subsetSum D C - 1) *ᵥ unitNormal = 0)
    (hunit : unitNormal ⬝ᵥ unitNormal = 1) (probe : Fin 3 → ℝ)
    (hperp : probe ⬝ᵥ unitNormal = 0) :
    (∑ leftLabel, ∑ rightLabel,
        cornerCoef D C leftLabel * cornerCoef D C rightLabel
          * tripleBracket (D.atom leftLabel) (D.atom rightLabel) probe ^ 2) = 0 := by
  rw [signedWedge_gapFamily_eq_secondInvariant_mul_sq_of_unitNull
    D C hnull hunit probe, hperp]
  ring

/-- **THE CORANK-ONE WEDGE BALANCE.**  For a gap with unit null vector, the
like-pair wedge mass equals the mixed-pair wedge mass plus the exact adjugate
correction.  The double sums count ordered pairs, hence the factor two on the
mixed term. -/
theorem wedgeBalance_of_unitNull
    (D : WeightedDesign m 3) (C : Finset (Fin m)) {unitNormal : Fin 3 → ℝ}
    (hnull : (subsetSum D C - 1) *ᵥ unitNormal = 0)
    (hunit : unitNormal ⬝ᵥ unitNormal = 1) (probe : Fin 3 → ℝ) :
    (∑ a ∈ C, ∑ b ∈ C, (1 - D.weight a) * (1 - D.weight b)
        * tripleBracket (D.atom a) (D.atom b) probe ^ 2)
      + (∑ d ∈ Cᶜ, ∑ e ∈ Cᶜ, D.weight d * D.weight e
          * tripleBracket (D.atom d) (D.atom e) probe ^ 2)
      = 2 * ∑ a ∈ C, ∑ d ∈ Cᶜ, (1 - D.weight a) * D.weight d
          * tripleBracket (D.atom a) (D.atom d) probe ^ 2
        + 2 * secondInvariantOfThree (subsetSum D C - 1)
          * (probe ⬝ᵥ unitNormal) ^ 2 := by
  classical
  have htotal := signedWedge_gapFamily_eq_secondInvariant_mul_sq_of_unitNull
    D C hnull hunit probe
  have hrow : ∀ leftLabel : Fin m,
      (∑ rightLabel, cornerCoef D C leftLabel * cornerCoef D C rightLabel
          * tripleBracket (D.atom leftLabel) (D.atom rightLabel) probe ^ 2)
        = (∑ b ∈ C, cornerCoef D C leftLabel * cornerCoef D C b
              * tripleBracket (D.atom leftLabel) (D.atom b) probe ^ 2)
          + ∑ e ∈ Cᶜ, cornerCoef D C leftLabel * cornerCoef D C e
              * tripleBracket (D.atom leftLabel) (D.atom e) probe ^ 2 := by
    intro leftLabel
    rw [← Finset.sum_add_sum_compl C]
  rw [Finset.sum_congr rfl fun leftLabel _ => hrow leftLabel,
    Finset.sum_add_distrib,
    ← Finset.sum_add_sum_compl C (fun leftLabel =>
      ∑ b ∈ C, cornerCoef D C leftLabel * cornerCoef D C b
        * tripleBracket (D.atom leftLabel) (D.atom b) probe ^ 2),
    ← Finset.sum_add_sum_compl C (fun leftLabel =>
      ∑ e ∈ Cᶜ, cornerCoef D C leftLabel * cornerCoef D C e
        * tripleBracket (D.atom leftLabel) (D.atom e) probe ^ 2)] at htotal
  have hinIn : (∑ a ∈ C, ∑ b ∈ C, cornerCoef D C a * cornerCoef D C b
        * tripleBracket (D.atom a) (D.atom b) probe ^ 2)
      = ∑ a ∈ C, ∑ b ∈ C, (1 - D.weight a) * (1 - D.weight b)
        * tripleBracket (D.atom a) (D.atom b) probe ^ 2 :=
    Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => by
      rw [cornerCoef, cornerCoef, if_pos ha, if_pos hb]
  have hinOut : (∑ a ∈ C, ∑ e ∈ Cᶜ, cornerCoef D C a * cornerCoef D C e
        * tripleBracket (D.atom a) (D.atom e) probe ^ 2)
      = -∑ a ∈ C, ∑ e ∈ Cᶜ, (1 - D.weight a) * D.weight e
        * tripleBracket (D.atom a) (D.atom e) probe ^ 2 := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [cornerCoef, cornerCoef, if_pos ha, if_neg (Finset.mem_compl.mp he)]
    ring
  have houtIn : (∑ d ∈ Cᶜ, ∑ b ∈ C, cornerCoef D C d * cornerCoef D C b
        * tripleBracket (D.atom d) (D.atom b) probe ^ 2)
      = -∑ a ∈ C, ∑ d ∈ Cᶜ, (1 - D.weight a) * D.weight d
        * tripleBracket (D.atom a) (D.atom d) probe ^ 2 := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [cornerCoef, cornerCoef, if_pos ha, if_neg (Finset.mem_compl.mp hd),
      tripleBracket_sq_swap]
    ring
  have houtOut : (∑ d ∈ Cᶜ, ∑ e ∈ Cᶜ, cornerCoef D C d * cornerCoef D C e
        * tripleBracket (D.atom d) (D.atom e) probe ^ 2)
      = ∑ d ∈ Cᶜ, ∑ e ∈ Cᶜ, D.weight d * D.weight e
        * tripleBracket (D.atom d) (D.atom e) probe ^ 2 :=
    Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun e he => by
      rw [cornerCoef, cornerCoef, if_neg (Finset.mem_compl.mp hd),
        if_neg (Finset.mem_compl.mp he)]
      ring
  rw [hinIn, hinOut, houtIn, houtOut] at htotal
  linarith

/-- **THE NULL-PLANE WEDGE BALANCE.**  On the null plane of a corank-one gap,
the correction in `Gtz.wedgeBalance_of_unitNull` vanishes exactly. -/
theorem wedgeBalance_of_unitNull_of_perp
    (D : WeightedDesign m 3) (C : Finset (Fin m)) {unitNormal : Fin 3 → ℝ}
    (hnull : (subsetSum D C - 1) *ᵥ unitNormal = 0)
    (hunit : unitNormal ⬝ᵥ unitNormal = 1) (probe : Fin 3 → ℝ)
    (hperp : probe ⬝ᵥ unitNormal = 0) :
    (∑ a ∈ C, ∑ b ∈ C, (1 - D.weight a) * (1 - D.weight b)
        * tripleBracket (D.atom a) (D.atom b) probe ^ 2)
      + (∑ d ∈ Cᶜ, ∑ e ∈ Cᶜ, D.weight d * D.weight e
          * tripleBracket (D.atom d) (D.atom e) probe ^ 2)
      = 2 * ∑ a ∈ C, ∑ d ∈ Cᶜ, (1 - D.weight a) * D.weight d
          * tripleBracket (D.atom a) (D.atom d) probe ^ 2 := by
  rw [wedgeBalance_of_unitNull D C hnull hunit probe, hperp]
  ring

/-- **EVERY WEAK DOMINATOR AT A TIE CARRIES A NULL-PLANE WEDGE BALANCE.**
This packages the exact law in the hypothesis language of the disjoint
coexistence residual: the null probe is produced by the tie and normalized,
then every direction in its orthogonal plane satisfies the balance. -/
theorem exists_unitNull_wedgeBalance_of_dominates_of_isTie
    (D : WeightedDesign m 3) (htie : IsTie D) (C : Finset (Fin m))
    (hcard : C.card = 3) (hdom : Dominates D C) :
    ∃ unitNormal : Fin 3 → ℝ,
      unitNormal ⬝ᵥ unitNormal = 1
        ∧ (subsetSum D C - 1) *ᵥ unitNormal = 0
        ∧ ∀ probe : Fin 3 → ℝ, probe ⬝ᵥ unitNormal = 0 →
          (∑ a ∈ C, ∑ b ∈ C, (1 - D.weight a) * (1 - D.weight b)
              * tripleBracket (D.atom a) (D.atom b) probe ^ 2)
            + (∑ d ∈ Cᶜ, ∑ e ∈ Cᶜ, D.weight d * D.weight e
                * tripleBracket (D.atom d) (D.atom e) probe ^ 2)
            = 2 * ∑ a ∈ C, ∑ d ∈ Cᶜ, (1 - D.weight a) * D.weight d
                * tripleBracket (D.atom a) (D.atom d) probe ^ 2 := by
  obtain ⟨normal, hnormalNe, hnull⟩ :=
    exists_nullProbe_of_dominates_of_isTie D htie hcard hdom
  obtain ⟨unitNormal, scale, hunit, hparallel⟩ :=
    exists_unitNormal_parallel_of_ne_zero hnormalNe
  have hunitNull : (subsetSum D C - 1) *ᵥ unitNormal = 0 := by
    rw [hparallel, Matrix.mulVec_smul, hnull, smul_zero]
  exact ⟨unitNormal, hunit, hunitNull,
    fun probe hperp => wedgeBalance_of_unitNull_of_perp
      D C hunitNull hunit probe hperp⟩

end Gtz
