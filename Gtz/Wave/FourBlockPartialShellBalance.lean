/-
# The weighted balance of a four-block with one missing tight removal

Let `B = S_F - I` be a positive four-atom gap.  If three erase-one triples
are tight, their three removed atoms have inverse `B`-reading one.  Let `c`
be the fourth block atom.  The unweighted trace identity then gives

```
  tr(B⁻¹) = q_c,       q_x = g_xᵀ B⁻¹ g_x.
```

Parseval turns this into the exact two-outside balance

```
  sum_{x in Fᶜ} t_x (q_x - 1) = (1-t_c)(q_c-1).
```

If the missing removal has negative gap determinant then `q_c > 1`, so the
right side is strictly positive and some outside atom has `q_x > 1`.  This is
the precise weighted pressure in the unique-circuit/three-fan branch; it is
absent from the false free-geometry exchange statement.
-/
import Gtz.Wave.FourTotalBlockInverseBalance

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

open Matrix Finset

variable {size : ℕ}

/-- One singular erase-one downdate puts that member on the inverse unit
shell.  This is the one-label form of `fourBlock_member_invReading_eq_one`. -/
theorem fourBlock_member_invReading_eq_one_of_eraseGapDet_eq_zero
    (D : WeightedDesign size 3) (F : Finset (Fin size))
    (hunit : IsUnit (subsetSum D F - 1).det)
    {label : Fin size} (hlabel : label ∈ F)
    (hzero : (subsetSum D (F.erase label) - 1).det = 0) :
    D.atom label ⬝ᵥ ((subsetSum D F - 1)⁻¹ *ᵥ D.atom label) = 1 := by
  have hshape := subsetSum_erase_sub_one D F hlabel
  have hzero' :
      ((subsetSum D F - 1) - atomMatrix (D.atom label)).det = 0 := by
    rw [hshape] at hzero
    simpa only [atomMatrix] using hzero
  rw [det_sub_atomMatrix hunit] at hzero'
  have hdetNe : (subsetSum D F - 1).det ≠ 0 := hunit.ne_zero
  rcases mul_eq_zero.mp hzero' with hbad | hreading
  · exact absurd hbad hdetNe
  · linarith

/-- **THE PARTIAL-SHELL INVERSE TRACE.**  Three tight removals of a four-block
make the inverse trace equal the distinguished fourth member's reading. -/
theorem trace_inv_fourBlock_eq_distinguishedReading
    (D : WeightedDesign size 3) (F : Finset (Fin size))
    (hcard : F.card = 4)
    (hunit : IsUnit (subsetSum D F - 1).det)
    {distinguished : Fin size} (hdistinguished : distinguished ∈ F)
    (heraseZero : ∀ label ∈ F, label ≠ distinguished →
      (subsetSum D (F.erase label) - 1).det = 0) :
    Matrix.trace (subsetSum D F - 1)⁻¹
      = D.atom distinguished ⬝ᵥ
          ((subsetSum D F - 1)⁻¹ *ᵥ D.atom distinguished) := by
  let reading : Fin size → ℝ := fun label =>
    D.atom label ⬝ᵥ ((subsetSum D F - 1)⁻¹ *ᵥ D.atom label)
  have hrestCard : (F.erase distinguished).card = 3 := by
    rw [Finset.card_erase_of_mem hdistinguished, hcard]
  have hrest : ∑ label ∈ F.erase distinguished, reading label = 3 := by
    calc
      ∑ label ∈ F.erase distinguished, reading label
          = ∑ _label ∈ F.erase distinguished, (1 : ℝ) := by
              refine Finset.sum_congr rfl fun label hlabel => ?_
              have hmem : label ∈ F := Finset.mem_of_mem_erase hlabel
              have hne : label ≠ distinguished := (Finset.mem_erase.mp hlabel).1
              exact fourBlock_member_invReading_eq_one_of_eraseGapDet_eq_zero
                D F hunit hmem (heraseZero label hmem hne)
      _ = 3 := by simp [hrestCard]
  have hsplit := Finset.sum_erase_add F reading hdistinguished
  have hleft : ∑ label ∈ F, reading label = 3 + reading distinguished := by
    linarith
  have hsum := sum_subset_quadForm_eq_trace D F (subsetSum D F - 1)⁻¹
  change ∑ label ∈ F, reading label
      = Matrix.trace ((subsetSum D F - 1)⁻¹ * subsetSum D F) at hsum
  have hsumShape : subsetSum D F = (subsetSum D F - 1) + 1 := by abel
  have hmul : (subsetSum D F - 1)⁻¹ * subsetSum D F
      = 1 + (subsetSum D F - 1)⁻¹ := by
    calc
      (subsetSum D F - 1)⁻¹ * subsetSum D F
          = (subsetSum D F - 1)⁻¹ * ((subsetSum D F - 1) + 1) := by
              exact congrArg (fun matrix => (subsetSum D F - 1)⁻¹ * matrix)
                hsumShape
      _ = 1 + (subsetSum D F - 1)⁻¹ := by
            rw [Matrix.mul_add, Matrix.nonsing_inv_mul _ hunit, Matrix.mul_one]
  rw [hleft, hmul, Matrix.trace_add, Matrix.trace_one, Fintype.card_fin] at hsum
  change Matrix.trace (subsetSum D F - 1)⁻¹ = reading distinguished
  norm_num at hsum ⊢
  linarith

/-- **THE PARTIAL-SHELL PARSEVAL BALANCE.**  The two outside centered readings
pay exactly the co-weighted excess of the distinguished block member. -/
theorem sum_compl_weight_mul_partialShell_invReading_sub_one
    (D : WeightedDesign size 3) (F : Finset (Fin size))
    (hcard : F.card = 4)
    (hunit : IsUnit (subsetSum D F - 1).det)
    {distinguished : Fin size} (hdistinguished : distinguished ∈ F)
    (heraseZero : ∀ label ∈ F, label ≠ distinguished →
      (subsetSum D (F.erase label) - 1).det = 0) :
    ∑ label ∈ Fᶜ, D.weight label
        * (D.atom label ⬝ᵥ
            ((subsetSum D F - 1)⁻¹ *ᵥ D.atom label) - 1)
      = (1 - D.weight distinguished)
          * (D.atom distinguished ⬝ᵥ
              ((subsetSum D F - 1)⁻¹ *ᵥ D.atom distinguished) - 1) := by
  let reading : Fin size → ℝ := fun label =>
    D.atom label ⬝ᵥ ((subsetSum D F - 1)⁻¹ *ᵥ D.atom label)
  let centered : Fin size → ℝ := fun label =>
    D.weight label * (reading label - 1)
  have htrace := trace_inv_fourBlock_eq_distinguishedReading
    D F hcard hunit hdistinguished heraseZero
  have htotal := sum_weight_mul_quadForm_eq_trace D (subsetSum D F - 1)⁻¹
  change ∑ label, D.weight label * reading label
      = Matrix.trace (subsetSum D F - 1)⁻¹ at htotal
  rw [htrace] at htotal
  have htotalCentered : ∑ label, centered label = reading distinguished - 1 := by
    calc
      ∑ label, centered label
          = (∑ label, D.weight label * reading label)
              - ∑ label, D.weight label := by
                simp only [centered]
                rw [← Finset.sum_sub_distrib]
                exact Finset.sum_congr rfl fun label _ => by ring
      _ = reading distinguished - 1 := by rw [htotal, D.weight_sum_one]
  have hinsideRest : ∑ label ∈ F.erase distinguished, centered label = 0 := by
    apply Finset.sum_eq_zero
    intro label hlabel
    have hmem : label ∈ F := Finset.mem_of_mem_erase hlabel
    have hne : label ≠ distinguished := (Finset.mem_erase.mp hlabel).1
    have hone := fourBlock_member_invReading_eq_one_of_eraseGapDet_eq_zero
      D F hunit hmem (heraseZero label hmem hne)
    change reading label = 1 at hone
    simp only [centered, hone, sub_self, mul_zero]
  have hinsideSplit := Finset.sum_erase_add F centered hdistinguished
  have hinside : ∑ label ∈ F, centered label = centered distinguished := by
    linarith
  have hsplit := Finset.sum_add_sum_compl F centered
  change ∑ label ∈ Fᶜ, centered label
      = (1 - D.weight distinguished) * (reading distinguished - 1)
  rw [hinside, htotalCentered] at hsplit
  dsimp only [centered] at hsplit ⊢
  linarith

/-- A negative missing removal is exactly a distinguished inverse reading
strictly above one. -/
theorem one_lt_distinguished_invReading_of_eraseGapDet_neg
    (D : WeightedDesign size 3) (F : Finset (Fin size))
    (hgap : (subsetSum D F - 1).PosDef)
    {distinguished : Fin size} (hdistinguished : distinguished ∈ F)
    (hnegative : (subsetSum D (F.erase distinguished) - 1).det < 0) :
    1 < D.atom distinguished ⬝ᵥ
      ((subsetSum D F - 1)⁻¹ *ᵥ D.atom distinguished) := by
  have hunit : IsUnit (subsetSum D F - 1).det :=
    isUnit_iff_ne_zero.mpr (ne_of_gt hgap.det_pos)
  have hshape := subsetSum_erase_sub_one D F hdistinguished
  have hnegative' :
      ((subsetSum D F - 1) - atomMatrix (D.atom distinguished)).det < 0 := by
    rw [hshape] at hnegative
    simpa only [atomMatrix] using hnegative
  rw [det_sub_atomMatrix hunit] at hnegative'
  nlinarith [hgap.det_pos]

/-- **THE PARTIAL-SHELL OUTSIDE ESCAPE.**  If the missing removal is negative,
some outside atom is strictly above the four-block inverse shell. -/
theorem exists_compl_invReading_gt_one_of_partialShell
    (D : WeightedDesign 6 3) (F : Finset (Fin 6))
    (hcard : F.card = 4)
    (hgap : (subsetSum D F - 1).PosDef)
    {distinguished : Fin 6} (hdistinguished : distinguished ∈ F)
    (heraseZero : ∀ label ∈ F, label ≠ distinguished →
      (subsetSum D (F.erase label) - 1).det = 0)
    (hnegative : (subsetSum D (F.erase distinguished) - 1).det < 0) :
    ∃ outside ∈ Fᶜ, 1 < D.atom outside ⬝ᵥ
      ((subsetSum D F - 1)⁻¹ *ᵥ D.atom outside) := by
  have hunit : IsUnit (subsetSum D F - 1).det :=
    isUnit_iff_ne_zero.mpr (ne_of_gt hgap.det_pos)
  have hbalance := sum_compl_weight_mul_partialShell_invReading_sub_one
    D F hcard hunit hdistinguished heraseZero
  have hdistinguishedHeavy := one_lt_distinguished_invReading_of_eraseGapDet_neg
    D F hgap hdistinguished hnegative
  have hweightLt : D.weight distinguished < 1 :=
    weight_lt_one D (by norm_num) distinguished
  have hsumPos : 0 < ∑ label ∈ Fᶜ, D.weight label
      * (D.atom label ⬝ᵥ
          ((subsetSum D F - 1)⁻¹ *ᵥ D.atom label) - 1) := by
    rw [hbalance]
    positivity
  by_contra hnone
  push Not at hnone
  have hsumNonpos : ∑ label ∈ Fᶜ, D.weight label
      * (D.atom label ⬝ᵥ
          ((subsetSum D F - 1)⁻¹ *ᵥ D.atom label) - 1) ≤ 0 := by
    apply Finset.sum_nonpos
    intro label hlabel
    exact mul_nonpos_of_nonneg_of_nonpos (D.weight_pos label).le
      (sub_nonpos.mpr (hnone label hlabel))
  linarith

end Gtz
