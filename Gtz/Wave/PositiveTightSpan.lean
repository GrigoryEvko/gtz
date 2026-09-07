import Gtz.Wave.MultiplierSupportFloor

/-!
# The positive tight vectors span at a count-six crux

`PositiveSpanSixThree` is a theorem: at a count-six crux, for the kernel's own tight
selection, the tight vectors `a_T = Vᵀ y_T` of the blocks with a positive multiplier span `ℝ³`.

## The proof

Suppose a nonzero `normal` is orthogonal to every positive `a_T`.  Then every positive dyad
`a_T a_Tᵀ` is a symmetric form that kills `normal`, and such forms make a three-dimensional
space: with `normal_j ≠ 0`, a symmetric `S` with `S normal = 0` is determined by the
`2×2` block off the coordinate `j` (`eq_zero_of_symm_of_mulVec_eq_zero_of_block`).  Four
positive dyads are therefore linearly dependent, and a nontrivial dependency `Σ_T g_T a_T a_Tᵀ = 0`
gives `Σ_T g_T (P y_T)_c² = 0` at every atom `c`, a nonzero vector in the LEFT kernel of the share
matrix `R[T, c] = (P y_T)_c² / w_c`.  The landed `shareFlat_eq_zero_of_card_eq_six` says the RIGHT
kernel of the square `R` is trivial, so `R` is a unit and its left kernel is trivial too.  Hence
at most three multipliers are positive (`card_filter_pos_le_three_of_perp`).

The support floor (`SixThreeCrux.four_le_card_filter_pos_multiplier`) says at least four are.
The two bounds meet, so no such normal exists: `positiveSpanSixThree`.

## The rung

`isSixThreeActiveCountExcluded_six_of_leakKernel` records the consequence: the count-six rung
rests on `LeakKernelSixThree` alone, a Prop strictly weaker than the positive-form parent.
-/

namespace Gtz

open Matrix

/-- A symmetric `3×3` matrix that kills a vector with a nonzero coordinate `j` and vanishes on
the block off `j` is zero. -/
theorem eq_zero_of_symm_of_mulVec_eq_zero_of_block {S : Matrix (Fin 3) (Fin 3) ℝ}
    (hsymm : Sᵀ = S) {normal : Fin 3 → ℝ} (hkill : S *ᵥ normal = 0) {j : Fin 3}
    (hnj : normal j ≠ 0) (hblock : ∀ k l : Fin 3, k ≠ j → l ≠ j → S k l = 0) : S = 0 := by
  have hentry : ∀ k l : Fin 3, S k l = S l k := fun k l => by
    have h := congrFun (congrFun hsymm l) k
    rw [Matrix.transpose_apply] at h
    exact h
  have hrow : ∀ m : Fin 3, ∑ i, S m i * normal i = 0 := fun m => by
    have h := congrFun hkill m
    simpa [Matrix.mulVec, dotProduct] using h
  have hoff : ∀ m : Fin 3, m ≠ j → S m j = 0 := by
    intro m hm
    have h := hrow m
    rw [Finset.sum_eq_single j] at h
    · exact (mul_eq_zero.mp h).resolve_right hnj
    · intro i _ hi
      rw [hblock m i hm hi, zero_mul]
    · intro h'
      exact absurd (Finset.mem_univ j) h'
  have hjj : S j j = 0 := by
    have h := hrow j
    rw [Finset.sum_eq_single j] at h
    · exact (mul_eq_zero.mp h).resolve_right hnj
    · intro i _ hi
      rw [hentry j i, hoff i hi, zero_mul]
    · intro h'
      exact absurd (Finset.mem_univ j) h'
  ext m i
  rw [Matrix.zero_apply]
  by_cases hm : m = j
  · by_cases hi : i = j
    · rw [hm, hi, hjj]
    · rw [hm, hentry j i, hoff i hi]
  · by_cases hi : i = j
    · rw [hi, hoff m hm]
    · exact hblock m i hm hi

/-- The dyad of a vector acts on a vector through the inner product. -/
theorem vecMulVec_self_mulVec (vector probe : Fin 3 → ℝ) :
    vecMulVec vector vector *ᵥ probe = (vector ⬝ᵥ probe) • vector := by
  ext i
  simp only [Matrix.mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **A NORMAL TO THE POSITIVE TIGHT VECTORS LEAVES AT MOST THREE POSITIVE MULTIPLIERS** at a
count-six crux: the positive dyads live in the three-dimensional space of symmetric forms that
kill the normal, and the nonsingular share matrix keeps all six tight dyads independent. -/
theorem SixThreeCrux.card_filter_pos_le_three_of_perp (crux : SixThreeCrux)
    (hsix : (chartArgmaxFamily (chartPointOfDesign crux.design)).card = 6)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)} {multiplier : Finset (Fin 6) → ℝ}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hannihilator : ∀ direction : Fin 6 → ℝ, (∑ atomIndex : Fin 6, direction atomIndex = 0) →
      (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        ∑ atomIndex : Fin 6, direction atomIndex * tightDir triple atomIndex ^ 2 = 0) →
      direction = 0)
    (hnonneg : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      0 ≤ multiplier triple)
    (hmulSum : ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      multiplier triple = 1)
    {normal : Fin 3 → ℝ} (hnormal : normal ≠ 0)
    (hperp : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      0 < multiplier triple →
        normal ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple) = 0) :
    ((chartArgmaxFamily (chartPointOfDesign crux.design)).filter
      fun triple => 0 < multiplier triple).card ≤ 3 := by
  classical
  by_contra hlt
  push Not at hlt
  obtain ⟨quadSet, hsub, hcard4⟩ := Finset.exists_subset_card_eq (show 4 ≤ _ from hlt)
  have hsubFam : quadSet ⊆ chartArgmaxFamily (chartPointOfDesign crux.design) :=
    hsub.trans (Finset.filter_subset _ _)
  have hquadPos : ∀ triple ∈ quadSet, 0 < multiplier triple :=
    fun triple hmem => (Finset.mem_filter.mp (hsub hmem)).2
  -- the coordinate where the normal does not vanish, and the two other coordinates
  obtain ⟨j, hnj⟩ : ∃ j : Fin 3, normal j ≠ 0 := by
    by_contra hnone
    push Not at hnone
    exact hnormal (funext hnone)
  obtain ⟨k, l, hkj, hlj, hkl⟩ : ∃ k l : Fin 3, k ≠ j ∧ l ≠ j ∧ k ≠ l := by
    fin_cases j
    · exact ⟨1, 2, by decide, by decide, by decide⟩
    · exact ⟨0, 2, by decide, by decide, by decide⟩
    · exact ⟨0, 1, by decide, by decide, by decide⟩
  have hother : ∀ i : Fin 3, i ≠ j → i = k ∨ i = l := by
    intro i hi
    have hij : (i : ℕ) ≠ j := fun h => hi (Fin.ext h)
    have hkj' : (k : ℕ) ≠ j := fun h => hkj (Fin.ext h)
    have hlj' : (l : ℕ) ≠ j := fun h => hlj (Fin.ext h)
    have hkl' : (k : ℕ) ≠ l := fun h => hkl (Fin.ext h)
    have hi3 := i.isLt
    have hj3 := j.isLt
    have hk3 := k.isLt
    have hl3 := l.isLt
    by_cases hik : (i : ℕ) = k
    · exact Or.inl (Fin.ext hik)
    · exact Or.inr (Fin.ext (by omega))
  -- the dyads, the coordinate map, and the dependency among four positive dyads
  obtain ⟨dyad, hdyad⟩ : ∃ dyad : Finset (Fin 6) → Matrix (Fin 3) (Fin 3) ℝ,
      ∀ triple, dyad triple
        = vecMulVec ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple)
          ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨coord, hcoord0, hcoord1, hcoord2⟩ :
      ∃ coord : Matrix (Fin 3) (Fin 3) ℝ → (Fin 3 → ℝ),
        (∀ S, coord S 0 = S k k) ∧ (∀ S, coord S 1 = S k l) ∧ (∀ S, coord S 2 = S l l) :=
    ⟨fun S => ![S k k, S k l, S l l], fun S => by simp, fun S => by simp, fun S => by simp⟩
  have hdep : ∃ coeff : ↥quadSet → ℝ,
      (∑ triple : ↥quadSet, coeff triple • coord (dyad triple)) = 0
        ∧ ∃ triple : ↥quadSet, coeff triple ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have hli : LinearIndependent ℝ (fun triple : ↥quadSet => coord (dyad triple)) :=
      Fintype.linearIndependent_iff.mpr fun coeff hsum triple => hnone coeff hsum triple
    have hle := hli.fintype_card_le_finrank
    rw [Module.finrank_fin_fun, Fintype.card_coe] at hle
    omega
  obtain ⟨coeff, hcoeffSum, base, hbase⟩ := hdep
  obtain ⟨ext, hext, hextZero⟩ : ∃ ext : Finset (Fin 6) → ℝ,
      (∀ triple : ↥quadSet, ext triple = coeff triple)
        ∧ (∀ triple, triple ∉ quadSet → ext triple = 0) :=
    ⟨fun triple => if h : triple ∈ quadSet then coeff ⟨triple, h⟩ else 0,
      fun triple => by simp [triple.2], fun triple hnot => by simp [hnot]⟩
  -- the combined dyad vanishes
  obtain ⟨combined, hcombined⟩ : ∃ combined : Matrix (Fin 3) (Fin 3) ℝ,
      combined = ∑ triple ∈ quadSet, ext triple • dyad triple := ⟨_, rfl⟩
  have hcombinedSort : combined = ∑ triple : ↥quadSet, coeff triple • dyad triple := by
    rw [hcombined, ← Finset.sum_coe_sort quadSet]
    exact Finset.sum_congr rfl fun triple _ => by rw [hext triple]
  have hentryZero : ∀ r : Fin 3,
      ∑ triple : ↥quadSet, coeff triple * coord (dyad triple) r = 0 := by
    intro r
    have h := congrFun hcoeffSum r
    simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] using h
  have hkk : combined k k = 0 := by
    have h := hentryZero 0
    simp only [hcoord0] at h
    rw [hcombinedSort, Matrix.sum_apply]
    simpa only [Matrix.smul_apply, smul_eq_mul] using h
  have hkl'' : combined k l = 0 := by
    have h := hentryZero 1
    simp only [hcoord1] at h
    rw [hcombinedSort, Matrix.sum_apply]
    simpa only [Matrix.smul_apply, smul_eq_mul] using h
  have hll : combined l l = 0 := by
    have h := hentryZero 2
    simp only [hcoord2] at h
    rw [hcombinedSort, Matrix.sum_apply]
    simpa only [Matrix.smul_apply, smul_eq_mul] using h
  have hsymm : combinedᵀ = combined := by
    rw [hcombined, Matrix.transpose_sum]
    refine Finset.sum_congr rfl fun triple _ => ?_
    rw [Matrix.transpose_smul, hdyad triple, Matrix.transpose_vecMulVec]
  have hkill : combined *ᵥ normal = 0 := by
    rw [hcombined, Matrix.sum_mulVec]
    refine Finset.sum_eq_zero fun triple hmem => ?_
    rw [Matrix.smul_mulVec, hdyad triple, vecMulVec_self_mulVec, dotProduct_comm,
      hperp triple (hsubFam hmem) (hquadPos triple hmem), zero_smul, smul_zero]
  have hblock : ∀ k' l' : Fin 3, k' ≠ j → l' ≠ j → combined k' l' = 0 := by
    intro k' l' hk' hl'
    have hentry : ∀ a b : Fin 3, combined a b = combined b a := fun a b => by
      have h := congrFun (congrFun hsymm b) a
      rw [Matrix.transpose_apply] at h
      exact h
    rcases hother k' hk' with rfl | rfl <;> rcases hother l' hl' with rfl | rfl
    · exact hkk
    · exact hkl''
    · rw [hentry]; exact hkl''
    · exact hll
  have hzero : combined = 0 :=
    eq_zero_of_symm_of_mulVec_eq_zero_of_block hsymm hkill hnj hblock
  -- the share sum vanishes at every atom
  have hshareZero : ∀ atomIndex : Fin 6,
      ∑ triple ∈ quadSet, ext triple
        * ((chartPointOfDesign crux.design).chart *ᵥ tightDir triple) atomIndex ^ 2 = 0 := by
    intro atomIndex
    have hrow : ∀ triple, ((chartPointOfDesign crux.design).chart *ᵥ tightDir triple) atomIndex
        = scaledAtomRows crux.design atomIndex
          ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple) := fun triple => by
      rw [show (chartPointOfDesign crux.design).chart
          = scaledAtomRows crux.design * (scaledAtomRows crux.design)ᵀ from rfl,
        ← Matrix.mulVec_mulVec]
      rfl
    have hquad : scaledAtomRows crux.design atomIndex
          ⬝ᵥ (combined *ᵥ scaledAtomRows crux.design atomIndex)
        = ∑ triple ∈ quadSet, ext triple
          * ((chartPointOfDesign crux.design).chart *ᵥ tightDir triple) atomIndex ^ 2 := by
      rw [hcombined, Matrix.sum_mulVec, dotProduct_sum]
      refine Finset.sum_congr rfl fun triple _ => ?_
      rw [Matrix.smul_mulVec, hdyad triple, vecMulVec_self_mulVec, dotProduct_smul,
        dotProduct_smul, hrow triple, smul_eq_mul, smul_eq_mul,
        dotProduct_comm ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple)
          (scaledAtomRows crux.design atomIndex)]
      ring
    rw [← hquad, hzero, Matrix.zero_mulVec, dotProduct_zero]
  -- the share matrix on an enumeration of the six active triples
  have hcardFam : Fintype.card ↥(chartArgmaxFamily (chartPointOfDesign crux.design)) = 6 := by
    rw [Fintype.card_coe]
    exact hsix
  obtain ⟨enum, henum⟩ : ∃ enum : ↥(chartArgmaxFamily (chartPointOfDesign crux.design)) ≃ Fin 6,
      True := ⟨Fintype.equivFinOfCardEq hcardFam, trivial⟩
  obtain ⟨share, hshare⟩ : ∃ share : Matrix (Fin 6) (Fin 6) ℝ,
      share = Matrix.of fun rowIndex atomIndex =>
        ((chartPointOfDesign crux.design).chart *ᵥ tightDir (enum.symm rowIndex).1) atomIndex ^ 2
          / (crux.design.weight atomIndex + chartObjective (chartPointOfDesign crux.design)) :=
    ⟨_, rfl⟩
  have hrightKernel : ∀ dt : Fin 6 → ℝ, share *ᵥ dt = 0 → dt = 0 := by
    intro dt hdt
    refine crux.shareFlat_eq_zero_of_card_eq_six hsix htight hassembly hannihilator hnonneg
      hmulSum dt ?_
    intro triple hmem
    have hi : ∑ atomIndex, share (enum ⟨triple, hmem⟩) atomIndex * dt atomIndex = 0 :=
      congrFun hdt (enum ⟨triple, hmem⟩)
    simp only [hshare, Matrix.of_apply, Equiv.symm_apply_apply] at hi
    rw [← hi]
    exact Finset.sum_congr rfl fun atomIndex _ => by ring
  have hunit : IsUnit share :=
    Matrix.mulVec_injective_iff_isUnit.mp fun x y hxy =>
      sub_eq_zero.mp (hrightKernel (x - y) (by rw [Matrix.mulVec_sub, hxy, sub_self]))
  have hleftInj : Function.Injective share.vecMul := Matrix.vecMul_injective_iff_isUnit.mpr hunit
  have hleft : (fun rowIndex => ext (enum.symm rowIndex).1) ᵥ* share = 0 := by
    funext atomIndex
    show ∑ rowIndex, ext (enum.symm rowIndex).1 * share rowIndex atomIndex = 0
    simp only [hshare, Matrix.of_apply]
    have hre : ∑ rowIndex : Fin 6, ext (enum.symm rowIndex).1
          * (((chartPointOfDesign crux.design).chart *ᵥ tightDir (enum.symm rowIndex).1)
              atomIndex ^ 2
            / (crux.design.weight atomIndex + chartObjective (chartPointOfDesign crux.design)))
        = ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design), ext triple
          * (((chartPointOfDesign crux.design).chart *ᵥ tightDir triple) atomIndex ^ 2
            / (crux.design.weight atomIndex + chartObjective (chartPointOfDesign crux.design))) := by
      rw [← Finset.sum_coe_sort (chartArgmaxFamily (chartPointOfDesign crux.design))]
      exact Equiv.sum_comp enum.symm
        (fun triple : ↥(chartArgmaxFamily (chartPointOfDesign crux.design)) => ext triple.1
          * (((chartPointOfDesign crux.design).chart *ᵥ tightDir triple.1) atomIndex ^ 2
            / (crux.design.weight atomIndex + chartObjective (chartPointOfDesign crux.design))))
    rw [hre, ← Finset.sum_subset hsubFam
      (fun triple _ hnot => by rw [hextZero triple hnot, zero_mul])]
    simp_rw [← mul_div_assoc]
    rw [← Finset.sum_div, hshareZero atomIndex, zero_div]
  have hleftZero := hleftInj (show (fun rowIndex => ext (enum.symm rowIndex).1) ᵥ* share
    = (0 : Fin 6 → ℝ) ᵥ* share by rw [hleft, Matrix.zero_vecMul])
  have hbaseMem : base.1 ∈ chartArgmaxFamily (chartPointOfDesign crux.design) := hsubFam base.2
  have hbaseZero := congrFun hleftZero (enum ⟨base.1, hbaseMem⟩)
  simp only [Equiv.symm_apply_apply, Pi.zero_apply] at hbaseZero
  rw [hext base] at hbaseZero
  exact hbase hbaseZero

/-- **THE POSITIVE TIGHT VECTORS SPAN.**  `PositiveSpanSixThree` is a theorem: the support floor
gives at least four positive multipliers, a normal to the positive tight vectors leaves at most
three. -/
theorem positiveSpanSixThree : PositiveSpanSixThree := by
  intro crux tightDir multiplier htight hassembly hannihilator hnonneg hmulSum hweightSum
    hcommute hsix normal hperp
  by_contra hne
  have hfour := crux.four_le_card_filter_pos_multiplier htight hassembly hnonneg hweightSum
    hcommute
  have hthree := crux.card_filter_pos_le_three_of_perp hsix htight hassembly hannihilator hnonneg
    hmulSum hne hperp
  omega

/-- **THE COUNT-SIX RUNG RESTS ON THE LEAK-KERNEL LAW ALONE.** -/
theorem isSixThreeActiveCountExcluded_six_of_leakKernel (hleak : LeakKernelSixThree) :
    IsSixThreeActiveCountExcluded 6 :=
  isSixThreeActiveCountExcluded_six_of_leakKernel_of_positiveSpan hleak positiveSpanSixThree

/-- **NO NONCONSTANT FLAT DIAGONAL DIRECTION AT A COUNT-SIX CRUX.**  For the kernel's own
selection, a diagonal direction whose skew is flat at every active triple is constant: the leak
matrix of a count-six crux has kernel exactly the constants. -/
theorem SixThreeCrux.diagDir_const_of_flat_of_card_eq_six (crux : SixThreeCrux)
    (hsix : (chartArgmaxFamily (chartPointOfDesign crux.design)).card = 6)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)} {multiplier : Finset (Fin 6) → ℝ}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hannihilator : ∀ direction : Fin 6 → ℝ, (∑ atomIndex : Fin 6, direction atomIndex = 0) →
      (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        ∑ atomIndex : Fin 6, direction atomIndex * tightDir triple atomIndex ^ 2 = 0) →
      direction = 0)
    (hnonneg : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      0 ≤ multiplier triple)
    (hmulSum : ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      multiplier triple = 1)
    (hweightSum : ∑ atomIndex : Fin 6, (chartPointOfDesign crux.design).weight atomIndex = 1)
    (hcommute : (chartPointOfDesign crux.design).chart
        * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir
      = chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir * (chartPointOfDesign crux.design).chart)
    {diagDir : Fin 6 → ℝ}
    (hflat : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      chartFlatFunctional (chartPointOfDesign crux.design).chart
        (diagonalInducedSkew (chartPointOfDesign crux.design).chart diagDir) 0
        (tightDir triple) = 0) :
    ∀ c d : Fin 6, diagDir c = diagDir d := by
  by_contra hne
  push Not at hne
  obtain ⟨c, d, hcd⟩ := hne
  exact crux.false_of_leakKernel_of_span_of_card_eq_six hsix htight hassembly hannihilator hnonneg
    hmulSum hcommute
    (positiveSpanSixThree crux tightDir multiplier htight hassembly hannihilator hnonneg hmulSum
      hweightSum hcommute hsix)
    hflat ⟨c, d, hcd⟩

end Gtz
