/-
# Share-flat directions at a crux force coplanar tight vectors

`Gtz/Wave/ShareFlatExclusion.lean` shows that at a crux with six active triples every share-flat
direction `dt` has zero motion at every active triple: `P((dt/w) ⊙ P y_T) = 0`. In the frame the
motion is `V (K_dt a_T)` with the stress matrix `K_dt = sum_c (dt_c t_c / w_c) g_c g_c^T =
V^T diag(dt/w) V` and the tight vector `a_T = V^T y_T`, so `K_dt` annihilates every tight vector.
A crux is stress-free (`SixThreeCrux.isStressFreeDesign`), so `K_dt ≠ 0` when `dt ≠ 0`, and any
nonzero column of the symmetric `K_dt` is a common normal of the six tight vectors.

So at a crux with six active triples, a nonzero share-flat direction forces the six tight
vectors into a plane, and if the tight vectors span, the share matrix is nonsingular.

Measured (`scratchpad/fakecrux/qcoord_rkernel.jl`): at the 19 count-six classes the tight vectors
span at every class, the share matrix is singular at 15, and at 13 of those the kernel direction
has zero motion at every triple and the six atom dyads have rank five, so those classes lie on a
common conic and are not stress-free; the theorem here says no crux sits there.
-/
import Gtz.Wave.ShareFlatExclusion
import Gtz.Wave.PlanarChartBridge

namespace Gtz

open Matrix Filter Topology

/-! ## The stress matrix of a weight direction -/

/-- The stress `λ_c = dt_c t_c / w_c` of a weight direction. -/
noncomputable def shareStress (design : WeightedDesign 6 3) (v : ℝ) (dt : Fin 6 → ℝ)
    (atomIndex : Fin 6) : ℝ :=
  dt atomIndex * design.weight atomIndex / (design.weight atomIndex + v)

/-- The stress matrix `K_dt = Σ_c λ_c g_c g_cᵀ`. -/
noncomputable def shareStressMatrix (design : WeightedDesign 6 3) (v : ℝ) (dt : Fin 6 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  ∑ atomIndex, shareStress design v dt atomIndex • atomMatrix (design.atom atomIndex)

/-- **The stress matrix in the frame**: `K_dt = Vᵀ diag(dt/w) V`. -/
theorem shareStressMatrix_eq (design : WeightedDesign 6 3) (v : ℝ) (dt : Fin 6 → ℝ)
    (hw : ∀ atomIndex, design.weight atomIndex + v ≠ 0) :
    shareStressMatrix design v dt
      = (scaledAtomRows design)ᵀ
        * (Matrix.diagonal (fun atomIndex => dt atomIndex / (design.weight atomIndex + v))
          * scaledAtomRows design) := by
  ext row col
  rw [Matrix.mul_apply]
  simp only [shareStressMatrix, shareStress, atomMatrix, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.diagonal_mul,
    scaledAtomRows, Matrix.of_apply]
  refine Finset.sum_congr rfl fun atomIndex _ => ?_
  have hwc := hw atomIndex
  have htpos := design.weight_pos atomIndex
  set root := Real.sqrt (design.weight atomIndex) with hroot
  have hsqrt : root * root = design.weight atomIndex := Real.mul_self_sqrt htpos.le
  rw [← hsqrt] at hwc ⊢
  field_simp
  try ring

theorem shareStressMatrix_transpose (design : WeightedDesign 6 3) (v : ℝ) (dt : Fin 6 → ℝ) :
    (shareStressMatrix design v dt)ᵀ = shareStressMatrix design v dt := by
  ext row col
  simp only [shareStressMatrix, Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply,
    atomMatrix, Matrix.vecMulVec_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun atomIndex _ => by ring

/-- **The bridge**: the frame image of the design motion is the chart motion,
`V (K_dt (Vᵀ y)) = P ((dt/w) ⊙ P y)`. -/
theorem scaledAtomRows_mulVec_shareStressMatrix (design : WeightedDesign 6 3) (v : ℝ)
    (dt : Fin 6 → ℝ) (hw : ∀ atomIndex, design.weight atomIndex + v ≠ 0) (y : Fin 6 → ℝ) :
    scaledAtomRows design *ᵥ (shareStressMatrix design v dt *ᵥ ((scaledAtomRows design)ᵀ *ᵥ y))
      = (chartPointOfDesign design).chart *ᵥ (fun atomIndex =>
          dt atomIndex / (design.weight atomIndex + v)
            * ((chartPointOfDesign design).chart *ᵥ y) atomIndex) := by
  rw [shareStressMatrix_eq design v dt hw]
  have hchart : (chartPointOfDesign design).chart = scaledAtomRows design * (scaledAtomRows design)ᵀ :=
    rfl
  have hdiag : ∀ z : Fin 6 → ℝ,
      (fun atomIndex => dt atomIndex / (design.weight atomIndex + v) * z atomIndex)
        = Matrix.diagonal (fun atomIndex => dt atomIndex / (design.weight atomIndex + v)) *ᵥ z := by
    intro z
    funext atomIndex
    exact (Matrix.mulVec_diagonal (fun atomIndex => dt atomIndex / (design.weight atomIndex + v))
      z atomIndex).symm
  rw [hchart, hdiag]
  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- A crux has a nonzero stress matrix at every nonzero direction: stress-freeness. -/
theorem SixThreeCrux.shareStressMatrix_ne_zero (crux : SixThreeCrux) (dt : Fin 6 → ℝ)
    (hdt : dt ≠ 0)
    (hw : ∀ atomIndex,
      crux.design.weight atomIndex + chartObjective (chartPointOfDesign crux.design) ≠ 0) :
    shareStressMatrix crux.design (chartObjective (chartPointOfDesign crux.design)) dt ≠ 0 := by
  intro hzero
  have hstress := crux.isStressFreeDesign
    (shareStress crux.design (chartObjective (chartPointOfDesign crux.design)) dt) hzero
  apply hdt
  funext atomIndex
  have hentry := congrFun hstress atomIndex
  simp only [shareStress, Pi.zero_apply] at hentry
  rw [div_eq_zero_iff] at hentry
  rcases hentry with hprod | hbad
  · exact (mul_eq_zero.mp hprod).resolve_right (crux.design.weight_pos atomIndex).ne'
  · exact absurd hbad (hw atomIndex)

/-! ## Coplanar tight vectors -/

/-- **A nonzero share-flat direction at a crux with six active triples forces the tight vectors
into a plane.**  The normal is any nonzero column of the stress matrix. -/
theorem SixThreeCrux.exists_normal_of_shareFlat_of_card_eq_six (crux : SixThreeCrux)
    {multiplier : Finset (Fin 6) → ℝ} {selection : Finset (Fin 6) → Fin 6 → ℝ}
    (hdata : IsChartStationaryData 3 (chartPointOfDesign crux.design).chart
      (chartPointOfDesign crux.design).weight (chartObjective (chartPointOfDesign crux.design))
      (chartArgmaxFamily (chartPointOfDesign crux.design)) (id : Finset (Fin 6) → Finset (Fin 6))
      multiplier selection)
    (hsix : (chartArgmaxFamily (chartPointOfDesign crux.design)).card = 6)
    (dt : Fin 6 → ℝ) (hdt : dt ≠ 0)
    (hshare : ∀ selected ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      ∑ atomIndex, dt atomIndex
        * ((chartPointOfDesign crux.design).chart *ᵥ selection selected) atomIndex ^ 2
        / (crux.design.weight atomIndex + chartObjective (chartPointOfDesign crux.design)) = 0) :
    ∃ normal : Fin 3 → ℝ, normal ≠ 0 ∧
      ∀ selected ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        normal ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ selection selected) = 0 := by
  set design := crux.design with hdesign
  set v := chartObjective (chartPointOfDesign design) with hv
  have hfloor : ∀ atomIndex, 0 < design.weight atomIndex + v := fun atomIndex =>
    crux.weight_add_value_pos hdata atomIndex
  have hw : ∀ atomIndex, design.weight atomIndex + v ≠ 0 := fun atomIndex => (hfloor atomIndex).ne'
  obtain ⟨_, hmotion⟩ :=
    crux.shareFlat_sum_eq_zero_and_motion_eq_zero_of_card_eq_six hdata hsix dt hshare
  set K := shareStressMatrix design v dt with hK
  have hKsymm : Kᵀ = K := shareStressMatrix_transpose design v dt
  have hKne : K ≠ 0 := crux.shareStressMatrix_ne_zero dt hdt hw
  -- the stress matrix annihilates every tight vector
  have hkill : ∀ selected ∈ chartArgmaxFamily (chartPointOfDesign design),
      K *ᵥ ((scaledAtomRows design)ᵀ *ᵥ selection selected) = 0 := by
    intro selected hactive
    have hframe := scaledAtomRows_mulVec_shareStressMatrix design v dt hw (selection selected)
    rw [hmotion selected hactive] at hframe
    have hparseval := transpose_mul_scaledAtomRows design
    have := congrArg (fun z => (scaledAtomRows design)ᵀ *ᵥ z) hframe
    simpa [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hparseval] using this
  -- a nonzero column is a common normal
  obtain ⟨row, col, hentry⟩ : ∃ row col, K row col ≠ 0 := by
    by_contra hall
    simp only [not_exists, ne_eq, not_not] at hall
    exact hKne (Matrix.ext fun row col => hall row col)
  refine ⟨fun index => K index col, ?_, ?_⟩
  · intro hzero
    exact hentry (congrFun hzero row)
  · intro selected hactive
    have hcomponent := congrFun (hkill selected hactive) col
    rw [Pi.zero_apply] at hcomponent
    rw [← hcomponent]
    simp only [dotProduct, Matrix.mulVec]
    refine Finset.sum_congr rfl fun index _ => ?_
    have hsym : K col index = K index col := by
      rw [← hKsymm, Matrix.transpose_apply, hKsymm]
    rw [hsym]

/-- **Spanning tight vectors give a nonsingular share matrix.**  At a crux with six active triples
whose tight vectors span, every share-flat direction vanishes. -/
theorem SixThreeCrux.shareFlat_eq_zero_of_card_eq_six_of_span (crux : SixThreeCrux)
    {multiplier : Finset (Fin 6) → ℝ} {selection : Finset (Fin 6) → Fin 6 → ℝ}
    (hdata : IsChartStationaryData 3 (chartPointOfDesign crux.design).chart
      (chartPointOfDesign crux.design).weight (chartObjective (chartPointOfDesign crux.design))
      (chartArgmaxFamily (chartPointOfDesign crux.design)) (id : Finset (Fin 6) → Finset (Fin 6))
      multiplier selection)
    (hsix : (chartArgmaxFamily (chartPointOfDesign crux.design)).card = 6)
    (hspan : ∀ normal : Fin 3 → ℝ,
      (∀ selected ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        normal ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ selection selected) = 0) → normal = 0)
    (dt : Fin 6 → ℝ)
    (hshare : ∀ selected ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      ∑ atomIndex, dt atomIndex
        * ((chartPointOfDesign crux.design).chart *ᵥ selection selected) atomIndex ^ 2
        / (crux.design.weight atomIndex + chartObjective (chartPointOfDesign crux.design)) = 0) :
    dt = 0 := by
  by_contra hdt
  obtain ⟨normal, hnormal, hperp⟩ :=
    crux.exists_normal_of_shareFlat_of_card_eq_six hdata hsix dt hdt hshare
  exact hnormal (hspan normal hperp)

end Gtz
