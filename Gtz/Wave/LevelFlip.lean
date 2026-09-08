import Gtz.Wave.PositiveTightSpan
import Gtz.Wave.ChartBlockCeiling
import Gtz.Wave.FlatWeightExclusion
import Gtz.Reduction.ChartPointFactorisation
import Gtz.Reduction.AllHeavyMinimiser

/-!
# The sharp flip at the level of a crux

The kernel's sharp duality (`Gtz.naimarkSharpDesign`, `Gtz.chartGapOfDesign_sharpDual_eq_negConjInv`)
lives at level zero: `M = P - diag t` with the weights of a design.  A crux sits at a negative level
`v`, and its natural gap is the LEVEL gap `M = P - diag w` with `w = t + v`.  This module builds the
flip at the level:

    N = diag √(w (1 - w)),   M_E = -N M⁻¹ N,   P_E = M_E + diag w.

`M` is invertible at every chart point with `0 < w < 1`, and `P_E` is a symmetric idempotent of
trace three, so `(P_E, t)` is a chart point.  The level gap has the split structure: `M` is
positive on the range of `P` and negative on its kernel, both of dimension three.  A dimension
count (a four-dimensional subspace on which `M` is semidefinite meets a three-dimensional
subspace of the opposite sign) turns the split into the block dictionary

    M ⪰ 0 on the coordinates of T   ⟹   M⁻¹ ⪯ 0 on the coordinates of Tᶜ,

with its strict and negative variants.  So a triple is at or below the level at `P_E` exactly when
its complement is at or below the level at `P`, tight triples map to tight complements, the flip
point has the same objective `v`, and its argmax family is the family of complements.  The flip
point carries a design (`Gtz.chartPointHasDesign`), that design is a global minimiser with the same
negative value, and the derived fields of `Gtz.SixThreeCrux` follow as in the kernel's own
constructor.  So **the flip of a crux is a crux with the complementary family**.

Every landed crux law now has a dual twin, obtained by reading it at the flipped crux.  The
census fact that every count-six stationary datum with nonnegative multipliers is a fixed point
of this flip (ledger 7z-c) can be stated only in this language.
-/

namespace Gtz

open Matrix

/-! ## 1. The split lemma -/

/-- Two subspaces of `ℝ⁶` of dimensions four and three share a nonzero vector. -/
theorem exists_ne_zero_mem_inf_of_finrank_four_three (F K : Submodule ℝ (Fin 6 → ℝ))
    (hF : Module.finrank ℝ F = 4) (hK : Module.finrank ℝ K = 3) :
    ∃ z ∈ F ⊓ K, z ≠ 0 := by
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq F K
  have hle : Module.finrank ℝ ↥(F ⊔ K) ≤ 6 := by
    have := Submodule.finrank_le (F ⊔ K)
    rwa [Module.finrank_fin_fun] at this
  have hpos : 0 < Module.finrank ℝ ↥(F ⊓ K) := by omega
  have hne : F ⊓ K ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hpos
    exact lt_irrefl _ hpos
  exact Submodule.exists_mem_ne_zero_of_ne_bot hne

/-- Adjoining a vector outside a three-dimensional subspace gives dimension four. -/
theorem finrank_sup_span_singleton_eq_four {E : Submodule ℝ (Fin 6 → ℝ)}
    (hE : Module.finrank ℝ E = 3) {u : Fin 6 → ℝ} (hu : u ≠ 0) (hnot : u ∉ E) :
    Module.finrank ℝ ↥(E ⊔ Submodule.span ℝ {u}) = 4 := by
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq E (Submodule.span ℝ {u})
  have hspan : Module.finrank ℝ ↥(Submodule.span ℝ {u}) = 1 := finrank_span_singleton hu
  have hinf : E ⊓ Submodule.span ℝ {u} = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨hxE, hxS⟩ := Submodule.mem_inf.mp hx
    obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp hxS
    by_cases hα : α = 0
    · rw [hα, zero_smul]
    · exact absurd (by
        have := E.smul_mem α⁻¹ hxE
        rwa [smul_smul, inv_mul_cancel₀ hα, one_smul] at this) hnot
  rw [hinf, finrank_bot, hE, hspan] at hsum
  omega

/-- The symmetric form of a symmetric matrix. -/
theorem dotProduct_mulVec_symm_six {Q : Matrix (Fin 6) (Fin 6) ℝ} (hsymm : Qᵀ = Q)
    (x y : Fin 6 → ℝ) : x ⬝ᵥ (Q *ᵥ y) = y ⬝ᵥ (Q *ᵥ x) := by
  rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm, dotProduct_comm]

/-- **THE SPLIT LEMMA.**  A symmetric invertible form that is negative on a three-dimensional
subspace `K` and nonnegative on a three-dimensional subspace `E` has a nonpositive inverse form
on the orthogonal complement of `E`. -/
theorem dotProduct_inv_mulVec_nonpos_of_perp {Q : Matrix (Fin 6) (Fin 6) ℝ} (hsymm : Qᵀ = Q)
    (hunit : IsUnit Q) {K : Submodule ℝ (Fin 6 → ℝ)} (hK : Module.finrank ℝ K = 3)
    (hneg : ∀ z ∈ K, z ≠ 0 → z ⬝ᵥ (Q *ᵥ z) < 0)
    {E : Submodule ℝ (Fin 6 → ℝ)} (hE : Module.finrank ℝ E = 3)
    (hnonneg : ∀ e ∈ E, 0 ≤ e ⬝ᵥ (Q *ᵥ e))
    {y : Fin 6 → ℝ} (hperp : ∀ e ∈ E, e ⬝ᵥ y = 0) :
    y ⬝ᵥ (Q⁻¹ *ᵥ y) ≤ 0 := by
  have hdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hunit
  set u := Q⁻¹ *ᵥ y with hu
  have hQu : Q *ᵥ u = y := by
    rw [hu, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Q hdet, Matrix.one_mulVec]
  have hform : y ⬝ᵥ (Q⁻¹ *ᵥ y) = u ⬝ᵥ (Q *ᵥ u) := by
    rw [← hu, ← hQu, dotProduct_comm]
  rw [hform]
  by_contra hpos
  push Not at hpos
  have hperpQ : ∀ e ∈ E, e ⬝ᵥ (Q *ᵥ u) = 0 := fun e he => by rw [hQu]; exact hperp e he
  have hnot : u ∉ E := fun hmem => by
    have := hperpQ u hmem
    linarith
  have hune : u ≠ 0 := fun h => by
    rw [h, Matrix.mulVec_zero, dotProduct_zero] at hpos
    exact lt_irrefl _ hpos
  set F := E ⊔ Submodule.span ℝ {u} with hF
  have hF4 : Module.finrank ℝ F = 4 := finrank_sup_span_singleton_eq_four hE hune hnot
  have hFnonneg : ∀ z ∈ F, 0 ≤ z ⬝ᵥ (Q *ᵥ z) := by
    intro z hz
    obtain ⟨e, he, s, hs, rfl⟩ := Submodule.mem_sup.mp hz
    obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp hs
    have hcross : u ⬝ᵥ (Q *ᵥ e) = 0 := by
      rw [dotProduct_mulVec_symm_six hsymm]
      exact hperpQ e he
    have hcross' : e ⬝ᵥ (Q *ᵥ u) = 0 := hperpQ e he
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, hcross, hcross', smul_eq_mul, mul_zero, add_zero, zero_add]
    have h1 := hnonneg e he
    nlinarith [mul_self_nonneg α, hpos.le]
  obtain ⟨z, hz, hzne⟩ := exists_ne_zero_mem_inf_of_finrank_four_three F K hF4 hK
  obtain ⟨hzF, hzK⟩ := Submodule.mem_inf.mp hz
  have := hFnonneg z hzF
  have := hneg z hzK hzne
  linarith

/-- **THE STRICT SPLIT LEMMA.**  Positive on `E` gives a negative inverse form on the orthogonal
complement of `E`, away from zero. -/
theorem dotProduct_inv_mulVec_neg_of_perp {Q : Matrix (Fin 6) (Fin 6) ℝ} (hsymm : Qᵀ = Q)
    (hunit : IsUnit Q) {K : Submodule ℝ (Fin 6 → ℝ)} (hK : Module.finrank ℝ K = 3)
    (hneg : ∀ z ∈ K, z ≠ 0 → z ⬝ᵥ (Q *ᵥ z) < 0)
    {E : Submodule ℝ (Fin 6 → ℝ)} (hE : Module.finrank ℝ E = 3)
    (hpos : ∀ e ∈ E, e ≠ 0 → 0 < e ⬝ᵥ (Q *ᵥ e))
    {y : Fin 6 → ℝ} (hy : y ≠ 0) (hperp : ∀ e ∈ E, e ⬝ᵥ y = 0) :
    y ⬝ᵥ (Q⁻¹ *ᵥ y) < 0 := by
  have hdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hunit
  set u := Q⁻¹ *ᵥ y with hu
  have hQu : Q *ᵥ u = y := by
    rw [hu, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Q hdet, Matrix.one_mulVec]
  have hform : y ⬝ᵥ (Q⁻¹ *ᵥ y) = u ⬝ᵥ (Q *ᵥ u) := by
    rw [← hu, ← hQu, dotProduct_comm]
  rw [hform]
  by_contra hge
  push Not at hge
  have hperpQ : ∀ e ∈ E, e ⬝ᵥ (Q *ᵥ u) = 0 := fun e he => by rw [hQu]; exact hperp e he
  have hune : u ≠ 0 := fun h => by
    rw [h, Matrix.mulVec_zero] at hQu
    exact hy hQu.symm
  have hnot : u ∉ E := fun hmem => by
    have h0 := hperpQ u hmem
    have := hpos u hmem hune
    linarith
  set F := E ⊔ Submodule.span ℝ {u} with hF
  have hF4 : Module.finrank ℝ F = 4 := finrank_sup_span_singleton_eq_four hE hune hnot
  have hFnonneg : ∀ z ∈ F, 0 ≤ z ⬝ᵥ (Q *ᵥ z) := by
    intro z hz
    obtain ⟨e, he, s, hs, rfl⟩ := Submodule.mem_sup.mp hz
    obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp hs
    have hcross : u ⬝ᵥ (Q *ᵥ e) = 0 := by
      rw [dotProduct_mulVec_symm_six hsymm]
      exact hperpQ e he
    have hcross' : e ⬝ᵥ (Q *ᵥ u) = 0 := hperpQ e he
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, hcross, hcross', smul_eq_mul, mul_zero, add_zero, zero_add]
    have h1 : 0 ≤ e ⬝ᵥ (Q *ᵥ e) := by
      by_cases he0 : e = 0
      · rw [he0, Matrix.mulVec_zero, dotProduct_zero]
      · exact (hpos e he he0).le
    nlinarith [mul_self_nonneg α, hge]
  obtain ⟨z, hz, hzne⟩ := exists_ne_zero_mem_inf_of_finrank_four_three F K hF4 hK
  obtain ⟨hzF, hzK⟩ := Submodule.mem_inf.mp hz
  have := hFnonneg z hzF
  have := hneg z hzK hzne
  linarith

/-- The inverse of the negative is the negative of the inverse. -/
theorem inv_neg_eq_neg_inv {Q : Matrix (Fin 6) (Fin 6) ℝ} (hunit : IsUnit Q) :
    (-Q)⁻¹ = -Q⁻¹ := by
  have hdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hunit
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_nonsing_inv Q hdet]

/-- The mirrored split lemma: nonpositive on `E`, positive on `R`, nonnegative inverse form. -/
theorem dotProduct_inv_mulVec_nonneg_of_perp {Q : Matrix (Fin 6) (Fin 6) ℝ} (hsymm : Qᵀ = Q)
    (hunit : IsUnit Q) {R : Submodule ℝ (Fin 6 → ℝ)} (hR : Module.finrank ℝ R = 3)
    (hpos : ∀ z ∈ R, z ≠ 0 → 0 < z ⬝ᵥ (Q *ᵥ z))
    {E : Submodule ℝ (Fin 6 → ℝ)} (hE : Module.finrank ℝ E = 3)
    (hnonpos : ∀ e ∈ E, e ⬝ᵥ (Q *ᵥ e) ≤ 0)
    {y : Fin 6 → ℝ} (hperp : ∀ e ∈ E, e ⬝ᵥ y = 0) :
    0 ≤ y ⬝ᵥ (Q⁻¹ *ᵥ y) := by
  have hunit' : IsUnit (-Q) := hunit.neg
  have h := dotProduct_inv_mulVec_nonpos_of_perp (Q := -Q) (by rw [Matrix.transpose_neg, hsymm])
    hunit' hR (fun z hz hne => by
      rw [Matrix.neg_mulVec, dotProduct_neg]
      linarith [hpos z hz hne]) hE
    (fun e he => by
      rw [Matrix.neg_mulVec, dotProduct_neg]
      linarith [hnonpos e he]) hperp
  rw [inv_neg_eq_neg_inv hunit, Matrix.neg_mulVec, dotProduct_neg] at h
  linarith

/-- The mirrored strict split lemma: negative on `E`, positive on `R`, positive inverse form. -/
theorem dotProduct_inv_mulVec_pos_of_perp {Q : Matrix (Fin 6) (Fin 6) ℝ} (hsymm : Qᵀ = Q)
    (hunit : IsUnit Q) {R : Submodule ℝ (Fin 6 → ℝ)} (hR : Module.finrank ℝ R = 3)
    (hpos : ∀ z ∈ R, z ≠ 0 → 0 < z ⬝ᵥ (Q *ᵥ z))
    {E : Submodule ℝ (Fin 6 → ℝ)} (hE : Module.finrank ℝ E = 3)
    (hneg : ∀ e ∈ E, e ≠ 0 → e ⬝ᵥ (Q *ᵥ e) < 0)
    {y : Fin 6 → ℝ} (hy : y ≠ 0) (hperp : ∀ e ∈ E, e ⬝ᵥ y = 0) :
    0 < y ⬝ᵥ (Q⁻¹ *ᵥ y) := by
  have h := dotProduct_inv_mulVec_neg_of_perp (Q := -Q) (by rw [Matrix.transpose_neg, hsymm])
    hunit.neg hR (fun z hz hne => by
      rw [Matrix.neg_mulVec, dotProduct_neg]
      linarith [hpos z hz hne]) hE
    (fun e he hne => by
      rw [Matrix.neg_mulVec, dotProduct_neg]
      linarith [hneg e he hne]) hy hperp
  rw [inv_neg_eq_neg_inv hunit, Matrix.neg_mulVec, dotProduct_neg] at h
  linarith

/-! ## 2. The level gap and the flip -/

variable (crux : SixThreeCrux)

/-- The level weights `w_c = t_c + v`. -/
noncomputable def levelWeight (atomIndex : Fin 6) : ℝ :=
  (chartPointOfDesign crux.design).weight atomIndex
    + chartObjective (chartPointOfDesign crux.design)

/-- The level gap `M = P - diag w`. -/
noncomputable def levelGap : Matrix (Fin 6) (Fin 6) ℝ :=
  (chartPointOfDesign crux.design).chart - Matrix.diagonal (levelWeight crux)

/-- The level weights are positive: the strict floor. -/
theorem levelWeight_pos (atomIndex : Fin 6) : 0 < levelWeight crux atomIndex := by
  obtain ⟨tightDir, _, htight, _, _, _, _, _, _⟩ := crux.exists_tightSelection_assembly_annihilator
  exact crux.weight_add_value_pos_of_tightDir htight atomIndex

/-- The level weights sum to `1 + 6 v`, below one. -/
theorem sum_levelWeight_lt_one : ∑ atomIndex, levelWeight crux atomIndex < 1 := by
  simp only [levelWeight]
  rw [Finset.sum_add_distrib, (chartPointOfDesign crux.design).weight_sum_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  have := crux.hasNegativeChartValue
  linarith

/-- Every level weight is below one. -/
theorem levelWeight_lt_one (atomIndex : Fin 6) : levelWeight crux atomIndex < 1 := by
  have hle : levelWeight crux atomIndex ≤ ∑ index, levelWeight crux index :=
    Finset.single_le_sum (fun index _ => (levelWeight_pos crux index).le) (Finset.mem_univ _)
  linarith [sum_levelWeight_lt_one crux]

theorem levelGap_transpose : (levelGap crux)ᵀ = levelGap crux := by
  rw [levelGap, Matrix.transpose_sub, (chartPointOfDesign crux.design).isSymmetric,
    Matrix.diagonal_transpose]

/-- The chart form of a vector is the square norm of its image. -/
theorem dotProduct_chart_mulVec_eq (x : Fin 6 → ℝ) :
    x ⬝ᵥ ((chartPointOfDesign crux.design).chart *ᵥ x)
      = ((chartPointOfDesign crux.design).chart *ᵥ x)
        ⬝ᵥ ((chartPointOfDesign crux.design).chart *ᵥ x) := by
  symm
  calc ((chartPointOfDesign crux.design).chart *ᵥ x) ⬝ᵥ ((chartPointOfDesign crux.design).chart *ᵥ x)
      = (((chartPointOfDesign crux.design).chart *ᵥ x) ᵥ* (chartPointOfDesign crux.design).chart)
          ⬝ᵥ x := dotProduct_mulVec _ _ _
    _ = ((chartPointOfDesign crux.design).chart *ᵥ ((chartPointOfDesign crux.design).chart *ᵥ x))
          ⬝ᵥ x := by
        rw [← Matrix.mulVec_transpose, (chartPointOfDesign crux.design).isSymmetric]
    _ = ((chartPointOfDesign crux.design).chart *ᵥ x) ⬝ᵥ x := by
        rw [Matrix.mulVec_mulVec, (chartPointOfDesign crux.design).isIdempotent]
    _ = x ⬝ᵥ ((chartPointOfDesign crux.design).chart *ᵥ x) := dotProduct_comm _ _

/-- **THE LEVEL GAP IS INVERTIBLE**: `P x = D_w x` forces `Σ w_c (1 - w_c) x_c² = 0`. -/
theorem levelGap_mulVec_eq_zero_imp (x : Fin 6 → ℝ) (hx : levelGap crux *ᵥ x = 0) : x = 0 := by
  have hPx : (chartPointOfDesign crux.design).chart *ᵥ x
      = Matrix.diagonal (levelWeight crux) *ᵥ x := by
    rw [levelGap, Matrix.sub_mulVec] at hx
    exact sub_eq_zero.mp hx
  have hform := dotProduct_chart_mulVec_eq crux x
  rw [hPx] at hform
  simp only [Matrix.mulVec_diagonal, dotProduct] at hform
  have hsum : ∑ c, levelWeight crux c * (1 - levelWeight crux c) * x c ^ 2 = 0 := by
    have : ∑ c, x c * (levelWeight crux c * x c)
        - ∑ c, levelWeight crux c * x c * (levelWeight crux c * x c) = 0 := by
      rw [hform, sub_self]
    rw [← Finset.sum_sub_distrib] at this
    rw [← this]
    exact Finset.sum_congr rfl fun c _ => by ring
  have hterms := (Finset.sum_eq_zero_iff_of_nonneg fun c _ =>
    mul_nonneg (mul_nonneg (levelWeight_pos crux c).le (sub_pos.mpr (levelWeight_lt_one crux c)).le)
      (sq_nonneg _)).mp hsum
  ext c
  have hc := hterms c (Finset.mem_univ c)
  have hw : levelWeight crux c * (1 - levelWeight crux c) ≠ 0 :=
    (mul_pos (levelWeight_pos crux c) (sub_pos.mpr (levelWeight_lt_one crux c))).ne'
  rcases mul_eq_zero.mp hc with h | h
  · exact absurd h hw
  · exact pow_eq_zero_iff two_ne_zero |>.mp h

theorem levelGap_isUnit : IsUnit (levelGap crux) :=
  (Matrix.mulVec_injective_iff_isUnit (A := levelGap crux)).mp fun x y hxy => by
    have := levelGap_mulVec_eq_zero_imp crux (x - y) (by rw [Matrix.mulVec_sub, hxy, sub_self])
    exact sub_eq_zero.mp this

theorem levelGap_det_isUnit : IsUnit (levelGap crux).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (levelGap_isUnit crux)

/-- The scaling `N = diag √(w (1 - w))`. -/
noncomputable def levelScaling : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.diagonal fun c => Real.sqrt (levelWeight crux c * (1 - levelWeight crux c))

theorem levelScaling_apply_pos (c : Fin 6) :
    0 < Real.sqrt (levelWeight crux c * (1 - levelWeight crux c)) :=
  Real.sqrt_pos.mpr (mul_pos (levelWeight_pos crux c) (sub_pos.mpr (levelWeight_lt_one crux c)))

theorem levelScaling_transpose : (levelScaling crux)ᵀ = levelScaling crux :=
  Matrix.diagonal_transpose _

/-- `N² = D_w - D_w²`. -/
theorem levelScaling_mul_self : levelScaling crux * levelScaling crux
    = Matrix.diagonal (levelWeight crux)
      - Matrix.diagonal (levelWeight crux) * Matrix.diagonal (levelWeight crux) := by
  rw [levelScaling, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_sub]
  congr 1
  ext c
  rw [Real.mul_self_sqrt
    (mul_pos (levelWeight_pos crux c) (sub_pos.mpr (levelWeight_lt_one crux c))).le]
  ring

/-- The flipped gap `M_E = -N M⁻¹ N`. -/
noncomputable def levelFlipGap : Matrix (Fin 6) (Fin 6) ℝ :=
  -(levelScaling crux * (levelGap crux)⁻¹ * levelScaling crux)

/-- The flipped chart `P_E = M_E + diag w`. -/
noncomputable def levelFlipChart : Matrix (Fin 6) (Fin 6) ℝ :=
  levelFlipGap crux + Matrix.diagonal (levelWeight crux)

theorem levelGap_inv_transpose : ((levelGap crux)⁻¹)ᵀ = (levelGap crux)⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, levelGap_transpose]

theorem levelFlipGap_transpose : (levelFlipGap crux)ᵀ = levelFlipGap crux := by
  rw [levelFlipGap, Matrix.transpose_neg, Matrix.transpose_mul, Matrix.transpose_mul,
    levelGap_inv_transpose, levelScaling_transpose, Matrix.mul_assoc]

theorem levelFlipChart_transpose : (levelFlipChart crux)ᵀ = levelFlipChart crux := by
  rw [levelFlipChart, Matrix.transpose_add, levelFlipGap_transpose, Matrix.diagonal_transpose]

/-- **THE KEY IDENTITY**: `M⁻¹ N² M⁻¹ - M⁻¹ D_w - D_w M⁻¹ + M⁻¹ = 1`, from `M² = N² - D_w M -
M D_w + M`, which is `P² = P`. -/
theorem levelGap_inv_identity :
    (levelGap crux)⁻¹ * (levelScaling crux * levelScaling crux) * (levelGap crux)⁻¹
        - (levelGap crux)⁻¹ * Matrix.diagonal (levelWeight crux)
        - Matrix.diagonal (levelWeight crux) * (levelGap crux)⁻¹
        + (levelGap crux)⁻¹
      = 1 := by
  set M := levelGap crux with hM
  set Mi := (levelGap crux)⁻¹ with hMi
  set D := Matrix.diagonal (levelWeight crux) with hD
  set P := (chartPointOfDesign crux.design).chart with hP
  have hMi1 : M * Mi = 1 := Matrix.mul_nonsing_inv _ (levelGap_det_isUnit crux)
  have hMi2 : Mi * M = 1 := Matrix.nonsing_inv_mul _ (levelGap_det_isUnit crux)
  have hN2 := levelScaling_mul_self crux
  rw [← hD] at hN2
  have hMdef : M = P - D := rfl
  have hPP : P * P = P := (chartPointOfDesign crux.design).isIdempotent
  -- the product `M X M` equals `M M`
  have hMXM : M * (Mi * (levelScaling crux * levelScaling crux) * Mi - Mi * D - D * Mi + Mi) * M
      = M * M := by
    have hexpand : M * (Mi * (levelScaling crux * levelScaling crux) * Mi - Mi * D - D * Mi + Mi)
        * M
        = (M * Mi) * (levelScaling crux * levelScaling crux) * (Mi * M) - (M * Mi) * D * M
          - M * D * (Mi * M) + (M * Mi) * M := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    rw [hexpand, hMi1, hMi2, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, hN2,
      hMdef]
    simp only [Matrix.mul_sub, Matrix.sub_mul, hPP, Matrix.mul_one]
    abel
  -- cancel `M` on both sides
  have hcancel : ∀ X : Matrix (Fin 6) (Fin 6) ℝ, M * X * M = M * M → X = 1 := by
    intro X hX
    have h1 : Mi * (M * X * M) * Mi = Mi * (M * M) * Mi := by rw [hX]
    have hl : Mi * (M * X * M) * Mi = X := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, hMi1, Matrix.mul_one, ← Matrix.mul_assoc, hMi2,
        Matrix.one_mul]
    have hr : Mi * (M * M) * Mi = 1 := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc M M Mi, hMi1, Matrix.mul_one, hMi2]
    rw [hl, hr] at h1
    exact h1
  exact hcancel _ hMXM

/-- **THE FLIPPED CHART IS IDEMPOTENT.** -/
theorem levelFlipChart_mul_self : levelFlipChart crux * levelFlipChart crux = levelFlipChart crux := by
  set N := levelScaling crux with hN
  set Mi := (levelGap crux)⁻¹ with hMi
  set D := Matrix.diagonal (levelWeight crux) with hD
  have hkey := levelGap_inv_identity crux
  rw [← hMi, ← hD, ← hN] at hkey
  have hN2 := levelScaling_mul_self crux
  rw [← hD, ← hN] at hN2
  have hND : N * D = D * N := by
    rw [hN, hD, levelScaling, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    ext c
    ring
  -- `Mi N N Mi = 1 + Mi D + D Mi - Mi`
  have hcenter : Mi * (N * N) * Mi = 1 + Mi * D + D * Mi - Mi := by
    have := hkey
    calc Mi * (N * N) * Mi
        = (Mi * (N * N) * Mi - Mi * D - D * Mi + Mi) + Mi * D + D * Mi - Mi := by abel
      _ = 1 + Mi * D + D * Mi - Mi := by rw [this]
  show (-(N * Mi * N) + D) * (-(N * Mi * N) + D) = -(N * Mi * N) + D
  have hexpand : (-(N * Mi * N) + D) * (-(N * Mi * N) + D)
      = N * (Mi * (N * N) * Mi) * N - N * Mi * N * D - D * (N * Mi * N) + D * D := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.mul_assoc]
    abel
  rw [hexpand, hcenter]
  have h1 : N * (1 + Mi * D + D * Mi - Mi) * N
      = N * N + N * Mi * D * N + N * D * Mi * N - N * Mi * N := by
    simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_one,
      Matrix.mul_assoc]
  rw [h1]
  have h2 : N * Mi * D * N = N * Mi * N * D := by
    rw [Matrix.mul_assoc (N * Mi), ← hND, ← Matrix.mul_assoc]
  have h3 : N * D * Mi * N = D * (N * Mi * N) := by
    rw [hND]
    simp only [Matrix.mul_assoc]
  rw [h2, h3, hN2]
  abel

/-- **THE FLIPPED CHART HAS TRACE THREE.** -/
theorem trace_levelFlipChart : Matrix.trace (levelFlipChart crux) = 3 := by
  set N := levelScaling crux with hN
  set M := levelGap crux with hM
  set Mi := (levelGap crux)⁻¹ with hMi
  set D := Matrix.diagonal (levelWeight crux) with hD
  have hMi1 : M * Mi = 1 := Matrix.mul_nonsing_inv _ (levelGap_det_isUnit crux)
  have hMi2 : Mi * M = 1 := Matrix.nonsing_inv_mul _ (levelGap_det_isUnit crux)
  have hkey := levelGap_inv_identity crux
  rw [← hMi, ← hD, ← hN] at hkey
  -- `Mi N N = M + D - 1 + Mi D M`
  have hright : Mi * (N * N) = M + D - 1 + Mi * D * M := by
    have h : (Mi * (N * N) * Mi - Mi * D - D * Mi + Mi) * M = 1 * M := by rw [hkey]
    have hl : (Mi * (N * N) * Mi - Mi * D - D * Mi + Mi) * M
        = Mi * (N * N) - Mi * D * M - D + 1 := by
      simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_assoc, hMi2, Matrix.mul_one]
    rw [hl, Matrix.one_mul] at h
    calc Mi * (N * N) = (Mi * (N * N) - Mi * D * M - D + 1) + Mi * D * M + D - 1 := by abel
      _ = M + D - 1 + Mi * D * M := by rw [h]; abel
  have htrM : Matrix.trace M = 3 - Matrix.trace D := by
    rw [hM, levelGap, Matrix.trace_sub, (chartPointOfDesign crux.design).hasTraceRank]
    push_cast
    rfl
  have htrMDM : Matrix.trace (Mi * D * M) = Matrix.trace D := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hMi1, Matrix.one_mul]
  have htrNMiN : Matrix.trace (N * Mi * N) = Matrix.trace D - 3 := by
    calc Matrix.trace (N * Mi * N) = Matrix.trace (N * (N * Mi)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (Mi * (N * N)) := by
          rw [← Matrix.mul_assoc]
          exact Matrix.trace_mul_comm _ _
      _ = Matrix.trace D - 3 := by
          rw [hright, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_add, htrM, htrMDM,
            Matrix.trace_one, Fintype.card_fin]
          push_cast
          ring
  show Matrix.trace (-(N * Mi * N) + D) = 3
  rw [Matrix.trace_add, Matrix.trace_neg, htrNMiN]
  ring

/-- **THE FLIP POINT**: the flipped chart with the crux's own weights. -/
noncomputable def levelFlipPoint : ChartPoint 6 3 where
  chart := levelFlipChart crux
  weight := (chartPointOfDesign crux.design).weight
  isSymmetric := levelFlipChart_transpose crux
  isIdempotent := levelFlipChart_mul_self crux
  hasTraceRank := by rw [trace_levelFlipChart]; norm_num
  weight_nonneg := (chartPointOfDesign crux.design).weight_nonneg
  weight_sum_one := (chartPointOfDesign crux.design).weight_sum_one

/-- The gap of the flip point is the flipped gap plus the level. -/
theorem chartPointGap_levelFlipPoint :
    chartPointGap (levelFlipPoint crux)
      = levelFlipGap crux + chartObjective (chartPointOfDesign crux.design) • (1 : Matrix (Fin 6) (Fin 6) ℝ) := by
  show levelFlipChart crux - Matrix.diagonal (chartPointOfDesign crux.design).weight = _
  rw [levelFlipChart, add_sub_assoc]
  congr 1
  ext i j
  simp only [Matrix.sub_apply, Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    levelWeight]
  by_cases h : i = j
  · simp [h]
  · simp [h]

/-- The gap of the crux is the level gap plus the level. -/
theorem chartPointGap_chartPointOfDesign_eq :
    chartPointGap (chartPointOfDesign crux.design)
      = levelGap crux + chartObjective (chartPointOfDesign crux.design) • (1 : Matrix (Fin 6) (Fin 6) ℝ) := by
  show (chartPointOfDesign crux.design).chart - Matrix.diagonal (chartPointOfDesign crux.design).weight = _
  rw [levelGap, sub_add]
  congr 1
  ext i j
  simp only [Matrix.sub_apply, Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    levelWeight]
  by_cases h : i = j
  · simp [h]
  · simp [h]

/-! ## 3. The split structure of the level gap -/

/-- The range of the chart, as a submodule. -/
noncomputable def chartRange : Submodule ℝ (Fin 6 → ℝ) :=
  LinearMap.range (Matrix.toLin' (chartPointOfDesign crux.design).chart)

/-- The kernel of the chart, as a submodule. -/
noncomputable def chartKernel : Submodule ℝ (Fin 6 → ℝ) :=
  LinearMap.ker (Matrix.toLin' (chartPointOfDesign crux.design).chart)

theorem mem_chartRange_iff (x : Fin 6 → ℝ) :
    x ∈ chartRange crux ↔ (chartPointOfDesign crux.design).chart *ᵥ x = x := by
  constructor
  · rintro ⟨z, rfl⟩
    show (chartPointOfDesign crux.design).chart *ᵥ ((chartPointOfDesign crux.design).chart *ᵥ z)
      = (chartPointOfDesign crux.design).chart *ᵥ z
    rw [Matrix.mulVec_mulVec, (chartPointOfDesign crux.design).isIdempotent]
  · intro hx
    exact ⟨x, hx⟩

theorem mem_chartKernel_iff (x : Fin 6 → ℝ) :
    x ∈ chartKernel crux ↔ (chartPointOfDesign crux.design).chart *ᵥ x = 0 := by
  rw [chartKernel, LinearMap.mem_ker, Matrix.toLin'_apply]

/-- The range of the chart is the range of the frame, of dimension three. -/
theorem finrank_chartRange : Module.finrank ℝ (chartRange crux) = 3 := by
  have hV : (scaledAtomRows crux.design)ᵀ * scaledAtomRows crux.design = 1 :=
    transpose_mul_scaledAtomRows crux.design
  have hrange : chartRange crux = LinearMap.range (Matrix.toLin' (scaledAtomRows crux.design)) := by
    apply le_antisymm
    · rintro x ⟨z, rfl⟩
      refine ⟨(scaledAtomRows crux.design)ᵀ *ᵥ z, ?_⟩
      show scaledAtomRows crux.design *ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ z)
        = (chartPointOfDesign crux.design).chart *ᵥ z
      rw [Matrix.mulVec_mulVec]
      rfl
    · rintro x ⟨z, rfl⟩
      refine ⟨scaledAtomRows crux.design *ᵥ z, ?_⟩
      show (chartPointOfDesign crux.design).chart *ᵥ (scaledAtomRows crux.design *ᵥ z)
        = scaledAtomRows crux.design *ᵥ z
      show (scaledAtomRows crux.design * (scaledAtomRows crux.design)ᵀ) *ᵥ (scaledAtomRows crux.design *ᵥ z)
        = _
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hV, Matrix.mul_one]
  rw [hrange, LinearMap.finrank_range_of_inj, Module.finrank_fin_fun]
  intro a b hab
  have h := congrArg (fun y => (scaledAtomRows crux.design)ᵀ *ᵥ y) hab
  simp only [Matrix.toLin'_apply, Matrix.mulVec_mulVec, hV, Matrix.one_mulVec] at h
  exact h

theorem finrank_chartKernel : Module.finrank ℝ (chartKernel crux) = 3 := by
  have h := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' (chartPointOfDesign crux.design).chart)
  rw [Module.finrank_fin_fun] at h
  have hr := finrank_chartRange crux
  rw [chartRange] at hr
  rw [chartKernel]
  omega

/-- The level gap is positive on the range of the chart. -/
theorem dotProduct_levelGap_mulVec_pos_of_mem_range {x : Fin 6 → ℝ} (hx : x ∈ chartRange crux)
    (hne : x ≠ 0) : 0 < x ⬝ᵥ (levelGap crux *ᵥ x) := by
  rw [mem_chartRange_iff] at hx
  rw [levelGap, Matrix.sub_mulVec, dotProduct_sub, hx]
  simp only [Matrix.mulVec_diagonal, dotProduct]
  have hsum : ∑ c, x c * x c - ∑ c, x c * (levelWeight crux c * x c)
      = ∑ c, (1 - levelWeight crux c) * x c ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun c _ => by ring
  rw [hsum]
  obtain ⟨c, hc⟩ : ∃ c, x c ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  refine Finset.sum_pos' (fun c _ => mul_nonneg (sub_pos.mpr (levelWeight_lt_one crux c)).le (sq_nonneg _))
    ⟨c, Finset.mem_univ c, mul_pos (sub_pos.mpr (levelWeight_lt_one crux c)) (sq_pos_iff.mpr hc)⟩

/-- The level gap is negative on the kernel of the chart. -/
theorem dotProduct_levelGap_mulVec_neg_of_mem_kernel {x : Fin 6 → ℝ} (hx : x ∈ chartKernel crux)
    (hne : x ≠ 0) : x ⬝ᵥ (levelGap crux *ᵥ x) < 0 := by
  rw [mem_chartKernel_iff] at hx
  rw [levelGap, Matrix.sub_mulVec, dotProduct_sub, hx, dotProduct_zero]
  simp only [Matrix.mulVec_diagonal, dotProduct]
  obtain ⟨c, hc⟩ : ∃ c, x c ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  have hpos : 0 < ∑ c, x c * (levelWeight crux c * x c) := by
    refine Finset.sum_pos' (fun c _ => ?_) ⟨c, Finset.mem_univ c, ?_⟩
    · rw [mul_left_comm]
      exact mul_nonneg (levelWeight_pos crux c).le (mul_self_nonneg _)
    · rw [mul_left_comm]
      exact mul_pos (levelWeight_pos crux c) (mul_self_pos.mpr hc)
  linarith

/-! ## 4. Coordinate subspaces -/

/-- The vectors supported on a triple, as the range of the selection injection. -/
noncomputable def supportSubmodule {selected : Finset (Fin 6)} (hcard : selected.card = 3) :
    Submodule ℝ (Fin 6 → ℝ) :=
  LinearMap.range (Matrix.toLin' (selectionInjection (selected.orderEmbOfFin hcard)))

theorem mem_supportSubmodule_iff {selected : Finset (Fin 6)} (hcard : selected.card = 3)
    (x : Fin 6 → ℝ) :
    x ∈ supportSubmodule hcard ↔ ∀ c, c ∉ selected → x c = 0 := by
  constructor
  · rintro ⟨z, rfl⟩ c hc
    show (selectionInjection (selected.orderEmbOfFin hcard) *ᵥ z) c = 0
    refine selectionInjection_mulVec_eq_zero_of_notMem _ _ fun selectedIndex heq => hc ?_
    have hrange : selected.orderEmbOfFin hcard selectedIndex
        ∈ Set.range (selected.orderEmbOfFin hcard) := ⟨selectedIndex, rfl⟩
    rw [Finset.range_orderEmbOfFin selected hcard] at hrange
    exact heq ▸ hrange
  · intro hsupport
    refine ⟨fun selectedIndex => x (selected.orderEmbOfFin hcard selectedIndex), ?_⟩
    rw [Matrix.toLin'_apply]
    exact (eq_selectionInjection_mulVec_of_support selected hcard hsupport).symm

theorem finrank_supportSubmodule {selected : Finset (Fin 6)} (hcard : selected.card = 3) :
    Module.finrank ℝ (supportSubmodule hcard) = 3 := by
  rw [supportSubmodule, LinearMap.finrank_range_of_inj, Module.finrank_fin_fun]
  intro a b hab
  ext selectedIndex
  have h := congrFun hab (selected.orderEmbOfFin hcard selectedIndex)
  simp only [Matrix.toLin'_apply] at h
  rwa [selectionInjection_mulVec_apply (selected.orderEmbOfFin hcard).injective,
    selectionInjection_mulVec_apply (selected.orderEmbOfFin hcard).injective] at h

/-- A vector supported on the complement is orthogonal to the support subspace. -/
theorem dotProduct_eq_zero_of_mem_supportSubmodule_of_support {selected : Finset (Fin 6)}
    (hcard : selected.card = 3) {e y : Fin 6 → ℝ} (he : e ∈ supportSubmodule hcard)
    (hy : ∀ c, c ∈ selected → y c = 0) : e ⬝ᵥ y = 0 := by
  rw [mem_supportSubmodule_iff] at he
  simp only [dotProduct]
  refine Finset.sum_eq_zero fun c _ => ?_
  by_cases hc : c ∈ selected
  · rw [hy c hc, mul_zero]
  · rw [he c hc, zero_mul]

/-- The complement of a triple is a triple. -/
theorem card_compl_eq_three {selected : Finset (Fin 6)} (hcard : selected.card = 3) :
    selectedᶜ.card = 3 := by
  rw [Finset.card_compl, Fintype.card_fin, hcard]

/-! ## 5. The block dictionary between the crux and its flip -/

/-- Being at or above the level on a triple, in ambient form, is nonnegativity of the level gap
on the support. -/
theorem chartBlockDominatesAtValue_iff_levelGap_nonneg {selected : Finset (Fin 6)} :
    ChartBlockDominatesAtValue (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight (chartObjective (chartPointOfDesign crux.design))
        selected
      ↔ ∀ probe : Fin 6 → ℝ, (∀ c, c ∉ selected → probe c = 0) →
          0 ≤ probe ⬝ᵥ (levelGap crux *ᵥ probe) := by
  have hgap : chartStationaryGap (chartPointOfDesign crux.design).chart
      (chartPointOfDesign crux.design).weight = chartPointGap (chartPointOfDesign crux.design) := rfl
  constructor
  · intro h probe hsupport
    have := h probe hsupport
    rw [hgap, chartPointGap_chartPointOfDesign_eq, Matrix.add_mulVec, dotProduct_add,
      Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul] at this
    linarith
  · intro h probe hsupport
    have := h probe hsupport
    rw [hgap, chartPointGap_chartPointOfDesign_eq, Matrix.add_mulVec, dotProduct_add,
      Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    linarith

/-- The same dictionary at the flip point. -/
theorem chartBlockDominatesAtValue_levelFlipPoint_iff {selected : Finset (Fin 6)} :
    ChartBlockDominatesAtValue (levelFlipPoint crux).chart (levelFlipPoint crux).weight
        (chartObjective (chartPointOfDesign crux.design)) selected
      ↔ ∀ probe : Fin 6 → ℝ, (∀ c, c ∉ selected → probe c = 0) →
          0 ≤ probe ⬝ᵥ (levelFlipGap crux *ᵥ probe) := by
  have hgap : chartStationaryGap (levelFlipPoint crux).chart (levelFlipPoint crux).weight
      = chartPointGap (levelFlipPoint crux) := rfl
  constructor
  · intro h probe hsupport
    have := h probe hsupport
    rw [hgap, chartPointGap_levelFlipPoint, Matrix.add_mulVec, dotProduct_add,
      Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul] at this
    linarith
  · intro h probe hsupport
    have := h probe hsupport
    rw [hgap, chartPointGap_levelFlipPoint, Matrix.add_mulVec, dotProduct_add,
      Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    linarith

/-- The flipped gap's form is the negative inverse form at the scaled probe. -/
theorem dotProduct_levelFlipGap_mulVec (probe : Fin 6 → ℝ) :
    probe ⬝ᵥ (levelFlipGap crux *ᵥ probe)
      = -((levelScaling crux *ᵥ probe) ⬝ᵥ ((levelGap crux)⁻¹ *ᵥ (levelScaling crux *ᵥ probe))) := by
  rw [levelFlipGap, Matrix.neg_mulVec, dotProduct_neg, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, dotProduct_mulVec, ← Matrix.mulVec_transpose, levelScaling_transpose]

/-- The scaling keeps the support. -/
theorem levelScaling_mulVec_support {selected : Finset (Fin 6)} {probe : Fin 6 → ℝ}
    (hsupport : ∀ c, c ∉ selected → probe c = 0) (c : Fin 6) (hc : c ∉ selected) :
    (levelScaling crux *ᵥ probe) c = 0 := by
  rw [levelScaling, Matrix.mulVec_diagonal, hsupport c hc, mul_zero]

/-- The inverse scaling keeps the support and is injective. -/
noncomputable def levelScalingInv : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.diagonal fun c => (Real.sqrt (levelWeight crux c * (1 - levelWeight crux c)))⁻¹

theorem levelScaling_mul_levelScalingInv_mulVec (probe : Fin 6 → ℝ) :
    levelScaling crux *ᵥ (levelScalingInv crux *ᵥ probe) = probe := by
  rw [Matrix.mulVec_mulVec, levelScaling, levelScalingInv, Matrix.diagonal_mul_diagonal]
  ext c
  rw [Matrix.mulVec_diagonal, mul_inv_cancel₀ (levelScaling_apply_pos crux c).ne', one_mul]

theorem levelScalingInv_mulVec_support {selected : Finset (Fin 6)} {probe : Fin 6 → ℝ}
    (hsupport : ∀ c, c ∉ selected → probe c = 0) (c : Fin 6) (hc : c ∉ selected) :
    (levelScalingInv crux *ᵥ probe) c = 0 := by
  rw [levelScalingInv, Matrix.mulVec_diagonal, hsupport c hc, mul_zero]

theorem levelScalingInv_mulVec_ne_zero {probe : Fin 6 → ℝ} (hne : probe ≠ 0) :
    levelScalingInv crux *ᵥ probe ≠ 0 := by
  intro h
  have := congrArg (fun x => levelScaling crux *ᵥ x) h
  simp only [levelScaling_mul_levelScalingInv_mulVec, Matrix.mulVec_zero] at this
  exact hne this

/-- **A TRIPLE AT OR ABOVE THE LEVEL AT THE CRUX PUTS ITS COMPLEMENT AT OR ABOVE THE LEVEL AT
THE FLIP.** -/
theorem chartBlockDominatesAtValue_levelFlipPoint_compl {selected : Finset (Fin 6)}
    (hcard : selected.card = 3)
    (hdom : ChartBlockDominatesAtValue (chartPointOfDesign crux.design).chart
      (chartPointOfDesign crux.design).weight (chartObjective (chartPointOfDesign crux.design))
      selected) :
    ChartBlockDominatesAtValue (levelFlipPoint crux).chart (levelFlipPoint crux).weight
      (chartObjective (chartPointOfDesign crux.design)) selectedᶜ := by
  rw [chartBlockDominatesAtValue_iff_levelGap_nonneg] at hdom
  rw [chartBlockDominatesAtValue_levelFlipPoint_iff]
  intro probe hsupport
  rw [dotProduct_levelFlipGap_mulVec, neg_nonneg]
  refine dotProduct_inv_mulVec_nonpos_of_perp (levelGap_transpose crux) (levelGap_isUnit crux)
    (finrank_chartKernel crux) (fun z hz hne => dotProduct_levelGap_mulVec_neg_of_mem_kernel crux hz hne)
    (finrank_supportSubmodule hcard)
    (fun e he => hdom e ((mem_supportSubmodule_iff hcard e).mp he)) fun e he => ?_
  refine dotProduct_eq_zero_of_mem_supportSubmodule_of_support hcard he fun c hc => ?_
  exact levelScaling_mulVec_support crux hsupport c (by simpa using hc)

/-- The image of the chart range under the level gap: the inverse gap is positive there. -/
noncomputable def imageRange : Submodule ℝ (Fin 6 → ℝ) :=
  (chartRange crux).map (Matrix.toLin' (levelGap crux))

theorem levelGap_toLin'_injective : Function.Injective (Matrix.toLin' (levelGap crux)) := by
  intro a b hab
  simp only [Matrix.toLin'_apply] at hab
  exact sub_eq_zero.mp (levelGap_mulVec_eq_zero_imp crux (a - b)
    (by rw [Matrix.mulVec_sub, hab, sub_self]))

theorem finrank_imageRange : Module.finrank ℝ (imageRange crux) = 3 := by
  rw [imageRange, ← (Submodule.equivMapOfInjective _ (levelGap_toLin'_injective crux)
    (chartRange crux)).finrank_eq]
  exact finrank_chartRange crux

theorem dotProduct_levelGap_inv_mulVec_pos_of_mem_imageRange {z : Fin 6 → ℝ}
    (hz : z ∈ imageRange crux) (hne : z ≠ 0) : 0 < z ⬝ᵥ ((levelGap crux)⁻¹ *ᵥ z) := by
  rw [imageRange, Submodule.mem_map] at hz
  obtain ⟨r, hr, rfl⟩ := hz
  simp only [Matrix.toLin'_apply]
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (levelGap_det_isUnit crux), Matrix.one_mulVec,
    dotProduct_comm]
  refine dotProduct_levelGap_mulVec_pos_of_mem_range crux hr fun h0 => hne ?_
  simp only [Matrix.toLin'_apply, h0, Matrix.mulVec_zero]

theorem levelGap_inv_isUnit : IsUnit (levelGap crux)⁻¹ :=
  Matrix.isUnit_nonsing_inv_iff.mpr (levelGap_isUnit crux)

/-- **A TRIPLE AT OR ABOVE THE LEVEL AT THE FLIP PUTS ITS COMPLEMENT AT OR ABOVE THE LEVEL AT
THE CRUX.** -/
theorem chartBlockDominatesAtValue_compl_of_levelFlipPoint {selected : Finset (Fin 6)}
    (hcard : selected.card = 3)
    (hdom : ChartBlockDominatesAtValue (levelFlipPoint crux).chart (levelFlipPoint crux).weight
      (chartObjective (chartPointOfDesign crux.design)) selected) :
    ChartBlockDominatesAtValue (chartPointOfDesign crux.design).chart
      (chartPointOfDesign crux.design).weight (chartObjective (chartPointOfDesign crux.design))
      selectedᶜ := by
  rw [chartBlockDominatesAtValue_levelFlipPoint_iff] at hdom
  rw [chartBlockDominatesAtValue_iff_levelGap_nonneg]
  intro probe hsupport
  -- the inverse form is nonpositive on the support of `selected`
  have hinvNonpos : ∀ e ∈ supportSubmodule hcard, e ⬝ᵥ ((levelGap crux)⁻¹ *ᵥ e) ≤ 0 := by
    intro e he
    rw [mem_supportSubmodule_iff] at he
    have h := hdom (levelScalingInv crux *ᵥ e) (levelScalingInv_mulVec_support crux he)
    rw [dotProduct_levelFlipGap_mulVec, levelScaling_mul_levelScalingInv_mulVec, neg_nonneg] at h
    exact h
  -- the mirrored split lemma for `Q = M⁻¹`, positive on the image of the range
  have h := dotProduct_inv_mulVec_nonneg_of_perp (levelGap_inv_transpose crux)
    (levelGap_inv_isUnit crux) (finrank_imageRange crux)
    (fun z hz hne => dotProduct_levelGap_inv_mulVec_pos_of_mem_imageRange crux hz hne)
    (finrank_supportSubmodule hcard) hinvNonpos
    (y := probe) (fun e he => dotProduct_eq_zero_of_mem_supportSubmodule_of_support hcard he
      fun c hc => hsupport c (by simpa using hc))
  rwa [Matrix.nonsing_inv_nonsing_inv _ (levelGap_det_isUnit crux)] at h

/-- **THE BLOCK CEILING TRANSPORTS**: every triple is at or below the level at the flip. -/
theorem chartBlockValue_levelFlipPoint_le {selected : Finset (Fin 6)} (hcard : selected.card = 3) :
    chartBlockValue 3 ((levelFlipPoint crux).chart, (levelFlipPoint crux).weight) selected
      ≤ chartObjective (chartPointOfDesign crux.design) := by
  -- the complement is at or below the level at the crux: an eigenvector of its block
  have hcardc := card_compl_eq_three hcard
  have hle := chartBlockValue_le_chartObjective (chartPointOfDesign crux.design) hcardc
  rw [chartBlockValue_chartConfig _ hcardc] at hle
  obtain ⟨eigenVec, hunit, hEigen⟩ := exists_unit_eigenvector_lambdaMinMat
    ((chartPointGap (chartPointOfDesign crux.design)).submatrix (selectedᶜ.orderEmbOfFin hcardc)
      (selectedᶜ.orderEmbOfFin hcardc))
    (isHermitian_chartPointGap_submatrix (chartPointOfDesign crux.design) selectedᶜ hcardc)
  set rawProbe := selectionInjection (selectedᶜ.orderEmbOfFin hcardc) *ᵥ eigenVec with hraw
  have hrawSupport : ∀ c, c ∉ selectedᶜ → rawProbe c = 0 := by
    intro c hc
    refine selectionInjection_mulVec_eq_zero_of_notMem _ _ fun selectedIndex heq => hc ?_
    have hrange : selectedᶜ.orderEmbOfFin hcardc selectedIndex
        ∈ Set.range (selectedᶜ.orderEmbOfFin hcardc) := ⟨selectedIndex, rfl⟩
    rw [Finset.range_orderEmbOfFin selectedᶜ hcardc] at hrange
    exact heq ▸ hrange
  have hrawUnit : rawProbe ⬝ᵥ rawProbe = 1 := by
    have hdict := dotProduct_selectionInjection_mulVec (1 : Matrix (Fin 6) (Fin 6) ℝ)
      (selectedᶜ.orderEmbOfFin hcardc) eigenVec
    rw [Matrix.submatrix_one _ (selectedᶜ.orderEmbOfFin hcardc).injective, Matrix.one_mulVec,
      Matrix.one_mulVec] at hdict
    rw [hraw, hdict]
    exact hunit
  have hrawNe : rawProbe ≠ 0 := fun h => by
    rw [h, dotProduct_zero] at hrawUnit
    exact zero_ne_one hrawUnit
  -- the level gap form at the raw probe is `λ_min - v ≤ 0`
  have hrawForm : rawProbe ⬝ᵥ (levelGap crux *ᵥ rawProbe) ≤ 0 := by
    have hdict := dotProduct_selectionInjection_mulVec (chartPointGap (chartPointOfDesign crux.design))
      (selectedᶜ.orderEmbOfFin hcardc) eigenVec
    have hval : eigenVec ⬝ᵥ (((chartPointGap (chartPointOfDesign crux.design)).submatrix
        (selectedᶜ.orderEmbOfFin hcardc) (selectedᶜ.orderEmbOfFin hcardc)) *ᵥ eigenVec)
        = lambdaMinMat ((chartPointGap (chartPointOfDesign crux.design)).submatrix
          (selectedᶜ.orderEmbOfFin hcardc) (selectedᶜ.orderEmbOfFin hcardc)) := by
      have : (((chartPointGap (chartPointOfDesign crux.design)).submatrix
          (selectedᶜ.orderEmbOfFin hcardc) (selectedᶜ.orderEmbOfFin hcardc)) *ᵥ eigenVec)
          = lambdaMinMat ((chartPointGap (chartPointOfDesign crux.design)).submatrix
            (selectedᶜ.orderEmbOfFin hcardc) (selectedᶜ.orderEmbOfFin hcardc)) • eigenVec := by
        ext i
        rw [hEigen i, Pi.smul_apply, smul_eq_mul]
      rw [this, dotProduct_smul, hunit, smul_eq_mul, mul_one]
    rw [← hraw, hval] at hdict
    have hgapraw : rawProbe ⬝ᵥ (chartPointGap (chartPointOfDesign crux.design) *ᵥ rawProbe)
        = rawProbe ⬝ᵥ (levelGap crux *ᵥ rawProbe) + chartObjective (chartPointOfDesign crux.design) := by
      rw [chartPointGap_chartPointOfDesign_eq, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec,
        Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, hrawUnit, mul_one]
    linarith [hdict, hgapraw, hle]
  -- the strict split lemma in contrapositive form gives a probe on `selected` with nonpositive
  -- flipped form
  have hexists : ∃ y : Fin 6 → ℝ, y ≠ 0 ∧ (∀ c, c ∉ selected → y c = 0)
      ∧ 0 ≤ y ⬝ᵥ ((levelGap crux)⁻¹ *ᵥ y) := by
    by_contra hnone
    push Not at hnone
    -- then `M⁻¹` is negative on the support of `selected`, so `M` is positive on the complement
    have hinvNeg : ∀ e ∈ supportSubmodule hcard, e ≠ 0 → e ⬝ᵥ ((levelGap crux)⁻¹ *ᵥ e) < 0 := by
      intro e he hne
      exact hnone e hne ((mem_supportSubmodule_iff hcard e).mp he)
    have h := dotProduct_inv_mulVec_pos_of_perp (levelGap_inv_transpose crux)
      (levelGap_inv_isUnit crux) (finrank_imageRange crux)
      (fun z hz hne => dotProduct_levelGap_inv_mulVec_pos_of_mem_imageRange crux hz hne)
      (finrank_supportSubmodule hcard) hinvNeg hrawNe
      (fun e he => dotProduct_eq_zero_of_mem_supportSubmodule_of_support hcard he
        fun c hc => hrawSupport c (by simpa using hc))
    rw [Matrix.nonsing_inv_nonsing_inv _ (levelGap_det_isUnit crux)] at h
    linarith
  obtain ⟨y, hyne, hysupport, hyform⟩ := hexists
  -- the probe at the flip is `N⁻¹ y`
  set probe := levelScalingInv crux *ᵥ y with hprobe
  have hprobeSupport : ∀ c, c ∉ selected → probe c = 0 := levelScalingInv_mulVec_support crux hysupport
  have hprobeNe : probe ≠ 0 := levelScalingInv_mulVec_ne_zero crux hyne
  have hprobeForm : probe ⬝ᵥ (levelFlipGap crux *ᵥ probe) ≤ 0 := by
    rw [dotProduct_levelFlipGap_mulVec, hprobe, levelScaling_mul_levelScalingInv_mulVec, neg_nonpos]
    exact hyform
  -- transport to the block value through the selection injection
  rw [chartBlockValue_chartConfig _ hcard]
  have hspread := eq_selectionInjection_mulVec_of_support selected hcard hprobeSupport
  set direction := fun selectedIndex => probe (selected.orderEmbOfFin hcard selectedIndex) with hdir
  have hdirNe : direction ≠ 0 := by
    intro h
    apply hprobeNe
    rw [hspread, h, Matrix.mulVec_zero]
  have hdirNorm : direction ⬝ᵥ direction = probe ⬝ᵥ probe :=
    dotProduct_self_pick_eq_of_support (selected.orderEmbOfFin hcard)
      (selected.orderEmbOfFin hcard).injective (image_orderEmbOfFin hcard) hprobeSupport
  have hdirForm : direction ⬝ᵥ (((chartPointGap (levelFlipPoint crux)).submatrix
      (selected.orderEmbOfFin hcard) (selected.orderEmbOfFin hcard)) *ᵥ direction)
      = probe ⬝ᵥ (chartPointGap (levelFlipPoint crux) *ᵥ probe) := by
    have hdict := dotProduct_selectionInjection_mulVec (chartPointGap (levelFlipPoint crux))
      (selected.orderEmbOfFin hcard) direction
    rw [← hspread] at hdict
    exact hdict.symm
  have hkey : lambdaMinMat ((chartPointGap (levelFlipPoint crux)).submatrix
      (selected.orderEmbOfFin hcard) (selected.orderEmbOfFin hcard)) * (probe ⬝ᵥ probe)
      ≤ probe ⬝ᵥ (levelFlipGap crux *ᵥ probe)
        + chartObjective (chartPointOfDesign crux.design) * (probe ⬝ᵥ probe) := by
    have hbound := lambdaMinMat_mul_dotProduct_self_le ((chartPointGap (levelFlipPoint crux)).submatrix
      (selected.orderEmbOfFin hcard) (selected.orderEmbOfFin hcard)) direction
    rw [hdirForm, hdirNorm] at hbound
    have hgap : probe ⬝ᵥ (chartPointGap (levelFlipPoint crux) *ᵥ probe)
        = probe ⬝ᵥ (levelFlipGap crux *ᵥ probe)
          + chartObjective (chartPointOfDesign crux.design) * (probe ⬝ᵥ probe) := by
      rw [chartPointGap_levelFlipPoint, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec,
        Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    rw [hgap] at hbound
    exact hbound
  have hpos : 0 < probe ⬝ᵥ probe := by
    have hnn : 0 ≤ probe ⬝ᵥ probe := Finset.sum_nonneg fun c _ => mul_self_nonneg (probe c)
    have hne : probe ⬝ᵥ probe ≠ 0 := fun h => hprobeNe (dotProduct_self_eq_zero.mp h)
    exact lt_of_le_of_ne hnn (Ne.symm hne)
  by_contra hgt
  push Not at hgt
  have hstrict : chartObjective (chartPointOfDesign crux.design) * (probe ⬝ᵥ probe)
      < lambdaMinMat ((chartPointGap (levelFlipPoint crux)).submatrix (selected.orderEmbOfFin hcard)
        (selected.orderEmbOfFin hcard)) * (probe ⬝ᵥ probe) :=
    mul_lt_mul_of_pos_right hgt hpos
  linarith [hkey, hprobeForm, hstrict]

/-! ## 6. The objective and the argmax family of the flip point -/

/-- The reverse dictionary: ambient domination at a value bounds the block value from below. -/
theorem le_chartBlockValue_of_chartBlockDominatesAtValue (point : ChartPoint 6 3)
    {selected : Finset (Fin 6)} (hcard : selected.card = 3) {value : ℝ}
    (hdom : ChartBlockDominatesAtValue point.chart point.weight value selected) :
    value ≤ chartBlockValue 3 ((point.chart, point.weight) : (Fin 6 → Fin 6 → ℝ) × (Fin 6 → ℝ))
      selected := by
  rw [chartBlockValue_chartConfig point hcard, le_lambdaMinMat_iff_forall_dotProduct]
  intro direction
  set probe := selectionInjection (selected.orderEmbOfFin hcard) *ᵥ direction with hprobe
  have hsupport : ∀ c, c ∉ selected → probe c = 0 := by
    intro c hc
    refine selectionInjection_mulVec_eq_zero_of_notMem _ _ fun selectedIndex heq => hc ?_
    have hrange : selected.orderEmbOfFin hcard selectedIndex
        ∈ Set.range (selected.orderEmbOfFin hcard) := ⟨selectedIndex, rfl⟩
    rw [Finset.range_orderEmbOfFin selected hcard] at hrange
    exact heq ▸ hrange
  have h := hdom probe hsupport
  have hnorm : probe ⬝ᵥ probe = direction ⬝ᵥ direction := by
    have hdict := dotProduct_selectionInjection_mulVec (1 : Matrix (Fin 6) (Fin 6) ℝ)
      (selected.orderEmbOfFin hcard) direction
    rw [Matrix.submatrix_one _ (selected.orderEmbOfFin hcard).injective, Matrix.one_mulVec,
      Matrix.one_mulVec] at hdict
    rw [hprobe]
    exact hdict
  have hform : probe ⬝ᵥ (chartStationaryGap point.chart point.weight *ᵥ probe)
      = direction ⬝ᵥ (((chartPointGap point).submatrix (selected.orderEmbOfFin hcard)
          (selected.orderEmbOfFin hcard)) *ᵥ direction) := by
    show probe ⬝ᵥ (chartPointGap point *ᵥ probe) = _
    rw [hprobe]
    exact dotProduct_selectionInjection_mulVec (chartPointGap point) (selected.orderEmbOfFin hcard)
      direction
  rw [hnorm, hform] at h
  exact h

/-- **THE FLIP POINT HAS THE OBJECTIVE OF THE CRUX.** -/
theorem chartObjective_levelFlipPoint :
    chartObjective (levelFlipPoint crux) = chartObjective (chartPointOfDesign crux.design) := by
  refine le_antisymm ?_ ?_
  · exact chartObjective_le_of_forall_chartBlockValue_le (levelFlipPoint crux) _
      fun selected hcard => chartBlockValue_levelFlipPoint_le crux hcard
  · obtain ⟨T, hT⟩ := crux.chartArgmaxFamily_nonempty
    obtain ⟨hcard, hle⟩ := (mem_chartArgmaxFamily_iff (chartPointOfDesign crux.design) T).mp hT
    have hdom := chartBlockDominatesAtValue_of_le_chartBlockValue (chartPointOfDesign crux.design)
      hcard hle
    have hdomE := chartBlockDominatesAtValue_levelFlipPoint_compl crux hcard hdom
    have hcardc := card_compl_eq_three hcard
    calc chartObjective (chartPointOfDesign crux.design)
        ≤ chartBlockValue 3 ((levelFlipPoint crux).chart, (levelFlipPoint crux).weight) Tᶜ :=
          le_chartBlockValue_of_chartBlockDominatesAtValue (levelFlipPoint crux) hcardc hdomE
      _ ≤ chartObjective (levelFlipPoint crux) :=
          chartBlockValue_le_chartObjective (levelFlipPoint crux) hcardc

/-- **THE ARGMAX FAMILY OF THE FLIP POINT IS THE FAMILY OF COMPLEMENTS.** -/
theorem chartArgmaxFamily_levelFlipPoint :
    chartArgmaxFamily (levelFlipPoint crux)
      = (chartArgmaxFamily (chartPointOfDesign crux.design)).image (·ᶜ) := by
  ext U
  rw [Finset.mem_image, mem_chartArgmaxFamily_iff, chartObjective_levelFlipPoint]
  constructor
  · rintro ⟨hcard, hle⟩
    refine ⟨Uᶜ, ?_, compl_compl U⟩
    rw [mem_chartArgmaxFamily_iff]
    have hcardc := card_compl_eq_three hcard
    refine ⟨hcardc, ?_⟩
    have hdom := chartBlockDominatesAtValue_of_le_chartBlockValue (levelFlipPoint crux) hcard hle
    exact le_chartBlockValue_of_chartBlockDominatesAtValue _ hcardc
      (chartBlockDominatesAtValue_compl_of_levelFlipPoint crux hcard hdom)
  · rintro ⟨T, hT, rfl⟩
    obtain ⟨hcard, hle⟩ := (mem_chartArgmaxFamily_iff _ T).mp hT
    have hcardc := card_compl_eq_three hcard
    refine ⟨hcardc, ?_⟩
    have hdom := chartBlockDominatesAtValue_of_le_chartBlockValue (chartPointOfDesign crux.design)
      hcard hle
    exact le_chartBlockValue_of_chartBlockDominatesAtValue _ hcardc
      (chartBlockDominatesAtValue_levelFlipPoint_compl crux hcard hdom)

/-- The flip keeps the active count. -/
theorem card_chartArgmaxFamily_levelFlipPoint :
    (chartArgmaxFamily (levelFlipPoint crux)).card
      = (chartArgmaxFamily (chartPointOfDesign crux.design)).card := by
  rw [chartArgmaxFamily_levelFlipPoint, Finset.card_image_of_injective _ compl_injective]

/-! ## 7. The flip of a crux is a crux -/

/-- **THE FLIP POINT IS THE CHART POINT OF A CRUX.**  It has positive weights, it minimises the
chart objective globally because it has the crux's value, and that value is negative. -/
theorem exists_levelFlipCrux :
    ∃ dual : SixThreeCrux, chartPointOfDesign dual.design = levelFlipPoint crux := by
  refine exists_sixThreeCrux_of_chartPoint (levelFlipPoint crux) (fun c => crux.weight_pos c) ?_ ?_
  · intro other
    rw [chartObjective_levelFlipPoint]
    exact crux.isChartMinimiser other
  · rw [chartObjective_levelFlipPoint]
    exact crux.hasNegativeChartValue

/-- **THE FLIPPED CRUX.** -/
noncomputable def levelFlipCrux : SixThreeCrux := Classical.choose (exists_levelFlipCrux crux)

theorem chartPointOfDesign_levelFlipCrux :
    chartPointOfDesign (levelFlipCrux crux).design = levelFlipPoint crux :=
  Classical.choose_spec (exists_levelFlipCrux crux)

/-- The flipped crux has the value of the crux. -/
theorem chartObjective_levelFlipCrux :
    chartObjective (chartPointOfDesign (levelFlipCrux crux).design)
      = chartObjective (chartPointOfDesign crux.design) := by
  rw [chartPointOfDesign_levelFlipCrux, chartObjective_levelFlipPoint]

/-- The flipped crux has the complementary family. -/
theorem chartArgmaxFamily_levelFlipCrux :
    chartArgmaxFamily (chartPointOfDesign (levelFlipCrux crux).design)
      = (chartArgmaxFamily (chartPointOfDesign crux.design)).image (·ᶜ) := by
  rw [chartPointOfDesign_levelFlipCrux, chartArgmaxFamily_levelFlipPoint]

/-- The flipped crux has the active count of the crux. -/
theorem card_chartArgmaxFamily_levelFlipCrux :
    (chartArgmaxFamily (chartPointOfDesign (levelFlipCrux crux).design)).card
      = (chartArgmaxFamily (chartPointOfDesign crux.design)).card := by
  rw [chartPointOfDesign_levelFlipCrux, card_chartArgmaxFamily_levelFlipPoint]

/-- The flipped crux keeps the weights. -/
theorem weight_levelFlipCrux : (levelFlipCrux crux).design.weight = crux.design.weight :=
  congrArg ChartPoint.weight (chartPointOfDesign_levelFlipCrux crux)

/-- The flipped crux keeps the level weights. -/
theorem levelWeight_levelFlipCrux : levelWeight (levelFlipCrux crux) = levelWeight crux := by
  ext c
  simp only [levelWeight, chartPointOfDesign_levelFlipCrux, chartObjective_levelFlipPoint]
  rfl

/-- The level gap of the flipped crux is the flipped gap. -/
theorem levelGap_levelFlipCrux : levelGap (levelFlipCrux crux) = levelFlipGap crux := by
  rw [levelGap, chartPointOfDesign_levelFlipCrux, levelWeight_levelFlipCrux]
  show levelFlipChart crux - Matrix.diagonal (levelWeight crux) = levelFlipGap crux
  rw [levelFlipChart, add_sub_cancel_right]

/-- The scaling of the flipped crux is the scaling of the crux. -/
theorem levelScaling_levelFlipCrux : levelScaling (levelFlipCrux crux) = levelScaling crux := by
  rw [levelScaling, levelScaling, levelWeight_levelFlipCrux]

theorem levelScaling_mul_levelScalingInv : levelScaling crux * levelScalingInv crux = 1 := by
  rw [levelScaling, levelScalingInv, Matrix.diagonal_mul_diagonal]
  ext i j
  rw [Matrix.diagonal_apply, Matrix.one_apply]
  by_cases h : i = j
  · simp only [h, ↓reduceIte, mul_inv_cancel₀ (levelScaling_apply_pos crux j).ne']
  · simp only [h, ↓reduceIte]

theorem levelScalingInv_mul_levelScaling : levelScalingInv crux * levelScaling crux = 1 := by
  rw [levelScaling, levelScalingInv, Matrix.diagonal_mul_diagonal]
  ext i j
  rw [Matrix.diagonal_apply, Matrix.one_apply]
  by_cases h : i = j
  · simp only [h, ↓reduceIte, inv_mul_cancel₀ (levelScaling_apply_pos crux j).ne']
  · simp only [h, ↓reduceIte]

theorem levelScaling_inv_eq : (levelScaling crux)⁻¹ = levelScalingInv crux :=
  Matrix.inv_eq_right_inv (levelScaling_mul_levelScalingInv crux)

/-- **THE FLIP IS AN INVOLUTION**: the flip of the flipped crux has the chart of the crux. -/
theorem levelFlipChart_levelFlipCrux :
    levelFlipChart (levelFlipCrux crux) = (chartPointOfDesign crux.design).chart := by
  have hunitN : IsUnit (levelScaling crux) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact Matrix.isUnit_det_of_right_inverse (levelScaling_mul_levelScalingInv crux)
  have hunitMi : IsUnit (levelGap crux)⁻¹ := levelGap_inv_isUnit crux
  have hflipGapInv : (levelFlipGap crux)⁻¹
      = -(levelScalingInv crux * levelGap crux * levelScalingInv crux) := by
    rw [levelFlipGap, inv_neg_eq_neg_inv, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
      Matrix.nonsing_inv_nonsing_inv _ (levelGap_det_isUnit crux), levelScaling_inv_eq,
      Matrix.mul_assoc]
    exact (hunitN.mul hunitMi).mul hunitN
  rw [levelFlipChart, levelFlipGap, levelGap_levelFlipCrux, levelScaling_levelFlipCrux,
    levelWeight_levelFlipCrux, hflipGapInv]
  have hNN : levelScaling crux * -(levelScalingInv crux * levelGap crux * levelScalingInv crux)
      * levelScaling crux = -levelGap crux := by
    rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_assoc,
      levelScalingInv_mul_levelScaling, Matrix.mul_one, ← Matrix.mul_assoc,
      levelScaling_mul_levelScalingInv, Matrix.one_mul]
  rw [hNN, neg_neg, levelGap, sub_add_cancel]

end Gtz
