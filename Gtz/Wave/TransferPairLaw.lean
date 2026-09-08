import Gtz.Wave.AffineSandwich

/-!
# The transfer pair law at a count-six crux

The landed sandwich `Gtz.SixThreeCrux.affineSandwich` bounds `2 h·dt` from the two sides at
every chart flat pair.  It says nothing about which weight directions carry a flat pair.  This
module answers that question at a count-six crux, for the selection of the kernel:

    every weight direction `dt` with `Σ dt = 0` carries a chart flat pair.

The proof is a rank count on the leak matrix `L'` of the six active triples.  Two landed facts
supply the two ends.  The kernel of `L'` is exactly the constants, by
`Gtz.SixThreeCrux.diagDir_const_of_flat_of_card_eq_six`.  The multiplier vector is a left kernel
vector of `L'`, because `(M Ξ M)_cc = w_c (1 - w_c) / 6` and `(Ξ)_cc = 1/6`.  The target
`Y' dt` is orthogonal to the multiplier vector, because `μ' Y' = 1'/6` and `Σ dt = 0`.

Section 1 replaces the rank count by one elementary trick.  The shifted matrix `L' + μ 1'` is
injective, so it is a unit, and the solution of the shifted system has zero weight sum.

Section 2 identifies the flat functional of the diagonal-induced skew with the leak row, which
is what carries the landed kernel statement into the matrix form of this module.

Section 4 specializes to the transfer direction `e_c - e_d` and gives the fifteen exact windows

    1/(1 - w_c) + 1/(1 - w_d)  ≤  2 (h_c - h_d)  ≤  1/w_c + 1/w_d.

With `Y'` invertible the middle quantity is `(e_c - e_d)' (Y'⁻¹ L')⁻¹ (e_c - e_d)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

namespace Gtz

open Matrix

/-! ## 1. A square system with a constant kernel and a left kernel vector -/

/-- **THE SHIFTED SYSTEM SOLVES THE ORTHOGONAL TARGET.**  Let the kernel of `leak` consist of
constant vectors, let `weightVec` be a nonzero left kernel vector, and let `target` be orthogonal
to `weightVec`.  Then `target` is in the range of `leak`.

The proof shifts by the rank-one matrix `weightVec 1'`.  A kernel vector `x` of the shift pairs
with `weightVec` to give `(Σ x) |weightVec|² = 0`, so `Σ x = 0` and `leak x = 0`, so `x` is a
constant of zero sum, so `x = 0`.  The shifted matrix is a unit, and its solution `frame` has
`(Σ frame) |weightVec|² = weightVec · target = 0`. -/
theorem exists_mulVec_eq_of_ker_const_of_vecMul_eq_zero
    {leak : Matrix (Fin 6) (Fin 6) ℝ} {weightVec target : Fin 6 → ℝ}
    (hker : ∀ x : Fin 6 → ℝ, leak *ᵥ x = 0 → ∀ c d : Fin 6, x c = x d)
    (hleft : weightVec ᵥ* leak = 0) (hne : weightVec ≠ 0)
    (horth : weightVec ⬝ᵥ target = 0) :
    ∃ frame : Fin 6 → ℝ, leak *ᵥ frame = target := by
  classical
  obtain ⟨base, hbase⟩ := Function.ne_iff.mp hne
  have hposDot : 0 < weightVec ⬝ᵥ weightVec := by
    rw [dotProduct]
    exact Finset.sum_pos' (fun i _ => mul_self_nonneg _)
      ⟨base, Finset.mem_univ base, mul_self_pos.mpr hbase⟩
  obtain ⟨shift, hshift⟩ : ∃ shift : Matrix (Fin 6) (Fin 6) ℝ,
      shift = Matrix.vecMulVec weightVec (fun _ => (1 : ℝ)) := ⟨_, rfl⟩
  have hmulVec : ∀ x : Fin 6 → ℝ,
      (leak + shift) *ᵥ x = leak *ᵥ x + (∑ c, x c) • weightVec := by
    intro x
    funext i
    rw [Matrix.add_mulVec, Pi.add_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    congr 1
    rw [hshift]
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, mul_one, ← Finset.mul_sum]
    ring
  have hpairing : ∀ x : Fin 6 → ℝ,
      weightVec ⬝ᵥ ((leak + shift) *ᵥ x) = (∑ c, x c) * (weightVec ⬝ᵥ weightVec) := by
    intro x
    have hleakZero : weightVec ⬝ᵥ (leak *ᵥ x) = 0 := by
      rw [dotProduct_mulVec, hleft, zero_dotProduct]
    rw [hmulVec, dotProduct_add, hleakZero, dotProduct_smul, smul_eq_mul, zero_add]
  have hinj : Function.Injective (leak + shift).mulVec := by
    intro x y hxy
    have hzero : (leak + shift) *ᵥ (x - y) = 0 := by
      rw [Matrix.mulVec_sub, hxy, sub_self]
    have hsumZero : ∑ c, (x - y) c = 0 := by
      have hpair := hpairing (x - y)
      rw [hzero, dotProduct_zero] at hpair
      exact (mul_eq_zero.mp hpair.symm).resolve_right hposDot.ne'
    have hleakZero : leak *ᵥ (x - y) = 0 := by
      rw [hmulVec, hsumZero, zero_smul, add_zero] at hzero
      exact hzero
    have hval : ∀ c : Fin 6, (x - y) c = (x - y) 0 := fun c => hker _ hleakZero c 0
    have hsix : ∑ c : Fin 6, (x - y) c = 6 * (x - y) 0 := by
      rw [Finset.sum_congr rfl (fun c _ => hval c), Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      norm_num
    rw [hsix] at hsumZero
    have hzeroAt : (x - y) 0 = 0 := by linarith
    have hdiff : x - y = 0 := funext fun c => by rw [hval c, hzeroAt]; rfl
    exact sub_eq_zero.mp hdiff
  have hunit : IsUnit (leak + shift) := Matrix.mulVec_injective_iff_isUnit.mp hinj
  have hdet : IsUnit (leak + shift).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  refine ⟨(leak + shift)⁻¹ *ᵥ target, ?_⟩
  have hsolve : (leak + shift) *ᵥ ((leak + shift)⁻¹ *ᵥ target) = target := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hsumZero : ∑ c, ((leak + shift)⁻¹ *ᵥ target) c = 0 := by
    have hpair := hpairing ((leak + shift)⁻¹ *ᵥ target)
    rw [hsolve, horth] at hpair
    exact (mul_eq_zero.mp hpair.symm).resolve_right hposDot.ne'
  rw [hmulVec, hsumZero, zero_smul, add_zero] at hsolve
  exact hsolve

/-! ## 2. The flat functional of the diagonal-induced skew is the leak row -/

variable (crux : SixThreeCrux) {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}

/-- **THE FLAT FUNCTIONAL IS TWICE THE LEAK ROW.**  The slope of the diagonal-induced skew at
weight direction zero is `D P + P D - 2 P D P`.  At a tight direction the chart image obeys
`y_c (P y)_c = w_c y_c²`, so the value collapses to `2 Σ_c h_c (w_c y_c² - (P y)_c²)`, which is
twice the leak row of the module `Gtz/Wave/AffineSandwich.lean`. -/
theorem chartFlatFunctional_diagonalInducedSkew_eq_leakRow
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    {triple : Finset (Fin 6)} (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    (h : Fin 6 → ℝ) :
    chartFlatFunctional (chartPointOfDesign crux.design).chart
        (diagonalInducedSkew (chartPointOfDesign crux.design).chart h) 0 (tightDir triple)
      = 2 * leakRow crux tightDir triple h := by
  have hsymmVec : ∀ u : Fin 6 → ℝ,
      u ᵥ* (chartPointOfDesign crux.design).chart
        = (chartPointOfDesign crux.design).chart *ᵥ u := by
    intro u
    conv_lhs => rw [← (chartPointOfDesign crux.design).isSymmetric]
    rw [Matrix.vecMul_transpose]
  have hsym : ∀ u v : Fin 6 → ℝ,
      u ⬝ᵥ ((chartPointOfDesign crux.design).chart *ᵥ v)
        = ((chartPointOfDesign crux.design).chart *ᵥ u) ⬝ᵥ v := by
    intro u v
    rw [dotProduct_mulVec, hsymmVec]
  have hslope : chartSlopeMatrix (chartPointOfDesign crux.design).chart
        (diagonalInducedSkew (chartPointOfDesign crux.design).chart h) 0
      = Matrix.diagonal h * (chartPointOfDesign crux.design).chart
          + (chartPointOfDesign crux.design).chart * Matrix.diagonal h
        - ((chartPointOfDesign crux.design).chart * Matrix.diagonal h
              * (chartPointOfDesign crux.design).chart
            + (chartPointOfDesign crux.design).chart * Matrix.diagonal h
              * (chartPointOfDesign crux.design).chart) := by
    rw [chartSlopeMatrix_diagonalInducedSkew (chartPointOfDesign crux.design).isIdempotent,
      two_smul]
  have hdot1 : tightDir triple ⬝ᵥ (Matrix.diagonal h
        *ᵥ ((chartPointOfDesign crux.design).chart *ᵥ tightDir triple))
      = ∑ c, h c * (tightDir triple c
          * ((chartPointOfDesign crux.design).chart *ᵥ tightDir triple) c) := by
    rw [dotProduct]
    exact Finset.sum_congr rfl fun c _ => by rw [Matrix.mulVec_diagonal]; ring
  have hdot2 : ((chartPointOfDesign crux.design).chart *ᵥ tightDir triple)
        ⬝ᵥ (Matrix.diagonal h *ᵥ tightDir triple)
      = ∑ c, h c * (tightDir triple c
          * ((chartPointOfDesign crux.design).chart *ᵥ tightDir triple) c) := by
    rw [dotProduct]
    exact Finset.sum_congr rfl fun c _ => by rw [Matrix.mulVec_diagonal]; ring
  have hdot3 : ((chartPointOfDesign crux.design).chart *ᵥ tightDir triple)
        ⬝ᵥ (Matrix.diagonal h
          *ᵥ ((chartPointOfDesign crux.design).chart *ᵥ tightDir triple))
      = ∑ c, h c * ((chartPointOfDesign crux.design).chart *ᵥ tightDir triple) c ^ 2 := by
    rw [dotProduct]
    exact Finset.sum_congr rfl fun c _ => by rw [Matrix.mulVec_diagonal]; ring
  rw [chartFlatFunctional, hslope]
  simp only [Matrix.sub_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, dotProduct_sub,
    dotProduct_add]
  rw [hsym (tightDir triple) (Matrix.diagonal h *ᵥ tightDir triple),
    hsym (tightDir triple) (Matrix.diagonal h
      *ᵥ ((chartPointOfDesign crux.design).chart *ᵥ tightDir triple)),
    hdot1, hdot2, hdot3, leakRow, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hmul := tightDir_mul_chart_mulVec crux htight hmem c
  rw [spillSquare, tightSquare]
  linear_combination (2 * h c) * hmul

/-! ## 3. Every zero-sum weight direction carries a chart flat pair -/

/-- **THE FLAT FAMILY COVERS EVERY ZERO-SUM WEIGHT DIRECTION.**  At a count-six crux, for a
tight selection with the assembly diagonal, the weight-kernel clause, a nonnegative multiplier of
mass one and the commutation, every `dt` with `Σ dt = 0` has a frame direction `h` with
`Gtz.IsChartFlatPair crux tightDir h dt`. -/
theorem SixThreeCrux.exists_chartFlatPair_of_sum_eq_zero_of_card_eq_six (crux : SixThreeCrux)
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
    (dt : Fin 6 → ℝ) (hdt : ∑ atomIndex : Fin 6, dt atomIndex = 0) :
    ∃ h : Fin 6 → ℝ, IsChartFlatPair crux tightDir h dt := by
  classical
  have hcardFam : Fintype.card ↥(chartArgmaxFamily (chartPointOfDesign crux.design)) = 6 := by
    rw [Fintype.card_coe]
    exact hsix
  obtain ⟨enum, -⟩ : ∃ _enum : ↥(chartArgmaxFamily (chartPointOfDesign crux.design)) ≃ Fin 6,
      True := ⟨Fintype.equivFinOfCardEq hcardFam, trivial⟩
  have hindex : ∀ f : Finset (Fin 6) → ℝ,
      ∑ i : Fin 6, f (enum.symm i).1
        = ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design), f triple := by
    intro f
    calc ∑ i : Fin 6, f (enum.symm i).1
        = ∑ t : ↥(chartArgmaxFamily (chartPointOfDesign crux.design)), f t.1 :=
          Equiv.sum_comp enum.symm
            (fun t : ↥(chartArgmaxFamily (chartPointOfDesign crux.design)) => f t.1)
      _ = ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design), f triple :=
          Finset.sum_coe_sort _ f
  obtain ⟨leak, hleak⟩ : ∃ L : Matrix (Fin 6) (Fin 6) ℝ, ∀ i c : Fin 6,
      L i c = levelWeight crux c * (1 - levelWeight crux c)
            * tightSquare tightDir (enum.symm i).1 c
          - spillSquare crux tightDir (enum.symm i).1 c :=
    ⟨Matrix.of fun i c => levelWeight crux c * (1 - levelWeight crux c)
        * tightSquare tightDir (enum.symm i).1 c
      - spillSquare crux tightDir (enum.symm i).1 c, fun _ _ => rfl⟩
  have hrow : ∀ (i : Fin 6) (x : Fin 6 → ℝ),
      (leak *ᵥ x) i = leakRow crux tightDir (enum.symm i).1 x := by
    intro i x
    simp only [Matrix.mulVec, dotProduct, leakRow]
    exact Finset.sum_congr rfl fun c _ => by rw [hleak]; ring
  obtain ⟨muVec, hmuVec⟩ : ∃ m : Fin 6 → ℝ, ∀ i : Fin 6, m i = multiplier (enum.symm i).1 :=
    ⟨fun i => multiplier (enum.symm i).1, fun _ => rfl⟩
  have hmuNe : muVec ≠ 0 := by
    intro hzero
    have hsum : ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple = 0 := by
      rw [← hindex multiplier]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← hmuVec, hzero]
      rfl
    rw [hmulSum] at hsum
    norm_num at hsum
  have hleft : muVec ᵥ* leak = 0 := by
    funext c
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
    have hstep : ∑ i : Fin 6, muVec i * leak i c
        = ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
            multiplier triple * (levelWeight crux c * (1 - levelWeight crux c)
              * tightSquare tightDir triple c - spillSquare crux tightDir triple c) := by
      rw [← hindex (fun triple => multiplier triple * (levelWeight crux c
        * (1 - levelWeight crux c) * tightSquare tightDir triple c
        - spillSquare crux tightDir triple c))]
      exact Finset.sum_congr rfl fun i _ => by rw [hmuVec, hleak]
    have hsplit : ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
          multiplier triple * (levelWeight crux c * (1 - levelWeight crux c)
            * tightSquare tightDir triple c - spillSquare crux tightDir triple c)
        = levelWeight crux c * (1 - levelWeight crux c)
            * (∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
              multiplier triple * tightDir triple c ^ 2)
          - ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
              multiplier triple * levelSpill crux tightDir triple c ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun triple hmem => ?_
      rw [spillSquare_eq_levelSpill_sq crux htight hmem c, tightSquare]
      ring
    rw [hstep, hsplit, hassembly c, ← levelGap_mul_assembly_mul_levelGap_apply_eq_sum,
      levelGap_mul_assembly_mul_levelGap_apply crux hcommute htight hassembly c]
    ring
  have hker : ∀ x : Fin 6 → ℝ, leak *ᵥ x = 0 → ∀ a b : Fin 6, x a = x b := by
    intro x hx
    refine crux.diagDir_const_of_flat_of_card_eq_six hsix htight hassembly hannihilator hnonneg
      hmulSum hweightSum hcommute ?_
    intro triple hmem
    rw [chartFlatFunctional_diagonalInducedSkew_eq_leakRow crux htight hmem x]
    have hzero : (leak *ᵥ x) (enum ⟨triple, hmem⟩) = 0 := by
      rw [hx]
      rfl
    rw [hrow] at hzero
    simp only [Equiv.symm_apply_apply] at hzero
    rw [hzero, mul_zero]
  obtain ⟨target, htarget⟩ : ∃ b : Fin 6 → ℝ, ∀ i : Fin 6,
      b i = (2 : ℝ)⁻¹ * tightRow tightDir (enum.symm i).1 dt := ⟨_, fun _ => rfl⟩
  have horth : muVec ⬝ᵥ target = 0 := by
    have hstep : muVec ⬝ᵥ target
        = (2 : ℝ)⁻¹ * ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
            multiplier triple * ∑ c, dt c * tightDir triple c ^ 2 := by
      rw [dotProduct, Finset.mul_sum,
        ← hindex (fun triple => (2 : ℝ)⁻¹ * (multiplier triple
          * ∑ c, dt c * tightDir triple c ^ 2))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hmuVec, htarget, tightRow]
      simp only [tightSquare]
      ring
    have hswap : ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
          multiplier triple * ∑ c, dt c * tightDir triple c ^ 2
        = ∑ c, dt c * ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
            multiplier triple * tightDir triple c ^ 2 := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun triple _ => by ring
    rw [hstep, hswap]
    simp only [hassembly]
    rw [← Finset.sum_mul, hdt, zero_mul, mul_zero]
  obtain ⟨frame, hframe⟩ := exists_mulVec_eq_of_ker_const_of_vecMul_eq_zero hker hleft hmuNe horth
  refine ⟨frame, hdt, ?_⟩
  intro triple hmem
  have hval : (leak *ᵥ frame) (enum ⟨triple, hmem⟩) = target (enum ⟨triple, hmem⟩) := by
    rw [hframe]
  rw [hrow, htarget] at hval
  simp only [Equiv.symm_apply_apply] at hval
  rw [hval]
  ring

/-- **THE SANDWICH AT EVERY ZERO-SUM WEIGHT DIRECTION.**  The flat pair of the previous theorem,
together with the landed `Gtz.SixThreeCrux.affineSandwich`. -/
theorem SixThreeCrux.exists_sandwich_of_sum_eq_zero_of_card_eq_six (crux : SixThreeCrux)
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
    (dt : Fin 6 → ℝ) (hdt : ∑ atomIndex : Fin 6, dt atomIndex = 0) :
    ∃ h : Fin 6 → ℝ, IsChartFlatPair crux tightDir h dt
      ∧ ∑ c, dt c ^ 2 / (1 - levelWeight crux c) ≤ 2 * ∑ c, h c * dt c
      ∧ 2 * ∑ c, h c * dt c ≤ ∑ c, dt c ^ 2 / levelWeight crux c := by
  obtain ⟨h, hflat⟩ := crux.exists_chartFlatPair_of_sum_eq_zero_of_card_eq_six hsix htight
    hassembly hannihilator hnonneg hmulSum hweightSum hcommute dt hdt
  exact ⟨h, hflat, (crux.affineSandwich htight h dt hflat).1,
    (crux.affineSandwich htight h dt hflat).2⟩

/-! ## 4. The transfer direction and the fifteen windows -/

/-- The transfer direction `e_c - e_d` between two atoms. -/
def transferDir (c d : Fin 6) : Fin 6 → ℝ :=
  Pi.single c 1 - Pi.single d 1

/-- A sum against one standard basis vector reads off one entry. -/
theorem sum_mul_pi_single (f : Fin 6 → ℝ) (i : Fin 6) :
    ∑ e, f e * (Pi.single i 1 : Fin 6 → ℝ) e = f i := by
  classical
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same, mul_one]
  · intro e _ hne
    rw [Pi.single_eq_of_ne hne, mul_zero]
  · intro hnot
    exact absurd (Finset.mem_univ i) hnot

/-- The transfer direction has zero weight sum. -/
theorem sum_transferDir (c d : Fin 6) : ∑ e, transferDir c d e = 0 := by
  have hone : ∀ i : Fin 6, ∑ e, (Pi.single i 1 : Fin 6 → ℝ) e = 1 := by
    intro i
    have hval := sum_mul_pi_single (fun _ => (1 : ℝ)) i
    calc ∑ e, (Pi.single i 1 : Fin 6 → ℝ) e
        = ∑ e, (fun _ => (1 : ℝ)) e * (Pi.single i 1 : Fin 6 → ℝ) e :=
          Finset.sum_congr rfl fun e _ => (one_mul _).symm
      _ = 1 := hval
  simp only [transferDir, Pi.sub_apply]
  rw [Finset.sum_sub_distrib, hone, hone, sub_self]

/-- A frame direction pairs with the transfer direction through its two entries. -/
theorem dotProduct_transferDir (f : Fin 6 → ℝ) (c d : Fin 6) :
    ∑ e, f e * transferDir c d e = f c - f d := by
  simp only [transferDir, Pi.sub_apply, mul_sub]
  rw [Finset.sum_sub_distrib, sum_mul_pi_single, sum_mul_pi_single]

/-- The square of the transfer direction is the sum of the two indicator vectors. -/
theorem sq_transferDir {c d : Fin 6} (hcd : c ≠ d) (e : Fin 6) :
    transferDir c d e ^ 2
      = (Pi.single c 1 : Fin 6 → ℝ) e + (Pi.single d 1 : Fin 6 → ℝ) e := by
  classical
  simp only [transferDir, Pi.sub_apply]
  rcases eq_or_ne e c with rfl | hec
  · rw [Pi.single_eq_same, Pi.single_eq_of_ne hcd]
    norm_num
  · rcases eq_or_ne e d with rfl | hed
    · rw [Pi.single_eq_same, Pi.single_eq_of_ne hec]
      norm_num
    · rw [Pi.single_eq_of_ne hec, Pi.single_eq_of_ne hed]
      norm_num

/-- The weighted square sum of the transfer direction reads off two reciprocals. -/
theorem sum_div_transferDir (g : Fin 6 → ℝ) {c d : Fin 6} (hcd : c ≠ d) :
    ∑ e, transferDir c d e ^ 2 / g e = 1 / g c + 1 / g d := by
  have hstep : ∀ e : Fin 6, transferDir c d e ^ 2 / g e
      = (1 / g e) * (Pi.single c 1 : Fin 6 → ℝ) e
        + (1 / g e) * (Pi.single d 1 : Fin 6 → ℝ) e := by
    intro e
    rw [sq_transferDir hcd e]
    ring
  rw [Finset.sum_congr rfl (fun e _ => hstep e), Finset.sum_add_distrib,
    sum_mul_pi_single (fun e => 1 / g e) c, sum_mul_pi_single (fun e => 1 / g e) d]

/-- **THE FIFTEEN EXACT WINDOWS.**  At a count-six crux the transfer direction `e_c - e_d`
carries a chart flat pair, and the landed sandwich pins its frame difference between two exact
bounds in the level weights alone. -/
theorem SixThreeCrux.exists_transferWindow_of_card_eq_six (crux : SixThreeCrux)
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
    {c d : Fin 6} (hcd : c ≠ d) :
    ∃ h : Fin 6 → ℝ, IsChartFlatPair crux tightDir h (transferDir c d)
      ∧ 1 / (1 - levelWeight crux c) + 1 / (1 - levelWeight crux d) ≤ 2 * (h c - h d)
      ∧ 2 * (h c - h d) ≤ 1 / levelWeight crux c + 1 / levelWeight crux d := by
  obtain ⟨h, hflat, hlow, hhigh⟩ := crux.exists_sandwich_of_sum_eq_zero_of_card_eq_six hsix
    htight hassembly hannihilator hnonneg hmulSum hweightSum hcommute (transferDir c d)
    (sum_transferDir c d)
  refine ⟨h, hflat, ?_, ?_⟩
  · rw [← sum_div_transferDir (fun e => 1 - levelWeight crux e) hcd,
      ← dotProduct_transferDir h c d]
    exact hlow
  · rw [← sum_div_transferDir (levelWeight crux) hcd, ← dotProduct_transferDir h c d]
    exact hhigh

/-- **THE WINDOWS AT A CRUX, WITH NO SELECTION HYPOTHESIS.**  The crux supplies its own tight
selection through `Gtz.SixThreeCrux.exists_tightSelection_assembly_annihilator`. -/
theorem SixThreeCrux.exists_tightSelection_transferWindow_of_card_eq_six (crux : SixThreeCrux)
    (hsix : (chartArgmaxFamily (chartPointOfDesign crux.design)).card = 6)
    {c d : Fin 6} (hcd : c ≠ d) :
    ∃ (tightDir : Finset (Fin 6) → (Fin 6 → ℝ)) (h : Fin 6 → ℝ),
      (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        IsChartTightDirection (chartPointOfDesign crux.design).chart
          (chartPointOfDesign crux.design).weight
          (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
      ∧ IsChartFlatPair crux tightDir h (transferDir c d)
      ∧ 1 / (1 - levelWeight crux c) + 1 / (1 - levelWeight crux d) ≤ 2 * (h c - h d)
      ∧ 2 * (h c - h d) ≤ 1 / levelWeight crux c + 1 / levelWeight crux d := by
  obtain ⟨tightDir, multiplier, htight, hassembly, hannihilator, hnonneg, hmulSum, hweightSum,
    hcommute⟩ := crux.exists_tightSelection_assembly_annihilator
  obtain ⟨h, hflat, hlow, hhigh⟩ := crux.exists_transferWindow_of_card_eq_six hsix htight
    hassembly hannihilator hnonneg hmulSum hweightSum hcommute hcd
  exact ⟨tightDir, h, htight, hflat, hlow, hhigh⟩

/-- **THE TRANSFER PAIRING IS STRICTLY POSITIVE.**  The lower window is a sum of two positive
reciprocals, so the frame difference of a transfer pair is positive at every crux. -/
theorem SixThreeCrux.pos_transfer_of_card_eq_six (crux : SixThreeCrux)
    (hsix : (chartArgmaxFamily (chartPointOfDesign crux.design)).card = 6)
    {c d : Fin 6} (hcd : c ≠ d) :
    ∃ (tightDir : Finset (Fin 6) → (Fin 6 → ℝ)) (h : Fin 6 → ℝ),
      IsChartFlatPair crux tightDir h (transferDir c d) ∧ 0 < h c - h d := by
  obtain ⟨tightDir, h, _, hflat, hlow, _⟩ :=
    crux.exists_tightSelection_transferWindow_of_card_eq_six hsix hcd
  refine ⟨tightDir, h, hflat, ?_⟩
  have hc : 0 < 1 / (1 - levelWeight crux c) :=
    one_div_pos.mpr (sub_pos.mpr (levelWeight_lt_one crux c))
  have hd : 0 < 1 / (1 - levelWeight crux d) :=
    one_div_pos.mpr (sub_pos.mpr (levelWeight_lt_one crux d))
  linarith

end Gtz
