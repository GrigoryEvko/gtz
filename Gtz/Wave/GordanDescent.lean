/-
# The Gordan descent theorem at a crux, and the degree law with one hypothesis (agent LA9)

## The problem

The kernel turns a flat direction with a negative multiplier average of the straight second
coefficients into a second-order descent certificate only if the correction functional gets to
each target that is orthogonal to the multiplier.  This holds at six argmax triples
(`Gtz.exists_correction_of_card_eq_six`) and for a multiplier that is unique up to scale
(`Gtz.exists_correction_of_assemblyUniqueUpToScale`).  At the counts seven and more the
multiplier of a crux can be not unique.

## The Gordan descent theorem

Let `F` be the argmax family, `q_T` the straight second coefficients of a flat direction, and
`Φ_T(K₂, d₂)` the flat functional of a correction pair.  A certificate needs a correction pair
with `q_T + Φ_T(K₂, d₂) < 0` at each `T`.  The affine theorem of Gordan says that such a pair
exists if and only if each multiplier `λ` (`λ ≥ 0`, `Σ λ = 1`, `Σ_T λ_T Φ_T = 0` on each
correction pair) has `Σ_T λ_T q_T < 0`.

* `Gtz.exists_forall_add_lt_zero_of_forall_multiplier`: the affine theorem of Gordan for a
  linear map into a finite product of lines.
* `Gtz.exists_correction_forall_neg_iff_forall_multiplier`: the theorem for the flat map.
* `Gtz.SixThreeCrux.false_of_forall_multiplier_neg_average`: THE GORDAN DESCENT THEOREM.  It has
  no hypothesis on the number of the argmax triples and no uniqueness hypothesis.
* `Gtz.forall_correction_sum_eq_zero_iff`: the multipliers are the coefficient vectors whose
  assembly commutes with the chart and has a constant diagonal.
* `Gtz.SixThreeCrux.false_of_forall_packageMultiplier_neg_average`: the theorem with the
  multipliers given by the assembly package of the tree.

* `Gtz.SixThreeCrux.false_of_forall_multiplier_neg_average_of_slope_nonpos` and
  `Gtz.SixThreeCrux.false_of_forall_packageMultiplier_neg_average_of_slope_nonpos`: the theorem
  on the critical cone.  The direction can have a negative flat functional at some argmax
  triples.  The descent lemma `Gtz.exists_chartSecondOrderCurve_descent_of_slope_nonpos`
  permits such triples.
* `Gtz.MultiplierConeDescentLawSixThree` and
  `Gtz.gtzWeighted_six_three_iff_multiplierConeDescentLaw`: the law form.

## The degree law

The transverse-atom direction of `Gtz/Wave/TransverseAtomDescent.lean` does not change with the
multiplier.  Each multiplier of the cone has the assembly package.  As a result the degree law
`5 + Σ_c (3 - d_c) < k` needs no uniqueness hypothesis.  It needs ONE hypothesis, the spanning
hypothesis `Gtz.SixThreeCrux.HasPositiveSpan`
(`Gtz.SixThreeCrux.degreeDeficit_add_five_lt_card_of_hasPositiveSpan`, and the dual law
`Gtz.SixThreeCrux.dualDegreeDeficit_add_five_lt_card_of_hasPositiveSpan`).  THIS HYPOTHESIS IS
OPEN at the counts seven and more.

The dyad assembly `N = Σ_T μ_T a_T a_Tᵀ` of the tight vectors `a_T = Wᵀ y_T` has
`w_cᵀ N w_c = (t_c + v) / 6` at each frame row `w_c`.  A crux is stress-free, so this law gives
ONE symmetric matrix.  The spanning hypothesis is equivalent to a statement with no multiplier and
no tight selection: this matrix is regular (`Gtz.SixThreeCrux.HasRegularAssemblyQuadric`,
`Gtz.SixThreeCrux.hasPositiveSpan_iff_hasRegularAssemblyQuadric`).

## The normal skew at each count

The skew `ζ (W n)ᵀ - (W n) ζᵀ` of the common-normal descent of the kernel has no positive second
coefficient at a flat triple.  With the Gordan descent theorem on the critical cone it gives
theorems with no hypothesis on the number of the argmax triples and no open hypothesis:

* `Gtz.SixThreeCrux.exists_mul_neg_of_normal_ne_zero` and
  `Gtz.SixThreeCrux.exists_mul_neg_of_kernelVec_ne_zero`: the two sign laws.
* `Gtz.SixThreeCrux.normal_eq_zero_of_forall_perp`: the tight vectors of the argmax triples span.
* `Gtz.SixThreeCrux.kernelVec_eq_zero_of_forall_perp`: the kernel parts of the tight directions
  span the kernel of the chart.
* `Gtz.SixThreeCrux.one_lt_card_filter_eq_zero_of_perp`: a singular assembly quadric has two dead
  triples.  A multiplier with one zero at most gives the regular quadric
  (`Gtz.SixThreeCrux.hasRegularAssemblyQuadric_of_card_filter_eq_zero_le_one`).
-/
import Mathlib
import Gtz.Wave.TransverseAtomDescent

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

/-! ## 1. The affine theorem of Gordan -/

/-- **THE AFFINE THEOREM OF GORDAN.**  Let `image` be a linear map into a finite product of
lines and `base` a vector of that product.  Let each multiplier have a negative pairing with
`base`.  A multiplier is a nonnegative vector with the sum one that is orthogonal to the range of
`image`.  Then some point makes each coordinate of `base + image point` negative.  The proof
separates the open negative orthant from the affine set `base + range image`. -/
theorem exists_forall_add_lt_zero_of_forall_multiplier {ι W : Type*} [Fintype ι]
    [AddCommGroup W] [Module ℝ W] (image : W →ₗ[ℝ] (ι → ℝ)) (base : ι → ℝ)
    (hneg : ∀ multiplier : ι → ℝ, (∀ index, 0 ≤ multiplier index) →
      ∑ index, multiplier index = 1 →
      (∀ point : W, ∑ index, multiplier index * image point index = 0) →
      ∑ index, multiplier index * base index < 0) :
    ∃ point : W, ∀ index, base index + image point index < 0 := by
  classical
  by_contra hnone
  have hsome : ∀ point : W, ∃ index, 0 ≤ base index + image point index := by
    intro point
    by_contra hall
    exact hnone ⟨point, fun index => lt_of_not_ge fun hge => hall ⟨index, hge⟩⟩
  -- the open negative orthant and the affine set are convex and disjoint
  have hconvexOrthant : Convex ℝ {vec : ι → ℝ | ∀ index, vec index < 0} := by
    intro first hfirst second hsecond firstCoeff secondCoeff hfirstCoeff hsecondCoeff hsum
    have hfirstNeg : ∀ index, first index < 0 := hfirst
    have hsecondNeg : ∀ index, second index < 0 := hsecond
    show ∀ index, (firstCoeff • first + secondCoeff • second) index < 0
    intro index
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    have hmax : max (first index) (second index) < 0 :=
      max_lt (hfirstNeg index) (hsecondNeg index)
    have hleft := mul_le_mul_of_nonneg_left (le_max_left (first index) (second index))
      hfirstCoeff
    have hright := mul_le_mul_of_nonneg_left (le_max_right (first index) (second index))
      hsecondCoeff
    have htotal : firstCoeff * max (first index) (second index)
        + secondCoeff * max (first index) (second index)
        = max (first index) (second index) := by
      rw [← add_mul, hsum, one_mul]
    linarith
  have hopenOrthant : IsOpen {vec : ι → ℝ | ∀ index, vec index < 0} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun index =>
      isOpen_lt (continuous_apply index) continuous_const
  have hconvexAffine : Convex ℝ (Set.range fun point : W => base + image point) := by
    rintro _ ⟨firstPoint, rfl⟩ _ ⟨secondPoint, rfl⟩ firstCoeff secondCoeff _ _ hsum
    refine ⟨firstCoeff • firstPoint + secondCoeff • secondPoint, ?_⟩
    show base + image (firstCoeff • firstPoint + secondCoeff • secondPoint)
      = firstCoeff • (base + image firstPoint) + secondCoeff • (base + image secondPoint)
    funext index
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (-(base index)) * hsum
  have hdisjoint : Disjoint {vec : ι → ℝ | ∀ index, vec index < 0}
      (Set.range fun point : W => base + image point) := by
    rw [Set.disjoint_left]
    rintro _ hnegVec ⟨point, rfl⟩
    obtain ⟨index, hindex⟩ := hsome point
    have hlt : (base + image point) index < 0 := hnegVec index
    rw [Pi.add_apply] at hlt
    linarith
  obtain ⟨functional, bound, hbelow, habove⟩ :=
    geometric_hahn_banach_open hconvexOrthant hopenOrthant hconvexAffine hdisjoint
  -- the coefficients of the functional
  obtain ⟨coeff, hcoeff⟩ : ∃ coeff : ι → ℝ,
      ∀ index, coeff index = functional (fun other => if index = other then 1 else 0) :=
    ⟨_, fun _ => rfl⟩
  have hrepr : ∀ vec : ι → ℝ, functional vec = ∑ index, coeff index * vec index := by
    intro vec
    have hsum := LinearMap.pi_apply_eq_sum_univ (functional : (ι → ℝ) →ₗ[ℝ] ℝ) vec
    rw [ContinuousLinearMap.coe_coe] at hsum
    rw [hsum]
    exact Finset.sum_congr rfl fun index _ => by rw [smul_eq_mul, mul_comm, hcoeff index]
  obtain ⟨total, htotal⟩ : ∃ total : ℝ, total = functional (fun _ => 1) := ⟨_, rfl⟩
  have hconst : ∀ scale : ℝ, functional (fun _ => scale) = scale * total := by
    intro scale
    have hvec : (fun _ : ι => scale) = scale • (fun _ : ι => (1 : ℝ)) := by
      funext index
      rw [Pi.smul_apply, smul_eq_mul, mul_one]
    rw [hvec, functional.map_smul, smul_eq_mul, htotal]
  -- the coefficients are nonnegative
  have hcoeffNonneg : ∀ index, 0 ≤ coeff index := by
    intro index
    by_contra hnot
    have hlt : coeff index < 0 := lt_of_not_ge hnot
    have hnegCoeff : 0 < -coeff index := by linarith
    obtain ⟨scale, hscale⟩ : ∃ scale : ℝ, scale = |bound + total| / (-coeff index) + 1 :=
      ⟨_, rfl⟩
    have hscalePos : 0 < scale := by
      have hdiv : 0 ≤ |bound + total| / (-coeff index) :=
        div_nonneg (abs_nonneg _) hnegCoeff.le
      linarith
    have hprod : scale * (-coeff index) = |bound + total| + (-coeff index) := by
      rw [hscale, add_mul, one_mul, div_mul_cancel₀ _ hnegCoeff.ne']
    have hvec : (fun other : ι => -1 + -scale * (if index = other then (1 : ℝ) else 0))
        = (fun _ : ι => (-1 : ℝ))
          + (-scale) • (fun other : ι => if index = other then (1 : ℝ) else 0) := by
      funext other
      rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hmem : ∀ other : ι, -1 + -scale * (if index = other then (1 : ℝ) else 0) < 0 := by
      intro other
      split_ifs
      · linarith
      · linarith
    have hvalue := hbelow (fun other : ι => -1 + -scale * (if index = other then (1 : ℝ) else 0))
      hmem
    rw [hvec, functional.map_add, functional.map_smul, hconst, smul_eq_mul, ← hcoeff index]
      at hvalue
    have habs := le_abs_self (bound + total)
    nlinarith
  -- the bound is nonnegative
  have hboundNonneg : 0 ≤ bound := by
    by_contra hnot
    have hlt : bound < 0 := lt_of_not_ge hnot
    have hone := hbelow (fun _ : ι => (-1 : ℝ)) (fun _ => by norm_num)
    rw [hconst] at hone
    have htotalPos : 0 < total := by linarith
    have hscaled := hbelow (fun _ : ι => bound / total)
      (fun _ => div_neg_of_neg_of_pos hlt htotalPos)
    rw [hconst, div_mul_cancel₀ _ htotalPos.ne'] at hscaled
    exact lt_irrefl _ hscaled
  -- the functional is zero on the range of the map
  have hannihilate : ∀ point : W, functional (image point) = 0 := by
    intro point
    by_contra hne
    have hline := habove
      (base + image (((bound - functional base - 1) / functional (image point)) • point))
      ⟨_, rfl⟩
    rw [functional.map_add, image.map_smul, functional.map_smul, smul_eq_mul,
      div_mul_cancel₀ _ hne] at hline
    linarith
  have hbaseBound : bound ≤ functional base := by
    have hzero := habove (base + image 0) ⟨0, rfl⟩
    rwa [image.map_zero, add_zero] at hzero
  -- the sum of the coefficients is positive
  have htotalEq : total = ∑ index, coeff index := by
    rw [htotal, hrepr]
    exact Finset.sum_congr rfl fun index _ => by rw [mul_one]
  have htotalPos : 0 < total := by
    have htotalNonneg : 0 ≤ total := by
      rw [htotalEq]
      exact Finset.sum_nonneg fun index _ => hcoeffNonneg index
    rcases eq_or_lt_of_le htotalNonneg with hzero | hpos
    · exfalso
      have hsumZero : ∑ index, coeff index = 0 := by rw [← htotalEq, ← hzero]
      have hall : ∀ index, coeff index = 0 := fun index =>
        (Finset.sum_eq_zero_iff_of_nonneg fun other _ => hcoeffNonneg other).mp hsumZero index
          (Finset.mem_univ index)
      have hbaseZero : functional base = 0 := by
        rw [hrepr]
        exact Finset.sum_eq_zero fun index _ => by rw [hall index, zero_mul]
      have hone := hbelow (fun _ : ι => (-1 : ℝ)) (fun _ => by norm_num)
      rw [hconst, ← hzero] at hone
      linarith
    · exact hpos
  -- the normalized coefficients are a multiplier with a nonnegative pairing
  have hcontra := hneg (fun index => coeff index / total)
    (fun index => div_nonneg (hcoeffNonneg index) htotalPos.le)
    (by rw [← Finset.sum_div, ← htotalEq, div_self htotalPos.ne'])
    (fun point => by
      have hzero := hannihilate point
      rw [hrepr] at hzero
      calc ∑ index, coeff index / total * image point index
          = (∑ index, coeff index * image point index) / total := by
            rw [Finset.sum_div]
            exact Finset.sum_congr rfl fun index _ => by ring
        _ = 0 := by rw [hzero, zero_div])
  have hvalue : ∑ index, coeff index / total * base index = functional base / total := by
    rw [hrepr, Finset.sum_div]
    exact Finset.sum_congr rfl fun index _ => by ring
  rw [hvalue] at hcontra
  have hnonneg : 0 ≤ functional base / total :=
    div_nonneg (hboundNonneg.trans hbaseBound) htotalPos.le
  linarith

/-! ## 2. The Gordan descent theorem at a crux -/

/-- The sum over a family of an extension by zero is the sum over the subtype of the family. -/
theorem sum_family_dite_mul_eq {family : Finset (Finset (Fin 6))}
    (coeff : {triple : Finset (Fin 6) // triple ∈ family} → ℝ)
    (value : Finset (Fin 6) → ℝ) :
    ∑ triple ∈ family,
        (if hmem : triple ∈ family then coeff ⟨triple, hmem⟩ else 0) * value triple
      = ∑ index : {triple : Finset (Fin 6) // triple ∈ family}, coeff index * value index.1 := by
  rw [← Finset.sum_coe_sort family
    (fun triple => (if hmem : triple ∈ family then coeff ⟨triple, hmem⟩ else 0) * value triple)]
  refine Finset.sum_congr rfl fun index _ => ?_
  have hpos : (if hmem : (index : Finset (Fin 6)) ∈ family then coeff ⟨index, hmem⟩ else 0)
      = coeff index := by
    rw [dite_eq_left index.2]
  exact congrArg (fun entry => entry * value index.1) hpos

/-- **A NEGATIVE AVERAGE FOR EACH MULTIPLIER GIVES A CORRECTION.**  Let each multiplier of the
flat functionals have a negative pairing with the vector `straight`.  A multiplier is a
nonnegative vector on the family with the sum one whose pairing with the flat functionals of
each correction pair is zero.  Then one correction pair makes `straight` plus its flat
functional negative on each triple of the family. -/
theorem exists_correction_forall_neg_of_forall_multiplier
    (projection : Matrix (Fin 6) (Fin 6) ℝ) (family : Finset (Finset (Fin 6)))
    (tightDir : Finset (Fin 6) → (Fin 6 → ℝ)) (straight : Finset (Fin 6) → ℝ)
    (hneg : ∀ multiplier : Finset (Fin 6) → ℝ,
      (∀ triple ∈ family, 0 ≤ multiplier triple) →
      ∑ triple ∈ family, multiplier triple = 1 →
      (∀ (correction : Matrix (Fin 6) (Fin 6) ℝ) (weightCorr : Fin 6 → ℝ),
        correctionᵀ = -correction → ∑ atomIndex : Fin 6, weightCorr atomIndex = 0 →
        ∑ triple ∈ family, multiplier triple
          * chartFlatFunctional projection correction weightCorr (tightDir triple) = 0) →
      ∑ triple ∈ family, multiplier triple * straight triple < 0) :
    ∃ (correction : Matrix (Fin 6) (Fin 6) ℝ) (weightCorr : Fin 6 → ℝ),
      correctionᵀ = -correction
        ∧ (∑ atomIndex : Fin 6, weightCorr atomIndex = 0)
        ∧ ∀ triple ∈ family,
            straight triple
              + chartFlatFunctional projection correction weightCorr (tightDir triple) < 0 := by
  classical
  have hsubtype : ∀ coeff : {triple : Finset (Fin 6) // triple ∈ family} → ℝ,
      (∀ index, 0 ≤ coeff index) → ∑ index, coeff index = 1 →
      (∀ pair : chartCorrectionPairs,
        ∑ index, coeff index * chartFlatMap projection family tightDir pair index = 0) →
      ∑ index : {triple : Finset (Fin 6) // triple ∈ family}, coeff index * straight index.1
        < 0 := by
    intro coeff hnonneg hsum hzero
    have hresult := hneg
      (fun triple => if hmem : triple ∈ family then coeff ⟨triple, hmem⟩ else 0)
      (fun triple hmem => by
        show 0 ≤ (if hmem : triple ∈ family then coeff ⟨triple, hmem⟩ else 0)
        rw [dite_eq_left hmem]
        exact hnonneg ⟨triple, hmem⟩)
      (by
        have hone := sum_family_dite_mul_eq coeff (fun _ => (1 : ℝ))
        simp only [mul_one] at hone
        exact hone.trans hsum)
      (fun correction weightCorr hskew hcorrSum =>
        (sum_family_dite_mul_eq coeff
          (fun triple => chartFlatFunctional projection correction weightCorr
            (tightDir triple))).trans
          (hzero ⟨(correction, weightCorr), ⟨hskew, hcorrSum⟩⟩))
    exact lt_of_eq_of_lt (sum_family_dite_mul_eq coeff straight).symm hresult
  obtain ⟨pair, hpair⟩ := exists_forall_add_lt_zero_of_forall_multiplier
    (chartFlatMap projection family tightDir)
    (fun index : {triple : Finset (Fin 6) // triple ∈ family} => straight index.1) hsubtype
  exact ⟨(pair : Matrix (Fin 6) (Fin 6) ℝ × (Fin 6 → ℝ)).1,
    (pair : Matrix (Fin 6) (Fin 6) ℝ × (Fin 6 → ℝ)).2, pair.2.1, pair.2.2,
    fun triple hmem => hpair ⟨triple, hmem⟩⟩

/-- **A CORRECTION GIVES A NEGATIVE AVERAGE FOR EACH MULTIPLIER.**  This is the converse of
`Gtz.exists_correction_forall_neg_of_forall_multiplier` for one multiplier and one shift
vector.  If the multiplier is nonnegative with the sum one and its pairing with the shift is
zero, a negative sum of `straight` and the shift on each triple gives a negative pairing with
`straight`. -/
theorem sum_multiplier_mul_neg_of_shift {family : Finset (Finset (Fin 6))}
    {multiplier straight shift : Finset (Fin 6) → ℝ}
    (hnonneg : ∀ triple ∈ family, 0 ≤ multiplier triple)
    (hsum : ∑ triple ∈ family, multiplier triple = 1)
    (hzero : ∑ triple ∈ family, multiplier triple * shift triple = 0)
    (hdescends : ∀ triple ∈ family, straight triple + shift triple < 0) :
    ∑ triple ∈ family, multiplier triple * straight triple < 0 := by
  obtain ⟨base, hbase, hbasePos⟩ : ∃ triple ∈ family, 0 < multiplier triple := by
    by_contra hall
    simp only [not_exists, not_and, not_lt] at hall
    have hsumZero : ∑ triple ∈ family, multiplier triple = 0 :=
      Finset.sum_eq_zero fun triple hmem => le_antisymm (hall triple hmem) (hnonneg triple hmem)
    rw [hsum] at hsumZero
    exact one_ne_zero hsumZero
  have hsplit : ∑ triple ∈ family, multiplier triple * straight triple
      = ∑ triple ∈ family, multiplier triple * (straight triple + shift triple) := by
    have hadd : ∑ triple ∈ family, multiplier triple * (straight triple + shift triple)
        = ∑ triple ∈ family, multiplier triple * straight triple
          + ∑ triple ∈ family, multiplier triple * shift triple := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun triple _ => by ring
    rw [hadd, hzero, add_zero]
  rw [hsplit]
  calc ∑ triple ∈ family, multiplier triple * (straight triple + shift triple)
      < ∑ triple ∈ family, (0 : ℝ) :=
        Finset.sum_lt_sum
          (fun triple hmem => mul_nonpos_of_nonneg_of_nonpos (hnonneg triple hmem)
            (hdescends triple hmem).le)
          ⟨base, hbase, mul_neg_of_pos_of_neg hbasePos (hdescends base hbase)⟩
    _ = 0 := Finset.sum_const_zero

/-- **THE THEOREM OF GORDAN FOR THE FLAT MAP.**  A correction pair that makes `straight` plus
its flat functional negative on each triple of the family exists if and only if each multiplier
of the flat functionals has a negative pairing with `straight`. -/
theorem exists_correction_forall_neg_iff_forall_multiplier
    (projection : Matrix (Fin 6) (Fin 6) ℝ) (family : Finset (Finset (Fin 6)))
    (tightDir : Finset (Fin 6) → (Fin 6 → ℝ)) (straight : Finset (Fin 6) → ℝ) :
    (∃ (correction : Matrix (Fin 6) (Fin 6) ℝ) (weightCorr : Fin 6 → ℝ),
      correctionᵀ = -correction
        ∧ (∑ atomIndex : Fin 6, weightCorr atomIndex = 0)
        ∧ ∀ triple ∈ family,
            straight triple
              + chartFlatFunctional projection correction weightCorr (tightDir triple) < 0)
      ↔ ∀ multiplier : Finset (Fin 6) → ℝ,
        (∀ triple ∈ family, 0 ≤ multiplier triple) →
        ∑ triple ∈ family, multiplier triple = 1 →
        (∀ (correction : Matrix (Fin 6) (Fin 6) ℝ) (weightCorr : Fin 6 → ℝ),
          correctionᵀ = -correction → ∑ atomIndex : Fin 6, weightCorr atomIndex = 0 →
          ∑ triple ∈ family, multiplier triple
            * chartFlatFunctional projection correction weightCorr (tightDir triple) = 0) →
        ∑ triple ∈ family, multiplier triple * straight triple < 0 := by
  constructor
  · rintro ⟨correction, weightCorr, hskew, hcorrSum, hdescends⟩ multiplier hnonneg hsum hzero
    exact sum_multiplier_mul_neg_of_shift hnonneg hsum (hzero correction weightCorr hskew hcorrSum)
      hdescends
  · exact exists_correction_forall_neg_of_forall_multiplier projection family tightDir straight

/-- **THE CERTIFICATE FROM A NEGATIVE AVERAGE FOR EACH MULTIPLIER.**  Take a flat direction with
its test vectors at a crux.  If each multiplier of the flat functionals has a negative average
of the straight second coefficients, the crux has a second-order descent certificate.  There is
no hypothesis on the number of the argmax triples and no uniqueness hypothesis. -/
theorem nonempty_secondOrderDescentCertificate_of_forall_multiplier_neg_average
    (crux : SixThreeCrux)
    {skew : Matrix (Fin 6) (Fin 6) ℝ} (hskew : skewᵀ = -skew)
    {weightDir : Fin 6 → ℝ} (hdirSum : ∑ atomIndex : Fin 6, weightDir atomIndex = 0)
    {tightDir testVec : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hsupport : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      ∀ atomIndex : Fin 6, atomIndex ∉ triple → testVec triple atomIndex = 0)
    (hflat : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      chartFlatFunctional (chartPointOfDesign crux.design).chart skew weightDir
        (tightDir triple) = 0)
    (hneg : ∀ multiplier : Finset (Fin 6) → ℝ,
      (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design), 0 ≤ multiplier triple) →
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design), multiplier triple = 1 →
      (∀ (correction : Matrix (Fin 6) (Fin 6) ℝ) (weightCorr : Fin 6 → ℝ),
        correctionᵀ = -correction → ∑ atomIndex : Fin 6, weightCorr atomIndex = 0 →
        ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design), multiplier triple
          * chartFlatFunctional (chartPointOfDesign crux.design).chart correction weightCorr
            (tightDir triple) = 0) →
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * straightSecondCoefficient (chartPointOfDesign crux.design) skew
          weightDir (tightDir triple) (testVec triple) < 0) :
    Nonempty (SecondOrderDescentCertificate crux) := by
  obtain ⟨correction, weightCorr, hcorrSkew, hcorrSum, hdescends⟩ :=
    exists_correction_forall_neg_of_forall_multiplier (chartPointOfDesign crux.design).chart
      (chartArgmaxFamily (chartPointOfDesign crux.design)) tightDir
      (fun triple => straightSecondCoefficient (chartPointOfDesign crux.design) skew weightDir
        (tightDir triple) (testVec triple)) hneg
  refine ⟨⟨skew, hskew, correction, hcorrSkew, weightDir, hdirSum, weightCorr, hcorrSum,
    tightDir, htight, testVec, hsupport, hflat, fun triple hmem => ?_⟩⟩
  rw [rayleighCoefficientTwo_eq_straight_add_flat]
  exact hdescends triple hmem

/-- **THE GORDAN DESCENT THEOREM.**  Take a flat direction with its test vectors at a crux.  If
each multiplier of the flat functionals has a negative average of the straight second
coefficients, the crux is a contradiction.  A multiplier is a nonnegative vector on the argmax
family with the sum one whose pairing with the flat functionals of each correction pair is
zero.  There is no hypothesis on the number of the argmax triples and no uniqueness
hypothesis. -/
theorem SixThreeCrux.false_of_forall_multiplier_neg_average (crux : SixThreeCrux)
    {skew : Matrix (Fin 6) (Fin 6) ℝ} (hskew : skewᵀ = -skew)
    {weightDir : Fin 6 → ℝ} (hdirSum : ∑ atomIndex : Fin 6, weightDir atomIndex = 0)
    {tightDir testVec : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hsupport : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      ∀ atomIndex : Fin 6, atomIndex ∉ triple → testVec triple atomIndex = 0)
    (hflat : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      chartFlatFunctional (chartPointOfDesign crux.design).chart skew weightDir
        (tightDir triple) = 0)
    (hneg : ∀ multiplier : Finset (Fin 6) → ℝ,
      (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design), 0 ≤ multiplier triple) →
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design), multiplier triple = 1 →
      (∀ (correction : Matrix (Fin 6) (Fin 6) ℝ) (weightCorr : Fin 6 → ℝ),
        correctionᵀ = -correction → ∑ atomIndex : Fin 6, weightCorr atomIndex = 0 →
        ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design), multiplier triple
          * chartFlatFunctional (chartPointOfDesign crux.design).chart correction weightCorr
            (tightDir triple) = 0) →
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * straightSecondCoefficient (chartPointOfDesign crux.design) skew
          weightDir (tightDir triple) (testVec triple) < 0) :
    False :=
  (nonempty_secondOrderDescentCertificate_of_forall_multiplier_neg_average crux hskew hdirSum
    htight hsupport hflat hneg).elim crux.false_of_secondOrderDescentCertificate

/-! ## 3. The annihilation condition -/

/-- **THE MULTIPLIERS ARE THE COMMUTING ASSEMBLIES WITH A CONSTANT DIAGONAL.**  The pairing of a
coefficient vector with the flat functionals is zero on each correction pair if and only if its
assembly matrix commutes with the chart and has a constant diagonal.  A correction pair is a
skew matrix and a weight correction with the sum zero. -/
theorem forall_correction_sum_eq_zero_iff (family : Finset (Finset (Fin 6)))
    (coeff : Finset (Fin 6) → ℝ) (tightDir : Finset (Fin 6) → (Fin 6 → ℝ))
    {projection : Matrix (Fin 6) (Fin 6) ℝ} (hsymmetric : projectionᵀ = projection) :
    (∀ (correction : Matrix (Fin 6) (Fin 6) ℝ) (weightCorr : Fin 6 → ℝ),
      correctionᵀ = -correction → ∑ atomIndex : Fin 6, weightCorr atomIndex = 0 →
      ∑ triple ∈ family, coeff triple
        * chartFlatFunctional projection correction weightCorr (tightDir triple) = 0)
      ↔ (projection * chartAssemblyMatrix family coeff tightDir
          = chartAssemblyMatrix family coeff tightDir * projection
        ∧ ∀ firstAtom secondAtom : Fin 6,
            chartAssemblyMatrix family coeff tightDir firstAtom firstAtom
              = chartAssemblyMatrix family coeff tightDir secondAtom secondAtom) := by
  constructor
  · intro hzero
    exact ⟨commute_of_annihilates family coeff tightDir hsymmetric
        (fun skew hskew => hzero skew 0 hskew (by simp)),
      constant_diagonal_of_annihilates family coeff tightDir projection
        (fun weightDir hsum =>
          hzero 0 weightDir (by rw [Matrix.transpose_zero, neg_zero]) hsum)⟩
  · rintro ⟨hcommute, hconst⟩ correction weightCorr _ hcorrSum
    have htrace : Matrix.trace ((correction * projection - projection * correction)
        * chartAssemblyMatrix family coeff tightDir) = 0 := by
      rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.mul_assoc, Matrix.mul_assoc, hcommute,
        ← Matrix.mul_assoc correction,
        Matrix.trace_mul_comm projection (correction * chartAssemblyMatrix family coeff tightDir),
        sub_self]
    have hdiag : ∑ atomIndex : Fin 6,
        weightCorr atomIndex * chartAssemblyMatrix family coeff tightDir atomIndex atomIndex
        = 0 := by
      rw [Finset.sum_congr rfl fun atomIndex _ => by rw [hconst atomIndex 0], ← Finset.sum_mul,
        hcorrSum, zero_mul]
    rw [sum_coeff_mul_chartFlatFunctional_eq, htrace, hdiag, mul_zero, sub_zero]

/-- **THE ANNIHILATION CONDITION WITH THE DIAGONAL AS A SUM.**  The pairing of a coefficient
vector with the flat functionals is zero on each correction pair if and only if its assembly
matrix commutes with the chart and the sum `Σ_T c_T y_{T,a}²` is the same at each label `a`. -/
theorem forall_correction_sum_eq_zero_iff_sum_sq (family : Finset (Finset (Fin 6)))
    (coeff : Finset (Fin 6) → ℝ) (tightDir : Finset (Fin 6) → (Fin 6 → ℝ))
    {projection : Matrix (Fin 6) (Fin 6) ℝ} (hsymmetric : projectionᵀ = projection) :
    (∀ (correction : Matrix (Fin 6) (Fin 6) ℝ) (weightCorr : Fin 6 → ℝ),
      correctionᵀ = -correction → ∑ atomIndex : Fin 6, weightCorr atomIndex = 0 →
      ∑ triple ∈ family, coeff triple
        * chartFlatFunctional projection correction weightCorr (tightDir triple) = 0)
      ↔ (projection * chartAssemblyMatrix family coeff tightDir
          = chartAssemblyMatrix family coeff tightDir * projection
        ∧ ∀ firstAtom secondAtom : Fin 6,
            ∑ triple ∈ family, coeff triple * tightDir triple firstAtom ^ 2
              = ∑ triple ∈ family, coeff triple * tightDir triple secondAtom ^ 2) := by
  rw [forall_correction_sum_eq_zero_iff family coeff tightDir hsymmetric]
  simp only [chartAssemblyMatrix_diagonal_eq]

/-- **THE CONSTANT OF THE DIAGONAL IS ONE SIXTH.**  For unit tight vectors and a coefficient
vector with the sum one, a constant assembly diagonal has the value one sixth. -/
theorem assembly_diagonal_eq_inv_six_of_const {family : Finset (Finset (Fin 6))}
    {coeff : Finset (Fin 6) → ℝ} {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (hunit : ∀ triple ∈ family, tightDir triple ⬝ᵥ tightDir triple = 1)
    (hsum : ∑ triple ∈ family, coeff triple = 1)
    (hconst : ∀ firstAtom secondAtom : Fin 6,
      chartAssemblyMatrix family coeff tightDir firstAtom firstAtom
        = chartAssemblyMatrix family coeff tightDir secondAtom secondAtom)
    (atomIndex : Fin 6) :
    ∑ triple ∈ family, coeff triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹ := by
  have htrace : ∑ other : Fin 6, chartAssemblyMatrix family coeff tightDir other other = 1 := by
    rw [Finset.sum_congr rfl fun other _ => chartAssemblyMatrix_diagonal_eq family coeff tightDir
      other, Finset.sum_comm, ← hsum]
    refine Finset.sum_congr rfl fun triple hmem => ?_
    have hnorm : ∑ other : Fin 6, tightDir triple other ^ 2 = 1 := by
      rw [← hunit triple hmem, dotProduct]
      exact Finset.sum_congr rfl fun other _ => by ring
    rw [← Finset.mul_sum, hnorm, mul_one]
  have hall : ∑ other : Fin 6, chartAssemblyMatrix family coeff tightDir other other
      = 6 * chartAssemblyMatrix family coeff tightDir atomIndex atomIndex := by
    rw [Finset.sum_congr rfl fun other _ => hconst other atomIndex, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  rw [← chartAssemblyMatrix_diagonal_eq]
  have hsix : 6 * chartAssemblyMatrix family coeff tightDir atomIndex atomIndex = 1 := by
    rw [← hall, htrace]
  have hvalue : chartAssemblyMatrix family coeff tightDir atomIndex atomIndex = 1 / 6 := by
    linarith
  rw [hvalue]
  norm_num

/-- **THE GORDAN DESCENT THEOREM WITH THE ASSEMBLY PACKAGE.**  Take a flat direction with its test
vectors at a crux.  Let each multiplier with the assembly package have a negative average of the
straight second coefficients.  The package is: the assembly diagonal one sixth, nonnegative
entries, the sum one, and the commutation of the assembly with the chart.  Then the crux is a
contradiction.  Each multiplier of the flat functionals has this package. -/
theorem SixThreeCrux.false_of_forall_packageMultiplier_neg_average (crux : SixThreeCrux)
    {skew : Matrix (Fin 6) (Fin 6) ℝ} (hskew : skewᵀ = -skew)
    {weightDir : Fin 6 → ℝ} (hdirSum : ∑ atomIndex : Fin 6, weightDir atomIndex = 0)
    {tightDir testVec : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hsupport : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      ∀ atomIndex : Fin 6, atomIndex ∉ triple → testVec triple atomIndex = 0)
    (hflat : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      chartFlatFunctional (chartPointOfDesign crux.design).chart skew weightDir
        (tightDir triple) = 0)
    (hneg : ∀ multiplier : Finset (Fin 6) → ℝ,
      (∀ atomIndex : Fin 6,
        ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
          multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹) →
      (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design), 0 ≤ multiplier triple) →
      (∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design), multiplier triple = 1) →
      ((chartPointOfDesign crux.design).chart
          * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design))
            multiplier tightDir
        = chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design))
            multiplier tightDir * (chartPointOfDesign crux.design).chart) →
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * straightSecondCoefficient (chartPointOfDesign crux.design) skew
          weightDir (tightDir triple) (testVec triple) < 0) :
    False := by
  refine crux.false_of_forall_multiplier_neg_average hskew hdirSum htight hsupport hflat
    fun multiplier hnonneg hmulSum hzero => ?_
  obtain ⟨hcommute, hconst⟩ := (forall_correction_sum_eq_zero_iff
    (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier tightDir
    (chartPointOfDesign crux.design).isSymmetric).mp hzero
  exact hneg multiplier
    (assembly_diagonal_eq_inv_six_of_const (fun triple hmem => (htight triple hmem).isUnit)
      hmulSum hconst)
    hnonneg hmulSum hcommute

/-! ## 3b. The Gordan descent theorem on the critical cone

The certificate of the kernel needs a direction that is flat on each argmax triple.  A triple
with a negative first coefficient goes below the value at the first order, and its second
coefficient has no effect.  The descent lemma of this section permits such triples.  The Gordan
descent theorem then holds for each direction with no positive first coefficient.  The
multipliers are the same: each multiplier is zero at a triple with a negative first
coefficient. -/

/-- **THE RAYLEIGH FUNCTION OF AN ACTIVE BLOCK WITH ITS FIRST COEFFICIENT.**  With the zeroth
coefficient zero, the Rayleigh function of the moved test vector along the composed curve is at
most `s` times the first coefficient, plus `s²` times the second coefficient, plus `|s|³` times
the tail cap.  This is `Gtz.rayleigh_le_of_coefficients` without the hypothesis on the first
coefficient. -/
theorem rayleigh_le_of_coefficientZero {size : ℕ}
    {skew correction projection : Matrix (Fin size) (Fin size) ℝ}
    {weight weightDir weightCorr : Fin size → ℝ} {value : ℝ}
    (hskew : skewᵀ = -skew) (hcorrection : correctionᵀ = -correction)
    (hsymmetric : projectionᵀ = projection) (hidempotent : projection * projection = projection)
    {step : ℝ} (hstep : |step| ≤ 1) {tightVec testVec : Fin size → ℝ}
    (hzero : rayleighCoefficientZero (chartShiftedGap projection weight value) tightVec = 0) :
    (tightVec + step • testVec)
        ⬝ᵥ (chartStationaryGap (chartSecondOrderCurve step skew correction projection)
          (chartSecondOrderWeight step weight weightDir weightCorr)
            *ᵥ (tightVec + step • testVec))
        - value * ((tightVec + step • testVec) ⬝ᵥ (tightVec + step • testVec))
      ≤ step * rayleighCoefficientOne (chartShiftedGap projection weight value)
          (chartSlopeMatrix projection skew weightDir) tightVec testVec
        + step ^ 2 * rayleighCoefficientTwo (chartShiftedGap projection weight value)
          (chartSlopeMatrix projection skew weightDir)
          (chartCurvatureMatrix projection skew correction weightCorr) tightVec testVec
        + |step| ^ 3
          * chartActiveTailCap projection skew correction weightDir weightCorr tightVec
            testVec := by
  have hmodel := rayleigh_sub_model_eq projection skew correction weight weightDir weightCorr value
    step (tightVec + step • testVec)
  have hexpand := rayleighPolynomial_expand (chartShiftedGap projection weight value)
    (chartSlopeMatrix projection skew weightDir)
    (chartCurvatureMatrix projection skew correction weightCorr) tightVec testVec step
  have hremainder := abs_chartSecondOrderCurve_form_sub_le hskew hcorrection hsymmetric
    hidempotent hstep (tightVec + step • testVec)
  have hlength := add_smul_dotProduct_self_le tightVec testVec hstep
  have hcapNonneg := chartSecondOrderCap_nonneg skew correction
  have hcubeNonneg : 0 ≤ |step| ^ 3 := pow_nonneg (abs_nonneg step) 3
  have hremainderScaled : chartSecondOrderCap skew correction * |step| ^ 3
        * ((tightVec + step • testVec) ⬝ᵥ (tightVec + step • testVec))
      ≤ |step| ^ 3 * (chartSecondOrderCap skew correction
          * (2 * (tightVec ⬝ᵥ tightVec) + 2 * (testVec ⬝ᵥ testVec))) := by
    have hscaled := mul_le_mul_of_nonneg_left hlength (mul_nonneg hcapNonneg hcubeNonneg)
    linarith
  have htail := abs_rayleighPolynomial_tail_le hstep
    (rayleighCoefficientZero (chartShiftedGap projection weight value) tightVec)
    (rayleighCoefficientOne (chartShiftedGap projection weight value)
      (chartSlopeMatrix projection skew weightDir) tightVec testVec)
    (rayleighCoefficientTwo (chartShiftedGap projection weight value)
      (chartSlopeMatrix projection skew weightDir)
      (chartCurvatureMatrix projection skew correction weightCorr) tightVec testVec)
    (rayleighCoefficientThree (chartSlopeMatrix projection skew weightDir)
      (chartCurvatureMatrix projection skew correction weightCorr) tightVec testVec)
    (rayleighCoefficientFour (chartCurvatureMatrix projection skew correction weightCorr) testVec)
  rw [hzero] at hexpand htail
  rw [chartActiveTailCap]
  rw [abs_le] at hremainder htail
  nlinarith [hremainder.2, htail.2, hmodel, hexpand, hremainderScaled]

/-- **ONE ACTIVE BLOCK DESCENDS WITH NO POSITIVE FIRST COEFFICIENT.**  Let the zeroth coefficient
be zero.  Let the first coefficient be zero with a negative second coefficient, or let the first
coefficient be negative.  For a positive step at most one and at most the larger of the two
thresholds of the block, the Rayleigh function of the moved test vector is negative. -/
theorem rayleigh_neg_of_slope_nonpos_of_step_le {size : ℕ}
    {skew correction projection : Matrix (Fin size) (Fin size) ℝ}
    {weight weightDir weightCorr : Fin size → ℝ} {value : ℝ}
    (hskew : skewᵀ = -skew) (hcorrection : correctionᵀ = -correction)
    (hsymmetric : projectionᵀ = projection) (hidempotent : projection * projection = projection)
    {step : ℝ} (hstepPos : 0 < step) (hstepLeOne : step ≤ 1) {tightVec testVec : Fin size → ℝ}
    (hzero : rayleighCoefficientZero (chartShiftedGap projection weight value) tightVec = 0)
    (hcases : (rayleighCoefficientOne (chartShiftedGap projection weight value)
          (chartSlopeMatrix projection skew weightDir) tightVec testVec = 0
        ∧ rayleighCoefficientTwo (chartShiftedGap projection weight value)
          (chartSlopeMatrix projection skew weightDir)
          (chartCurvatureMatrix projection skew correction weightCorr) tightVec testVec < 0)
      ∨ rayleighCoefficientOne (chartShiftedGap projection weight value)
          (chartSlopeMatrix projection skew weightDir) tightVec testVec < 0)
    (hstep : step ≤ max
      (-rayleighCoefficientOne (chartShiftedGap projection weight value)
          (chartSlopeMatrix projection skew weightDir) tightVec testVec
        / (|rayleighCoefficientTwo (chartShiftedGap projection weight value)
            (chartSlopeMatrix projection skew weightDir)
            (chartCurvatureMatrix projection skew correction weightCorr) tightVec testVec|
          + chartActiveTailCap projection skew correction weightDir weightCorr tightVec testVec
          + 1))
      (-rayleighCoefficientTwo (chartShiftedGap projection weight value)
          (chartSlopeMatrix projection skew weightDir)
          (chartCurvatureMatrix projection skew correction weightCorr) tightVec testVec
        / (chartActiveTailCap projection skew correction weightDir weightCorr tightVec testVec
          + 1))) :
    (tightVec + step • testVec)
        ⬝ᵥ (chartStationaryGap (chartSecondOrderCurve step skew correction projection)
          (chartSecondOrderWeight step weight weightDir weightCorr)
            *ᵥ (tightVec + step • testVec))
        - value * ((tightVec + step • testVec) ⬝ᵥ (tightVec + step • testVec)) < 0 := by
  have hstepAbs : |step| ≤ 1 := by rw [abs_of_pos hstepPos]; exact hstepLeOne
  have hbound := rayleigh_le_of_coefficientZero (weightDir := weightDir)
    (weightCorr := weightCorr) (testVec := testVec) hskew hcorrection hsymmetric hidempotent
    hstepAbs hzero
  rw [abs_of_pos hstepPos] at hbound
  have hcapNonneg := chartActiveTailCap_nonneg projection skew correction weightDir weightCorr
    tightVec testVec
  set coeffOne := rayleighCoefficientOne (chartShiftedGap projection weight value)
    (chartSlopeMatrix projection skew weightDir) tightVec testVec with hcoeffOne
  set coeffTwo := rayleighCoefficientTwo (chartShiftedGap projection weight value)
    (chartSlopeMatrix projection skew weightDir)
    (chartCurvatureMatrix projection skew correction weightCorr) tightVec testVec with hcoeffTwo
  set cap := chartActiveTailCap projection skew correction weightDir weightCorr tightVec testVec
    with hcap
  have hcoeffOneNonpos : coeffOne ≤ 0 := by
    rcases hcases with ⟨hflat, -⟩ | hneg
    · exact hflat.le
    · exact hneg.le
  have hslopeTerm : step * coeffOne ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hstepPos.le hcoeffOneNonpos
  rcases le_max_iff.mp hstep with hfirst | hsecond
  · -- the first threshold is positive, so the first coefficient is negative
    have hdenomPos : 0 < |coeffTwo| + cap + 1 := by
      have habs := abs_nonneg coeffTwo
      linarith
    have hcoeffOneNeg : coeffOne < 0 := by
      by_contra hnot
      have hthreshold : -coeffOne / (|coeffTwo| + cap + 1) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) hdenomPos.le
      linarith
    have hspend := mul_lt_of_le_div_add_one (neg_pos.mpr hcoeffOneNeg)
      (add_nonneg (abs_nonneg coeffTwo) hcapNonneg) hstepPos.le hfirst
    have hsecondTerm : step ^ 2 * coeffTwo ≤ step ^ 2 * |coeffTwo| :=
      mul_le_mul_of_nonneg_left (le_abs_self coeffTwo) (sq_nonneg step)
    have hcube : step ^ 3 ≤ step ^ 2 := by
      have hfactor := mul_nonneg (sq_nonneg step) (sub_nonneg.mpr hstepLeOne)
      nlinarith [hfactor]
    have hthirdTerm : step ^ 3 * cap ≤ step ^ 2 * cap :=
      mul_le_mul_of_nonneg_right hcube hcapNonneg
    have hinner : coeffOne + step * (|coeffTwo| + cap) < 0 := by linarith
    have hproduct := mul_neg_of_pos_of_neg hstepPos hinner
    nlinarith [hbound, hsecondTerm, hthirdTerm, hproduct]
  · -- the second threshold is positive, so the second coefficient is negative
    have hdenomPos : 0 < cap + 1 := by linarith
    have hcoeffTwoNeg : coeffTwo < 0 := by
      by_contra hnot
      have hthreshold : -coeffTwo / (cap + 1) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) hdenomPos.le
      linarith
    have hspend := mul_lt_of_le_div_add_one (neg_pos.mpr hcoeffTwoNeg) hcapNonneg hstepPos.le
      hsecond
    have hinner : coeffTwo + step * cap < 0 := by linarith
    have hproduct := mul_neg_of_pos_of_neg (pow_pos hstepPos 2) hinner
    nlinarith [hbound, hproduct, hslopeTerm]

/-- **THE SECOND-ORDER DESCENT LEMMA ON THE CRITICAL CONE.**  This is
`Gtz.exists_chartSecondOrderCurve_descent` with a weaker hypothesis on the active blocks.  Each
active block has a zero first coefficient and a negative second coefficient, or a negative first
coefficient.  Then some positive step along the composed curve gives a constraint point at which
no block dominates at the value. -/
theorem exists_chartSecondOrderCurve_descent_of_slope_nonpos {size rank : ℕ}
    {activeIndex : Type*}
    {projection skew correction : Matrix (Fin size) (Fin size) ℝ}
    {weight weightDir weightCorr : Fin size → ℝ} {value : ℝ}
    {activeSet : Finset activeIndex} {activeSubset : activeIndex → Finset (Fin size)}
    {tightDir testVec : activeIndex → (Fin size → ℝ)}
    (hsymmetric : projectionᵀ = projection) (hidempotent : projection * projection = projection)
    (hweightPos : ∀ atomIndex : Fin size, 0 < weight atomIndex)
    (hskew : skewᵀ = -skew) (hcorrection : correctionᵀ = -correction)
    (hdirSum : ∑ atomIndex : Fin size, weightDir atomIndex = 0)
    (hcorrSum : ∑ atomIndex : Fin size, weightCorr atomIndex = 0)
    (hinactive : IsChartInactiveStrict rank projection weight value activeSet activeSubset)
    (htight : ∀ activeLabel ∈ activeSet,
      IsChartTightDirection projection weight value (activeSubset activeLabel)
        (tightDir activeLabel))
    (hsupport : ∀ activeLabel ∈ activeSet, ∀ atomIndex : Fin size,
      atomIndex ∉ activeSubset activeLabel → testVec activeLabel atomIndex = 0)
    (hslope : ∀ activeLabel ∈ activeSet,
      (tightDir activeLabel
          ⬝ᵥ (chartSlopeMatrix projection skew weightDir *ᵥ tightDir activeLabel) = 0
        ∧ rayleighCoefficientTwo (chartShiftedGap projection weight value)
          (chartSlopeMatrix projection skew weightDir)
          (chartCurvatureMatrix projection skew correction weightCorr)
          (tightDir activeLabel) (testVec activeLabel) < 0)
      ∨ tightDir activeLabel
          ⬝ᵥ (chartSlopeMatrix projection skew weightDir *ᵥ tightDir activeLabel) < 0) :
    ∃ step : ℝ, 0 < step
      ∧ (chartSecondOrderCurve step skew correction projection)ᵀ
          = chartSecondOrderCurve step skew correction projection
      ∧ chartSecondOrderCurve step skew correction projection
          * chartSecondOrderCurve step skew correction projection
          = chartSecondOrderCurve step skew correction projection
      ∧ Matrix.trace (chartSecondOrderCurve step skew correction projection)
          = Matrix.trace projection
      ∧ (∀ atomIndex : Fin size,
          0 < chartSecondOrderWeight step weight weightDir weightCorr atomIndex)
      ∧ (∑ atomIndex : Fin size, chartSecondOrderWeight step weight weightDir weightCorr atomIndex)
          = ∑ atomIndex : Fin size, weight atomIndex
      ∧ ¬ HasChartDominatingSubsetAtValue rank
            (chartSecondOrderCurve step skew correction projection)
            (chartSecondOrderWeight step weight weightDir weightCorr) value := by
  classical
  -- the first coefficient of an active block is the slope form of its tight direction
  have hone : ∀ activeLabel ∈ activeSet,
      rayleighCoefficientOne (chartShiftedGap projection weight value)
          (chartSlopeMatrix projection skew weightDir) (tightDir activeLabel)
          (testVec activeLabel)
        = tightDir activeLabel
          ⬝ᵥ (chartSlopeMatrix projection skew weightDir *ᵥ tightDir activeLabel) :=
    fun activeLabel hmem => rayleighCoefficientOne_eq_of_isChartTightDirection
      (slope := chartSlopeMatrix projection skew weightDir) hsymmetric (htight activeLabel hmem)
      (hsupport activeLabel hmem)
  have hcases : ∀ activeLabel ∈ activeSet,
      (rayleighCoefficientOne (chartShiftedGap projection weight value)
            (chartSlopeMatrix projection skew weightDir) (tightDir activeLabel)
            (testVec activeLabel) = 0
          ∧ rayleighCoefficientTwo (chartShiftedGap projection weight value)
            (chartSlopeMatrix projection skew weightDir)
            (chartCurvatureMatrix projection skew correction weightCorr)
            (tightDir activeLabel) (testVec activeLabel) < 0)
        ∨ rayleighCoefficientOne (chartShiftedGap projection weight value)
            (chartSlopeMatrix projection skew weightDir) (tightDir activeLabel)
            (testVec activeLabel) < 0 := by
    intro activeLabel hmem
    rw [hone activeLabel hmem]
    exact hslope activeLabel hmem
  obtain ⟨activeFloor, hactiveFloorPos, hactiveFloor⟩ :=
    exists_pos_le_forall_mem activeSet
      (fun activeLabel => max
        (-rayleighCoefficientOne (chartShiftedGap projection weight value)
            (chartSlopeMatrix projection skew weightDir) (tightDir activeLabel)
            (testVec activeLabel)
          / (|rayleighCoefficientTwo (chartShiftedGap projection weight value)
              (chartSlopeMatrix projection skew weightDir)
              (chartCurvatureMatrix projection skew correction weightCorr)
              (tightDir activeLabel) (testVec activeLabel)|
            + chartActiveTailCap projection skew correction weightDir weightCorr
              (tightDir activeLabel) (testVec activeLabel) + 1))
        (-rayleighCoefficientTwo (chartShiftedGap projection weight value)
            (chartSlopeMatrix projection skew weightDir)
            (chartCurvatureMatrix projection skew correction weightCorr)
            (tightDir activeLabel) (testVec activeLabel)
          / (chartActiveTailCap projection skew correction weightDir weightCorr
              (tightDir activeLabel) (testVec activeLabel) + 1)))
      (fun activeLabel hmem => by
        have hcapNonneg := chartActiveTailCap_nonneg projection skew correction weightDir
          weightCorr (tightDir activeLabel) (testVec activeLabel)
        have habs := abs_nonneg (rayleighCoefficientTwo (chartShiftedGap projection weight value)
          (chartSlopeMatrix projection skew weightDir)
          (chartCurvatureMatrix projection skew correction weightCorr)
          (tightDir activeLabel) (testVec activeLabel))
        rcases hcases activeLabel hmem with ⟨-, hneg⟩ | hneg
        · exact lt_max_of_lt_right (div_pos (neg_pos.mpr hneg) (by linarith))
        · exact lt_max_of_lt_left (div_pos (neg_pos.mpr hneg) (by linarith)))
  have hmarginExists : ∀ chosenSubset : Finset (Fin size), ∃ margin : ℝ, 0 < margin
      ∧ (chosenSubset.card = rank →
          (∃ activeLabel ∈ activeSet, activeSubset activeLabel = chosenSubset)
          ∨ ∃ probe : Fin size → ℝ, probe ⬝ᵥ probe = 1
              ∧ (∀ atomIndex : Fin size, atomIndex ∉ chosenSubset → probe atomIndex = 0)
              ∧ probe ⬝ᵥ (chartStationaryGap projection weight *ᵥ probe) ≤ value - margin) := by
    intro chosenSubset
    by_cases hcard : chosenSubset.card = rank
    · rcases hinactive chosenSubset hcard with hactive | ⟨probe, hunit, hprobeSupport, hstrict⟩
      · exact ⟨1, one_pos, fun _ => Or.inl hactive⟩
      · exact ⟨value - probe ⬝ᵥ (chartStationaryGap projection weight *ᵥ probe), by linarith,
          fun _ => Or.inr ⟨probe, hunit, hprobeSupport, by linarith⟩⟩
    · exact ⟨1, one_pos, fun hcontradiction => absurd hcontradiction hcard⟩
  choose margin hmarginPos hmargin using hmarginExists
  obtain ⟨gapFloor, hgapFloorPos, hgapFloor⟩ :=
    exists_pos_le_forall_mem (Finset.powersetCard rank (Finset.univ : Finset (Fin size)))
      margin fun chosenSubset _ => hmarginPos chosenSubset
  obtain ⟨weightFloor, hweightFloorPos, hweightFloor⟩ :=
    exists_pos_le_forall_mem (Finset.univ : Finset (Fin size)) weight
      fun atomIndex _ => hweightPos atomIndex
  have hweightCapNonneg : 0 ≤ chartWeightCap weightDir + chartWeightCap weightCorr :=
    add_nonneg (chartWeightCap_nonneg weightDir) (chartWeightCap_nonneg weightCorr)
  have hinactiveCapNonneg := chartInactiveCap_nonneg skew correction weightDir weightCorr
  set step : ℝ := min 1 (min activeFloor
    (min (gapFloor / (chartInactiveCap skew correction weightDir weightCorr + 1))
      (weightFloor / (chartWeightCap weightDir + chartWeightCap weightCorr + 1)))) with hstepDef
  have hstepPos : 0 < step := by
    rw [hstepDef]
    exact lt_min one_pos (lt_min hactiveFloorPos
      (lt_min (div_pos hgapFloorPos (by linarith)) (div_pos hweightFloorPos (by linarith))))
  have hstepLeOne : step ≤ 1 := min_le_left _ _
  have hstepActive : step ≤ activeFloor := le_trans (min_le_right _ _) (min_le_left _ _)
  have hstepGap : step ≤ gapFloor / (chartInactiveCap skew correction weightDir weightCorr + 1) :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hstepWeight : step
      ≤ weightFloor / (chartWeightCap weightDir + chartWeightCap weightCorr + 1) :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  have hstepAbs : |step| = step := abs_of_pos hstepPos
  have hstepAbsLe : |step| ≤ 1 := by rw [hstepAbs]; exact hstepLeOne
  refine ⟨step, hstepPos, transpose_chartSecondOrderCurve hsymmetric step skew correction,
    chartSecondOrderCurve_mul_self hskew hcorrection hidempotent step,
    trace_chartSecondOrderCurve hskew hcorrection step projection, ?_,
    sum_chartSecondOrderWeight_eq hdirSum hcorrSum step weight, ?_⟩
  · intro atomIndex
    refine pos_chartSecondOrderWeight hstepAbsLe atomIndex ?_
    rw [hstepAbs]
    have hfloor := hweightFloor atomIndex (Finset.mem_univ _)
    have hspend := mul_lt_of_le_div_add_one hweightFloorPos hweightCapNonneg hstepPos.le
      hstepWeight
    linarith
  · rintro ⟨chosenSubset, hcard, hdominates⟩
    rcases hmargin chosenSubset hcard with
      ⟨activeLabel, hmem, hsubsetEq⟩ | ⟨probe, hunit, hprobeSupport, hlow⟩
    · have htightDir := htight activeLabel hmem
      have hzero := rayleighCoefficientZero_eq_zero_of_isChartTightDirection htightDir
      have hfloor := hactiveFloor activeLabel hmem
      have hneg := rayleigh_neg_of_slope_nonpos_of_step_le hskew hcorrection hsymmetric
        hidempotent hstepPos hstepLeOne hzero (hcases activeLabel hmem)
        (le_trans hstepActive hfloor)
      have hmovedSupport : ∀ atomIndex : Fin size, atomIndex ∉ chosenSubset →
          (tightDir activeLabel + step • testVec activeLabel) atomIndex = 0 := by
        intro atomIndex hnotMem
        rw [← hsubsetEq] at hnotMem
        rw [Pi.add_apply, Pi.smul_apply, htightDir.hasSupport atomIndex hnotMem,
          hsupport activeLabel hmem atomIndex hnotMem, smul_zero, add_zero]
      have hdominated := hdominates _ hmovedSupport
      linarith
    · have hmarginBound := hgapFloor chosenSubset
        (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩)
      have hdrift := abs_chartSecondOrder_gap_form_sub_le_of_unit (weight := weight)
        (weightDir := weightDir) (weightCorr := weightCorr) hskew hcorrection hsymmetric
        hidempotent hstepAbsLe hunit
      rw [hstepAbs] at hdrift
      have hspend := mul_lt_of_le_div_add_one hgapFloorPos hinactiveCapNonneg hstepPos.le hstepGap
      have hstrict : probe ⬝ᵥ (chartStationaryGap (chartSecondOrderCurve step skew correction
          projection) (chartSecondOrderWeight step weight weightDir weightCorr) *ᵥ probe)
          < value := by
        rw [abs_le] at hdrift
        linarith [hdrift.2]
      exact not_chartBlockDominatesAtValue_of_probe hunit hprobeSupport hstrict hdominates

/-- **A CRUX WITH A DESCENT ON THE CRITICAL CONE IS A CONTRADICTION.**  Take a direction, a
correction, tight directions and test vectors at a crux.  Let each argmax triple have a zero flat
functional and a negative second Rayleigh coefficient, or a negative flat functional.  Then the
crux is a contradiction. -/
theorem SixThreeCrux.false_of_slope_nonpos_descent (crux : SixThreeCrux)
    {skew correction : Matrix (Fin 6) (Fin 6) ℝ} (hskew : skewᵀ = -skew)
    (hcorrSkew : correctionᵀ = -correction)
    {weightDir weightCorr : Fin 6 → ℝ}
    (hdirSum : ∑ atomIndex : Fin 6, weightDir atomIndex = 0)
    (hcorrSum : ∑ atomIndex : Fin 6, weightCorr atomIndex = 0)
    {tightDir testVec : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hsupport : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      ∀ atomIndex : Fin 6, atomIndex ∉ triple → testVec triple atomIndex = 0)
    (hslope : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      (chartFlatFunctional (chartPointOfDesign crux.design).chart skew weightDir
            (tightDir triple) = 0
        ∧ rayleighCoefficientTwo
          (chartShiftedGap (chartPointOfDesign crux.design).chart
            (chartPointOfDesign crux.design).weight
            (chartObjective (chartPointOfDesign crux.design)))
          (chartSlopeMatrix (chartPointOfDesign crux.design).chart skew weightDir)
          (chartCurvatureMatrix (chartPointOfDesign crux.design).chart skew correction
            weightCorr)
          (tightDir triple) (testVec triple) < 0)
      ∨ chartFlatFunctional (chartPointOfDesign crux.design).chart skew weightDir
          (tightDir triple) < 0) :
    False := by
  obtain ⟨step, -, hsymmetric, hidempotent, htrace, hweightPos, hweightSum, hnoDominator⟩ :=
    exists_chartSecondOrderCurve_descent_of_slope_nonpos (rank := 3)
      (activeSubset := (id : Finset (Fin 6) → Finset (Fin 6)))
      (chartPointOfDesign crux.design).isSymmetric (chartPointOfDesign crux.design).isIdempotent
      crux.weight_pos hskew hcorrSkew hdirSum hcorrSum
      (isChartInactiveStrict_chartArgmaxFamily (chartPointOfDesign crux.design))
      htight hsupport hslope
  exact hnoDominator (hasChartDominatingSubsetAtValue_of_isMin (chartPointOfDesign crux.design)
    crux.isChartMinimiser _ _ hsymmetric hidempotent htrace hweightPos hweightSum)

/-- **THE GORDAN DESCENT THEOREM ON THE CRITICAL CONE.**  Take a direction with test vectors at a
crux.  Let no argmax triple have a positive flat functional.  Let each multiplier of the flat
functionals that is zero at each triple with a negative flat functional have a negative average
of the straight second coefficients.  Then the crux is a contradiction.  The flat direction of
`Gtz.SixThreeCrux.false_of_forall_multiplier_neg_average` is a special case. -/
theorem SixThreeCrux.false_of_forall_multiplier_neg_average_of_slope_nonpos
    (crux : SixThreeCrux)
    {skew : Matrix (Fin 6) (Fin 6) ℝ} (hskew : skewᵀ = -skew)
    {weightDir : Fin 6 → ℝ} (hdirSum : ∑ atomIndex : Fin 6, weightDir atomIndex = 0)
    {tightDir testVec : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hsupport : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      ∀ atomIndex : Fin 6, atomIndex ∉ triple → testVec triple atomIndex = 0)
    (hslope : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      chartFlatFunctional (chartPointOfDesign crux.design).chart skew weightDir
        (tightDir triple) ≤ 0)
    (hneg : ∀ multiplier : Finset (Fin 6) → ℝ,
      (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design), 0 ≤ multiplier triple) →
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design), multiplier triple = 1 →
      (∀ (correction : Matrix (Fin 6) (Fin 6) ℝ) (weightCorr : Fin 6 → ℝ),
        correctionᵀ = -correction → ∑ atomIndex : Fin 6, weightCorr atomIndex = 0 →
        ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design), multiplier triple
          * chartFlatFunctional (chartPointOfDesign crux.design).chart correction weightCorr
            (tightDir triple) = 0) →
      (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        chartFlatFunctional (chartPointOfDesign crux.design).chart skew weightDir
          (tightDir triple) < 0 → multiplier triple = 0) →
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * straightSecondCoefficient (chartPointOfDesign crux.design) skew
          weightDir (tightDir triple) (testVec triple) < 0) :
    False := by
  classical
  -- the flat triples of the direction
  have hfilterSum : ∀ (coeff value : Finset (Fin 6) → ℝ),
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
          (if chartFlatFunctional (chartPointOfDesign crux.design).chart skew weightDir
              (tightDir triple) = 0 then coeff triple else 0) * value triple
        = ∑ triple ∈ (chartArgmaxFamily (chartPointOfDesign crux.design)).filter
            (fun triple => chartFlatFunctional (chartPointOfDesign crux.design).chart skew
              weightDir (tightDir triple) = 0),
          coeff triple * value triple := by
    intro coeff value
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun triple _ => ?_
    split_ifs
    · rfl
    · rw [zero_mul]
  obtain ⟨correction, weightCorr, hcorrSkew, hcorrSum, hdescends⟩ :=
    exists_correction_forall_neg_of_forall_multiplier (chartPointOfDesign crux.design).chart
      ((chartArgmaxFamily (chartPointOfDesign crux.design)).filter
        (fun triple => chartFlatFunctional (chartPointOfDesign crux.design).chart skew
          weightDir (tightDir triple) = 0)) tightDir
      (fun triple => straightSecondCoefficient (chartPointOfDesign crux.design) skew weightDir
        (tightDir triple) (testVec triple))
      (fun coeff hnonneg hsum hzero => by
        have hresult := hneg
          (fun triple => if chartFlatFunctional (chartPointOfDesign crux.design).chart skew
            weightDir (tightDir triple) = 0 then coeff triple else 0)
          (fun triple hmem => by
            show 0 ≤ (if chartFlatFunctional (chartPointOfDesign crux.design).chart skew
              weightDir (tightDir triple) = 0 then coeff triple else 0)
            split_ifs with hflatTriple
            · exact hnonneg triple (Finset.mem_filter.mpr ⟨hmem, hflatTriple⟩)
            · exact le_refl 0)
          (by
            have hone := hfilterSum coeff (fun _ => (1 : ℝ))
            simp only [mul_one] at hone
            exact hone.trans hsum)
          (fun correction weightCorr hcorrSkew hcorrSum =>
            (hfilterSum coeff (fun triple => chartFlatFunctional
              (chartPointOfDesign crux.design).chart correction weightCorr
              (tightDir triple))).trans (hzero correction weightCorr hcorrSkew hcorrSum))
          (fun triple _ hnegTriple => by
            show (if chartFlatFunctional (chartPointOfDesign crux.design).chart skew
              weightDir (tightDir triple) = 0 then coeff triple else 0) = 0
            rw [ite_eq_right hnegTriple.ne])
        exact lt_of_eq_of_lt (hfilterSum coeff (fun triple => straightSecondCoefficient
          (chartPointOfDesign crux.design) skew weightDir (tightDir triple)
          (testVec triple))).symm hresult)
  refine crux.false_of_slope_nonpos_descent hskew hcorrSkew hdirSum hcorrSum htight hsupport
    (fun triple hmem => ?_)
  by_cases hflatTriple : chartFlatFunctional (chartPointOfDesign crux.design).chart skew
      weightDir (tightDir triple) = 0
  · refine Or.inl ⟨hflatTriple, ?_⟩
    rw [rayleighCoefficientTwo_eq_straight_add_flat]
    exact hdescends triple (Finset.mem_filter.mpr ⟨hmem, hflatTriple⟩)
  · exact Or.inr (lt_of_le_of_ne (hslope triple hmem) hflatTriple)

/-- **THE GORDAN DESCENT THEOREM ON THE CRITICAL CONE, WITH THE ASSEMBLY PACKAGE.**  Take a
direction with test vectors at a crux.  Let no argmax triple have a positive flat functional.
Let each multiplier with the assembly package that is zero at each triple with a negative flat
functional have a negative average of the straight second coefficients.  Then the crux is a
contradiction. -/
theorem SixThreeCrux.false_of_forall_packageMultiplier_neg_average_of_slope_nonpos
    (crux : SixThreeCrux)
    {skew : Matrix (Fin 6) (Fin 6) ℝ} (hskew : skewᵀ = -skew)
    {weightDir : Fin 6 → ℝ} (hdirSum : ∑ atomIndex : Fin 6, weightDir atomIndex = 0)
    {tightDir testVec : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hsupport : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      ∀ atomIndex : Fin 6, atomIndex ∉ triple → testVec triple atomIndex = 0)
    (hslope : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      chartFlatFunctional (chartPointOfDesign crux.design).chart skew weightDir
        (tightDir triple) ≤ 0)
    (hneg : ∀ multiplier : Finset (Fin 6) → ℝ,
      (∀ atomIndex : Fin 6,
        ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
          multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹) →
      (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design), 0 ≤ multiplier triple) →
      (∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design), multiplier triple = 1) →
      ((chartPointOfDesign crux.design).chart
          * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design))
            multiplier tightDir
        = chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design))
            multiplier tightDir * (chartPointOfDesign crux.design).chart) →
      (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        chartFlatFunctional (chartPointOfDesign crux.design).chart skew weightDir
          (tightDir triple) < 0 → multiplier triple = 0) →
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * straightSecondCoefficient (chartPointOfDesign crux.design) skew
          weightDir (tightDir triple) (testVec triple) < 0) :
    False := by
  refine crux.false_of_forall_multiplier_neg_average_of_slope_nonpos hskew hdirSum htight
    hsupport hslope fun multiplier hnonneg hmulSum hzero hvanish => ?_
  obtain ⟨hcommute, hconst⟩ := (forall_correction_sum_eq_zero_iff
    (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier tightDir
    (chartPointOfDesign crux.design).isSymmetric).mp hzero
  exact hneg multiplier
    (assembly_diagonal_eq_inv_six_of_const (fun triple hmem => (htight triple hmem).isUnit)
      hmulSum hconst)
    hnonneg hmulSum hcommute hvanish

/-- **THE MULTIPLIER-CONE DESCENT LAW.**  Each crux has a tight selection and a flat direction with
test vectors such that each multiplier with the assembly package has a negative average of the
straight second coefficients.  The law has no correction and no uniqueness hypothesis.  It is
the form of the average law of the kernel that is correct at each number of the argmax
triples. -/
def MultiplierConeDescentLawSixThree : Prop :=
  ∀ crux : SixThreeCrux,
    ∃ (skew : Matrix (Fin 6) (Fin 6) ℝ) (weightDir : Fin 6 → ℝ)
      (tightDir testVec : Finset (Fin 6) → (Fin 6 → ℝ)),
      skewᵀ = -skew
      ∧ (∑ atomIndex : Fin 6, weightDir atomIndex = 0)
      ∧ (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
          IsChartTightDirection (chartPointOfDesign crux.design).chart
            (chartPointOfDesign crux.design).weight
            (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
      ∧ (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
          ∀ atomIndex : Fin 6, atomIndex ∉ triple → testVec triple atomIndex = 0)
      ∧ (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
          chartFlatFunctional (chartPointOfDesign crux.design).chart skew weightDir
            (tightDir triple) = 0)
      ∧ ∀ multiplier : Finset (Fin 6) → ℝ,
          (∀ atomIndex : Fin 6,
            ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
              multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹) →
          (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
            0 ≤ multiplier triple) →
          (∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
            multiplier triple = 1) →
          ((chartPointOfDesign crux.design).chart
              * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design))
                multiplier tightDir
            = chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design))
                multiplier tightDir * (chartPointOfDesign crux.design).chart) →
          ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
            multiplier triple * straightSecondCoefficient (chartPointOfDesign crux.design) skew
              weightDir (tightDir triple) (testVec triple) < 0

/-- **THE REDUCTION UNDER THE MULTIPLIER-CONE DESCENT LAW.**  The law leaves no crux, and no crux
is `Gtz.GtzWeighted 6 3`. -/
theorem gtzWeighted_six_three_of_multiplierConeDescentLaw
    (hlaw : MultiplierConeDescentLawSixThree) : GtzWeighted 6 3 := by
  refine gtzWeighted_six_three_of_isEmpty_sixThreeCrux ⟨fun crux => ?_⟩
  obtain ⟨skew, weightDir, tightDir, testVec, hskew, hdirSum, htight, hsupport, hflat, hneg⟩ :=
    hlaw crux
  exact crux.false_of_forall_packageMultiplier_neg_average hskew hdirSum htight hsupport hflat
    hneg

/-- The target gives the multiplier-cone descent law, because the target has no crux. -/
theorem multiplierConeDescentLawSixThree_of_gtzWeighted (hgtz : GtzWeighted 6 3) :
    MultiplierConeDescentLawSixThree :=
  fun crux => (not_gtzWeighted_six_three_of_sixThreeCrux crux hgtz).elim

/-- **THE MULTIPLIER-CONE DESCENT LAW IS THE TARGET.** -/
theorem gtzWeighted_six_three_iff_multiplierConeDescentLaw :
    GtzWeighted 6 3 ↔ MultiplierConeDescentLawSixThree :=
  ⟨multiplierConeDescentLawSixThree_of_gtzWeighted,
    gtzWeighted_six_three_of_multiplierConeDescentLaw⟩

/-! ## 4. The degree law with the spanning hypothesis only

The theorems of `Gtz/Wave/TransverseAtomDescent.lean` at the counts seven and more have two
hypotheses: `Gtz.SixThreeCrux.HasUniqueAssembly` and `Gtz.SixThreeCrux.HasPositiveSpan`.  The
Gordan descent theorem removes the first one.  The flat motion `diag h + τ Wᵀ` and its test
vectors do not change with the multiplier, and each lemma of that file uses only the assembly
package of its multiplier. -/

/-- **EACH TIGHT SELECTION HAS A MULTIPLIER WITH THE ASSEMBLY PACKAGE.**  The strong
stationarity of a crux gives a multiplier for each tight selection.  The package is: the
assembly diagonal one sixth, nonnegative entries, the sum one, and the commutation of the
assembly with the chart. -/
theorem SixThreeCrux.exists_multiplier_package (crux : SixThreeCrux)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple)) :
    ∃ multiplier : Finset (Fin 6) → ℝ,
      (∀ atomIndex : Fin 6,
        ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
          multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
      ∧ (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design), 0 ≤ multiplier triple)
      ∧ (∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design), multiplier triple = 1)
      ∧ (chartPointOfDesign crux.design).chart
          * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design))
            multiplier tightDir
        = chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design))
            multiplier tightDir * (chartPointOfDesign crux.design).chart := by
  obtain ⟨multiplier, hdata⟩ :=
    exists_multiplier_isChartStationaryData_of_isChartStrongStationaryData
      crux.isChartStrongStationaryData tightDir (fun triple hmem => htight triple hmem)
  refine ⟨multiplier, fun atomIndex => ?_, hdata.activeWeight_nonneg,
    hdata.activeWeight_sum_one, hdata.assembly_commutes⟩
  have hkernel := assemblyDiagonal_of_isChartStationaryData_of_rowEq hdata
    (fun triple atomIndex => tightDir triple atomIndex * tightDir triple atomIndex)
    (fun _ _ _ => rfl) atomIndex
  have hcast : (((6 : ℕ) : ℝ))⁻¹ = (6 : ℝ)⁻¹ := by norm_num
  rw [← hcast, ← hkernel]
  exact Finset.sum_congr rfl fun triple _ => by rw [pow_two]

/-- **THE SPANNING PROPERTY OF ONE TIGHT SELECTION.**  For each multiplier with the assembly
package, the tight vectors `Wᵀ y_T` of the triples with a positive multiplier span `ℝ³`.  The
multipliers with the package are the multipliers of the Gordan descent theorem. -/
def SixThreeCrux.ConeSpans (crux : SixThreeCrux) (tightDir : Finset (Fin 6) → (Fin 6 → ℝ)) :
    Prop :=
  ∀ multiplier : Finset (Fin 6) → ℝ,
    (∀ atomIndex : Fin 6,
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹) →
    (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design), 0 ≤ multiplier triple) →
    (∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design), multiplier triple = 1) →
    ((chartPointOfDesign crux.design).chart
        * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir
      = chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir * (chartPointOfDesign crux.design).chart) →
    ∀ normal : Fin 3 → ℝ,
      (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design), 0 < multiplier triple →
        normal ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple) = 0) → normal = 0

/-- The spanning hypothesis of the crux gives the spanning property of each tight selection. -/
theorem SixThreeCrux.coneSpans_of_hasPositiveSpan (crux : SixThreeCrux)
    (hspan : crux.HasPositiveSpan) {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple)) :
    crux.ConeSpans tightDir :=
  fun multiplier hassembly hnonneg hmulSum hcommute =>
    hspan tightDir multiplier htight hassembly hnonneg hmulSum hcommute

/-- **A DEGREE DEFICIT KILLS A CRUX WITH A SPANNING TIGHT SELECTION.**  Let `d_c` be the number
of the argmax triples that hold the label `c`.  Let one tight selection have the spanning
property for each multiplier with the assembly package.  Then a crux with `5 + Σ_c (3 - d_c)`
argmax triples or less is a contradiction.  There is no uniqueness hypothesis.  The flat motion
of the scalings and of the transverse atoms has a negative average for each multiplier, and
the Gordan descent theorem gives the correction. -/
theorem SixThreeCrux.false_of_degreeDeficit_of_coneSpans (crux : SixThreeCrux)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hspan : crux.ConeSpans tightDir)
    (hdeficit : (chartArgmaxFamily (chartPointOfDesign crux.design)).card
      ≤ 5 + ∑ label : Fin 6, (3 - ((chartArgmaxFamily (chartPointOfDesign crux.design)).filter
        fun triple => label ∈ triple).card)) : False := by
  obtain ⟨baseMultiplier, -, hbaseNonneg, hbaseSum, hbaseCommute⟩ :=
    crux.exists_multiplier_package htight
  set design := crux.design with hdesign
  set point := chartPointOfDesign design with hpoint
  set family := chartArgmaxFamily point with hfamily
  set frame := scaledAtomRows design with hframe
  have hparseval : frameᵀ * frame = 1 := transpose_mul_scaledAtomRows design
  have hchart : point.chart = frame * frameᵀ := rfl
  have hbaseCommuteBlock : point.chart * chartAssemblyMatrix family baseMultiplier tightDir
      = chartAssemblyMatrix family baseMultiplier tightDir * point.chart := hbaseCommute
  have hfloor : ∀ atomIndex, 0 < point.weight atomIndex + chartObjective point :=
    crux.weight_add_value_pos_of_tightDir htight
  have hzeroSum : ∑ atomIndex : Fin 6, (0 : Fin 6 → ℝ) atomIndex = 0 := by simp
  -- a block with a positive multiplier
  obtain ⟨base, hbase, hbasePos⟩ : ∃ triple ∈ family, 0 < baseMultiplier triple := by
    by_contra hall
    simp only [not_exists, not_and, not_lt] at hall
    have hzero : ∑ triple ∈ family, baseMultiplier triple = 0 :=
      Finset.sum_eq_zero fun triple hmem =>
        le_antisymm (hall triple hmem) (hbaseNonneg triple hmem)
    rw [hbaseSum] at hzero
    exact one_ne_zero hzero
  -- the flat motion of the scalings and of the transverse atoms
  obtain ⟨diagDir, transverse, hne, hanchor, hperpTransverse, hflat⟩ :=
    TransverseAtom.exists_flat_rowMotion point frame hbase hbasePos.ne' hbaseCommuteBlock
      (0 : Fin 6) hdeficit
  by_cases htransverse : transverse = 0
  · -- the direction is a flat diagonal direction, and it is not constant
    have hmotion : TransverseAtom.frameMotionSkew point.chart
          (Matrix.diagonal diagDir + transverse * frameᵀ)
        = diagonalInducedSkew point.chart diagDir := by
      rw [htransverse, Matrix.zero_mul, add_zero, TransverseAtom.frameMotionSkew_diagonal]
    have hflatDiag : ∀ triple ∈ family,
        chartFlatFunctional point.chart (diagonalInducedSkew point.chart diagDir) 0
          (tightDir triple) = 0 := fun triple hmem => by
      rw [← hmotion]
      exact hflat triple hmem
    have hdiagNe : diagDir ≠ 0 := hne.resolve_right (not_not.mpr htransverse)
    refine crux.false_of_forall_packageMultiplier_neg_average
      (diagonalInducedSkew_transpose point.isSymmetric diagDir) hzeroSum htight
      (testVec := fun triple atomIndex => -diagDir atomIndex * tightDir triple atomIndex)
      (fun triple hmem atomIndex hout => ?_) hflatDiag
      (fun multiplier hassembly hnonneg hmulSum hcommute => ?_)
    · show -diagDir atomIndex * tightDir triple atomIndex = 0
      rw [(htight triple hmem).hasSupport atomIndex hout, mul_zero]
    · have hcommuteBlock : point.chart * chartAssemblyMatrix family multiplier tightDir
          = chartAssemblyMatrix family multiplier tightDir * point.chart := hcommute
      have hformNonneg := diagonalInducedForm_nonneg point htight hassembly hnonneg
        hcommuteBlock diagDir
      have hformPos : 0 < diagonalInducedForm point family multiplier tightDir diagDir := by
        rcases lt_or_eq_of_le hformNonneg with hpos | hzero
        · exact hpos
        · exfalso
          have hconst := crux.diagDir_const_of_diagonalInducedForm_eq_zero htight hassembly
            hnonneg hcommuteBlock (hspan multiplier hassembly hnonneg hmulSum hcommute)
            hzero.symm
          refine hdiagNe (funext fun atomIndex => ?_)
          rw [hconst atomIndex 0, hanchor]
          rfl
      have hvalue := averageStraightCoefficient_diagonalInduced_eq point htight hassembly
        hcommuteBlock diagDir
      rw [averageStraightCoefficient] at hvalue
      exact lt_of_eq_of_lt hvalue (by linarith)
  · -- the direction has a transverse part
    set rowMotion : Matrix (Fin 6) (Fin 6) ℝ := transverse * frameᵀ with hrowMotion
    have hrange : rowMotion * point.chart = rowMotion := by
      rw [hrowMotion, hchart, Matrix.mul_assoc, ← Matrix.mul_assoc frameᵀ, hparseval,
        Matrix.one_mul]
    have hrowApply : ∀ vec : Fin 6 → ℝ, rowMotion *ᵥ vec = transverse *ᵥ (frameᵀ *ᵥ vec) :=
      fun vec => by rw [hrowMotion, Matrix.mulVec_mulVec]
    have hperp : ∀ triple ∈ family, ∀ atomIndex ∈ triple,
        (rowMotion *ᵥ tightDir triple) atomIndex = 0 := fun triple hmem atomIndex hatom => by
      rw [hrowApply]
      exact hperpTransverse triple hmem atomIndex hatom
    -- the test vectors of the fixed normals
    have hexists : ∀ triple ∈ family, ∃ testVec : Fin 6 → ℝ,
        (∀ atomIndex, atomIndex ∉ triple → testVec atomIndex = 0)
          ∧ point.chart *ᵥ testVec
            = point.chart
              *ᵥ (TransverseAtom.motionImage point.chart (Matrix.diagonal diagDir + rowMotion)
                  (tightDir triple)
                - TransverseAtom.motionCoImage point.chart (Matrix.diagonal diagDir + rowMotion)
                  (tightDir triple)) :=
      fun triple hmem => crux.exists_testVec_chart_mulVec_eq htight hmem _
    choose! testVec htestSupport htestChart using hexists
    obtain ⟨label, hrow⟩ : ∃ label : Fin 6, transverse label ≠ 0 := by
      by_contra hall
      push Not at hall
      exact htransverse (Matrix.ext fun label coord => congrFun (hall label) coord)
    refine crux.false_of_forall_packageMultiplier_neg_average
      (TransverseAtom.frameMotionSkew_transpose point.isSymmetric
        (Matrix.diagonal diagDir + rowMotion)) hzeroSum htight htestSupport hflat
      (fun multiplier hassembly hnonneg hmulSum hcommute => ?_)
    have hcommuteBlock : point.chart * chartAssemblyMatrix family multiplier tightDir
        = chartAssemblyMatrix family multiplier tightDir * point.chart := hcommute
    have hbound := TransverseAtom.sum_multiplier_straightSecondCoefficient_rowMotion_le point
      htight hassembly hnonneg hcommuteBlock hfloor diagDir hrange hperp htestSupport
      (fun triple hmem => by rw [htestChart triple hmem, Matrix.mulVec_sub])
    -- one positive tight vector of this multiplier is not orthogonal to the transverse vector
    obtain ⟨witness, hwitness, hwitnessPos, hwitnessNe⟩ : ∃ triple ∈ family,
        0 < multiplier triple ∧ transverse label ⬝ᵥ (frameᵀ *ᵥ tightDir triple) ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hrow (hspan multiplier hassembly hnonneg hmulSum hcommute (transverse label) hall)
    have himageNe : rowMotion *ᵥ tightDir witness ≠ 0 := by
      intro hzero
      refine hwitnessNe ?_
      have hentry := congrFun hzero label
      rw [hrowApply] at hentry
      exact hentry
    have hsumPos : 0 < ∑ triple ∈ family, multiplier triple
        * ((rowMotion *ᵥ tightDir triple) ⬝ᵥ (rowMotion *ᵥ tightDir triple)) :=
      Finset.sum_pos' (fun triple hmem => mul_nonneg (hnonneg triple hmem)
          (dotProduct_self_nonneg _))
        ⟨witness, hwitness, mul_pos hwitnessPos (dotProduct_self_pos_of_ne_zero himageNe)⟩
    exact lt_of_le_of_lt hbound (by linarith)

/-- **THE DEGREE LAW WITH ONE OPEN HYPOTHESIS.**  Let `d_c` be the number of the argmax triples
that hold the label `c` and `k` the number of the argmax triples.  A crux with the spanning
hypothesis has `5 + Σ_c (3 - d_c) < k`.  The subtraction is the truncated subtraction of the
natural numbers.  The uniqueness hypothesis of
`Gtz.SixThreeCrux.degreeDeficit_add_five_lt_card` is not necessary. -/
theorem SixThreeCrux.degreeDeficit_add_five_lt_card_of_hasPositiveSpan (crux : SixThreeCrux)
    (hspan : crux.HasPositiveSpan) :
    5 + ∑ label : Fin 6, (3 - ((chartArgmaxFamily (chartPointOfDesign crux.design)).filter
        fun triple => label ∈ triple).card)
      < (chartArgmaxFamily (chartPointOfDesign crux.design)).card := by
  by_contra hnot
  obtain ⟨tightDir, _, htight, _⟩ := crux.exists_tightSelection_assembly_annihilator
  exact crux.false_of_degreeDeficit_of_coneSpans htight
    (crux.coneSpans_of_hasPositiveSpan hspan htight) (by omega)

/-- **THE DEGREE LAW AT COUNT SEVEN WITH ONE OPEN HYPOTHESIS.**  A crux with seven argmax triples
and the spanning hypothesis has `Σ_c (3 - d_c) ≤ 1`.  At most one label is in two argmax
triples, and no label is in one argmax triple or in none. -/
theorem SixThreeCrux.sum_degreeDeficit_le_one_of_card_eq_seven (crux : SixThreeCrux)
    (hspan : crux.HasPositiveSpan)
    (hseven : (chartArgmaxFamily (chartPointOfDesign crux.design)).card = 7) :
    ∑ label : Fin 6, (3 - ((chartArgmaxFamily (chartPointOfDesign crux.design)).filter
        fun triple => label ∈ triple).card) ≤ 1 := by
  have hlaw := crux.degreeDeficit_add_five_lt_card_of_hasPositiveSpan hspan
  omega

/-- **THE DUAL DEGREE LAW WITH ONE OPEN HYPOTHESIS.**  If the level flip of the crux has the
spanning hypothesis, the crux has `5 + Σ_c (d_c + 3 - k) < k`.  The argmax family of the level
flip is the complement image, and its label counts are `k - d_c`. -/
theorem SixThreeCrux.dualDegreeDeficit_add_five_lt_card_of_hasPositiveSpan
    (crux : SixThreeCrux) (hspan : (levelFlipCrux crux).HasPositiveSpan) :
    5 + ∑ label : Fin 6, (((chartArgmaxFamily (chartPointOfDesign crux.design)).filter
          fun triple => label ∈ triple).card + 3
        - (chartArgmaxFamily (chartPointOfDesign crux.design)).card)
      < (chartArgmaxFamily (chartPointOfDesign crux.design)).card := by
  have hprimal := (levelFlipCrux crux).degreeDeficit_add_five_lt_card_of_hasPositiveSpan hspan
  rw [card_chartArgmaxFamily_levelFlipCrux] at hprimal
  have hterm : ∀ label : Fin 6,
      3 - ((chartArgmaxFamily (chartPointOfDesign (levelFlipCrux crux).design)).filter
          fun triple => label ∈ triple).card
        = ((chartArgmaxFamily (chartPointOfDesign crux.design)).filter
            fun triple => label ∈ triple).card + 3
          - (chartArgmaxFamily (chartPointOfDesign crux.design)).card := by
    intro label
    have hle : ((chartArgmaxFamily (chartPointOfDesign crux.design)).filter
          fun triple => label ∈ triple).card
        ≤ (chartArgmaxFamily (chartPointOfDesign crux.design)).card :=
      Finset.card_filter_le _ _
    rw [crux.card_filter_mem_chartArgmaxFamily_levelFlipCrux label]
    omega
  rw [Finset.sum_congr rfl fun label _ => hterm label] at hprimal
  exact hprimal

/-- **THE DUAL DEGREE LAW AT COUNT SEVEN WITH ONE OPEN HYPOTHESIS.**  If the level flip of a
crux with seven argmax triples has the spanning hypothesis, the crux has `Σ_c (d_c - 4) ≤ 1`.
At most one label is in five argmax triples, and no label is in six or in seven. -/
theorem SixThreeCrux.sum_dualDegreeDeficit_le_one_of_card_eq_seven (crux : SixThreeCrux)
    (hspan : (levelFlipCrux crux).HasPositiveSpan)
    (hseven : (chartArgmaxFamily (chartPointOfDesign crux.design)).card = 7) :
    ∑ label : Fin 6, (((chartArgmaxFamily (chartPointOfDesign crux.design)).filter
        fun triple => label ∈ triple).card - 4) ≤ 1 := by
  have hlaw := crux.dualDegreeDeficit_add_five_lt_card_of_hasPositiveSpan hspan
  rw [hseven] at hlaw
  have hterm : ∀ label : Fin 6,
      ((chartArgmaxFamily (chartPointOfDesign crux.design)).filter
          fun triple => label ∈ triple).card + 3 - 7
        = ((chartArgmaxFamily (chartPointOfDesign crux.design)).filter
          fun triple => label ∈ triple).card - 4 := fun label => by omega
  rw [Finset.sum_congr rfl fun label _ => hterm label] at hlaw
  omega

/-! ## 5. The quadric of the assembly: the spanning hypothesis has no multiplier

For a multiplier `μ` with the assembly package, the dyad assembly `N(μ) = Σ_T μ_T a_T a_Tᵀ` of
the tight vectors `a_T = Wᵀ y_T` has `w_cᵀ N(μ) w_c = (t_c + v) / 6` at each frame row `w_c`.
A crux is stress-free, so the six dyads `w_c w_cᵀ` are a basis of the symmetric matrices, and
the law gives ONE symmetric matrix.  It is the same for each multiplier and for each tight
selection.  The spanning hypothesis says that this matrix is regular. -/

/-- The chart image of a vector at a label is the pairing of the frame row of the label with
the frame coordinates of the vector. -/
theorem chart_mulVec_apply_eq_row_dotProduct (design : WeightedDesign 6 3) (vec : Fin 6 → ℝ)
    (atomIndex : Fin 6) :
    ((chartPointOfDesign design).chart *ᵥ vec) atomIndex
      = scaledAtomRows design atomIndex ⬝ᵥ ((scaledAtomRows design)ᵀ *ᵥ vec) := by
  rw [show (chartPointOfDesign design).chart
      = scaledAtomRows design * (scaledAtomRows design)ᵀ from rfl, ← Matrix.mulVec_mulVec]
  rfl

/-- **THE QUADRIC LAW OF THE DYAD ASSEMBLY.**  For a multiplier with the assembly diagonal one
sixth and the commutation, the dyad assembly `N` of the tight vectors has
`w_cᵀ N w_c = (t_c + v) / 6` at each frame row `w_c`. -/
theorem SixThreeCrux.dotProduct_dyadAssembly_mulVec_row (crux : SixThreeCrux)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)} {multiplier : Finset (Fin 6) → ℝ}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hcommute : (chartPointOfDesign crux.design).chart
        * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir
      = chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir * (chartPointOfDesign crux.design).chart)
    (atomIndex : Fin 6) :
    scaledAtomRows crux.design atomIndex
        ⬝ᵥ (dyadAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          (rangeTightVec crux tightDir) *ᵥ scaledAtomRows crux.design atomIndex)
      = ((chartPointOfDesign crux.design).weight atomIndex
        + chartObjective (chartPointOfDesign crux.design)) * (6 : ℝ)⁻¹ := by
  have hcommuteBlock : (chartPointOfDesign crux.design).chart
      * chartAssemblyMatrix (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
        tightDir
      = chartAssemblyMatrix (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
        tightDir * (chartPointOfDesign crux.design).chart := hcommute
  have hterm : ∀ triple : Finset (Fin 6),
      rangeTightVec crux tightDir triple ⬝ᵥ scaledAtomRows crux.design atomIndex
        = ((chartPointOfDesign crux.design).chart *ᵥ tightDir triple) atomIndex := by
    intro triple
    rw [chart_mulVec_apply_eq_row_dotProduct, dotProduct_comm]
    rfl
  calc scaledAtomRows crux.design atomIndex
        ⬝ᵥ (dyadAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          (rangeTightVec crux tightDir) *ᵥ scaledAtomRows crux.design atomIndex)
      = ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design), multiplier triple
          * ((chartPointOfDesign crux.design).chart *ᵥ tightDir triple) atomIndex ^ 2 := by
        rw [dotProduct_dyadAssembly_mulVec]
        exact Finset.sum_congr rfl fun triple _ => by rw [hterm triple]
    _ = ((chartPointOfDesign crux.design).weight atomIndex
        + chartObjective (chartPointOfDesign crux.design)) * (6 : ℝ)⁻¹ :=
        TransverseAtom.sum_multiplier_chart_mulVec_sq_eq (chartPointOfDesign crux.design) htight
          hassembly hcommuteBlock atomIndex

/-- **THE QUADRIC LAW GIVES ONE SYMMETRIC MATRIX.**  Two symmetric matrices with the same
quadratic form at each frame row of a crux are equal.  A crux is stress-free, so its atoms are
on no common quadric. -/
theorem SixThreeCrux.eq_of_forall_row_form_eq (crux : SixThreeCrux)
    {first second : Matrix (Fin 3) (Fin 3) ℝ} (hfirst : firstᵀ = first)
    (hsecond : secondᵀ = second)
    (hrows : ∀ atomIndex : Fin 6,
      scaledAtomRows crux.design atomIndex ⬝ᵥ (first *ᵥ scaledAtomRows crux.design atomIndex)
        = scaledAtomRows crux.design atomIndex
          ⬝ᵥ (second *ᵥ scaledAtomRows crux.design atomIndex)) :
    first = second := by
  have hzero : first - second = 0 := by
    refine hasNoCommonQuadric_of_stressFree crux.design crux.isStressFreeDesign (first - second)
      (by rw [Matrix.transpose_sub, hfirst, hsecond]) fun atomIndex => ?_
    have hrow := hrows atomIndex
    simp only [scaledAtomRows_row, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
      smul_eq_mul] at hrow
    have hsqrt : Real.sqrt (crux.design.weight atomIndex) ≠ 0 :=
      (Real.sqrt_pos.mpr (crux.design.weight_pos atomIndex)).ne'
    rw [Matrix.sub_mulVec, dotProduct_sub, sub_eq_zero]
    exact mul_left_cancel₀ hsqrt (mul_left_cancel₀ hsqrt hrow)
  exact sub_eq_zero.mp hzero

/-- **THE REGULAR ASSEMBLY QUADRIC.**  Each symmetric matrix `N` with
`w_cᵀ N w_c = (t_c + v) / 6` at each frame row `w_c` of the crux is regular.  There is one such
matrix at most.  The statement has no multiplier and no tight selection. -/
def SixThreeCrux.HasRegularAssemblyQuadric (crux : SixThreeCrux) : Prop :=
  ∀ form : Matrix (Fin 3) (Fin 3) ℝ, formᵀ = form →
    (∀ atomIndex : Fin 6,
      scaledAtomRows crux.design atomIndex ⬝ᵥ (form *ᵥ scaledAtomRows crux.design atomIndex)
        = ((chartPointOfDesign crux.design).weight atomIndex
          + chartObjective (chartPointOfDesign crux.design)) * (6 : ℝ)⁻¹) →
    ∀ normal : Fin 3 → ℝ, form *ᵥ normal = 0 → normal = 0

/-- **ONE SPANNING MULTIPLIER GIVES THE REGULAR QUADRIC.**  Let one tight selection have one
multiplier with the assembly package whose positive tight vectors span `ℝ³`.  Then the assembly
quadric of the crux is regular. -/
theorem SixThreeCrux.hasRegularAssemblyQuadric_of_spanning_package (crux : SixThreeCrux)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)} {multiplier : Finset (Fin 6) → ℝ}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hnonneg : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      0 ≤ multiplier triple)
    (hcommute : (chartPointOfDesign crux.design).chart
        * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir
      = chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir * (chartPointOfDesign crux.design).chart)
    (hspan : ∀ normal : Fin 3 → ℝ,
      (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design), 0 < multiplier triple →
        normal ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple) = 0) → normal = 0) :
    crux.HasRegularAssemblyQuadric := by
  intro form hsymm hrows normal hkill
  have hform : form = dyadAssembly (chartArgmaxFamily (chartPointOfDesign crux.design))
      multiplier (rangeTightVec crux tightDir) :=
    crux.eq_of_forall_row_form_eq hsymm dyadAssembly_transpose fun atomIndex => by
      rw [hrows atomIndex,
        crux.dotProduct_dyadAssembly_mulVec_row htight hassembly hcommute atomIndex]
  rw [hform] at hkill
  have hquad := dotProduct_dyadAssembly_mulVec
    (family := chartArgmaxFamily (chartPointOfDesign crux.design)) (mult := multiplier)
    (vec := rangeTightVec crux tightDir) normal
  rw [hkill, dotProduct_zero] at hquad
  have hterms : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      multiplier triple * (rangeTightVec crux tightDir triple ⬝ᵥ normal) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun triple hmem =>
      mul_nonneg (hnonneg triple hmem) (sq_nonneg _)).mp hquad.symm
  refine hspan normal fun triple hmem hpos => ?_
  rcases mul_eq_zero.mp (hterms triple hmem) with hmul | hsq
  · exact absurd hmul hpos.ne'
  · rw [dotProduct_comm]
    exact pow_eq_zero_iff two_ne_zero |>.mp hsq

/-- The dyad assembly of a nonnegative multiplier kills each vector that is orthogonal to the
tight vectors of the triples with a positive multiplier. -/
theorem SixThreeCrux.dyadAssembly_mulVec_eq_zero_of_perp (crux : SixThreeCrux)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)} {multiplier : Finset (Fin 6) → ℝ}
    (hnonneg : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      0 ≤ multiplier triple)
    {normal : Fin 3 → ℝ}
    (hperp : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      0 < multiplier triple →
        normal ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple) = 0) :
    dyadAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
      (rangeTightVec crux tightDir) *ᵥ normal = 0 := by
  rw [dyadAssembly_mulVec]
  refine Finset.sum_eq_zero fun triple hmem => ?_
  rcases eq_or_lt_of_le (hnonneg triple hmem) with hzero | hpos
  · rw [← hzero, zero_mul, zero_smul]
  · have hdot : rangeTightVec crux tightDir triple ⬝ᵥ normal = 0 := by
      rw [dotProduct_comm]
      exact hperp triple hmem hpos
    rw [hdot, mul_zero, zero_smul]

/-- **THE REGULAR QUADRIC GIVES THE SPANNING HYPOTHESIS.**  If the assembly quadric of the crux is
regular, the positive tight vectors of each multiplier with the assembly package span `ℝ³`, for
each tight selection. -/
theorem SixThreeCrux.hasPositiveSpan_of_hasRegularAssemblyQuadric (crux : SixThreeCrux)
    (hregular : crux.HasRegularAssemblyQuadric) : crux.HasPositiveSpan := by
  intro tightDir multiplier htight hassembly hnonneg _ hcommute normal hperp
  exact hregular (dyadAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
      (rangeTightVec crux tightDir)) dyadAssembly_transpose
    (fun atomIndex => crux.dotProduct_dyadAssembly_mulVec_row htight hassembly hcommute
      atomIndex) normal (crux.dyadAssembly_mulVec_eq_zero_of_perp hnonneg hperp)

/-- **THE SPANNING HYPOTHESIS GIVES THE REGULAR QUADRIC.**  The tight selection and the
multiplier of the kernel have a spanning support by the hypothesis. -/
theorem SixThreeCrux.hasRegularAssemblyQuadric_of_hasPositiveSpan (crux : SixThreeCrux)
    (hspan : crux.HasPositiveSpan) : crux.HasRegularAssemblyQuadric := by
  obtain ⟨tightDir, multiplier, htight, hassembly, _, hnonneg, hmulSum, _, hcommute⟩ :=
    crux.exists_tightSelection_assembly_annihilator
  exact crux.hasRegularAssemblyQuadric_of_spanning_package htight hassembly hnonneg hcommute
    (hspan tightDir multiplier htight hassembly hnonneg hmulSum hcommute)

/-- **THE SPANNING HYPOTHESIS IS THE REGULAR QUADRIC.**  The hypothesis
`Gtz.SixThreeCrux.HasPositiveSpan` for each tight selection and each multiplier is equivalent to
one statement on the frame and the level weights of the crux. -/
theorem SixThreeCrux.hasPositiveSpan_iff_hasRegularAssemblyQuadric (crux : SixThreeCrux) :
    crux.HasPositiveSpan ↔ crux.HasRegularAssemblyQuadric :=
  ⟨crux.hasRegularAssemblyQuadric_of_hasPositiveSpan,
    crux.hasPositiveSpan_of_hasRegularAssemblyQuadric⟩

/-- **THE DEGREE LAW WITH THE REGULAR QUADRIC.**  A crux with a regular assembly quadric has
`5 + Σ_c (3 - d_c) < k`, with `d_c` the number of the argmax triples that hold the label `c`
and `k` the number of the argmax triples.  The hypothesis is ONE statement on the frame and the
level weights of the crux. -/
theorem SixThreeCrux.degreeDeficit_add_five_lt_card_of_hasRegularAssemblyQuadric
    (crux : SixThreeCrux) (hregular : crux.HasRegularAssemblyQuadric) :
    5 + ∑ label : Fin 6, (3 - ((chartArgmaxFamily (chartPointOfDesign crux.design)).filter
        fun triple => label ∈ triple).card)
      < (chartArgmaxFamily (chartPointOfDesign crux.design)).card :=
  crux.degreeDeficit_add_five_lt_card_of_hasPositiveSpan
    (crux.hasPositiveSpan_of_hasRegularAssemblyQuadric hregular)

/-- **THE DEGREE LAW AT COUNT SEVEN WITH THE REGULAR QUADRIC.**  A crux with seven argmax triples
and a regular assembly quadric has `Σ_c (3 - d_c) ≤ 1`. -/
theorem SixThreeCrux.sum_degreeDeficit_le_one_of_card_eq_seven_of_hasRegularAssemblyQuadric
    (crux : SixThreeCrux) (hregular : crux.HasRegularAssemblyQuadric)
    (hseven : (chartArgmaxFamily (chartPointOfDesign crux.design)).card = 7) :
    ∑ label : Fin 6, (3 - ((chartArgmaxFamily (chartPointOfDesign crux.design)).filter
        fun triple => label ∈ triple).card) ≤ 1 :=
  crux.sum_degreeDeficit_le_one_of_card_eq_seven
    (crux.hasPositiveSpan_of_hasRegularAssemblyQuadric hregular) hseven

/-! ## 6. The normal skew at each count

The kernel has the common-normal descent at six argmax triples
(`Gtz.SixThreeCrux.false_of_common_normal_of_card_eq_six`).  Its skew is `K = ζ uᵀ - u ζᵀ`, with
`u = W n` in the range of the chart and `ζ` in the kernel of the chart.  For each vector `y`
put `α = u ⬝ y` and `β = ζ ⬝ y`.  The flat functional of `K` at `y` is `4 α β`.  If `α β = 0`,
the straight second coefficient at the Löwner test vector `-2 β f` is

    c₂ = - 4 β² Σ_c (t_c + v) f_c² - 4 α² |ζ|² ≤ 0.

The coefficient is not positive at each argmax triple, for each multiplier.  The Gordan descent
theorem then needs one strictly negative term in the support of each multiplier, and no
hypothesis on the number of the argmax triples. -/

/-- **THE AVERAGE OF THE SQUARED KERNEL PARTS.**  For a multiplier with the assembly diagonal one
sixth and the commutation, the average of `(y_T - P y_T)_c²` is `(1 - (t_c + v)) / 6`. -/
theorem SixThreeCrux.sum_multiplier_sub_chart_mulVec_sq_eq (crux : SixThreeCrux)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)} {multiplier : Finset (Fin 6) → ℝ}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hcommute : (chartPointOfDesign crux.design).chart
        * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir
      = chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir * (chartPointOfDesign crux.design).chart)
    (atomIndex : Fin 6) :
    ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design), multiplier triple
        * (tightDir triple atomIndex
          - ((chartPointOfDesign crux.design).chart *ᵥ tightDir triple) atomIndex) ^ 2
      = (1 - ((chartPointOfDesign crux.design).weight atomIndex
        + chartObjective (chartPointOfDesign crux.design))) * (6 : ℝ)⁻¹ := by
  have hcommuteBlock : (chartPointOfDesign crux.design).chart
      * chartAssemblyMatrix (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
        tightDir
      = chartAssemblyMatrix (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
        tightDir * (chartPointOfDesign crux.design).chart := hcommute
  have hrow : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      tightDir triple atomIndex
          * ((chartPointOfDesign crux.design).chart *ᵥ tightDir triple) atomIndex
        = ((chartPointOfDesign crux.design).weight atomIndex
          + chartObjective (chartPointOfDesign crux.design)) * tightDir triple atomIndex ^ 2 := by
    intro triple hmem
    by_cases hin : atomIndex ∈ triple
    · rw [TransverseAtom.chart_mulVec_apply_of_isChartTightDirection (htight triple hmem) hin]
      ring
    · rw [(htight triple hmem).hasSupport atomIndex hin]
      ring
  have hexpand : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      multiplier triple * (tightDir triple atomIndex
          - ((chartPointOfDesign crux.design).chart *ᵥ tightDir triple) atomIndex) ^ 2
        = (1 - 2 * ((chartPointOfDesign crux.design).weight atomIndex
            + chartObjective (chartPointOfDesign crux.design)))
            * (multiplier triple * tightDir triple atomIndex ^ 2)
          + multiplier triple
            * ((chartPointOfDesign crux.design).chart *ᵥ tightDir triple) atomIndex ^ 2 := by
    intro triple hmem
    linear_combination (-2 * multiplier triple) * hrow triple hmem
  rw [Finset.sum_congr rfl hexpand, Finset.sum_add_distrib, ← Finset.mul_sum,
    hassembly atomIndex,
    TransverseAtom.sum_multiplier_chart_mulVec_sq_eq (chartPointOfDesign crux.design) htight
      hassembly hcommuteBlock atomIndex]
  ring

/-- **THE NORMAL SKEW KILLS A CRUX.**  Take a nonzero vector `n` of `ℝ³` and a vector `ζ` in the
kernel of the chart.  Put `α_T = n ⬝ Wᵀ y_T` and `β_T = ζ ⬝ y_T`.  The flat functional of the
skew `ζ (W n)ᵀ - (W n) ζᵀ` at the argmax triple `T` is `4 α_T β_T`.  Let `α_T β_T ≤ 0` at each
argmax triple.  At a triple with `α_T β_T = 0` the straight second coefficient at the Löwner
test vector is not positive.  Let each multiplier with the assembly package that is zero at
each triple with `α_T β_T < 0` have a triple `T` with a positive multiplier and with `β_T ≠ 0`,
or with `ζ ≠ 0` and `α_T ≠ 0`.  Then the crux is a contradiction, at each number of the argmax
triples. -/
theorem SixThreeCrux.false_of_normalSkew (crux : SixThreeCrux)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    {normal : Fin 3 → ℝ} (hnormal : normal ≠ 0)
    {zeta : Fin 6 → ℝ} (hzeta : (chartPointOfDesign crux.design).chart *ᵥ zeta = 0)
    (hslopePair : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      (normal ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple))
        * (zeta ⬝ᵥ tightDir triple) ≤ 0)
    (hcone : ∀ multiplier : Finset (Fin 6) → ℝ,
      (∀ atomIndex : Fin 6,
        ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
          multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹) →
      (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design), 0 ≤ multiplier triple) →
      (∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design), multiplier triple = 1) →
      ((chartPointOfDesign crux.design).chart
          * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design))
            multiplier tightDir
        = chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design))
            multiplier tightDir * (chartPointOfDesign crux.design).chart) →
      (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        (normal ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple))
          * (zeta ⬝ᵥ tightDir triple) < 0 → multiplier triple = 0) →
      ∃ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design), 0 < multiplier triple
        ∧ (zeta ⬝ᵥ tightDir triple ≠ 0
          ∨ (zeta ≠ 0
            ∧ normal ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple) ≠ 0))) :
    False := by
  classical
  set design := crux.design with hdesign
  set point := chartPointOfDesign design with hpoint
  set v := chartObjective point with hv
  set family := chartArgmaxFamily point with hfamily
  set frame := scaledAtomRows design with hframe
  have hparseval : frameᵀ * frame = 1 := transpose_mul_scaledAtomRows design
  have hchart : point.chart = frame * frameᵀ := rfl
  have hsymm : point.chartᵀ = point.chart := point.isSymmetric
  have hfloor : ∀ atomIndex, 0 < point.weight atomIndex + v :=
    crux.weight_add_value_pos_of_tightDir htight
  have hcardOf : ∀ triple ∈ family, triple.card = 3 := fun triple hmem =>
    ((mem_chartArgmaxFamily_iff point triple).mp hmem).1
  have hactiveValue : ∀ triple ∈ family,
      chartBlockValue 3 ((point.chart, point.weight) :
        (Fin 6 → Fin 6 → ℝ) × (Fin 6 → ℝ)) triple = v := fun triple hmem =>
    le_antisymm (chartBlockValue_le_chartObjective point (hcardOf triple hmem))
      ((mem_chartArgmaxFamily_iff point triple).mp hmem).2
  -- the range vector of the normal
  set u : Fin 6 → ℝ := frame *ᵥ normal with hu
  have hPu : point.chart *ᵥ u = u := by
    rw [hu, hchart, Matrix.mulVec_mulVec, Matrix.mul_assoc, hparseval, Matrix.mul_one]
  have huu : u ⬝ᵥ u = normal ⬝ᵥ normal := ebRow_dotProduct_frame_mulVec_self hparseval normal
  have hPdot : ∀ x y : Fin 6 → ℝ, x ⬝ᵥ (point.chart *ᵥ y) = (point.chart *ᵥ x) ⬝ᵥ y :=
    fun x y => by rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm]
  have hzeta_u : zeta ⬝ᵥ u = 0 := by
    rw [← hPu, hPdot, hzeta, zero_dotProduct]
  have hu_zeta : u ⬝ᵥ zeta = 0 := by
    rw [dotProduct_comm]
    exact hzeta_u
  have hu_frame : ∀ vec : Fin 6 → ℝ, u ⬝ᵥ vec = normal ⬝ᵥ (frameᵀ *ᵥ vec) := fun vec => by
    rw [hu, dotProduct_comm (frame *ᵥ normal) vec, Matrix.dotProduct_mulVec vec frame normal,
      ← Matrix.mulVec_transpose frame vec]
    exact dotProduct_comm _ _
  have hu_P : ∀ vec : Fin 6 → ℝ, u ⬝ᵥ (point.chart *ᵥ vec) = u ⬝ᵥ vec :=
    fun vec => by rw [hPdot, hPu]
  have hzeta_P : ∀ vec : Fin 6 → ℝ, zeta ⬝ᵥ (point.chart *ᵥ vec) = 0 :=
    fun vec => by rw [hPdot, hzeta, zero_dotProduct]
  -- the skew and its images
  set skew := normalSkew zeta u with hskewdef
  have hskew : skewᵀ = -skew := normalSkew_transpose zeta u
  have hK : ∀ vec : Fin 6 → ℝ, skew *ᵥ vec = (u ⬝ᵥ vec) • zeta - (zeta ⬝ᵥ vec) • u :=
    fun vec => by rw [hskewdef, normalSkew_mulVec]
  have hKP : ∀ vec : Fin 6 → ℝ, skew *ᵥ (point.chart *ᵥ vec) = (u ⬝ᵥ vec) • zeta :=
    fun vec => by rw [hK, hu_P, hzeta_P, zero_smul, sub_zero]
  have hPK : ∀ vec : Fin 6 → ℝ, point.chart *ᵥ (skew *ᵥ vec) = -((zeta ⬝ᵥ vec) • u) :=
    fun vec => by
      rw [hK, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hzeta, hPu, smul_zero,
        zero_sub]
  have hKu : skew *ᵥ u = (u ⬝ᵥ u) • zeta := by
    rw [hK, hzeta_u, zero_smul, sub_zero]
  have hKzeta : skew *ᵥ zeta = -((zeta ⬝ᵥ zeta) • u) := by
    rw [hK, hu_zeta, zero_smul, zero_sub]
  -- the slope image and the flatness
  have hslope : ∀ vec : Fin 6 → ℝ, chartSlopeMatrix point.chart skew 0 *ᵥ vec
      = (2 * (u ⬝ᵥ vec)) • zeta + (2 * (zeta ⬝ᵥ vec)) • u := by
    intro vec
    have hdiagZero : Matrix.diagonal (0 : Fin 6 → ℝ) = 0 := Matrix.diagonal_zero
    rw [chartSlopeMatrix, hdiagZero, sub_zero, Matrix.smul_mulVec, Matrix.sub_mulVec,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hKP, hPK]
    module
  have hflatValue : ∀ vec : Fin 6 → ℝ,
      chartFlatFunctional point.chart skew 0 vec = 4 * ((u ⬝ᵥ vec) * (zeta ⬝ᵥ vec)) := by
    intro vec
    rw [chartFlatFunctional, hslope, dotProduct_add, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, dotProduct_comm vec zeta, dotProduct_comm vec u]
    ring
  have hslopeNonpos : ∀ triple ∈ family,
      chartFlatFunctional point.chart skew 0 (tightDir triple) ≤ 0 := by
    intro triple hmem
    have hpair := hslopePair triple hmem
    rw [hflatValue, hu_frame]
    linarith
  -- the straight curvature at each vector
  have hKK : ∀ vec : Fin 6 → ℝ, skew *ᵥ (skew *ᵥ vec)
      = (-((u ⬝ᵥ vec) * (zeta ⬝ᵥ zeta))) • u + (-((zeta ⬝ᵥ vec) * (u ⬝ᵥ u))) • zeta := by
    intro vec
    rw [hK vec, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hKzeta, hKu]
    module
  have hcurv : ∀ vec : Fin 6 → ℝ,
      vec ⬝ᵥ (chartStraightCurvatureMatrix point.chart skew *ᵥ vec)
        = 4 * (zeta ⬝ᵥ vec) ^ 2 * (normal ⬝ᵥ normal)
          - 4 * (u ⬝ᵥ vec) ^ 2 * (zeta ⬝ᵥ zeta) := by
    intro vec
    have hfirst : (point.chart * skew * skew) *ᵥ vec
        = (-((u ⬝ᵥ vec) * (zeta ⬝ᵥ zeta))) • u := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hKK, Matrix.mulVec_add,
        Matrix.mulVec_smul, Matrix.mulVec_smul, hPu, hzeta, smul_zero, add_zero]
    have hsecond : (skew * point.chart * skew) *ᵥ vec
        = (-((zeta ⬝ᵥ vec) * (u ⬝ᵥ u))) • zeta := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hPK, Matrix.mulVec_neg,
        Matrix.mulVec_smul, hKu]
      module
    rw [chartStraightCurvatureMatrix, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      hfirst, hsecond, huu]
    simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul]
    rw [dotProduct_comm vec u, dotProduct_comm vec zeta]
    ring
  -- the gap form of a vector
  have hgap : ∀ x : Fin 6 → ℝ, x ⬝ᵥ (chartShiftedGap point.chart point.weight v *ᵥ x)
      = x ⬝ᵥ (point.chart *ᵥ x) - ∑ atomIndex, (point.weight atomIndex + v) * x atomIndex ^ 2 :=
    fun x => TransverseAtom.dotProduct_chartShiftedGap_mulVec_self point x
  -- the Löwner lifts and the test vectors
  set lift : Finset (Fin 6) → (Fin 6 → ℝ) := fun triple =>
    if hcard : triple.card = 3 then
      extendVec hcard (((restrictRows hcard frame)ᵀ)⁻¹ *ᵥ normal) else 0 with hliftdef
  set testVec : Finset (Fin 6) → (Fin 6 → ℝ) := fun triple =>
    (-2 * (zeta ⬝ᵥ tightDir triple)) • lift triple with htestdef
  have hliftFacts : ∀ triple ∈ family,
      (∀ atomIndex, atomIndex ∉ triple → lift triple atomIndex = 0)
        ∧ lift triple ⬝ᵥ (point.chart *ᵥ lift triple) = normal ⬝ᵥ normal
        ∧ lift triple ⬝ᵥ u = normal ⬝ᵥ normal
        ∧ lift triple ≠ 0 := by
    intro triple hmem
    have hcard := hcardOf triple hmem
    have hlift : lift triple = extendVec hcard (((restrictRows hcard frame)ᵀ)⁻¹ *ᵥ normal) := by
      show (if hc : triple.card = 3 then
        extendVec hc (((restrictRows hc frame)ᵀ)⁻¹ *ᵥ normal) else 0) = _
      split_ifs
      rfl
    have hdetV : (restrictRows hcard frame).det ≠ 0 :=
      det_scaledAtomRows_submatrix_ne_zero design hcard hfloor (hactiveValue triple hmem)
    have hunitT : IsUnit (restrictRows hcard frame)ᵀ.det := by
      rw [Matrix.det_transpose]
      exact isUnit_iff_ne_zero.mpr hdetV
    set g : Fin 3 → ℝ := ((restrictRows hcard frame)ᵀ)⁻¹ *ᵥ normal with hg
    have hVg : (restrictRows hcard frame)ᵀ *ᵥ g = normal := by
      rw [hg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunitT, Matrix.one_mulVec]
    have hgne : g ≠ 0 := fun hzero => hnormal (by rw [← hVg, hzero, Matrix.mulVec_zero])
    have hsupp : ∀ atomIndex, atomIndex ∉ triple → extendVec hcard g atomIndex = 0 :=
      fun atomIndex hnot => extendVec_apply_of_notMem hcard g hnot
    rw [hlift]
    refine ⟨hsupp, ?_, ?_, extendVec_ne_zero hcard hgne⟩
    · rw [dotProduct_eq_restrict_of_support hcard hsupp,
        restrictVec_mulVec_of_support hcard point.chart hsupp, restrictVec_extendVec, hchart,
        restrictMat_frame_mul_transpose, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, hVg]
    · rw [dotProduct_eq_restrict_of_support hcard hsupp, restrictVec_extendVec, hu,
        restrictVec_frame_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hVg]
  have hsupport : ∀ triple ∈ family, ∀ atomIndex, atomIndex ∉ triple →
      testVec triple atomIndex = 0 := by
    intro triple hmem atomIndex hnot
    simp only [htestdef, Pi.smul_apply, smul_eq_mul]
    rw [(hliftFacts triple hmem).1 atomIndex hnot, mul_zero]
  -- the straight coefficient at a test vector of a flat triple
  have hcoef : ∀ triple ∈ family, (u ⬝ᵥ tightDir triple) * (zeta ⬝ᵥ tightDir triple) = 0 →
      straightSecondCoefficient point skew 0 (tightDir triple) (testVec triple)
        = -(4 * (zeta ⬝ᵥ tightDir triple) ^ 2
            * ∑ atomIndex, (point.weight atomIndex + v) * lift triple atomIndex ^ 2)
          - 4 * (u ⬝ᵥ tightDir triple) ^ 2 * (zeta ⬝ᵥ zeta) := by
    intro triple hmem hprod
    obtain ⟨-, hfP, hfu, -⟩ := hliftFacts triple hmem
    have hsymS : tightDir triple ⬝ᵥ (chartSlopeMatrix point.chart skew 0 *ᵥ testVec triple)
        = testVec triple ⬝ᵥ (chartSlopeMatrix point.chart skew 0 *ᵥ tightDir triple) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        ebRow_chartSlopeMatrix_zero_transpose point.isSymmetric hskew, dotProduct_comm]
    rw [straightSecondCoefficient, rayleighCoefficientTwo, hsymS, hslope, hcurv]
    simp only [htestdef, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      dotProduct_add]
    rw [hgap, hfP, hfu]
    linear_combination (-8 * (lift triple ⬝ᵥ zeta)) * hprod
  -- each multiplier has a negative average
  have hzeroSum : ∑ atomIndex : Fin 6, (0 : Fin 6 → ℝ) atomIndex = 0 := by simp
  refine crux.false_of_forall_packageMultiplier_neg_average_of_slope_nonpos hskew hzeroSum htight
    hsupport hslopeNonpos (fun multiplier hassembly hnonneg hmulSum hcommute hvanish => ?_)
  -- a triple with a positive multiplier is flat
  have hprodZero : ∀ triple ∈ family, 0 < multiplier triple →
      (u ⬝ᵥ tightDir triple) * (zeta ⬝ᵥ tightDir triple) = 0 := by
    intro triple hmem hpos
    by_contra hne
    have hpair := hslopePair triple hmem
    rw [← hu_frame] at hpair
    have hslopeNeg : chartFlatFunctional point.chart skew 0 (tightDir triple) < 0 := by
      rw [hflatValue]
      have hlt := lt_of_le_of_ne hpair hne
      linarith
    exact hpos.ne' (hvanish triple hmem hslopeNeg)
  obtain ⟨witness, hwitness, hwitnessPos, hwitnessCase⟩ :=
    hcone multiplier hassembly hnonneg hmulSum hcommute (fun triple hmem hneg => by
      have hslopeNeg : chartFlatFunctional point.chart skew 0 (tightDir triple) < 0 := by
        rw [hflatValue, hu_frame]
        linarith
      exact hvanish triple hmem hslopeNeg)
  have hsigmaNonneg : ∀ triple : Finset (Fin 6),
      0 ≤ ∑ atomIndex, (point.weight atomIndex + v) * lift triple atomIndex ^ 2 :=
    fun triple => Finset.sum_nonneg fun atomIndex _ =>
      mul_nonneg (hfloor atomIndex).le (sq_nonneg _)
  have hfirstNonneg : ∀ triple : Finset (Fin 6),
      0 ≤ 4 * (zeta ⬝ᵥ tightDir triple) ^ 2
        * ∑ atomIndex, (point.weight atomIndex + v) * lift triple atomIndex ^ 2 :=
    fun triple => mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (hsigmaNonneg triple)
  have hsecondNonneg : ∀ triple : Finset (Fin 6),
      0 ≤ 4 * (u ⬝ᵥ tightDir triple) ^ 2 * (zeta ⬝ᵥ zeta) :=
    fun triple => mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
      (dotProduct_self_nonneg zeta)
  have hterm : ∀ triple ∈ family, multiplier triple
      * straightSecondCoefficient point skew 0 (tightDir triple) (testVec triple) ≤ 0 := by
    intro triple hmem
    rcases eq_or_lt_of_le (hnonneg triple hmem) with hzero | hpos
    · rw [← hzero, zero_mul]
    · rw [hcoef triple hmem (hprodZero triple hmem hpos)]
      have hfirst := hfirstNonneg triple
      have hsecond := hsecondNonneg triple
      exact mul_nonpos_of_nonneg_of_nonpos hpos.le (by linarith)
  have hwitnessTerm : multiplier witness
      * straightSecondCoefficient point skew 0 (tightDir witness) (testVec witness) < 0 := by
    rw [hcoef witness hwitness (hprodZero witness hwitness hwitnessPos)]
    have hfirst := hfirstNonneg witness
    have hsecond := hsecondNonneg witness
    refine mul_neg_of_pos_of_neg hwitnessPos ?_
    rcases hwitnessCase with hbetaNe | ⟨hzetaNe, halphaNe⟩
    · obtain ⟨-, -, -, hliftNe⟩ := hliftFacts witness hwitness
      obtain ⟨atomIndex, hatom⟩ := Function.ne_iff.mp hliftNe
      have hsigmaPos : 0 < ∑ atomIndex, (point.weight atomIndex + v)
          * lift witness atomIndex ^ 2 := by
        refine Finset.sum_pos' (fun other _ => mul_nonneg (hfloor other).le (sq_nonneg _))
          ⟨atomIndex, Finset.mem_univ _, mul_pos (hfloor atomIndex) ?_⟩
        have hentry : lift witness atomIndex ≠ 0 := hatom
        positivity
      have hsq : 0 < (zeta ⬝ᵥ tightDir witness) ^ 2 := by positivity
      have hprod : 0 < 4 * (zeta ⬝ᵥ tightDir witness) ^ 2
          * ∑ atomIndex, (point.weight atomIndex + v) * lift witness atomIndex ^ 2 :=
        mul_pos (mul_pos (by norm_num) hsq) hsigmaPos
      linarith
    · have halphaNe' : u ⬝ᵥ tightDir witness ≠ 0 := by
        rw [hu_frame]
        exact halphaNe
      have hsq : 0 < (u ⬝ᵥ tightDir witness) ^ 2 := by positivity
      have hprod : 0 < 4 * (u ⬝ᵥ tightDir witness) ^ 2 * (zeta ⬝ᵥ zeta) :=
        mul_pos (mul_pos (by norm_num) hsq) (dotProduct_self_pos_of_ne_zero hzetaNe)
      linarith
  have hsumNeg : ∑ triple ∈ family, multiplier triple
      * straightSecondCoefficient point skew 0 (tightDir triple) (testVec triple) < 0 :=
    calc ∑ triple ∈ family, multiplier triple
          * straightSecondCoefficient point skew 0 (tightDir triple) (testVec triple)
        < ∑ triple ∈ family, (0 : ℝ) :=
          Finset.sum_lt_sum hterm ⟨witness, hwitness, hwitnessTerm⟩
      _ = 0 := Finset.sum_const_zero
  exact hsumNeg

/-- **THE SIGN LAW OF A NORMAL, AT EACH COUNT.**  Fix a label `c` and a nonzero vector `n` of
`ℝ³`.  For each tight selection of a crux, some argmax triple `T` has
`(n ⬝ Wᵀ y_T) (y_T - P y_T)_c < 0`.  The kernel vector of the normal skew is `ζ = P e_c - e_c`,
with `ζ ⬝ y_T = - (y_T - P y_T)_c`.  If no product is negative, the normal skew has no positive
flat functional, and the average `Σ_T μ_T (y_T - P y_T)_c² = (1 - (t_c + v)) / 6` is positive
for each multiplier.  There is no hypothesis on the number of the argmax triples. -/
theorem SixThreeCrux.exists_mul_neg_of_normal_ne_zero (crux : SixThreeCrux)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    {normal : Fin 3 → ℝ} (hnormal : normal ≠ 0) (label : Fin 6) :
    ∃ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      (normal ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple))
        * (tightDir triple label
          - ((chartPointOfDesign crux.design).chart *ᵥ tightDir triple) label) < 0 := by
  classical
  by_contra hnone
  have hall : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      0 ≤ (normal ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple))
        * (tightDir triple label
          - ((chartPointOfDesign crux.design).chart *ᵥ tightDir triple) label) :=
    fun triple hmem => le_of_not_gt fun hlt => hnone ⟨triple, hmem, hlt⟩
  have hsymm : (chartPointOfDesign crux.design).chartᵀ = (chartPointOfDesign crux.design).chart :=
    (chartPointOfDesign crux.design).isSymmetric
  obtain ⟨zeta, hzetaDef⟩ : ∃ zeta : Fin 6 → ℝ,
      zeta = (chartPointOfDesign crux.design).chart *ᵥ Pi.single label (1 : ℝ)
        - Pi.single label (1 : ℝ) := ⟨_, rfl⟩
  have hzeta : (chartPointOfDesign crux.design).chart *ᵥ zeta = 0 := by
    rw [hzetaDef, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
      (chartPointOfDesign crux.design).isIdempotent, sub_self]
  have hzetaDot : ∀ vec : Fin 6 → ℝ,
      zeta ⬝ᵥ vec = -(vec label - ((chartPointOfDesign crux.design).chart *ᵥ vec) label) := by
    intro vec
    rw [hzetaDef, sub_dotProduct, single_dotProduct, one_mul,
      ← TransverseAtom.dotProduct_mulVec_of_symm hsymm, single_dotProduct, one_mul]
    ring
  refine crux.false_of_normalSkew htight hnormal hzeta
    (fun triple hmem => ?_) (fun multiplier hassembly hnonneg _ hcommute _ => ?_)
  · rw [hzetaDot (tightDir triple), mul_neg]
    linarith [hall triple hmem]
  · by_contra hnoWitness
    have hzeroTerms : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * (tightDir triple label
          - ((chartPointOfDesign crux.design).chart *ᵥ tightDir triple) label) ^ 2 = 0 := by
      intro triple hmem
      rcases eq_or_lt_of_le (hnonneg triple hmem) with hzero | hpos
      · rw [← hzero, zero_mul]
      · have hdot : zeta ⬝ᵥ tightDir triple = 0 := by
          by_contra hne
          exact hnoWitness ⟨triple, hmem, hpos, Or.inl hne⟩
        have hpart : tightDir triple label
            - ((chartPointOfDesign crux.design).chart *ᵥ tightDir triple) label = 0 := by
          have hvalue := hzetaDot (tightDir triple)
          rw [hdot] at hvalue
          linarith
        rw [hpart]
        ring
    have hsum := crux.sum_multiplier_sub_chart_mulVec_sq_eq htight hassembly hcommute label
    rw [Finset.sum_eq_zero hzeroTerms] at hsum
    have hlt : (chartPointOfDesign crux.design).weight label
        + chartObjective (chartPointOfDesign crux.design) < 1 := levelWeight_lt_one crux label
    have hpos : 0 < (1 - ((chartPointOfDesign crux.design).weight label
        + chartObjective (chartPointOfDesign crux.design))) * (6 : ℝ)⁻¹ :=
      mul_pos (by linarith) (by norm_num)
    linarith

/-- **THE SIGN LAW OF A NORMAL, THE POSITIVE SIDE.**  Fix a label `c` and a nonzero vector `n` of
`ℝ³`.  For each tight selection of a crux, some argmax triple `T` has
`0 < (n ⬝ Wᵀ y_T) (y_T - P y_T)_c`.  This is the sign law at the vector `-n`. -/
theorem SixThreeCrux.exists_mul_pos_of_normal_ne_zero (crux : SixThreeCrux)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    {normal : Fin 3 → ℝ} (hnormal : normal ≠ 0) (label : Fin 6) :
    ∃ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      0 < (normal ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple))
        * (tightDir triple label
          - ((chartPointOfDesign crux.design).chart *ᵥ tightDir triple) label) := by
  obtain ⟨triple, hmem, hneg⟩ := crux.exists_mul_neg_of_normal_ne_zero htight
    (neg_ne_zero.mpr hnormal) label
  refine ⟨triple, hmem, ?_⟩
  rw [neg_dotProduct, neg_mul] at hneg
  linarith

/-- **THE TIGHT VECTORS OFF ONE LABEL SPAN, AT EACH COUNT.**  Fix a label `c`.  For each tight
selection of a crux, a vector of `ℝ³` is zero if it is orthogonal to the tight vector `Wᵀ y_T`
of each argmax triple with `(y_T - P y_T)_c ≠ 0`.  This follows from the sign law of a normal.
There is no hypothesis on the number of the argmax triples. -/
theorem SixThreeCrux.normal_eq_zero_of_perp_off_label (crux : SixThreeCrux)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (label : Fin 6) (normal : Fin 3 → ℝ)
    (hperp : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      tightDir triple label
          - ((chartPointOfDesign crux.design).chart *ᵥ tightDir triple) label ≠ 0 →
        normal ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple) = 0) : normal = 0 := by
  by_contra hnormal
  obtain ⟨triple, hmem, hneg⟩ := crux.exists_mul_neg_of_normal_ne_zero htight hnormal label
  by_cases hlabel : tightDir triple label
      - ((chartPointOfDesign crux.design).chart *ᵥ tightDir triple) label = 0
  · rw [hlabel, mul_zero] at hneg
    exact lt_irrefl 0 hneg
  · rw [hperp triple hmem hlabel, zero_mul] at hneg
    exact lt_irrefl 0 hneg

/-- **THE TIGHT VECTORS OF A CRUX SPAN, AT EACH COUNT.**  For each tight selection of a crux, a
vector of `ℝ³` that is orthogonal to the tight vector `Wᵀ y_T` of each argmax triple is zero.
There is no hypothesis on the number of the argmax triples.  The kernel has this theorem at six
argmax triples (`Gtz.SixThreeCrux.normal_eq_zero_of_card_eq_six`). -/
theorem SixThreeCrux.normal_eq_zero_of_forall_perp (crux : SixThreeCrux)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (normal : Fin 3 → ℝ)
    (hperp : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      normal ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple) = 0) : normal = 0 :=
  crux.normal_eq_zero_of_perp_off_label htight 0 normal fun triple hmem _ => hperp triple hmem

/-- **THE KERNEL PARTS OFF ONE PLANE SPAN, AT EACH COUNT.**  Take one multiplier with the assembly
package and a vector `n` of `ℝ³` that is not orthogonal to each positive tight vector of this
multiplier.  Then a vector `ζ` in the kernel of the chart is zero if it is orthogonal to the
tight direction of each argmax triple with `n ⬝ Wᵀ y_T ≠ 0`.  The dyad assembly is the same for
each multiplier, so each multiplier has a positive triple off the plane of `n`. -/
theorem SixThreeCrux.kernelVec_eq_zero_of_perp_off_plane (crux : SixThreeCrux)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)} {multiplier : Finset (Fin 6) → ℝ}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hnonneg : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      0 ≤ multiplier triple)
    (hcommute : (chartPointOfDesign crux.design).chart
        * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir
      = chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir * (chartPointOfDesign crux.design).chart)
    {normal : Fin 3 → ℝ}
    (hoff : ∃ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      0 < multiplier triple
        ∧ normal ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple) ≠ 0)
    {zeta : Fin 6 → ℝ} (hzeta : (chartPointOfDesign crux.design).chart *ᵥ zeta = 0)
    (hperp : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      normal ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple) ≠ 0 →
        zeta ⬝ᵥ tightDir triple = 0) : zeta = 0 := by
  classical
  by_contra hzetaNe
  obtain ⟨base, hbase, hbasePos, hbaseNe⟩ := hoff
  have hnormal : normal ≠ 0 := by
    intro hzero
    refine hbaseNe ?_
    rw [hzero, zero_dotProduct]
  refine crux.false_of_normalSkew htight hnormal hzeta
    (fun triple hmem => ?_) (fun other hotherAssembly hotherNonneg _ hotherCommute _ => ?_)
  · by_cases hdot : normal ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple) = 0
    · exact le_of_eq (by rw [hdot, zero_mul])
    · exact le_of_eq (by rw [hperp triple hmem hdot, mul_zero])
  · by_contra hall
    have hotherPerp : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        0 < other triple →
          normal ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple) = 0 := by
      intro triple hmem hpos
      by_contra hne
      exact hall ⟨triple, hmem, hpos, Or.inr ⟨hzetaNe, hne⟩⟩
    have hkill := crux.dyadAssembly_mulVec_eq_zero_of_perp hotherNonneg hotherPerp
    have heq : dyadAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          (rangeTightVec crux tightDir)
        = dyadAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) other
          (rangeTightVec crux tightDir) :=
      crux.eq_of_forall_row_form_eq dyadAssembly_transpose dyadAssembly_transpose
        fun atomIndex => by
          rw [crux.dotProduct_dyadAssembly_mulVec_row htight hassembly hcommute atomIndex,
            crux.dotProduct_dyadAssembly_mulVec_row htight hotherAssembly hotherCommute
              atomIndex]
    have hquad := dotProduct_dyadAssembly_mulVec
      (family := chartArgmaxFamily (chartPointOfDesign crux.design)) (mult := multiplier)
      (vec := rangeTightVec crux tightDir) normal
    rw [heq, hkill, dotProduct_zero] at hquad
    have hsumPos : 0 < ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * (rangeTightVec crux tightDir triple ⬝ᵥ normal) ^ 2 := by
      refine Finset.sum_pos'
        (fun triple hmem => mul_nonneg (hnonneg triple hmem) (sq_nonneg _))
        ⟨base, hbase, mul_pos hbasePos ?_⟩
      have hne : rangeTightVec crux tightDir base ⬝ᵥ normal ≠ 0 := by
        rw [dotProduct_comm]
        exact hbaseNe
      positivity
    linarith

/-- **THE SIGN LAW OF A KERNEL VECTOR, AT EACH COUNT.**  Fix a label `c` and a nonzero vector `ζ`
in the kernel of the chart.  For each tight selection of a crux, some argmax triple `T` has
`(P y_T)_c (ζ ⬝ y_T) < 0`.  The normal of the normal skew is the frame row `w_c`, with
`w_c ⬝ Wᵀ y_T = (P y_T)_c`.  If no product is negative, the normal skew of `-ζ` has no positive
flat functional, and the average `Σ_T μ_T (P y_T)_c² = (t_c + v) / 6` is positive for each
multiplier.  There is no hypothesis on the number of the argmax triples. -/
theorem SixThreeCrux.exists_mul_neg_of_kernelVec_ne_zero (crux : SixThreeCrux)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    {zeta : Fin 6 → ℝ} (hzeta : (chartPointOfDesign crux.design).chart *ᵥ zeta = 0)
    (hzetaNe : zeta ≠ 0) (label : Fin 6) :
    ∃ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      ((chartPointOfDesign crux.design).chart *ᵥ tightDir triple) label
        * (zeta ⬝ᵥ tightDir triple) < 0 := by
  classical
  by_contra hnone
  have hall : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      0 ≤ ((chartPointOfDesign crux.design).chart *ᵥ tightDir triple) label
        * (zeta ⬝ᵥ tightDir triple) :=
    fun triple hmem => le_of_not_gt fun hlt => hnone ⟨triple, hmem, hlt⟩
  have hrowNe : scaledAtomRows crux.design label ≠ 0 := by
    rw [scaledAtomRows_row]
    exact smul_ne_zero (Real.sqrt_pos.mpr (crux.design.weight_pos label)).ne'
      (atom_ne_zero_of_stressFree crux.design crux.isStressFreeDesign label)
  have hnegZeta : (chartPointOfDesign crux.design).chart *ᵥ (-zeta) = 0 := by
    rw [Matrix.mulVec_neg, hzeta, neg_zero]
  refine crux.false_of_normalSkew htight hrowNe hnegZeta
    (fun triple hmem => ?_) (fun multiplier hassembly hnonneg _ hcommute _ => ?_)
  · rw [neg_dotProduct, mul_neg, ← chart_mulVec_apply_eq_row_dotProduct]
    linarith [hall triple hmem]
  · by_contra hnoWitness
    have hzeroTerms : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple
          * ((chartPointOfDesign crux.design).chart *ᵥ tightDir triple) label ^ 2 = 0 := by
      intro triple hmem
      rcases eq_or_lt_of_le (hnonneg triple hmem) with hzero | hpos
      · rw [← hzero, zero_mul]
      · have hdot : scaledAtomRows crux.design label
            ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple) = 0 := by
          by_contra hne
          exact hnoWitness ⟨triple, hmem, hpos, Or.inr ⟨neg_ne_zero.mpr hzetaNe, hne⟩⟩
        rw [chart_mulVec_apply_eq_row_dotProduct, hdot]
        ring
    have hcommuteBlock : (chartPointOfDesign crux.design).chart
        * chartAssemblyMatrix (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir
        = chartAssemblyMatrix (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir * (chartPointOfDesign crux.design).chart := hcommute
    have hsum := TransverseAtom.sum_multiplier_chart_mulVec_sq_eq
      (chartPointOfDesign crux.design) htight hassembly hcommuteBlock label
    rw [Finset.sum_eq_zero hzeroTerms] at hsum
    have hpos : 0 < ((chartPointOfDesign crux.design).weight label
        + chartObjective (chartPointOfDesign crux.design)) * (6 : ℝ)⁻¹ :=
      mul_pos (crux.weight_add_value_pos_of_tightDir htight label) (by norm_num)
    linarith

/-- **THE KERNEL PARTS OF THE TIGHT DIRECTIONS SPAN, AT EACH COUNT.**  For each tight selection
of a crux, a vector in the kernel of the chart that is orthogonal to the tight direction of
each argmax triple is zero.  The kernel parts `y_T - P y_T` then span the kernel of the chart.
This follows from the sign law of a kernel vector.  There is no hypothesis on the number of the
argmax triples. -/
theorem SixThreeCrux.kernelVec_eq_zero_of_forall_perp (crux : SixThreeCrux)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    {zeta : Fin 6 → ℝ} (hzeta : (chartPointOfDesign crux.design).chart *ᵥ zeta = 0)
    (hperp : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      zeta ⬝ᵥ tightDir triple = 0) : zeta = 0 := by
  by_contra hzetaNe
  obtain ⟨triple, hmem, hneg⟩ := crux.exists_mul_neg_of_kernelVec_ne_zero htight hzeta hzetaNe 0
  rw [hperp triple hmem, mul_zero] at hneg
  exact lt_irrefl 0 hneg

/-- **A SINGULAR QUADRIC HAS TWO DEAD TRIPLES.**  Let a nonzero vector `n` of `ℝ³` be orthogonal
to the positive tight vectors of one nonnegative multiplier.  Then two different argmax triples
have a zero multiplier and a tight vector that is not orthogonal to `n`.  The sign law of a
normal gives one triple with a negative product and one triple with a positive product, and a
triple with a positive multiplier has the product zero. -/
theorem SixThreeCrux.one_lt_card_filter_eq_zero_of_perp (crux : SixThreeCrux)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)} {multiplier : Finset (Fin 6) → ℝ}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hnonneg : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      0 ≤ multiplier triple)
    {normal : Fin 3 → ℝ} (hnormal : normal ≠ 0)
    (hperp : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      0 < multiplier triple →
        normal ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple) = 0) :
    1 < ((chartArgmaxFamily (chartPointOfDesign crux.design)).filter fun triple =>
      multiplier triple = 0
        ∧ normal ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple) ≠ 0).card := by
  classical
  obtain ⟨lower, hlower, hlowerNeg⟩ := crux.exists_mul_neg_of_normal_ne_zero htight hnormal 0
  obtain ⟨upper, hupper, hupperPos⟩ := crux.exists_mul_pos_of_normal_ne_zero htight hnormal 0
  have hdead : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      (normal ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple))
          * (tightDir triple 0
            - ((chartPointOfDesign crux.design).chart *ᵥ tightDir triple) 0) ≠ 0 →
      multiplier triple = 0
        ∧ normal ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple) ≠ 0 := by
    intro triple hmem hproduct
    have hne : normal ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple) ≠ 0 :=
      fun hzero => hproduct (by rw [hzero, zero_mul])
    refine ⟨?_, hne⟩
    rcases eq_or_lt_of_le (hnonneg triple hmem) with hzero | hpos
    · exact hzero.symm
    · exact absurd (hperp triple hmem hpos) hne
  refine Finset.one_lt_card.mpr ⟨lower, Finset.mem_filter.mpr ⟨hlower,
    hdead lower hlower hlowerNeg.ne⟩, upper, Finset.mem_filter.mpr ⟨hupper,
    hdead upper hupper hupperPos.ne'⟩, ?_⟩
  intro hsame
  rw [hsame] at hlowerNeg
  exact lt_asymm hlowerNeg hupperPos

/-- **AT MOST ONE ZERO MULTIPLIER GIVES THE REGULAR QUADRIC.**  Let one tight selection have one
multiplier with the assembly package that is zero at one argmax triple at most.  Then the
assembly quadric of the crux is regular.  A singular quadric has two dead triples. -/
theorem SixThreeCrux.hasRegularAssemblyQuadric_of_card_filter_eq_zero_le_one
    (crux : SixThreeCrux)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)} {multiplier : Finset (Fin 6) → ℝ}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hnonneg : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      0 ≤ multiplier triple)
    (hcommute : (chartPointOfDesign crux.design).chart
        * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir
      = chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir * (chartPointOfDesign crux.design).chart)
    (hzeros : ((chartArgmaxFamily (chartPointOfDesign crux.design)).filter fun triple =>
      multiplier triple = 0).card ≤ 1) :
    crux.HasRegularAssemblyQuadric := by
  classical
  refine crux.hasRegularAssemblyQuadric_of_spanning_package htight hassembly hnonneg hcommute
    fun normal hperp => ?_
  by_contra hnormal
  have htwo := crux.one_lt_card_filter_eq_zero_of_perp htight hnonneg hnormal hperp
  have hsubset : ((chartArgmaxFamily (chartPointOfDesign crux.design)).filter fun triple =>
        multiplier triple = 0
          ∧ normal ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple) ≠ 0).card
      ≤ ((chartArgmaxFamily (chartPointOfDesign crux.design)).filter fun triple =>
        multiplier triple = 0).card :=
    Finset.card_le_card fun triple hmem =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hmem).1, (Finset.mem_filter.mp hmem).2.1⟩
  omega

/-- **THE DEGREE LAW WITH ONE ZERO MULTIPLIER AT MOST.**  Let one tight selection have one
multiplier with the assembly package that is zero at one argmax triple at most.  Then the crux
has `5 + Σ_c (3 - d_c) < k`.  At seven argmax triples the hypothesis says that six triples or
more have a positive multiplier. -/
theorem SixThreeCrux.degreeDeficit_add_five_lt_card_of_card_filter_eq_zero_le_one
    (crux : SixThreeCrux)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)} {multiplier : Finset (Fin 6) → ℝ}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hnonneg : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      0 ≤ multiplier triple)
    (hcommute : (chartPointOfDesign crux.design).chart
        * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir
      = chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir * (chartPointOfDesign crux.design).chart)
    (hzeros : ((chartArgmaxFamily (chartPointOfDesign crux.design)).filter fun triple =>
      multiplier triple = 0).card ≤ 1) :
    5 + ∑ label : Fin 6, (3 - ((chartArgmaxFamily (chartPointOfDesign crux.design)).filter
        fun triple => label ∈ triple).card)
      < (chartArgmaxFamily (chartPointOfDesign crux.design)).card :=
  crux.degreeDeficit_add_five_lt_card_of_hasRegularAssemblyQuadric
    (crux.hasRegularAssemblyQuadric_of_card_filter_eq_zero_le_one htight hassembly hnonneg
      hcommute hzeros)

/-- **A POSITIVE MULTIPLIER GIVES THE REGULAR QUADRIC.**  Let one tight selection have one
multiplier with the assembly package that is positive at each argmax triple.  Then the assembly
quadric of the crux is regular, because the tight vectors of all argmax triples span `ℝ³`. -/
theorem SixThreeCrux.hasRegularAssemblyQuadric_of_pos_multiplier (crux : SixThreeCrux)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)} {multiplier : Finset (Fin 6) → ℝ}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hpos : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      0 < multiplier triple)
    (hcommute : (chartPointOfDesign crux.design).chart
        * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir
      = chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir * (chartPointOfDesign crux.design).chart) :
    crux.HasRegularAssemblyQuadric :=
  crux.hasRegularAssemblyQuadric_of_spanning_package htight hassembly
    (fun triple hmem => (hpos triple hmem).le) hcommute
    (fun normal hperp => crux.normal_eq_zero_of_forall_perp htight normal
      fun triple hmem => hperp triple hmem (hpos triple hmem))

/-- **A SINGULAR QUADRIC HAS A DEAD TRIPLE.**  Let a nonzero vector `n` of `ℝ³` be orthogonal to
the positive tight vectors of one multiplier with the assembly package.  Then some argmax
triple `T` has `n ⬝ Wᵀ y_T ≠ 0`, and EACH multiplier with the assembly package of this tight
selection is zero at `T`. -/
theorem SixThreeCrux.exists_dead_triple_of_perp (crux : SixThreeCrux)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)} {multiplier : Finset (Fin 6) → ℝ}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hnonneg : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      0 ≤ multiplier triple)
    (hcommute : (chartPointOfDesign crux.design).chart
        * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir
      = chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir * (chartPointOfDesign crux.design).chart)
    {normal : Fin 3 → ℝ} (hnormal : normal ≠ 0)
    (hperp : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      0 < multiplier triple →
        normal ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple) = 0) :
    ∃ dead ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      normal ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir dead) ≠ 0
        ∧ ∀ other : Finset (Fin 6) → ℝ,
          (∀ atomIndex : Fin 6,
            ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
              other triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹) →
          (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design), 0 ≤ other triple) →
          ((chartPointOfDesign crux.design).chart
              * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design))
                other tightDir
            = chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design))
                other tightDir * (chartPointOfDesign crux.design).chart) →
          other dead = 0 := by
  obtain ⟨dead, hdead, hdeadNe⟩ : ∃ dead ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      normal ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir dead) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hnormal (crux.normal_eq_zero_of_forall_perp htight normal hall)
  refine ⟨dead, hdead, hdeadNe, fun other hotherAssembly hotherNonneg hotherCommute => ?_⟩
  have hkill := crux.dyadAssembly_mulVec_eq_zero_of_perp hnonneg hperp
  have heq : dyadAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) other
        (rangeTightVec crux tightDir)
      = dyadAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
        (rangeTightVec crux tightDir) :=
    crux.eq_of_forall_row_form_eq dyadAssembly_transpose dyadAssembly_transpose
      fun atomIndex => by
        rw [crux.dotProduct_dyadAssembly_mulVec_row htight hotherAssembly hotherCommute atomIndex,
          crux.dotProduct_dyadAssembly_mulVec_row htight hassembly hcommute atomIndex]
  have hquad := dotProduct_dyadAssembly_mulVec
    (family := chartArgmaxFamily (chartPointOfDesign crux.design)) (mult := other)
    (vec := rangeTightVec crux tightDir) normal
  rw [heq, hkill, dotProduct_zero] at hquad
  have hterm : other dead * (rangeTightVec crux tightDir dead ⬝ᵥ normal) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun triple hmem =>
      mul_nonneg (hotherNonneg triple hmem) (sq_nonneg _)).mp hquad.symm dead hdead
  rcases mul_eq_zero.mp hterm with hzero | hsq
  · exact hzero
  · exfalso
    refine hdeadNe ?_
    rw [dotProduct_comm]
    exact pow_eq_zero_iff two_ne_zero |>.mp hsq

/-! ## 7. The count six and the count seven -/

/-- **THE ASSEMBLY QUADRIC IS REGULAR AT SIX ARGMAX TRIPLES.**  The spanning law of the kernel at
count six (`Gtz.positiveSpanSixThree`) gives one spanning multiplier. -/
theorem SixThreeCrux.hasRegularAssemblyQuadric_of_card_eq_six (crux : SixThreeCrux)
    (hsix : (chartArgmaxFamily (chartPointOfDesign crux.design)).card = 6) :
    crux.HasRegularAssemblyQuadric := by
  obtain ⟨tightDir, multiplier, htight, hassembly, hannihilator, hnonneg, hmulSum, hweightSum,
    hcommute⟩ := crux.exists_tightSelection_assembly_annihilator
  exact crux.hasRegularAssemblyQuadric_of_spanning_package htight hassembly hnonneg hcommute
    (positiveSpanSixThree crux tightDir multiplier htight hassembly hannihilator hnonneg hmulSum
      hweightSum hcommute hsix)

/-- **THE DEGREE LAW AT COUNT SIX, THROUGH THE GORDAN DESCENT THEOREM.**  A crux with six argmax
triples has `Σ_c (3 - d_c) = 0`: each label is in three argmax triples or more.  This is the
theorem `Gtz.SixThreeCrux.three_le_card_filter_mem_chartArgmaxFamily_of_card_eq_six` of the
kernel.  Here it comes from the degree law at each count and the regular quadric at count six.
It has no open hypothesis. -/
theorem SixThreeCrux.sum_degreeDeficit_eq_zero_of_card_eq_six (crux : SixThreeCrux)
    (hsix : (chartArgmaxFamily (chartPointOfDesign crux.design)).card = 6) :
    ∑ label : Fin 6, (3 - ((chartArgmaxFamily (chartPointOfDesign crux.design)).filter
        fun triple => label ∈ triple).card) = 0 := by
  have hlaw := crux.degreeDeficit_add_five_lt_card_of_hasRegularAssemblyQuadric
    (crux.hasRegularAssemblyQuadric_of_card_eq_six hsix)
  omega

/-- **THE REGULAR QUADRIC LAW AT COUNT SEVEN.**  Each crux with seven argmax triples has a regular
assembly quadric.  THIS STATEMENT IS OPEN.  It is the one hypothesis of the degree law at count
seven. -/
def RegularAssemblyQuadricLawSeven : Prop :=
  ∀ crux : SixThreeCrux, (chartArgmaxFamily (chartPointOfDesign crux.design)).card = 7 →
    crux.HasRegularAssemblyQuadric

/-- The target gives the regular quadric law at count seven, because the target has no crux. -/
theorem regularAssemblyQuadricLawSeven_of_gtzWeighted (hgtz : GtzWeighted 6 3) :
    RegularAssemblyQuadricLawSeven :=
  fun crux => (not_gtzWeighted_six_three_of_sixThreeCrux crux hgtz).elim

/-- **THE DEGREE LAW AND ITS DUAL AT COUNT SEVEN, FROM THE REGULAR QUADRIC LAW.**  Let `d_c` be
the number of the argmax triples that hold the label `c`.  Under the regular quadric law, a crux
with seven argmax triples has `Σ_c (3 - d_c) ≤ 1` and `Σ_c (d_c - 4) ≤ 1`.  The level flip of
the crux has seven argmax triples, so the law gives its regular quadric too. -/
theorem SixThreeCrux.degreeLaw_of_card_eq_seven_of_regularAssemblyQuadricLaw
    (crux : SixThreeCrux) (hlaw : RegularAssemblyQuadricLawSeven)
    (hseven : (chartArgmaxFamily (chartPointOfDesign crux.design)).card = 7) :
    ∑ label : Fin 6, (3 - ((chartArgmaxFamily (chartPointOfDesign crux.design)).filter
          fun triple => label ∈ triple).card) ≤ 1
      ∧ ∑ label : Fin 6, (((chartArgmaxFamily (chartPointOfDesign crux.design)).filter
          fun triple => label ∈ triple).card - 4) ≤ 1 := by
  have hflipSeven : (chartArgmaxFamily (chartPointOfDesign (levelFlipCrux crux).design)).card
      = 7 := by
    rw [card_chartArgmaxFamily_levelFlipCrux]
    exact hseven
  exact ⟨crux.sum_degreeDeficit_le_one_of_card_eq_seven
      (crux.hasPositiveSpan_of_hasRegularAssemblyQuadric (hlaw crux hseven)) hseven,
    crux.sum_dualDegreeDeficit_le_one_of_card_eq_seven
      ((levelFlipCrux crux).hasPositiveSpan_of_hasRegularAssemblyQuadric
        (hlaw (levelFlipCrux crux) hflipSeven)) hseven⟩

end Gtz
