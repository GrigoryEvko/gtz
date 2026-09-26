/-
# The canonical stress of a tie

The Johnson matrix of `(6,3)` is SYMMETRIC: its entry `johnsonCoeff |C ∩ T|` reads only the
intersection size.  This module turns that one fact into an exact identity between ANY two
designs.  It then gets a positive Gordan stress with a closed form at every tie whose
non-dominating triples are coplanar (the condition NTC).

## 1. The exchange identity

For two `(6,3)` designs `D₀`, `D₁`, with `d_C = det P[C]` and `D_C = det(P[C] − 1/6)`,

    `Σ_C d_C(D₀) · D_C(D₁) = Σ_C D_C(D₀) · d_C(D₁)`     (`sum_shadowDeterminant_mul_uniformTripleDet_comm`).

No weight hypothesis enters, and no calculus.

## 2. The identity at a tie

At a uniform tie every dominating triple has `D_C = 0`.  Under NTC every non-dominating triple
has `d_C = 0`.  The left side then sums over the dominating triples, and the right side sums
over the non-dominating triples.  If also `D_C(D₀) ≤ 0` at every non-dominating triple, the
left side is at most zero at EVERY design.

## 3. The first-order form

Along every differentiable curve of designs through such a tie, the derivatives of the
dominating gap determinants carry the positive stress `d_C(D₀)`.  The proof is Fermat:
`d_C ≥ 0` everywhere, so a coplanar triple has a local minimum of `d_C` at the tie.

## 4 to 7. General weight

The weighted Johnson form `det(P − diag t)[C] = Σ_T wJ_t(C,T) d_T` holds at every design and
every parameter `t`.  Divided by `t^C`, the kernel is symmetric.  So the exchange identity
holds at every weight, and at a tie of any weight the stress is `μ_C = d_C / t^C`.

## 8. The bracket form of NTC

`d_{xyz} = t_x t_y t_z · [a_x a_y a_z]²`.  So the bracket form of NTC, the shape of the
coplanar-tie condition, gives the Plücker form with no translation lemma.

## 9 and 10. The frame chart

For rows `v_c` with a positive definite frame `S`, the chart Johnson identity is
`det(6 S_C − S) = Σ_T johnsonCoeff |C ∩ T| · det(V_T)²`.  Along a line of chart points the
exchange identity and Fermat give the stress `det(V_{T k})²` of the tight first-order forms.
`local_domination_of_coplanarUniformTie` gives the conclusion of
`local_domination_of_gapCertificate` from NTC, rank-two tight gaps and full rank only.

## 11 and 12. The four uniform ties

At ties A, B, C and D the loose triples are coplanar.  So the canonical stress gives the four
local theorems with no stress data.

## 13. The weight direction

A stress `μ` has the weight row `W_c = Σ_{C ∋ c} μ_C det(P − diag t)[C \ c]`.  The stress
vanishes on every weight direction of the simplex exactly when `W` is constant.
-/import Mathlib
import Gtz.Quantitative.JohnsonMinorForm
import Gtz.Reduction.UniformShareTwo
import Gtz.Quantitative.CauchyBinetLayerSum
import Gtz.Quantitative.RungThreeAggregate
import Gtz.Reduction.TieLocalTheorem
import Gtz.Design.PrimitiveTightClassification
import Gtz.LinAlg.PsdKit

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix
open Classical

/-! ## 1. The symmetric Johnson kernel and the exchange identity -/

/-- **THE KERNEL IS SYMMETRIC.**  The Johnson coefficient of `C` against `T` equals the
coefficient of `T` against `C`, so a bilinear form through the kernel is symmetric. -/
theorem sum_mul_sum_johnsonCoeff_comm (f g : Finset (Fin 6) → ℝ) :
    ∑ C ∈ uniformTriples, f C * ∑ T ∈ uniformTriples, johnsonCoeff ((C ∩ T).card) * g T
      = ∑ C ∈ uniformTriples, g C * ∑ T ∈ uniformTriples, johnsonCoeff ((C ∩ T).card) * f T := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun C _ => ?_
  rw [Finset.inter_comm]
  ring

/-- The Johnson form at a member of the twenty triples, divided by `216`. -/
theorem uniformTripleDet_eq_johnson_div (D : WeightedDesign 6 3) {C : Finset (Fin 6)}
    (hC : C ∈ uniformTriples) :
    uniformTripleDet D C
      = (1 / 216) * ∑ T ∈ uniformTriples, johnsonCoeff ((C ∩ T).card) * shadowDeterminant D T := by
  have h := uniformTripleDet_eq_sum_johnsonCoeff_of_card D (mem_uniformTriples.mp hC)
  rw [← h]
  ring

/-- **THE EXCHANGE IDENTITY.**  For ANY two `(6,3)` designs, the squared Plücker vector of the
first paired with the uniform gap determinants of the second equals the gap determinants of
the first paired with the squared Plücker vector of the second.  The reason is the symmetry
of the Johnson matrix.  No weight hypothesis enters. -/
theorem sum_shadowDeterminant_mul_uniformTripleDet_comm (D₀ D₁ : WeightedDesign 6 3) :
    ∑ C ∈ uniformTriples, shadowDeterminant D₀ C * uniformTripleDet D₁ C
      = ∑ C ∈ uniformTriples, uniformTripleDet D₀ C * shadowDeterminant D₁ C := by
  have hL : ∑ C ∈ uniformTriples, shadowDeterminant D₀ C * uniformTripleDet D₁ C
      = (1 / 216) * ∑ C ∈ uniformTriples, shadowDeterminant D₀ C
          * ∑ T ∈ uniformTriples, johnsonCoeff ((C ∩ T).card) * shadowDeterminant D₁ T := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun C hC => ?_
    rw [uniformTripleDet_eq_johnson_div D₁ hC]
    ring
  have hR : ∑ C ∈ uniformTriples, uniformTripleDet D₀ C * shadowDeterminant D₁ C
      = (1 / 216) * ∑ C ∈ uniformTriples, shadowDeterminant D₁ C
          * ∑ T ∈ uniformTriples, johnsonCoeff ((C ∩ T).card) * shadowDeterminant D₀ T := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun C hC => ?_
    rw [uniformTripleDet_eq_johnson_div D₀ hC]
    ring
  rw [hL, hR, sum_mul_sum_johnsonCoeff_comm]

/-! ## 2. The identity at a tie -/

/-- **Non-dominating equals coplanar.**  Every triple that does not dominate has a zero
squared Plücker coordinate: its three atoms are linearly dependent. -/
def NonDominatingCoplanar (D : WeightedDesign 6 3) : Prop :=
  ∀ C : Finset (Fin 6), C.card = 3 → ¬ Dominates D C → shadowDeterminant D C = 0

/-- At a uniform tie, every dominating triple has a zero uniform gap determinant. -/
theorem uniformTripleDet_eq_zero_of_isTie_of_dominates (D : WeightedDesign 6 3)
    (huniform : ∀ c, D.weight c = 1 / 6) (htie : IsTie D) {C : Finset (Fin 6)}
    (hC : C.card = 3) (hdom : Dominates D C) : uniformTripleDet D C = 0 := by
  have hbridge := uniformTripleDet_mul_216_eq_det_subsetSum_sub_one D huniform hC
  rw [det_subsetSum_sub_one_eq_zero_of_isTie_of_dominates D htie hC hdom] at hbridge
  linarith

/-- **THE TIE READING OF THE EXCHANGE IDENTITY.**  At a uniform tie whose non-dominating
triples are coplanar, the stress-weighted sum of the dominating gap determinants at ANY
design `D₁` equals a sum over the non-dominating triples of the tie. -/
theorem sum_dominating_shadow_mul_uniformTripleDet_eq (D₀ D₁ : WeightedDesign 6 3)
    (huniform : ∀ c, D₀.weight c = 1 / 6) (htie : IsTie D₀) (hcop : NonDominatingCoplanar D₀) :
    ∑ C ∈ uniformTriples.filter (fun C => Dominates D₀ C),
        shadowDeterminant D₀ C * uniformTripleDet D₁ C
      = ∑ C ∈ uniformTriples.filter (fun C => ¬ Dominates D₀ C),
          uniformTripleDet D₀ C * shadowDeterminant D₁ C := by
  classical
  have hex := sum_shadowDeterminant_mul_uniformTripleDet_comm D₀ D₁
  rw [← Finset.sum_filter_add_sum_filter_not uniformTriples (fun C => Dominates D₀ C)] at hex
  rw [← Finset.sum_filter_add_sum_filter_not uniformTriples (fun C => Dominates D₀ C)
    (fun C => uniformTripleDet D₀ C * shadowDeterminant D₁ C)] at hex
  have hzero1 : ∑ C ∈ uniformTriples.filter (fun C => ¬ Dominates D₀ C),
      shadowDeterminant D₀ C * uniformTripleDet D₁ C = 0 := by
    refine Finset.sum_eq_zero fun C hC => ?_
    rw [Finset.mem_filter] at hC
    rw [hcop C (mem_uniformTriples.mp hC.1) hC.2, zero_mul]
  have hzero2 : ∑ C ∈ uniformTriples.filter (fun C => Dominates D₀ C),
      uniformTripleDet D₀ C * shadowDeterminant D₁ C = 0 := by
    refine Finset.sum_eq_zero fun C hC => ?_
    rw [Finset.mem_filter] at hC
    rw [uniformTripleDet_eq_zero_of_isTie_of_dominates D₀ huniform htie
      (mem_uniformTriples.mp hC.1) hC.2, zero_mul]
  linarith

/-- **THE TIE IS A GLOBAL MAXIMUM OF ITS STRESS FUNCTIONAL.**  At a uniform tie whose
non-dominating triples are coplanar and carry nonpositive gap determinants, the
stress-weighted sum of the dominating gap determinants is at most zero at EVERY design, and
it is zero at the tie. -/
theorem sum_dominating_shadow_mul_uniformTripleDet_nonpos (D₀ D₁ : WeightedDesign 6 3)
    (huniform : ∀ c, D₀.weight c = 1 / 6) (htie : IsTie D₀) (hcop : NonDominatingCoplanar D₀)
    (hsign : ∀ C : Finset (Fin 6), C.card = 3 → ¬ Dominates D₀ C → uniformTripleDet D₀ C ≤ 0) :
    ∑ C ∈ uniformTriples.filter (fun C => Dominates D₀ C),
        shadowDeterminant D₀ C * uniformTripleDet D₁ C ≤ 0 := by
  rw [sum_dominating_shadow_mul_uniformTripleDet_eq D₀ D₁ huniform htie hcop]
  refine Finset.sum_nonpos fun C hC => ?_
  rw [Finset.mem_filter] at hC
  have hcard := mem_uniformTriples.mp hC.1
  exact mul_nonpos_of_nonpos_of_nonneg (hsign C hcard hC.2)
    (shadowDeterminant_nonneg D₁ hcard)

/-- The stress functional vanishes at the tie itself. -/
theorem sum_dominating_shadow_mul_uniformTripleDet_self (D₀ : WeightedDesign 6 3)
    (huniform : ∀ c, D₀.weight c = 1 / 6) (htie : IsTie D₀) :
    ∑ C ∈ uniformTriples.filter (fun C => Dominates D₀ C),
        shadowDeterminant D₀ C * uniformTripleDet D₀ C = 0 := by
  refine Finset.sum_eq_zero fun C hC => ?_
  rw [Finset.mem_filter] at hC
  rw [uniformTripleDet_eq_zero_of_isTie_of_dominates D₀ huniform htie
    (mem_uniformTriples.mp hC.1) hC.2, mul_zero]

/-- Every coefficient of the canonical stress is positive: a dominating triple has a positive
squared Plücker coordinate. -/
theorem shadowDeterminant_pos_of_mem_dominating (D : WeightedDesign 6 3) {C : Finset (Fin 6)}
    (hC : C ∈ uniformTriples.filter (fun C => Dominates D C)) : 0 < shadowDeterminant D C := by
  rw [Finset.mem_filter] at hC
  exact shadowDeterminant_pos_of_dominates D (mem_uniformTriples.mp hC.1) hC.2

/-! ## 3. The first-order form along a curve of designs -/

/-- **THE ABSTRACT FIRST-ORDER STRESS.**  Take curves `d T` and a symmetric kernel image
`e C = Σ_T J(C, T) d T` with a symmetric `J`.  At a parameter where every index has `e = 0`
or a local minimum of a nonnegative `d` at zero, the derivatives obey
`Σ_C d_C · e'_C = 0`.  Here stated for the Johnson kernel of the twenty triples. -/
theorem sum_mul_johnson_deriv_eq_zero (d : Finset (Fin 6) → ℝ → ℝ) (d' : Finset (Fin 6) → ℝ)
    (hd : ∀ T ∈ uniformTriples, HasDerivAt (d T) (d' T) 0)
    (hnonneg : ∀ T ∈ uniformTriples, ∀ s, 0 ≤ d T s)
    (hcase : ∀ C ∈ uniformTriples,
      (∑ T ∈ uniformTriples, johnsonCoeff ((C ∩ T).card) * d T 0) = 0 ∨ d C 0 = 0) :
    ∑ C ∈ uniformTriples, d C 0 * ∑ T ∈ uniformTriples, johnsonCoeff ((C ∩ T).card) * d' T = 0 := by
  rw [sum_mul_sum_johnsonCoeff_comm (fun T => d T 0) d']
  refine Finset.sum_eq_zero fun C hC => ?_
  rcases hcase C hC with hzero | hzero
  · rw [hzero, mul_zero]
  · have hmin : IsLocalMin (d C) 0 :=
      Filter.Eventually.of_forall fun s => by
        rw [hzero]
        exact hnonneg C hC s
    rw [hmin.hasDerivAt_eq_zero (hd C hC), zero_mul]

/-- **THE CANONICAL STRESS ALONG A CURVE OF DESIGNS.**  Let `F s` be a curve of `(6,3)`
designs through a uniform tie `F 0` whose non-dominating triples are coplanar, and let the
twenty squared Plücker coordinates be differentiable at `0`.  Then every uniform gap
determinant is differentiable at `0`, and the derivatives of the dominating ones carry the
positive stress `d_C(F 0)`:

    `Σ_{C dominating} d_C(F 0) · D_C'(0) = 0` . -/
theorem canonicalStress_hasDerivAt (F : ℝ → WeightedDesign 6 3) (d' : Finset (Fin 6) → ℝ)
    (hd : ∀ T ∈ uniformTriples, HasDerivAt (fun s => shadowDeterminant (F s) T) (d' T) 0)
    (huniform : ∀ c, (F 0).weight c = 1 / 6) (htie : IsTie (F 0))
    (hcop : NonDominatingCoplanar (F 0)) :
    (∀ C ∈ uniformTriples, HasDerivAt (fun s => uniformTripleDet (F s) C)
        ((1 / 216) * ∑ T ∈ uniformTriples, johnsonCoeff ((C ∩ T).card) * d' T) 0)
      ∧ ∑ C ∈ uniformTriples.filter (fun C => Dominates (F 0) C),
          shadowDeterminant (F 0) C
            * ((1 / 216) * ∑ T ∈ uniformTriples, johnsonCoeff ((C ∩ T).card) * d' T) = 0 := by
  classical
  have hderivD : ∀ C ∈ uniformTriples, HasDerivAt (fun s => uniformTripleDet (F s) C)
      ((1 / 216) * ∑ T ∈ uniformTriples, johnsonCoeff ((C ∩ T).card) * d' T) 0 := by
    intro C hC
    have hfun : (fun s => uniformTripleDet (F s) C) = fun s =>
        (1 / 216) * ∑ T ∈ uniformTriples, johnsonCoeff ((C ∩ T).card) * shadowDeterminant (F s) T := by
      funext s
      exact uniformTripleDet_eq_johnson_div (F s) hC
    rw [hfun]
    refine HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun T hT => ?_)
    exact (hd T hT).const_mul _
  refine ⟨hderivD, ?_⟩
  have hkey := sum_mul_johnson_deriv_eq_zero (fun T s => shadowDeterminant (F s) T) d' hd
    (fun T hT s => shadowDeterminant_nonneg (F s) (mem_uniformTriples.mp hT))
    (fun C hC => by
      by_cases hdom : Dominates (F 0) C
      · left
        have h0 := uniformTripleDet_eq_zero_of_isTie_of_dominates (F 0) huniform htie
          (mem_uniformTriples.mp hC) hdom
        rw [uniformTripleDet_eq_johnson_div (F 0) hC] at h0
        linarith
      · right
        exact hcop C (mem_uniformTriples.mp hC) hdom)
  have hsplit := Finset.sum_filter_add_sum_filter_not uniformTriples (fun C => Dominates (F 0) C)
    (fun C => shadowDeterminant (F 0) C
      * ∑ T ∈ uniformTriples, johnsonCoeff ((C ∩ T).card) * d' T)
  have hnon : ∑ C ∈ uniformTriples.filter (fun C => ¬ Dominates (F 0) C),
      shadowDeterminant (F 0) C * ∑ T ∈ uniformTriples, johnsonCoeff ((C ∩ T).card) * d' T = 0 := by
    refine Finset.sum_eq_zero fun C hC => ?_
    rw [Finset.mem_filter] at hC
    rw [hcop C (mem_uniformTriples.mp hC.1) hC.2, zero_mul]
  have hdomsum : ∑ C ∈ uniformTriples.filter (fun C => Dominates (F 0) C),
      shadowDeterminant (F 0) C * ∑ T ∈ uniformTriples, johnsonCoeff ((C ∩ T).card) * d' T = 0 := by
    have := hkey
    linarith
  calc ∑ C ∈ uniformTriples.filter (fun C => Dominates (F 0) C),
        shadowDeterminant (F 0) C
          * ((1 / 216) * ∑ T ∈ uniformTriples, johnsonCoeff ((C ∩ T).card) * d' T)
      = (1 / 216) * ∑ C ∈ uniformTriples.filter (fun C => Dominates (F 0) C),
          shadowDeterminant (F 0) C * ∑ T ∈ uniformTriples, johnsonCoeff ((C ∩ T).card) * d' T := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun C _ => by ring
    _ = 0 := by rw [hdomsum, mul_zero]


/-! ## 4. A general symmetric kernel

The exchange identity and the first-order stress use only the symmetry of the kernel.  This
section states both for any kernel on the twenty triples that is symmetric on them. -/

/-- **THE EXCHANGE LEMMA FOR A SYMMETRIC KERNEL.** -/
theorem sum_mul_sum_kernel_comm (K : Finset (Fin 6) → Finset (Fin 6) → ℝ)
    (hK : ∀ C ∈ uniformTriples, ∀ T ∈ uniformTriples, K C T = K T C)
    (f g : Finset (Fin 6) → ℝ) :
    ∑ C ∈ uniformTriples, f C * ∑ T ∈ uniformTriples, K C T * g T
      = ∑ C ∈ uniformTriples, g C * ∑ T ∈ uniformTriples, K C T * f T := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T hT => Finset.sum_congr rfl fun C hC => ?_
  rw [hK C hC T hT]
  ring

/-- **THE FIRST-ORDER STRESS FOR A SYMMETRIC KERNEL.**  Curves `d T`, nonnegative everywhere,
differentiable at `0`.  At every index either the kernel image vanishes at `0` or `d` vanishes
at `0`.  Then `Σ_C d_C(0) · Σ_T K(C,T) d'_T = 0`. -/
theorem sum_mul_kernel_deriv_eq_zero (K : Finset (Fin 6) → Finset (Fin 6) → ℝ)
    (hK : ∀ C ∈ uniformTriples, ∀ T ∈ uniformTriples, K C T = K T C)
    (d : Finset (Fin 6) → ℝ → ℝ) (d' : Finset (Fin 6) → ℝ)
    (hd : ∀ T ∈ uniformTriples, HasDerivAt (d T) (d' T) 0)
    (hnonneg : ∀ T ∈ uniformTriples, ∀ s, 0 ≤ d T s)
    (hcase : ∀ C ∈ uniformTriples,
      (∑ T ∈ uniformTriples, K C T * d T 0) = 0 ∨ d C 0 = 0) :
    ∑ C ∈ uniformTriples, d C 0 * ∑ T ∈ uniformTriples, K C T * d' T = 0 := by
  rw [sum_mul_sum_kernel_comm K hK (fun T => d T 0) d']
  refine Finset.sum_eq_zero fun C hC => ?_
  rcases hcase C hC with hzero | hzero
  · rw [hzero, mul_zero]
  · have hmin : IsLocalMin (d C) 0 :=
      Filter.Eventually.of_forall fun s => by
        rw [hzero]
        exact hnonneg C hC s
    rw [hmin.hasDerivAt_eq_zero (hd C hC), zero_mul]

/-! ## 5. The weighted Johnson form

For a free weight parameter `t`, the weighted gap determinant `det (P − diag t)[C]` is a fixed
linear image of the squared Plücker coordinates.  The coefficient of `d_T` is a product over
the labels of `C`: a factor `1 − t_x` for every label inside `T` and `−t_x` for every label
outside.  At `t ≡ 1/6` it is `5^j (−1)^{3−j} / 216` with `j = |C ∩ T|`, the Johnson
coefficient. -/

/-- The weighted gap determinant of a subset, for a free weight parameter `t`. -/
noncomputable def weightedTripleDet (D : WeightedDesign 6 3) (t : Fin 6 → ℝ)
    (C : Finset (Fin 6)) : ℝ :=
  ((projectionOfDesign D - Matrix.diagonal t).submatrix
    (Subtype.val : { c // c ∈ C } → Fin 6) (Subtype.val : { c // c ∈ C } → Fin 6)).det

/-- **The weighted Johnson coefficient**: `1 − t_x` for every label of `C` inside `T`, and
`−t_x` for every label of `C` outside `T`. -/
noncomputable def weightedJohnsonCoeff (t : Fin 6 → ℝ) (C T : Finset (Fin 6)) : ℝ :=
  ∏ x ∈ C, (if x ∈ T then 1 - t x else - t x)

/-- The weighted gap determinant along an injective enumeration. -/
theorem weightedTripleDet_image_eq_det (D : WeightedDesign 6 3) (t : Fin 6 → ℝ)
    {pick : Fin 3 → Fin 6} (hinj : Function.Injective pick) :
    weightedTripleDet D t (Finset.image pick Finset.univ)
      = ((projectionOfDesign D - Matrix.diagonal t).submatrix pick pick).det := by
  set relabel := Equiv.ofBijective _ (bijective_toSubtype_of_injective hinj)
  have hblock : (projectionOfDesign D - Matrix.diagonal t).submatrix pick pick
      = ((projectionOfDesign D - Matrix.diagonal t).submatrix
          (Subtype.val : { c // c ∈ Finset.image pick Finset.univ } → Fin 6)
          Subtype.val).submatrix relabel relabel := by
    rw [Matrix.submatrix_submatrix]
    rfl
  rw [weightedTripleDet, hblock, Matrix.det_submatrix_equiv_self]

/-- The weighted gap determinant of three distinct labels along `![a, b, c]`. -/
theorem weightedTripleDet_triple (D : WeightedDesign 6 3) (t : Fin 6 → ℝ) {a b c : Fin 6}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    weightedTripleDet D t {a, b, c}
      = ((projectionOfDesign D - Matrix.diagonal t).submatrix ![a, b, c] ![a, b, c]).det := by
  rw [← image_vecCons_three_eq]
  exact weightedTripleDet_image_eq_det D t (injective_vecCons_three hab hac hbc)

/-- **The shifted block determinant with a diagonal shift**, on the chart entries. -/
theorem det_weightedBlock_expand (D : WeightedDesign 6 3) (t : Fin 6 → ℝ) {a b c : Fin 6}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ((projectionOfDesign D - Matrix.diagonal t).submatrix ![a, b, c] ![a, b, c]).det
      = (tripleBlock (projectionOfDesign D) a b c).det
        - t a * pairMinorAt (projectionOfDesign D) b c
        - t b * pairMinorAt (projectionOfDesign D) a c
        - t c * pairMinorAt (projectionOfDesign D) a b
        + t b * t c * projectionOfDesign D a a + t a * t c * projectionOfDesign D b b
        + t a * t b * projectionOfDesign D c c - t a * t b * t c := by
  have hsym : ∀ x y : Fin 6, projectionOfDesign D y x = projectionOfDesign D x y := by
    intro x y
    have hentry := congrFun (congrFun (projectionOfDesign_transpose D) x) y
    simpa only [Matrix.transpose_apply] using hentry
  simp only [tripleBlock, Matrix.det_fin_three, Matrix.submatrix_apply, Matrix.sub_apply,
    Matrix.diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, pairMinorAt, hab, hac, hbc, Ne.symm hab,
    Ne.symm hac, Ne.symm hbc, ite_true, ite_false]
  rw [hsym a b, hsym a c, hsym b c]
  ring

/-- **THE WEIGHTED BRACKET.**  The coefficient that the expansion attaches to one triple `T`
is the weighted Johnson coefficient.  Eight membership cases. -/
theorem weightedJohnsonCoeff_bracket (t : Fin 6 → ℝ) {a b c : Fin 6} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) {T : Finset (Fin 6)} (hT : T.card = 3) :
    (if T = ({a, b, c} : Finset (Fin 6)) then (1 : ℝ) else 0)
        - t a * (if b ∈ T ∧ c ∈ T then (1 : ℝ) else 0)
        - t b * (if a ∈ T ∧ c ∈ T then (1 : ℝ) else 0)
        - t c * (if a ∈ T ∧ b ∈ T then (1 : ℝ) else 0)
        + t b * t c * (if a ∈ T then (1 : ℝ) else 0)
        + t a * t c * (if b ∈ T then (1 : ℝ) else 0)
        + t a * t b * (if c ∈ T then (1 : ℝ) else 0) - t a * t b * t c
      = weightedJohnsonCoeff t {a, b, c} T := by
  have hequal := eq_iff_inter_card_eq_three (card_triple_of_distinct hab hac hbc) hT
  have hcount := inter_card_eq_indicator_sum hab hac hbc T
  rw [if_congr hequal rfl rfl, hcount, weightedJohnsonCoeff,
    Finset.prod_insert (by simp [hab, hac]), Finset.prod_insert (by simp [hbc]),
    Finset.prod_singleton]
  by_cases ha : a ∈ T <;> by_cases hb : b ∈ T <;> by_cases hc : c ∈ T <;>
    simp only [ha, hb, hc, and_true, and_false, ite_true, ite_false] <;>
    norm_num <;> ring

/-- **THE WEIGHTED JOHNSON FORM.**  At every `(6,3)` design and every weight parameter `t`,
the weighted gap determinant of a triple is a fixed linear image of the twenty squared
Plücker coordinates:

    `det (P − diag t)[C] = Σ_T (∏_{x ∈ C} (if x ∈ T then 1 − t_x else −t_x)) · d_T` . -/
theorem weightedTripleDet_eq_sum (D : WeightedDesign 6 3) (t : Fin 6 → ℝ) {a b c : Fin 6}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    weightedTripleDet D t {a, b, c}
      = ∑ T ∈ uniformTriples, weightedJohnsonCoeff t {a, b, c} T * shadowDeterminant D T := by
  have hmem := triple_mem_uniformTriples hab hac hbc
  have hdiag : ∑ T ∈ uniformTriples,
      (if T = ({a, b, c} : Finset (Fin 6)) then shadowDeterminant D T else 0)
        = shadowDeterminant D {a, b, c} := by
    rw [Finset.sum_ite_eq' uniformTriples ({a, b, c} : Finset (Fin 6)) (shadowDeterminant D)]
    simp [hmem]
  have htriple : shadowDeterminant D {a, b, c}
      = (tripleBlock (projectionOfDesign D) a b c).det :=
    shadowDeterminant_triple_eq_det_tripleBlock D hab hac hbc
  have hone := sum_shadowDeterminant_eq_one D
  have hmemA := sum_shadowDeterminant_mem_eq_diag D a
  have hmemB := sum_shadowDeterminant_mem_eq_diag D b
  have hmemC := sum_shadowDeterminant_mem_eq_diag D c
  have hpairAB := sum_shadowDeterminant_pair_mem_eq_pairMinorAt D hab
  have hpairAC := sum_shadowDeterminant_pair_mem_eq_pairMinorAt D hac
  have hpairBC := sum_shadowDeterminant_pair_mem_eq_pairMinorAt D hbc
  rw [uniformTriples_eq_powersetCard] at hdiag ⊢
  have hpointwise : ∑ T ∈ (Finset.univ : Finset (Fin 6)).powersetCard 3,
      weightedJohnsonCoeff t {a, b, c} T * shadowDeterminant D T
        = ∑ T ∈ (Finset.univ : Finset (Fin 6)).powersetCard 3,
            ((if T = ({a, b, c} : Finset (Fin 6)) then shadowDeterminant D T else 0)
              - t a * (if b ∈ T ∧ c ∈ T then shadowDeterminant D T else 0)
              - t b * (if a ∈ T ∧ c ∈ T then shadowDeterminant D T else 0)
              - t c * (if a ∈ T ∧ b ∈ T then shadowDeterminant D T else 0)
              + t b * t c * (if a ∈ T then shadowDeterminant D T else 0)
              + t a * t c * (if b ∈ T then shadowDeterminant D T else 0)
              + t a * t b * (if c ∈ T then shadowDeterminant D T else 0)
              - t a * t b * t c * shadowDeterminant D T) := by
    refine Finset.sum_congr rfl fun T hT => ?_
    have hTcard : T.card = 3 := (Finset.mem_powersetCard.mp hT).2
    rw [← weightedJohnsonCoeff_bracket t hab hac hbc hTcard]
    split_ifs <;> ring
  rw [hpointwise]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hdiag, htriple, hone, hmemA, hmemB, hmemC, hpairAB, hpairAC, hpairBC,
    weightedTripleDet_triple D t hab hac hbc, det_weightedBlock_expand D t hab hac hbc]
  ring

/-- The weighted Johnson form at an unnamed triple. -/
theorem weightedTripleDet_eq_sum_of_card (D : WeightedDesign 6 3) (t : Fin 6 → ℝ)
    {C : Finset (Fin 6)} (hC : C.card = 3) :
    weightedTripleDet D t C
      = ∑ T ∈ uniformTriples, weightedJohnsonCoeff t C T * shadowDeterminant D T := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hC
  exact weightedTripleDet_eq_sum D t hab hac hbc

/-- At `t ≡ 1/6` the weighted coefficient is the Johnson coefficient divided by `216`. -/
theorem weightedJohnsonCoeff_uniform {C T : Finset (Fin 6)} (hC : C.card = 3) :
    weightedJohnsonCoeff (fun _ => 1 / 6) C T = johnsonCoeff ((C ∩ T).card) / 216 := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hC
  rw [inter_card_eq_indicator_sum hab hac hbc T, weightedJohnsonCoeff,
    Finset.prod_insert (by simp [hab, hac]), Finset.prod_insert (by simp [hbc]),
    Finset.prod_singleton]
  by_cases ha : a ∈ T <;> by_cases hb : b ∈ T <;> by_cases hc : c ∈ T <;>
    norm_num [ha, hb, hc, johnsonCoeff, Nat.choose]

/-! ## 6. The normalized weighted kernel is symmetric -/

/-- The normalized weighted kernel: `(1 − t_x)/t_x` for every label of `C` inside `T`, and
`−1` for every label outside. -/
noncomputable def normalizedWeightedKernel (t : Fin 6 → ℝ) (C T : Finset (Fin 6)) : ℝ :=
  ∏ x ∈ C, (if x ∈ T then (1 - t x) / t x else -1)

/-- The weighted coefficient divided by the weight product of `C` is the normalized
kernel. -/
theorem weightedJohnsonCoeff_div_prod (t : Fin 6 → ℝ) (ht : ∀ x, t x ≠ 0)
    (C T : Finset (Fin 6)) :
    weightedJohnsonCoeff t C T / ∏ x ∈ C, t x = normalizedWeightedKernel t C T := by
  rw [weightedJohnsonCoeff, normalizedWeightedKernel, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun x _ => ?_
  split_ifs
  · rfl
  · rw [neg_div, div_self (ht x)]

/-- The normalized kernel as a product over the intersection and a sign. -/
theorem normalizedWeightedKernel_eq (t : Fin 6 → ℝ) (C T : Finset (Fin 6)) :
    normalizedWeightedKernel t C T
      = (∏ x ∈ C ∩ T, (1 - t x) / t x) * (-1) ^ (C.filter (fun x => x ∉ T)).card := by
  rw [normalizedWeightedKernel, Finset.prod_ite, Finset.prod_const, Finset.filter_mem_eq_inter]

/-- **THE NORMALISED WEIGHTED KERNEL IS SYMMETRIC** on the twenty triples. -/
theorem normalizedWeightedKernel_symm (t : Fin 6 → ℝ) {C T : Finset (Fin 6)}
    (hC : C.card = 3) (hT : T.card = 3) :
    normalizedWeightedKernel t C T = normalizedWeightedKernel t T C := by
  rw [normalizedWeightedKernel_eq, normalizedWeightedKernel_eq, Finset.inter_comm T C]
  have hCsplit := Finset.card_filter_add_card_filter_not (s := C) (fun x => x ∈ T)
  have hTsplit := Finset.card_filter_add_card_filter_not (s := T) (fun x => x ∈ C)
  rw [Finset.filter_mem_eq_inter, hC] at hCsplit
  rw [Finset.filter_mem_eq_inter, hT, Finset.inter_comm T C] at hTsplit
  have hcard : (C.filter (fun x => x ∉ T)).card = (T.filter (fun x => x ∉ C)).card := by omega
  rw [hcard]

/-- The weighted gap determinant divided by the weight product is the normalized kernel
image of the squared Plücker coordinates. -/
theorem weightedTripleDet_div_prod_eq (D : WeightedDesign 6 3) (t : Fin 6 → ℝ)
    (ht : ∀ x, t x ≠ 0) {C : Finset (Fin 6)} (hC : C ∈ uniformTriples) :
    weightedTripleDet D t C / ∏ x ∈ C, t x
      = ∑ T ∈ uniformTriples, normalizedWeightedKernel t C T * shadowDeterminant D T := by
  rw [weightedTripleDet_eq_sum_of_card D t (mem_uniformTriples.mp hC), Finset.sum_div]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [← weightedJohnsonCoeff_div_prod t ht]
  ring

/-- **THE WEIGHTED EXCHANGE IDENTITY.**  For ANY two `(6,3)` designs and every weight
parameter `t` with no zero entry,

    `Σ_C d_C(D₀) · det(P₁ − diag t)[C] / t^C = Σ_C det(P₀ − diag t)[C] / t^C · d_C(D₁)` . -/
theorem sum_shadow_mul_weightedTripleDet_div_comm (D₀ D₁ : WeightedDesign 6 3)
    (t : Fin 6 → ℝ) (ht : ∀ x, t x ≠ 0) :
    ∑ C ∈ uniformTriples, shadowDeterminant D₀ C * (weightedTripleDet D₁ t C / ∏ x ∈ C, t x)
      = ∑ C ∈ uniformTriples,
          (weightedTripleDet D₀ t C / ∏ x ∈ C, t x) * shadowDeterminant D₁ C := by
  have hL : ∑ C ∈ uniformTriples, shadowDeterminant D₀ C
        * (weightedTripleDet D₁ t C / ∏ x ∈ C, t x)
      = ∑ C ∈ uniformTriples, shadowDeterminant D₀ C
          * ∑ T ∈ uniformTriples, normalizedWeightedKernel t C T * shadowDeterminant D₁ T :=
    Finset.sum_congr rfl fun C hC => by rw [weightedTripleDet_div_prod_eq D₁ t ht hC]
  have hR : ∑ C ∈ uniformTriples, (weightedTripleDet D₀ t C / ∏ x ∈ C, t x)
        * shadowDeterminant D₁ C
      = ∑ C ∈ uniformTriples, shadowDeterminant D₁ C
          * ∑ T ∈ uniformTriples, normalizedWeightedKernel t C T * shadowDeterminant D₀ T :=
    Finset.sum_congr rfl fun C hC => by rw [weightedTripleDet_div_prod_eq D₀ t ht hC]; ring
  rw [hL, hR]
  exact sum_mul_sum_kernel_comm (normalizedWeightedKernel t)
    (fun C hC T hT => normalizedWeightedKernel_symm t (mem_uniformTriples.mp hC)
      (mem_uniformTriples.mp hT)) _ _

/-! ## 7. The identity at a tie of general weight, and the canonical stress -/

/-- At a tie, every dominating triple has a zero weighted gap determinant at the weights of
the design. -/
theorem weightedTripleDet_eq_zero_of_isTie_of_dominates (D : WeightedDesign 6 3)
    (htie : IsTie D) {C : Finset (Fin 6)} (hC : C.card = 3) (hdom : Dominates D C) :
    weightedTripleDet D D.weight C = 0 := by
  have hblock := det_chartGapMatrix_block D hC
  rw [det_subsetSum_sub_one_eq_zero_of_isTie_of_dominates D htie hC hdom, mul_zero] at hblock
  exact hblock

/-- **THE WEIGHTED TIE READING.**  At a tie whose non-dominating triples are coplanar, with
`t` the weights of the tie, the stress `d_C / t^C` pairs the dominating weighted gap
determinants of ANY design `D₁` to a sum over the non-dominating triples of the tie. -/
theorem sum_dominating_weightedStress_eq (D₀ D₁ : WeightedDesign 6 3) (htie : IsTie D₀)
    (hcop : NonDominatingCoplanar D₀) :
    ∑ C ∈ uniformTriples.filter (fun C => Dominates D₀ C),
        (shadowDeterminant D₀ C / ∏ x ∈ C, D₀.weight x) * weightedTripleDet D₁ D₀.weight C
      = ∑ C ∈ uniformTriples.filter (fun C => ¬ Dominates D₀ C),
          (weightedTripleDet D₀ D₀.weight C / ∏ x ∈ C, D₀.weight x)
            * shadowDeterminant D₁ C := by
  have ht : ∀ x, D₀.weight x ≠ 0 := fun x => (D₀.weight_pos x).ne'
  have hex := sum_shadow_mul_weightedTripleDet_div_comm D₀ D₁ D₀.weight ht
  rw [← Finset.sum_filter_add_sum_filter_not uniformTriples (fun C => Dominates D₀ C)] at hex
  rw [← Finset.sum_filter_add_sum_filter_not uniformTriples (fun C => Dominates D₀ C)
    (fun C => (weightedTripleDet D₀ D₀.weight C / ∏ x ∈ C, D₀.weight x)
      * shadowDeterminant D₁ C)] at hex
  have hzero1 : ∑ C ∈ uniformTriples.filter (fun C => ¬ Dominates D₀ C),
      shadowDeterminant D₀ C * (weightedTripleDet D₁ D₀.weight C / ∏ x ∈ C, D₀.weight x) = 0 := by
    refine Finset.sum_eq_zero fun C hC => ?_
    rw [Finset.mem_filter] at hC
    rw [hcop C (mem_uniformTriples.mp hC.1) hC.2, zero_mul]
  have hzero2 : ∑ C ∈ uniformTriples.filter (fun C => Dominates D₀ C),
      (weightedTripleDet D₀ D₀.weight C / ∏ x ∈ C, D₀.weight x) * shadowDeterminant D₁ C = 0 := by
    refine Finset.sum_eq_zero fun C hC => ?_
    rw [Finset.mem_filter] at hC
    rw [weightedTripleDet_eq_zero_of_isTie_of_dominates D₀ htie (mem_uniformTriples.mp hC.1)
      hC.2, zero_div, zero_mul]
  have hrewrite : ∑ C ∈ uniformTriples.filter (fun C => Dominates D₀ C),
      (shadowDeterminant D₀ C / ∏ x ∈ C, D₀.weight x) * weightedTripleDet D₁ D₀.weight C
        = ∑ C ∈ uniformTriples.filter (fun C => Dominates D₀ C),
            shadowDeterminant D₀ C * (weightedTripleDet D₁ D₀.weight C / ∏ x ∈ C, D₀.weight x) :=
    Finset.sum_congr rfl fun C _ => by ring
  rw [hrewrite]
  linarith

/-- **THE CANONICAL STRESS AT GENERAL WEIGHT, CHART DIRECTIONS.**  Let `F s` be a curve of
`(6,3)` designs through a tie `F 0` whose non-dominating triples are coplanar, with
differentiable squared Plücker coordinates.  Hold the weight parameter at `t`, the weights of
the tie.  Then the weighted gap determinants are differentiable, and their derivatives at the
dominating triples carry the positive stress `d_C(F 0) / t^C`. -/
theorem canonicalWeightedStress_hasDerivAt (F : ℝ → WeightedDesign 6 3)
    (d' : Finset (Fin 6) → ℝ)
    (hd : ∀ T ∈ uniformTriples, HasDerivAt (fun s => shadowDeterminant (F s) T) (d' T) 0)
    (htie : IsTie (F 0)) (hcop : NonDominatingCoplanar (F 0)) :
    (∀ C ∈ uniformTriples, HasDerivAt (fun s => weightedTripleDet (F s) (F 0).weight C)
        (∑ T ∈ uniformTriples, weightedJohnsonCoeff (F 0).weight C T * d' T) 0)
      ∧ ∑ C ∈ uniformTriples.filter (fun C => Dominates (F 0) C),
          (shadowDeterminant (F 0) C / ∏ x ∈ C, (F 0).weight x)
            * ∑ T ∈ uniformTriples, weightedJohnsonCoeff (F 0).weight C T * d' T = 0 := by
  set t := (F 0).weight with htdef
  have ht : ∀ x, t x ≠ 0 := fun x => ((F 0).weight_pos x).ne'
  have hderiv : ∀ C ∈ uniformTriples, HasDerivAt (fun s => weightedTripleDet (F s) t C)
      (∑ T ∈ uniformTriples, weightedJohnsonCoeff t C T * d' T) 0 := by
    intro C hC
    have hfun : (fun s => weightedTripleDet (F s) t C) = fun s =>
        ∑ T ∈ uniformTriples, weightedJohnsonCoeff t C T * shadowDeterminant (F s) T := by
      funext s
      exact weightedTripleDet_eq_sum_of_card (F s) t (mem_uniformTriples.mp hC)
    rw [hfun]
    exact HasDerivAt.fun_sum fun T hT => (hd T hT).const_mul _
  refine ⟨hderiv, ?_⟩
  have hkey := sum_mul_kernel_deriv_eq_zero (normalizedWeightedKernel t)
    (fun C hC T hT => normalizedWeightedKernel_symm t (mem_uniformTriples.mp hC)
      (mem_uniformTriples.mp hT))
    (fun T s => shadowDeterminant (F s) T) d' hd
    (fun T hT s => shadowDeterminant_nonneg (F s) (mem_uniformTriples.mp hT))
    (fun C hC => by
      by_cases hdom : Dominates (F 0) C
      · left
        have h0 := weightedTripleDet_eq_zero_of_isTie_of_dominates (F 0) htie
          (mem_uniformTriples.mp hC) hdom
        have hdiv := weightedTripleDet_div_prod_eq (F 0) t ht hC
        rw [h0, zero_div] at hdiv
        exact hdiv.symm
      · right
        exact hcop C (mem_uniformTriples.mp hC) hdom)
  have hterm : ∀ C ∈ uniformTriples,
      (shadowDeterminant (F 0) C / ∏ x ∈ C, t x)
          * ∑ T ∈ uniformTriples, weightedJohnsonCoeff t C T * d' T
        = shadowDeterminant (F 0) C
            * ∑ T ∈ uniformTriples, normalizedWeightedKernel t C T * d' T := by
    intro C _
    rw [div_mul_eq_mul_div, mul_div_assoc, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [← weightedJohnsonCoeff_div_prod t ht]
    ring
  have hsplit := Finset.sum_filter_add_sum_filter_not uniformTriples (fun C => Dominates (F 0) C)
    (fun C => shadowDeterminant (F 0) C
      * ∑ T ∈ uniformTriples, normalizedWeightedKernel t C T * d' T)
  have hnon : ∑ C ∈ uniformTriples.filter (fun C => ¬ Dominates (F 0) C),
      shadowDeterminant (F 0) C
        * ∑ T ∈ uniformTriples, normalizedWeightedKernel t C T * d' T = 0 := by
    refine Finset.sum_eq_zero fun C hC => ?_
    rw [Finset.mem_filter] at hC
    rw [hcop C (mem_uniformTriples.mp hC.1) hC.2, zero_mul]
  rw [Finset.sum_congr rfl fun C hC => hterm C (Finset.mem_filter.mp hC).1]
  linarith


/-! ## 8. The bracket form of the coplanarity hypothesis

The squared Plücker coordinate of three distinct atoms is the product of their weights times
the square of their bracket.  So "coplanar" reads the same in the two vocabularies. -/

/-- **The squared Plücker coordinate is the weighted squared bracket.** -/
theorem shadowDeterminant_triple_eq_weight_mul_bracket_sq (D : WeightedDesign 6 3)
    {x y z : Fin 6} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    shadowDeterminant D {x, y, z}
      = D.weight x * D.weight y * D.weight z
          * tripleBracket (D.atom x) (D.atom y) (D.atom z) ^ 2 := by
  have hinj := injective_vecCons_three hxy hxz hyz
  rw [shadowDeterminant_eq_weightProduct_mul_detSq D ![x, y, z] hinj (image_vecCons_three_eq x y z)]
  have hrows : selectedAtomRows D ![x, y, z] = Matrix.of ![D.atom x, D.atom y, D.atom z] := by
    ext i j
    fin_cases i <;> rfl
  rw [hrows, Fin.prod_univ_three]
  rfl

/-- **Coplanar in the bracket form is coplanar in the Plücker form.** -/
theorem shadowDeterminant_triple_eq_zero_iff (D : WeightedDesign 6 3) {x y z : Fin 6}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    shadowDeterminant D {x, y, z} = 0 ↔ tripleBracket (D.atom x) (D.atom y) (D.atom z) = 0 := by
  rw [shadowDeterminant_triple_eq_weight_mul_bracket_sq D hxy hxz hyz]
  have hw : D.weight x * D.weight y * D.weight z ≠ 0 :=
    mul_ne_zero (mul_ne_zero (D.weight_pos x).ne' (D.weight_pos y).ne') (D.weight_pos z).ne'
  constructor
  · intro h
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp ((mul_eq_zero.mp h).resolve_left hw)
  · intro h
    rw [h]
    ring

/-- **The bracket form of NTC gives the Plücker form.**  The hypothesis is the per-design
shape of the coplanar-tie Prop: every non-dominating triple of three distinct labels has a
zero bracket. -/
theorem nonDominatingCoplanar_of_bracket (D : WeightedDesign 6 3)
    (hbracket : ∀ x y z : Fin 6, x ≠ y → x ≠ z → y ≠ z →
      ¬ Dominates D ({x, y, z} : Finset (Fin 6)) →
        tripleBracket (D.atom x) (D.atom y) (D.atom z) = 0) :
    NonDominatingCoplanar D := by
  intro C hC hnot
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hC
  exact (shadowDeterminant_triple_eq_zero_iff D hxy hxz hyz).mpr (hbracket x y z hxy hxz hyz hnot)

/-! ## 9. The chart form of the Johnson identity

For six rows `v_c` in `ℝ³` with a positive definite frame `S = Σ v_c v_cᵀ`, the uniform chart
gap `6 Σ_{c ∈ C} v_c v_cᵀ − S` of a triple has the determinant

    `det (6 S_C − S) = Σ_T johnsonCoeff(|C ∩ T|) · det(V_T)²` ,

a polynomial identity in the rows.  The proof whitens the rows into a uniform design and reads
the design-level Johnson form, after the positive factor `det R² / 216` cancels. -/

/-- The partial frame `Σ_{c ∈ C} v_c v_cᵀ` of a row family. -/
noncomputable def rowSubsetFrame (v : Fin 6 → Fin 3 → ℝ) (C : Finset (Fin 6)) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  ∑ c ∈ C, atomMatrix (v c)

/-- The uniform chart gap `6 S_C − S` of a triple of rows. -/
noncomputable def rowGapMatrix (v : Fin 6 → Fin 3 → ℝ) (C : Finset (Fin 6)) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  (6 : ℝ) • rowSubsetFrame v C - rowSubsetFrame v Finset.univ

/-- The three rows of a picked triple, as a matrix. -/
def rowRows (v : Fin 6 → Fin 3 → ℝ) (pick : Fin 3 → Fin 6) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => v (pick i) j

/-- The squared Plücker coordinate of a triple of rows. -/
noncomputable def rowPluecker (v : Fin 6 → Fin 3 → ℝ) (T : Finset (Fin 6)) : ℝ :=
  if h : T.card = 3 then (rowRows v (T.orderEmbOfFin h)).det ^ 2 else 0

theorem rowPluecker_of_card (v : Fin 6 → Fin 3 → ℝ) {T : Finset (Fin 6)} (hT : T.card = 3) :
    rowPluecker v T = (rowRows v (T.orderEmbOfFin hT)).det ^ 2 := by
  unfold rowPluecker
  split_ifs
  rfl

theorem rowPluecker_nonneg (v : Fin 6 → Fin 3 → ℝ) (T : Finset (Fin 6)) :
    0 ≤ rowPluecker v T := by
  unfold rowPluecker
  split_ifs <;> positivity

/-- **THE WHITENING.**  Rows with a positive definite frame are the atoms, up to one linear
map, of a uniform-weight design. -/
theorem exists_uniformDesign_of_posDef (v : Fin 6 → Fin 3 → ℝ)
    (hv : (rowSubsetFrame v Finset.univ).PosDef) :
    ∃ (D : WeightedDesign 6 3) (R : Matrix (Fin 3) (Fin 3) ℝ), IsUnit R.det ∧
      Rᵀ * rowSubsetFrame v Finset.univ * R = (6 : ℝ) • 1 ∧
      (∀ c, D.weight c = 1 / 6) ∧ ∀ c, D.atom c = Rᵀ *ᵥ v c := by
  obtain ⟨R₁, hdet, hone⟩ := exists_congruence_to_one hv
  have hsq : Real.sqrt 6 * Real.sqrt 6 = 6 := Real.mul_self_sqrt (by norm_num)
  set R := Real.sqrt 6 • R₁ with hRdef
  have hRS : Rᵀ * rowSubsetFrame v Finset.univ * R = (6 : ℝ) • 1 := by
    rw [hRdef, Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, hone,
      smul_smul, hsq]
  have hsum : (∑ c : Fin 6, atomMatrix (Rᵀ *ᵥ v c)) = Rᵀ * rowSubsetFrame v Finset.univ * R := by
    unfold rowSubsetFrame
    rw [Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun c _ => atomMatrix_transpose_mulVec R (v c)
  have hparseval : ∑ c : Fin 6, (fun _ : Fin 6 => (1 / 6 : ℝ)) c • atomMatrix (Rᵀ *ᵥ v c) = 1 := by
    simp only
    rw [← Finset.smul_sum, hsum, hRS, smul_smul]
    norm_num
  have hwsum : ∑ _c : Fin 6, (1 / 6 : ℝ) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  refine ⟨⟨fun c => Rᵀ *ᵥ v c, fun _ => 1 / 6, fun _ => by norm_num, hwsum, hparseval⟩, R, ?_,
    hRS, fun _ => rfl, fun _ => rfl⟩
  rw [hRdef, Matrix.det_smul]
  refine IsUnit.mul (IsUnit.pow _ ?_) hdet
  exact isUnit_iff_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))

/-- The squared Plücker coordinate of the whitened design. -/
theorem shadowDeterminant_eq_rowPluecker (D : WeightedDesign 6 3) (R : Matrix (Fin 3) (Fin 3) ℝ)
    (v : Fin 6 → Fin 3 → ℝ) (hw : ∀ c, D.weight c = 1 / 6)
    (hatom : ∀ c, D.atom c = Rᵀ *ᵥ v c) {T : Finset (Fin 6)} (hT : T.card = 3) :
    shadowDeterminant D T = (1 / 216) * R.det ^ 2 * rowPluecker v T := by
  rw [shadowDeterminant_eq_orderEmb D hT, rowPluecker_of_card v hT]
  have hrows : selectedAtomRows D (T.orderEmbOfFin hT) = rowRows v (T.orderEmbOfFin hT) * R := by
    ext i j
    simp only [selectedAtomRows, rowRows, Matrix.of_apply, Matrix.mul_apply, hatom, Matrix.mulVec,
      dotProduct, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hrows, Matrix.det_mul]
  simp only [hw, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

/-- The uniform gap determinant of the whitened design. -/
theorem uniformTripleDet_eq_rowGap (D : WeightedDesign 6 3) (R : Matrix (Fin 3) (Fin 3) ℝ)
    (v : Fin 6 → Fin 3 → ℝ) (hw : ∀ c, D.weight c = 1 / 6)
    (hatom : ∀ c, D.atom c = Rᵀ *ᵥ v c)
    (hRS : Rᵀ * rowSubsetFrame v Finset.univ * R = (6 : ℝ) • 1) {C : Finset (Fin 6)}
    (hC : C.card = 3) :
    216 * uniformTripleDet D C = R.det ^ 2 * (rowGapMatrix v C).det / 216 := by
  rw [uniformTripleDet_mul_216_eq_det_subsetSum_sub_one D hw hC]
  have hsub : subsetSum D C = Rᵀ * rowSubsetFrame v C * R := by
    unfold subsetSum rowSubsetFrame
    rw [Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun c _ => by rw [hatom c, atomMatrix_transpose_mulVec]
  have hgap : subsetSum D C - 1 = (1 / 6 : ℝ) • (Rᵀ * rowGapMatrix v C * R) := by
    rw [hsub, rowGapMatrix, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hRS,
      smul_sub, smul_smul, smul_smul]
    norm_num
  rw [hgap, Matrix.det_smul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Fintype.card_fin]
  ring

/-- **THE CHART JOHNSON IDENTITY.**  For rows with a positive definite frame,
`det (6 S_C − S) = Σ_T johnsonCoeff(|C ∩ T|) · det(V_T)²`. -/
theorem det_rowGapMatrix_eq_sum_johnson (v : Fin 6 → Fin 3 → ℝ)
    (hv : (rowSubsetFrame v Finset.univ).PosDef) {C : Finset (Fin 6)} (hC : C.card = 3) :
    (rowGapMatrix v C).det
      = ∑ T ∈ uniformTriples, johnsonCoeff ((C ∩ T).card) * rowPluecker v T := by
  obtain ⟨D, R, hR, hRS, hw, hatom⟩ := exists_uniformDesign_of_posDef v hv
  have hJ := uniformTripleDet_eq_sum_johnsonCoeff_of_card D hC
  rw [uniformTripleDet_eq_rowGap D R v hw hatom hRS hC] at hJ
  have hsum : ∑ T ∈ uniformTriples, johnsonCoeff ((C ∩ T).card) * shadowDeterminant D T
      = (1 / 216) * R.det ^ 2
          * ∑ T ∈ uniformTriples, johnsonCoeff ((C ∩ T).card) * rowPluecker v T := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [shadowDeterminant_eq_rowPluecker D R v hw hatom (mem_uniformTriples.mp hT)]
    ring
  rw [hsum] at hJ
  have hdet2 : R.det ^ 2 ≠ 0 := pow_ne_zero 2 hR.ne_zero
  have hkey : R.det ^ 2 * ((rowGapMatrix v C).det
      - ∑ T ∈ uniformTriples, johnsonCoeff ((C ∩ T).card) * rowPluecker v T) = 0 := by
    linear_combination (216 : ℝ) * hJ
  exact sub_eq_zero.mp ((mul_eq_zero.mp hkey).resolve_left hdet2)

/-- **THE CHART EXCHANGE IDENTITY.**  For two row families with positive definite frames,
`Σ_C det(V₀_C)² det(G_C(v₁)) = Σ_C det(G_C(v₀)) det(V₁_C)²`. -/
theorem sum_rowPluecker_mul_det_rowGap_comm (v₀ v₁ : Fin 6 → Fin 3 → ℝ)
    (h₀ : (rowSubsetFrame v₀ Finset.univ).PosDef) (h₁ : (rowSubsetFrame v₁ Finset.univ).PosDef) :
    ∑ C ∈ uniformTriples, rowPluecker v₀ C * (rowGapMatrix v₁ C).det
      = ∑ C ∈ uniformTriples, (rowGapMatrix v₀ C).det * rowPluecker v₁ C := by
  have hL : ∑ C ∈ uniformTriples, rowPluecker v₀ C * (rowGapMatrix v₁ C).det
      = ∑ C ∈ uniformTriples, rowPluecker v₀ C
          * ∑ T ∈ uniformTriples, johnsonCoeff ((C ∩ T).card) * rowPluecker v₁ T :=
    Finset.sum_congr rfl fun C hC => by
      rw [det_rowGapMatrix_eq_sum_johnson v₁ h₁ (mem_uniformTriples.mp hC)]
  have hR : ∑ C ∈ uniformTriples, (rowGapMatrix v₀ C).det * rowPluecker v₁ C
      = ∑ C ∈ uniformTriples, rowPluecker v₁ C
          * ∑ T ∈ uniformTriples, johnsonCoeff ((C ∩ T).card) * rowPluecker v₀ T :=
    Finset.sum_congr rfl fun C hC => by
      rw [det_rowGapMatrix_eq_sum_johnson v₀ h₀ (mem_uniformTriples.mp hC)]
      ring
  rw [hL, hR, sum_mul_sum_johnsonCoeff_comm]


/-! ## 10. The canonical stress in a frame chart

A frame chart of `TieLocalTheorem` puts the six atoms at the rows `frameChartRow Z`.  Along
the line `Z₀ + s H` the rows move affinely, the gaps move quadratically, and the frame stays
positive definite for small `s`.  The chart exchange identity then compares two functions of
`s` that agree near zero.  At a point where every triple is tight or coplanar, one of them has
the derivative zero.  So the squared Plücker coordinates are a stress of the first-order
forms of the tight gaps. -/

/-- **The derivative of a three by three determinant** is `detLinearThree`. -/
theorem hasDerivAt_det_fin_three (M : ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (M' : Matrix (Fin 3) (Fin 3) ℝ) (x : ℝ)
    (h : ∀ i j, HasDerivAt (fun s => M s i j) (M' i j) x) :
    HasDerivAt (fun s => (M s).det) (detLinearThree (M x) M') x := by
  have hfun : (fun s => (M s).det) = fun s =>
      M s 0 0 * M s 1 1 * M s 2 2 - M s 0 0 * M s 1 2 * M s 2 1
      - M s 0 1 * M s 1 0 * M s 2 2 + M s 0 1 * M s 1 2 * M s 2 0
      + M s 0 2 * M s 1 0 * M s 2 1 - M s 0 2 * M s 1 1 * M s 2 0 := by
    funext s
    exact Matrix.det_fin_three _
  rw [hfun]
  have hsum := (((((((h 0 0).mul (h 1 1)).mul (h 2 2)).sub (((h 0 0).mul (h 1 2)).mul (h 2 1))).sub
    (((h 0 1).mul (h 1 0)).mul (h 2 2))).add (((h 0 1).mul (h 1 2)).mul (h 2 0))).add
    (((h 0 2).mul (h 1 0)).mul (h 2 1))).sub (((h 0 2).mul (h 1 1)).mul (h 2 0))
  exact hsum.congr_deriv (by simp only [Pi.mul_apply]; unfold detLinearThree; ring)

/-- The quadratic form of a partial frame is a sum of squares. -/
theorem dotProduct_rowSubsetFrame_mulVec (v : Fin 6 → Fin 3 → ℝ) (S : Finset (Fin 6))
    (x : Fin 3 → ℝ) :
    x ⬝ᵥ (rowSubsetFrame v S *ᵥ x) = ∑ c ∈ S, (v c ⬝ᵥ x) ^ 2 := by
  unfold rowSubsetFrame
  rw [Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [atomMatrix, dotProduct, Matrix.mulVec, vecMulVec_apply, Fin.sum_univ_three]
  ring

/-- Every partial frame is positive semidefinite. -/
theorem rowSubsetFrame_posSemidef (v : Fin 6 → Fin 3 → ℝ) (S : Finset (Fin 6)) :
    (rowSubsetFrame v S).PosSemidef := by
  unfold rowSubsetFrame
  refine Matrix.posSemidef_sum S fun c _ => ?_
  have h := Matrix.posSemidef_vecMulVec_self_star (v c)
  simpa [atomMatrix] using h

/-- **The rows of a dominating triple span.**  If the frame is positive definite and the gap
of a triple is positive semidefinite, then the triple has a positive Plücker coordinate.  A
kernel vector `x` of the three rows gives `xᵀ G x = - xᵀ S x < 0`. -/
theorem rowPluecker_pos_of_posSemidef (v : Fin 6 → Fin 3 → ℝ)
    (hv : (rowSubsetFrame v Finset.univ).PosDef) {T : Finset (Fin 6)} (hT : T.card = 3)
    (hG : (rowGapMatrix v T).PosSemidef) : 0 < rowPluecker v T := by
  rcases (rowPluecker_nonneg v T).lt_or_eq with hpos | hzero
  · exact hpos
  exfalso
  set pick := T.orderEmbOfFin hT with hpick
  have hdet : (rowRows v pick).det = 0 := by
    rw [rowPluecker_of_card v hT] at hzero
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hzero.symm
  obtain ⟨x, hx, hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hrow : ∀ c ∈ T, v c ⬝ᵥ x = 0 := by
    intro c hc
    have hc' : c ∈ Set.range pick := by
      rw [hpick, Finset.range_orderEmbOfFin]
      exact hc
    obtain ⟨i, rfl⟩ := hc'
    have := congrFun hker i
    simpa [rowRows, Matrix.mulVec, dotProduct] using this
  have hT0 : x ⬝ᵥ (rowSubsetFrame v T *ᵥ x) = 0 := by
    rw [dotProduct_rowSubsetFrame_mulVec]
    exact Finset.sum_eq_zero fun c hc => by rw [hrow c hc]; ring
  have hpd := hv.dotProduct_mulVec_pos hx
  have hpsd := hG.dotProduct_mulVec_nonneg x
  simp only [star_trivial] at hpd hpsd
  rw [rowGapMatrix, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
    hT0, smul_eq_mul] at hpsd
  linarith

/-- The increment of the chart rows in the direction `H`. -/
noncomputable def frameRowIncrement (frame : Fin 6 → Bool) (slot : Fin 6 → Fin 3)
    (scale : Fin 6 → ℝ) (H : Fin 3 → Fin 3 → ℝ) (c : Fin 6) : Fin 3 → ℝ :=
  if frame c then 0 else scale c • H (slot c)

theorem frameChartRow_add_smul (frame : Fin 6 → Bool) (slot : Fin 6 → Fin 3)
    (scale : Fin 6 → ℝ) (Z₀ H : Fin 3 → Fin 3 → ℝ) (s : ℝ) (c : Fin 6) :
    frameChartRow frame slot scale (Z₀ + s • H) c
      = frameChartRow frame slot scale Z₀ c + s • frameRowIncrement frame slot scale H c := by
  unfold frameChartRow frameRowIncrement
  split_ifs
  · simp
  · ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- **The chart gap is the uniform row gap of the chart rows.** -/
theorem rowGapMatrix_frameChartRow (frame : Fin 6 → Bool) (slot : Fin 6 → Fin 3)
    (coef scale : Fin 6 → ℝ) (hscale : ∀ c, scale c ^ 2 = coef c) (Z : Fin 3 → Fin 3 → ℝ)
    (C : Finset (Fin 6)) :
    rowGapMatrix (frameChartRow frame slot scale Z) C = frameChartGap frame slot coef C Z := by
  unfold rowGapMatrix rowSubsetFrame frameChartGap
  simp only [atomMatrix_frameChartRow frame slot coef scale hscale]

theorem frameGapLinear_smul (frame : Fin 6 → Bool) (slot : Fin 6 → Fin 3) (coef : Fin 6 → ℝ)
    (Z₀ H : Fin 3 → Fin 3 → ℝ) (C : Finset (Fin 6)) (s : ℝ) :
    frameGapLinear frame slot coef Z₀ C (s • H) = s • frameGapLinear frame slot coef Z₀ C H := by
  have hc : ∀ c, frameChartLinear frame slot coef Z₀ (s • H) c
      = s • frameChartLinear frame slot coef Z₀ H c := by
    intro c
    unfold frameChartLinear
    split_ifs
    · simp
    · ext i j
      simp only [Matrix.smul_apply, Matrix.add_apply, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
      ring
  unfold frameGapLinear
  ext i j
  simp only [hc, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun c _ => by ring

theorem frameGapQuadratic_smul (frame : Fin 6 → Bool) (slot : Fin 6 → Fin 3) (coef : Fin 6 → ℝ)
    (H : Fin 3 → Fin 3 → ℝ) (C : Finset (Fin 6)) (s : ℝ) :
    frameGapQuadratic frame slot coef C (s • H) = s ^ 2 • frameGapQuadratic frame slot coef C H := by
  have hc : ∀ c, frameChartQuadratic frame slot coef (s • H) c
      = s ^ 2 • frameChartQuadratic frame slot coef H c := by
    intro c
    unfold frameChartQuadratic
    split_ifs
    · simp
    · ext i j
      simp only [Matrix.smul_apply, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
      ring
  unfold frameGapQuadratic
  simp only [hc, ← Finset.smul_sum, smul_sub, smul_comm (6 : ℝ) (s ^ 2)]


theorem frameGapLinear_add (frame : Fin 6 → Bool) (slot : Fin 6 → Fin 3) (coef : Fin 6 → ℝ)
    (Z₀ H H' : Fin 3 → Fin 3 → ℝ) (C : Finset (Fin 6)) :
    frameGapLinear frame slot coef Z₀ C (H + H')
      = frameGapLinear frame slot coef Z₀ C H + frameGapLinear frame slot coef Z₀ C H' := by
  have hc : ∀ c, frameChartLinear frame slot coef Z₀ (H + H') c
      = frameChartLinear frame slot coef Z₀ H c + frameChartLinear frame slot coef Z₀ H' c := by
    intro c
    unfold frameChartLinear
    split_ifs
    · simp
    · ext i j
      simp only [Matrix.smul_apply, Matrix.add_apply, vecMulVec_apply, Pi.add_apply, smul_eq_mul]
      ring
  unfold frameGapLinear
  simp only [hc, Finset.sum_add_distrib, smul_add]
  abel

/-- The gap of a triple along the line `Z₀ + s H`. -/
theorem frameChartGap_add_smul (frame : Fin 6 → Bool) (slot : Fin 6 → Fin 3) (coef : Fin 6 → ℝ)
    (Z₀ H : Fin 3 → Fin 3 → ℝ) (C : Finset (Fin 6)) (s : ℝ) :
    frameChartGap frame slot coef C (Z₀ + s • H)
      = frameChartGap frame slot coef C Z₀ + (s • frameGapLinear frame slot coef Z₀ C H
          + s ^ 2 • frameGapQuadratic frame slot coef C H) := by
  rw [frameChartGap_add, frameGapLinear_smul, frameGapQuadratic_smul]

/-- **The derivative of a gap determinant along a line** is the first-order form of the
certificate theorem. -/
theorem hasDerivAt_det_frameChartGap (frame : Fin 6 → Bool) (slot : Fin 6 → Fin 3)
    (coef : Fin 6 → ℝ) (Z₀ H : Fin 3 → Fin 3 → ℝ) (C : Finset (Fin 6)) :
    HasDerivAt (fun s : ℝ => (frameChartGap frame slot coef C (Z₀ + s • H)).det)
      (detLinearThree (frameChartGap frame slot coef C Z₀)
        (frameGapLinear frame slot coef Z₀ C H)) 0 := by
  have h := hasDerivAt_det_fin_three (fun s : ℝ => frameChartGap frame slot coef C (Z₀ + s • H))
    (frameGapLinear frame slot coef Z₀ C H) 0 fun i j => by
      simp only [frameChartGap_add_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      have h1 := ((hasDerivAt_id' (0 : ℝ)).mul_const
        (frameGapLinear frame slot coef Z₀ C H i j)).add
        ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (frameGapQuadratic frame slot coef C H i j))
      exact (h1.const_add (frameChartGap frame slot coef C Z₀ i j)).congr_deriv (by simp)
  simpa only [zero_smul, add_zero] using h

/-- **A coplanar triple is stationary.**  Along every affine line of rows, the squared
Plücker coordinate of a triple with zero bracket has the derivative zero. -/
theorem hasDerivAt_rowPluecker_line (v w : Fin 6 → Fin 3 → ℝ) {C : Finset (Fin 6)}
    (hC : C.card = 3) (hzero : rowPluecker v C = 0) :
    HasDerivAt (fun s : ℝ => rowPluecker (fun c => v c + s • w c) C) 0 0 := by
  have hdet0 : (rowRows v (C.orderEmbOfFin hC)).det = 0 := by
    rw [rowPluecker_of_card v hC] at hzero
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hzero
  have hd := hasDerivAt_det_fin_three
    (fun s : ℝ => rowRows (fun c => v c + s • w c) (C.orderEmbOfFin hC))
    (rowRows w (C.orderEmbOfFin hC)) 0 fun i j => by
      simp only [rowRows, Matrix.of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact (((hasDerivAt_id' (0 : ℝ)).mul_const (w (C.orderEmbOfFin hC i) j)).const_add
        (v (C.orderEmbOfFin hC i) j)).congr_deriv (by ring)
  have hfun : (fun s : ℝ => rowPluecker (fun c => v c + s • w c) C)
      = fun s : ℝ => (rowRows (fun c => v c + s • w c) (C.orderEmbOfFin hC)).det ^ 2 := by
    funext s
    exact rowPluecker_of_card _ hC
  rw [hfun]
  refine (hd.pow 2).congr_deriv ?_
  simp [hdet0]

/-- **The frame stays positive definite** near the base point of an affine line of rows. -/
theorem eventually_posDef_rowSubsetFrame_line (v w : Fin 6 → Fin 3 → ℝ)
    (hv : (rowSubsetFrame v Finset.univ).PosDef) :
    ∀ᶠ s in nhds (0 : ℝ), (rowSubsetFrame (fun c => v c + s • w c) Finset.univ).PosDef := by
  have hcont : Continuous fun s : ℝ =>
      (rowSubsetFrame (fun c => v c + s • w c) Finset.univ).det := by
    unfold rowSubsetFrame atomMatrix
    fun_prop
  have hne : (fun s : ℝ => (rowSubsetFrame (fun c => v c + s • w c) Finset.univ).det) 0 ≠ 0 := by
    simp only [zero_smul, add_zero]
    exact hv.det_pos.ne'
  filter_upwards [hcont.continuousAt.eventually_ne hne] with s hs
  exact ((rowSubsetFrame_posSemidef _ _).posDef_iff_det_ne_zero).mpr hs

/-- **THE CANONICAL STRESS IN A FRAME CHART.**  Take a chart point `Z₀` with a positive
definite frame.  Suppose that every triple is tight (the gap determinant is zero) or
coplanar (the Plücker coordinate is zero).  Then the squared Plücker coordinates are a
stress of the first-order forms of the gaps:
`Σ_C det(V_C)² · detLinearThree (G_C) (L_C H) = 0` in every direction `H`. -/
theorem sum_rowPluecker_mul_detLinearThree_eq_zero (frame : Fin 6 → Bool)
    (slot : Fin 6 → Fin 3) (coef scale : Fin 6 → ℝ) (hscale : ∀ c, scale c ^ 2 = coef c)
    (Z₀ H : Fin 3 → Fin 3 → ℝ)
    (hPD : (rowSubsetFrame (frameChartRow frame slot scale Z₀) Finset.univ).PosDef)
    (hcomp : ∀ C ∈ uniformTriples, (frameChartGap frame slot coef C Z₀).det = 0
      ∨ rowPluecker (frameChartRow frame slot scale Z₀) C = 0) :
    ∑ C ∈ uniformTriples, rowPluecker (frameChartRow frame slot scale Z₀) C
      * detLinearThree (frameChartGap frame slot coef C Z₀)
          (frameGapLinear frame slot coef Z₀ C H) = 0 := by
  have hline : ∀ s : ℝ, frameChartRow frame slot scale (Z₀ + s • H)
      = fun c => frameChartRow frame slot scale Z₀ c + s • frameRowIncrement frame slot scale H c :=
    fun s => funext fun c => frameChartRow_add_smul frame slot scale Z₀ H s c
  have hfd : HasDerivAt (fun s : ℝ => ∑ C ∈ uniformTriples,
      rowPluecker (frameChartRow frame slot scale Z₀) C
        * (frameChartGap frame slot coef C (Z₀ + s • H)).det)
      (∑ C ∈ uniformTriples, rowPluecker (frameChartRow frame slot scale Z₀) C
        * detLinearThree (frameChartGap frame slot coef C Z₀)
            (frameGapLinear frame slot coef Z₀ C H)) 0 :=
    HasDerivAt.fun_sum fun C _ =>
      (hasDerivAt_det_frameChartGap frame slot coef Z₀ H C).const_mul _
  have hterm : ∀ C ∈ uniformTriples, HasDerivAt (fun s : ℝ =>
      (frameChartGap frame slot coef C Z₀).det
        * rowPluecker (fun c => frameChartRow frame slot scale Z₀ c
            + s • frameRowIncrement frame slot scale H c) C) 0 0 := by
    intro C hC
    rcases hcomp C hC with hdet | hzero
    · simp only [hdet, zero_mul]
      exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
    · simpa using (hasDerivAt_rowPluecker_line (frameChartRow frame slot scale Z₀)
        (frameRowIncrement frame slot scale H) (mem_uniformTriples.mp hC) hzero).const_mul
          ((frameChartGap frame slot coef C Z₀).det)
  have hgd := HasDerivAt.fun_sum hterm
  simp only [Finset.sum_const_zero] at hgd
  have heq : (fun s : ℝ => ∑ C ∈ uniformTriples, (frameChartGap frame slot coef C Z₀).det
        * rowPluecker (fun c => frameChartRow frame slot scale Z₀ c
            + s • frameRowIncrement frame slot scale H c) C)
      =ᶠ[nhds 0] (fun s : ℝ => ∑ C ∈ uniformTriples,
        rowPluecker (frameChartRow frame slot scale Z₀) C
          * (frameChartGap frame slot coef C (Z₀ + s • H)).det) := by
    filter_upwards [eventually_posDef_rowSubsetFrame_line (frameChartRow frame slot scale Z₀)
      (frameRowIncrement frame slot scale H) hPD] with s hs
    have hx := sum_rowPluecker_mul_det_rowGap_comm (frameChartRow frame slot scale Z₀)
      (fun c => frameChartRow frame slot scale Z₀ c + s • frameRowIncrement frame slot scale H c)
      hPD hs
    rw [← hline s] at hx
    simp only [rowGapMatrix_frameChartRow frame slot coef scale hscale] at hx
    rw [← hline s]
    exact hx.symm
  exact (hfd.congr_of_eventuallyEq heq).unique hgd

/-- **The sum over triples is the sum over the tight enumeration**, when every other triple
contributes zero. -/
theorem sum_uniformTriples_eq_sum_enum {n : ℕ} (T : Fin n → Finset (Fin 6))
    (hinj : Function.Injective T) (hcard : ∀ k, (T k).card = 3) (φ : Finset (Fin 6) → ℝ)
    (hφ : ∀ C ∈ uniformTriples, (∀ k, T k ≠ C) → φ C = 0) :
    ∑ C ∈ uniformTriples, φ C = ∑ k, φ (T k) := by
  rw [← Finset.sum_image (fun x _ y _ h => hinj h)]
  symm
  apply Finset.sum_subset
  · intro C hC
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hC
    exact mem_uniformTriples.mpr (hcard k)
  · intro C hC hnot
    exact hφ C hC fun k hk => hnot (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hk⟩)

/-- **The canonical stress of a tight enumeration.**  If `T` lists the tight triples and every
other triple is coplanar, then `μ_k = det(V_{T k})²` is a stress of the tight forms. -/
theorem sum_enum_rowPluecker_mul_detLinearThree_eq_zero (frame : Fin 6 → Bool)
    (slot : Fin 6 → Fin 3) (coef scale : Fin 6 → ℝ) (hscale : ∀ c, scale c ^ 2 = coef c)
    (Z₀ : Fin 3 → Fin 3 → ℝ)
    (hPD : (rowSubsetFrame (frameChartRow frame slot scale Z₀) Finset.univ).PosDef)
    {n : ℕ} (T : Fin n → Finset (Fin 6)) (hinj : Function.Injective T)
    (hcard : ∀ k, (T k).card = 3) (hdet : ∀ k, (frameChartGap frame slot coef (T k) Z₀).det = 0)
    (hcop : ∀ C : Finset (Fin 6), C.card = 3 → (∀ k, T k ≠ C) →
      rowPluecker (frameChartRow frame slot scale Z₀) C = 0)
    (H : Fin 3 → Fin 3 → ℝ) :
    ∑ k, rowPluecker (frameChartRow frame slot scale Z₀) (T k)
      * detLinearThree (frameChartGap frame slot coef (T k) Z₀)
          (frameGapLinear frame slot coef Z₀ (T k) H) = 0 := by
  have hcomp : ∀ C ∈ uniformTriples, (frameChartGap frame slot coef C Z₀).det = 0
      ∨ rowPluecker (frameChartRow frame slot scale Z₀) C = 0 := by
    intro C hC
    by_cases hT : ∃ k, T k = C
    · obtain ⟨k, rfl⟩ := hT
      exact Or.inl (hdet k)
    · exact Or.inr (hcop C (mem_uniformTriples.mp hC) fun k hk => hT ⟨k, hk⟩)
  rw [← sum_uniformTriples_eq_sum_enum T hinj hcard (fun C =>
      rowPluecker (frameChartRow frame slot scale Z₀) C
        * detLinearThree (frameChartGap frame slot coef C Z₀)
            (frameGapLinear frame slot coef Z₀ C H))
    (fun C hC hnot => by rw [hcop C (mem_uniformTriples.mp hC) hnot, zero_mul])]
  exact sum_rowPluecker_mul_detLinearThree_eq_zero frame slot coef scale hscale Z₀ H hPD hcomp


/-- The first-order form of the gap of one triple at `Z₀`, as a linear map. -/
noncomputable def frameGapForm (frame : Fin 6 → Bool) (slot : Fin 6 → Fin 3) (coef : Fin 6 → ℝ)
    (Z₀ : Fin 3 → Fin 3 → ℝ) (C : Finset (Fin 6)) : (Fin 3 → Fin 3 → ℝ) →ₗ[ℝ] ℝ where
  toFun H := detLinearThree (frameChartGap frame slot coef C Z₀)
    (frameGapLinear frame slot coef Z₀ C H)
  map_add' H H' := by rw [frameGapLinear_add, detLinearThree_add]
  map_smul' a H := by
    rw [frameGapLinear_smul, RingHom.id_apply, smul_eq_mul]
    unfold detLinearThree
    simp only [Matrix.smul_apply, smul_eq_mul]
    ring

/-- **THE LOCAL THEOREM AT A COPLANAR TIE, CHART FORM.**  At a chart point with a positive
definite frame, let `T` list the tight triples.  Every tight gap has determinant zero and
rank two.  Every other triple is coplanar.  Then the tight forms carry the canonical positive
stress `μ_k = det(V_{T k})²`.  With full rank, some tight gap is positive semidefinite near
`Z₀`, with linear growth of its determinant, and positive definite off `Z₀`. -/
theorem local_domination_of_coplanarFrameChart (frame : Fin 6 → Bool) (slot : Fin 6 → Fin 3)
    (coef scale : Fin 6 → ℝ) (hscale : ∀ c, scale c ^ 2 = coef c) (Z₀ : Fin 3 → Fin 3 → ℝ)
    (hPD : (rowSubsetFrame (frameChartRow frame slot scale Z₀) Finset.univ).PosDef)
    {n : ℕ} [NeZero n] (T : Fin n → Finset (Fin 6)) (hinj : Function.Injective T)
    (hcard : ∀ k, (T k).card = 3) (hdet : ∀ k, (frameChartGap frame slot coef (T k) Z₀).det = 0)
    (htrace : ∀ k, 0 < frameChartGap frame slot coef (T k) Z₀ 0 0
      + frameChartGap frame slot coef (T k) Z₀ 1 1 + frameChartGap frame slot coef (T k) Z₀ 2 2)
    (hsecond : ∀ k, 0 < secondInvariantThree (frameChartGap frame slot coef (T k) Z₀))
    (hcop : ∀ C : Finset (Fin 6), C.card = 3 → (∀ k, T k ≠ C) →
      rowPluecker (frameChartRow frame slot scale Z₀) C = 0)
    (hspan : ∀ H : Fin 3 → Fin 3 → ℝ, (∀ k, detLinearThree (frameChartGap frame slot coef (T k) Z₀)
      (frameGapLinear frame slot coef Z₀ (T k) H) = 0) → H = 0) :
    ∃ c : ℝ, 0 < c ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ H : Fin 3 → Fin 3 → ℝ, ‖H‖ < δ →
      ∃ k : Fin n, c * ‖H‖ ≤ (frameChartGap frame slot coef (T k) (Z₀ + H)).det ∧
        (frameChartGap frame slot coef (T k) (Z₀ + H)).PosSemidef ∧
        (H ≠ 0 → (frameChartGap frame slot coef (T k) (Z₀ + H)).PosDef) := by
  set G : Fin n → Matrix (Fin 3) (Fin 3) ℝ := fun k => frameChartGap frame slot coef (T k) Z₀
    with hGdef
  have hκ : ∀ c, |coef c| ≤ ∑ c, |coef c| := fun c =>
    Finset.single_le_sum (f := fun c => |coef c|) (fun c _ => abs_nonneg _) (Finset.mem_univ c)
  have hζ : ∀ a i, |Z₀ a i| ≤ ∑ a, ∑ i, |Z₀ a i| := fun a i =>
    (Finset.single_le_sum (f := fun i => |Z₀ a i|) (fun i _ => abs_nonneg _)
      (Finset.mem_univ i)).trans
    (Finset.single_le_sum (f := fun a => ∑ i, |Z₀ a i|)
      (fun a _ => Finset.sum_nonneg fun i _ => abs_nonneg _) (Finset.mem_univ a))
  have hΓ : ∀ k i j, |G k i j| ≤ ∑ k, ∑ i, ∑ j, |G k i j| := fun k i j =>
    ((Finset.single_le_sum (f := fun j => |G k i j|) (fun j _ => abs_nonneg _)
      (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, |G k i j|)
      (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ i))).trans
    (Finset.single_le_sum (f := fun k => ∑ i, ∑ j, |G k i j|)
      (fun k _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _)
      (Finset.mem_univ k))
  have hκ0 : 0 ≤ ∑ c, |coef c| := Finset.sum_nonneg fun c _ => abs_nonneg _
  have hζ0 : 0 ≤ ∑ a, ∑ i, |Z₀ a i| :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun i _ => abs_nonneg _
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨0, Finset.mem_univ _⟩
  have hμ : ∀ k, 0 < rowPluecker (frameChartRow frame slot scale Z₀) (T k) := by
    intro k
    refine rowPluecker_pos_of_posSemidef _ hPD (hcard k) ?_
    rw [rowGapMatrix_frameChartRow frame slot coef scale hscale]
    exact posSemidef_three_of_invariants (frameChartGap_transpose frame slot coef (T k) Z₀)
      (htrace k).le (hsecond k).le (hdet k).ge
  exact local_domination_of_gapCertificate (fun k Z => frameChartGap frame slot coef (T k) Z) Z₀ G
    (fun k H => frameGapLinear frame slot coef Z₀ (T k) H)
    (fun k H => frameGapQuadratic frame slot coef (T k) H)
    (fun k => frameGapForm frame slot coef Z₀ (T k))
    (fun k => rowPluecker (frameChartRow frame slot scale Z₀) (T k))
    (84 * (∑ c, |coef c|) * (∑ a, ∑ i, |Z₀ a i|)) (42 * ∑ c, |coef c|)
    (∑ k, ∑ i, ∑ j, |G k i j|)
    (Finset.univ.inf' hne fun k => G k 0 0 + G k 1 1 + G k 2 2)
    (Finset.univ.inf' hne fun k => secondInvariantThree (G k)) (by positivity) (by positivity)
    (fun k H => frameChartGap_add frame slot coef Z₀ H (T k))
    (fun k Z => frameChartGap_transpose frame slot coef (T k) Z)
    (fun k H i j => abs_frameGapLinear_le frame slot coef hκ hζ (T k) H i j)
    (fun k H i j => abs_frameGapQuadratic_le frame slot coef hκ (T k) H i j)
    hΓ hdet (fun k => Finset.inf'_le _ (Finset.mem_univ k))
    ((Finset.lt_inf'_iff hne).mpr fun k _ => htrace k)
    (fun k => Finset.inf'_le _ (Finset.mem_univ k))
    ((Finset.lt_inf'_iff hne).mpr fun k _ => hsecond k)
    (fun k H => rfl) hμ
    (fun H => sum_enum_rowPluecker_mul_detLinearThree_eq_zero frame slot coef scale hscale Z₀ hPD
      T hinj hcard hdet hcop H)
    hspan

/-- **THE LOCAL THEOREM AT A COPLANAR UNIFORM TIE.**  Take a uniform tie whose non-dominating
triples have zero bracket, in the shape of the coplanar-tie condition.  Read it in a frame
chart, and let `T` list the dominating triples.  If every dominating gap has rank two and the
dominating forms have full rank, then some dominating gap is positive semidefinite near the
chart point, with linear growth, and positive definite off it.  The stress is canonical and
needs no data. -/
theorem local_domination_of_coplanarUniformTie (frame : Fin 6 → Bool) (slot : Fin 6 → Fin 3)
    (coef scale : Fin 6 → ℝ) (hscale : ∀ c, scale c ^ 2 = coef c) (D : WeightedDesign 6 3)
    (huniform : ∀ c, D.weight c = 1 / 6) (htie : IsTie D)
    (hbracket : ∀ x y z : Fin 6, x ≠ y → x ≠ z → y ≠ z →
      ¬ Dominates D ({x, y, z} : Finset (Fin 6)) →
        tripleBracket (D.atom x) (D.atom y) (D.atom z) = 0)
    (R : Matrix (Fin 3) (Fin 3) ℝ) (hR : IsUnit R) (Z₀ : Fin 3 → Fin 3 → ℝ)
    (hatom : ∀ c, D.atom c = Rᵀ *ᵥ frameChartRow frame slot scale Z₀ c)
    {n : ℕ} [NeZero n] (T : Fin n → Finset (Fin 6)) (hinj : Function.Injective T)
    (hcard : ∀ k, (T k).card = 3) (hdom : ∀ k, Dominates D (T k))
    (hcover : ∀ C : Finset (Fin 6), C.card = 3 → Dominates D C → ∃ k, T k = C)
    (htrace : ∀ k, 0 < frameChartGap frame slot coef (T k) Z₀ 0 0
      + frameChartGap frame slot coef (T k) Z₀ 1 1 + frameChartGap frame slot coef (T k) Z₀ 2 2)
    (hsecond : ∀ k, 0 < secondInvariantThree (frameChartGap frame slot coef (T k) Z₀))
    (hspan : ∀ H : Fin 3 → Fin 3 → ℝ, (∀ k, detLinearThree (frameChartGap frame slot coef (T k) Z₀)
      (frameGapLinear frame slot coef Z₀ (T k) H) = 0) → H = 0) :
    ∃ c : ℝ, 0 < c ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ H : Fin 3 → Fin 3 → ℝ, ‖H‖ < δ →
      ∃ k : Fin n, c * ‖H‖ ≤ (frameChartGap frame slot coef (T k) (Z₀ + H)).det ∧
        (frameChartGap frame slot coef (T k) (Z₀ + H)).PosSemidef ∧
        (H ≠ 0 → (frameChartGap frame slot coef (T k) (Z₀ + H)).PosDef) := by
  have hdetR : R.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det R).mp hR).ne_zero
  have hpar : Rᵀ * rowSubsetFrame (frameChartRow frame slot scale Z₀) Finset.univ * R
      = (6 : ℝ) • 1 := by
    have h := D.isParseval
    simp only [huniform] at h
    rw [← Finset.smul_sum] at h
    have hsum : Rᵀ * rowSubsetFrame (frameChartRow frame slot scale Z₀) Finset.univ * R
        = ∑ c, atomMatrix (D.atom c) := by
      unfold rowSubsetFrame
      rw [Matrix.mul_sum, Matrix.sum_mul]
      exact Finset.sum_congr rfl fun c _ => by rw [hatom c, atomMatrix_transpose_mulVec]
    rw [hsum, ← h, smul_smul]
    norm_num
  have hPD : (rowSubsetFrame (frameChartRow frame slot scale Z₀) Finset.univ).PosDef := by
    refine (rowSubsetFrame_posSemidef _ _).posDef_iff_det_ne_zero.mpr fun h0 => ?_
    have h := congrArg Matrix.det hpar
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h0, Matrix.det_smul, Matrix.det_one,
      Fintype.card_fin] at h
    norm_num at h
  have hdet : ∀ k, (frameChartGap frame slot coef (T k) Z₀).det = 0 := by
    intro k
    have h0 := det_subsetSum_sub_one_eq_zero_of_isTie_of_dominates D htie (hcard k) (hdom k)
    rw [subsetSum_sub_one_eq_frameChartGap frame slot coef scale hscale D huniform R Z₀ hatom,
      Matrix.det_smul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Fintype.card_fin] at h0
    have hfac : (1 / 6 : ℝ) ^ 3 * R.det ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hdetR)
    have h1 : (1 / 6 : ℝ) ^ 3 * R.det ^ 2 * (frameChartGap frame slot coef (T k) Z₀).det = 0 := by
      linear_combination h0
    exact (mul_eq_zero.mp h1).resolve_left hfac
  have hNTC := nonDominatingCoplanar_of_bracket D hbracket
  have hcop : ∀ C : Finset (Fin 6), C.card = 3 → (∀ k, T k ≠ C) →
      rowPluecker (frameChartRow frame slot scale Z₀) C = 0 := by
    intro C hC hnot
    have hnd : ¬ Dominates D C := fun hd => by
      obtain ⟨k, hk⟩ := hcover C hC hd
      exact hnot k hk
    have h0 := hNTC C hC hnd
    rw [shadowDeterminant_eq_rowPluecker D R _ huniform hatom hC] at h0
    have hfac : (1 / 216 : ℝ) * R.det ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hdetR)
    exact (mul_eq_zero.mp h0).resolve_left hfac
  exact local_domination_of_coplanarFrameChart frame slot coef scale hscale Z₀ hPD T hinj hcard
    hdet htrace hsecond hcop hspan


/-! ## 11. Tie C from the canonical stress

At tie C the three light rows lie on one line.  So every triple with two light atoms is
coplanar, and these are exactly the ten triples that do not dominate.  The canonical stress
then gives the local theorem at tie C with no stress data. -/

/-- **Two parallel rows make a triple coplanar.** -/
theorem rowPluecker_eq_zero_of_parallel (v : Fin 6 → Fin 3 → ℝ) (u : Fin 3 → ℝ)
    {C : Finset (Fin 6)} (hC : C.card = 3) {x y : Fin 6} (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y)
    {α β : ℝ} (hα : α ≠ 0) (hvx : v x = α • u) (hvy : v y = β • u) : rowPluecker v C = 0 := by
  rw [rowPluecker_of_card v hC]
  have hx' : x ∈ Set.range (C.orderEmbOfFin hC) := by
    rw [Finset.range_orderEmbOfFin]
    exact hx
  have hy' : y ∈ Set.range (C.orderEmbOfFin hC) := by
    rw [Finset.range_orderEmbOfFin]
    exact hy
  obtain ⟨i, hi⟩ := hx'
  obtain ⟨j, hj⟩ := hy'
  have hji : j ≠ i := fun h => hxy (by rw [← hi, ← hj, h])
  have hrow : rowRows v (C.orderEmbOfFin hC) j
      = (β / α) • rowRows v (C.orderEmbOfFin hC) i := by
    ext k
    simp only [rowRows, Matrix.of_apply, hi, hj, hvx, hvy, Pi.smul_apply, smul_eq_mul]
    field_simp
  have hdet : (rowRows v (C.orderEmbOfFin hC)).det = 0 := by
    rw [← Matrix.det_updateRow_add_smul_self (rowRows v (C.orderEmbOfFin hC)) hji (-(β / α))]
    apply Matrix.det_eq_zero_of_row_eq_zero j
    intro k
    rw [Matrix.updateRow_self, hrow]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hdet]
  ring

/-- The common direction of the light rows at tie C. -/
private noncomputable def tieCLightDirection : Fin 3 → ℝ := ![1, -1, 1]

/-- **The light rows of tie C are parallel.** -/
private theorem tieC_lightRow_parallel (c : Fin 6) (hc : c ∈ ({1, 3, 5} : Finset (Fin 6))) :
    ∃ α : ℝ, α ≠ 0 ∧ frameChartRow tieCFrame tieCSlot tieCScale tieCChartBase c
      = α • tieCLightDirection := by
  have h5 : Real.sqrt 5 / 3 ≠ 0 := by positivity
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl
  · refine ⟨-(Real.sqrt 5 / 3), neg_ne_zero.mpr h5, ?_⟩
    ext i
    fin_cases i <;>
    simp [frameChartRow, tieCFrame, tieCSlot, tieCScale, tieCChartBase, tieCLightDirection]
  · refine ⟨Real.sqrt 5 / 3, h5, ?_⟩
    ext i
    fin_cases i <;>
    simp [frameChartRow, tieCFrame, tieCSlot, tieCScale, tieCChartBase, tieCLightDirection]
  · refine ⟨Real.sqrt 5 / 3, h5, ?_⟩
    ext i
    fin_cases i <;>
    simp [frameChartRow, tieCFrame, tieCSlot, tieCScale, tieCChartBase, tieCLightDirection]

/-- Every triple outside the tight list of tie C has two light atoms. -/
private theorem tieC_nonTight_two_light :
    ∀ C ∈ uniformTriples, (∀ k, tieCTight k ≠ C) → 1 < (C ∩ {1, 3, 5}).card := by
  decide

theorem tieCTight_injective : Function.Injective tieCTight := by
  decide

/-- **NTC AT TIE C, CHART FORM.** -/
theorem tieC_coplanar (C : Finset (Fin 6)) (hC : C.card = 3) (hnot : ∀ k, tieCTight k ≠ C) :
    rowPluecker (frameChartRow tieCFrame tieCSlot tieCScale tieCChartBase) C = 0 := by
  obtain ⟨x, hx, y, hy, hxy⟩ :=
    Finset.one_lt_card.mp (tieC_nonTight_two_light C (mem_uniformTriples.mpr hC) hnot)
  obtain ⟨α, hα, hvx⟩ := tieC_lightRow_parallel x (Finset.mem_inter.mp hx).2
  obtain ⟨β, -, hvy⟩ := tieC_lightRow_parallel y (Finset.mem_inter.mp hy).2
  exact rowPluecker_eq_zero_of_parallel _ tieCLightDirection hC (Finset.mem_inter.mp hx).1
    (Finset.mem_inter.mp hy).1 hxy hα hvx hvy

/-- The frame of tie C is `1 + (5/3) w wᵀ` with `w = (1, -1, 1)`. -/
theorem tieC_rowSubsetFrame :
    rowSubsetFrame (frameChartRow tieCFrame tieCSlot tieCScale tieCChartBase) Finset.univ
      = !![8 / 3, -(5 / 3), 5 / 3; -(5 / 3), 8 / 3, -(5 / 3); 5 / 3, -(5 / 3), 8 / 3] := by
  unfold rowSubsetFrame
  simp only [atomMatrix_frameChartRow tieCFrame tieCSlot tieCCoef tieCScale tieCScale_sq,
    tieCChartOuter_base]
  rw [Fin.sum_univ_six]
  ext i j
  fin_cases i <;> fin_cases j <;>
  simp only [Matrix.cons_val, Matrix.add_apply, axisOuterThree, tieCLightBase, Matrix.of_apply,
    Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val', Matrix.empty_val',
    Matrix.cons_val_fin_one] <;> norm_num [Fin.ext_iff]

theorem tieC_rowSubsetFrame_posDef :
    (rowSubsetFrame (frameChartRow tieCFrame tieCSlot tieCScale tieCChartBase)
      Finset.univ).PosDef := by
  refine (rowSubsetFrame_posSemidef _ _).posDef_iff_det_ne_zero.mpr ?_
  rw [tieC_rowSubsetFrame, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons,
    Matrix.tail_cons]
  norm_num

/-- **THE LOCAL THEOREM AT TIE C FROM THE CANONICAL STRESS.**  The same conclusion as
`tieC_chart_local_domination`, with no stress data: the stress is `det(V_{T k})²`. -/
theorem tieC_chart_local_domination_of_canonicalStress :
    ∃ c : ℝ, 0 < c ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ H : Fin 3 → Fin 3 → ℝ, ‖H‖ < δ →
      ∃ k : Fin 10,
        c * ‖H‖ ≤ (frameChartGap tieCFrame tieCSlot tieCCoef (tieCTight k)
          (tieCChartBase + H)).det ∧
        (frameChartGap tieCFrame tieCSlot tieCCoef (tieCTight k) (tieCChartBase + H)).PosSemidef ∧
        (H ≠ 0 →
          (frameChartGap tieCFrame tieCSlot tieCCoef (tieCTight k) (tieCChartBase + H)).PosDef) :=
  local_domination_of_coplanarFrameChart tieCFrame tieCSlot tieCCoef tieCScale tieCScale_sq
    tieCChartBase tieC_rowSubsetFrame_posDef tieCTight tieCTight_injective tieCTight_card
    (fun k => by rw [tieCChartGap_base]; exact tieCBaseGap_det k)
    (fun k => by rw [tieCChartGap_base]; linarith [tieCBaseGap_trace_ge k])
    (fun k => by rw [tieCChartGap_base]; linarith [tieCBaseGap_secondInvariant_ge k])
    tieC_coplanar
    (fun H hzero => tieCForm_eq_zero_imp H fun k => by
      rw [← detLinearThree_tieCGapLinear, ← tieCChartGap_base]
      exact hzero k)


/-! ## 12. Ties A, B and D from the canonical stress

The bracket form of a Plücker coordinate lets an instance check coplanarity triple by triple.
At each of the three ties the loose triples are coplanar, so the canonical stress gives the
local theorem with no stress data. -/

/-- **The squared Plücker coordinate of three distinct rows is their squared bracket.** -/
theorem rowPluecker_triple_eq_bracket_sq (v : Fin 6 → Fin 3 → ℝ) {x y z : Fin 6}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    rowPluecker v {x, y, z} = tripleBracket (v x) (v y) (v z) ^ 2 := by
  have hC : ({x, y, z} : Finset (Fin 6)).card = 3 := card_triple_of_distinct hxy hxz hyz
  rw [rowPluecker_of_card v hC]
  set e₁ := enumerationEquiv (({x, y, z} : Finset (Fin 6)).orderEmbOfFin hC)
    (({x, y, z} : Finset (Fin 6)).orderEmbOfFin hC).injective (image_orderEmbOfFin hC) with he₁
  set e₂ := enumerationEquiv ![x, y, z] (injective_vecCons_three hxy hxz hyz)
    (image_vecCons_three_eq x y z) with he₂
  set σ : Equiv.Perm (Fin 3) := e₂.trans e₁.symm with hσdef
  have hσ : ∀ i, ({x, y, z} : Finset (Fin 6)).orderEmbOfFin hC (σ i) = ![x, y, z] i := by
    intro i
    exact congrArg Subtype.val (e₁.apply_symm_apply (e₂ i))
  have hrows : Matrix.of ![v x, v y, v z]
      = (rowRows v (({x, y, z} : Finset (Fin 6)).orderEmbOfFin hC)).submatrix σ id := by
    ext i j
    simp only [Matrix.submatrix_apply, rowRows, Matrix.of_apply, id, hσ]
    fin_cases i <;> rfl
  unfold tripleBracket
  rw [hrows, Matrix.det_permute, mul_pow]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

/-- The loose triples of tie B. -/
private def tieBLoose : Finset (Finset (Fin 6)) :=
  {{0, 1, 2}, {0, 1, 3}, {0, 1, 4}, {0, 1, 5}, {0, 2, 4}, {0, 3, 5}, {1, 2, 4}, {1, 3, 5}}

private theorem tieB_mem_loose : ∀ C ∈ uniformTriples, (∀ k, tieBTight k ≠ C) → C ∈ tieBLoose := by
  decide

theorem tieBTight_injective : Function.Injective tieBTight := by
  decide

/-- **NTC AT TIE B, CHART FORM.** -/
theorem tieB_coplanar (C : Finset (Fin 6)) (hC : C.card = 3) (hnot : ∀ k, tieBTight k ≠ C) :
    rowPluecker (frameChartRow tieBFrame tieBSlot tieBScale tieBChartBase) C = 0 := by
  have h := tieB_mem_loose C (mem_uniformTriples.mpr hC) hnot
  simp only [tieBLoose, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rw [rowPluecker_triple_eq_bracket_sq _ (by decide) (by decide) (by decide)] <;>
  simp [tripleBracket, Matrix.det_fin_three, frameChartRow, tieBFrame, tieBSlot, tieBScale,
    tieBChartBase, axisVecThree]

theorem tieB_rowSubsetFrame :
    rowSubsetFrame (frameChartRow tieBFrame tieBSlot tieBScale tieBChartBase) Finset.univ
      = !![13 / 4, 1, -(9 / 4); 1, 2, -1; -(9 / 4), -1, 13 / 4] := by
  unfold rowSubsetFrame
  simp only [atomMatrix_frameChartRow tieBFrame tieBSlot tieBCoef tieBScale tieBScale_sq,
    tieBChartOuter_base]
  rw [Fin.sum_univ_six]
  ext i j
  fin_cases i <;> fin_cases j <;>
  simp only [Matrix.cons_val, Matrix.add_apply, axisOuterThree, tieBApexBase, tieBRimBase,
    Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val',
    Matrix.empty_val', Matrix.cons_val_fin_one] <;> norm_num [Fin.ext_iff]

theorem tieB_rowSubsetFrame_posDef :
    (rowSubsetFrame (frameChartRow tieBFrame tieBSlot tieBScale tieBChartBase)
      Finset.univ).PosDef := by
  refine (rowSubsetFrame_posSemidef _ _).posDef_iff_det_ne_zero.mpr ?_
  rw [tieB_rowSubsetFrame, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons,
    Matrix.tail_cons]
  norm_num

/-- **THE LOCAL THEOREM AT TIE B FROM THE CANONICAL STRESS.** -/
theorem tieB_chart_local_domination_of_canonicalStress :
    ∃ c : ℝ, 0 < c ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ H : Fin 3 → Fin 3 → ℝ, ‖H‖ < δ →
      ∃ k : Fin 12,
        c * ‖H‖ ≤ (frameChartGap tieBFrame tieBSlot tieBCoef (tieBTight k)
          (tieBChartBase + H)).det ∧
        (frameChartGap tieBFrame tieBSlot tieBCoef (tieBTight k) (tieBChartBase + H)).PosSemidef ∧
        (H ≠ 0 →
          (frameChartGap tieBFrame tieBSlot tieBCoef (tieBTight k) (tieBChartBase + H)).PosDef) :=
  local_domination_of_coplanarFrameChart tieBFrame tieBSlot tieBCoef tieBScale tieBScale_sq
    tieBChartBase tieB_rowSubsetFrame_posDef tieBTight tieBTight_injective tieBTight_card
    (fun k => by rw [tieBChartGap_base]; exact tieBBaseGap_det k)
    (fun k => by rw [tieBChartGap_base]; linarith [tieBBaseGap_trace_ge k])
    (fun k => by rw [tieBChartGap_base]; linarith [tieBBaseGap_secondInvariant_ge k])
    tieB_coplanar
    (fun H hzero => tieBForm_eq_zero_imp H fun k => by
      rw [← detLinearThree_tieBGapLinear, ← tieBChartGap_base]
      exact hzero k)


/-- The loose triples of tie D. -/
private def tieDLoose : Finset (Finset (Fin 6)) :=
  {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {0, 3, 4}, {0, 3, 5}, {1, 2, 3}, {1, 2, 4}, {1, 2, 5}}

private theorem tieD_mem_loose : ∀ C ∈ uniformTriples, (∀ k, tieDTight k ≠ C) → C ∈ tieDLoose := by
  decide

theorem tieDTight_injective : Function.Injective tieDTight := by
  decide

/-- **NTC AT TIE D, CHART FORM.** -/
theorem tieD_coplanar (C : Finset (Fin 6)) (hC : C.card = 3) (hnot : ∀ k, tieDTight k ≠ C) :
    rowPluecker (frameChartRow tieDFrame tieDSlot tieDScale tieDChartBase) C = 0 := by
  have h := tieD_mem_loose C (mem_uniformTriples.mpr hC) hnot
  simp only [tieDLoose, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rw [rowPluecker_triple_eq_bracket_sq _ (by decide) (by decide) (by decide)] <;>
  simp [tripleBracket, Matrix.det_fin_three, frameChartRow, tieDFrame, tieDSlot, tieDScale,
    tieDChartBase, axisVecThree]

theorem tieD_rowSubsetFrame :
    rowSubsetFrame (frameChartRow tieDFrame tieDSlot tieDScale tieDChartBase) Finset.univ
      = !![4, -1, -1; -1, 9 / 10, 1 / 2; -1, 1 / 2, 9 / 10] := by
  unfold rowSubsetFrame
  simp only [atomMatrix_frameChartRow tieDFrame tieDSlot tieDCoef tieDScale tieDScale_sq,
    tieDChartOuter_base]
  rw [Fin.sum_univ_six]
  ext i j
  fin_cases i <;> fin_cases j <;>
  simp only [Matrix.cons_val, Matrix.add_apply,
    Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val',
    Matrix.empty_val', Matrix.cons_val_fin_one] <;> norm_num [Fin.ext_iff]

theorem tieD_rowSubsetFrame_posDef :
    (rowSubsetFrame (frameChartRow tieDFrame tieDSlot tieDScale tieDChartBase)
      Finset.univ).PosDef := by
  refine (rowSubsetFrame_posSemidef _ _).posDef_iff_det_ne_zero.mpr ?_
  rw [tieD_rowSubsetFrame, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons,
    Matrix.tail_cons]
  norm_num

/-- **THE LOCAL THEOREM AT TIE D FROM THE CANONICAL STRESS.** -/
theorem tieD_chart_local_domination_of_canonicalStress :
    ∃ c : ℝ, 0 < c ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ H : Fin 3 → Fin 3 → ℝ, ‖H‖ < δ →
      ∃ k : Fin 12,
        c * ‖H‖ ≤ (frameChartGap tieDFrame tieDSlot tieDCoef (tieDTight k)
          (tieDChartBase + H)).det ∧
        (frameChartGap tieDFrame tieDSlot tieDCoef (tieDTight k) (tieDChartBase + H)).PosSemidef ∧
        (H ≠ 0 →
          (frameChartGap tieDFrame tieDSlot tieDCoef (tieDTight k) (tieDChartBase + H)).PosDef) :=
  local_domination_of_coplanarFrameChart tieDFrame tieDSlot tieDCoef tieDScale tieDScale_sq
    tieDChartBase tieD_rowSubsetFrame_posDef tieDTight tieDTight_injective tieDTight_card
    (fun k => by rw [tieDChartGap_base]; exact tieDBaseGap_det k)
    (fun k => by rw [tieDChartGap_base]; linarith [tieDBaseGap_trace_ge k])
    (fun k => by rw [tieDChartGap_base]; linarith [tieDBaseGap_secondInvariant_ge k])
    tieD_coplanar
    (fun H hzero => tieDForm_eq_zero_imp H fun k => by
      rw [← detLinearThree_tieDGapLinear, ← tieDChartGap_base]
      exact hzero k)

/-- The loose triples of tie A. -/
private def tieALoose : Finset (Finset (Fin 6)) :=
  {{0, 1, 3}, {0, 1, 4}, {0, 3, 4}, {1, 2, 4}, {1, 3, 4}, {1, 4, 5}, {2, 3, 5}}

private theorem tieA_mem_loose : ∀ C ∈ uniformTriples, (∀ k, tieATight k ≠ C) → C ∈ tieALoose := by
  decide

theorem tieATight_injective : Function.Injective tieATight := by
  decide

/-- **NTC AT TIE A, CHART FORM.** -/
theorem tieA_coplanar (C : Finset (Fin 6)) (hC : C.card = 3) (hnot : ∀ k, tieATight k ≠ C) :
    rowPluecker (frameChartRow tieAFrame tieASlot tieAScale tieAChartBase) C = 0 := by
  have h := tieA_mem_loose C (mem_uniformTriples.mpr hC) hnot
  simp only [tieALoose, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rw [rowPluecker_triple_eq_bracket_sq _ (by decide) (by decide) (by decide)] <;>
  simp [tripleBracket, Matrix.det_fin_three, frameChartRow, tieAFrame, tieASlot, tieAScale,
    tieAChartBase, axisVecThree] <;>
  ring

theorem tieA_rowSubsetFrame :
    rowSubsetFrame (frameChartRow tieAFrame tieASlot tieAScale tieAChartBase) Finset.univ
      = !![9 / 40, 3 / 16, -(3 / 16); 3 / 16, 97 / 160, -(13 / 32); -(3 / 16), -(13 / 32), 97 / 160] := by
  unfold rowSubsetFrame
  simp only [atomMatrix_frameChartRow tieAFrame tieASlot tieACoef tieAScale tieAScale_sq,
    tieAChartOuter_base]
  rw [Fin.sum_univ_six]
  ext i j
  fin_cases i <;> fin_cases j <;>
  simp only [Matrix.cons_val, Matrix.add_apply,
    Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val',
    Matrix.empty_val', Matrix.cons_val_fin_one] <;> norm_num [Fin.ext_iff]

theorem tieA_rowSubsetFrame_posDef :
    (rowSubsetFrame (frameChartRow tieAFrame tieASlot tieAScale tieAChartBase)
      Finset.univ).PosDef := by
  refine (rowSubsetFrame_posSemidef _ _).posDef_iff_det_ne_zero.mpr ?_
  rw [tieA_rowSubsetFrame, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons,
    Matrix.tail_cons]
  norm_num

/-- **THE LOCAL THEOREM AT TIE A FROM THE CANONICAL STRESS.** -/
theorem tieA_chart_local_domination_of_canonicalStress :
    ∃ c : ℝ, 0 < c ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ H : Fin 3 → Fin 3 → ℝ, ‖H‖ < δ →
      ∃ k : Fin 13,
        c * ‖H‖ ≤ (frameChartGap tieAFrame tieASlot tieACoef (tieATight k)
          (tieAChartBase + H)).det ∧
        (frameChartGap tieAFrame tieASlot tieACoef (tieATight k) (tieAChartBase + H)).PosSemidef ∧
        (H ≠ 0 →
          (frameChartGap tieAFrame tieASlot tieACoef (tieATight k) (tieAChartBase + H)).PosDef) :=
  local_domination_of_coplanarFrameChart tieAFrame tieASlot tieACoef tieAScale tieAScale_sq
    tieAChartBase tieA_rowSubsetFrame_posDef tieATight tieATight_injective tieATight_card
    (fun k => by rw [tieAChartGap_base]; exact tieABaseGap_det k)
    (fun k => by rw [tieAChartGap_base]; linarith [tieABaseGap_trace_ge k])
    (fun k => by rw [tieAChartGap_base]; linarith [tieABaseGap_secondInvariant_ge k])
    tieA_coplanar
    (fun H hzero => tieAForm_eq_zero_imp H fun k => by
      rw [← detLinearThree_tieAGapLinear, ← tieAChartGap_base]
      exact hzero k)


/-! ## 13. The weight direction (target d)

The chart directions keep the weight parameter `t` fixed.  The weight directions move `t` with
the projector `P` fixed, which is the reweighting of a design.  Along `t + s δ` the first-order
form of a triple `C = {a, b, c}` is `-(δ_a K_bc + δ_b K_ac + δ_c K_ab)`, where `K_xy` is the
pair determinant of `P - diag t`.  So a stress `μ` has the weight row
`W_c = Σ_{C ∋ c} μ_C K_{C \ c}`, and `μ` is a Gordan stress in the weight directions of the
simplex exactly when `W` is constant.  For the canonical stress `μ_C = d_C / t^C` this row is
`W_c = Σ_{C ∋ c} t^{C \ c} det(a_C)² det(1 - Gram_{C \ c})`. -/

/-- The pair determinant of `P - diag t` on the labels `x, y`. -/
noncomputable def weightedPairDet (D : WeightedDesign 6 3) (t : Fin 6 → ℝ) (x y : Fin 6) : ℝ :=
  (projectionOfDesign D x x - t x) * (projectionOfDesign D y y - t y)
    - projectionOfDesign D x y ^ 2

/-- **The weight-direction form of one triple**, read along the order embedding. -/
noncomputable def tripleWeightForm (D : WeightedDesign 6 3) (t : Fin 6 → ℝ)
    (C : Finset (Fin 6)) (δ : Fin 6 → ℝ) : ℝ :=
  if h : C.card = 3 then
    -(δ (C.orderEmbOfFin h 0)
          * weightedPairDet D t (C.orderEmbOfFin h 1) (C.orderEmbOfFin h 2)
        + δ (C.orderEmbOfFin h 1)
          * weightedPairDet D t (C.orderEmbOfFin h 0) (C.orderEmbOfFin h 2)
        + δ (C.orderEmbOfFin h 2)
          * weightedPairDet D t (C.orderEmbOfFin h 0) (C.orderEmbOfFin h 1))
  else 0

theorem tripleWeightForm_of_card (D : WeightedDesign 6 3) (t : Fin 6 → ℝ) {C : Finset (Fin 6)}
    (hC : C.card = 3) (δ : Fin 6 → ℝ) :
    tripleWeightForm D t C δ
      = -(δ (C.orderEmbOfFin hC 0)
          * weightedPairDet D t (C.orderEmbOfFin hC 1) (C.orderEmbOfFin hC 2)
        + δ (C.orderEmbOfFin hC 1)
          * weightedPairDet D t (C.orderEmbOfFin hC 0) (C.orderEmbOfFin hC 2)
        + δ (C.orderEmbOfFin hC 2)
          * weightedPairDet D t (C.orderEmbOfFin hC 0) (C.orderEmbOfFin hC 1)) := by
  unfold tripleWeightForm
  split_ifs
  rfl

/-- **The derivative of a weighted gap determinant in a weight direction.** -/
theorem hasDerivAt_weightedTripleDet_weight (D : WeightedDesign 6 3) (t δ : Fin 6 → ℝ)
    {C : Finset (Fin 6)} (hC : C.card = 3) :
    HasDerivAt (fun s : ℝ => weightedTripleDet D (t + s • δ) C) (tripleWeightForm D t C δ) 0 := by
  set e := C.orderEmbOfFin hC with hedef
  have h01 : e 0 ≠ e 1 := e.injective.ne (by decide)
  have h02 : e 0 ≠ e 2 := e.injective.ne (by decide)
  have h12 : e 1 ≠ e 2 := e.injective.ne (by decide)
  have hpick : (fun i => e i) = ![e 0, e 1, e 2] := by
    funext i
    fin_cases i <;> rfl
  have hCset : C = {e 0, e 1, e 2} := by
    rw [← image_vecCons_three_eq, ← hpick]
    exact (image_orderEmbOfFin hC).symm
  have hfun : (fun s : ℝ => weightedTripleDet D (t + s • δ) C) = fun s : ℝ =>
      (tripleBlock (projectionOfDesign D) (e 0) (e 1) (e 2)).det
        - (t (e 0) + s * δ (e 0)) * pairMinorAt (projectionOfDesign D) (e 1) (e 2)
        - (t (e 1) + s * δ (e 1)) * pairMinorAt (projectionOfDesign D) (e 0) (e 2)
        - (t (e 2) + s * δ (e 2)) * pairMinorAt (projectionOfDesign D) (e 0) (e 1)
        + (t (e 1) + s * δ (e 1)) * (t (e 2) + s * δ (e 2)) * projectionOfDesign D (e 0) (e 0)
        + (t (e 0) + s * δ (e 0)) * (t (e 2) + s * δ (e 2)) * projectionOfDesign D (e 1) (e 1)
        + (t (e 0) + s * δ (e 0)) * (t (e 1) + s * δ (e 1)) * projectionOfDesign D (e 2) (e 2)
        - (t (e 0) + s * δ (e 0)) * (t (e 1) + s * δ (e 1)) * (t (e 2) + s * δ (e 2)) := by
    funext s
    rw [hCset, weightedTripleDet_triple D _ h01 h02 h12, det_weightedBlock_expand D _ h01 h02 h12]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hT : ∀ x, HasDerivAt (fun s : ℝ => t x + s * δ x) (δ x) 0 := fun x =>
    (((hasDerivAt_id' (0 : ℝ)).mul_const (δ x)).const_add (t x)).congr_deriv (by ring)
  have htotal :=
    ((((((((hasDerivAt_const (0 : ℝ) (tripleBlock (projectionOfDesign D) (e 0) (e 1) (e 2)).det).sub
      ((hT (e 0)).mul_const (pairMinorAt (projectionOfDesign D) (e 1) (e 2)))).sub
      ((hT (e 1)).mul_const (pairMinorAt (projectionOfDesign D) (e 0) (e 2)))).sub
      ((hT (e 2)).mul_const (pairMinorAt (projectionOfDesign D) (e 0) (e 1)))).add
      (((hT (e 1)).mul (hT (e 2))).mul_const (projectionOfDesign D (e 0) (e 0)))).add
      (((hT (e 0)).mul (hT (e 2))).mul_const (projectionOfDesign D (e 1) (e 1)))).add
      (((hT (e 0)).mul (hT (e 1))).mul_const (projectionOfDesign D (e 2) (e 2)))).sub
      (((hT (e 0)).mul (hT (e 1))).mul (hT (e 2))))
  rw [hfun]
  refine htotal.congr_deriv ?_
  rw [tripleWeightForm_of_card D t hC]
  simp only [Pi.mul_apply, weightedPairDet, pairMinorAt]
  ring

/-- The weight-direction form is linear in the direction. -/
theorem tripleWeightForm_eq_sum_single (D : WeightedDesign 6 3) (t : Fin 6 → ℝ)
    (C : Finset (Fin 6)) (δ : Fin 6 → ℝ) :
    tripleWeightForm D t C δ = ∑ c, δ c * tripleWeightForm D t C (Pi.single c 1) := by
  by_cases hC : C.card = 3
  · simp only [tripleWeightForm_of_card D t hC, Pi.single_apply, mul_neg, mul_add,
      Finset.sum_neg_distrib, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, mul_ite,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  · simp only [tripleWeightForm, hC, dite_false, mul_zero, Finset.sum_const_zero]

/-- **The weight row of a stress**: `W_c` is minus the stress combination of the forms in
the coordinate direction `c`. -/
noncomputable def weightStressRow (D : WeightedDesign 6 3) (t : Fin 6 → ℝ)
    (μ : Finset (Fin 6) → ℝ) (c : Fin 6) : ℝ :=
  -∑ C ∈ uniformTriples, μ C * tripleWeightForm D t C (Pi.single c 1)

/-- The stress combination of the weight forms is `- Σ_c δ_c W_c`. -/
theorem sum_mul_tripleWeightForm_eq (D : WeightedDesign 6 3) (t : Fin 6 → ℝ)
    (μ : Finset (Fin 6) → ℝ) (δ : Fin 6 → ℝ) :
    ∑ C ∈ uniformTriples, μ C * tripleWeightForm D t C δ
      = -∑ c, δ c * weightStressRow D t μ c := by
  unfold weightStressRow
  simp only [mul_neg, Finset.sum_neg_distrib, neg_neg, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [tripleWeightForm_eq_sum_single D t C δ, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => by ring

/-- **WEIGHT GORDAN IS A CONSTANT ROW.**  A stress vanishes on every weight direction of the
simplex exactly when its weight row is constant. -/
theorem weightGordan_iff_row_const (D : WeightedDesign 6 3) (t : Fin 6 → ℝ)
    (μ : Finset (Fin 6) → ℝ) :
    (∀ δ : Fin 6 → ℝ, ∑ c, δ c = 0 → ∑ C ∈ uniformTriples, μ C * tripleWeightForm D t C δ = 0)
      ↔ ∀ c c', weightStressRow D t μ c = weightStressRow D t μ c' := by
  constructor
  · intro h c c'
    have hδ := h (Pi.single c 1 - Pi.single c' 1) (by
      simp only [Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_pi_single', Finset.mem_univ,
        ite_true, sub_self])
    rw [sum_mul_tripleWeightForm_eq] at hδ
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.single_apply, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hδ
    linarith
  · intro h δ hδ
    rw [sum_mul_tripleWeightForm_eq]
    have hrow : ∀ c, weightStressRow D t μ c = weightStressRow D t μ 0 := fun c => h c 0
    simp only [hrow, ← Finset.sum_mul, hδ, zero_mul, neg_zero]

/-- **The first-order form of a stress in a weight direction.** -/
theorem hasDerivAt_sum_weightedTripleDet_weight (D : WeightedDesign 6 3) (t δ : Fin 6 → ℝ)
    (μ : Finset (Fin 6) → ℝ) :
    HasDerivAt (fun s : ℝ => ∑ C ∈ uniformTriples, μ C * weightedTripleDet D (t + s • δ) C)
      (-∑ c, δ c * weightStressRow D t μ c) 0 := by
  rw [← sum_mul_tripleWeightForm_eq]
  exact HasDerivAt.fun_sum fun C hC =>
    (hasDerivAt_weightedTripleDet_weight D t δ (mem_uniformTriples.mp hC)).const_mul (μ C)

end Gtz
