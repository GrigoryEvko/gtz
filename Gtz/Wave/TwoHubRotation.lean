/-
# Two hubs on the link `K₄` minus an edge (agent LA8)

This file gives a kernel proof of Theorem M2 of agent CF7 (report cf7, sections 1.3 to 1.8).

A HUB on the four vectors `a₁, a₂, a₃, a₄` is a vector `z` with `|z| > 1` that makes the five
triples `z + {a₁, a₂}`, `z + {a₁, a₃}`, `z + {a₁, a₄}`, `z + {a₂, a₃}` and `z + {a₂, a₄}` tight.
The link of the hub is `K₄` minus the edge `{a₃, a₄}`.

## The theorems

* `Gtz.eq_or_eq_neg_of_two_hubs` (Theorem M2): two hubs `a₅` and `a₆` on the same four vectors
  and the tight triple `a₂, a₃, a₄` give `a₆ = a₅` or `a₆ = -a₅`.
* `Gtz.eq_or_eq_neg_of_two_hubs_of_tight`: the same theorem with no norm hypothesis.  The
  eleven tight triples give `|a₅| > 1` and `|a₆| > 1` (`Gtz.TwoHub.one_lt_of_hub`).
* `Gtz.eq_or_eq_neg_of_hub_of_evenCycle` (Theorem M2*): the second atom completes only the four
  pairs of the cycle `13, 23, 24, 14`, and the product of its four link forms is positive.  The
  conclusion is the same.
* `Gtz.SixThreeCrux.false_of_twoHub_mem_chartArgmaxFamily`: no crux has the eleven triples of
  Theorem M2 (`Gtz.IsTwoHubConfiguration`) in its argmax family.
* `Gtz.SixThreeCrux.false_of_twoHub_compl`: the complement form, through the level flip.
* `Gtz.SixThreeCrux.false_of_coTwoHub_mem_chartArgmaxFamily`: the complement form with no
  image.  This is the pattern M1 of CF7.

## The phase data of an atom

Fix an atom `z` with `|z| > 1`, and put `r = √(|z|² - 1)` and `v_h = (z ⬝ a_h) / r`.  The phase
data (`Gtz.TwoHub.IsPhase`) are numbers `δ_h ≠ 0` with `v_h² + δ_h² = |a_h|² - 1` and
`v_h v_k - δ_h δ_k = a_h ⬝ a_k` on the four pairs of the cycle.  With the complex number
`ζ_h = v_h + i δ_h`, the two laws are `|ζ_h|² = |a_h|² - 1` and `a_h ⬝ a_k = Re (ζ_h ζ_k)`.  In
the vocabulary of `Gtz/Wave/LinkConfigurations.lean`, the link excess of `a_h` is `r² δ_h²` and
the link form of `a_h, a_k` is `-r² δ_h δ_k`.

* `Gtz.TwoHub.exists_isPhase_of_hub`: a hub has phase data, and the pair `12` obeys the same
  law.  The triangle law gives the signs.
* `Gtz.TwoHub.exists_isPhase_of_evenCycle`: an atom that completes the cycle with a positive
  product of the four link forms has phase data.

## The proof of Theorem M2

1. `Gtz.TwoHub.IsPhase.cross_eq`: the tight triple `a₂, a₃, a₄` gives
   `(m₂ g₃₄ - g₂₃ g₂₄)² = Im (ζ₂ ζ₃)² Im (ζ₂ ζ₄)²`.  The root with the sign plus makes the triple
   `z, a₃, a₄` tight with the link form `r² δ₃ δ₄` (`Gtz.TwoHub.IsPhase.isTightGap_of_root`).
   At a hub this is a `K₄` link, against `Gtz.LinkConfig.false_of_k4Link`.
2. `Gtz.TwoHub.rotation_core`: the two phase data have the same moduli and the same real parts
   of the products.  After one conjugation, `ζ₂' ζ₃' = ζ₂ ζ₃` and `ζ₂' ζ₄' = ζ₂ ζ₄`.  Then there
   is a unit complex number `ξ` with `ζ₂' = ξ ζ₂`, `ζ₃' = conj ξ ζ₃` and `ζ₄' = conj ξ ζ₄`.  For
   the first vector there are two cases.
3. Case (I), `Gtz.TwoHub.false_of_real_ratio`: `δ₃ v₄ = δ₄ v₃`.  The vector `δ₄ a₃ - δ₃ a₄` is
   orthogonal to the basis `z, a₁, a₂`.  Then `a₃` is parallel to `a₄`, against the tight
   triple `a₂, a₃, a₄`.
4. Case (II), `ζ₁' = ξ ζ₁`, with `ξ = c + i s`.  If `s = 0`, the two atoms are equal up to the
   sign (`Gtz.TwoHub.eq_or_eq_neg_of_proportional`).  If `s ≠ 0`, a linear functional has the
   values `-s δ₁, -s δ₂, s δ₃, s δ₄` on the four vectors.  A null combination of the four
   vectors then gives `4 δ₁² δ₂² = 1` (`Gtz.TwoHub.false_of_twisted_functional`).  Then the
   link form of the first hub is positive on each nontrivial combination of `a₁, a₂, a₃`,
   against `Gtz.LinkConfig.exists_comb_linkForm_nonpos`
   (`Gtz.TwoHub.form_pos_of_balanced`, `Gtz.TwoHub.false_of_balanced_phase`).

## The field

Each statement is real-only.  The real field enters in the triangle law, in the `K₄` link
lemma and in `Gtz.LinkConfig.exists_comb_linkForm_nonpos`.  The complex numbers of this file
are only a notation for pairs of real numbers.

## Reused names

`Gtz.lightTripleGap`, `Gtz.IsTightGap`, `Gtz.cruxScaledAtom`,
`Gtz.SixThreeCrux.isTightGap_cruxScaledAtom`, `Gtz.SixThreeCrux.one_lt_cruxScaledAtom_dot`,
`Gtz.SixThreeCrux.false_of_pattern_compl`, `Gtz.ComplementPattern.compl_triple_comp`,
`Gtz.ComplementPattern.mem_image_compl_of_compl_eq`, `Gtz.LightAtom.triple_ne_zero_of_heavy`,
`Gtz.LinkConfig.one_le_of_isTightGap`, `Gtz.LinkConfig.dot_eq_zero_of_unit`,
`Gtz.LinkConfig.linkForm`, `Gtz.LinkConfig.linkExcess`, `Gtz.LinkConfig.link_reading`,
`Gtz.LinkConfig.isTightGap_iff_link`, `Gtz.LinkConfig.link_triangle`,
`Gtz.LinkConfig.hub_sign`, `Gtz.LinkConfig.false_of_k4Link`,
`Gtz.LinkConfig.exists_comb_linkForm_nonpos`, `Gtz.LinkConfig.exists_dep4`,
`Gtz.LinkConfig.sq_sum_le_of_cauchy`, `Gtz.LinkConfig.gram_of_isTightGap`,
`Gtz.LinkConfig.eq_zero_of_orthogonal_tight` and `Gtz.LinkConfig.hasParallelPair_of_scaled`
come from the tree.
-/
import Mathlib
import Gtz.Wave.LinkConfigurations
import Gtz.Wave.TightFourSet
import Gtz.Wave.ComplementPatterns

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

namespace TwoHub

open LinkConfig LightAtom
open scoped ComplexConjugate

/-! ## Real algebra: the square roots of the link data -/

/-- **The numbers `δ` of a hub.**  The numbers `A_h` are the link excesses and the numbers
`B_hk` are the link forms.  The hypotheses are the readings of the three pairs through the
first vector and the two sign rules of the hub.  Then there are numbers `δ_h` with
`σ δ_h² = A_h` and `σ δ_h δ_k = -B_hk` on the five pairs.  The proof uses one square root,
`κ² = σ A₁`. -/
theorem exists_delta {σ A₁ A₂ A₃ A₄ B₁₂ B₁₃ B₁₄ B₂₃ B₂₄ : ℝ} (hσ : 0 < σ) (hA₁ : 0 < A₁)
    (r₁₂ : A₁ * A₂ = B₁₂ ^ 2) (r₁₃ : A₁ * A₃ = B₁₃ ^ 2) (r₁₄ : A₁ * A₄ = B₁₄ ^ 2)
    (s₂₃ : A₁ * B₂₃ = -(B₁₂ * B₁₃)) (s₂₄ : A₁ * B₂₄ = -(B₁₂ * B₁₄)) :
    ∃ δ₁ δ₂ δ₃ δ₄ : ℝ, σ * δ₁ ^ 2 = A₁ ∧ σ * δ₂ ^ 2 = A₂ ∧ σ * δ₃ ^ 2 = A₃ ∧
      σ * δ₄ ^ 2 = A₄ ∧ σ * (δ₁ * δ₂) = -B₁₂ ∧ σ * (δ₁ * δ₃) = -B₁₃ ∧
      σ * (δ₁ * δ₄) = -B₁₄ ∧ σ * (δ₂ * δ₃) = -B₂₃ ∧ σ * (δ₂ * δ₄) = -B₂₄ := by
  have hprod : 0 < σ * A₁ := mul_pos hσ hA₁
  obtain ⟨κ, hκ0, hκ⟩ : ∃ κ : ℝ, 0 < κ ∧ κ ^ 2 = σ * A₁ :=
    ⟨Real.sqrt (σ * A₁), Real.sqrt_pos.mpr hprod, Real.sq_sqrt hprod.le⟩
  obtain ⟨u, hu⟩ : ∃ u : ℝ, κ * u = 1 := ⟨κ⁻¹, mul_inv_cancel₀ hκ0.ne'⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ, σ * t = 1 := ⟨σ⁻¹, mul_inv_cancel₀ hσ.ne'⟩
  refine ⟨κ * t, -B₁₂ * u, -B₁₃ * u, -B₁₄ * u, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination σ * t ^ 2 * hκ + A₁ * (σ * t + 1) * ht
  · linear_combination (-(σ * u ^ 2)) * r₁₂ - A₂ * u ^ 2 * hκ + A₂ * (κ * u + 1) * hu
  · linear_combination (-(σ * u ^ 2)) * r₁₃ - A₃ * u ^ 2 * hκ + A₃ * (κ * u + 1) * hu
  · linear_combination (-(σ * u ^ 2)) * r₁₄ - A₄ * u ^ 2 * hκ + A₄ * (κ * u + 1) * hu
  · linear_combination (-(B₁₂ * κ * u)) * ht - B₁₂ * hu
  · linear_combination (-(B₁₃ * κ * u)) * ht - B₁₃ * hu
  · linear_combination (-(B₁₄ * κ * u)) * ht - B₁₄ * hu
  · linear_combination σ * u ^ 2 * s₂₃ + B₂₃ * u ^ 2 * hκ - B₂₃ * (κ * u + 1) * hu
  · linear_combination σ * u ^ 2 * s₂₄ + B₂₄ * u ^ 2 * hκ - B₂₄ * (κ * u + 1) * hu

/-- **The numbers `δ` of an even cycle.**  The hypotheses are the readings of the four pairs
`13, 14, 23, 24` and a positive product of the four numbers `B_hk`.  Then there are numbers
`δ_h` with `σ δ_h² = A_h` and `σ δ_h δ_k = -B_hk` on the four pairs.  The positive product
gives `B₂₄ B₁₃ = B₂₃ B₁₄`.  Then `Gtz.TwoHub.exists_delta` applies with the number
`-A₁ B₂₃ / B₁₃` in the place of `B₁₂`. -/
theorem exists_delta_of_cycle {σ A₁ A₂ A₃ A₄ B₁₃ B₁₄ B₂₃ B₂₄ : ℝ} (hσ : 0 < σ) (hA₁ : 0 < A₁)
    (r₁₃ : A₁ * A₃ = B₁₃ ^ 2) (r₁₄ : A₁ * A₄ = B₁₄ ^ 2) (r₂₃ : A₂ * A₃ = B₂₃ ^ 2)
    (r₂₄ : A₂ * A₄ = B₂₄ ^ 2) (hpar : 0 < B₁₃ * B₂₃ * B₂₄ * B₁₄) :
    ∃ δ₁ δ₂ δ₃ δ₄ : ℝ, σ * δ₁ ^ 2 = A₁ ∧ σ * δ₂ ^ 2 = A₂ ∧ σ * δ₃ ^ 2 = A₃ ∧
      σ * δ₄ ^ 2 = A₄ ∧ σ * (δ₁ * δ₃) = -B₁₃ ∧ σ * (δ₁ * δ₄) = -B₁₄ ∧
      σ * (δ₂ * δ₃) = -B₂₃ ∧ σ * (δ₂ * δ₄) = -B₂₄ := by
  have hB₁₃ : B₁₃ ≠ 0 := by
    intro h
    rw [h, zero_mul, zero_mul, zero_mul] at hpar
    exact lt_irrefl 0 hpar
  obtain ⟨w, hw⟩ : ∃ w : ℝ, B₁₃ * w = 1 := ⟨B₁₃⁻¹, mul_inv_cancel₀ hB₁₃⟩
  have hcross : B₂₄ * B₁₃ = B₂₃ * B₁₄ := by
    have hsq : (B₂₄ * B₁₃ - B₂₃ * B₁₄) * (B₂₄ * B₁₃ + B₂₃ * B₁₄) = 0 := by
      linear_combination (-(B₁₃ ^ 2)) * r₂₄ - A₂ * A₄ * r₁₃ + B₁₄ ^ 2 * r₂₃ + A₂ * A₃ * r₁₄
    rcases mul_eq_zero.mp hsq with h | h
    · exact sub_eq_zero.mp h
    · exfalso
      have hneg : B₁₃ * B₂₃ * B₂₄ * B₁₄ = -(B₂₃ * B₁₄) ^ 2 := by
        linear_combination B₂₃ * B₁₄ * h
      linarith [sq_nonneg (B₂₃ * B₁₄)]
  obtain ⟨δ₁, δ₂, δ₃, δ₄, q₁, q₂, q₃, q₄, -, q₁₃, q₁₄, q₂₃, q₂₄⟩ :=
    exists_delta (A₂ := A₂) (B₁₂ := -(A₁ * B₂₃ * w)) (B₂₃ := B₂₃) (B₂₄ := B₂₄) hσ hA₁
      (by linear_combination A₁ ^ 2 * w ^ 2 * r₂₃ - A₁ * A₂ * w ^ 2 * r₁₃
        - A₁ * A₂ * (B₁₃ * w + 1) * hw)
      r₁₃ r₁₄
      (by linear_combination (-(A₁ * B₂₃)) * hw)
      (by linear_combination (-(A₁ * B₂₄)) * hw + A₁ * w * hcross)
  exact ⟨δ₁, δ₂, δ₃, δ₄, q₁, q₂, q₃, q₄, q₁₃, q₁₄, q₂₃, q₂₄⟩

/-- The norm law of the phase data from the link excess.  Here `σ = |z|² - 1`, `p = z ⬝ a`
and `n = |a|²`. -/
theorem norm_of_link {σ r v δ p n : ℝ} (hσ : σ ≠ 0) (hr : r ^ 2 = σ) (hv : r * v = p)
    (hδ : σ * δ ^ 2 = σ * n - p * p - σ) : v ^ 2 + δ ^ 2 = n - 1 := by
  have h : σ * (v ^ 2 + δ ^ 2 - (n - 1)) = 0 := by
    linear_combination hδ - v ^ 2 * hr + (r * v + p) * hv
  have h' := (mul_eq_zero.mp h).resolve_left hσ
  linarith

/-- The product law of the phase data from the link form.  Here `σ = |z|² - 1`, `p = z ⬝ a`,
`p' = z ⬝ a'` and `g = a ⬝ a'`. -/
theorem re_of_link {σ r v v' δ δ' p p' g : ℝ} (hσ : σ ≠ 0) (hr : r ^ 2 = σ) (hv : r * v = p)
    (hv' : r * v' = p') (hδ : σ * (δ * δ') = -(σ * g - p * p')) : v * v' - δ * δ' = g := by
  have h : σ * (v * v' - δ * δ' - g) = 0 := by
    linear_combination (-1 : ℝ) * hδ - v * v' * hr + v' * r * hv + p * hv'
  have h' := (mul_eq_zero.mp h).resolve_left hσ
  linarith

/-- **The determinant identity of the triple `a₂, a₃, a₄`.**  Here `m_h = |a_h|² - 1`,
`g_hk = a_h ⬝ a_k` and `g = a₃ ⬝ a₄`.  The determinant of the Gram matrix minus the identity is
zero.  Then `m₂ g - g₂₃ g₂₄` is `Im (ζ₂ ζ₃) Im (ζ₂ ζ₄)` or the opposite number. -/
theorem cross_factor {m₂ m₃ m₄ g₂₃ g₂₄ g v₂ v₃ v₄ δ₂ δ₃ δ₄ : ℝ}
    (hm₂ : m₂ = v₂ ^ 2 + δ₂ ^ 2) (hm₃ : m₃ = v₃ ^ 2 + δ₃ ^ 2) (hm₄ : m₄ = v₄ ^ 2 + δ₄ ^ 2)
    (hg₂₃ : g₂₃ = v₂ * v₃ - δ₂ * δ₃) (hg₂₄ : g₂₄ = v₂ * v₄ - δ₂ * δ₄)
    (hdet : m₂ * m₃ * m₄ - m₂ * g ^ 2 - g₂₃ ^ 2 * m₄ + 2 * g₂₃ * g₂₄ * g - g₂₄ ^ 2 * m₃ = 0) :
    (m₂ * g - g₂₃ * g₂₄ - (v₂ * δ₃ + δ₂ * v₃) * (v₂ * δ₄ + δ₂ * v₄))
      * (m₂ * g - g₂₃ * g₂₄ + (v₂ * δ₃ + δ₂ * v₃) * (v₂ * δ₄ + δ₂ * v₄)) = 0 := by
  subst hm₂ hm₃ hm₄ hg₂₃ hg₂₄
  linear_combination (-(v₂ ^ 2 + δ₂ ^ 2)) * hdet

/-! ## Complex algebra: the rotation between two phase data -/

/-- Two complex numbers with the same square modulus and the same real part are equal or
conjugate. -/
theorem eq_or_eq_conj_of_normSq_of_re {w z : ℂ} (hn : Complex.normSq w = Complex.normSq z)
    (hre : w.re = z.re) : w = z ∨ w = conj z := by
  rw [Complex.normSq_apply, Complex.normSq_apply] at hn
  have him : (w.im - z.im) * (w.im + z.im) = 0 := by
    linear_combination hn - (w.re + z.re) * hre
  rcases mul_eq_zero.mp him with h | h
  · exact Or.inl (Complex.ext hre (sub_eq_zero.mp h))
  · refine Or.inr (Complex.ext ?_ ?_)
    · rw [Complex.conj_re]
      exact hre
    · rw [Complex.conj_im]
      linarith

/-- **The rotation for normalized products (CF7, steps 4 and 5).**  The numbers `w_h` have the
moduli of the numbers `z_h`.  The products `w₂ w₃` and `w₂ w₄` are `z₂ z₃` and `z₂ z₄`.  The
products `w₁ w₃` and `w₁ w₄` have the real parts of `z₁ z₃` and `z₁ z₄`.  Then `z₃ conj z₄` is
real, or there is a unit number `ξ` with `w₁ = ξ z₁`, `w₂ = ξ z₂`, `w₃ = conj ξ z₃` and
`w₄ = conj ξ z₄`.  The number `ξ` is `z₃ / w₃`. -/
theorem rotation_of_products {z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄ : ℂ} (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0)
    (hz₃ : z₃ ≠ 0) (hz₄ : z₄ ≠ 0) (n₁ : Complex.normSq w₁ = Complex.normSq z₁)
    (n₃ : Complex.normSq w₃ = Complex.normSq z₃) (n₄ : Complex.normSq w₄ = Complex.normSq z₄)
    (e₂₃ : w₂ * w₃ = z₂ * z₃) (e₂₄ : w₂ * w₄ = z₂ * z₄)
    (r₁₃ : (w₁ * w₃).re = (z₁ * z₃).re) (r₁₄ : (w₁ * w₄).re = (z₁ * z₄).re) :
    (z₃ * conj z₄).im = 0 ∨
      ∃ ξ : ℂ, Complex.normSq ξ = 1 ∧ w₁ = ξ * z₁ ∧ w₂ = ξ * z₂ ∧ w₃ = conj ξ * z₃ ∧
        w₄ = conj ξ * z₄ := by
  have hn₃ : Complex.normSq z₃ ≠ 0 := fun h => hz₃ (Complex.normSq_eq_zero.mp h)
  have hw₃ : w₃ ≠ 0 := by
    intro h
    rw [h, Complex.normSq_zero] at n₃
    exact hn₃ n₃.symm
  obtain ⟨ξ, hξw⟩ : ∃ ξ : ℂ, ξ * w₃ = z₃ := ⟨z₃ / w₃, div_mul_cancel₀ z₃ hw₃⟩
  have hnξ : Complex.normSq ξ = 1 := by
    have h : Complex.normSq (ξ * w₃) = Complex.normSq z₃ := by rw [hξw]
    rw [Complex.normSq_mul, n₃] at h
    exact mul_right_cancel₀ hn₃ (h.trans (one_mul _).symm)
  have hcc : ξ * conj ξ = 1 := by
    rw [Complex.mul_conj, hnξ, Complex.ofReal_one]
  have h₂ : w₂ = ξ * z₂ := by
    have k : (w₂ - ξ * z₂) * w₃ = 0 := by linear_combination e₂₃ - z₂ * hξw
    exact sub_eq_zero.mp ((mul_eq_zero.mp k).resolve_right hw₃)
  have h₃ : w₃ = conj ξ * z₃ := by linear_combination (conj ξ) * hξw - w₃ * hcc
  have k₄ : ξ * w₄ = z₄ := by
    have k : z₂ * (ξ * w₄ - z₄) = 0 := by linear_combination e₂₄ - w₄ * h₂
    exact sub_eq_zero.mp ((mul_eq_zero.mp k).resolve_left hz₂)
  have h₄ : w₄ = conj ξ * z₄ := by linear_combination (conj ξ) * k₄ - w₄ * hcc
  have n₁₃ : Complex.normSq (w₁ * w₃) = Complex.normSq (z₁ * z₃) := by
    rw [Complex.normSq_mul, Complex.normSq_mul, n₁, n₃]
  have n₁₄ : Complex.normSq (w₁ * w₄) = Complex.normSq (z₁ * z₄) := by
    rw [Complex.normSq_mul, Complex.normSq_mul, n₁, n₄]
  rcases eq_or_eq_conj_of_normSq_of_re n₁₃ r₁₃ with c₁₃ | c₁₃
  · right
    refine ⟨ξ, hnξ, ?_, h₂, h₃, h₄⟩
    have k : (w₁ - ξ * z₁) * w₃ = 0 := by linear_combination c₁₃ - z₁ * hξw
    exact sub_eq_zero.mp ((mul_eq_zero.mp k).resolve_right hw₃)
  · rcases eq_or_eq_conj_of_normSq_of_re n₁₄ r₁₄ with c₁₄ | c₁₄
    · right
      refine ⟨ξ, hnξ, ?_, h₂, h₃, h₄⟩
      have k : (w₁ * conj ξ - z₁) * z₄ = 0 := by linear_combination c₁₄ - w₁ * h₄
      have k' : w₁ * conj ξ = z₁ := sub_eq_zero.mp ((mul_eq_zero.mp k).resolve_right hz₄)
      linear_combination ξ * k' - w₁ * hcc
    · left
      rw [map_mul (starRingEnd ℂ) z₁ z₃] at c₁₃
      rw [map_mul (starRingEnd ℂ) z₁ z₄] at c₁₄
      have k : conj z₁ * (conj z₃ * z₄ - conj z₄ * z₃) = 0 := by
        linear_combination (-z₄) * c₁₃ + z₃ * c₁₄ + w₁ * z₄ * h₃ - w₁ * z₃ * h₄
      have hc₁ : conj z₁ ≠ 0 := fun h0 => hz₁ ((map_eq_zero (starRingEnd ℂ)).mp h0)
      have k' : conj z₃ * z₄ = conj z₄ * z₃ :=
        sub_eq_zero.mp ((mul_eq_zero.mp k).resolve_left hc₁)
      have him := congrArg Complex.im k'
      simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at him ⊢
      linear_combination (-1 / 2 : ℝ) * him

/-- **The rotation when the first product is equal.**  The hypothesis `w₂ w₃ = z₂ z₃` replaces
the equal real parts of this pair.  The equal and nonzero products of the imaginary parts
then give `w₂ w₄ = z₂ z₄`, and `Gtz.TwoHub.rotation_of_products` gives the number `ξ = c + i s`.
The conclusion keeps only the real parts of the numbers `w_h`. -/
theorem rotation_of_first_product {z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄ : ℂ} (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0)
    (hz₃ : z₃ ≠ 0) (hz₄ : z₄ ≠ 0) (n₁ : Complex.normSq w₁ = Complex.normSq z₁)
    (n₃ : Complex.normSq w₃ = Complex.normSq z₃) (n₄ : Complex.normSq w₄ = Complex.normSq z₄)
    (r₁₃ : (w₁ * w₃).re = (z₁ * z₃).re) (r₁₄ : (w₁ * w₄).re = (z₁ * z₄).re)
    (e₂₃ : w₂ * w₃ = z₂ * z₃) (r₂₄ : (w₂ * w₄).re = (z₂ * z₄).re)
    (hprod : (w₂ * w₃).im * (w₂ * w₄).im = (z₂ * z₃).im * (z₂ * z₄).im)
    (hne : (z₂ * z₃).im * (z₂ * z₄).im ≠ 0) :
    (z₃ * conj z₄).im = 0 ∨
      ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧ w₁.re = c * z₁.re - s * z₁.im ∧
        w₂.re = c * z₂.re - s * z₂.im ∧ w₃.re = c * z₃.re + s * z₃.im ∧
        w₄.re = c * z₄.re + s * z₄.im := by
  have him₂₃ : (w₂ * w₃).im = (z₂ * z₃).im := by rw [e₂₃]
  have h₂₃ne : (z₂ * z₃).im ≠ 0 := left_ne_zero_of_mul hne
  have him₂₄ : (w₂ * w₄).im = (z₂ * z₄).im := by
    rw [him₂₃] at hprod
    exact mul_left_cancel₀ h₂₃ne hprod
  have e₂₄ : w₂ * w₄ = z₂ * z₄ := Complex.ext r₂₄ him₂₄
  rcases rotation_of_products hz₁ hz₂ hz₃ hz₄ n₁ n₃ n₄ e₂₃ e₂₄ r₁₃ r₁₄ with
    h | ⟨ξ, hn, h₁, h₂, h₃, h₄⟩
  · exact Or.inl h
  · refine Or.inr ⟨ξ.re, ξ.im, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Complex.normSq_apply] at hn
      linear_combination hn
    · rw [h₁, Complex.mul_re]
    · rw [h₂, Complex.mul_re]
    · rw [h₃, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    · rw [h₄, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring

/-- **THE ROTATION BETWEEN TWO PHASE DATA (CF7, steps 2, 4 and 5).**  The numbers `w_h` have
the moduli of the numbers `z_h`.  The products of the four pairs `13, 14, 23, 24` have the
same real parts.  The products of the imaginary parts of the pairs `23` and `24` are equal and
not zero.  Then `z₃ conj z₄` is real, or there are real numbers `c, s` with `c² + s² = 1` such
that the real parts of `w₁, w₂` are the real parts of `(c + i s) z₁, (c + i s) z₂` and the real
parts of `w₃, w₄` are the real parts of `(c - i s) z₃, (c - i s) z₄`.  If `w₂ w₃` is the
conjugate of `z₂ z₃`, the proof replaces each `w_h` by its conjugate. -/
theorem rotation_core {z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄ : ℂ} (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0)
    (hz₃ : z₃ ≠ 0) (hz₄ : z₄ ≠ 0) (n₁ : Complex.normSq w₁ = Complex.normSq z₁)
    (n₂ : Complex.normSq w₂ = Complex.normSq z₂) (n₃ : Complex.normSq w₃ = Complex.normSq z₃)
    (n₄ : Complex.normSq w₄ = Complex.normSq z₄)
    (r₁₃ : (w₁ * w₃).re = (z₁ * z₃).re) (r₁₄ : (w₁ * w₄).re = (z₁ * z₄).re)
    (r₂₃ : (w₂ * w₃).re = (z₂ * z₃).re) (r₂₄ : (w₂ * w₄).re = (z₂ * z₄).re)
    (hprod : (w₂ * w₃).im * (w₂ * w₄).im = (z₂ * z₃).im * (z₂ * z₄).im)
    (hne : (z₂ * z₃).im * (z₂ * z₄).im ≠ 0) :
    (z₃ * conj z₄).im = 0 ∨
      ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧ w₁.re = c * z₁.re - s * z₁.im ∧
        w₂.re = c * z₂.re - s * z₂.im ∧ w₃.re = c * z₃.re + s * z₃.im ∧
        w₄.re = c * z₄.re + s * z₄.im := by
  have n₂₃ : Complex.normSq (w₂ * w₃) = Complex.normSq (z₂ * z₃) := by
    rw [Complex.normSq_mul, Complex.normSq_mul, n₂, n₃]
  rcases eq_or_eq_conj_of_normSq_of_re n₂₃ r₂₃ with e₂₃ | e₂₃
  · exact rotation_of_first_product hz₁ hz₂ hz₃ hz₄ n₁ n₃ n₄ r₁₃ r₁₄ e₂₃ r₂₄ hprod hne
  · have e₂₃' : conj w₂ * conj w₃ = z₂ * z₃ := by
      rw [← map_mul (starRingEnd ℂ) w₂ w₃, e₂₃, Complex.conj_conj]
    have key := rotation_of_first_product (w₁ := conj w₁) (w₂ := conj w₂) (w₃ := conj w₃)
      (w₄ := conj w₄) hz₁ hz₂ hz₃ hz₄
      (by rw [Complex.normSq_conj, n₁]) (by rw [Complex.normSq_conj, n₃])
      (by rw [Complex.normSq_conj, n₄])
      (by rw [← map_mul (starRingEnd ℂ) w₁ w₃, Complex.conj_re, r₁₃])
      (by rw [← map_mul (starRingEnd ℂ) w₁ w₄, Complex.conj_re, r₁₄])
      e₂₃'
      (by rw [← map_mul (starRingEnd ℂ) w₂ w₄, Complex.conj_re, r₂₄])
      (by rw [← map_mul (starRingEnd ℂ) w₂ w₃, ← map_mul (starRingEnd ℂ) w₂ w₄,
        Complex.conj_im, Complex.conj_im, neg_mul_neg, hprod])
      hne
    simpa only [Complex.conj_re] using key

/-- **The rotation for real pairs.**  This is `Gtz.TwoHub.rotation_core` for the complex
numbers `v_h + i δ_h` and `v_h' + i δ_h'`.  The first case is `δ₃ v₄ = δ₄ v₃`.  The second case
gives `v₁' = c v₁ - s δ₁`, `v₂' = c v₂ - s δ₂`, `v₃' = c v₃ + s δ₃` and `v₄' = c v₄ + s δ₄`
with `c² + s² = 1`. -/
theorem rotation_real {v₁ v₂ v₃ v₄ δ₁ δ₂ δ₃ δ₄ v₁' v₂' v₃' v₄' δ₁' δ₂' δ₃' δ₄' : ℝ}
    (hδ₁ : δ₁ ≠ 0) (hδ₂ : δ₂ ≠ 0) (hδ₃ : δ₃ ≠ 0) (hδ₄ : δ₄ ≠ 0)
    (n₁ : v₁' ^ 2 + δ₁' ^ 2 = v₁ ^ 2 + δ₁ ^ 2) (n₂ : v₂' ^ 2 + δ₂' ^ 2 = v₂ ^ 2 + δ₂ ^ 2)
    (n₃ : v₃' ^ 2 + δ₃' ^ 2 = v₃ ^ 2 + δ₃ ^ 2) (n₄ : v₄' ^ 2 + δ₄' ^ 2 = v₄ ^ 2 + δ₄ ^ 2)
    (r₁₃ : v₁' * v₃' - δ₁' * δ₃' = v₁ * v₃ - δ₁ * δ₃)
    (r₁₄ : v₁' * v₄' - δ₁' * δ₄' = v₁ * v₄ - δ₁ * δ₄)
    (r₂₃ : v₂' * v₃' - δ₂' * δ₃' = v₂ * v₃ - δ₂ * δ₃)
    (r₂₄ : v₂' * v₄' - δ₂' * δ₄' = v₂ * v₄ - δ₂ * δ₄)
    (hprod : (v₂' * δ₃' + δ₂' * v₃') * (v₂' * δ₄' + δ₂' * v₄')
      = (v₂ * δ₃ + δ₂ * v₃) * (v₂ * δ₄ + δ₂ * v₄))
    (hne : (v₂ * δ₃ + δ₂ * v₃) * (v₂ * δ₄ + δ₂ * v₄) ≠ 0) :
    δ₃ * v₄ = δ₄ * v₃ ∨
      ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧ v₁' = c * v₁ - s * δ₁ ∧ v₂' = c * v₂ - s * δ₂ ∧
        v₃' = c * v₃ + s * δ₃ ∧ v₄' = c * v₄ + s * δ₄ := by
  have hz : ∀ v δ : ℝ, δ ≠ 0 → (⟨v, δ⟩ : ℂ) ≠ 0 := fun v δ hδ h =>
    hδ (congrArg Complex.im h)
  have hn : ∀ v δ v' δ' : ℝ, v' ^ 2 + δ' ^ 2 = v ^ 2 + δ ^ 2 →
      Complex.normSq ⟨v', δ'⟩ = Complex.normSq ⟨v, δ⟩ := fun v δ v' δ' h => by
    rw [Complex.normSq_mk, Complex.normSq_mk]
    linear_combination h
  have key := rotation_core (z₁ := ⟨v₁, δ₁⟩) (z₂ := ⟨v₂, δ₂⟩) (z₃ := ⟨v₃, δ₃⟩)
    (z₄ := ⟨v₄, δ₄⟩) (w₁ := ⟨v₁', δ₁'⟩) (w₂ := ⟨v₂', δ₂'⟩) (w₃ := ⟨v₃', δ₃'⟩)
    (w₄ := ⟨v₄', δ₄'⟩) (hz v₁ δ₁ hδ₁) (hz v₂ δ₂ hδ₂) (hz v₃ δ₃ hδ₃) (hz v₄ δ₄ hδ₄)
    (hn _ _ _ _ n₁) (hn _ _ _ _ n₂) (hn _ _ _ _ n₃) (hn _ _ _ _ n₄) r₁₃ r₁₄ r₂₃ r₂₄ hprod hne
  rcases key with h | h
  · left
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at h
    linear_combination h
  · right
    exact h

/-! ## The phase data of an atom -/

/-- **The phase data of the atom `z` on the vectors `a₁, a₂, a₃, a₄`.**  The number `r` is
`√(|z|² - 1)`, the number `v_h` is `(z ⬝ a_h) / r`, and the numbers `δ_h` are not zero.  The
norm law is `v_h² + δ_h² = |a_h|² - 1`.  The product law is `v_h v_k - δ_h δ_k = a_h ⬝ a_k` on
the four pairs `13, 14, 23, 24`.  With `ζ_h = v_h + i δ_h`, the two laws are
`|ζ_h|² = |a_h|² - 1` and `Re (ζ_h ζ_k) = a_h ⬝ a_k`. -/
structure IsPhase (z a₁ a₂ a₃ a₄ : Fin 3 → ℝ) (r v₁ v₂ v₃ v₄ δ₁ δ₂ δ₃ δ₄ : ℝ) : Prop where
  /-- The scale `r` is positive. -/
  r_pos : 0 < r
  /-- The square of the scale is `|z|² - 1`. -/
  r_sq : r ^ 2 = z ⬝ᵥ z - 1
  /-- The number `v₁` is the dot product with `a₁` over the scale. -/
  dot₁ : r * v₁ = z ⬝ᵥ a₁
  /-- The number `v₂` is the dot product with `a₂` over the scale. -/
  dot₂ : r * v₂ = z ⬝ᵥ a₂
  /-- The number `v₃` is the dot product with `a₃` over the scale. -/
  dot₃ : r * v₃ = z ⬝ᵥ a₃
  /-- The number `v₄` is the dot product with `a₄` over the scale. -/
  dot₄ : r * v₄ = z ⬝ᵥ a₄
  /-- The norm law of `a₁`. -/
  norm₁ : v₁ ^ 2 + δ₁ ^ 2 = a₁ ⬝ᵥ a₁ - 1
  /-- The norm law of `a₂`. -/
  norm₂ : v₂ ^ 2 + δ₂ ^ 2 = a₂ ⬝ᵥ a₂ - 1
  /-- The norm law of `a₃`. -/
  norm₃ : v₃ ^ 2 + δ₃ ^ 2 = a₃ ⬝ᵥ a₃ - 1
  /-- The norm law of `a₄`. -/
  norm₄ : v₄ ^ 2 + δ₄ ^ 2 = a₄ ⬝ᵥ a₄ - 1
  /-- The product law of the pair `13`. -/
  re₁₃ : v₁ * v₃ - δ₁ * δ₃ = a₁ ⬝ᵥ a₃
  /-- The product law of the pair `14`. -/
  re₁₄ : v₁ * v₄ - δ₁ * δ₄ = a₁ ⬝ᵥ a₄
  /-- The product law of the pair `23`. -/
  re₂₃ : v₂ * v₃ - δ₂ * δ₃ = a₂ ⬝ᵥ a₃
  /-- The product law of the pair `24`. -/
  re₂₄ : v₂ * v₄ - δ₂ * δ₄ = a₂ ⬝ᵥ a₄
  /-- The number `δ₁` is not zero. -/
  ne₁ : δ₁ ≠ 0
  /-- The number `δ₂` is not zero. -/
  ne₂ : δ₂ ≠ 0
  /-- The number `δ₃` is not zero. -/
  ne₃ : δ₃ ≠ 0
  /-- The number `δ₄` is not zero. -/
  ne₄ : δ₄ ≠ 0

/-- The link form of two vectors from the scaled dot products: `r² (x ⬝ y - v_x v_y)`. -/
theorem linkForm_of_scaled {z x y : Fin 3 → ℝ} {r vx vy : ℝ} (hr : r ^ 2 = z ⬝ᵥ z - 1)
    (hx : r * vx = z ⬝ᵥ x) (hy : r * vy = z ⬝ᵥ y) :
    linkForm z x y = r ^ 2 * (x ⬝ᵥ y - vx * vy) := by
  simp only [linkForm]
  linear_combination (-(x ⬝ᵥ y)) * hr + r * vy * hx + (z ⬝ᵥ x) * hy

/-- The link excess of a vector from the norm law: `r² δ²`. -/
theorem linkExcess_of_scaled {z x : Fin 3 → ℝ} {r v δ : ℝ} (hr : r ^ 2 = z ⬝ᵥ z - 1)
    (hx : r * v = z ⬝ᵥ x) (hn : v ^ 2 + δ ^ 2 = x ⬝ᵥ x - 1) :
    linkExcess z x = r ^ 2 * δ ^ 2 := by
  simp only [linkExcess, linkForm]
  linear_combination (-(x ⬝ᵥ x - 1)) * hr + (r * v + z ⬝ᵥ x) * hx - r ^ 2 * hn

/-- **Phase data from the numbers `δ`.**  The atom `z` has `|z| > 1` and four positive link
excesses.  The numbers `δ_h` have `σ δ_h² = α_h` and `σ δ_h δ_k = -β_hk` on the four pairs of
the cycle, with `σ = |z|² - 1`.  Then the numbers `δ_h`, the scale `r = √σ` and the numbers
`v_h = (z ⬝ a_h) / r` are phase data. -/
theorem isPhase_of_delta {z a₁ a₂ a₃ a₄ : Fin 3 → ℝ} {δ₁ δ₂ δ₃ δ₄ : ℝ} (hz : 1 < z ⬝ᵥ z)
    (p₁ : 0 < linkExcess z a₁) (p₂ : 0 < linkExcess z a₂) (p₃ : 0 < linkExcess z a₃)
    (p₄ : 0 < linkExcess z a₄)
    (q₁ : (z ⬝ᵥ z - 1) * δ₁ ^ 2 = linkExcess z a₁)
    (q₂ : (z ⬝ᵥ z - 1) * δ₂ ^ 2 = linkExcess z a₂)
    (q₃ : (z ⬝ᵥ z - 1) * δ₃ ^ 2 = linkExcess z a₃)
    (q₄ : (z ⬝ᵥ z - 1) * δ₄ ^ 2 = linkExcess z a₄)
    (q₁₃ : (z ⬝ᵥ z - 1) * (δ₁ * δ₃) = -linkForm z a₁ a₃)
    (q₁₄ : (z ⬝ᵥ z - 1) * (δ₁ * δ₄) = -linkForm z a₁ a₄)
    (q₂₃ : (z ⬝ᵥ z - 1) * (δ₂ * δ₃) = -linkForm z a₂ a₃)
    (q₂₄ : (z ⬝ᵥ z - 1) * (δ₂ * δ₄) = -linkForm z a₂ a₄) :
    ∃ r v₁ v₂ v₃ v₄ : ℝ, IsPhase z a₁ a₂ a₃ a₄ r v₁ v₂ v₃ v₄ δ₁ δ₂ δ₃ δ₄ := by
  have hσ : 0 < z ⬝ᵥ z - 1 := sub_pos.mpr hz
  obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, 0 < r ∧ r ^ 2 = z ⬝ᵥ z - 1 :=
    ⟨Real.sqrt (z ⬝ᵥ z - 1), Real.sqrt_pos.mpr hσ, Real.sq_sqrt hσ.le⟩
  obtain ⟨u, hu⟩ : ∃ u : ℝ, r * u = 1 := ⟨r⁻¹, mul_inv_cancel₀ hr0.ne'⟩
  have d : ∀ a : Fin 3 → ℝ, r * (z ⬝ᵥ a * u) = z ⬝ᵥ a := fun a => by
    linear_combination (z ⬝ᵥ a) * hu
  have hne : ∀ δ A : ℝ, (z ⬝ᵥ z - 1) * δ ^ 2 = A → 0 < A → δ ≠ 0 := by
    intro δ A h hA h0
    have hA0 : A = 0 := by
      rw [← h, h0]
      ring
    exact hA.ne' hA0
  have n₁ := hne δ₁ _ q₁ p₁
  have n₂ := hne δ₂ _ q₂ p₂
  have n₃ := hne δ₃ _ q₃ p₃
  have n₄ := hne δ₄ _ q₄ p₄
  simp only [linkExcess, linkForm] at q₁ q₂ q₃ q₄ q₁₃ q₁₄ q₂₃ q₂₄
  exact ⟨r, z ⬝ᵥ a₁ * u, z ⬝ᵥ a₂ * u, z ⬝ᵥ a₃ * u, z ⬝ᵥ a₄ * u,
    { r_pos := hr0
      r_sq := hr
      dot₁ := d a₁
      dot₂ := d a₂
      dot₃ := d a₃
      dot₄ := d a₄
      norm₁ := norm_of_link hσ.ne' hr (d a₁) q₁
      norm₂ := norm_of_link hσ.ne' hr (d a₂) q₂
      norm₃ := norm_of_link hσ.ne' hr (d a₃) q₃
      norm₄ := norm_of_link hσ.ne' hr (d a₄) q₄
      re₁₃ := re_of_link hσ.ne' hr (d a₁) (d a₃) q₁₃
      re₁₄ := re_of_link hσ.ne' hr (d a₁) (d a₄) q₁₄
      re₂₃ := re_of_link hσ.ne' hr (d a₂) (d a₃) q₂₃
      re₂₄ := re_of_link hσ.ne' hr (d a₂) (d a₄) q₂₄
      ne₁ := n₁
      ne₂ := n₂
      ne₃ := n₃
      ne₄ := n₄ }⟩

/-- **THE PHASE FORM OF A HUB (CF7, section 1.3).**  The atom `z` has `|z| > 1`, and it makes
the five triples `z + {a₁, a₂}`, `z + {a₁, a₃}`, `z + {a₁, a₄}`, `z + {a₂, a₃}` and
`z + {a₂, a₄}` tight.  Then `z` has phase data on the four vectors, and the pair `12` obeys the
product law too.  The triangle law on `a₁, a₂, a₃` and on `a₁, a₂, a₄` gives the signs of the
link forms (`Gtz.LinkConfig.hub_sign`).  Real-only. -/
theorem exists_isPhase_of_hub {z a₁ a₂ a₃ a₄ : Fin 3 → ℝ} (hz : 1 < z ⬝ᵥ z)
    (h₁₂ : IsTightGap (lightTripleGap z a₁ a₂)) (h₁₃ : IsTightGap (lightTripleGap z a₁ a₃))
    (h₁₄ : IsTightGap (lightTripleGap z a₁ a₄)) (h₂₃ : IsTightGap (lightTripleGap z a₂ a₃))
    (h₂₄ : IsTightGap (lightTripleGap z a₂ a₄)) :
    ∃ r v₁ v₂ v₃ v₄ δ₁ δ₂ δ₃ δ₄ : ℝ, IsPhase z a₁ a₂ a₃ a₄ r v₁ v₂ v₃ v₄ δ₁ δ₂ δ₃ δ₄ ∧
      v₁ * v₂ - δ₁ * δ₂ = a₁ ⬝ᵥ a₂ := by
  have hσ : 0 < z ⬝ᵥ z - 1 := sub_pos.mpr hz
  obtain ⟨ha₁, ha₂, r₁₂⟩ := link_reading hz h₁₂
  obtain ⟨-, ha₃, r₁₃⟩ := link_reading hz h₁₃
  obtain ⟨-, ha₄, r₁₄⟩ := link_reading hz h₁₄
  obtain ⟨-, -, r₂₃⟩ := link_reading hz h₂₃
  obtain ⟨-, -, r₂₄⟩ := link_reading hz h₂₄
  have t₃ := link_triangle hz h₁₂ h₁₃ h₂₃
  have t₄ := link_triangle hz h₁₂ h₁₄ h₂₄
  obtain ⟨n₁₂, n₁₃, -⟩ := ne_zero_of_mul_neg t₃
  obtain ⟨-, n₁₄, -⟩ := ne_zero_of_mul_neg t₄
  obtain ⟨p₁, p₂⟩ := excess_pos_of_ne ha₁ ha₂ r₁₂ n₁₂
  obtain ⟨-, p₃⟩ := excess_pos_of_ne ha₁ ha₃ r₁₃ n₁₃
  obtain ⟨-, p₄⟩ := excess_pos_of_ne ha₁ ha₄ r₁₄ n₁₄
  have s₂₃ := hub_sign p₁ r₁₂ r₁₃ r₂₃ t₃
  have s₂₄ := hub_sign p₁ r₁₂ r₁₄ r₂₄ t₄
  obtain ⟨δ₁, δ₂, δ₃, δ₄, q₁, q₂, q₃, q₄, q₁₂, q₁₃, q₁₄, q₂₃, q₂₄⟩ :=
    exists_delta hσ p₁ r₁₂ r₁₃ r₁₄ s₂₃ s₂₄
  obtain ⟨r, v₁, v₂, v₃, v₄, hP⟩ :=
    isPhase_of_delta hz p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ q₁₃ q₁₄ q₂₃ q₂₄
  refine ⟨r, v₁, v₂, v₃, v₄, δ₁, δ₂, δ₃, δ₄, hP, ?_⟩
  simp only [linkForm] at q₁₂
  exact re_of_link hσ.ne' hP.r_sq hP.dot₁ hP.dot₂ q₁₂

/-- **THE PHASE FORM OF AN EVEN CYCLE (CF7, section 1.8).**  The atom `z` has `|z| > 1`, and
it makes the four triples `z + {a₁, a₃}`, `z + {a₁, a₄}`, `z + {a₂, a₃}` and `z + {a₂, a₄}`
tight.  The product of the four link forms is positive.  Then `z` has phase data on the four
vectors. -/
theorem exists_isPhase_of_evenCycle {z a₁ a₂ a₃ a₄ : Fin 3 → ℝ} (hz : 1 < z ⬝ᵥ z)
    (h₁₃ : IsTightGap (lightTripleGap z a₁ a₃)) (h₁₄ : IsTightGap (lightTripleGap z a₁ a₄))
    (h₂₃ : IsTightGap (lightTripleGap z a₂ a₃)) (h₂₄ : IsTightGap (lightTripleGap z a₂ a₄))
    (hpar : 0 < linkForm z a₁ a₃ * linkForm z a₂ a₃ * linkForm z a₂ a₄ * linkForm z a₁ a₄) :
    ∃ r v₁ v₂ v₃ v₄ δ₁ δ₂ δ₃ δ₄ : ℝ, IsPhase z a₁ a₂ a₃ a₄ r v₁ v₂ v₃ v₄ δ₁ δ₂ δ₃ δ₄ := by
  have hσ : 0 < z ⬝ᵥ z - 1 := sub_pos.mpr hz
  obtain ⟨ha₁, ha₃, r₁₃⟩ := link_reading hz h₁₃
  obtain ⟨-, ha₄, r₁₄⟩ := link_reading hz h₁₄
  obtain ⟨ha₂, -, r₂₃⟩ := link_reading hz h₂₃
  obtain ⟨-, -, r₂₄⟩ := link_reading hz h₂₄
  have hne₄ := hpar.ne'
  have hne₃ := left_ne_zero_of_mul hne₄
  have n₂₄ := right_ne_zero_of_mul hne₃
  have n₁₃ := left_ne_zero_of_mul (left_ne_zero_of_mul hne₃)
  obtain ⟨p₁, p₃⟩ := excess_pos_of_ne ha₁ ha₃ r₁₃ n₁₃
  obtain ⟨p₂, p₄⟩ := excess_pos_of_ne ha₂ ha₄ r₂₄ n₂₄
  obtain ⟨δ₁, δ₂, δ₃, δ₄, q₁, q₂, q₃, q₄, q₁₃, q₁₄, q₂₃, q₂₄⟩ :=
    exists_delta_of_cycle hσ p₁ r₁₃ r₁₄ r₂₃ r₂₄ hpar
  obtain ⟨r, v₁, v₂, v₃, v₄, hP⟩ :=
    isPhase_of_delta hz p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ q₁₃ q₁₄ q₂₃ q₂₄
  exact ⟨r, v₁, v₂, v₃, v₄, δ₁, δ₂, δ₃, δ₄, hP⟩

/-! ## Step 3: the triple `a₂, a₃, a₄` -/

/-- **The root with the sign plus makes a tight triple.**  The atom `z` has phase data, and
`a₃ ⬝ a₄ = v₃ v₄ + δ₃ δ₄`.  Then the triple `z, a₃, a₄` is tight, and its link form is
`r² δ₃ δ₄` (`Gtz.LinkConfig.isTightGap_iff_link`). -/
theorem IsPhase.isTightGap_of_root {z a₁ a₂ a₃ a₄ : Fin 3 → ℝ}
    {r v₁ v₂ v₃ v₄ δ₁ δ₂ δ₃ δ₄ : ℝ}
    (hP : IsPhase z a₁ a₂ a₃ a₄ r v₁ v₂ v₃ v₄ δ₁ δ₂ δ₃ δ₄) (hz : 1 < z ⬝ᵥ z)
    (hroot : a₃ ⬝ᵥ a₄ = v₃ * v₄ + δ₃ * δ₄) :
    IsTightGap (lightTripleGap z a₃ a₄) ∧ linkForm z a₃ a₄ = r ^ 2 * (δ₃ * δ₄) := by
  have hL : linkForm z a₃ a₄ = r ^ 2 * (δ₃ * δ₄) := by
    rw [linkForm_of_scaled hP.r_sq hP.dot₃ hP.dot₄, hroot]
    ring
  have hE₃ := linkExcess_of_scaled hP.r_sq hP.dot₃ hP.norm₃
  have hE₄ := linkExcess_of_scaled hP.r_sq hP.dot₄ hP.norm₄
  refine ⟨(isTightGap_iff_link hz).mpr ⟨?_, ?_, ?_⟩, hL⟩
  · rw [hE₃]
    positivity
  · rw [hE₄]
    positivity
  · rw [hE₃, hE₄, hL]
    ring

/-- **STEP 3 (CF7, section 1.4).**  The atom `z` has phase data, the triple `a₂, a₃, a₄` is
tight, and `a₃ ⬝ a₄` is not `v₃ v₄ + δ₃ δ₄`.  Then
`m₂ g₃₄ - g₂₃ g₂₄ = -Im (ζ₂ ζ₃) Im (ζ₂ ζ₄)`, and this product of imaginary parts is not zero.
Here `m₂ = |a₂|² - 1`, `g_hk = a_h ⬝ a_k` and `Im (ζ₂ ζ_k) = v₂ δ_k + δ₂ v_k`. -/
theorem IsPhase.cross_eq {z a₁ a₂ a₃ a₄ : Fin 3 → ℝ} {r v₁ v₂ v₃ v₄ δ₁ δ₂ δ₃ δ₄ : ℝ}
    (hP : IsPhase z a₁ a₂ a₃ a₄ r v₁ v₂ v₃ v₄ δ₁ δ₂ δ₃ δ₄)
    (hroot : a₃ ⬝ᵥ a₄ ≠ v₃ * v₄ + δ₃ * δ₄)
    (h₂₃₄ : IsTightGap (lightTripleGap a₂ a₃ a₄)) :
    (a₂ ⬝ᵥ a₂ - 1) * (a₃ ⬝ᵥ a₄) - a₂ ⬝ᵥ a₃ * (a₂ ⬝ᵥ a₄)
        = -((v₂ * δ₃ + δ₂ * v₃) * (v₂ * δ₄ + δ₂ * v₄)) ∧
      (v₂ * δ₃ + δ₂ * v₃) * (v₂ * δ₄ + δ₂ * v₄) ≠ 0 := by
  obtain ⟨-, hdet⟩ := gram_of_isTightGap h₂₃₄
  have hfac := cross_factor hP.norm₂.symm hP.norm₃.symm hP.norm₄.symm hP.re₂₃.symm
    hP.re₂₄.symm hdet
  have hm₂ : 0 < a₂ ⬝ᵥ a₂ - 1 := by
    rw [← hP.norm₂]
    have hδ := lt_of_le_of_ne (sq_nonneg δ₂) (Ne.symm (pow_ne_zero 2 hP.ne₂))
    linarith [sq_nonneg v₂]
  have hplus : (a₂ ⬝ᵥ a₂ - 1) * (a₃ ⬝ᵥ a₄) - a₂ ⬝ᵥ a₃ * (a₂ ⬝ᵥ a₄)
      ≠ (v₂ * δ₃ + δ₂ * v₃) * (v₂ * δ₄ + δ₂ * v₄) := by
    intro heq
    apply hroot
    have hg : (a₂ ⬝ᵥ a₂ - 1) * (a₃ ⬝ᵥ a₄ - (v₃ * v₄ + δ₃ * δ₄)) = 0 := by
      linear_combination heq - (a₂ ⬝ᵥ a₄) * hP.re₂₃ - (v₂ * v₃ - δ₂ * δ₃) * hP.re₂₄
        + (v₃ * v₄ + δ₃ * δ₄) * hP.norm₂
    have hg' := (mul_eq_zero.mp hg).resolve_left hm₂.ne'
    linarith
  have hminus : (a₂ ⬝ᵥ a₂ - 1) * (a₃ ⬝ᵥ a₄) - a₂ ⬝ᵥ a₃ * (a₂ ⬝ᵥ a₄)
      = -((v₂ * δ₃ + δ₂ * v₃) * (v₂ * δ₄ + δ₂ * v₄)) := by
    rcases mul_eq_zero.mp hfac with h | h
    · exact absurd (sub_eq_zero.mp h) hplus
    · linarith
  refine ⟨hminus, fun h0 => hplus ?_⟩
  rw [hminus, h0, neg_zero]

/-! ## The vector steps -/

/-- A null combination of two vectors of a frame has zero coefficients.  The triple product
`a ⬝ (b × c)` is not zero, and `x b + y c = 0`.  Then `x = 0` and `y = 0`. -/
theorem coeff_eq_zero_of_triple {a b c : Fin 3 → ℝ} (hτ : a ⬝ᵥ (b ⨯₃ c) ≠ 0) {x y : ℝ}
    (h : x • b + y • c = 0) : x = 0 ∧ y = 0 := by
  have hx : x * (a ⬝ᵥ (b ⨯₃ c)) = 0 := by
    have e : (x • b + y • c) ⬝ᵥ (c ⨯₃ a) = x * (b ⬝ᵥ (c ⨯₃ a)) := by
      rw [add_dotProduct, smul_dotProduct, smul_dotProduct, dot_self_cross, smul_zero,
        add_zero, smul_eq_mul]
    rw [h, zero_dotProduct] at e
    rw [triple_product_permutation a b c]
    exact e.symm
  have hy : y * (a ⬝ᵥ (b ⨯₃ c)) = 0 := by
    have e : (x • b + y • c) ⬝ᵥ (a ⨯₃ b) = y * (c ⬝ᵥ (a ⨯₃ b)) := by
      rw [add_dotProduct, smul_dotProduct, smul_dotProduct, dot_cross_self, smul_zero,
        zero_add, smul_eq_mul]
    rw [h, zero_dotProduct] at e
    rw [triple_product_permutation a b c, triple_product_permutation b c a]
    exact e.symm
  exact ⟨(mul_eq_zero.mp hx).resolve_right hτ, (mul_eq_zero.mp hy).resolve_right hτ⟩

/-- **CASE (I) IS NOT POSSIBLE (CF7, step 5).**  The atom `z` has phase data with
`δ₃ v₄ = δ₄ v₃`.  The triples `z, a₁, a₂` and `a₂, a₃, a₄` are tight.  The vector
`δ₄ a₃ - δ₃ a₄` is orthogonal to `z`, `a₁` and `a₂`, and these three vectors are a basis.  Then
`δ₄ a₃ = δ₃ a₄`, against the basis `a₂, a₃, a₄`. -/
theorem false_of_real_ratio {z a₁ a₂ a₃ a₄ : Fin 3 → ℝ} {r v₁ v₂ v₃ v₄ δ₁ δ₂ δ₃ δ₄ : ℝ}
    (hP : IsPhase z a₁ a₂ a₃ a₄ r v₁ v₂ v₃ v₄ δ₁ δ₂ δ₃ δ₄)
    (hbase : IsTightGap (lightTripleGap z a₁ a₂))
    (h₂₃₄ : IsTightGap (lightTripleGap a₂ a₃ a₄)) (hI : δ₃ * v₄ = δ₄ * v₃) : False := by
  have he : δ₄ • a₃ + (-δ₃) • a₄ = 0 := by
    refine eq_zero_of_orthogonal_tight hbase ?_ ?_ ?_
    · simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]
      rw [dotProduct_comm a₃ z, dotProduct_comm a₄ z]
      linear_combination (-r) * hI - δ₄ * hP.dot₃ + δ₃ * hP.dot₄
    · simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]
      rw [dotProduct_comm a₃ a₁, dotProduct_comm a₄ a₁]
      linear_combination (-v₁) * hI - δ₄ * hP.re₁₃ + δ₃ * hP.re₁₄
    · simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]
      rw [dotProduct_comm a₃ a₂, dotProduct_comm a₄ a₂]
      linear_combination (-v₂) * hI - δ₄ * hP.re₂₃ + δ₃ * hP.re₂₄
  exact hP.ne₃ (neg_eq_zero.mp
    (coeff_eq_zero_of_triple (triple_ne_zero_of_heavy h₂₃₄.1) he).2)

/-- **CASE (II.a): PROPORTIONAL PHASES GIVE EQUAL ATOMS (CF7, step 5).**  The scaled dot
products of `z'` with `a₂, a₃, a₄` are `c` times the scaled dot products of `z`, with `c² = 1`.
The triple `a₂, a₃, a₄` is tight, so the three vectors are a basis.  Then `r z' = c r' z`.  The
norms give `r = r'`, and `z' = z` or `z' = -z`. -/
theorem eq_or_eq_neg_of_proportional {z z' a₂ a₃ a₄ : Fin 3 → ℝ}
    {r r' c v₂ v₃ v₄ v₂' v₃' v₄' : ℝ} (hr : 0 < r) (hr2 : r ^ 2 = z ⬝ᵥ z - 1) (hr' : 0 < r')
    (hr2' : r' ^ 2 = z' ⬝ᵥ z' - 1) (e₂ : r * v₂ = z ⬝ᵥ a₂) (e₃ : r * v₃ = z ⬝ᵥ a₃)
    (e₄ : r * v₄ = z ⬝ᵥ a₄) (e₂' : r' * v₂' = z' ⬝ᵥ a₂) (e₃' : r' * v₃' = z' ⬝ᵥ a₃)
    (e₄' : r' * v₄' = z' ⬝ᵥ a₄) (hc : c ^ 2 = 1) (p₂ : v₂' = c * v₂) (p₃ : v₃' = c * v₃)
    (p₄ : v₄' = c * v₄) (h₂₃₄ : IsTightGap (lightTripleGap a₂ a₃ a₄)) :
    z' = z ∨ z' = -z := by
  have hd : r • z' - (c * r') • z = 0 := by
    refine eq_zero_of_orthogonal_tight h₂₃₄ ?_ ?_ ?_
    · simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul]
      linear_combination (-r) * e₂' + c * r' * e₂ + r * r' * p₂
    · simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul]
      linear_combination (-r) * e₃' + c * r' * e₃ + r * r' * p₃
    · simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul]
      linear_combination (-r) * e₄' + c * r' * e₄ + r * r' * p₄
  have heq : r • z' = (c * r') • z := sub_eq_zero.mp hd
  have hsq : (r • z') ⬝ᵥ (r • z') = ((c * r') • z) ⬝ᵥ ((c * r') • z) := by rw [heq]
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul] at hsq
  have hrr : r = r' := by
    have h : (r - r') * (r + r') = 0 := by
      linear_combination hsq + r ^ 2 * hr2' + r' ^ 2 * (r ^ 2 + 1) * hc
        - c ^ 2 * r' ^ 2 * hr2
    rcases mul_eq_zero.mp h with h | h
    · linarith
    · linarith
  rw [← hrr] at heq
  have hz' : z' = c • z := by
    have h : r • (z' - c • z) = 0 := by
      rw [smul_sub, smul_smul, mul_comm r c, heq, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_left hr.ne')
  have hcc : (c - 1) * (c + 1) = 0 := by linear_combination hc
  rcases mul_eq_zero.mp hcc with h | h
  · left
    rw [hz', sub_eq_zero.mp h, one_smul]
  · right
    rw [hz', eq_neg_of_add_eq_zero_left h, neg_smul, one_smul]

/-- The link form of a vector with itself from the phase data: `r² (1 + δ²)`. -/
theorem linkForm_self_of_phase {z x : Fin 3 → ℝ} {r v δ : ℝ} (hr : r ^ 2 = z ⬝ᵥ z - 1)
    (hx : r * v = z ⬝ᵥ x) (hn : v ^ 2 + δ ^ 2 = x ⬝ᵥ x - 1) :
    linkForm z x x = r ^ 2 * (1 + δ ^ 2) := by
  rw [linkForm_of_scaled hr hx hx]
  linear_combination (-(r ^ 2)) * hn

/-- The link form of two vectors from the product law of the phase data: `-r² δ_x δ_y`. -/
theorem linkForm_of_phase {z x y : Fin 3 → ℝ} {r vx vy δx δy : ℝ} (hr : r ^ 2 = z ⬝ᵥ z - 1)
    (hx : r * vx = z ⬝ᵥ x) (hy : r * vy = z ⬝ᵥ y) (hre : vx * vy - δx * δy = x ⬝ᵥ y) :
    linkForm z x y = -(r ^ 2 * (δx * δy)) := by
  rw [linkForm_of_scaled hr hx hy]
  linear_combination (-(r ^ 2)) * hre

/-- **The form of a balanced phase is positive.**  The numbers `δ₁, δ₂` have
`4 δ₁² δ₂² = 1`, and `x` is not zero.  Then the form
`Σ (1 + δ_h²) x_h² - 2 Σ δ_h δ_k x_h x_k` of three variables is positive.  The form is
`Σ (1 + 2 δ_h²) x_h² - (Σ δ_h x_h)²`.  With `φ_h = δ_h² / (1 + 2 δ_h²)`, the hypothesis is
`φ₁ + φ₂ = 1/2`, and `φ₃ < 1/2`.  The Cauchy-Schwarz bound
(`Gtz.LinkConfig.sq_sum_le_of_cauchy`) gives `(Σ δ_h x_h)² ≤ (φ₁ + φ₂ + φ₃) Σ (1 + 2 δ_h²) x_h²`. -/
theorem form_pos_of_balanced {δ₁ δ₂ δ₃ x₁ x₂ x₃ : ℝ} (hκ : 4 * δ₁ ^ 2 * δ₂ ^ 2 = 1)
    (hx : 0 < x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2) :
    0 < x₁ ^ 2 * (1 + δ₁ ^ 2) + x₂ ^ 2 * (1 + δ₂ ^ 2) + x₃ ^ 2 * (1 + δ₃ ^ 2)
      - 2 * x₁ * x₂ * (δ₁ * δ₂) - 2 * x₁ * x₃ * (δ₁ * δ₃) - 2 * x₂ * x₃ * (δ₂ * δ₃) := by
  have hD₁ : 0 < 1 + 2 * δ₁ ^ 2 := by positivity
  have hD₂ : 0 < 1 + 2 * δ₂ ^ 2 := by positivity
  have hD₃ : 0 < 1 + 2 * δ₃ ^ 2 := by positivity
  obtain ⟨φ₁, hφ₁, hφD₁⟩ : ∃ φ : ℝ, 0 ≤ φ ∧ φ * (1 + 2 * δ₁ ^ 2) = δ₁ ^ 2 :=
    ⟨δ₁ ^ 2 / (1 + 2 * δ₁ ^ 2), div_nonneg (sq_nonneg δ₁) hD₁.le, div_mul_cancel₀ _ hD₁.ne'⟩
  obtain ⟨φ₂, hφ₂, hφD₂⟩ : ∃ φ : ℝ, 0 ≤ φ ∧ φ * (1 + 2 * δ₂ ^ 2) = δ₂ ^ 2 :=
    ⟨δ₂ ^ 2 / (1 + 2 * δ₂ ^ 2), div_nonneg (sq_nonneg δ₂) hD₂.le, div_mul_cancel₀ _ hD₂.ne'⟩
  obtain ⟨φ₃, hφ₃, hφD₃⟩ : ∃ φ : ℝ, 0 ≤ φ ∧ φ * (1 + 2 * δ₃ ^ 2) = δ₃ ^ 2 :=
    ⟨δ₃ ^ 2 / (1 + 2 * δ₃ ^ 2), div_nonneg (sq_nonneg δ₃) hD₃.le, div_mul_cancel₀ _ hD₃.ne'⟩
  have hφ₁₂ : φ₁ + φ₂ = 1 / 2 := by
    have h : (1 + 2 * δ₁ ^ 2) * (1 + 2 * δ₂ ^ 2) * (φ₁ + φ₂ - 1 / 2) = 0 := by
      linear_combination (1 + 2 * δ₂ ^ 2) * hφD₁ + (1 + 2 * δ₁ ^ 2) * hφD₂
        + (1 / 2 : ℝ) * hκ
    have h' := (mul_eq_zero.mp h).resolve_left (mul_pos hD₁ hD₂).ne'
    linarith only [h']
  have hφ₃lt : φ₃ < 1 / 2 := by
    by_contra hge
    have hmul := mul_le_mul_of_nonneg_right (not_lt.mp hge) hD₃.le
    rw [hφD₃] at hmul
    linarith only [hmul]
  have hcs := sq_sum_le_of_cauchy (A := 1) zero_le_one hφ₁ hφ₂ hφ₃
    (mul_nonneg (sq_nonneg x₁) hD₁.le) (mul_nonneg (sq_nonneg x₂) hD₂.le)
    (mul_nonneg (sq_nonneg x₃) hD₃.le) (ξ₁ := x₁ * δ₁) (ξ₂ := x₂ * δ₂) (ξ₃ := x₃ * δ₃)
    (by linear_combination (-(x₁ ^ 2)) * hφD₁) (by linear_combination (-(x₂ ^ 2)) * hφD₂)
    (by linear_combination (-(x₃ ^ 2)) * hφD₃)
  obtain ⟨S, hSdef⟩ : ∃ S : ℝ, S = x₁ ^ 2 * (1 + 2 * δ₁ ^ 2) + x₂ ^ 2 * (1 + 2 * δ₂ ^ 2)
      + x₃ ^ 2 * (1 + 2 * δ₃ ^ 2) := ⟨_, rfl⟩
  rw [hφ₁₂, ← hSdef] at hcs
  have hS : 0 < S := by
    have e : S = x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2
        + 2 * ((x₁ * δ₁) ^ 2 + (x₂ * δ₂) ^ 2 + (x₃ * δ₃) ^ 2) := by
      rw [hSdef]
      ring
    linarith only [e, hx, sq_nonneg (x₁ * δ₁), sq_nonneg (x₂ * δ₂), sq_nonneg (x₃ * δ₃)]
  have hm := mul_pos (sub_pos.mpr hφ₃lt) hS
  have hQ : 0 < S - (x₁ * δ₁ + x₂ * δ₂ + x₃ * δ₃) ^ 2 := by linarith only [hcs, hm]
  have e : x₁ ^ 2 * (1 + δ₁ ^ 2) + x₂ ^ 2 * (1 + δ₂ ^ 2) + x₃ ^ 2 * (1 + δ₃ ^ 2)
      - 2 * x₁ * x₂ * (δ₁ * δ₂) - 2 * x₁ * x₃ * (δ₁ * δ₃) - 2 * x₂ * x₃ * (δ₂ * δ₃)
      = S - (x₁ * δ₁ + x₂ * δ₂ + x₃ * δ₃) ^ 2 := by
    rw [hSdef]
    ring
  rw [e]
  exact hQ

/-- **A balanced phase is not possible.**  The atom `z` has `|z| > 1` and phase data, with the
product law of the pair `12` too, and `4 δ₁² δ₂² = 1`.  Then the link form of `z` is positive
on each nontrivial combination of `a₁, a₂, a₃` (`Gtz.TwoHub.form_pos_of_balanced`), against
`Gtz.LinkConfig.exists_comb_linkForm_nonpos`.  Real-only. -/
theorem false_of_balanced_phase {z a₁ a₂ a₃ a₄ : Fin 3 → ℝ} {r v₁ v₂ v₃ v₄ δ₁ δ₂ δ₃ δ₄ : ℝ}
    (hz : 1 < z ⬝ᵥ z) (hP : IsPhase z a₁ a₂ a₃ a₄ r v₁ v₂ v₃ v₄ δ₁ δ₂ δ₃ δ₄)
    (h₁₂ : v₁ * v₂ - δ₁ * δ₂ = a₁ ⬝ᵥ a₂) (hκ : 4 * δ₁ ^ 2 * δ₂ ^ 2 = 1) : False := by
  have hr2 : 0 < r ^ 2 := pow_pos hP.r_pos 2
  have L₁₁ := linkForm_self_of_phase hP.r_sq hP.dot₁ hP.norm₁
  have L₂₂ := linkForm_self_of_phase hP.r_sq hP.dot₂ hP.norm₂
  have L₃₃ := linkForm_self_of_phase hP.r_sq hP.dot₃ hP.norm₃
  have L₁₂ := linkForm_of_phase hP.r_sq hP.dot₁ hP.dot₂ h₁₂
  have L₁₃ := linkForm_of_phase hP.r_sq hP.dot₁ hP.dot₃ hP.re₁₃
  have L₂₃ := linkForm_of_phase hP.r_sq hP.dot₂ hP.dot₃ hP.re₂₃
  obtain ⟨x₁, x₂, x₃, hx, hneg⟩ := exists_comb_linkForm_nonpos hz a₁ a₂ a₃
  rw [linkForm_comb_self, L₁₁, L₂₂, L₃₃, L₁₂, L₁₃, L₂₃] at hneg
  have hpos := mul_pos hr2 (form_pos_of_balanced (δ₃ := δ₃) hκ (sum_sq_pos hx))
  linarith only [hneg, hpos]

/-- **CASE (II.b): NO TWISTED FUNCTIONAL (CF7, step 5).**  The atom `z` has `|z| > 1` and
phase data, with the product law of the pair `12` too.  The triple `a₂, a₃, a₄` is tight.  A
vector `d` has the dot products `-t δ₁, -t δ₂, t δ₃, t δ₄` with the four vectors, and `t ≠ 0`.
This is not possible.

The proof.  Let `ν` be a nontrivial null combination of the four vectors
(`Gtz.LinkConfig.exists_dep4`).  The vector `d` gives `ν₃ δ₃ + ν₄ δ₄ = ν₁ δ₁ + ν₂ δ₂`.  The link
forms of `a₁` and of `a₂` with the null combination then give `ν₁ = 2 δ₁ δ₂ ν₂` and
`ν₂ = 2 δ₁ δ₂ ν₁`.  If `ν₁ = 0`, then `ν₃ a₃ + ν₄ a₄ = 0`, against the basis `a₂, a₃, a₄`.  If
not, `4 δ₁² δ₂² = 1`, against `Gtz.TwoHub.false_of_balanced_phase`.  Real-only. -/
theorem false_of_twisted_functional {z a₁ a₂ a₃ a₄ d : Fin 3 → ℝ}
    {r v₁ v₂ v₃ v₄ δ₁ δ₂ δ₃ δ₄ t : ℝ} (hz : 1 < z ⬝ᵥ z)
    (hP : IsPhase z a₁ a₂ a₃ a₄ r v₁ v₂ v₃ v₄ δ₁ δ₂ δ₃ δ₄)
    (h₁₂ : v₁ * v₂ - δ₁ * δ₂ = a₁ ⬝ᵥ a₂) (h₂₃₄ : IsTightGap (lightTripleGap a₂ a₃ a₄))
    (ht : t ≠ 0) (d₁ : d ⬝ᵥ a₁ = -(t * δ₁)) (d₂ : d ⬝ᵥ a₂ = -(t * δ₂))
    (d₃ : d ⬝ᵥ a₃ = t * δ₃) (d₄ : d ⬝ᵥ a₄ = t * δ₄) : False := by
  have hr2 : 0 < r ^ 2 := pow_pos hP.r_pos 2
  obtain ⟨ν₁, ν₂, ν₃, ν₄, hν, hdep⟩ := exists_dep4 a₁ a₂ a₃ a₄
  -- the linear relation of the vector `d`
  have hlin : ν₃ * δ₃ + ν₄ * δ₄ = ν₁ * δ₁ + ν₂ * δ₂ := by
    have h0 : d ⬝ᵥ (ν₁ • a₁ + ν₂ • a₂ + ν₃ • a₃ + ν₄ • a₄) = 0 := by
      rw [hdep, dotProduct_zero]
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul] at h0
    rw [d₁, d₂, d₃, d₄] at h0
    have h : t * (ν₃ * δ₃ + ν₄ * δ₄ - (ν₁ * δ₁ + ν₂ * δ₂)) = 0 := by linear_combination h0
    have h' := (mul_eq_zero.mp h).resolve_left ht
    linarith only [h']
  -- the link forms of the four vectors
  have L₁₁ := linkForm_self_of_phase hP.r_sq hP.dot₁ hP.norm₁
  have L₂₂ := linkForm_self_of_phase hP.r_sq hP.dot₂ hP.norm₂
  have L₁₂ := linkForm_of_phase hP.r_sq hP.dot₁ hP.dot₂ h₁₂
  have L₁₃ := linkForm_of_phase hP.r_sq hP.dot₁ hP.dot₃ hP.re₁₃
  have L₁₄ := linkForm_of_phase hP.r_sq hP.dot₁ hP.dot₄ hP.re₁₄
  have L₂₃ := linkForm_of_phase hP.r_sq hP.dot₂ hP.dot₃ hP.re₂₃
  have L₂₄ := linkForm_of_phase hP.r_sq hP.dot₂ hP.dot₄ hP.re₂₄
  -- the two link equations of the null combination
  have E : ∀ w, ν₁ * linkForm z w a₁ + ν₂ * linkForm z w a₂ + ν₃ * linkForm z w a₃
      + ν₄ * linkForm z w a₄ = 0 := fun w => by
    rw [← linkForm_comb4_right, hdep]
    simp [linkForm]
  have E₁ := E a₁
  have E₂ := E a₂
  rw [L₁₁, L₁₂, L₁₃, L₁₄] at E₁
  rw [linkForm_comm z a₂ a₁, L₁₂, L₂₂, L₂₃, L₂₄] at E₂
  have k₁ : ν₁ = 2 * δ₁ * δ₂ * ν₂ := by
    have h : r ^ 2 * (ν₁ - 2 * δ₁ * δ₂ * ν₂) = 0 := by
      linear_combination E₁ + r ^ 2 * δ₁ * hlin
    have h' := (mul_eq_zero.mp h).resolve_left hr2.ne'
    linarith only [h']
  have k₂ : ν₂ = 2 * δ₁ * δ₂ * ν₁ := by
    have h : r ^ 2 * (ν₂ - 2 * δ₁ * δ₂ * ν₁) = 0 := by
      linear_combination E₂ + r ^ 2 * δ₂ * hlin
    have h' := (mul_eq_zero.mp h).resolve_left hr2.ne'
    linarith only [h']
  -- the null combination is not trivial, so `4 δ₁² δ₂² = 1`
  have hκ : 4 * δ₁ ^ 2 * δ₂ ^ 2 = 1 := by
    by_contra hκ
    have hν₁ : ν₁ = 0 := by
      have h : ν₁ * (4 * δ₁ ^ 2 * δ₂ ^ 2 - 1) = 0 := by
        linear_combination (-1 : ℝ) * k₁ - 2 * δ₁ * δ₂ * k₂
      exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hκ)
    have hν₂ : ν₂ = 0 := by rw [k₂, hν₁, mul_zero]
    simp only [hν₁, hν₂, zero_smul, zero_add] at hdep
    obtain ⟨hν₃, hν₄⟩ := coeff_eq_zero_of_triple (triple_ne_zero_of_heavy h₂₃₄.1) hdep
    rcases hν with h | h | h | h
    · exact h hν₁
    · exact h hν₂
    · exact h hν₃
    · exact h hν₄
  exact false_of_balanced_phase hz hP h₁₂ hκ

/-! ## The assembly -/

/-- **TWO ATOMS WITH PHASE DATA ON THE SAME FOUR VECTORS.**  The atoms `z` and `z'` have
`|z| > 1`, `|z'| > 1` and phase data on `a₁, a₂, a₃, a₄`.  The atom `z` has the product law of
the pair `12` too, and the triple `z, a₁, a₂` is tight.  For each of the two atoms, `a₃ ⬝ a₄`
is not `v₃ v₄ + δ₃ δ₄`.  The triple `a₂, a₃, a₄` is tight.  Then `z' = z` or `z' = -z`.

The proof is the sequence of the steps of CF7: `Gtz.TwoHub.IsPhase.cross_eq` (step 3),
`Gtz.TwoHub.rotation_real` (steps 2, 4, 5), `Gtz.TwoHub.false_of_real_ratio` (case (I)),
`Gtz.TwoHub.eq_or_eq_neg_of_proportional` (case (II.a)) and
`Gtz.TwoHub.false_of_twisted_functional` (case (II.b)).  Real-only. -/
theorem eq_or_eq_neg_of_phases {z z' a₁ a₂ a₃ a₄ : Fin 3 → ℝ}
    {r v₁ v₂ v₃ v₄ δ₁ δ₂ δ₃ δ₄ r' v₁' v₂' v₃' v₄' δ₁' δ₂' δ₃' δ₄' : ℝ} (hz : 1 < z ⬝ᵥ z)
    (hP : IsPhase z a₁ a₂ a₃ a₄ r v₁ v₂ v₃ v₄ δ₁ δ₂ δ₃ δ₄)
    (h₁₂ : v₁ * v₂ - δ₁ * δ₂ = a₁ ⬝ᵥ a₂)
    (hP' : IsPhase z' a₁ a₂ a₃ a₄ r' v₁' v₂' v₃' v₄' δ₁' δ₂' δ₃' δ₄')
    (hroot : a₃ ⬝ᵥ a₄ ≠ v₃ * v₄ + δ₃ * δ₄) (hroot' : a₃ ⬝ᵥ a₄ ≠ v₃' * v₄' + δ₃' * δ₄')
    (hbase : IsTightGap (lightTripleGap z a₁ a₂))
    (h₂₃₄ : IsTightGap (lightTripleGap a₂ a₃ a₄)) : z' = z ∨ z' = -z := by
  obtain ⟨hX, hne⟩ := hP.cross_eq hroot h₂₃₄
  obtain ⟨hX', -⟩ := hP'.cross_eq hroot' h₂₃₄
  have hprod : (v₂' * δ₃' + δ₂' * v₃') * (v₂' * δ₄' + δ₂' * v₄')
      = (v₂ * δ₃ + δ₂ * v₃) * (v₂ * δ₄ + δ₂ * v₄) := by linarith
  rcases rotation_real hP.ne₁ hP.ne₂ hP.ne₃ hP.ne₄ (hP'.norm₁.trans hP.norm₁.symm)
      (hP'.norm₂.trans hP.norm₂.symm) (hP'.norm₃.trans hP.norm₃.symm)
      (hP'.norm₄.trans hP.norm₄.symm) (hP'.re₁₃.trans hP.re₁₃.symm)
      (hP'.re₁₄.trans hP.re₁₄.symm) (hP'.re₂₃.trans hP.re₂₃.symm)
      (hP'.re₂₄.trans hP.re₂₄.symm) hprod hne with
    hI | ⟨c, s, hcs, e₁, e₂, e₃, e₄⟩
  · exact (false_of_real_ratio hP hbase h₂₃₄ hI).elim
  · by_cases hs : s = 0
    · subst hs
      refine eq_or_eq_neg_of_proportional (c := c) hP.r_pos hP.r_sq hP'.r_pos hP'.r_sq
        hP.dot₂ hP.dot₃ hP.dot₄ hP'.dot₂ hP'.dot₃ hP'.dot₄ ?_ ?_ ?_ ?_ h₂₃₄
      · linear_combination hcs
      · linear_combination e₂
      · linear_combination e₃
      · linear_combination e₄
    · refine (false_of_twisted_functional (d := r • z' - (c * r') • z) (t := r * r' * s) hz
        hP h₁₂ h₂₃₄ (mul_ne_zero (mul_ne_zero hP.r_pos.ne' hP'.r_pos.ne') hs)
        ?_ ?_ ?_ ?_).elim
      · simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul]
        linear_combination (-r) * hP'.dot₁ + c * r' * hP.dot₁ + r * r' * e₁
      · simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul]
        linear_combination (-r) * hP'.dot₂ + c * r' * hP.dot₂ + r * r' * e₂
      · simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul]
        linear_combination (-r) * hP'.dot₃ + c * r' * hP.dot₃ + r * r' * e₃
      · simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul]
        linear_combination (-r) * hP'.dot₄ + c * r' * hP.dot₄ + r * r' * e₄

end TwoHub

open LinkConfig

/-! ## Theorem M2 and Theorem M2* -/

/-- **THEOREM M2 OF CF7: TWO HUBS ARE EQUAL UP TO THE SIGN.**  The vectors `a₅` and `a₆` have
`|a₅| > 1` and `|a₆| > 1`.  Each of them makes the five triples with the pairs
`12, 13, 14, 23, 24` of `a₁, a₂, a₃, a₄` tight.  The triple `a₂, a₃, a₄` is tight.  Then
`a₆ = a₅` or `a₆ = -a₅`.  There is no other hypothesis.

The proof.  Each hub has phase data (`Gtz.TwoHub.exists_isPhase_of_hub`).  The root with the
sign plus of step 3 makes the triple `a₅, a₃, a₄` (or `a₆, a₃, a₄`) tight
(`Gtz.TwoHub.IsPhase.isTightGap_of_root`).  Then the hub has a `K₄` link, against
`Gtz.LinkConfig.false_of_k4Link`.  `Gtz.TwoHub.eq_or_eq_neg_of_phases` gives the result.
Real-only. -/
theorem eq_or_eq_neg_of_two_hubs {a₁ a₂ a₃ a₄ a₅ a₆ : Fin 3 → ℝ}
    (h₅ : 1 < a₅ ⬝ᵥ a₅) (h₆ : 1 < a₆ ⬝ᵥ a₆)
    (h125 : IsTightGap (lightTripleGap a₅ a₁ a₂)) (h135 : IsTightGap (lightTripleGap a₅ a₁ a₃))
    (h145 : IsTightGap (lightTripleGap a₅ a₁ a₄)) (h235 : IsTightGap (lightTripleGap a₅ a₂ a₃))
    (h245 : IsTightGap (lightTripleGap a₅ a₂ a₄))
    (h126 : IsTightGap (lightTripleGap a₆ a₁ a₂)) (h136 : IsTightGap (lightTripleGap a₆ a₁ a₃))
    (h146 : IsTightGap (lightTripleGap a₆ a₁ a₄)) (h236 : IsTightGap (lightTripleGap a₆ a₂ a₃))
    (h246 : IsTightGap (lightTripleGap a₆ a₂ a₄))
    (h234 : IsTightGap (lightTripleGap a₂ a₃ a₄)) :
    a₆ = a₅ ∨ a₆ = -a₅ := by
  obtain ⟨r, v₁, v₂, v₃, v₄, δ₁, δ₂, δ₃, δ₄, hP, h₁₂⟩ :=
    TwoHub.exists_isPhase_of_hub h₅ h125 h135 h145 h235 h245
  obtain ⟨r', v₁', v₂', v₃', v₄', δ₁', δ₂', δ₃', δ₄', hP', -⟩ :=
    TwoHub.exists_isPhase_of_hub h₆ h126 h136 h146 h236 h246
  exact TwoHub.eq_or_eq_neg_of_phases h₅ hP h₁₂ hP'
    (fun hroot => false_of_k4Link h₅ h125 h135 h145 h235 h245
      (hP.isTightGap_of_root h₅ hroot).1)
    (fun hroot => false_of_k4Link h₆ h126 h136 h146 h236 h246
      (hP'.isTightGap_of_root h₆ hroot).1)
    h125 h234

/-- **STEP 0 OF CF7: A HUB HAS A NORM ABOVE ONE.**  The triples `z, a₁, a₂`, `z, a₁, a₃` and
`z, a₁, a₄` are tight, and the triple `a₂, a₃, a₄` is tight.  Then `|z| > 1`.  A tight triple
gives `|z| ≥ 1`.  If `|z| = 1`, the vector `z` is orthogonal to `a₂, a₃, a₄`
(`Gtz.LinkConfig.dot_eq_zero_of_unit`), and these three vectors are a basis.  Then `z = 0`. -/
theorem TwoHub.one_lt_of_hub {z a₁ a₂ a₃ a₄ : Fin 3 → ℝ}
    (h₁₂ : IsTightGap (lightTripleGap z a₁ a₂)) (h₁₃ : IsTightGap (lightTripleGap z a₁ a₃))
    (h₁₄ : IsTightGap (lightTripleGap z a₁ a₄))
    (h₂₃₄ : IsTightGap (lightTripleGap a₂ a₃ a₄)) : 1 < z ⬝ᵥ z := by
  rcases (one_le_of_isTightGap h₁₂).lt_or_eq with h | h
  · exact h
  · exfalso
    obtain ⟨-, e₂⟩ := dot_eq_zero_of_unit h₁₂ h.symm
    obtain ⟨-, e₃⟩ := dot_eq_zero_of_unit h₁₃ h.symm
    obtain ⟨-, e₄⟩ := dot_eq_zero_of_unit h₁₄ h.symm
    have hz0 := eq_zero_of_orthogonal_tight h₂₃₄ e₂ e₃ e₄
    rw [hz0, dotProduct_zero] at h
    exact one_ne_zero h

/-- **THEOREM M2 WITH NO NORM HYPOTHESIS.**  The eleven triples of Theorem M2 are tight.  Then
`a₆ = a₅` or `a₆ = -a₅`.  The two norm hypotheses of `Gtz.eq_or_eq_neg_of_two_hubs` come from
the tight triples (`Gtz.TwoHub.one_lt_of_hub`).  Real-only. -/
theorem eq_or_eq_neg_of_two_hubs_of_tight {a₁ a₂ a₃ a₄ a₅ a₆ : Fin 3 → ℝ}
    (h125 : IsTightGap (lightTripleGap a₅ a₁ a₂)) (h135 : IsTightGap (lightTripleGap a₅ a₁ a₃))
    (h145 : IsTightGap (lightTripleGap a₅ a₁ a₄)) (h235 : IsTightGap (lightTripleGap a₅ a₂ a₃))
    (h245 : IsTightGap (lightTripleGap a₅ a₂ a₄))
    (h126 : IsTightGap (lightTripleGap a₆ a₁ a₂)) (h136 : IsTightGap (lightTripleGap a₆ a₁ a₃))
    (h146 : IsTightGap (lightTripleGap a₆ a₁ a₄)) (h236 : IsTightGap (lightTripleGap a₆ a₂ a₃))
    (h246 : IsTightGap (lightTripleGap a₆ a₂ a₄))
    (h234 : IsTightGap (lightTripleGap a₂ a₃ a₄)) :
    a₆ = a₅ ∨ a₆ = -a₅ :=
  eq_or_eq_neg_of_two_hubs (TwoHub.one_lt_of_hub h125 h135 h145 h234)
    (TwoHub.one_lt_of_hub h126 h136 h146 h234) h125 h135 h145 h235 h245 h126 h136 h146 h236
    h246 h234

/-- **THEOREM M2* OF CF7: A HUB AND AN EVEN CYCLE.**  The vector `x` is a hub on
`a₁, a₂, a₃, a₄`: `|x| > 1`, and the five triples with the pairs `12, 13, 14, 23, 24` are
tight.  The vector `y` has `|y| > 1`, and it makes the four triples with the pairs
`13, 14, 23, 24` tight.  The product of the four link forms of `y` on these pairs is positive.
The triple `a₂, a₃, a₄` is tight.  Then `y = x` or `y = -x`.

The proof is the proof of Theorem M2 with two changes.  The phase data of `y` come from
`Gtz.TwoHub.exists_isPhase_of_evenCycle`.  The root with the sign plus at `y` makes the triple
`y, a₃, a₄` tight with the link form `r² δ₃ δ₄`.  Then the product of the three link forms of
the triangle `a₁, a₃, a₄` is a square, against the triangle law
(`Gtz.LinkConfig.link_triangle`).  Real-only. -/
theorem eq_or_eq_neg_of_hub_of_evenCycle {a₁ a₂ a₃ a₄ x y : Fin 3 → ℝ}
    (hx : 1 < x ⬝ᵥ x) (hy : 1 < y ⬝ᵥ y)
    (h12x : IsTightGap (lightTripleGap x a₁ a₂)) (h13x : IsTightGap (lightTripleGap x a₁ a₃))
    (h14x : IsTightGap (lightTripleGap x a₁ a₄)) (h23x : IsTightGap (lightTripleGap x a₂ a₃))
    (h24x : IsTightGap (lightTripleGap x a₂ a₄))
    (h13y : IsTightGap (lightTripleGap y a₁ a₃)) (h14y : IsTightGap (lightTripleGap y a₁ a₄))
    (h23y : IsTightGap (lightTripleGap y a₂ a₃)) (h24y : IsTightGap (lightTripleGap y a₂ a₄))
    (hpar : 0 < linkForm y a₁ a₃ * linkForm y a₂ a₃ * linkForm y a₂ a₄ * linkForm y a₁ a₄)
    (h234 : IsTightGap (lightTripleGap a₂ a₃ a₄)) :
    y = x ∨ y = -x := by
  obtain ⟨r, v₁, v₂, v₃, v₄, δ₁, δ₂, δ₃, δ₄, hP, h₁₂⟩ :=
    TwoHub.exists_isPhase_of_hub hx h12x h13x h14x h23x h24x
  obtain ⟨r', v₁', v₂', v₃', v₄', δ₁', δ₂', δ₃', δ₄', hP'⟩ :=
    TwoHub.exists_isPhase_of_evenCycle hy h13y h14y h23y h24y hpar
  refine TwoHub.eq_or_eq_neg_of_phases hx hP h₁₂ hP'
    (fun hroot => false_of_k4Link hx h12x h13x h14x h23x h24x
      (hP.isTightGap_of_root hx hroot).1) ?_ h12x h234
  intro hroot
  obtain ⟨h34y, hL₃₄⟩ := hP'.isTightGap_of_root hy hroot
  have t := link_triangle hy h13y h14y h34y
  have hL₁₃ := TwoHub.linkForm_of_phase hP'.r_sq hP'.dot₁ hP'.dot₃ hP'.re₁₃
  have hL₁₄ := TwoHub.linkForm_of_phase hP'.r_sq hP'.dot₁ hP'.dot₄ hP'.re₁₄
  have hsq : linkForm y a₁ a₃ * linkForm y a₁ a₄ * linkForm y a₃ a₄
      = (r' ^ 3 * δ₁' * δ₃' * δ₄') ^ 2 := by
    rw [hL₁₃, hL₁₄, hL₃₄]
    ring
  linarith [sq_nonneg (r' ^ 3 * δ₁' * δ₃' * δ₄')]

/-! ## The crux forms -/

/-- The pattern of Theorem M2 in a family of triples of `Fin 6`: six distinct labels, the
hubs `x, y`, the shared pair `h, h'` and the two other labels `q, q'`.  The eleven triples are
`x` and `y` with each of the five pairs `h h'`, `h q`, `h q'`, `h' q`, `h' q'`, and the triple
`h' q q'`. -/
def IsTwoHubConfiguration (family : Finset (Finset (Fin 6))) (x y h h' q q' : Fin 6) : Prop :=
  Function.Injective ![x, y, h, h', q, q'] ∧
    {x, h, h'} ∈ family ∧ {x, h, q} ∈ family ∧ {x, h, q'} ∈ family ∧ {x, h', q} ∈ family ∧
    {x, h', q'} ∈ family ∧
    {y, h, h'} ∈ family ∧ {y, h, q} ∈ family ∧ {y, h, q'} ∈ family ∧ {y, h', q} ∈ family ∧
    {y, h', q'} ∈ family ∧
    {h', q, q'} ∈ family

/-- **NO CRUX HAS THE PATTERN OF THEOREM M2 IN ITS ARGMAX FAMILY.**  The eleven argmax triples
are tight for the scaled atoms (`Gtz.SixThreeCrux.isTightGap_cruxScaledAtom`), and each scaled
atom has a square norm above one (`Gtz.SixThreeCrux.one_lt_cruxScaledAtom_dot`).  Theorem M2
(`Gtz.eq_or_eq_neg_of_two_hubs`) makes the scaled atoms of `x` and `y` equal up to the sign.
Then the design atoms of `x` and `y` are parallel, against
`Gtz.SixThreeCrux.hasNoParallelPair`.  Real-only. -/
theorem SixThreeCrux.false_of_twoHub_mem_chartArgmaxFamily (crux : SixThreeCrux)
    {x y h h' q q' : Fin 6}
    (hconfig : IsTwoHubConfiguration (chartArgmaxFamily (chartPointOfDesign crux.design))
      x y h h' q q') : False := by
  obtain ⟨hinj, m₁, m₂, m₃, m₄, m₅, n₁, n₂, n₃, n₄, n₅, mf⟩ := hconfig
  have d : ∀ i j : Fin 6, i ≠ j →
      (![x, y, h, h', q, q'] : Fin 6 → Fin 6) i ≠ ![x, y, h, h', q, q'] j :=
    fun i j hij => hinj.ne hij
  have dxy : x ≠ y := d 0 1 (by decide)
  have dxh : x ≠ h := d 0 2 (by decide)
  have dxh' : x ≠ h' := d 0 3 (by decide)
  have dxq : x ≠ q := d 0 4 (by decide)
  have dxq' : x ≠ q' := d 0 5 (by decide)
  have dyh : y ≠ h := d 1 2 (by decide)
  have dyh' : y ≠ h' := d 1 3 (by decide)
  have dyq : y ≠ q := d 1 4 (by decide)
  have dyq' : y ≠ q' := d 1 5 (by decide)
  have dhh' : h ≠ h' := d 2 3 (by decide)
  have dhq : h ≠ q := d 2 4 (by decide)
  have dhq' : h ≠ q' := d 2 5 (by decide)
  have dh'q : h' ≠ q := d 3 4 (by decide)
  have dh'q' : h' ≠ q' := d 3 5 (by decide)
  have dqq' : q ≠ q' := d 4 5 (by decide)
  have hpar := eq_or_eq_neg_of_two_hubs (crux.one_lt_cruxScaledAtom_dot x)
    (crux.one_lt_cruxScaledAtom_dot y)
    (crux.isTightGap_cruxScaledAtom dxh dxh' dhh' m₁)
    (crux.isTightGap_cruxScaledAtom dxh dxq dhq m₂)
    (crux.isTightGap_cruxScaledAtom dxh dxq' dhq' m₃)
    (crux.isTightGap_cruxScaledAtom dxh' dxq dh'q m₄)
    (crux.isTightGap_cruxScaledAtom dxh' dxq' dh'q' m₅)
    (crux.isTightGap_cruxScaledAtom dyh dyh' dhh' n₁)
    (crux.isTightGap_cruxScaledAtom dyh dyq dhq n₂)
    (crux.isTightGap_cruxScaledAtom dyh dyq' dhq' n₃)
    (crux.isTightGap_cruxScaledAtom dyh' dyq dh'q n₄)
    (crux.isTightGap_cruxScaledAtom dyh' dyq' dh'q' n₅)
    (crux.isTightGap_cruxScaledAtom dh'q dh'q' dqq' mf)
  rcases hpar with hp | hp
  · refine crux.hasNoParallelPair (hasParallelPair_of_scaled crux dxy (r := 1) ?_)
    rw [one_smul]
    exact hp
  · refine crux.hasNoParallelPair (hasParallelPair_of_scaled crux dxy (r := -1) ?_)
    rw [neg_smul, one_smul]
    exact hp

/-- **NO PATTERN OF THEOREM M2 IN THE COMPLEMENT IMAGE (THE PATTERN M1 OF CF7).**  The
complements of the argmax triples of a crux do not contain the pattern of Theorem M2.  This is
`Gtz.SixThreeCrux.false_of_twoHub_mem_chartArgmaxFamily` at the level flip
(`Gtz.SixThreeCrux.false_of_pattern_compl`).  Real-only. -/
theorem SixThreeCrux.false_of_twoHub_compl (crux : SixThreeCrux) {x y h h' q q' : Fin 6}
    (hconfig : IsTwoHubConfiguration
      ((chartArgmaxFamily (chartPointOfDesign crux.design)).image fun T => Tᶜ) x y h h' q q') :
    False :=
  crux.false_of_pattern_compl
    (pattern := fun family => IsTwoHubConfiguration family x y h h' q q')
    (fun other hother => other.false_of_twoHub_mem_chartArgmaxFamily hother) hconfig

open ComplementPattern in
/-- **THE PATTERN M1 OF CF7, THE EXPLICIT FORM.**  Let `x, y, h, h', q, q'` be the six labels.
The eleven triples are `x` and `y` with each of the five pairs `q q'`, `h q`, `h q'`, `h' q`,
`h' q'`, and the triple `x y h`.  They are not all in the argmax family of a crux.  In the
labels of CF7 this is the family `126 134 135 136 145 146 234 235 236 245 246`, with
`x, y, h, h', q, q' = 1, 2, 6, 5, 3, 4`.

The proof.  The complement of `{x, h, h'}` is `{y, q, q'}`.  The complement of `{x, h, q}` is
`{y, h', q'}`, and the same rule gives the eight other hub triples.  The complement of
`{h', q, q'}` is `{x, y, h}`.  So the eleven complements are the pattern of Theorem M2, and
`Gtz.SixThreeCrux.false_of_twoHub_compl` gives the result.  Real-only. -/
theorem SixThreeCrux.false_of_coTwoHub_mem_chartArgmaxFamily (crux : SixThreeCrux)
    {x y h h' q q' : Fin 6} (hinj : Function.Injective ![x, y, h, h', q, q'])
    (m₁ : ({x, q, q'} : Finset (Fin 6)) ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    (m₂ : ({x, h, q} : Finset (Fin 6)) ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    (m₃ : ({x, h, q'} : Finset (Fin 6)) ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    (m₄ : ({x, h', q} : Finset (Fin 6)) ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    (m₅ : ({x, h', q'} : Finset (Fin 6)) ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    (n₁ : ({y, q, q'} : Finset (Fin 6)) ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    (n₂ : ({y, h, q} : Finset (Fin 6)) ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    (n₃ : ({y, h, q'} : Finset (Fin 6)) ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    (n₄ : ({y, h', q} : Finset (Fin 6)) ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    (n₅ : ({y, h', q'} : Finset (Fin 6)) ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    (mf : ({x, y, h} : Finset (Fin 6)) ∈ chartArgmaxFamily (chartPointOfDesign crux.design)) :
    False := by
  have e₁ : ({x, h, h'} : Finset (Fin 6))ᶜ = {y, q, q'} :=
    compl_triple_comp (labels := ![x, y, h, h', q, q']) hinj
      (order := ![0, 2, 3, 1, 4, 5]) (by decide)
  have e₂ : ({x, h, q} : Finset (Fin 6))ᶜ = {y, h', q'} :=
    compl_triple_comp (labels := ![x, y, h, h', q, q']) hinj
      (order := ![0, 2, 4, 1, 3, 5]) (by decide)
  have e₃ : ({x, h, q'} : Finset (Fin 6))ᶜ = {y, h', q} :=
    compl_triple_comp (labels := ![x, y, h, h', q, q']) hinj
      (order := ![0, 2, 5, 1, 3, 4]) (by decide)
  have e₄ : ({x, h', q} : Finset (Fin 6))ᶜ = {y, h, q'} :=
    compl_triple_comp (labels := ![x, y, h, h', q, q']) hinj
      (order := ![0, 3, 4, 1, 2, 5]) (by decide)
  have e₅ : ({x, h', q'} : Finset (Fin 6))ᶜ = {y, h, q} :=
    compl_triple_comp (labels := ![x, y, h, h', q, q']) hinj
      (order := ![0, 3, 5, 1, 2, 4]) (by decide)
  have f₁ : ({y, h, h'} : Finset (Fin 6))ᶜ = {x, q, q'} :=
    compl_triple_comp (labels := ![x, y, h, h', q, q']) hinj
      (order := ![1, 2, 3, 0, 4, 5]) (by decide)
  have f₂ : ({y, h, q} : Finset (Fin 6))ᶜ = {x, h', q'} :=
    compl_triple_comp (labels := ![x, y, h, h', q, q']) hinj
      (order := ![1, 2, 4, 0, 3, 5]) (by decide)
  have f₃ : ({y, h, q'} : Finset (Fin 6))ᶜ = {x, h', q} :=
    compl_triple_comp (labels := ![x, y, h, h', q, q']) hinj
      (order := ![1, 2, 5, 0, 3, 4]) (by decide)
  have f₄ : ({y, h', q} : Finset (Fin 6))ᶜ = {x, h, q'} :=
    compl_triple_comp (labels := ![x, y, h, h', q, q']) hinj
      (order := ![1, 3, 4, 0, 2, 5]) (by decide)
  have f₅ : ({y, h', q'} : Finset (Fin 6))ᶜ = {x, h, q} :=
    compl_triple_comp (labels := ![x, y, h, h', q, q']) hinj
      (order := ![1, 3, 5, 0, 2, 4]) (by decide)
  have g : ({h', q, q'} : Finset (Fin 6))ᶜ = {x, y, h} :=
    compl_triple_comp (labels := ![x, y, h, h', q, q']) hinj
      (order := ![3, 4, 5, 0, 1, 2]) (by decide)
  exact crux.false_of_twoHub_compl (x := x) (y := y) (h := h) (h' := h') (q := q) (q' := q')
    ⟨hinj, mem_image_compl_of_compl_eq e₁ n₁, mem_image_compl_of_compl_eq e₂ n₅,
      mem_image_compl_of_compl_eq e₃ n₄, mem_image_compl_of_compl_eq e₄ n₃,
      mem_image_compl_of_compl_eq e₅ n₂, mem_image_compl_of_compl_eq f₁ m₁,
      mem_image_compl_of_compl_eq f₂ m₅, mem_image_compl_of_compl_eq f₃ m₄,
      mem_image_compl_of_compl_eq f₄ m₃, mem_image_compl_of_compl_eq f₅ m₂,
      mem_image_compl_of_compl_eq g mf⟩

end Gtz
