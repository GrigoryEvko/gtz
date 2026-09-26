/-
# The first-order local theorem at a tie, and the four uniform split ties

A tie is a zero of the domination value.  This file proves a first-order sufficient
condition for a tie to be a strict local minimum with LINEAR growth, and applies it at
the four uniform split ties A, B, C and D of the (6,3) problem.

## Part A: a positive stress with full rank gives linear growth

Take finitely many functions `g i` on a finite-dimensional real normed space with
`g i x₀ = 0` and first-order forms `L i`.  Suppose that some combination of the forms
with ALL coefficients positive vanishes (a positive stress), and that the forms have no
common nonzero kernel vector (full rank).  Then

    ∃ c > 0, ∃ δ > 0, ‖h‖ < δ → ∃ i, c * ‖h‖ ≤ g i (x₀ + h).

The rate comes from the shipped `exists_oneSided_coercivity_of_positive_balance`.  Two
remainder forms are given: `HasFDerivAt`, and an explicit quadratic remainder.

## Part B: three by three bricks

`detLinearThree G E` is the linear part of the determinant at `G`.  The determinant
remainder has the explicit bound `6 (3 Γ ε² + ε³)`.  The trace and the shipped
`secondInvariantThree` move by at most `3 ε` and `6 (2 Γ ε + ε²)`.  Near a
positive semidefinite matrix of rank two the determinant alone then decides.

## Part C: frame charts and the certificate theorem

At uniform weight a triple `C` dominates exactly when `6 M_Cᵀ M_C - Mᵀ M` is positive
semidefinite, for every basis matrix `M` of the column space.  A frame chart puts three
frame atoms at scaled coordinate axes and every other atom at a scaled chart row.  The
gap of every triple is then polynomial in the chart with the coefficients `coef`.
`subsetSum_sub_one_eq_frameChartGap` is the chart identity
`S_C - 1 = (1/6) Rᵀ G_C R`.  `local_domination_of_gapCertificate` turns finite exact data
(tight gaps, first-order forms, a positive stress, full rank) into local domination
with linear growth.  `uniform_local_domination_of_frameCertificate` carries the result
to every uniform design with an invertible frame.

## Parts D and E and the last two sections: the four uniform ties

Every tie has a rational chart point in a suitable scaled frame chart.

| tie | anchor design        | tight | stress                          | chart base          |
|-----|----------------------|-------|---------------------------------|---------------------|
| A   | `splitTieADesign`    | 13    | `(45,45,40,45,64,40,45,25,40,25,25,40,25)/504` | `((-2,-3,3),(0,1,-1),(2,3,-3))` |
| B   | `uniformTieDesign`   | 12    | `5/72` eight times, `1/9` four times | `((-1,0,1),(-1,0,1),(1,1,-1))` |
| C   | `splitTieCDesign`    | 10    | `5/54` nine times, `1/6` once (unique) | `((-1,1,-1),(1,-1,1),(1,-1,1))` |
| D   | `splitTieDDesign`    | 12    | `5/72` eight times, `1/9` four times | `((-2,1,1),(-2,1,1),(1,0,0))` |

At each tie the tight forms have rank nine, the dimension of the real Grassmannian
`Gr(3, ℝ⁶)`.  So each tie is an isolated strict local minimum of the uniform value with
linear growth, and near each tie some triple dominates, strictly off the tie.

The first-order argument does not transfer to the complex numbers.  The complex
Grassmannian has real dimension eighteen, and the nine imaginary directions lie in the
common kernel of the tight forms at every real point.  The rank count nine against nine
is the real-only input of this file.
-/
import Mathlib
import Gtz.Quantitative.TripleCubicCriterion
import Gtz.Quantitative.PositiveBalanceCoercivity
import Gtz.Design.StressFreeStratum
import Gtz.Design.ChartDesignWhitening
import Gtz.Wave.UniformSplitTieDesigns
import Gtz.Quantitative.UniformWeightTie
import Gtz.Wave.SplitTieDesignsABD

namespace Gtz

open Matrix

/-! ## Part A: a positive stress with full rank gives linear growth -/

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- **The first-order local theorem, derivative form.**  Functions that vanish at
`x₀`, with derivatives that carry a positive stress and have full rank, have a
maximum that grows at least linearly away from `x₀`.  The rate comes from the
shipped `exists_oneSided_coercivity_of_positive_balance`, and the derivative
remainders are absorbed on a small ball. -/
theorem exists_linearGrowth_of_positiveStress
    (g : ι → E → ℝ) (L : ι → E →L[ℝ] ℝ) (x₀ : E)
    (hderiv : ∀ i, HasFDerivAt (g i) (L i) x₀) (hzero : ∀ i, g i x₀ = 0)
    (μ : ι → ℝ) (hμ : ∀ i, 0 < μ i) (hstress : ∀ h, ∑ i, μ i * L i h = 0)
    (hspan : ∀ h, (∀ i, L i h = 0) → h = 0) :
    ∃ c : ℝ, 0 < c ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ h : E, ‖h‖ < δ → ∃ i, c * ‖h‖ ≤ g i (x₀ + h) := by
  obtain ⟨c₀, hc₀, hcore⟩ := exists_oneSided_coercivity_of_positive_balance
    (Finset.univ : Finset ι) Finset.univ_nonempty L μ (fun i _ => hμ i)
    (fun h => hstress h) (fun h hh => hspan h fun i => hh i (Finset.mem_univ i))
  have hlocal : ∀ᶠ x in nhds x₀, ∀ i,
      ‖g i x - g i x₀ - L i (x - x₀)‖ ≤ c₀ / 2 * ‖x - x₀‖ := by
    rw [Filter.eventually_all]
    intro i
    exact (hderiv i).isLittleO.def (by linarith)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hlocal
  refine ⟨c₀ / 2, by linarith, δ, hδ, fun h hh => ?_⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => L i h)
  have hcoerce := hcore h
  rw [hi] at hcoerce
  refine ⟨i, ?_⟩
  have hdist : dist (x₀ + h) x₀ < δ := by
    rw [dist_eq_norm, add_sub_cancel_left]
    exact hh
  have hrem := hball hdist i
  rw [add_sub_cancel_left, hzero i, sub_zero, Real.norm_eq_abs] at hrem
  have hlow := neg_abs_le (g i (x₀ + h) - L i h)
  linarith

/-- **The first-order local theorem, quadratic remainder form.**  The same
conclusion when every function differs from its form by at most `K ‖h‖²` on the
ball of radius `r`.  This form needs no derivative calculus, only an explicit
bound, and it is the form the instance at tie C consumes. -/
theorem exists_linearGrowth_of_positiveStress_of_quadraticRemainder
    (g : ι → E → ℝ) (L : ι → E →L[ℝ] ℝ) (x₀ : E) (K r : ℝ) (hr : 0 < r)
    (hrem : ∀ i h, ‖h‖ ≤ r → |g i (x₀ + h) - L i h| ≤ K * ‖h‖ ^ 2)
    (μ : ι → ℝ) (hμ : ∀ i, 0 < μ i) (hstress : ∀ h, ∑ i, μ i * L i h = 0)
    (hspan : ∀ h, (∀ i, L i h = 0) → h = 0) :
    ∃ c : ℝ, 0 < c ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ h : E, ‖h‖ < δ → ∃ i, c * ‖h‖ ≤ g i (x₀ + h) := by
  obtain ⟨c₀, hc₀, hcore⟩ := exists_oneSided_coercivity_of_positive_balance
    (Finset.univ : Finset ι) Finset.univ_nonempty L μ (fun i _ => hμ i)
    (fun h => hstress h) (fun h hh => hspan h fun i => hh i (Finset.mem_univ i))
  set Kp := |K| + 1 with hKp
  have hKpos : 0 < Kp := by positivity
  refine ⟨c₀ / 2, by linarith, min r (c₀ / (2 * Kp)), lt_min hr (by positivity),
    fun h hh => ?_⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => L i h)
  have hcoerce := hcore h
  rw [hi] at hcoerce
  refine ⟨i, ?_⟩
  have hhr : ‖h‖ ≤ r := le_of_lt (lt_of_lt_of_le hh (min_le_left _ _))
  have hhs : ‖h‖ ≤ c₀ / (2 * Kp) := le_of_lt (lt_of_lt_of_le hh (min_le_right _ _))
  have hrem' := hrem i h hhr
  have hlow := neg_abs_le (g i (x₀ + h) - L i h)
  have hnorm := norm_nonneg h
  have hK : K * ‖h‖ ^ 2 ≤ Kp * ‖h‖ * ‖h‖ := by
    have : K ≤ Kp := by rw [hKp]; linarith [le_abs_self K]
    nlinarith [sq_nonneg ‖h‖]
  have hKh : Kp * ‖h‖ ≤ c₀ / 2 := by
    rw [le_div_iff₀ (by positivity)] at hhs
    nlinarith
  have : Kp * ‖h‖ * ‖h‖ ≤ c₀ / 2 * ‖h‖ := mul_le_mul_of_nonneg_right hKh hnorm
  linarith

end Abstract

/-! ## Part B: three by three bricks -/

section ThreeByThree

/-- **The linear part of the determinant** at `G` in the direction `E`, written in the
six-term pattern of `Matrix.det_fin_three`.  It equals `tr (adj G * E)`. -/
def detLinearThree (G E : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (E 0 0 * G 1 1 * G 2 2 + G 0 0 * E 1 1 * G 2 2 + G 0 0 * G 1 1 * E 2 2)
  - (E 0 0 * G 1 2 * G 2 1 + G 0 0 * E 1 2 * G 2 1 + G 0 0 * G 1 2 * E 2 1)
  - (E 0 1 * G 1 0 * G 2 2 + G 0 1 * E 1 0 * G 2 2 + G 0 1 * G 1 0 * E 2 2)
  + (E 0 1 * G 1 2 * G 2 0 + G 0 1 * E 1 2 * G 2 0 + G 0 1 * G 1 2 * E 2 0)
  + (E 0 2 * G 1 0 * G 2 1 + G 0 2 * E 1 0 * G 2 1 + G 0 2 * G 1 0 * E 2 1)
  - (E 0 2 * G 1 1 * G 2 0 + G 0 2 * E 1 1 * G 2 0 + G 0 2 * G 1 1 * E 2 0)

theorem detLinearThree_add (G E F : Matrix (Fin 3) (Fin 3) ℝ) :
    detLinearThree G (E + F) = detLinearThree G E + detLinearThree G F := by
  simp only [detLinearThree, Matrix.add_apply]
  ring

private theorem abs_mul_three_le {p q w P Q W : ℝ} (hp : |p| ≤ P) (hq : |q| ≤ Q)
    (hw : |w| ≤ W) : |p * q * w| ≤ P * Q * W := by
  rw [abs_mul, abs_mul]
  have hP : 0 ≤ P := le_trans (abs_nonneg _) hp
  have hQ : 0 ≤ Q := le_trans (abs_nonneg _) hq
  exact mul_le_mul (mul_le_mul hp hq (abs_nonneg _) hP) hw (abs_nonneg _) (mul_nonneg hP hQ)

/-- **The remainder of a triple product.**  Entries of size at most `Γ`, increments
of size at most `ε`. -/
theorem abs_tripleProduct_remainder_le {a b c x y z Γ ε : ℝ}
    (ha : |a| ≤ Γ) (hb : |b| ≤ Γ) (hc : |c| ≤ Γ)
    (hx : |x| ≤ ε) (hy : |y| ≤ ε) (hz : |z| ≤ ε) :
    |(a + x) * (b + y) * (c + z) - a * b * c - (x * b * c + a * y * c + a * b * z)|
      ≤ 3 * Γ * ε ^ 2 + ε ^ 3 := by
  have hident : (a + x) * (b + y) * (c + z) - a * b * c - (x * b * c + a * y * c + a * b * z)
      = x * y * c + x * b * z + a * y * z + x * y * z := by ring
  rw [hident]
  have h1 := abs_mul_three_le hx hy hc
  have h2 := abs_mul_three_le hx hb hz
  have h3 := abs_mul_three_le ha hy hz
  have h4 := abs_mul_three_le hx hy hz
  calc |x * y * c + x * b * z + a * y * z + x * y * z|
      ≤ |x * y * c| + |x * b * z| + |a * y * z| + |x * y * z| := by
        have := abs_add_le (x * y * c + x * b * z + a * y * z) (x * y * z)
        have := abs_add_le (x * y * c + x * b * z) (a * y * z)
        have := abs_add_le (x * y * c) (x * b * z)
        linarith
    _ ≤ ε * ε * Γ + ε * Γ * ε + Γ * ε * ε + ε * ε * ε := by linarith
    _ = 3 * Γ * ε ^ 2 + ε ^ 3 := by ring

/-- **The determinant remainder.**  If every entry of `G` is at most `Γ` and every
entry of `E` is at most `ε`, the determinant of `G + E` differs from its first-order
expansion at `G` by at most `6 (3 Γ ε² + ε³)`. -/
theorem abs_det_add_sub_detLinearThree_le (G E : Matrix (Fin 3) (Fin 3) ℝ) {Γ ε : ℝ}
    (hG : ∀ i j, |G i j| ≤ Γ) (hE : ∀ i j, |E i j| ≤ ε) :
    |(G + E).det - G.det - detLinearThree G E| ≤ 6 * (3 * Γ * ε ^ 2 + ε ^ 3) := by
  rw [Matrix.det_fin_three, Matrix.det_fin_three]
  simp only [Matrix.add_apply]
  have r1 := abs_tripleProduct_remainder_le (hG 0 0) (hG 1 1) (hG 2 2) (hE 0 0) (hE 1 1) (hE 2 2)
  have r2 := abs_tripleProduct_remainder_le (hG 0 0) (hG 1 2) (hG 2 1) (hE 0 0) (hE 1 2) (hE 2 1)
  have r3 := abs_tripleProduct_remainder_le (hG 0 1) (hG 1 0) (hG 2 2) (hE 0 1) (hE 1 0) (hE 2 2)
  have r4 := abs_tripleProduct_remainder_le (hG 0 1) (hG 1 2) (hG 2 0) (hE 0 1) (hE 1 2) (hE 2 0)
  have r5 := abs_tripleProduct_remainder_le (hG 0 2) (hG 1 0) (hG 2 1) (hE 0 2) (hE 1 0) (hE 2 1)
  have r6 := abs_tripleProduct_remainder_le (hG 0 2) (hG 1 1) (hG 2 0) (hE 0 2) (hE 1 1) (hE 2 0)
  set R₁ := (G 0 0 + E 0 0) * (G 1 1 + E 1 1) * (G 2 2 + E 2 2) - G 0 0 * G 1 1 * G 2 2
    - (E 0 0 * G 1 1 * G 2 2 + G 0 0 * E 1 1 * G 2 2 + G 0 0 * G 1 1 * E 2 2)
  set R₂ := (G 0 0 + E 0 0) * (G 1 2 + E 1 2) * (G 2 1 + E 2 1) - G 0 0 * G 1 2 * G 2 1
    - (E 0 0 * G 1 2 * G 2 1 + G 0 0 * E 1 2 * G 2 1 + G 0 0 * G 1 2 * E 2 1)
  set R₃ := (G 0 1 + E 0 1) * (G 1 0 + E 1 0) * (G 2 2 + E 2 2) - G 0 1 * G 1 0 * G 2 2
    - (E 0 1 * G 1 0 * G 2 2 + G 0 1 * E 1 0 * G 2 2 + G 0 1 * G 1 0 * E 2 2)
  set R₄ := (G 0 1 + E 0 1) * (G 1 2 + E 1 2) * (G 2 0 + E 2 0) - G 0 1 * G 1 2 * G 2 0
    - (E 0 1 * G 1 2 * G 2 0 + G 0 1 * E 1 2 * G 2 0 + G 0 1 * G 1 2 * E 2 0)
  set R₅ := (G 0 2 + E 0 2) * (G 1 0 + E 1 0) * (G 2 1 + E 2 1) - G 0 2 * G 1 0 * G 2 1
    - (E 0 2 * G 1 0 * G 2 1 + G 0 2 * E 1 0 * G 2 1 + G 0 2 * G 1 0 * E 2 1)
  set R₆ := (G 0 2 + E 0 2) * (G 1 1 + E 1 1) * (G 2 0 + E 2 0) - G 0 2 * G 1 1 * G 2 0
    - (E 0 2 * G 1 1 * G 2 0 + G 0 2 * E 1 1 * G 2 0 + G 0 2 * G 1 1 * E 2 0)
  have hsplit : (G 0 0 + E 0 0) * (G 1 1 + E 1 1) * (G 2 2 + E 2 2)
        - (G 0 0 + E 0 0) * (G 1 2 + E 1 2) * (G 2 1 + E 2 1)
        - (G 0 1 + E 0 1) * (G 1 0 + E 1 0) * (G 2 2 + E 2 2)
        + (G 0 1 + E 0 1) * (G 1 2 + E 1 2) * (G 2 0 + E 2 0)
        + (G 0 2 + E 0 2) * (G 1 0 + E 1 0) * (G 2 1 + E 2 1)
        - (G 0 2 + E 0 2) * (G 1 1 + E 1 1) * (G 2 0 + E 2 0)
      - (G 0 0 * G 1 1 * G 2 2 - G 0 0 * G 1 2 * G 2 1 - G 0 1 * G 1 0 * G 2 2
        + G 0 1 * G 1 2 * G 2 0 + G 0 2 * G 1 0 * G 2 1 - G 0 2 * G 1 1 * G 2 0)
      - detLinearThree G E = R₁ - R₂ - R₃ + R₄ + R₅ - R₆ := by
    simp only [R₁, R₂, R₃, R₄, R₅, R₆, detLinearThree]
    ring
  rw [hsplit]
  have a1 := abs_sub (R₁ - R₂ - R₃ + R₄ + R₅) R₆
  have a2 := abs_add_le (R₁ - R₂ - R₃ + R₄) R₅
  have a3 := abs_add_le (R₁ - R₂ - R₃) R₄
  have a4 := abs_sub (R₁ - R₂) R₃
  have a5 := abs_sub R₁ R₂
  linarith

/-- **The linear part is small.**  `|detLinearThree G E| ≤ 18 Γ² ε`. -/
theorem abs_detLinearThree_le (G E : Matrix (Fin 3) (Fin 3) ℝ) {Γ ε : ℝ}
    (hG : ∀ i j, |G i j| ≤ Γ) (hE : ∀ i j, |E i j| ≤ ε) :
    |detLinearThree G E| ≤ 18 * Γ ^ 2 * ε := by
  have t : ∀ (i₁ j₁ i₂ j₂ i₃ j₃ : Fin 3), |E i₁ j₁ * G i₂ j₂ * G i₃ j₃| ≤ Γ ^ 2 * ε :=
    fun i₁ j₁ i₂ j₂ i₃ j₃ =>
      (abs_mul_three_le (hE _ _) (hG _ _) (hG _ _)).trans (le_of_eq (by ring))
  have t' : ∀ (i₁ j₁ i₂ j₂ i₃ j₃ : Fin 3), |G i₁ j₁ * E i₂ j₂ * G i₃ j₃| ≤ Γ ^ 2 * ε :=
    fun i₁ j₁ i₂ j₂ i₃ j₃ =>
      (abs_mul_three_le (hG _ _) (hE _ _) (hG _ _)).trans (le_of_eq (by ring))
  have t'' : ∀ (i₁ j₁ i₂ j₂ i₃ j₃ : Fin 3), |G i₁ j₁ * G i₂ j₂ * E i₃ j₃| ≤ Γ ^ 2 * ε :=
    fun i₁ j₁ i₂ j₂ i₃ j₃ =>
      (abs_mul_three_le (hG _ _) (hG _ _) (hE _ _)).trans (le_of_eq (by ring))
  have three : ∀ p q w : ℝ, |p| ≤ Γ ^ 2 * ε → |q| ≤ Γ ^ 2 * ε → |w| ≤ Γ ^ 2 * ε →
      |p + q + w| ≤ 3 * (Γ ^ 2 * ε) := by
    intro p q w hp hq hw
    have := abs_add_le (p + q) w
    have := abs_add_le p q
    linarith
  unfold detLinearThree
  have c1 := three _ _ _ (t 0 0 1 1 2 2) (t' 0 0 1 1 2 2) (t'' 0 0 1 1 2 2)
  have c2 := three _ _ _ (t 0 0 1 2 2 1) (t' 0 0 1 2 2 1) (t'' 0 0 1 2 2 1)
  have c3 := three _ _ _ (t 0 1 1 0 2 2) (t' 0 1 1 0 2 2) (t'' 0 1 1 0 2 2)
  have c4 := three _ _ _ (t 0 1 1 2 2 0) (t' 0 1 1 2 2 0) (t'' 0 1 1 2 2 0)
  have c5 := three _ _ _ (t 0 2 1 0 2 1) (t' 0 2 1 0 2 1) (t'' 0 2 1 0 2 1)
  have c6 := three _ _ _ (t 0 2 1 1 2 0) (t' 0 2 1 1 2 0) (t'' 0 2 1 1 2 0)
  set u1 := E 0 0 * G 1 1 * G 2 2 + G 0 0 * E 1 1 * G 2 2 + G 0 0 * G 1 1 * E 2 2
  set u2 := E 0 0 * G 1 2 * G 2 1 + G 0 0 * E 1 2 * G 2 1 + G 0 0 * G 1 2 * E 2 1
  set u3 := E 0 1 * G 1 0 * G 2 2 + G 0 1 * E 1 0 * G 2 2 + G 0 1 * G 1 0 * E 2 2
  set u4 := E 0 1 * G 1 2 * G 2 0 + G 0 1 * E 1 2 * G 2 0 + G 0 1 * G 1 2 * E 2 0
  set u5 := E 0 2 * G 1 0 * G 2 1 + G 0 2 * E 1 0 * G 2 1 + G 0 2 * G 1 0 * E 2 1
  set u6 := E 0 2 * G 1 1 * G 2 0 + G 0 2 * E 1 1 * G 2 0 + G 0 2 * G 1 1 * E 2 0
  have d1 := abs_sub (u1 - u2 - u3 + u4 + u5) u6
  have d2 := abs_add_le (u1 - u2 - u3 + u4) u5
  have d3 := abs_add_le (u1 - u2 - u3) u4
  have d4 := abs_sub (u1 - u2) u3
  have d5 := abs_sub u1 u2
  have hfinal : 6 * (3 * (Γ ^ 2 * ε)) = 18 * Γ ^ 2 * ε := by ring
  linarith

/-- **The trace under a perturbation.** -/
theorem trace_perturb_ge (G E : Matrix (Fin 3) (Fin 3) ℝ) {ε : ℝ}
    (hE : ∀ i j, |E i j| ≤ ε) :
    G 0 0 + G 1 1 + G 2 2 - 3 * ε ≤ (G + E) 0 0 + (G + E) 1 1 + (G + E) 2 2 := by
  simp only [Matrix.add_apply]
  have h0 := neg_abs_le (E 0 0); have h1 := neg_abs_le (E 1 1); have h2 := neg_abs_le (E 2 2)
  linarith [hE 0 0, hE 1 1, hE 2 2]

private theorem pairProduct_perturb_ge {a b x y Γ ε : ℝ} (ha : |a| ≤ Γ) (hb : |b| ≤ Γ)
    (hx : |x| ≤ ε) (hy : |y| ≤ ε) :
    a * b - (2 * Γ * ε + ε ^ 2) ≤ (a + x) * (b + y) := by
  have hident : (a + x) * (b + y) = a * b + (x * b + a * y + x * y) := by ring
  rw [hident]
  have hΓ : 0 ≤ Γ := le_trans (abs_nonneg _) ha
  have hε : 0 ≤ ε := le_trans (abs_nonneg _) hx
  have e1 : |x * b| ≤ ε * Γ := by
    rw [abs_mul]; exact mul_le_mul hx hb (abs_nonneg _) hε
  have e2 : |a * y| ≤ Γ * ε := by
    rw [abs_mul]; exact mul_le_mul ha hy (abs_nonneg _) hΓ
  have e3 : |x * y| ≤ ε * ε := by
    rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) hε
  have := neg_abs_le (x * b); have := neg_abs_le (a * y); have := neg_abs_le (x * y)
  nlinarith

private theorem pairProduct_perturb_le {a b x y Γ ε : ℝ} (ha : |a| ≤ Γ) (hb : |b| ≤ Γ)
    (hx : |x| ≤ ε) (hy : |y| ≤ ε) :
    (a + x) * (b + y) ≤ a * b + (2 * Γ * ε + ε ^ 2) := by
  have hident : (a + x) * (b + y) = a * b + (x * b + a * y + x * y) := by ring
  rw [hident]
  have hΓ : 0 ≤ Γ := le_trans (abs_nonneg _) ha
  have hε : 0 ≤ ε := le_trans (abs_nonneg _) hx
  have e1 : |x * b| ≤ ε * Γ := by
    rw [abs_mul]; exact mul_le_mul hx hb (abs_nonneg _) hε
  have e2 : |a * y| ≤ Γ * ε := by
    rw [abs_mul]; exact mul_le_mul ha hy (abs_nonneg _) hΓ
  have e3 : |x * y| ≤ ε * ε := by
    rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) hε
  have := le_abs_self (x * b); have := le_abs_self (a * y); have := le_abs_self (x * y)
  nlinarith

/-- **The second invariant under a perturbation.**  It drops by at most
`6 (2 Γ ε + ε²)`. -/
theorem secondInvariantThree_perturb_ge (G E : Matrix (Fin 3) (Fin 3) ℝ) {Γ ε : ℝ}
    (hG : ∀ i j, |G i j| ≤ Γ) (hE : ∀ i j, |E i j| ≤ ε) :
    secondInvariantThree G - 6 * (2 * Γ * ε + ε ^ 2) ≤ secondInvariantThree (G + E) := by
  unfold secondInvariantThree
  simp only [Matrix.add_apply]
  have p1 := pairProduct_perturb_ge (hG 0 0) (hG 1 1) (hE 0 0) (hE 1 1)
  have q1 := pairProduct_perturb_le (hG 0 1) (hG 1 0) (hE 0 1) (hE 1 0)
  have p2 := pairProduct_perturb_ge (hG 0 0) (hG 2 2) (hE 0 0) (hE 2 2)
  have q2 := pairProduct_perturb_le (hG 0 2) (hG 2 0) (hE 0 2) (hE 2 0)
  have p3 := pairProduct_perturb_ge (hG 1 1) (hG 2 2) (hE 1 1) (hE 2 2)
  have q3 := pairProduct_perturb_le (hG 1 2) (hG 2 1) (hE 1 2) (hE 2 1)
  linarith

/-- **Near a rank-two positive semidefinite matrix the determinant decides.**  For
a symmetric `3 × 3` matrix with nonnegative trace and second invariant, a positive
determinant gives positive definiteness and a nonnegative one gives positive
semidefiniteness.  This packages `posDef_three_of_elementarySymmetric` and its
semidefinite twin in the invariant names of this file. -/
theorem posDef_three_of_invariants {G : Matrix (Fin 3) (Fin 3) ℝ} (hsymm : Gᵀ = G)
    (htrace : 0 ≤ G 0 0 + G 1 1 + G 2 2) (hsecond : 0 ≤ secondInvariantThree G)
    (hdet : 0 < G.det) : G.PosDef :=
  posDef_three_of_elementarySymmetric hsymm htrace hsecond hdet

theorem posSemidef_three_of_invariants {G : Matrix (Fin 3) (Fin 3) ℝ} (hsymm : Gᵀ = G)
    (htrace : 0 ≤ G 0 0 + G 1 1 + G 2 2) (hsecond : 0 ≤ secondInvariantThree G)
    (hdet : 0 ≤ G.det) : G.PosSemidef :=
  posSemidef_three_of_elementarySymmetric hsymm htrace hsecond hdet

end ThreeByThree

/-! ## Part C: frame charts at uniform weight, and the certificate theorem -/

section FrameChart

/-- The unit outer product on the coordinate axis `a`. -/
noncomputable def axisOuterThree (a : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => if i = a ∧ j = a then 1 else 0

/-- The coordinate axis `a` as a vector. -/
def axisVecThree (a : Fin 3) : Fin 3 → ℝ := fun i => if i = a then 1 else 0

theorem transpose_mulVec_axisVecThree (R : Matrix (Fin 3) (Fin 3) ℝ) (a : Fin 3) :
    Rᵀ *ᵥ axisVecThree a = R a := by
  ext j
  fin_cases a <;>
  simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, axisVecThree]

theorem abs_apply_le_norm_chart (H : Fin 3 → Fin 3 → ℝ) (a b : Fin 3) : |H a b| ≤ ‖H‖ := by
  have h1 : ‖H a b‖ ≤ ‖H a‖ := norm_le_pi_norm (H a) b
  have h2 : ‖H a‖ ≤ ‖H‖ := norm_le_pi_norm H a
  rw [Real.norm_eq_abs] at h1
  linarith

/-- **The size of a gap combination.**  If every one of the six atom matrices has
entries at most `β`, then `6 Σ_{c ∈ C} f c - Σ_c f c` has entries at most `42 β`. -/
theorem abs_gapCombination_le (f : Fin 6 → Matrix (Fin 3) (Fin 3) ℝ) (C : Finset (Fin 6))
    {β : ℝ} (hf : ∀ c i j, |f c i j| ≤ β) (i j : Fin 3) :
    |((6 : ℝ) • ∑ c ∈ C, f c - ∑ c, f c) i j| ≤ 42 * β := by
  rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.sum_apply, smul_eq_mul]
  have hβ : 0 ≤ β := le_trans (abs_nonneg _) (hf 0 i j)
  have hsub : ∀ S : Finset (Fin 6), |∑ c ∈ S, f c i j| ≤ 6 * β := by
    intro S
    calc |∑ c ∈ S, f c i j| ≤ ∑ c ∈ S, |f c i j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ c ∈ S, β := Finset.sum_le_sum fun c _ => hf c i j
      _ = S.card * β := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 6 * β := by
          have hcard : (S.card : ℝ) ≤ 6 := by
            have := Finset.card_le_univ S
            rw [Fintype.card_fin] at this
            exact_mod_cast this
          exact mul_le_mul_of_nonneg_right hcard hβ
  have h1 := hsub C
  have h2 := hsub Finset.univ
  have h3 := abs_sub (6 * ∑ c ∈ C, f c i j) (∑ c, f c i j)
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)] at h3
  linarith

variable (frame : Fin 6 → Bool) (slot : Fin 6 → Fin 3) (coef : Fin 6 → ℝ)

/-- **The outer products of a frame chart.**  A frame atom sits at `s_c` times the
coordinate axis `slot c`.  Any other atom sits at `s_c z_{slot c}`.  With
`s_c² = coef c` the outer products are `coef c · e eᵀ` and `coef c · z zᵀ`, polynomials
with the coefficients of `coef`. -/
noncomputable def frameChartOuter (Z : Fin 3 → Fin 3 → ℝ) (c : Fin 6) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  if frame c then coef c • axisOuterThree (slot c)
  else coef c • vecMulVec (Z (slot c)) (Z (slot c))

/-- The part of a frame-chart outer product that is linear in the increment `H`. -/
noncomputable def frameChartLinear (Z H : Fin 3 → Fin 3 → ℝ) (c : Fin 6) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  if frame c then 0
  else coef c • (vecMulVec (Z (slot c)) (H (slot c)) + vecMulVec (H (slot c)) (Z (slot c)))

/-- The part of a frame-chart outer product that is quadratic in the increment `H`. -/
noncomputable def frameChartQuadratic (H : Fin 3 → Fin 3 → ℝ) (c : Fin 6) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  if frame c then 0 else coef c • vecMulVec (H (slot c)) (H (slot c))

/-- **The chart gap** `6 Σ_{c ∈ C} m_c m_cᵀ - Σ_c m_c m_cᵀ` of a triple. -/
noncomputable def frameChartGap (C : Finset (Fin 6)) (Z : Fin 3 → Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  (6 : ℝ) • ∑ c ∈ C, frameChartOuter frame slot coef Z c - ∑ c, frameChartOuter frame slot coef Z c

/-- The linear part of a chart gap at the base point `Z₀`. -/
noncomputable def frameGapLinear (Z₀ : Fin 3 → Fin 3 → ℝ) (C : Finset (Fin 6))
    (H : Fin 3 → Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (6 : ℝ) • ∑ c ∈ C, frameChartLinear frame slot coef Z₀ H c
    - ∑ c, frameChartLinear frame slot coef Z₀ H c

/-- The quadratic part of a chart gap. -/
noncomputable def frameGapQuadratic (C : Finset (Fin 6)) (H : Fin 3 → Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  (6 : ℝ) • ∑ c ∈ C, frameChartQuadratic frame slot coef H c
    - ∑ c, frameChartQuadratic frame slot coef H c

theorem frameChartOuter_add (Z H : Fin 3 → Fin 3 → ℝ) (c : Fin 6) :
    frameChartOuter frame slot coef (Z + H) c
      = frameChartOuter frame slot coef Z c + frameChartLinear frame slot coef Z H c
        + frameChartQuadratic frame slot coef H c := by
  unfold frameChartOuter frameChartLinear frameChartQuadratic
  split_ifs
  · simp
  · ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, Pi.add_apply, smul_eq_mul]
    ring

/-- **The exact expansion of a chart gap.** -/
theorem frameChartGap_add (Z₀ H : Fin 3 → Fin 3 → ℝ) (C : Finset (Fin 6)) :
    frameChartGap frame slot coef C (Z₀ + H)
      = frameChartGap frame slot coef C Z₀
        + (frameGapLinear frame slot coef Z₀ C H + frameGapQuadratic frame slot coef C H) := by
  unfold frameChartGap frameGapLinear frameGapQuadratic
  simp only [frameChartOuter_add, Finset.sum_add_distrib, smul_add]
  abel

theorem frameChartGap_transpose (C : Finset (Fin 6)) (Z : Fin 3 → Fin 3 → ℝ) :
    (frameChartGap frame slot coef C Z)ᵀ = frameChartGap frame slot coef C Z := by
  have hatom : ∀ c, (frameChartOuter frame slot coef Z c)ᵀ = frameChartOuter frame slot coef Z c := by
    intro c
    unfold frameChartOuter
    split_ifs
    · rw [Matrix.transpose_smul]
      congr 1
      ext i j
      simp only [axisOuterThree, Matrix.transpose_apply, Matrix.of_apply, and_comm]
    · rw [Matrix.transpose_smul, Matrix.transpose_vecMulVec]
  unfold frameChartGap
  rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_sum, Matrix.transpose_sum]
  simp only [hatom]

theorem abs_frameChartLinear_le {κ ζ : ℝ} (hcoef : ∀ c, |coef c| ≤ κ)
    {Z₀ : Fin 3 → Fin 3 → ℝ} (hZ₀ : ∀ a i, |Z₀ a i| ≤ ζ) (H : Fin 3 → Fin 3 → ℝ)
    (c : Fin 6) (i j : Fin 3) :
    |frameChartLinear frame slot coef Z₀ H c i j| ≤ 2 * κ * ζ * ‖H‖ := by
  have hκ : 0 ≤ κ := le_trans (abs_nonneg _) (hcoef c)
  have hζ : 0 ≤ ζ := le_trans (abs_nonneg _) (hZ₀ 0 0)
  have hn := norm_nonneg H
  unfold frameChartLinear
  split_ifs
  · simp only [Matrix.zero_apply, abs_zero]
    positivity
  · simp only [Matrix.smul_apply, Matrix.add_apply, vecMulVec_apply, smul_eq_mul]
    have t1 : |Z₀ (slot c) i * H (slot c) j| ≤ ζ * ‖H‖ := by
      rw [abs_mul]
      exact mul_le_mul (hZ₀ _ i) (abs_apply_le_norm_chart H _ j) (abs_nonneg _) hζ
    have t2 : |H (slot c) i * Z₀ (slot c) j| ≤ ζ * ‖H‖ := by
      rw [abs_mul, mul_comm]
      exact mul_le_mul (hZ₀ _ j) (abs_apply_le_norm_chart H _ i) (abs_nonneg _) hζ
    have t3 := abs_add_le (Z₀ (slot c) i * H (slot c) j) (H (slot c) i * Z₀ (slot c) j)
    rw [abs_mul]
    calc |coef c| * |Z₀ (slot c) i * H (slot c) j + H (slot c) i * Z₀ (slot c) j|
        ≤ κ * (ζ * ‖H‖ + ζ * ‖H‖) :=
          mul_le_mul (hcoef c) (by linarith) (abs_nonneg _) hκ
      _ = 2 * κ * ζ * ‖H‖ := by ring

theorem abs_frameChartQuadratic_le {κ : ℝ} (hcoef : ∀ c, |coef c| ≤ κ)
    (H : Fin 3 → Fin 3 → ℝ) (c : Fin 6) (i j : Fin 3) :
    |frameChartQuadratic frame slot coef H c i j| ≤ κ * ‖H‖ ^ 2 := by
  have hκ : 0 ≤ κ := le_trans (abs_nonneg _) (hcoef c)
  unfold frameChartQuadratic
  split_ifs
  · simp only [Matrix.zero_apply, abs_zero]
    positivity
  · simp only [Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
    rw [abs_mul, abs_mul]
    have t := mul_le_mul (abs_apply_le_norm_chart H (slot c) i)
      (abs_apply_le_norm_chart H (slot c) j) (abs_nonneg _) (norm_nonneg H)
    calc |coef c| * (|H (slot c) i| * |H (slot c) j|) ≤ κ * (‖H‖ * ‖H‖) :=
          mul_le_mul (hcoef c) t (by positivity) hκ
      _ = κ * ‖H‖ ^ 2 := by ring

theorem abs_frameGapLinear_le {κ ζ : ℝ} (hcoef : ∀ c, |coef c| ≤ κ)
    {Z₀ : Fin 3 → Fin 3 → ℝ} (hZ₀ : ∀ a i, |Z₀ a i| ≤ ζ) (C : Finset (Fin 6))
    (H : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) :
    |frameGapLinear frame slot coef Z₀ C H i j| ≤ 84 * κ * ζ * ‖H‖ := by
  have := abs_gapCombination_le _ C (abs_frameChartLinear_le frame slot coef hcoef hZ₀ H) i j
  unfold frameGapLinear
  linarith

theorem abs_frameGapQuadratic_le {κ : ℝ} (hcoef : ∀ c, |coef c| ≤ κ) (C : Finset (Fin 6))
    (H : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) :
    |frameGapQuadratic frame slot coef C H i j| ≤ 42 * κ * ‖H‖ ^ 2 := by
  have := abs_gapCombination_le _ C (abs_frameChartQuadratic_le frame slot coef hcoef H) i j
  unfold frameGapQuadratic
  linarith

/-! ### The frame chart is the uniform-weight domination problem -/

/-- **The chart rows** of a point `Z` with scales `scale`. -/
noncomputable def frameChartRow (scale : Fin 6 → ℝ) (Z : Fin 3 → Fin 3 → ℝ) (c : Fin 6) :
    Fin 3 → ℝ :=
  if frame c then scale c • axisVecThree (slot c) else scale c • Z (slot c)

theorem atomMatrix_frameChartRow (scale : Fin 6 → ℝ) (hscale : ∀ c, scale c ^ 2 = coef c)
    (Z : Fin 3 → Fin 3 → ℝ) (c : Fin 6) :
    atomMatrix (frameChartRow frame slot scale Z c) = frameChartOuter frame slot coef Z c := by
  unfold frameChartRow frameChartOuter
  cases frame c
  · simp only [Bool.false_eq_true, ↓reduceIte]
    ext i j
    simp only [atomMatrix, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply]
    rw [← hscale c]
    ring
  · simp only [↓reduceIte]
    ext i j
    simp only [atomMatrix, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply,
      axisVecThree, axisOuterThree, Matrix.of_apply]
    rw [← hscale c]
    by_cases hi : i = slot c <;> by_cases hj : j = slot c <;>
      (simp only [hi, hj, and_true, and_false, ↓reduceIte, mul_one, mul_zero, zero_mul]
       try ring)

/-- **THE CHART IDENTITY.**  A uniform-weight design whose atoms are the chart rows of
`Z` in a frame `R` has `S_C - 1 = (1/6) Rᵀ G_C(Z) R` at every triple. -/
theorem subsetSum_sub_one_eq_frameChartGap (scale : Fin 6 → ℝ)
    (hscale : ∀ c, scale c ^ 2 = coef c) (D : WeightedDesign 6 3)
    (huniform : ∀ c, D.weight c = 1 / 6) (R : Matrix (Fin 3) (Fin 3) ℝ)
    (Z : Fin 3 → Fin 3 → ℝ) (hatom : ∀ c, D.atom c = Rᵀ *ᵥ frameChartRow frame slot scale Z c)
    (C : Finset (Fin 6)) :
    subsetSum D C - 1 = (1 / 6 : ℝ) • (Rᵀ * frameChartGap frame slot coef C Z * R) := by
  have hS : ∀ S : Finset (Fin 6),
      subsetSum D S = Rᵀ * (∑ c ∈ S, frameChartOuter frame slot coef Z c) * R := by
    intro S
    unfold subsetSum
    rw [Matrix.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hatom c, atomMatrix_transpose_mulVec, atomMatrix_frameChartRow frame slot coef scale hscale]
  have hpar : Rᵀ * (∑ c, frameChartOuter frame slot coef Z c) * R
      = (6 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    have h := D.isParseval
    simp only [huniform] at h
    rw [← Finset.smul_sum] at h
    have hsum : (∑ c, atomMatrix (D.atom c)) = (6 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      rw [← h, smul_smul]
      norm_num
    rw [← hS]
    exact hsum
  unfold frameChartGap
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hpar, ← hS,
    smul_sub, smul_smul, smul_smul]
  norm_num

theorem dominates_iff_posSemidef_frameChartGap (scale : Fin 6 → ℝ)
    (hscale : ∀ c, scale c ^ 2 = coef c) (D : WeightedDesign 6 3)
    (huniform : ∀ c, D.weight c = 1 / 6) (R : Matrix (Fin 3) (Fin 3) ℝ) (hR : IsUnit R)
    (Z : Fin 3 → Fin 3 → ℝ) (hatom : ∀ c, D.atom c = Rᵀ *ᵥ frameChartRow frame slot scale Z c)
    (C : Finset (Fin 6)) :
    Dominates D C ↔ (frameChartGap frame slot coef C Z).PosSemidef := by
  unfold Dominates
  rw [subsetSum_sub_one_eq_frameChartGap frame slot coef scale hscale D huniform R Z hatom C]
  have hconj : (Rᵀ * frameChartGap frame slot coef C Z * R).PosSemidef
      ↔ (frameChartGap frame slot coef C Z).PosSemidef := by
    have := Matrix.IsUnit.posSemidef_star_left_conjugate_iff
      (x := frameChartGap frame slot coef C Z) hR
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  rw [← hconj]
  constructor
  · intro h
    have := h.smul (a := (6 : ℝ)) (by norm_num)
    rwa [smul_smul, show (6 : ℝ) * (1 / 6) = 1 by norm_num, one_smul] at this
  · intro h
    exact h.smul (by norm_num)

theorem posDef_iff_posDef_frameChartGap (scale : Fin 6 → ℝ)
    (hscale : ∀ c, scale c ^ 2 = coef c) (D : WeightedDesign 6 3)
    (huniform : ∀ c, D.weight c = 1 / 6) (R : Matrix (Fin 3) (Fin 3) ℝ) (hR : IsUnit R)
    (Z : Fin 3 → Fin 3 → ℝ) (hatom : ∀ c, D.atom c = Rᵀ *ᵥ frameChartRow frame slot scale Z c)
    (C : Finset (Fin 6)) :
    (subsetSum D C - 1).PosDef ↔ (frameChartGap frame slot coef C Z).PosDef := by
  rw [subsetSum_sub_one_eq_frameChartGap frame slot coef scale hscale D huniform R Z hatom C]
  have hconj : (Rᵀ * frameChartGap frame slot coef C Z * R).PosDef
      ↔ (frameChartGap frame slot coef C Z).PosDef := by
    have := Matrix.IsUnit.posDef_star_left_conjugate_iff
      (x := frameChartGap frame slot coef C Z) hR
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  rw [← hconj]
  constructor
  · intro h
    have := h.smul (a := (6 : ℝ)) (by norm_num)
    rwa [smul_smul, show (6 : ℝ) * (1 / 6) = 1 by norm_num, one_smul] at this
  · intro h
    exact h.smul (by norm_num)

/-- The frame matrix of a design: the three frame atoms, divided by their scales, as
rows. -/
noncomputable def frameMatrixOf (D : WeightedDesign 6 3) (scale : Fin 6 → ℝ)
    (frameAtom : Fin 3 → Fin 6) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a => (scale (frameAtom a))⁻¹ • D.atom (frameAtom a)

/-- **The chart point of a design**: every non-frame atom read in the frame of the
frame atoms, divided by its scale. -/
noncomputable def frameChartOfDesign (scale : Fin 6 → ℝ) (frameAtom lightAtom : Fin 3 → Fin 6)
    (D : WeightedDesign 6 3) : Fin 3 → Fin 3 → ℝ :=
  fun a => (scale (lightAtom a))⁻¹
    • ((frameMatrixOf D scale frameAtom)ᵀ⁻¹ *ᵥ D.atom (lightAtom a))

/-- A frame atom is always its own chart row, whatever the chart point. -/
theorem atom_eq_frameChartRow_of_frame (scale : Fin 6 → ℝ) (frameAtom : Fin 3 → Fin 6)
    (hframe : ∀ c, frame c = true → frameAtom (slot c) = c) (hscale : ∀ c, scale c ≠ 0)
    (D : WeightedDesign 6 3) (Z : Fin 3 → Fin 3 → ℝ) (c : Fin 6) (hc : frame c = true) :
    D.atom c = (frameMatrixOf D scale frameAtom)ᵀ *ᵥ frameChartRow frame slot scale Z c := by
  unfold frameChartRow
  simp only [hc, ↓reduceIte]
  rw [Matrix.mulVec_smul, transpose_mulVec_axisVecThree]
  change D.atom c = scale c • ((scale (frameAtom (slot c)))⁻¹ • D.atom (frameAtom (slot c)))
  rw [hframe c hc, smul_smul, mul_inv_cancel₀ (hscale c), one_smul]

/-- **Every uniform design with an invertible frame is a chart point.** -/
theorem atom_eq_frameChartRow_of_isUnit (scale : Fin 6 → ℝ) (frameAtom lightAtom : Fin 3 → Fin 6)
    (hframe : ∀ c, frame c = true → frameAtom (slot c) = c)
    (hlight : ∀ c, frame c = false → lightAtom (slot c) = c)
    (hscale : ∀ c, scale c ≠ 0) (D : WeightedDesign 6 3)
    (hR : IsUnit (frameMatrixOf D scale frameAtom)) (c : Fin 6) :
    D.atom c = (frameMatrixOf D scale frameAtom)ᵀ
      *ᵥ frameChartRow frame slot scale (frameChartOfDesign scale frameAtom lightAtom D) c := by
  cases hc : frame c
  · have hdet : IsUnit (frameMatrixOf D scale frameAtom)ᵀ.det := by
      rw [Matrix.det_transpose]
      exact (Matrix.isUnit_iff_isUnit_det _).mp hR
    have hinv : (frameMatrixOf D scale frameAtom)ᵀ * (frameMatrixOf D scale frameAtom)ᵀ⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ hdet
    unfold frameChartRow
    simp only [hc, Bool.false_eq_true, ↓reduceIte, frameChartOfDesign, hlight c hc]
    rw [smul_smul, mul_inv_cancel₀ (hscale c), one_smul, Matrix.mulVec_mulVec, hinv,
      Matrix.one_mulVec]
  · exact atom_eq_frameChartRow_of_frame frame slot scale frameAtom hframe hscale D _ c hc

end FrameChart

/-! ### The certificate theorem -/

section Certificate

/-- **THE LOCAL DOMINATION CERTIFICATE.**  A finite family of symmetric `3 × 3` gap
functions on the chart, each expanded exactly at `Z₀` as a tight gap `G k` plus a
linear part and a quadratic part, has a member that is positive semidefinite near
`Z₀`, with determinant growing at least linearly and positive definite off `Z₀`, if:

* the tight gaps have determinant zero, trace at least `t₀ > 0` and second
  invariant at least `s₀ > 0`,
* the first-order forms `F k` are the linear parts of the determinants,
* the forms carry a positive stress and have full rank. -/
theorem local_domination_of_gapCertificate {n : ℕ} [NeZero n]
    (Gap : Fin n → (Fin 3 → Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (Z₀ : Fin 3 → Fin 3 → ℝ) (G : Fin n → Matrix (Fin 3) (Fin 3) ℝ)
    (Lin Quad : Fin n → (Fin 3 → Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (F : Fin n → (Fin 3 → Fin 3 → ℝ) →ₗ[ℝ] ℝ) (μ : Fin n → ℝ) (A B Γ t₀ s₀ : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hexpand : ∀ k H, Gap k (Z₀ + H) = G k + (Lin k H + Quad k H))
    (hsymm : ∀ k Z, (Gap k Z)ᵀ = Gap k Z)
    (hLin : ∀ k H i j, |Lin k H i j| ≤ A * ‖H‖)
    (hQuad : ∀ k H i j, |Quad k H i j| ≤ B * ‖H‖ ^ 2)
    (hG : ∀ k i j, |G k i j| ≤ Γ) (hdet : ∀ k, (G k).det = 0)
    (htrace : ∀ k, t₀ ≤ G k 0 0 + G k 1 1 + G k 2 2) (ht₀ : 0 < t₀)
    (hsecond : ∀ k, s₀ ≤ secondInvariantThree (G k)) (hs₀ : 0 < s₀)
    (hform : ∀ k H, detLinearThree (G k) (Lin k H) = F k H)
    (hμ : ∀ k, 0 < μ k) (hstress : ∀ H, ∑ k, μ k * F k H = 0)
    (hspan : ∀ H, (∀ k, F k H = 0) → H = 0) :
    ∃ c : ℝ, 0 < c ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ H : Fin 3 → Fin 3 → ℝ, ‖H‖ < δ →
      ∃ k : Fin n, c * ‖H‖ ≤ (Gap k (Z₀ + H)).det ∧ (Gap k (Z₀ + H)).PosSemidef ∧
        (H ≠ 0 → (Gap k (Z₀ + H)).PosDef) := by
  have hΓ : 0 ≤ Γ := le_trans (abs_nonneg _) (hG 0 0 0)
  set Aq := A + B with hAqdef
  have hAq : 0 ≤ Aq := by positivity
  -- the increment bound on the unit ball
  have hE : ∀ k H, ‖H‖ ≤ 1 → ∀ i j, |(Lin k H + Quad k H) i j| ≤ Aq * ‖H‖ := by
    intro k H hH i j
    have hn := norm_nonneg H
    have hsq : ‖H‖ ^ 2 ≤ ‖H‖ := by nlinarith
    rw [Matrix.add_apply]
    have := abs_add_le (Lin k H i j) (Quad k H i j)
    have h1 := hLin k H i j
    have h2 := hQuad k H i j
    have h3 : B * ‖H‖ ^ 2 ≤ B * ‖H‖ := mul_le_mul_of_nonneg_left hsq hB
    rw [hAqdef]
    linarith
  set K := 6 * (3 * Γ * Aq ^ 2 + Aq ^ 3) + 18 * Γ ^ 2 * B with hK
  have hrem : ∀ k H, ‖H‖ ≤ 1 →
      |(Gap k (Z₀ + H)).det - LinearMap.toContinuousLinearMap (F k) H| ≤ K * ‖H‖ ^ 2 := by
    intro k H hH
    rw [LinearMap.coe_toContinuousLinearMap', hexpand]
    have hn := norm_nonneg H
    have r1 := abs_det_add_sub_detLinearThree_le (G k) (Lin k H + Quad k H) (hG k) (hE k H hH)
    have r2 := abs_detLinearThree_le (G k) (Quad k H) (hG k) (hQuad k H)
    have hsplit : detLinearThree (G k) (Lin k H + Quad k H)
        = F k H + detLinearThree (G k) (Quad k H) := by
      rw [detLinearThree_add, hform]
    rw [hsplit, hdet k] at r1
    have hident : (G k + (Lin k H + Quad k H)).det - F k H
        = ((G k + (Lin k H + Quad k H)).det - 0 - (F k H + detLinearThree (G k) (Quad k H)))
          + detLinearThree (G k) (Quad k H) := by ring
    rw [hident]
    have hsum := abs_add_le ((G k + (Lin k H + Quad k H)).det - 0
      - (F k H + detLinearThree (G k) (Quad k H))) (detLinearThree (G k) (Quad k H))
    have hcube : ‖H‖ ^ 3 ≤ ‖H‖ ^ 2 := by
      have : ‖H‖ ^ 3 = ‖H‖ ^ 2 * ‖H‖ := by ring
      rw [this]
      exact mul_le_of_le_one_right (by positivity) hH
    have e1 : 6 * (3 * Γ * (Aq * ‖H‖) ^ 2 + (Aq * ‖H‖) ^ 3)
        ≤ 6 * (3 * Γ * Aq ^ 2 + Aq ^ 3) * ‖H‖ ^ 2 := by
      have hA3 : 0 ≤ Aq ^ 3 := by positivity
      have : Aq ^ 3 * ‖H‖ ^ 3 ≤ Aq ^ 3 * ‖H‖ ^ 2 := mul_le_mul_of_nonneg_left hcube hA3
      nlinarith
    have e2 : 18 * Γ ^ 2 * (B * ‖H‖ ^ 2) = 18 * Γ ^ 2 * B * ‖H‖ ^ 2 := by ring
    rw [hK]
    nlinarith
  obtain ⟨c, hc, δ, hδ, hgrow⟩ :=
    exists_linearGrowth_of_positiveStress_of_quadraticRemainder
      (E := Fin 3 → Fin 3 → ℝ) (ι := Fin n)
      (fun k Z => (Gap k Z).det) (fun k => LinearMap.toContinuousLinearMap (F k)) Z₀ K 1
      one_pos (fun k H hH => hrem k H hH) μ hμ
      (fun H => by simpa using hstress H) (fun H h => hspan H fun k => by simpa using h k)
  set m := min 1 (min (s₀ / (12 * Γ + 6)) (t₀ / 6)) with hm
  have hmpos : 0 < m := lt_min one_pos (lt_min (by positivity) (by positivity))
  set ρ := min 1 (m / (Aq + 1)) with hρ
  have hρpos : 0 < ρ := lt_min one_pos (by positivity)
  refine ⟨c, hc, min δ ρ, lt_min hδ hρpos, fun H hH => ?_⟩
  obtain ⟨k, hk⟩ := hgrow H (lt_of_lt_of_le hH (min_le_left _ _))
  refine ⟨k, hk, ?_⟩
  have hn := norm_nonneg H
  have hHρ : ‖H‖ ≤ ρ := le_of_lt (lt_of_lt_of_le hH (min_le_right _ _))
  have hone : ‖H‖ ≤ 1 := le_trans hHρ (min_le_left _ _)
  have hHm : ‖H‖ ≤ m / (Aq + 1) := le_trans hHρ (min_le_right _ _)
  set ε := Aq * ‖H‖ with hε
  have hεm : ε ≤ m := by
    have h1 : Aq * ‖H‖ ≤ Aq * (m / (Aq + 1)) := mul_le_mul_of_nonneg_left hHm hAq
    have h2 : Aq * (m / (Aq + 1)) ≤ m := by
      rw [mul_div_assoc']
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  have hεone : ε ≤ 1 := le_trans hεm (min_le_left _ _)
  have hεs : ε ≤ s₀ / (12 * Γ + 6) := le_trans hεm (le_trans (min_le_right _ _) (min_le_left _ _))
  have hεt : ε ≤ t₀ / 6 := le_trans hεm (le_trans (min_le_right _ _) (min_le_right _ _))
  have hε0 : 0 ≤ ε := by positivity
  have hEk := hE k H hone
  have hsymmk := hsymm k (Z₀ + H)
  have htr := trace_perturb_ge (G k) (Lin k H + Quad k H) hEk
  have hsec := secondInvariantThree_perturb_ge (G k) (Lin k H + Quad k H) (hG k) hEk
  have ht := htrace k
  have hs := hsecond k
  have htrace' : 0 ≤ (Gap k (Z₀ + H)) 0 0 + (Gap k (Z₀ + H)) 1 1 + (Gap k (Z₀ + H)) 2 2 := by
    rw [hexpand]
    have : 3 * ε ≤ t₀ / 2 := by linarith
    linarith
  have hsecond' : 0 ≤ secondInvariantThree (Gap k (Z₀ + H)) := by
    rw [hexpand]
    have hq : ε ^ 2 ≤ ε := by nlinarith
    have hb : 6 * (2 * Γ * ε + ε ^ 2) ≤ 6 * (2 * Γ + 1) * ε := by nlinarith
    have hc6 : 6 * (2 * Γ + 1) * ε ≤ s₀ := by
      have h12 : 0 < 12 * Γ + 6 := by positivity
      rw [le_div_iff₀ h12] at hεs
      nlinarith
    linarith
  refine ⟨posSemidef_three_of_invariants hsymmk htrace' hsecond' (le_trans (by positivity) hk),
    fun hne => posDef_three_of_invariants hsymmk htrace' hsecond' ?_⟩
  exact lt_of_lt_of_le (mul_pos hc (norm_pos_iff.mpr hne)) hk

/-- **Local domination at uniform weight from a frame certificate.**  A certificate in
a frame chart gives a radius `δ` such that every uniform design with an invertible
frame and chart point within `δ` of the base point has a dominating triple, strictly
off the base point. -/
theorem uniform_local_domination_of_frameCertificate
    (frame : Fin 6 → Bool) (slot : Fin 6 → Fin 3) (coef scale : Fin 6 → ℝ)
    (frameAtom lightAtom : Fin 3 → Fin 6)
    (hframe : ∀ c, frame c = true → frameAtom (slot c) = c)
    (hlight : ∀ c, frame c = false → lightAtom (slot c) = c)
    (hscaleSq : ∀ c, scale c ^ 2 = coef c) (hscaleNe : ∀ c, scale c ≠ 0)
    {n : ℕ} (T : Fin n → Finset (Fin 6)) (hcard : ∀ k, (T k).card = 3)
    (Z₀ : Fin 3 → Fin 3 → ℝ)
    (hcert : ∃ c : ℝ, 0 < c ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ H : Fin 3 → Fin 3 → ℝ, ‖H‖ < δ →
      ∃ k : Fin n, c * ‖H‖ ≤ (frameChartGap frame slot coef (T k) (Z₀ + H)).det ∧
        (frameChartGap frame slot coef (T k) (Z₀ + H)).PosSemidef ∧
        (H ≠ 0 → (frameChartGap frame slot coef (T k) (Z₀ + H)).PosDef)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ D : WeightedDesign 6 3, (∀ c, D.weight c = 1 / 6) →
      IsUnit (frameMatrixOf D scale frameAtom) →
      ‖frameChartOfDesign scale frameAtom lightAtom D - Z₀‖ < δ →
        ∃ C : Finset (Fin 6), C.card = 3 ∧ Dominates D C ∧
          (frameChartOfDesign scale frameAtom lightAtom D ≠ Z₀ → (subsetSum D C - 1).PosDef) := by
  obtain ⟨_c, _hc, δ, hδ, hlocal⟩ := hcert
  refine ⟨δ, hδ, fun D huniform hR hZ => ?_⟩
  set Z := frameChartOfDesign scale frameAtom lightAtom D with hZdef
  have hatom := atom_eq_frameChartRow_of_isUnit frame slot scale frameAtom lightAtom hframe
    hlight hscaleNe D hR
  obtain ⟨k, _hgrow, hpsd, hpd⟩ := hlocal (Z - Z₀) hZ
  rw [add_sub_cancel] at hpsd hpd
  refine ⟨T k, hcard k,
    (dominates_iff_posSemidef_frameChartGap frame slot coef scale hscaleSq D huniform _ hR Z
      hatom _).mpr hpsd, fun hne => ?_⟩
  exact (posDef_iff_posDef_frameChartGap frame slot coef scale hscaleSq D huniform _ hR Z
    hatom _).mpr (hpd (sub_ne_zero.mpr hne))

end Certificate

/-! ## Part D: the instance at the uniform split tie of type C -/

section TieC

/-- A linear form on the chart from a coefficient array. -/
def chartCoeffForm (coeff : Fin 3 → Fin 3 → ℝ) : (Fin 3 → Fin 3 → ℝ) →ₗ[ℝ] ℝ where
  toFun H := ∑ a, ∑ b, coeff a b * H a b
  map_add' H H' := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' t H := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring

/-- The frame atoms of tie C: the heavy atoms `0, 2, 4` sit at the three axes. -/
def tieCFrame : Fin 6 → Bool := ![true, false, true, false, true, false]

/-- The axis of a heavy atom, the chart row of a light atom. -/
def tieCSlot : Fin 6 → Fin 3 := ![0, 0, 1, 1, 2, 2]

/-- The outer-product coefficients: a light atom sits at `(√5/3) z`. -/
noncomputable def tieCCoef : Fin 6 → ℝ := ![1, 5 / 9, 1, 5 / 9, 1, 5 / 9]

/-- The scales of the light atoms. -/
noncomputable def tieCScale : Fin 6 → ℝ :=
  ![1, Real.sqrt 5 / 3, 1, Real.sqrt 5 / 3, 1, Real.sqrt 5 / 3]

/-- The frame atoms in axis order, and the light atoms in chart-row order. -/
def tieCFrameAtom : Fin 3 → Fin 6 := ![0, 2, 4]

def tieCLightAtom : Fin 3 → Fin 6 := ![1, 3, 5]

/-- **The chart point of tie C.**  Rows are the three light atoms `1, 3, 5`, scaled by
`3/√5`.  All three rows lie on the line of `w = (1, -1, 1)`. -/
noncomputable def tieCChartBase : Fin 3 → Fin 3 → ℝ := ![![-1, 1, -1], ![1, -1, 1], ![1, -1, 1]]

/-- **The ten tight triples of tie C**: the heavy triple `{0, 2, 4}` and the nine
triples with two heavy atoms and one light atom. -/
def tieCTight : Fin 10 → Finset (Fin 6) :=
  ![{0, 1, 2}, {0, 1, 4}, {0, 2, 3}, {0, 2, 4}, {0, 2, 5}, {0, 3, 4}, {0, 4, 5},
    {1, 2, 4}, {2, 3, 4}, {2, 4, 5}]

theorem tieCTight_card (k : Fin 10) : (tieCTight k).card = 3 := by
  fin_cases k <;> rfl

/-- The outer product of a light chart row at tie C.  All three light rows lie on
the line of `w = (1, -1, 1)`, so all three outer products agree. -/
noncomputable def tieCLightBase : Matrix (Fin 3) (Fin 3) ℝ :=
  !![5 / 9, -(5 / 9), 5 / 9; -(5 / 9), 5 / 9, -(5 / 9); 5 / 9, -(5 / 9), 5 / 9]

/-- **The six chart outer products at tie C.** -/
theorem tieCChartOuter_base (c : Fin 6) :
    frameChartOuter tieCFrame tieCSlot tieCCoef tieCChartBase c
      = ![axisOuterThree 0, tieCLightBase, axisOuterThree 1, tieCLightBase,
          axisOuterThree 2, tieCLightBase] c := by
  fin_cases c <;> ext i j <;> fin_cases i <;> fin_cases j <;>
  simp only [frameChartOuter, tieCFrame, tieCSlot, tieCCoef, tieCChartBase, tieCLightBase,
    axisOuterThree, Matrix.cons_val, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul,
    Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val',
    Matrix.empty_val', Matrix.cons_val_fin_one, Bool.false_eq_true, ↓reduceIte] <;>
  norm_num [Fin.ext_iff]

/-- The gap of a mixed tight triple whose missing heavy atom sits at axis `2`. -/
noncomputable def tieCMixedGapTwo : Matrix (Fin 3) (Fin 3) ℝ :=
  !![20 / 3, -(5 / 3), 5 / 3; -(5 / 3), 20 / 3, -(5 / 3); 5 / 3, -(5 / 3), 2 / 3]

/-- The gap of a mixed tight triple whose missing heavy atom sits at axis `1`. -/
noncomputable def tieCMixedGapOne : Matrix (Fin 3) (Fin 3) ℝ :=
  !![20 / 3, -(5 / 3), 5 / 3; -(5 / 3), 2 / 3, -(5 / 3); 5 / 3, -(5 / 3), 20 / 3]

/-- The gap of a mixed tight triple whose missing heavy atom sits at axis `0`. -/
noncomputable def tieCMixedGapZero : Matrix (Fin 3) (Fin 3) ℝ :=
  !![2 / 3, -(5 / 3), 5 / 3; -(5 / 3), 20 / 3, -(5 / 3); 5 / 3, -(5 / 3), 20 / 3]

/-- The gap of the heavy triple `{0, 2, 4}`. -/
noncomputable def tieCHeavyGap : Matrix (Fin 3) (Fin 3) ℝ :=
  !![10 / 3, 5 / 3, -(5 / 3); 5 / 3, 10 / 3, 5 / 3; -(5 / 3), 5 / 3, 10 / 3]

/-- **The ten tight gaps at tie C**, as exact rational matrices. -/
noncomputable def tieCBaseGap : Fin 10 → Matrix (Fin 3) (Fin 3) ℝ :=
  ![tieCMixedGapTwo, tieCMixedGapOne, tieCMixedGapTwo, tieCHeavyGap, tieCMixedGapTwo,
    tieCMixedGapOne, tieCMixedGapOne, tieCMixedGapZero, tieCMixedGapZero, tieCMixedGapZero]

theorem tieCChartGap_base (k : Fin 10) :
    frameChartGap tieCFrame tieCSlot tieCCoef (tieCTight k) tieCChartBase = tieCBaseGap k := by
  unfold frameChartGap
  simp only [tieCChartOuter_base]
  fin_cases k <;>
  simp only [tieCTight, tieCBaseGap, Matrix.cons_val, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk] <;>
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    Fin.sum_univ_six] <;>
  ext i j <;> fin_cases i <;> fin_cases j <;>
  simp only [Matrix.cons_val, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
    axisOuterThree, tieCLightBase, tieCMixedGapTwo, tieCMixedGapOne, tieCMixedGapZero,
    tieCHeavyGap, Matrix.of_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one] <;> norm_num [Fin.ext_iff]

/-! ### The invariants of the ten tight gaps -/

theorem tieCBaseGap_det (k : Fin 10) : (tieCBaseGap k).det = 0 := by
  fin_cases k <;>
  simp only [tieCBaseGap, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    tieCMixedGapTwo, tieCMixedGapOne, tieCMixedGapZero, tieCHeavyGap, Matrix.det_fin_three,
    Matrix.of_apply, Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one] <;> norm_num

theorem tieCBaseGap_trace_ge (k : Fin 10) :
    10 ≤ tieCBaseGap k 0 0 + tieCBaseGap k 1 1 + tieCBaseGap k 2 2 := by
  fin_cases k <;>
  simp only [tieCBaseGap, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    tieCMixedGapTwo, tieCMixedGapOne, tieCMixedGapZero, tieCHeavyGap,
    Matrix.of_apply, Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one] <;> norm_num

theorem tieCBaseGap_secondInvariant_ge (k : Fin 10) :
    25 ≤ secondInvariantThree (tieCBaseGap k) := by
  fin_cases k <;>
  simp only [secondInvariantThree, tieCBaseGap, Matrix.cons_val, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk, tieCMixedGapTwo, tieCMixedGapOne, tieCMixedGapZero, tieCHeavyGap,
    Matrix.of_apply, Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one] <;> norm_num

theorem abs_tieCBaseGap_le (k : Fin 10) (i j : Fin 3) : |tieCBaseGap k i j| ≤ 7 := by
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
  simp only [tieCBaseGap, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    tieCMixedGapTwo, tieCMixedGapOne, tieCMixedGapZero, tieCHeavyGap,
    Matrix.of_apply, Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one] <;>
  norm_num [abs_le]

/-! ### The ten first-order forms -/

/-- The integer coefficient arrays of the ten tight forms, in units of `50/9`.  Row `a`
is the light chart row `a`, column `b` the coordinate. -/
noncomputable def tieCFormInt : Fin 10 → Fin 3 → Fin 3 → ℝ :=
  ![![![5, (-5), (-25)], ![1, (-1), (-5)], ![1, (-1), (-5)]],
    ![![5, 25, 5], ![1, 5, 1], ![1, 5, 1]],
    ![![(-1), 1, 5], ![(-5), 5, 25], ![1, (-1), (-5)]],
    ![![5, (-5), 5], ![(-5), 5, (-5)], ![(-5), 5, (-5)]],
    ![![(-1), 1, 5], ![1, (-1), (-5)], ![(-5), 5, 25]],
    ![![(-1), (-5), (-1)], ![(-5), (-25), (-5)], ![1, 5, 1]],
    ![![(-1), (-5), (-1)], ![1, 5, 1], ![(-5), (-25), (-5)]],
    ![![(-25), (-5), 5], ![(-5), (-1), 1], ![(-5), (-1), 1]],
    ![![5, 1, (-1)], ![25, 5, (-5)], ![(-5), (-1), 1]],
    ![![5, 1, (-1)], ![(-5), (-1), 1], ![25, 5, (-5)]]]

/-- **The first-order form of the tight triple `k`**, in exact rational arithmetic. -/
noncomputable def tieCForm (k : Fin 10) : (Fin 3 → Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
  (50 / 9 : ℝ) • chartCoeffForm (tieCFormInt k)

theorem tieCForm_apply (k : Fin 10) (H : Fin 3 → Fin 3 → ℝ) :
    tieCForm k H = 50 / 9 * ∑ a, ∑ b, tieCFormInt k a b * H a b := rfl

/-- **The forms are the linear parts of the determinants.** -/
theorem detLinearThree_tieCGapLinear (k : Fin 10) (H : Fin 3 → Fin 3 → ℝ) :
    detLinearThree (tieCBaseGap k)
      (frameGapLinear tieCFrame tieCSlot tieCCoef tieCChartBase (tieCTight k) H)
      = tieCForm k H := by
  rw [tieCForm_apply]
  unfold frameGapLinear
  fin_cases k <;>
  simp only [tieCTight, tieCBaseGap, tieCFormInt, Matrix.cons_val, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk] <;>
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    Fin.sum_univ_six] <;>
  simp only [detLinearThree, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
    frameChartLinear, tieCFrame, tieCSlot, tieCCoef, tieCChartBase, tieCMixedGapTwo,
    tieCMixedGapOne, tieCMixedGapZero, tieCHeavyGap, Matrix.of_apply, smul_eq_mul,
    vecMulVec_apply, Matrix.zero_apply, Matrix.cons_val,
    Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one,
    Fin.sum_univ_three, Bool.false_eq_true, ↓reduceIte] <;> ring

/-- The unique positive stress of tie C: `5/54` at the nine mixed triples and `1/6` at
the heavy triple. -/
noncomputable def tieCStress : Fin 10 → ℝ :=
  ![5 / 54, 5 / 54, 5 / 54, 1 / 6, 5 / 54, 5 / 54, 5 / 54, 5 / 54, 5 / 54, 5 / 54]

theorem tieCStress_pos (k : Fin 10) : 0 < tieCStress k := by
  fin_cases k <;>
  simp only [tieCStress, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
  norm_num

/-- **The positive stress of tie C**: the stress-weighted sum of the ten forms is zero. -/
theorem sum_tieCStress_mul_tieCForm (H : Fin 3 → Fin 3 → ℝ) :
    ∑ k, tieCStress k * tieCForm k H = 0 := by
  simp only [tieCForm_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, tieCStress, tieCFormInt,
    Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_succ, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- **The ten forms have full rank nine**: a chart vector on which all ten vanish is
zero.  Each coordinate is an explicit rational combination of the forms. -/
theorem tieCForm_eq_zero_imp (H : Fin 3 → Fin 3 → ℝ) (hzero : ∀ k, tieCForm k H = 0) :
    H = 0 := by
  have h0 := hzero 0; have h1 := hzero 1; have h2 := hzero 2; have h3 := hzero 3
  have h4 := hzero 4; have h5 := hzero 5; have h6 := hzero 6; have h7 := hzero 7
  have h8 := hzero 8; have h9 := hzero 9
  simp only [tieCForm_apply, tieCFormInt, Matrix.cons_val,
    Fin.sum_univ_three, Matrix.cons_val', Matrix.empty_val',
    Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.vecHead] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  ext a b
  fin_cases a <;> fin_cases b <;> simp only [Pi.zero_apply, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk]
  · linear_combination (-1/1700 : ℝ) * h0 + (-1/1700 : ℝ) * h1 + (11/10200 : ℝ) * h2 + (1/340 : ℝ) * h3 + (11/10200 : ℝ) * h4 + (11/10200 : ℝ) * h5 + (11/10200 : ℝ) * h6 + (-37/5100 : ℝ) * h7 + (-1/1700 : ℝ) * h8 + (-1/1700 : ℝ) * h9
  · linear_combination (1/1700 : ℝ) * h0 + (37/5100 : ℝ) * h1 + (-11/10200 : ℝ) * h2 + (-1/340 : ℝ) * h3 + (-11/10200 : ℝ) * h4 + (1/1700 : ℝ) * h5 + (1/1700 : ℝ) * h6 + (1/1700 : ℝ) * h7 + (-11/10200 : ℝ) * h8 + (-11/10200 : ℝ) * h9
  · linear_combination (-37/5100 : ℝ) * h0 + (-1/1700 : ℝ) * h1 + (-1/1700 : ℝ) * h2 + (1/340 : ℝ) * h3 + (-1/1700 : ℝ) * h4 + (11/10200 : ℝ) * h5 + (11/10200 : ℝ) * h6 + (-1/1700 : ℝ) * h7 + (11/10200 : ℝ) * h8 + (11/10200 : ℝ) * h9
  · linear_combination (-11/10200 : ℝ) * h0 + (-11/10200 : ℝ) * h1 + (1/1700 : ℝ) * h2 + (-1/340 : ℝ) * h3 + (-11/10200 : ℝ) * h4 + (1/1700 : ℝ) * h5 + (-11/10200 : ℝ) * h6 + (1/1700 : ℝ) * h7 + (37/5100 : ℝ) * h8 + (1/1700 : ℝ) * h9
  · linear_combination (11/10200 : ℝ) * h0 + (-1/1700 : ℝ) * h1 + (-1/1700 : ℝ) * h2 + (1/340 : ℝ) * h3 + (11/10200 : ℝ) * h4 + (-37/5100 : ℝ) * h5 + (-1/1700 : ℝ) * h6 + (11/10200 : ℝ) * h7 + (-1/1700 : ℝ) * h8 + (11/10200 : ℝ) * h9
  · linear_combination (1/1700 : ℝ) * h0 + (-11/10200 : ℝ) * h1 + (37/5100 : ℝ) * h2 + (-1/340 : ℝ) * h3 + (1/1700 : ℝ) * h4 + (1/1700 : ℝ) * h5 + (-11/10200 : ℝ) * h6 + (-11/10200 : ℝ) * h7 + (1/1700 : ℝ) * h8 + (-11/10200 : ℝ) * h9
  · linear_combination (-11/10200 : ℝ) * h0 + (-11/10200 : ℝ) * h1 + (-11/10200 : ℝ) * h2 + (-1/340 : ℝ) * h3 + (1/1700 : ℝ) * h4 + (-11/10200 : ℝ) * h5 + (1/1700 : ℝ) * h6 + (1/1700 : ℝ) * h7 + (1/1700 : ℝ) * h8 + (37/5100 : ℝ) * h9
  · linear_combination (11/10200 : ℝ) * h0 + (-1/1700 : ℝ) * h1 + (11/10200 : ℝ) * h2 + (1/340 : ℝ) * h3 + (-1/1700 : ℝ) * h4 + (-1/1700 : ℝ) * h5 + (-37/5100 : ℝ) * h6 + (11/10200 : ℝ) * h7 + (11/10200 : ℝ) * h8 + (-1/1700 : ℝ) * h9
  · linear_combination (1/1700 : ℝ) * h0 + (-11/10200 : ℝ) * h1 + (1/1700 : ℝ) * h2 + (-1/340 : ℝ) * h3 + (37/5100 : ℝ) * h4 + (-11/10200 : ℝ) * h5 + (1/1700 : ℝ) * h6 + (-11/10200 : ℝ) * h7 + (-11/10200 : ℝ) * h8 + (1/1700 : ℝ) * h9

theorem abs_tieCChartBase_le (a i : Fin 3) : |tieCChartBase a i| ≤ 1 := by
  fin_cases a <;> fin_cases i <;>
  simp only [tieCChartBase, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one] <;> norm_num

theorem abs_tieCCoef_le (c : Fin 6) : |tieCCoef c| ≤ 1 := by
  fin_cases c <;>
  simp only [tieCCoef, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
  norm_num

/-! ### The local theorem at tie C -/

/-- **THE LOCAL THEOREM AT TIE C.**  There are constants `c > 0` and `δ > 0` such that
every chart point within `δ` of tie C has a tight triple whose gap is positive
semidefinite with determinant at least `c ‖H‖`, and positive definite off the tie. -/
theorem tieC_chart_local_domination :
    ∃ c : ℝ, 0 < c ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ H : Fin 3 → Fin 3 → ℝ, ‖H‖ < δ →
      ∃ k : Fin 10,
        c * ‖H‖ ≤ (frameChartGap tieCFrame tieCSlot tieCCoef (tieCTight k)
          (tieCChartBase + H)).det ∧
        (frameChartGap tieCFrame tieCSlot tieCCoef (tieCTight k) (tieCChartBase + H)).PosSemidef ∧
        (H ≠ 0 →
          (frameChartGap tieCFrame tieCSlot tieCCoef (tieCTight k) (tieCChartBase + H)).PosDef) :=
  local_domination_of_gapCertificate
    (fun k => frameChartGap tieCFrame tieCSlot tieCCoef (tieCTight k)) tieCChartBase tieCBaseGap
    (fun k => frameGapLinear tieCFrame tieCSlot tieCCoef tieCChartBase (tieCTight k))
    (fun k => frameGapQuadratic tieCFrame tieCSlot tieCCoef (tieCTight k)) tieCForm tieCStress
    (84 * 1 * 1) (42 * 1) 7 10 25 (by norm_num) (by norm_num)
    (fun k H => by rw [frameChartGap_add, tieCChartGap_base])
    (fun k Z => frameChartGap_transpose _ _ _ _ _)
    (fun k H i j => abs_frameGapLinear_le _ _ _ abs_tieCCoef_le abs_tieCChartBase_le _ H i j)
    (fun k H i j => abs_frameGapQuadratic_le _ _ _ abs_tieCCoef_le _ H i j)
    abs_tieCBaseGap_le tieCBaseGap_det tieCBaseGap_trace_ge (by norm_num)
    tieCBaseGap_secondInvariant_ge (by norm_num) detLinearThree_tieCGapLinear tieCStress_pos
    sum_tieCStress_mul_tieCForm tieCForm_eq_zero_imp

theorem tieCScale_sq (c : Fin 6) : tieCScale c ^ 2 = tieCCoef c := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  fin_cases c <;>
  simp only [tieCScale, tieCCoef, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
  first | (rw [div_pow, h5]; norm_num) | norm_num

theorem tieCScale_ne_zero (c : Fin 6) : tieCScale c ≠ 0 := by
  fin_cases c <;>
  simp only [tieCScale, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
  norm_num

theorem tieCFrameAtom_slot (c : Fin 6) (hc : tieCFrame c = true) :
    tieCFrameAtom (tieCSlot c) = c := by
  fin_cases c <;> revert hc <;> decide

theorem tieCLightAtom_slot (c : Fin 6) (hc : tieCFrame c = false) :
    tieCLightAtom (tieCSlot c) = c := by
  fin_cases c <;> revert hc <;> decide

/-- **LOCAL GTZ AT TIE C, UNIFORM WEIGHT.**  There is `δ > 0` such that every uniform
`(6,3)` design whose heavy atoms `0, 2, 4` are independent and whose chart point lies
within `δ` of tie C has a dominating triple, strictly unless the chart point is tie C. -/
theorem tieC_uniform_local_domination :
    ∃ δ : ℝ, 0 < δ ∧ ∀ D : WeightedDesign 6 3, (∀ c, D.weight c = 1 / 6) →
      IsUnit (frameMatrixOf D tieCScale tieCFrameAtom) →
      ‖frameChartOfDesign tieCScale tieCFrameAtom tieCLightAtom D - tieCChartBase‖ < δ →
        ∃ C : Finset (Fin 6), C.card = 3 ∧ Dominates D C ∧
          (frameChartOfDesign tieCScale tieCFrameAtom tieCLightAtom D ≠ tieCChartBase →
            (subsetSum D C - 1).PosDef) :=
  uniform_local_domination_of_frameCertificate tieCFrame tieCSlot tieCCoef tieCScale
    tieCFrameAtom tieCLightAtom tieCFrameAtom_slot tieCLightAtom_slot tieCScale_sq
    tieCScale_ne_zero tieCTight tieCTight_card tieCChartBase tieC_chart_local_domination

/-! ### The anchor at tie C -/

theorem splitTieCDesign_frameMatrix_det : (frameMatrixOf splitTieCDesign tieCScale tieCFrameAtom).det = 6 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [Matrix.det_fin_three]
  simp only [frameMatrixOf, tieCFrameAtom, tieCScale, inv_one, one_smul, splitTieCDesign_atom,
    splitTieCAtom, Matrix.of_apply,
    Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.vecHead]
  linear_combination 2 * h3

theorem isUnit_splitTieCDesign_frameMatrix : IsUnit (frameMatrixOf splitTieCDesign tieCScale tieCFrameAtom) := by
  rw [Matrix.isUnit_iff_isUnit_det, splitTieCDesign_frameMatrix_det]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

/-- **The anchor**: the uniform tie of type C is the chart point `tieCChartBase`. -/
theorem splitTieCDesign_atom_eq_chartRow (c : Fin 6) :
    splitTieCDesign.atom c = (frameMatrixOf splitTieCDesign tieCScale tieCFrameAtom)ᵀ
      *ᵥ frameChartRow tieCFrame tieCSlot tieCScale tieCChartBase c := by
  have h35 : Real.sqrt 3 * Real.sqrt 5 = Real.sqrt 15 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  ext j
  fin_cases c <;> fin_cases j <;>
  simp only [splitTieCDesign_atom, splitTieCAtom, frameChartRow, tieCFrame, tieCSlot, tieCScale,
    tieCChartBase, frameMatrixOf, tieCFrameAtom, axisVecThree, inv_one,
    Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val',
    Matrix.empty_val', Matrix.cons_val_fin_one, Bool.false_eq_true, ↓reduceIte] <;>
  norm_num [Fin.ext_iff] <;>
  first
    | ring1
    | linear_combination (-(1 : ℝ) / 3) * h35
    | linear_combination ((1 : ℝ) / 3) * h35

/-- **The anchor is the tie itself.**  The uniform tie of type C is weakly dominated by
every one of the ten tight triples, read through the chart identity. -/
theorem splitTieCDesign_dominates_tieCTight (k : Fin 10) :
    Dominates splitTieCDesign (tieCTight k) := by
  refine (dominates_iff_posSemidef_frameChartGap tieCFrame tieCSlot tieCCoef tieCScale
    tieCScale_sq splitTieCDesign (fun _ => rfl) _ isUnit_splitTieCDesign_frameMatrix
    tieCChartBase splitTieCDesign_atom_eq_chartRow _).mpr ?_
  rw [tieCChartGap_base]
  exact posSemidef_three_of_invariants
    (by rw [← tieCChartGap_base, frameChartGap_transpose])
    (le_trans (by norm_num) (tieCBaseGap_trace_ge k))
    (le_trans (by norm_num) (tieCBaseGap_secondInvariant_ge k))
    (le_of_eq (tieCBaseGap_det k).symm)

end TieC

/-! ## Part E: the instance at the uniform split tie of type B -/

section TieB

/-- The frame atoms of tie B: the rim atoms `2, 3, 4` sit at the three axes. -/
def tieBFrame : Fin 6 → Bool := ![false, false, true, true, true, false]

/-- The axis of a frame atom, the chart row of any other atom. -/
def tieBSlot : Fin 6 → Fin 3 := ![0, 1, 0, 1, 2, 2]

/-- The outer-product coefficients: the apex atoms `0, 1` sit at `(√10/4) z`, the rim
atom `5` at `z`. -/
noncomputable def tieBCoef : Fin 6 → ℝ := ![5 / 8, 5 / 8, 1, 1, 1, 1]

/-- The scales of the non-frame atoms. -/
noncomputable def tieBScale : Fin 6 → ℝ := ![Real.sqrt 10 / 4, Real.sqrt 10 / 4, 1, 1, 1, 1]

/-- The frame atoms in axis order, and the other atoms in chart-row order. -/
def tieBFrameAtom : Fin 3 → Fin 6 := ![2, 3, 4]

def tieBLightAtom : Fin 3 → Fin 6 := ![0, 1, 5]

/-- **The chart point of tie B.**  The two apex rows lie on `(-1, 0, 1)`, the last rim
row is `(1, 1, -1)`. -/
noncomputable def tieBChartBase : Fin 3 → Fin 3 → ℝ := ![![-1, 0, 1], ![-1, 0, 1], ![1, 1, -1]]

/-- **The twelve tight triples of tie B.** -/
def tieBTight : Fin 12 → Finset (Fin 6) :=
  ![{0, 2, 3}, {0, 2, 5}, {0, 3, 4}, {0, 4, 5}, {1, 2, 3}, {1, 2, 5}, {1, 3, 4}, {1, 4, 5},
    {2, 3, 4}, {2, 3, 5}, {2, 4, 5}, {3, 4, 5}]

theorem tieBTight_card (k : Fin 12) : (tieBTight k).card = 3 := by
  fin_cases k <;> rfl

/-- The outer product of an apex chart row at tie B. -/
noncomputable def tieBApexBase : Matrix (Fin 3) (Fin 3) ℝ :=
  !![5 / 8, 0, -(5 / 8); 0, 0, 0; -(5 / 8), 0, 5 / 8]

/-- The outer product of the last rim chart row at tie B. -/
noncomputable def tieBRimBase : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 1, -1; 1, 1, -1; -1, -1, 1]

/-- **The six chart outer products at tie B.** -/
theorem tieBChartOuter_base (c : Fin 6) :
    frameChartOuter tieBFrame tieBSlot tieBCoef tieBChartBase c
      = ![tieBApexBase, tieBApexBase, axisOuterThree 0, axisOuterThree 1, axisOuterThree 2,
          tieBRimBase] c := by
  fin_cases c <;> ext i j <;> fin_cases i <;> fin_cases j <;>
  simp only [frameChartOuter, tieBFrame, tieBSlot, tieBCoef, tieBChartBase, tieBApexBase,
    tieBRimBase, axisOuterThree, Matrix.cons_val, Matrix.smul_apply, vecMulVec_apply,
    smul_eq_mul, Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val',
    Matrix.empty_val', Matrix.cons_val_fin_one, Bool.false_eq_true, ↓reduceIte] <;>
  norm_num [Fin.ext_iff]

noncomputable def tieBGapOne : Matrix (Fin 3) (Fin 3) ℝ :=
  !![13 / 2, -1, -(3 / 2); -1, 4, 1; -(3 / 2), 1, 1 / 2]

noncomputable def tieBGapTwo : Matrix (Fin 3) (Fin 3) ℝ :=
  !![25 / 2, 5, -(15 / 2); 5, 4, -5; -(15 / 2), -5, 13 / 2]

noncomputable def tieBGapThree : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 / 2, -1, -(3 / 2); -1, 4, 1; -(3 / 2), 1, 13 / 2]

noncomputable def tieBGapFour : Matrix (Fin 3) (Fin 3) ℝ :=
  !![13 / 2, 5, -(15 / 2); 5, 4, -5; -(15 / 2), -5, 25 / 2]

noncomputable def tieBGapFive : Matrix (Fin 3) (Fin 3) ℝ :=
  !![11 / 4, -1, 9 / 4; -1, 4, 1; 9 / 4, 1, 11 / 4]

noncomputable def tieBGapSix : Matrix (Fin 3) (Fin 3) ℝ :=
  !![35 / 4, 5, -(15 / 4); 5, 10, -5; -(15 / 4), -5, 11 / 4]

noncomputable def tieBGapSeven : Matrix (Fin 3) (Fin 3) ℝ :=
  !![35 / 4, 5, -(15 / 4); 5, 4, -5; -(15 / 4), -5, 35 / 4]

noncomputable def tieBGapEight : Matrix (Fin 3) (Fin 3) ℝ :=
  !![11 / 4, 5, -(15 / 4); 5, 10, -5; -(15 / 4), -5, 35 / 4]

/-- **The twelve tight gaps at tie B**, as exact rational matrices.  The apex pair
`{0, 1}` is parallel, so the first eight come in equal pairs. -/
noncomputable def tieBBaseGap : Fin 12 → Matrix (Fin 3) (Fin 3) ℝ :=
  ![tieBGapOne, tieBGapTwo, tieBGapThree, tieBGapFour, tieBGapOne, tieBGapTwo, tieBGapThree,
    tieBGapFour, tieBGapFive, tieBGapSix, tieBGapSeven, tieBGapEight]

theorem tieBChartGap_base (k : Fin 12) :
    frameChartGap tieBFrame tieBSlot tieBCoef (tieBTight k) tieBChartBase = tieBBaseGap k := by
  unfold frameChartGap
  simp only [tieBChartOuter_base]
  fin_cases k <;>
  simp only [tieBTight, tieBBaseGap, Matrix.cons_val, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk] <;>
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    Fin.sum_univ_six] <;>
  ext i j <;> fin_cases i <;> fin_cases j <;>
  simp only [Matrix.cons_val, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
    axisOuterThree, tieBApexBase, tieBRimBase, tieBGapOne, tieBGapTwo, tieBGapThree,
    tieBGapFour, tieBGapFive, tieBGapSix, tieBGapSeven, tieBGapEight, Matrix.of_apply,
    smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val',
    Matrix.empty_val', Matrix.cons_val_fin_one] <;> norm_num [Fin.ext_iff]

/-! ### The invariants of the twelve tight gaps -/

theorem tieBBaseGap_det (k : Fin 12) : (tieBBaseGap k).det = 0 := by
  fin_cases k <;>
  simp only [tieBBaseGap, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    tieBGapOne, tieBGapTwo, tieBGapThree, tieBGapFour, tieBGapFive, tieBGapSix, tieBGapSeven,
    tieBGapEight, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val',
    Matrix.empty_val', Matrix.cons_val_fin_one] <;> norm_num

theorem tieBBaseGap_trace_ge (k : Fin 12) :
    19 / 2 ≤ tieBBaseGap k 0 0 + tieBBaseGap k 1 1 + tieBBaseGap k 2 2 := by
  fin_cases k <;>
  simp only [tieBBaseGap, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    tieBGapOne, tieBGapTwo, tieBGapThree, tieBGapFour, tieBGapFive, tieBGapSix, tieBGapSeven,
    tieBGapEight, Matrix.of_apply, Matrix.cons_val', Matrix.empty_val',
    Matrix.cons_val_fin_one] <;> norm_num

theorem tieBBaseGap_secondInvariant_ge (k : Fin 12) :
    45 / 2 ≤ secondInvariantThree (tieBBaseGap k) := by
  fin_cases k <;>
  simp only [secondInvariantThree, tieBBaseGap, Matrix.cons_val, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk, tieBGapOne, tieBGapTwo, tieBGapThree, tieBGapFour, tieBGapFive,
    tieBGapSix, tieBGapSeven, tieBGapEight, Matrix.of_apply, Matrix.cons_val',
    Matrix.empty_val', Matrix.cons_val_fin_one] <;> norm_num

theorem abs_tieBBaseGap_le (k : Fin 12) (i j : Fin 3) : |tieBBaseGap k i j| ≤ 13 := by
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
  simp only [tieBBaseGap, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    tieBGapOne, tieBGapTwo, tieBGapThree, tieBGapFour, tieBGapFive, tieBGapSix, tieBGapSeven,
    tieBGapEight, Matrix.of_apply, Matrix.cons_val', Matrix.empty_val',
    Matrix.cons_val_fin_one] <;> norm_num [abs_le]

/-! ### The twelve first-order forms -/

/-- The integer coefficient arrays of the twelve tight forms, in units of `5/2`. -/
noncomputable def tieBFormInt : Fin 12 → Fin 3 → Fin 3 → ℝ :=
  ![![![10, (-10), 50], ![(-2), 2, (-10)], ![4, (-4), 20]],
    ![![10, 50, 50], ![(-2), (-10), (-10)], ![4, 20, 20]],
    ![![(-50), (-10), (-10)], ![10, 2, 2], ![(-20), (-4), (-4)]],
    ![![(-50), 50, (-10)], ![10, (-10), 2], ![(-20), 20, (-4)]],
    ![![(-2), 2, (-10)], ![10, (-10), 50], ![4, (-4), 20]],
    ![![(-2), (-10), (-10)], ![10, 50, 50], ![4, 20, 20]],
    ![![10, 2, 2], ![(-50), (-10), (-10)], ![(-20), (-4), (-4)]],
    ![![10, (-10), 2], ![(-50), 50, (-10)], ![(-20), 20, (-4)]],
    ![![10, 5, (-10)], ![10, 5, (-10)], ![(-20), (-10), 20]],
    ![![(-5), (-10), (-25)], ![(-5), (-10), (-25)], ![(-20), (-40), (-100)]],
    ![![10, (-25), (-10)], ![10, (-25), (-10)], ![(-20), 50, 20]],
    ![![25, (-10), 5], ![25, (-10), 5], ![100, (-40), 20]]]

/-- **The first-order form of the tight triple `k` at tie B.** -/
noncomputable def tieBForm (k : Fin 12) : (Fin 3 → Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
  (5 / 2 : ℝ) • chartCoeffForm (tieBFormInt k)

theorem tieBForm_apply (k : Fin 12) (H : Fin 3 → Fin 3 → ℝ) :
    tieBForm k H = 5 / 2 * ∑ a, ∑ b, tieBFormInt k a b * H a b := rfl

/-- **The forms are the linear parts of the determinants.** -/
theorem detLinearThree_tieBGapLinear (k : Fin 12) (H : Fin 3 → Fin 3 → ℝ) :
    detLinearThree (tieBBaseGap k)
      (frameGapLinear tieBFrame tieBSlot tieBCoef tieBChartBase (tieBTight k) H)
      = tieBForm k H := by
  rw [tieBForm_apply]
  unfold frameGapLinear
  fin_cases k <;>
  simp only [tieBTight, tieBBaseGap, tieBFormInt, Matrix.cons_val, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk] <;>
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    Fin.sum_univ_six] <;>
  simp only [detLinearThree, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
    frameChartLinear, tieBFrame, tieBSlot, tieBCoef, tieBChartBase, tieBGapOne, tieBGapTwo,
    tieBGapThree, tieBGapFour, tieBGapFive, tieBGapSix, tieBGapSeven, tieBGapEight,
    Matrix.of_apply, smul_eq_mul, vecMulVec_apply, Matrix.zero_apply, Matrix.cons_val,
    Matrix.cons_val', Matrix.empty_val',
    Matrix.cons_val_fin_one, Fin.sum_univ_three, Bool.false_eq_true, ↓reduceIte] <;> ring

/-- The positive stress of tie B: `5/72` at the eight triples through an apex atom and
`1/9` at the four rim triples. -/
noncomputable def tieBStress : Fin 12 → ℝ :=
  ![5 / 72, 5 / 72, 5 / 72, 5 / 72, 5 / 72, 5 / 72, 5 / 72, 5 / 72, 1 / 9, 1 / 9, 1 / 9, 1 / 9]

theorem tieBStress_pos (k : Fin 12) : 0 < tieBStress k := by
  fin_cases k <;>
  simp only [tieBStress, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
  norm_num

/-- **The positive stress of tie B.** -/
theorem sum_tieBStress_mul_tieBForm (H : Fin 3 → Fin 3 → ℝ) :
    ∑ k, tieBStress k * tieBForm k H = 0 := by
  simp only [tieBForm_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, tieBStress, tieBFormInt,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_succ, Matrix.tail_cons,
    Matrix.head_cons]
  ring

/-- **The twelve forms have full rank nine.** -/
theorem tieBForm_eq_zero_imp (H : Fin 3 → Fin 3 → ℝ) (hzero : ∀ k, tieBForm k H = 0) :
    H = 0 := by
  have h0 := hzero 0; have h1 := hzero 1; have h2 := hzero 2; have h3 := hzero 3
  have h4 := hzero 4; have h5 := hzero 5; have h6 := hzero 6; have h7 := hzero 7
  have h8 := hzero 8; have h9 := hzero 9; have h10 := hzero 10; have h11 := hzero 11
  simp only [tieBForm_apply, tieBFormInt, Matrix.cons_val, Fin.sum_univ_three,
    Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.vecHead]
    at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  ext a b
  fin_cases a <;> fin_cases b <;> simp only [Pi.zero_apply, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk]
  · linear_combination (-67 / 54720 : ℝ) * h0 + (17 / 10944 : ℝ) * h1 + (-59 / 10944 : ℝ) * h2 + (-143 / 54720 : ℝ) * h3 + (47 / 54720 : ℝ) * h4 + (47 / 54720 : ℝ) * h5 + (-29 / 54720 : ℝ) * h6 + (-29 / 54720 : ℝ) * h7 + (13 / 4275 : ℝ) * h8 + (47 / 34200 : ℝ) * h9 + (7 / 8550 : ℝ) * h10 + (-29 / 34200 : ℝ) * h11
  · linear_combination (-1 / 360 : ℝ) * h0 + (1 / 360 : ℝ) * h1 + (-1 / 360 : ℝ) * h2 + (1 / 360 : ℝ) * h3 + (1 / 450 : ℝ) * h8 + (-1 / 450 : ℝ) * h10
  · linear_combination (59 / 10944 : ℝ) * h0 + (143 / 54720 : ℝ) * h1 + (67 / 54720 : ℝ) * h2 + (-17 / 10944 : ℝ) * h3 + (29 / 54720 : ℝ) * h4 + (29 / 54720 : ℝ) * h5 + (-47 / 54720 : ℝ) * h6 + (-47 / 54720 : ℝ) * h7 + (-13 / 4275 : ℝ) * h8 + (29 / 34200 : ℝ) * h9 + (-7 / 8550 : ℝ) * h10 + (-47 / 34200 : ℝ) * h11
  · linear_combination (47 / 54720 : ℝ) * h0 + (47 / 54720 : ℝ) * h1 + (-29 / 54720 : ℝ) * h2 + (-29 / 54720 : ℝ) * h3 + (-67 / 54720 : ℝ) * h4 + (17 / 10944 : ℝ) * h5 + (-59 / 10944 : ℝ) * h6 + (-143 / 54720 : ℝ) * h7 + (13 / 4275 : ℝ) * h8 + (47 / 34200 : ℝ) * h9 + (7 / 8550 : ℝ) * h10 + (-29 / 34200 : ℝ) * h11
  · linear_combination (-1 / 360 : ℝ) * h4 + (1 / 360 : ℝ) * h5 + (-1 / 360 : ℝ) * h6 + (1 / 360 : ℝ) * h7 + (1 / 450 : ℝ) * h8 + (-1 / 450 : ℝ) * h10
  · linear_combination (29 / 54720 : ℝ) * h0 + (29 / 54720 : ℝ) * h1 + (-47 / 54720 : ℝ) * h2 + (-47 / 54720 : ℝ) * h3 + (59 / 10944 : ℝ) * h4 + (143 / 54720 : ℝ) * h5 + (67 / 54720 : ℝ) * h6 + (-17 / 10944 : ℝ) * h7 + (-13 / 4275 : ℝ) * h8 + (29 / 34200 : ℝ) * h9 + (-7 / 8550 : ℝ) * h10 + (-47 / 34200 : ℝ) * h11
  · linear_combination (-1 / 720 : ℝ) * h0 + (1 / 720 : ℝ) * h3 + (-1 / 720 : ℝ) * h4 + (1 / 720 : ℝ) * h7 + (-7 / 1800 : ℝ) * h8 + (-1 / 1800 : ℝ) * h9 + (1 / 1800 : ℝ) * h10 + (7 / 1800 : ℝ) * h11
  · linear_combination (-1 / 720 : ℝ) * h0 + (1 / 720 : ℝ) * h1 + (-1 / 720 : ℝ) * h2 + (1 / 720 : ℝ) * h3 + (-1 / 720 : ℝ) * h4 + (1 / 720 : ℝ) * h5 + (-1 / 720 : ℝ) * h6 + (1 / 720 : ℝ) * h7 + (-1 / 225 : ℝ) * h8 + (1 / 225 : ℝ) * h10
  · linear_combination (-1 / 720 : ℝ) * h1 + (1 / 720 : ℝ) * h2 + (-1 / 720 : ℝ) * h5 + (1 / 720 : ℝ) * h6 + (7 / 1800 : ℝ) * h8 + (-7 / 1800 : ℝ) * h9 + (-1 / 1800 : ℝ) * h10 + (1 / 1800 : ℝ) * h11

theorem abs_tieBChartBase_le (a i : Fin 3) : |tieBChartBase a i| ≤ 1 := by
  fin_cases a <;> fin_cases i <;>
  simp only [tieBChartBase, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one] <;> norm_num

theorem abs_tieBCoef_le (c : Fin 6) : |tieBCoef c| ≤ 1 := by
  fin_cases c <;>
  simp only [tieBCoef, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
  norm_num [abs_le]

/-! ### The local theorem at tie B -/

/-- **THE LOCAL THEOREM AT TIE B.**  Near the chart point of tie B some tight triple is
positive semidefinite with determinant at least `c ‖H‖`, positive definite off the tie. -/
theorem tieB_chart_local_domination :
    ∃ c : ℝ, 0 < c ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ H : Fin 3 → Fin 3 → ℝ, ‖H‖ < δ →
      ∃ k : Fin 12,
        c * ‖H‖ ≤ (frameChartGap tieBFrame tieBSlot tieBCoef (tieBTight k)
          (tieBChartBase + H)).det ∧
        (frameChartGap tieBFrame tieBSlot tieBCoef (tieBTight k) (tieBChartBase + H)).PosSemidef ∧
        (H ≠ 0 →
          (frameChartGap tieBFrame tieBSlot tieBCoef (tieBTight k) (tieBChartBase + H)).PosDef) :=
  local_domination_of_gapCertificate
    (fun k => frameChartGap tieBFrame tieBSlot tieBCoef (tieBTight k)) tieBChartBase tieBBaseGap
    (fun k => frameGapLinear tieBFrame tieBSlot tieBCoef tieBChartBase (tieBTight k))
    (fun k => frameGapQuadratic tieBFrame tieBSlot tieBCoef (tieBTight k)) tieBForm tieBStress
    (84 * 1 * 1) (42 * 1) 13 (19 / 2) (45 / 2) (by norm_num) (by norm_num)
    (fun k H => by rw [frameChartGap_add, tieBChartGap_base])
    (fun k Z => frameChartGap_transpose _ _ _ _ _)
    (fun k H i j => abs_frameGapLinear_le _ _ _ abs_tieBCoef_le abs_tieBChartBase_le _ H i j)
    (fun k H i j => abs_frameGapQuadratic_le _ _ _ abs_tieBCoef_le _ H i j)
    abs_tieBBaseGap_le tieBBaseGap_det tieBBaseGap_trace_ge (by norm_num)
    tieBBaseGap_secondInvariant_ge (by norm_num) detLinearThree_tieBGapLinear tieBStress_pos
    sum_tieBStress_mul_tieBForm tieBForm_eq_zero_imp

theorem tieBScale_sq (c : Fin 6) : tieBScale c ^ 2 = tieBCoef c := by
  have h10 : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  fin_cases c <;>
  simp only [tieBScale, tieBCoef, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
  first | (rw [div_pow, h10]; norm_num) | norm_num

theorem tieBScale_ne_zero (c : Fin 6) : tieBScale c ≠ 0 := by
  fin_cases c <;>
  simp only [tieBScale, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
  norm_num

theorem tieBFrameAtom_slot (c : Fin 6) (hc : tieBFrame c = true) :
    tieBFrameAtom (tieBSlot c) = c := by
  fin_cases c <;> revert hc <;> decide

theorem tieBLightAtom_slot (c : Fin 6) (hc : tieBFrame c = false) :
    tieBLightAtom (tieBSlot c) = c := by
  fin_cases c <;> revert hc <;> decide

/-- **LOCAL GTZ AT TIE B, UNIFORM WEIGHT.**  There is `δ > 0` such that every uniform
`(6,3)` design whose rim atoms `2, 3, 4` are independent and whose chart point lies
within `δ` of tie B has a dominating triple, strictly unless the chart point is tie B. -/
theorem tieB_uniform_local_domination :
    ∃ δ : ℝ, 0 < δ ∧ ∀ D : WeightedDesign 6 3, (∀ c, D.weight c = 1 / 6) →
      IsUnit (frameMatrixOf D tieBScale tieBFrameAtom) →
      ‖frameChartOfDesign tieBScale tieBFrameAtom tieBLightAtom D - tieBChartBase‖ < δ →
        ∃ C : Finset (Fin 6), C.card = 3 ∧ Dominates D C ∧
          (frameChartOfDesign tieBScale tieBFrameAtom tieBLightAtom D ≠ tieBChartBase →
            (subsetSum D C - 1).PosDef) :=
  uniform_local_domination_of_frameCertificate tieBFrame tieBSlot tieBCoef tieBScale
    tieBFrameAtom tieBLightAtom tieBFrameAtom_slot tieBLightAtom_slot tieBScale_sq
    tieBScale_ne_zero tieBTight tieBTight_card tieBChartBase tieB_chart_local_domination

/-! ### The anchor at tie B: `uniformTieDesign` -/

theorem uniformTieRimAxial_pos : 0 < uniformTieRimAxial := by
  unfold uniformTieRimAxial; positivity

theorem uniformTieDesign_frameMatrix_det :
    (frameMatrixOf uniformTieDesign tieBScale tieBFrameAtom).det = 6 * uniformTieRimAxial := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [Matrix.det_fin_three]
  simp only [frameMatrixOf, tieBFrameAtom, tieBScale, inv_one, one_smul, uniformTieDesign_atom,
    uniformTieClassOf,
    uniformTieParentAtom, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.vecHead]
  linear_combination (2 * uniformTieRimAxial) * h3

theorem isUnit_uniformTieDesign_frameMatrix :
    IsUnit (frameMatrixOf uniformTieDesign tieBScale tieBFrameAtom) := by
  rw [Matrix.isUnit_iff_isUnit_det, uniformTieDesign_frameMatrix_det]
  exact isUnit_iff_ne_zero.mpr (by have := uniformTieRimAxial_pos; positivity)

/-- `√10 · √(2/3) = 2 √(5/3)`: the apex atom is the chart row `(√10/4)(-1, 0, 1)`. -/
theorem sqrt_ten_mul_uniformTieRimAxial :
    Real.sqrt 10 * uniformTieRimAxial = 2 * uniformTieApexLength := by
  have hsq : (Real.sqrt 10 * uniformTieRimAxial) ^ 2 = (2 * uniformTieApexLength) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), uniformTieRimAxial_sq,
      uniformTieApexLength_sq]
    norm_num
  have hl : 0 ≤ Real.sqrt 10 * uniformTieRimAxial := by
    have := uniformTieRimAxial_pos; positivity
  have hr : 0 ≤ 2 * uniformTieApexLength := by
    unfold uniformTieApexLength; positivity
  exact (pow_left_inj₀ hl hr two_ne_zero).mp hsq

/-- **The anchor**: the tree's `uniformTieDesign`, the uniform split tie of type B, is
the chart point `tieBChartBase`. -/
theorem uniformTieDesign_atom_eq_chartRow (c : Fin 6) :
    uniformTieDesign.atom c = (frameMatrixOf uniformTieDesign tieBScale tieBFrameAtom)ᵀ
      *ᵥ frameChartRow tieBFrame tieBSlot tieBScale tieBChartBase c := by
  have hkey := sqrt_ten_mul_uniformTieRimAxial
  ext j
  fin_cases c <;> fin_cases j <;>
  simp only [uniformTieDesign_atom, uniformTieClassOf, uniformTieParentAtom, frameChartRow,
    tieBFrame, tieBSlot, tieBScale, tieBChartBase, frameMatrixOf, tieBFrameAtom, axisVecThree,
    inv_one,
    Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_three,
    Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one, Bool.false_eq_true,
    ↓reduceIte] <;>
  norm_num [Fin.ext_iff] <;>
  first
    | ring1
    | linear_combination (-(1 : ℝ) / 2) * hkey

/-- **The anchor is the tie itself.**  `uniformTieDesign` is weakly dominated by every
one of the twelve tight triples. -/
theorem uniformTieDesign_dominates_tieBTight (k : Fin 12) :
    Dominates uniformTieDesign (tieBTight k) := by
  refine (dominates_iff_posSemidef_frameChartGap tieBFrame tieBSlot tieBCoef tieBScale
    tieBScale_sq uniformTieDesign (fun _ => rfl) _ isUnit_uniformTieDesign_frameMatrix
    tieBChartBase uniformTieDesign_atom_eq_chartRow _).mpr ?_
  rw [tieBChartGap_base]
  exact posSemidef_three_of_invariants
    (by rw [← tieBChartGap_base, frameChartGap_transpose])
    (le_trans (by norm_num) (tieBBaseGap_trace_ge k))
    (le_trans (by norm_num) (tieBBaseGap_secondInvariant_ge k))
    (le_of_eq (tieBBaseGap_det k).symm)

end TieB


/-! ## The instance at the uniform split tie of type A -/

section TieA

def tieAFrame : Fin 6 → Bool := ![true, false, true, false, false, true]

def tieASlot : Fin 6 → Fin 3 := ![0, 0, 1, 1, 2, 2]

/-- The outer-product coefficients of the scaled frame chart of tie A. -/
noncomputable def tieACoef : Fin 6 → ℝ := ![(1 / 10), (1 / 64), (1 / 5), (1 / 8), (1 / 64), (1 / 5)]

/-- The scales of the chart rows of tie A: `tieAScale c ^ 2 = tieACoef c`. -/
noncomputable def tieAScale : Fin 6 → ℝ :=
  ![(Real.sqrt 2 * Real.sqrt 5)⁻¹, 1 / 8, (Real.sqrt 5)⁻¹, Real.sqrt 2 / 4, 1 / 8, (Real.sqrt 5)⁻¹]

def tieAFrameAtom : Fin 3 → Fin 6 := ![0, 2, 5]

def tieALightAtom : Fin 3 → Fin 6 := ![1, 3, 4]

/-- **The chart point of tie A**, a rational point in the scaled frame chart. -/
noncomputable def tieAChartBase : Fin 3 → Fin 3 → ℝ := ![![(-2), (-3), 3], ![0, 1, (-1)], ![2, 3, (-3)]]

/-- **The 13 tight triples of tie A.** -/
def tieATight : Fin 13 → Finset (Fin 6) :=
  ![{0, 1, 2}, {0, 1, 5}, {0, 2, 3}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 4, 5}, {1, 2, 3}, {1, 2, 5}, {1, 3, 5}, {2, 3, 4}, {2, 4, 5}, {3, 4, 5}]

theorem tieATight_card (k : Fin 13) : (tieATight k).card = 3 := by
  fin_cases k <;> rfl

/-- **The six chart outer products at tie A.** -/
theorem tieAChartOuter_base (c : Fin 6) :
    frameChartOuter tieAFrame tieASlot tieACoef tieAChartBase c
      = ![!![(1 / 10), 0, 0; 0, 0, 0; 0, 0, 0],
        !![(1 / 16), (3 / 32), (-(3 / 32)); (3 / 32), (9 / 64), (-(9 / 64)); (-(3 / 32)), (-(9 / 64)), (9 / 64)],
        !![0, 0, 0; 0, (1 / 5), 0; 0, 0, 0],
        !![0, 0, 0; 0, (1 / 8), (-(1 / 8)); 0, (-(1 / 8)), (1 / 8)],
        !![(1 / 16), (3 / 32), (-(3 / 32)); (3 / 32), (9 / 64), (-(9 / 64)); (-(3 / 32)), (-(9 / 64)), (9 / 64)],
        !![0, 0, 0; 0, 0, 0; 0, 0, (1 / 5)]] c := by
  fin_cases c <;> ext i j <;> fin_cases i <;> fin_cases j <;>
  simp only [frameChartOuter, tieAFrame, tieASlot, tieACoef, tieAChartBase,
    axisOuterThree, Matrix.cons_val, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul,
    Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val',
    Matrix.empty_val', Matrix.cons_val_fin_one, Bool.false_eq_true, ↓reduceIte] <;>
  norm_num [Fin.ext_iff]

/-- **The 13 tight gaps at tie A**, as exact rational matrices. -/
noncomputable def tieABaseGap : Fin 13 → Matrix (Fin 3) (Fin 3) ℝ :=
  ![!![(3 / 4), (3 / 8), (-(3 / 8)); (3 / 8), (23 / 16), (-(7 / 16)); (-(3 / 8)), (-(7 / 16)), (19 / 80)],
    !![(3 / 4), (3 / 8), (-(3 / 8)); (3 / 8), (19 / 80), (-(7 / 16)); (-(3 / 8)), (-(7 / 16)), (23 / 16)],
    !![(3 / 8), (-(3 / 16)), (3 / 16); (-(3 / 16)), (43 / 32), (-(11 / 32)); (3 / 16), (-(11 / 32)), (23 / 160)],
    !![(3 / 4), (3 / 8), (-(3 / 8)); (3 / 8), (23 / 16), (-(7 / 16)); (-(3 / 8)), (-(7 / 16)), (19 / 80)],
    !![(3 / 8), (-(3 / 16)), (3 / 16); (-(3 / 16)), (19 / 32), (13 / 32); (3 / 16), (13 / 32), (19 / 32)],
    !![(3 / 8), (-(3 / 16)), (3 / 16); (-(3 / 16)), (23 / 160), (-(11 / 32)); (3 / 16), (-(11 / 32)), (43 / 32)],
    !![(3 / 4), (3 / 8), (-(3 / 8)); (3 / 8), (19 / 80), (-(7 / 16)); (-(3 / 8)), (-(7 / 16)), (23 / 16)],
    !![(3 / 20), (3 / 8), (-(3 / 8)); (3 / 8), (35 / 16), (-(19 / 16)); (-(3 / 8)), (-(19 / 16)), (79 / 80)],
    !![(3 / 20), (3 / 8), (-(3 / 8)); (3 / 8), (23 / 16), (-(7 / 16)); (-(3 / 8)), (-(7 / 16)), (23 / 16)],
    !![(3 / 20), (3 / 8), (-(3 / 8)); (3 / 8), (79 / 80), (-(19 / 16)); (-(3 / 8)), (-(19 / 16)), (35 / 16)],
    !![(3 / 20), (3 / 8), (-(3 / 8)); (3 / 8), (35 / 16), (-(19 / 16)); (-(3 / 8)), (-(19 / 16)), (79 / 80)],
    !![(3 / 20), (3 / 8), (-(3 / 8)); (3 / 8), (23 / 16), (-(7 / 16)); (-(3 / 8)), (-(7 / 16)), (23 / 16)],
    !![(3 / 20), (3 / 8), (-(3 / 8)); (3 / 8), (79 / 80), (-(19 / 16)); (-(3 / 8)), (-(19 / 16)), (35 / 16)]]

theorem tieAChartGap_base (k : Fin 13) :
    frameChartGap tieAFrame tieASlot tieACoef (tieATight k) tieAChartBase
      = tieABaseGap k := by
  unfold frameChartGap
  simp only [tieAChartOuter_base]
  fin_cases k <;>
  simp only [tieATight, tieABaseGap, Matrix.cons_val, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk] <;>
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    Fin.sum_univ_six] <;>
  ext i j <;> fin_cases i <;> fin_cases j <;>
  simp only [Matrix.cons_val, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.of_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val',
    Matrix.empty_val', Matrix.cons_val_fin_one] <;> norm_num [Fin.ext_iff]

theorem tieABaseGap_det (k : Fin 13) : (tieABaseGap k).det = 0 := by
  fin_cases k <;>
  simp only [tieABaseGap, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val', Matrix.empty_val',
    Matrix.cons_val_fin_one] <;> norm_num

theorem tieABaseGap_trace_ge (k : Fin 13) :
    (25 / 16) ≤ tieABaseGap k 0 0 + tieABaseGap k 1 1 + tieABaseGap k 2 2 := by
  fin_cases k <;>
  simp only [tieABaseGap, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.of_apply, Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one] <;> norm_num

theorem tieABaseGap_secondInvariant_ge (k : Fin 13) :
    (9 / 16) ≤ secondInvariantThree (tieABaseGap k) := by
  fin_cases k <;>
  simp only [secondInvariantThree, tieABaseGap, Matrix.cons_val, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk, Matrix.of_apply, Matrix.cons_val', Matrix.empty_val',
    Matrix.cons_val_fin_one] <;> norm_num

theorem abs_tieABaseGap_le (k : Fin 13) (i j : Fin 3) : |tieABaseGap k i j| ≤ 3 := by
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
  simp only [tieABaseGap, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.of_apply, Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one] <;>
  norm_num [abs_le]

/-- The coefficient arrays of the 13 tight forms of tie A. -/
noncomputable def tieAFormCoeff : Fin 13 → Fin 3 → Fin 3 → ℝ :=
  ![![![(3 / 32), (3 / 64), (15 / 64)], ![(3 / 40), (3 / 80), (3 / 16)], ![(3 / 160), (3 / 320), (3 / 64)]],
    ![![(3 / 32), (-(15 / 64)), (-(3 / 64))], ![(3 / 40), (-(3 / 16)), (-(3 / 80))], ![(3 / 160), (-(3 / 64)), (-(3 / 320))]],
    ![![(3 / 160), (-(3 / 320)), (-(3 / 64))], ![(3 / 16), (-(3 / 32)), (-(15 / 32))], ![(-(3 / 160)), (3 / 320), (3 / 64)]],
    ![![(-(3 / 160)), (-(3 / 320)), (-(3 / 64))], ![(3 / 40), (3 / 80), (3 / 16)], ![(-(3 / 32)), (-(3 / 64)), (-(15 / 64))]],
    ![![(3 / 64), (3 / 64), (-(3 / 64))], ![(-(3 / 32)), (-(3 / 32)), (3 / 32)], ![(-(3 / 64)), (-(3 / 64)), (3 / 64)]],
    ![![(3 / 160), (3 / 64), (3 / 320)], ![(3 / 16), (15 / 32), (3 / 32)], ![(-(3 / 160)), (-(3 / 64)), (-(3 / 320))]],
    ![![(-(3 / 160)), (3 / 64), (3 / 320)], ![(3 / 40), (-(3 / 16)), (-(3 / 80))], ![(-(3 / 32)), (15 / 64), (3 / 64)]],
    ![![(-(3 / 32)), (-(3 / 320)), (-(3 / 64))], ![(-(3 / 8)), (-(3 / 80)), (-(3 / 16))], ![(-(3 / 160)), (-(3 / 1600)), (-(3 / 320))]],
    ![![(-(15 / 64)), (3 / 64), (-(3 / 64))], ![(3 / 16), (-(3 / 80)), (3 / 80)], ![(-(3 / 64)), (3 / 320), (-(3 / 320))]],
    ![![(-(3 / 32)), (3 / 64), (3 / 320)], ![(-(3 / 8)), (3 / 16), (3 / 80)], ![(-(3 / 160)), (3 / 320), (3 / 1600)]],
    ![![(3 / 160), (3 / 1600), (3 / 320)], ![(-(3 / 8)), (-(3 / 80)), (-(3 / 16))], ![(3 / 32), (3 / 320), (3 / 64)]],
    ![![(3 / 64), (-(3 / 320)), (3 / 320)], ![(3 / 16), (-(3 / 80)), (3 / 80)], ![(15 / 64), (-(3 / 64)), (3 / 64)]],
    ![![(3 / 160), (-(3 / 320)), (-(3 / 1600))], ![(-(3 / 8)), (3 / 16), (3 / 80)], ![(3 / 32), (-(3 / 64)), (-(3 / 320))]]]

/-- **The first-order form of the tight triple `k` at tie A.** -/
noncomputable def tieAForm (k : Fin 13) : (Fin 3 → Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
  chartCoeffForm (tieAFormCoeff k)

theorem tieAForm_apply (k : Fin 13) (H : Fin 3 → Fin 3 → ℝ) :
    tieAForm k H = ∑ a, ∑ b, tieAFormCoeff k a b * H a b := rfl

theorem detLinearThree_tieAGapLinear (k : Fin 13) (H : Fin 3 → Fin 3 → ℝ) :
    detLinearThree (tieABaseGap k)
      (frameGapLinear tieAFrame tieASlot tieACoef tieAChartBase (tieATight k) H)
      = tieAForm k H := by
  rw [tieAForm_apply]
  unfold frameGapLinear
  fin_cases k <;>
  simp only [tieATight, tieABaseGap, tieAFormCoeff, Matrix.cons_val, Fin.zero_eta,
    Fin.mk_one, Fin.reduceFinMk] <;>
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    Fin.sum_univ_six] <;>
  simp only [detLinearThree, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
    frameChartLinear, tieAFrame, tieASlot, tieACoef, tieAChartBase, Matrix.of_apply,
    smul_eq_mul, vecMulVec_apply, Matrix.zero_apply, Matrix.cons_val,
    Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one,
    Fin.sum_univ_three, Bool.false_eq_true, ↓reduceIte] <;> ring

/-- A positive stress of tie A. -/
noncomputable def tieAStress : Fin 13 → ℝ :=
  ![(5 / 56), (5 / 56), (5 / 63), (5 / 56), (8 / 63), (5 / 63), (5 / 56), (25 / 504), (5 / 63), (25 / 504), (25 / 504), (5 / 63), (25 / 504)]

theorem tieAStress_pos (k : Fin 13) : 0 < tieAStress k := by
  fin_cases k <;>
  simp only [tieAStress, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
  norm_num

theorem sum_tieAStress_mul_tieAForm (H : Fin 3 → Fin 3 → ℝ) :
    ∑ k, tieAStress k * tieAForm k H = 0 := by
  simp only [tieAForm_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, tieAStress,
    tieAFormCoeff, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_succ, Matrix.tail_cons,
    Matrix.head_cons]
  ring

theorem tieAForm_eq_zero_imp (H : Fin 3 → Fin 3 → ℝ) (hzero : ∀ k, tieAForm k H = 0) :
    H = 0 := by
  have h0 := hzero 0; have h1 := hzero 1; have h2 := hzero 2; have h3 := hzero 3; have h4 := hzero 4; have h5 := hzero 5; have h6 := hzero 6; have h7 := hzero 7; have h8 := hzero 8; have h9 := hzero 9; have h10 := hzero 10; have h11 := hzero 11; have h12 := hzero 12
  simp only [tieAForm_apply, tieAFormCoeff, Matrix.cons_val, Fin.sum_univ_three,
    Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.vecHead]
    at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  ext a b
  fin_cases a <;> fin_cases b <;> simp only [Pi.zero_apply, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk]
  · linear_combination ((-(4285 / 10548)) : ℝ) * h0 + ((-(4285 / 10548)) : ℝ) * h1 + ((3980 / 7911) : ℝ) * h2 + ((7435 / 10548) : ℝ) * h3 + ((13400 / 7911) : ℝ) * h4 + ((3980 / 7911) : ℝ) * h5 + ((7435 / 10548) : ℝ) * h6 + ((-(122225 / 116028)) : ℝ) * h7 + ((-(32900 / 9669)) : ℝ) * h8 + ((-(122225 / 116028)) : ℝ) * h9 + ((102125 / 348084) : ℝ) * h10 + ((-(3100 / 87021)) : ℝ) * h11 + ((102125 / 348084) : ℝ) * h12
  · linear_combination ((-(130625 / 822744)) : ℝ) * h0 + ((-(3588025 / 822744)) : ℝ) * h1 + ((86450 / 87021) : ℝ) * h2 + ((982775 / 822744) : ℝ) * h3 + ((6500 / 2637) : ℝ) * h4 + ((-(60050 / 87021)) : ℝ) * h5 + ((-(130625 / 822744)) : ℝ) * h6 + ((-(324875 / 822744)) : ℝ) * h7 + ((-(60050 / 87021)) : ℝ) * h8 + ((-(7089625 / 9050184)) : ℝ) * h9 + ((566575 / 1005576) : ℝ) * h10 + ((86450 / 87021) : ℝ) * h11 + ((-(324875 / 822744)) : ℝ) * h12
  · linear_combination ((3588025 / 822744) : ℝ) * h0 + ((130625 / 822744) : ℝ) * h1 + ((60050 / 87021) : ℝ) * h2 + ((130625 / 822744) : ℝ) * h3 + ((-(6500 / 2637)) : ℝ) * h4 + ((-(86450 / 87021)) : ℝ) * h5 + ((-(982775 / 822744)) : ℝ) * h6 + ((7089625 / 9050184) : ℝ) * h7 + ((60050 / 87021) : ℝ) * h8 + ((324875 / 822744) : ℝ) * h9 + ((324875 / 822744) : ℝ) * h10 + ((-(86450 / 87021)) : ℝ) * h11 + ((-(566575 / 1005576)) : ℝ) * h12
  · linear_combination ((15 / 1172) : ℝ) * h0 + ((15 / 1172) : ℝ) * h1 + ((3020 / 7911) : ℝ) * h2 + ((15 / 1172) : ℝ) * h3 + ((-(2200 / 7911)) : ℝ) * h4 + ((3020 / 7911) : ℝ) * h5 + ((15 / 1172) : ℝ) * h6 + ((-(14425 / 31644)) : ℝ) * h7 + ((3020 / 7911) : ℝ) * h8 + ((-(14425 / 31644)) : ℝ) * h9 + ((-(14425 / 31644)) : ℝ) * h10 + ((3020 / 7911) : ℝ) * h11 + ((-(14425 / 31644)) : ℝ) * h12
  · linear_combination ((-(7435 / 21096)) : ℝ) * h0 + ((4285 / 21096) : ℝ) * h1 + ((1550 / 87021) : ℝ) * h2 + ((-(7435 / 21096)) : ℝ) * h3 + ((-(6700 / 7911)) : ℝ) * h4 + ((16450 / 9669) : ℝ) * h5 + ((4285 / 21096) : ℝ) * h6 + ((-(102125 / 696168)) : ℝ) * h7 + ((-(1990 / 7911)) : ℝ) * h8 + ((122225 / 232056) : ℝ) * h9 + ((-(102125 / 696168)) : ℝ) * h10 + ((-(1990 / 7911)) : ℝ) * h11 + ((122225 / 232056) : ℝ) * h12
  · linear_combination ((-(4285 / 21096)) : ℝ) * h0 + ((7435 / 21096) : ℝ) * h1 + ((-(16450 / 9669)) : ℝ) * h2 + ((-(4285 / 21096)) : ℝ) * h3 + ((6700 / 7911) : ℝ) * h4 + ((-(1550 / 87021)) : ℝ) * h5 + ((7435 / 21096) : ℝ) * h6 + ((-(122225 / 232056)) : ℝ) * h7 + ((1990 / 7911) : ℝ) * h8 + ((102125 / 696168) : ℝ) * h9 + ((-(122225 / 232056)) : ℝ) * h10 + ((1990 / 7911) : ℝ) * h11 + ((102125 / 696168) : ℝ) * h12
  · linear_combination ((-(7435 / 10548)) : ℝ) * h0 + ((-(7435 / 10548)) : ℝ) * h1 + ((-(3980 / 7911)) : ℝ) * h2 + ((4285 / 10548) : ℝ) * h3 + ((-(13400 / 7911)) : ℝ) * h4 + ((-(3980 / 7911)) : ℝ) * h5 + ((4285 / 10548) : ℝ) * h6 + ((-(102125 / 348084)) : ℝ) * h7 + ((3100 / 87021) : ℝ) * h8 + ((-(102125 / 348084)) : ℝ) * h9 + ((122225 / 116028) : ℝ) * h10 + ((32900 / 9669) : ℝ) * h11 + ((122225 / 116028) : ℝ) * h12
  · linear_combination ((-(982775 / 822744)) : ℝ) * h0 + ((130625 / 822744) : ℝ) * h1 + ((-(86450 / 87021)) : ℝ) * h2 + ((130625 / 822744) : ℝ) * h3 + ((-(6500 / 2637)) : ℝ) * h4 + ((60050 / 87021) : ℝ) * h5 + ((3588025 / 822744) : ℝ) * h6 + ((-(566575 / 1005576)) : ℝ) * h7 + ((-(86450 / 87021)) : ℝ) * h8 + ((324875 / 822744) : ℝ) * h9 + ((324875 / 822744) : ℝ) * h10 + ((60050 / 87021) : ℝ) * h11 + ((7089625 / 9050184) : ℝ) * h12
  · linear_combination ((-(130625 / 822744)) : ℝ) * h0 + ((982775 / 822744) : ℝ) * h1 + ((-(60050 / 87021)) : ℝ) * h2 + ((-(3588025 / 822744)) : ℝ) * h3 + ((6500 / 2637) : ℝ) * h4 + ((86450 / 87021) : ℝ) * h5 + ((-(130625 / 822744)) : ℝ) * h6 + ((-(324875 / 822744)) : ℝ) * h7 + ((86450 / 87021) : ℝ) * h8 + ((566575 / 1005576) : ℝ) * h9 + ((-(7089625 / 9050184)) : ℝ) * h10 + ((-(60050 / 87021)) : ℝ) * h11 + ((-(324875 / 822744)) : ℝ) * h12

theorem abs_tieAChartBase_le (a i : Fin 3) : |tieAChartBase a i| ≤ 3 := by
  fin_cases a <;> fin_cases i <;>
  simp only [tieAChartBase, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one] <;> norm_num [abs_le]

theorem abs_tieACoef_le (c : Fin 6) : |tieACoef c| ≤ 1 := by
  fin_cases c <;>
  simp only [tieACoef, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
  norm_num [abs_le]

/-- **THE LOCAL THEOREM AT TIE A.** -/
theorem tieA_chart_local_domination :
    ∃ c : ℝ, 0 < c ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ H : Fin 3 → Fin 3 → ℝ, ‖H‖ < δ →
      ∃ k : Fin 13,
        c * ‖H‖ ≤ (frameChartGap tieAFrame tieASlot tieACoef (tieATight k)
          (tieAChartBase + H)).det ∧
        (frameChartGap tieAFrame tieASlot tieACoef (tieATight k)
          (tieAChartBase + H)).PosSemidef ∧
        (H ≠ 0 → (frameChartGap tieAFrame tieASlot tieACoef (tieATight k)
          (tieAChartBase + H)).PosDef) :=
  local_domination_of_gapCertificate
    (fun k => frameChartGap tieAFrame tieASlot tieACoef (tieATight k)) tieAChartBase
    tieABaseGap
    (fun k => frameGapLinear tieAFrame tieASlot tieACoef tieAChartBase (tieATight k))
    (fun k => frameGapQuadratic tieAFrame tieASlot tieACoef (tieATight k)) tieAForm
    tieAStress (84 * 1 * 3) (42 * 1) 3 (25 / 16) (9 / 16) (by norm_num) (by norm_num)
    (fun k H => by rw [frameChartGap_add, tieAChartGap_base])
    (fun k Z => frameChartGap_transpose _ _ _ _ _)
    (fun k H i j => abs_frameGapLinear_le _ _ _ abs_tieACoef_le abs_tieAChartBase_le _ H i j)
    (fun k H i j => abs_frameGapQuadratic_le _ _ _ abs_tieACoef_le _ H i j)
    abs_tieABaseGap_le tieABaseGap_det tieABaseGap_trace_ge (by norm_num)
    tieABaseGap_secondInvariant_ge (by norm_num) detLinearThree_tieAGapLinear
    tieAStress_pos sum_tieAStress_mul_tieAForm tieAForm_eq_zero_imp

theorem tieAFrameAtom_slot (c : Fin 6) (hc : tieAFrame c = true) :
    tieAFrameAtom (tieASlot c) = c := by
  fin_cases c <;> revert hc <;> decide

theorem tieALightAtom_slot (c : Fin 6) (hc : tieAFrame c = false) :
    tieALightAtom (tieASlot c) = c := by
  fin_cases c <;> revert hc <;> decide

theorem tieAScale_sq (c : Fin 6) : tieAScale c ^ 2 = tieACoef c := by
  fin_cases c <;>
  simp only [tieAScale, tieACoef, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
  (simp only [inv_pow, div_pow, mul_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num),
      Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]; norm_num)

theorem tieAScale_ne_zero (c : Fin 6) : tieAScale c ≠ 0 := by
  fin_cases c <;>
  simp only [tieAScale, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
  positivity

/-- **LOCAL GTZ AT TIE A, UNIFORM WEIGHT.** -/
theorem tieA_uniform_local_domination :
    ∃ δ : ℝ, 0 < δ ∧ ∀ D : WeightedDesign 6 3, (∀ c, D.weight c = 1 / 6) →
      IsUnit (frameMatrixOf D tieAScale tieAFrameAtom) →
      ‖frameChartOfDesign tieAScale tieAFrameAtom tieALightAtom D - tieAChartBase‖ < δ →
        ∃ C : Finset (Fin 6), C.card = 3 ∧ Dominates D C ∧
          (frameChartOfDesign tieAScale tieAFrameAtom tieALightAtom D ≠ tieAChartBase →
            (subsetSum D C - 1).PosDef) :=
  uniform_local_domination_of_frameCertificate tieAFrame tieASlot tieACoef tieAScale
    tieAFrameAtom tieALightAtom tieAFrameAtom_slot tieALightAtom_slot tieAScale_sq
    tieAScale_ne_zero tieATight tieATight_card tieAChartBase tieA_chart_local_domination

theorem splitTieADesign_frameMatrix_det :
    (frameMatrixOf splitTieADesign tieAScale tieAFrameAtom).det
      = -40 * (Real.sqrt 2 * Real.sqrt 3 * Real.sqrt 5 * Real.sqrt 7) / 7 := by
  rw [Matrix.det_fin_three]
  simp only [frameMatrixOf, tieAFrameAtom, tieAScale, inv_inv, splitTieADesign_atom,
    splitTieAAtom, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  split_tie_ring
  have e2 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, Real.sq_sqrt (by norm_num)]
  have e3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by rw [pow_succ, Real.sq_sqrt (by norm_num)]
  have e5 : Real.sqrt 5 ^ 3 = 5 * Real.sqrt 5 := by rw [pow_succ, Real.sq_sqrt (by norm_num)]
  rw [e2, e3, e5]
  ring

theorem isUnit_splitTieADesign_frameMatrix :
    IsUnit (frameMatrixOf splitTieADesign tieAScale tieAFrameAtom) := by
  rw [Matrix.isUnit_iff_isUnit_det, splitTieADesign_frameMatrix_det]
  have hp : 0 < Real.sqrt 2 * Real.sqrt 3 * Real.sqrt 5 * Real.sqrt 7 := by positivity
  exact isUnit_iff_ne_zero.mpr fun h => by linarith

/-- **The anchor**: the exact tie of type A is the chart point `tieAChartBase`. -/
theorem splitTieADesign_atom_eq_chartRow (c : Fin 6) :
    splitTieADesign.atom c = (frameMatrixOf splitTieADesign tieAScale tieAFrameAtom)ᵀ
      *ᵥ frameChartRow tieAFrame tieASlot tieAScale tieAChartBase c := by
  cases hc : tieAFrame c
  · have hcases : c = 1 ∨ c = 3 ∨ c = 4 := by revert hc; fin_cases c <;> decide
    rcases hcases with rfl | rfl | rfl <;> ext j <;> fin_cases j <;>
    simp only [splitTieADesign_atom, splitTieAAtom, frameChartRow, tieAFrame, tieASlot,
      tieAScale, tieAChartBase, frameMatrixOf, tieAFrameAtom, inv_inv, Matrix.mulVec,
      dotProduct, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_three, Pi.smul_apply,
      smul_eq_mul, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one, Bool.false_eq_true,
      ↓reduceIte] <;>
    split_tie_ring
  · exact atom_eq_frameChartRow_of_frame tieAFrame tieASlot tieAScale tieAFrameAtom
      tieAFrameAtom_slot tieAScale_ne_zero splitTieADesign tieAChartBase c hc

/-- **The anchor is the tie itself.**  The exact tie of type A is weakly dominated by
every one of its thirteen tight triples. -/
theorem splitTieADesign_dominates_tieATight (k : Fin 13) :
    Dominates splitTieADesign (tieATight k) := by
  refine (dominates_iff_posSemidef_frameChartGap tieAFrame tieASlot tieACoef tieAScale
    tieAScale_sq splitTieADesign (fun _ => rfl) _ isUnit_splitTieADesign_frameMatrix
    tieAChartBase splitTieADesign_atom_eq_chartRow _).mpr ?_
  rw [tieAChartGap_base]
  exact posSemidef_three_of_invariants
    (by rw [← tieAChartGap_base, frameChartGap_transpose])
    (le_trans (by norm_num) (tieABaseGap_trace_ge k))
    (le_trans (by norm_num) (tieABaseGap_secondInvariant_ge k))
    (le_of_eq (tieABaseGap_det k).symm)


end TieA


/-! ## The instance at the uniform split tie of type D -/

section TieD

def tieDFrame : Fin 6 → Bool := ![true, false, false, false, true, true]

def tieDSlot : Fin 6 → Fin 3 := ![0, 0, 1, 2, 1, 2]

/-- The outer-product coefficients of the scaled frame chart of tie D. -/
noncomputable def tieDCoef : Fin 6 → ℝ := ![1, (1 / 4), (1 / 4), 1, (2 / 5), (2 / 5)]

/-- The scales of the chart rows of tie D: `tieDScale c ^ 2 = tieDCoef c`. -/
noncomputable def tieDScale : Fin 6 → ℝ :=
  ![1, 1 / 2, 1 / 2, 1, 2 / (Real.sqrt 2 * Real.sqrt 5), 2 / (Real.sqrt 2 * Real.sqrt 5)]

def tieDFrameAtom : Fin 3 → Fin 6 := ![0, 4, 5]

def tieDLightAtom : Fin 3 → Fin 6 := ![1, 2, 3]

/-- **The chart point of tie D**, a rational point in the scaled frame chart. -/
noncomputable def tieDChartBase : Fin 3 → Fin 3 → ℝ := ![![(-2), 1, 1], ![(-2), 1, 1], ![1, 0, 0]]

/-- **The 12 tight triples of tie D.** -/
def tieDTight : Fin 12 → Finset (Fin 6) :=
  ![{0, 1, 4}, {0, 1, 5}, {0, 2, 4}, {0, 2, 5}, {0, 4, 5}, {1, 3, 4}, {1, 3, 5}, {1, 4, 5}, {2, 3, 4}, {2, 3, 5}, {2, 4, 5}, {3, 4, 5}]

theorem tieDTight_card (k : Fin 12) : (tieDTight k).card = 3 := by
  fin_cases k <;> rfl

/-- **The six chart outer products at tie D.** -/
theorem tieDChartOuter_base (c : Fin 6) :
    frameChartOuter tieDFrame tieDSlot tieDCoef tieDChartBase c
      = ![!![1, 0, 0; 0, 0, 0; 0, 0, 0],
        !![1, (-(1 / 2)), (-(1 / 2)); (-(1 / 2)), (1 / 4), (1 / 4); (-(1 / 2)), (1 / 4), (1 / 4)],
        !![1, (-(1 / 2)), (-(1 / 2)); (-(1 / 2)), (1 / 4), (1 / 4); (-(1 / 2)), (1 / 4), (1 / 4)],
        !![1, 0, 0; 0, 0, 0; 0, 0, 0],
        !![0, 0, 0; 0, (2 / 5), 0; 0, 0, 0],
        !![0, 0, 0; 0, 0, 0; 0, 0, (2 / 5)]] c := by
  fin_cases c <;> ext i j <;> fin_cases i <;> fin_cases j <;>
  simp only [frameChartOuter, tieDFrame, tieDSlot, tieDCoef, tieDChartBase,
    axisOuterThree, Matrix.cons_val, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul,
    Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val',
    Matrix.empty_val', Matrix.cons_val_fin_one, Bool.false_eq_true, ↓reduceIte] <;>
  norm_num [Fin.ext_iff]

/-- **The 12 tight gaps at tie D**, as exact rational matrices. -/
noncomputable def tieDBaseGap : Fin 12 → Matrix (Fin 3) (Fin 3) ℝ :=
  ![!![8, (-2), (-2); (-2), 3, 1; (-2), 1, (3 / 5)],
    !![8, (-2), (-2); (-2), (3 / 5), 1; (-2), 1, 3],
    !![8, (-2), (-2); (-2), 3, 1; (-2), 1, (3 / 5)],
    !![8, (-2), (-2); (-2), (3 / 5), 1; (-2), 1, 3],
    !![2, 1, 1; 1, (3 / 2), (-(1 / 2)); 1, (-(1 / 2)), (3 / 2)],
    !![8, (-2), (-2); (-2), 3, 1; (-2), 1, (3 / 5)],
    !![8, (-2), (-2); (-2), (3 / 5), 1; (-2), 1, 3],
    !![2, (-2), (-2); (-2), 3, 1; (-2), 1, 3],
    !![8, (-2), (-2); (-2), 3, 1; (-2), 1, (3 / 5)],
    !![8, (-2), (-2); (-2), (3 / 5), 1; (-2), 1, 3],
    !![2, (-2), (-2); (-2), 3, 1; (-2), 1, 3],
    !![2, 1, 1; 1, (3 / 2), (-(1 / 2)); 1, (-(1 / 2)), (3 / 2)]]

theorem tieDChartGap_base (k : Fin 12) :
    frameChartGap tieDFrame tieDSlot tieDCoef (tieDTight k) tieDChartBase
      = tieDBaseGap k := by
  unfold frameChartGap
  simp only [tieDChartOuter_base]
  fin_cases k <;>
  simp only [tieDTight, tieDBaseGap, Matrix.cons_val, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk] <;>
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    Fin.sum_univ_six] <;>
  ext i j <;> fin_cases i <;> fin_cases j <;>
  simp only [Matrix.cons_val, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.of_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val',
    Matrix.empty_val', Matrix.cons_val_fin_one] <;> norm_num [Fin.ext_iff]

theorem tieDBaseGap_det (k : Fin 12) : (tieDBaseGap k).det = 0 := by
  fin_cases k <;>
  simp only [tieDBaseGap, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val', Matrix.empty_val',
    Matrix.cons_val_fin_one] <;> norm_num

theorem tieDBaseGap_trace_ge (k : Fin 12) :
    5 ≤ tieDBaseGap k 0 0 + tieDBaseGap k 1 1 + tieDBaseGap k 2 2 := by
  fin_cases k <;>
  simp only [tieDBaseGap, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.of_apply, Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one] <;> norm_num

theorem tieDBaseGap_secondInvariant_ge (k : Fin 12) :
    6 ≤ secondInvariantThree (tieDBaseGap k) := by
  fin_cases k <;>
  simp only [secondInvariantThree, tieDBaseGap, Matrix.cons_val, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk, Matrix.of_apply, Matrix.cons_val', Matrix.empty_val',
    Matrix.cons_val_fin_one] <;> norm_num

theorem abs_tieDBaseGap_le (k : Fin 12) (i j : Fin 3) : |tieDBaseGap k i j| ≤ 8 := by
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
  simp only [tieDBaseGap, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.of_apply, Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one] <;>
  norm_num [abs_le]

/-- The coefficient arrays of the 12 tight forms of tie D. -/
noncomputable def tieDFormCoeff : Fin 12 → Fin 3 → Fin 3 → ℝ :=
  ![![![4, (-4), 20], ![(-(4 / 5)), (4 / 5), (-4)], ![(-(8 / 5)), (8 / 5), (-8)]],
    ![![4, 20, (-4)], ![(-(4 / 5)), (-4), (4 / 5)], ![(-(8 / 5)), (-8), (8 / 5)]],
    ![![(-(4 / 5)), (4 / 5), (-4)], ![4, (-4), 20], ![(-(8 / 5)), (8 / 5), (-8)]],
    ![![(-(4 / 5)), (-4), (4 / 5)], ![4, 20, (-4)], ![(-(8 / 5)), (-8), (8 / 5)]],
    ![![4, (-4), (-4)], ![4, (-4), (-4)], ![(-4), 4, 4]],
    ![![4, (-4), 20], ![(-(4 / 5)), (4 / 5), (-4)], ![8, (-8), 40]],
    ![![4, 20, (-4)], ![(-(4 / 5)), (-4), (4 / 5)], ![8, 40, (-8)]],
    ![![(-20), (-10), (-10)], ![4, 2, 2], ![(-16), (-8), (-8)]],
    ![![(-(4 / 5)), (4 / 5), (-4)], ![4, (-4), 20], ![8, (-8), 40]],
    ![![(-(4 / 5)), (-4), (4 / 5)], ![4, 20, (-4)], ![8, 40, (-8)]],
    ![![4, 2, 2], ![(-20), (-10), (-10)], ![(-16), (-8), (-8)]],
    ![![4, (-4), (-4)], ![4, (-4), (-4)], ![20, (-20), (-20)]]]

/-- **The first-order form of the tight triple `k` at tie D.** -/
noncomputable def tieDForm (k : Fin 12) : (Fin 3 → Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
  chartCoeffForm (tieDFormCoeff k)

theorem tieDForm_apply (k : Fin 12) (H : Fin 3 → Fin 3 → ℝ) :
    tieDForm k H = ∑ a, ∑ b, tieDFormCoeff k a b * H a b := rfl

theorem detLinearThree_tieDGapLinear (k : Fin 12) (H : Fin 3 → Fin 3 → ℝ) :
    detLinearThree (tieDBaseGap k)
      (frameGapLinear tieDFrame tieDSlot tieDCoef tieDChartBase (tieDTight k) H)
      = tieDForm k H := by
  rw [tieDForm_apply]
  unfold frameGapLinear
  fin_cases k <;>
  simp only [tieDTight, tieDBaseGap, tieDFormCoeff, Matrix.cons_val, Fin.zero_eta,
    Fin.mk_one, Fin.reduceFinMk] <;>
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    Fin.sum_univ_six] <;>
  simp only [detLinearThree, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
    frameChartLinear, tieDFrame, tieDSlot, tieDCoef, tieDChartBase, Matrix.of_apply,
    smul_eq_mul, vecMulVec_apply, Matrix.zero_apply, Matrix.cons_val,
    Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one,
    Fin.sum_univ_three, Bool.false_eq_true, ↓reduceIte] <;> ring

/-- A positive stress of tie D. -/
noncomputable def tieDStress : Fin 12 → ℝ :=
  ![(5 / 72), (5 / 72), (5 / 72), (5 / 72), (1 / 9), (5 / 72), (5 / 72), (1 / 9), (5 / 72), (5 / 72), (1 / 9), (1 / 9)]

theorem tieDStress_pos (k : Fin 12) : 0 < tieDStress k := by
  fin_cases k <;>
  simp only [tieDStress, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
  norm_num

theorem sum_tieDStress_mul_tieDForm (H : Fin 3 → Fin 3 → ℝ) :
    ∑ k, tieDStress k * tieDForm k H = 0 := by
  simp only [tieDForm_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, tieDStress,
    tieDFormCoeff, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_succ, Matrix.tail_cons,
    Matrix.head_cons]
  ring

theorem tieDForm_eq_zero_imp (H : Fin 3 → Fin 3 → ℝ) (hzero : ∀ k, tieDForm k H = 0) :
    H = 0 := by
  have h0 := hzero 0; have h1 := hzero 1; have h2 := hzero 2; have h3 := hzero 3; have h4 := hzero 4; have h5 := hzero 5; have h6 := hzero 6; have h7 := hzero 7; have h8 := hzero 8; have h9 := hzero 9; have h10 := hzero 10; have h11 := hzero 11
  simp only [tieDForm_apply, tieDFormCoeff, Matrix.cons_val, Fin.sum_univ_three,
    Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.vecHead]
    at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  ext a b
  fin_cases a <;> fin_cases b <;> simp only [Pi.zero_apply, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk]
  · linear_combination ((5 / 288) : ℝ) * h2 + ((5 / 288) : ℝ) * h3 + ((7 / 144) : ℝ) * h4 + ((-(5 / 288)) : ℝ) * h5 + ((-(5 / 288)) : ℝ) * h6 + ((-(7 / 144)) : ℝ) * h7 + ((1 / 144) : ℝ) * h10 + ((-(1 / 144)) : ℝ) * h11
  · linear_combination ((145 / 43776) : ℝ) * h0 + ((1475 / 43776) : ℝ) * h1 + ((-(235 / 43776)) : ℝ) * h2 + ((335 / 43776) : ℝ) * h3 + ((-(13 / 684)) : ℝ) * h4 + ((145 / 43776) : ℝ) * h5 + ((715 / 43776) : ℝ) * h6 + ((29 / 5472) : ℝ) * h7 + ((-(235 / 43776)) : ℝ) * h8 + ((-(425 / 43776)) : ℝ) * h9 + ((-(47 / 5472)) : ℝ) * h10 + ((-(7 / 1368)) : ℝ) * h11
  · linear_combination ((1475 / 43776) : ℝ) * h0 + ((145 / 43776) : ℝ) * h1 + ((335 / 43776) : ℝ) * h2 + ((-(235 / 43776)) : ℝ) * h3 + ((-(13 / 684)) : ℝ) * h4 + ((715 / 43776) : ℝ) * h5 + ((145 / 43776) : ℝ) * h6 + ((29 / 5472) : ℝ) * h7 + ((-(425 / 43776)) : ℝ) * h8 + ((-(235 / 43776)) : ℝ) * h9 + ((-(47 / 5472)) : ℝ) * h10 + ((-(7 / 1368)) : ℝ) * h11
  · linear_combination ((5 / 288) : ℝ) * h0 + ((5 / 288) : ℝ) * h1 + ((7 / 144) : ℝ) * h4 + ((1 / 144) : ℝ) * h7 + ((-(5 / 288)) : ℝ) * h8 + ((-(5 / 288)) : ℝ) * h9 + ((-(7 / 144)) : ℝ) * h10 + ((-(1 / 144)) : ℝ) * h11
  · linear_combination ((-(235 / 43776)) : ℝ) * h0 + ((335 / 43776) : ℝ) * h1 + ((145 / 43776) : ℝ) * h2 + ((1475 / 43776) : ℝ) * h3 + ((-(13 / 684)) : ℝ) * h4 + ((-(235 / 43776)) : ℝ) * h5 + ((-(425 / 43776)) : ℝ) * h6 + ((-(47 / 5472)) : ℝ) * h7 + ((145 / 43776) : ℝ) * h8 + ((715 / 43776) : ℝ) * h9 + ((29 / 5472) : ℝ) * h10 + ((-(7 / 1368)) : ℝ) * h11
  · linear_combination ((335 / 43776) : ℝ) * h0 + ((-(235 / 43776)) : ℝ) * h1 + ((1475 / 43776) : ℝ) * h2 + ((145 / 43776) : ℝ) * h3 + ((-(13 / 684)) : ℝ) * h4 + ((-(425 / 43776)) : ℝ) * h5 + ((-(235 / 43776)) : ℝ) * h6 + ((-(47 / 5472)) : ℝ) * h7 + ((715 / 43776) : ℝ) * h8 + ((145 / 43776) : ℝ) * h9 + ((29 / 5472) : ℝ) * h10 + ((-(7 / 1368)) : ℝ) * h11
  · linear_combination ((-(5 / 576)) : ℝ) * h0 + ((-(5 / 576)) : ℝ) * h1 + ((-(5 / 576)) : ℝ) * h2 + ((-(5 / 576)) : ℝ) * h3 + ((-(1 / 36)) : ℝ) * h4 + ((5 / 576) : ℝ) * h5 + ((5 / 576) : ℝ) * h6 + ((5 / 576) : ℝ) * h8 + ((5 / 576) : ℝ) * h9 + ((1 / 36) : ℝ) * h11
  · linear_combination ((-(5 / 576)) : ℝ) * h1 + ((-(5 / 576)) : ℝ) * h3 + ((1 / 144) : ℝ) * h4 + ((5 / 576) : ℝ) * h6 + ((5 / 576) : ℝ) * h9 + ((-(1 / 144)) : ℝ) * h11
  · linear_combination ((-(5 / 576)) : ℝ) * h0 + ((-(5 / 576)) : ℝ) * h2 + ((1 / 144) : ℝ) * h4 + ((5 / 576) : ℝ) * h5 + ((5 / 576) : ℝ) * h8 + ((-(1 / 144)) : ℝ) * h11

theorem abs_tieDChartBase_le (a i : Fin 3) : |tieDChartBase a i| ≤ 2 := by
  fin_cases a <;> fin_cases i <;>
  simp only [tieDChartBase, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one] <;> norm_num [abs_le]

theorem abs_tieDCoef_le (c : Fin 6) : |tieDCoef c| ≤ 1 := by
  fin_cases c <;>
  simp only [tieDCoef, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
  norm_num [abs_le]

/-- **THE LOCAL THEOREM AT TIE D.** -/
theorem tieD_chart_local_domination :
    ∃ c : ℝ, 0 < c ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ H : Fin 3 → Fin 3 → ℝ, ‖H‖ < δ →
      ∃ k : Fin 12,
        c * ‖H‖ ≤ (frameChartGap tieDFrame tieDSlot tieDCoef (tieDTight k)
          (tieDChartBase + H)).det ∧
        (frameChartGap tieDFrame tieDSlot tieDCoef (tieDTight k)
          (tieDChartBase + H)).PosSemidef ∧
        (H ≠ 0 → (frameChartGap tieDFrame tieDSlot tieDCoef (tieDTight k)
          (tieDChartBase + H)).PosDef) :=
  local_domination_of_gapCertificate
    (fun k => frameChartGap tieDFrame tieDSlot tieDCoef (tieDTight k)) tieDChartBase
    tieDBaseGap
    (fun k => frameGapLinear tieDFrame tieDSlot tieDCoef tieDChartBase (tieDTight k))
    (fun k => frameGapQuadratic tieDFrame tieDSlot tieDCoef (tieDTight k)) tieDForm
    tieDStress (84 * 1 * 2) (42 * 1) 8 5 6 (by norm_num) (by norm_num)
    (fun k H => by rw [frameChartGap_add, tieDChartGap_base])
    (fun k Z => frameChartGap_transpose _ _ _ _ _)
    (fun k H i j => abs_frameGapLinear_le _ _ _ abs_tieDCoef_le abs_tieDChartBase_le _ H i j)
    (fun k H i j => abs_frameGapQuadratic_le _ _ _ abs_tieDCoef_le _ H i j)
    abs_tieDBaseGap_le tieDBaseGap_det tieDBaseGap_trace_ge (by norm_num)
    tieDBaseGap_secondInvariant_ge (by norm_num) detLinearThree_tieDGapLinear
    tieDStress_pos sum_tieDStress_mul_tieDForm tieDForm_eq_zero_imp

theorem tieDFrameAtom_slot (c : Fin 6) (hc : tieDFrame c = true) :
    tieDFrameAtom (tieDSlot c) = c := by
  fin_cases c <;> revert hc <;> decide

theorem tieDLightAtom_slot (c : Fin 6) (hc : tieDFrame c = false) :
    tieDLightAtom (tieDSlot c) = c := by
  fin_cases c <;> revert hc <;> decide

theorem tieDScale_sq (c : Fin 6) : tieDScale c ^ 2 = tieDCoef c := by
  fin_cases c <;>
  simp only [tieDScale, tieDCoef, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
  first
    | (simp only [div_pow, mul_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num),
        Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]; norm_num)
    | norm_num

theorem tieDScale_ne_zero (c : Fin 6) : tieDScale c ≠ 0 := by
  fin_cases c <;>
  simp only [tieDScale, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
  positivity

/-- **LOCAL GTZ AT TIE D, UNIFORM WEIGHT.** -/
theorem tieD_uniform_local_domination :
    ∃ δ : ℝ, 0 < δ ∧ ∀ D : WeightedDesign 6 3, (∀ c, D.weight c = 1 / 6) →
      IsUnit (frameMatrixOf D tieDScale tieDFrameAtom) →
      ‖frameChartOfDesign tieDScale tieDFrameAtom tieDLightAtom D - tieDChartBase‖ < δ →
        ∃ C : Finset (Fin 6), C.card = 3 ∧ Dominates D C ∧
          (frameChartOfDesign tieDScale tieDFrameAtom tieDLightAtom D ≠ tieDChartBase →
            (subsetSum D C - 1).PosDef) :=
  uniform_local_domination_of_frameCertificate tieDFrame tieDSlot tieDCoef tieDScale
    tieDFrameAtom tieDLightAtom tieDFrameAtom_slot tieDLightAtom_slot tieDScale_sq
    tieDScale_ne_zero tieDTight tieDTight_card tieDChartBase tieD_chart_local_domination

theorem splitTieDDesign_frameMatrix_det :
    (frameMatrixOf splitTieDDesign tieDScale tieDFrameAtom).det
      = 5 * (Real.sqrt 2 * Real.sqrt 3) := by
  rw [Matrix.det_fin_three]
  simp only [frameMatrixOf, tieDFrameAtom, tieDScale, inv_one, inv_div, splitTieDDesign_atom,
    splitTieDAtom, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  split_tie_ring
  have e2 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, Real.sq_sqrt (by norm_num)]
  have e3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by rw [pow_succ, Real.sq_sqrt (by norm_num)]
  rw [e2, e3]
  ring

theorem isUnit_splitTieDDesign_frameMatrix :
    IsUnit (frameMatrixOf splitTieDDesign tieDScale tieDFrameAtom) := by
  rw [Matrix.isUnit_iff_isUnit_det, splitTieDDesign_frameMatrix_det]
  exact isUnit_iff_ne_zero.mpr (by positivity)

/-- **The anchor**: the exact tie of type D is the chart point `tieDChartBase`. -/
theorem splitTieDDesign_atom_eq_chartRow (c : Fin 6) :
    splitTieDDesign.atom c = (frameMatrixOf splitTieDDesign tieDScale tieDFrameAtom)ᵀ
      *ᵥ frameChartRow tieDFrame tieDSlot tieDScale tieDChartBase c := by
  cases hc : tieDFrame c
  · have hcases : c = 1 ∨ c = 2 ∨ c = 3 := by revert hc; fin_cases c <;> decide
    rcases hcases with rfl | rfl | rfl <;> ext j <;> fin_cases j <;>
    simp only [splitTieDDesign_atom, splitTieDAtom, frameChartRow, tieDFrame, tieDSlot,
      tieDScale, tieDChartBase, frameMatrixOf, tieDFrameAtom, inv_one, inv_div, Matrix.mulVec,
      dotProduct, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_three, Pi.smul_apply,
      smul_eq_mul, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one, Bool.false_eq_true,
      ↓reduceIte] <;>
    split_tie_ring
  · exact atom_eq_frameChartRow_of_frame tieDFrame tieDSlot tieDScale tieDFrameAtom
      tieDFrameAtom_slot tieDScale_ne_zero splitTieDDesign tieDChartBase c hc

/-- **The anchor is the tie itself.**  The exact tie of type D is weakly dominated by
every one of its twelve tight triples. -/
theorem splitTieDDesign_dominates_tieDTight (k : Fin 12) :
    Dominates splitTieDDesign (tieDTight k) := by
  refine (dominates_iff_posSemidef_frameChartGap tieDFrame tieDSlot tieDCoef tieDScale
    tieDScale_sq splitTieDDesign (fun _ => rfl) _ isUnit_splitTieDDesign_frameMatrix
    tieDChartBase splitTieDDesign_atom_eq_chartRow _).mpr ?_
  rw [tieDChartGap_base]
  exact posSemidef_three_of_invariants
    (by rw [← tieDChartGap_base, frameChartGap_transpose])
    (le_trans (by norm_num) (tieDBaseGap_trace_ge k))
    (le_trans (by norm_num) (tieDBaseGap_secondInvariant_ge k))
    (le_of_eq (tieDBaseGap_det k).symm)


end TieD


end Gtz
