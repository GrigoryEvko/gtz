/-
# The first-order face cover of a pair, and the projected-share identity

Take a Parseval frame `b` of `ℝ^k` (every direction `u` has `∑ c, (b c ⬝ᵥ u)² = u ⬝ᵥ u`) and a
pair `x ≠ y` of frame vectors with a nonzero Gram determinant
`Δ = Gtz.pairGramDet (b x) (b y) = (b x ⬝ᵥ b x)(b y ⬝ᵥ b y) - (b x ⬝ᵥ b y)²`. Every other vector `b c` has a projection
`λ_c b x + μ_c b y` onto the plane of the pair (`Gtz.pairPlaneReadFirst`, `Gtz.pairPlaneReadSecond`).

## The projected-share identity

`Gtz.sum_sq_pairPlaneReadFirst`: the reads of the other vectors against `b x` have the square sum
`(b y ⬝ᵥ b y) / Δ - 1`. The proof reads Parseval at the dual vector of `b x` in the plane: it
reads `1` on `b x`, `0` on `b y` and `λ_c` on `b c`, and its energy is `(b y ⬝ᵥ b y) / Δ`. With the
projected share `s'_x = Δ / (b y ⬝ᵥ b y)` of `x` against `y`, the square sum is `1 / s'_x - 1`. The
chart form for a design is `Gtz.sum_sq_pairPlaneReadFirst_design`.

## The first-order face cover

At the weights where `x` and `y` have weight zero and each other atom `c` has the weight of its
normal part, `|b c - λ_c b x - μ_c b y|²`, every triple `{x, y, c}` is singular with the null
vector `(λ_c, μ_c, -1)` (`Gtz.pairPlaneRead_normal_equations`). A weight move `(δx, δy, δ)` into
the simplex changes the null value of the triple `{x, y, c}` at first order by the negative of
`λ_c² δx + μ_c² δy + δ_c`, up to a positive factor. `Gtz.firstOrderCover_iff` says that some
triple of the pair keeps a nonnegative first-order value in every such direction exactly when
`∑ λ_c² ≤ 1` and `∑ μ_c² ≤ 1`. With the identity above this is
`Gtz.firstOrderCover_iff_projectedShare`: both projected shares are at least `1/2`.
-/
import Mathlib
import Gtz.Design.DirectionBudget
import Gtz.LinAlg.ProjectionForm
import Gtz.Wave.PairGapFloor

namespace Gtz

open Matrix

variable {m k : ℕ}

/-- The coefficient of `b x` in the projection of `b c` onto the plane of `b x, b y`. -/
noncomputable def pairPlaneReadFirst (b : Fin m → Fin k → ℝ) (x y c : Fin m) : ℝ :=
  ((b y ⬝ᵥ b y) * (b x ⬝ᵥ b c) - (b x ⬝ᵥ b y) * (b y ⬝ᵥ b c)) / pairGramDet (b x) (b y)

/-- The coefficient of `b y` in the projection of `b c` onto the plane of `b x, b y`. -/
noncomputable def pairPlaneReadSecond (b : Fin m → Fin k → ℝ) (x y c : Fin m) : ℝ :=
  ((b x ⬝ᵥ b x) * (b y ⬝ᵥ b c) - (b x ⬝ᵥ b y) * (b x ⬝ᵥ b c)) / pairGramDet (b x) (b y)

/-- **THE NORMAL EQUATIONS.** The two reads solve the Gram system of the pair, so the residual
`b c - λ_c b x - μ_c b y` is orthogonal to the plane. At the normal-share weights this is the
statement that `(λ_c, μ_c, -1)` is a null vector of the triple `{x, y, c}`. -/
theorem pairPlaneRead_normal_equations (b : Fin m → Fin k → ℝ) {x y : Fin m}
    (hdet : pairGramDet (b x) (b y) ≠ 0) (c : Fin m) :
    (b x ⬝ᵥ b x) * pairPlaneReadFirst b x y c + (b x ⬝ᵥ b y) * pairPlaneReadSecond b x y c
        = b x ⬝ᵥ b c
      ∧ (b x ⬝ᵥ b y) * pairPlaneReadFirst b x y c + (b y ⬝ᵥ b y) * pairPlaneReadSecond b x y c
        = b y ⬝ᵥ b c := by
  unfold pairPlaneReadFirst pairPlaneReadSecond
  constructor
  · rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hdet]
    unfold pairGramDet
    ring
  · rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hdet]
    unfold pairGramDet
    ring

/-- The dual vector of `b x` in the plane of the pair. -/
private noncomputable def pairDualVector (b : Fin m → Fin k → ℝ) (x y : Fin m) : Fin k → ℝ :=
  ((pairGramDet (b x) (b y))⁻¹ * (b y ⬝ᵥ b y)) • b x - ((pairGramDet (b x) (b y))⁻¹ * (b x ⬝ᵥ b y)) • b y

private theorem dotProduct_pairDualVector (b : Fin m → Fin k → ℝ) (x y c : Fin m) :
    b c ⬝ᵥ pairDualVector b x y = pairPlaneReadFirst b x y c := by
  unfold pairDualVector pairPlaneReadFirst
  rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    dotProduct_comm (b c) (b x), dotProduct_comm (b c) (b y), div_eq_mul_inv]
  ring

private theorem pairDualVector_energy (b : Fin m → Fin k → ℝ) {x y : Fin m}
    (hdet : pairGramDet (b x) (b y) ≠ 0) :
    pairDualVector b x y ⬝ᵥ pairDualVector b x y = (b y ⬝ᵥ b y) / pairGramDet (b x) (b y) := by
  have hsymm : b y ⬝ᵥ b x = b x ⬝ᵥ b y := dotProduct_comm _ _
  have hdef : pairGramDet (b x) (b y) = (b x ⬝ᵥ b x) * (b y ⬝ᵥ b y) - (b x ⬝ᵥ b y) ^ 2 := rfl
  unfold pairDualVector
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    hsymm]
  set Δ := pairGramDet (b x) (b y) with hΔ
  rw [div_eq_mul_inv]
  have hinv : Δ * Δ⁻¹ = 1 := mul_inv_cancel₀ hdet
  have hexpand : (Δ⁻¹ * (b y ⬝ᵥ b y)) * ((Δ⁻¹ * (b y ⬝ᵥ b y)) * (b x ⬝ᵥ b x)
        - (Δ⁻¹ * (b x ⬝ᵥ b y)) * (b x ⬝ᵥ b y))
      - (Δ⁻¹ * (b x ⬝ᵥ b y)) * ((Δ⁻¹ * (b y ⬝ᵥ b y)) * (b x ⬝ᵥ b y)
        - (Δ⁻¹ * (b x ⬝ᵥ b y)) * (b y ⬝ᵥ b y))
      = (b y ⬝ᵥ b y) * Δ⁻¹ * (Δ * Δ⁻¹) := by
    rw [hdef]
    ring
  rw [hinv, mul_one] at hexpand
  linear_combination hexpand

/-- **THE PROJECTED-SHARE IDENTITY.** In a Parseval frame, the reads against `b x` of all the
vectors other than `b x` and `b y` have the square sum `(b y ⬝ᵥ b y) / Δ - 1`. -/
theorem sum_sq_pairPlaneReadFirst {b : Fin m → Fin k → ℝ}
    (hparseval : ∀ u : Fin k → ℝ, ∑ c, (b c ⬝ᵥ u) ^ 2 = u ⬝ᵥ u) {x y : Fin m} (hxy : x ≠ y)
    (hdet : pairGramDet (b x) (b y) ≠ 0) :
    ∑ c ∈ (Finset.univ.erase x).erase y, pairPlaneReadFirst b x y c ^ 2
      = (b y ⬝ᵥ b y) / pairGramDet (b x) (b y) - 1 := by
  have hsum := hparseval (pairDualVector b x y)
  simp only [dotProduct_pairDualVector] at hsum
  rw [pairDualVector_energy b hdet] at hsum
  have hreadX : pairPlaneReadFirst b x y x = 1 := by
    unfold pairPlaneReadFirst
    rw [dotProduct_comm (b y) (b x), div_eq_one_iff_eq hdet]
    unfold pairGramDet
    ring
  have hreadY : pairPlaneReadFirst b x y y = 0 := by
    unfold pairPlaneReadFirst
    have hnum : (b y ⬝ᵥ b y) * (b x ⬝ᵥ b y) - (b x ⬝ᵥ b y) * (b y ⬝ᵥ b y) = 0 := by ring
    rw [hnum, zero_div]
  have hyMem : y ∈ Finset.univ.erase x := Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), ← Finset.add_sum_erase _ _ hyMem,
    hreadX, hreadY] at hsum
  linarith

/-- The same identity for the reads against `b y`, by the symmetry of the pair. -/
theorem sum_sq_pairPlaneReadSecond {b : Fin m → Fin k → ℝ}
    (hparseval : ∀ u : Fin k → ℝ, ∑ c, (b c ⬝ᵥ u) ^ 2 = u ⬝ᵥ u) {x y : Fin m} (hxy : x ≠ y)
    (hdet : pairGramDet (b x) (b y) ≠ 0) :
    ∑ c ∈ (Finset.univ.erase x).erase y, pairPlaneReadSecond b x y c ^ 2
      = (b x ⬝ᵥ b x) / pairGramDet (b x) (b y) - 1 := by
  have hdetSwap : pairGramDet (b y) (b x) = pairGramDet (b x) (b y) := pairGramDet_comm _ _
  have hswap : ∀ c, pairPlaneReadSecond b x y c = pairPlaneReadFirst b y x c := by
    intro c
    unfold pairPlaneReadSecond pairPlaneReadFirst
    rw [hdetSwap, dotProduct_comm (b y) (b x)]
  have hset : (Finset.univ.erase x).erase y = (Finset.univ.erase y).erase x := by
    ext c
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    tauto
  simp only [hswap]
  rw [hset, sum_sq_pairPlaneReadFirst hparseval hxy.symm (by rwa [hdetSwap]), hdetSwap]

/-- **THE FIRST-ORDER COVER CRITERION.** For a nonempty finite set `E` and numbers `α e`, `β e`,
every move `(δx, δy, δ)` with `δx, δy ≥ 0` and zero total has some `e ∈ E` with
`α e δx + β e δy + δ e ≤ 0`, exactly when `∑ α ≤ 1` and `∑ β ≤ 1`. -/
theorem firstOrderCover_iff {ι : Type*} {E : Finset ι} (hE : E.Nonempty) (α β : ι → ℝ) :
    (∀ (dx dy : ℝ) (d : ι → ℝ), 0 ≤ dx → 0 ≤ dy → dx + dy + ∑ e ∈ E, d e = 0 →
        ∃ e ∈ E, α e * dx + β e * dy + d e ≤ 0)
      ↔ (∑ e ∈ E, α e ≤ 1 ∧ ∑ e ∈ E, β e ≤ 1) := by
  have hcard : (0 : ℝ) < E.card := by exact_mod_cast hE.card_pos
  constructor
  · intro hcover
    constructor
    · by_contra hbig
      push Not at hbig
      set excess := (∑ e ∈ E, α e - 1) / E.card with hexcess
      have hpos : 0 < excess := div_pos (by linarith) hcard
      obtain ⟨e, he, hle⟩ := hcover 1 0 (fun e => -α e + excess) (by norm_num) le_rfl (by
        rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_const, nsmul_eq_mul,
          hexcess, mul_div_cancel₀ _ hcard.ne']
        ring)
      linarith
    · by_contra hbig
      push Not at hbig
      set excess := (∑ e ∈ E, β e - 1) / E.card with hexcess
      have hpos : 0 < excess := div_pos (by linarith) hcard
      obtain ⟨e, he, hle⟩ := hcover 0 1 (fun e => -β e + excess) le_rfl (by norm_num) (by
        rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_const, nsmul_eq_mul,
          hexcess, mul_div_cancel₀ _ hcard.ne']
        ring)
      linarith
  · rintro ⟨hα, hβ⟩ dx dy d hdx hdy hzero
    by_contra hnone
    push Not at hnone
    have hsum : 0 < ∑ e ∈ E, (α e * dx + β e * dy + d e) :=
      Finset.sum_pos (fun e he => hnone e he) hE
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
      at hsum
    have h1 : (∑ e ∈ E, α e) * dx ≤ dx := by nlinarith
    have h2 : (∑ e ∈ E, β e) * dy ≤ dy := by nlinarith
    linarith

/-- **THE FACE COVER OF A PAIR.** In a Parseval frame, the first-order cover of the pair by the
squared plane reads holds exactly when both projected shares `Δ / (b y ⬝ᵥ b y)` and
`Δ / (b x ⬝ᵥ b x)` are at least `1/2`. -/
theorem firstOrderCover_iff_projectedShare {b : Fin m → Fin k → ℝ}
    (hparseval : ∀ u : Fin k → ℝ, ∑ c, (b c ⬝ᵥ u) ^ 2 = u ⬝ᵥ u) {x y : Fin m} (hxy : x ≠ y)
    (hdet : 0 < pairGramDet (b x) (b y)) (hx : 0 < b x ⬝ᵥ b x) (hy : 0 < b y ⬝ᵥ b y)
    (hothers : ((Finset.univ.erase x).erase y).Nonempty) :
    (∀ (dx dy : ℝ) (d : Fin m → ℝ), 0 ≤ dx → 0 ≤ dy →
        dx + dy + ∑ c ∈ (Finset.univ.erase x).erase y, d c = 0 →
        ∃ c ∈ (Finset.univ.erase x).erase y,
          pairPlaneReadFirst b x y c ^ 2 * dx + pairPlaneReadSecond b x y c ^ 2 * dy + d c ≤ 0)
      ↔ (1 / 2 ≤ pairGramDet (b x) (b y) / (b y ⬝ᵥ b y)
          ∧ 1 / 2 ≤ pairGramDet (b x) (b y) / (b x ⬝ᵥ b x)) := by
  rw [firstOrderCover_iff hothers, sum_sq_pairPlaneReadFirst hparseval hxy hdet.ne',
    sum_sq_pairPlaneReadSecond hparseval hxy hdet.ne']
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · rw [le_div_iff₀ hy]
      have := (div_le_iff₀ hdet).mp (by linarith : (b y ⬝ᵥ b y) / pairGramDet (b x) (b y) ≤ 2)
      linarith
    · rw [le_div_iff₀ hx]
      have := (div_le_iff₀ hdet).mp (by linarith : (b x ⬝ᵥ b x) / pairGramDet (b x) (b y) ≤ 2)
      linarith
  · rintro ⟨h1, h2⟩
    constructor
    · have : (b y ⬝ᵥ b y) / pairGramDet (b x) (b y) ≤ 2 := by
        rw [div_le_iff₀ hdet]
        rw [le_div_iff₀ hy] at h1
        linarith
      linarith
    · have : (b x ⬝ᵥ b x) / pairGramDet (b x) (b y) ≤ 2 := by
        rw [div_le_iff₀ hdet]
        rw [le_div_iff₀ hx] at h2
        linarith
      linarith

/-- The chart rows `√t_c g_c` of a design form a Parseval frame. -/
theorem parseval_scaledRows (D : WeightedDesign m k) (u : Fin k → ℝ) :
    ∑ c, ((Real.sqrt (D.weight c) • D.atom c) ⬝ᵥ u) ^ 2 = u ⬝ᵥ u := by
  rw [← sum_weight_mul_sq_reading D u]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [smul_dotProduct, smul_eq_mul, mul_pow, Real.sq_sqrt (D.weight_pos c).le]

/-- The chart entries are the pairings of the chart rows. -/
theorem scaledRows_dotProduct (D : WeightedDesign m k) (c d : Fin m) :
    (Real.sqrt (D.weight c) • D.atom c) ⬝ᵥ (Real.sqrt (D.weight d) • D.atom d)
      = projectionOfDesign D c d := by
  rw [projectionOfDesign_apply, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- **THE PROJECTED-SHARE IDENTITY IN THE CHART.** For a design and a pair `x ≠ y` with
`P_xx P_yy - P_xy² ≠ 0`, the plane reads of the other chart rows against `x` have the square sum
`P_yy / (P_xx P_yy - P_xy²) - 1`, that is `1 / s'_x - 1` with `s'_x = P_xx - P_xy² / P_yy`. -/
theorem sum_sq_pairPlaneReadFirst_design (D : WeightedDesign m k) {x y : Fin m} (hxy : x ≠ y)
    (hdet : projectionOfDesign D x x * projectionOfDesign D y y
      - projectionOfDesign D x y ^ 2 ≠ 0) :
    ∑ c ∈ (Finset.univ.erase x).erase y,
        pairPlaneReadFirst (fun c => Real.sqrt (D.weight c) • D.atom c) x y c ^ 2
      = projectionOfDesign D y y
          / (projectionOfDesign D x x * projectionOfDesign D y y - projectionOfDesign D x y ^ 2)
        - 1 := by
  have hgram : pairGramDet (Real.sqrt (D.weight x) • D.atom x) (Real.sqrt (D.weight y) • D.atom y)
      = projectionOfDesign D x x * projectionOfDesign D y y - projectionOfDesign D x y ^ 2 := by
    unfold pairGramDet
    simp only [scaledRows_dotProduct]
  rw [sum_sq_pairPlaneReadFirst (parseval_scaledRows D) hxy (by rwa [hgram]), hgram]
  simp only [scaledRows_dotProduct]

end Gtz
