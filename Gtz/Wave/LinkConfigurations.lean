/-
# The link configurations of a crux (agent LA2, unwired)

This file gives kernel proofs of the four configuration lemmas of agent CF1 (report cf1,
sections 2, 3 and 6).  With the C-configuration lemma of `Gtz/Wave/LightAtomParallel.lean`,
they make the rungs fifteen to twenty of the crux ladder theorems.

Each lemma is a statement on vectors of `ℝ³`, with no weights and no Parseval identity.  Three
vectors `x, y, z` are tight when `Gtz.IsTightGap (Gtz.lightTripleGap x y z)` holds: the sum of
the three atoms minus the identity is positive semidefinite and singular.

## The link of a center

Fix a center `z` with `|z| > 1`, and put `σ = |z|² - 1`.  The link form is
`linkForm z x y = σ (x ⬝ y) - (z ⬝ x) (z ⬝ y)`.  It is `σ` times the form `xᵀ E y` of CF1, with
`E = 1 - z zᵀ / σ`.  The link excess of `x` is `α_x = linkForm z x x - σ`.

* `Gtz.LinkConfig.isTightGap_iff_link` (tool B of CF1): the triple `z, x, y` is tight if and
  only if `α_x ≥ 0`, `α_y ≥ 0` and `α_x α_y = (linkForm z x y)²`.
* `Gtz.LinkConfig.one_le_of_isTightGap`: the center of a tight triple has `|z| ≥ 1`.
* `Gtz.LinkConfig.dot_eq_zero_of_unit`: if `|z| = 1`, the center is orthogonal to the two
  other vectors of a tight triple.
* `Gtz.LinkConfig.exists_comb_linkForm_nonpos`: each three vectors have a nontrivial
  combination with a link form of zero or less, because `linkForm z z z = -|z|²`.  This lemma
  replaces the signature facts (i) and (ii) of the brief.
* `Gtz.LinkConfig.link_triangle` (the triangle law): the product of the three link forms of a
  link triangle is negative.
* `Gtz.LinkConfig.hub_sign`: in a link triangle with the hub `u`, `α_u β_vw = -β_uv β_uw`.
  This sign rule replaces the sign changes of CF1, and the proofs use no square root.

## The four lemmas

* LINK8 (`Gtz.LinkConfig.link8_parallel_or_split`): a link that holds `K₅` minus a matching
  `{x, x'}, {y, y'}` makes `x'` parallel to `x`, or `y'` parallel to `y`, or `z` a unit vector
  orthogonal to the five other vectors.
* K4LINK (`Gtz.LinkConfig.k4Link_unit_and_orthogonal`): a link that holds `K₄` makes `z` a unit
  vector orthogonal to the four vectors.  SPLIT7 (`Gtz.LinkConfig.split7_unit_and_orthogonal`)
  adds one more vector.  FAN7 (`Gtz.LinkConfig.false_of_fan7`) comes from K4LINK.
* PLANE8: the plane lemma `Gtz.LinkConfig.exists_plane_of_tight` (Lemma P of CF1) and
  `Gtz.LinkConfig.false_of_plane8`.  The proof uses the link of the common label `l`.

## The crux forms and the rungs

Each argmax triple of a crux is tight for the scaled atoms
(`Gtz.SixThreeCrux.isTightGap_cruxScaledAtom`).  A parallel pair of scaled atoms is against
`Gtz.SixThreeCrux.hasNoParallelPair`.  A unit scaled atom orthogonal to the five other scaled
atoms is against `Gtz.SixThreeCrux.hasStrictlyDominatingCoSingletons`.  This gives
`Gtz.SixThreeCrux.false_of_linkEight_mem_chartArgmaxFamily` and three more crux forms.

Each family of fifteen or more triples of `Fin 6` holds a C-configuration or a LINK8
(`Gtz.exists_cConfiguration_or_linkEight_of_fifteen_le_card`).  Then a crux has a maximum of
fourteen active blocks (`Gtz.SixThreeCrux.card_chartArgmaxFamily_le_fourteen`), and the rungs
fifteen to twenty of the index ladder are theorems
(`Gtz.isSixThreeActiveCountExcluded_of_fifteen_le`).

## The field

Each lemma is real-only.  The real field enters in
`Gtz.LinkConfig.exists_comb_linkForm_nonpos` (the signature of the link form) and in
`Gtz.LinkConfig.hub_sign` (a real product with a negative sign).  Over the complex field the
link products are unit complex numbers, and the sign rule is not true (CF1, sections 3.4 and
6.2).

## Reused names

`Gtz.lightTripleGap`, `Gtz.IsTightGap`, `Gtz.IsCConfiguration`, `Gtz.cruxScaledAtom`,
`Gtz.SixThreeCrux.isTightGap_cruxScaledAtom`,
`Gtz.SixThreeCrux.false_of_cConfiguration_mem_chartArgmaxFamily`,
`Gtz.LightAtom.quad_nonneg`, `Gtz.LightAtom.dot_self_nonneg'`, `Gtz.LightAtom.dot_self_pos`,
`Gtz.LightAtom.triple_ne_zero_of_heavy`, `Gtz.transpose_mul_self_eq_sum_rows`,
`Gtz.posSemidef_transpose_mul_sub_one_comm`, `Gtz.det_transpose_mul_sub_one_comm`,
`Gtz.vecMulVec_mulVec_eq`, `Gtz.SixThreeCrux.exists_multiplier_isChartStationaryData`,
`Gtz.SixThreeCrux.weight_add_value_pos` and `Gtz.mem_chartArgmaxFamily_iff` come from the tree.
-/
import Mathlib
import Gtz.Wave.LightAtomParallel

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

namespace LinkConfig

open LightAtom

/-! ## The Gram form of a tight triple -/

/-- The quadratic form of a symmetric `3 × 3` matrix. -/
theorem quad_sym3 (a b c d e f t u w : ℝ) :
    ![t, u, w] ⬝ᵥ (!![a, b, c; b, d, e; c, e, f] *ᵥ ![t, u, w])
      = a * t ^ 2 + d * u ^ 2 + f * w ^ 2 + 2 * t * u * b + 2 * t * w * c
        + 2 * u * w * e := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

/-- The determinant of a symmetric `3 × 3` matrix. -/
theorem det_sym3 (a b c d e f : ℝ) :
    (!![a, b, c; b, d, e; c, e, f]).det
      = a * d * f - a * e ^ 2 - b ^ 2 * f + 2 * b * c * e - c ^ 2 * d := by
  simp [Matrix.det_fin_three]
  ring

/-- **The Gram form of a tight triple.**  The gap of `z, x, y` is positive semidefinite and
singular.  Then the Gram matrix of the three vectors minus the identity is positive
semidefinite and singular.  The first part gives the form of this matrix, and the second
part gives its determinant. -/
theorem gram_of_isTightGap {z x y : Fin 3 → ℝ} (h : IsTightGap (lightTripleGap z x y)) :
    (∀ t u w : ℝ, 0 ≤ (z ⬝ᵥ z - 1) * t ^ 2 + (x ⬝ᵥ x - 1) * u ^ 2 + (y ⬝ᵥ y - 1) * w ^ 2
      + 2 * t * u * (z ⬝ᵥ x) + 2 * t * w * (z ⬝ᵥ y) + 2 * u * w * (x ⬝ᵥ y)) ∧
    (z ⬝ᵥ z - 1) * (x ⬝ᵥ x - 1) * (y ⬝ᵥ y - 1) - (z ⬝ᵥ z - 1) * (x ⬝ᵥ y) ^ 2
      - (z ⬝ᵥ x) ^ 2 * (y ⬝ᵥ y - 1) + 2 * (z ⬝ᵥ x) * (z ⬝ᵥ y) * (x ⬝ᵥ y)
      - (z ⬝ᵥ y) ^ 2 * (x ⬝ᵥ x - 1) = 0 := by
  set rows : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![z, x, y] with hrows
  have hsum : rowsᵀ * rows - 1 = lightTripleGap z x y := by
    rw [transpose_mul_self_eq_sum_rows, Fin.sum_univ_three, lightTripleGap]
    rfl
  have hpsd : (rows * rowsᵀ - 1).PosSemidef :=
    (posSemidef_transpose_mul_sub_one_comm rows).mp (hsum ▸ h.1)
  have hdet : (rows * rowsᵀ - 1).det = 0 := by
    rw [← det_transpose_mul_sub_one_comm, hsum]
    exact h.2
  have hentry : rows * rowsᵀ - 1 = !![z ⬝ᵥ z - 1, z ⬝ᵥ x, z ⬝ᵥ y; z ⬝ᵥ x, x ⬝ᵥ x - 1, x ⬝ᵥ y;
      z ⬝ᵥ y, x ⬝ᵥ y, y ⬝ᵥ y - 1] := by
    ext i j
    rw [Matrix.sub_apply, Matrix.mul_apply']
    fin_cases i <;> fin_cases j <;> simp [hrows] <;>
      first
        | rfl
        | exact dotProduct_comm x z
        | exact dotProduct_comm y z
        | exact dotProduct_comm y x
  refine ⟨fun t u w => ?_, ?_⟩
  · have hq := quad_nonneg hpsd ![t, u, w]
    rw [hentry, quad_sym3] at hq
    linarith
  · rw [hentry, det_sym3] at hdet
    linarith

/-- A tight triple has a center of square norm one or more. -/
theorem one_le_of_isTightGap {z x y : Fin 3 → ℝ} (h : IsTightGap (lightTripleGap z x y)) :
    1 ≤ z ⬝ᵥ z := by
  have hq := (gram_of_isTightGap h).1 1 0 0
  linarith

/-- **A unit center is orthogonal to the two other vectors.**  The center `z` of a tight
triple has the square norm one.  Then `z` is orthogonal to the two other vectors.  The Gram
matrix minus the identity is positive semidefinite, and it has a zero diagonal entry. -/
theorem dot_eq_zero_of_unit {z x y : Fin 3 → ℝ} (h : IsTightGap (lightTripleGap z x y))
    (hz : z ⬝ᵥ z = 1) : z ⬝ᵥ x = 0 ∧ z ⬝ᵥ y = 0 := by
  have hx := (gram_of_isTightGap h).1 (-(x ⬝ᵥ x)) (z ⬝ᵥ x) 0
  have hy := (gram_of_isTightGap h).1 (-(y ⬝ᵥ y)) 0 (z ⬝ᵥ y)
  rw [hz] at hx hy
  have hxx := dot_self_nonneg' x
  have hyy := dot_self_nonneg' y
  constructor
  · nlinarith [sq_nonneg (z ⬝ᵥ x), mul_nonneg hxx (sq_nonneg (z ⬝ᵥ x))]
  · nlinarith [sq_nonneg (z ⬝ᵥ y), mul_nonneg hyy (sq_nonneg (z ⬝ᵥ y))]

/-! ## The link form of a center -/

/-- The link form of the center `z`: `(|z|² - 1) (x ⬝ y) - (z ⬝ x) (z ⬝ y)`.  For
`|z| > 1` it is `|z|² - 1` times the form `xᵀ E y` of CF1, with
`E = 1 - z zᵀ / (|z|² - 1)`. -/
def linkForm (z x y : Fin 3 → ℝ) : ℝ :=
  (z ⬝ᵥ z - 1) * (x ⬝ᵥ y) - (z ⬝ᵥ x) * (z ⬝ᵥ y)

/-- The link excess of a vector: its link form minus `|z|² - 1`. -/
def linkExcess (z x : Fin 3 → ℝ) : ℝ :=
  linkForm z x x - (z ⬝ᵥ z - 1)

/-- The link form is symmetric. -/
theorem linkForm_comm (z x y : Fin 3 → ℝ) : linkForm z x y = linkForm z y x := by
  simp only [linkForm, dotProduct_comm x y]
  ring

/-- The link form is linear in its second vector, for a combination of three vectors. -/
theorem linkForm_comb_right (z v v₁ v₂ v₃ : Fin 3 → ℝ) (c₁ c₂ c₃ : ℝ) :
    linkForm z v (c₁ • v₁ + c₂ • v₂ + c₃ • v₃)
      = c₁ * linkForm z v v₁ + c₂ * linkForm z v v₂ + c₃ * linkForm z v v₃ := by
  simp only [linkForm, dotProduct_add, dotProduct_smul, smul_eq_mul]
  ring

/-- The link form is linear in its second vector, for a combination of four vectors. -/
theorem linkForm_comb4_right (z v v₁ v₂ v₃ v₄ : Fin 3 → ℝ) (c₁ c₂ c₃ c₄ : ℝ) :
    linkForm z v (c₁ • v₁ + c₂ • v₂ + c₃ • v₃ + c₄ • v₄)
      = c₁ * linkForm z v v₁ + c₂ * linkForm z v v₂ + c₃ * linkForm z v v₃
        + c₄ * linkForm z v v₄ := by
  simp only [linkForm, dotProduct_add, dotProduct_smul, smul_eq_mul]
  ring

/-- The link form is linear in its second vector, for a combination of two vectors. -/
theorem linkForm_comb2_right (z v v₁ v₂ : Fin 3 → ℝ) (c₁ c₂ : ℝ) :
    linkForm z v (c₁ • v₁ - c₂ • v₂) = c₁ * linkForm z v v₁ - c₂ * linkForm z v v₂ := by
  simp only [linkForm, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  ring

/-- The link form of a combination of three vectors with itself. -/
theorem linkForm_comb_self (z v₁ v₂ v₃ : Fin 3 → ℝ) (c₁ c₂ c₃ : ℝ) :
    linkForm z (c₁ • v₁ + c₂ • v₂ + c₃ • v₃) (c₁ • v₁ + c₂ • v₂ + c₃ • v₃)
      = c₁ ^ 2 * linkForm z v₁ v₁ + c₂ ^ 2 * linkForm z v₂ v₂ + c₃ ^ 2 * linkForm z v₃ v₃
        + 2 * c₁ * c₂ * linkForm z v₁ v₂ + 2 * c₁ * c₃ * linkForm z v₁ v₃
        + 2 * c₂ * c₃ * linkForm z v₂ v₃ := by
  rw [linkForm_comm, linkForm_comb_right, linkForm_comm z _ v₁, linkForm_comm z _ v₂,
    linkForm_comm z _ v₃, linkForm_comb_right, linkForm_comb_right, linkForm_comb_right,
    linkForm_comm z v₂ v₁, linkForm_comm z v₃ v₁, linkForm_comm z v₃ v₂]
  ring

/-- The link form of the center with itself is `-|z|²`. -/
theorem linkForm_self_center (z : Fin 3 → ℝ) : linkForm z z z = -(z ⬝ᵥ z) := by
  simp only [linkForm]
  ring

/-- The link form against a vector is the dot product with the vector
`(|z|² - 1) d - (z ⬝ d) z`. -/
theorem linkForm_eq_dot (z v d : Fin 3 → ℝ) :
    linkForm z v d = v ⬝ᵥ ((z ⬝ᵥ z - 1) • d - (z ⬝ᵥ d) • z) := by
  simp only [linkForm, dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_comm v z]
  ring

/-- **The link condition of a tight triple.**  The center `z` has `|z| > 1`, and the triple
`z, x, y` is tight.  Then the two link excesses are not negative, and their product is the
square of the link form.  This is the Schur complement of CF1 at the positive pivot
`|z|² - 1`. -/
theorem link_reading {z x y : Fin 3 → ℝ} (hz : 1 < z ⬝ᵥ z)
    (h : IsTightGap (lightTripleGap z x y)) :
    0 ≤ linkExcess z x ∧ 0 ≤ linkExcess z y ∧
      linkExcess z x * linkExcess z y = linkForm z x y ^ 2 := by
  obtain ⟨hform, hdet⟩ := gram_of_isTightGap h
  have hσ : 0 < z ⬝ᵥ z - 1 := by linarith
  have hx := hform (-(z ⬝ᵥ x)) (z ⬝ᵥ z - 1) 0
  have hy := hform (-(z ⬝ᵥ y)) 0 (z ⬝ᵥ z - 1)
  have hx' : (z ⬝ᵥ z - 1) * linkExcess z x ≥ 0 := by
    simp only [linkExcess, linkForm]
    nlinarith
  have hy' : (z ⬝ᵥ z - 1) * linkExcess z y ≥ 0 := by
    simp only [linkExcess, linkForm]
    nlinarith
  refine ⟨nonneg_of_mul_nonneg_right hx' hσ, nonneg_of_mul_nonneg_right hy' hσ, ?_⟩
  simp only [linkExcess, linkForm]
  linear_combination (z ⬝ᵥ z - 1) * hdet

/-! ## Cramer identities in dimension three -/

/-- **The Cramer identity.**  The coordinates of a vector `x` in the frame `v₁, v₂, v₃`,
times the triple product. -/
theorem cramer3 (v₁ v₂ v₃ x : Fin 3 → ℝ) :
    (x ⬝ᵥ (v₂ ⨯₃ v₃)) • v₁ + (x ⬝ᵥ (v₃ ⨯₃ v₁)) • v₂ + (x ⬝ᵥ (v₁ ⨯₃ v₂)) • v₃
      = (v₁ ⬝ᵥ (v₂ ⨯₃ v₃)) • x := by
  funext i
  fin_cases i <;> simp [cross_apply, dotProduct, Fin.sum_univ_three] <;> ring

/-- **The dual Cramer identity.**  A vector, times the triple product of a frame, from its
dot products with the frame. -/
theorem dual_cramer3 (v₁ v₂ v₃ m : Fin 3 → ℝ) :
    (m ⬝ᵥ v₁) • (v₂ ⨯₃ v₃) + (m ⬝ᵥ v₂) • (v₃ ⨯₃ v₁) + (m ⬝ᵥ v₃) • (v₁ ⨯₃ v₂)
      = (v₁ ⬝ᵥ (v₂ ⨯₃ v₃)) • m := by
  funext i
  fin_cases i <;> simp [cross_apply, dotProduct, Fin.sum_univ_three] <;> ring

/-- A vector orthogonal to a frame with a nonzero triple product is zero. -/
theorem eq_zero_of_orthogonal_frame {v₁ v₂ v₃ m : Fin 3 → ℝ}
    (hτ : v₁ ⬝ᵥ (v₂ ⨯₃ v₃) ≠ 0) (h₁ : m ⬝ᵥ v₁ = 0) (h₂ : m ⬝ᵥ v₂ = 0) (h₃ : m ⬝ᵥ v₃ = 0) :
    m = 0 := by
  have h := dual_cramer3 v₁ v₂ v₃ m
  rw [h₁, h₂, h₃, zero_smul, zero_smul, zero_smul, add_zero, add_zero] at h
  exact (smul_eq_zero.mp h.symm).resolve_left hτ

/-- Three vectors with a zero triple product have a nontrivial null combination. -/
theorem exists_null_comb {v₁ v₂ v₃ : Fin 3 → ℝ} (hτ : v₁ ⬝ᵥ (v₂ ⨯₃ v₃) = 0) :
    ∃ c₁ c₂ c₃ : ℝ, (c₁ ≠ 0 ∨ c₂ ≠ 0 ∨ c₃ ≠ 0) ∧ c₁ • v₁ + c₂ • v₂ + c₃ • v₃ = 0 := by
  rw [triple_product_eq_det] at hτ
  obtain ⟨c, hc, hcv⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hτ
  refine ⟨c 0, c 1, c 2, ?_, ?_⟩
  · by_contra hall
    push Not at hall
    apply hc
    funext i
    fin_cases i
    · exact hall.1
    · exact hall.2.1
    · exact hall.2.2
  · rw [← hcv]
    funext j
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three]

/-- A nontrivial triple of reals has a positive sum of squares. -/
theorem sum_sq_pos {c₁ c₂ c₃ : ℝ} (hc : c₁ ≠ 0 ∨ c₂ ≠ 0 ∨ c₃ ≠ 0) :
    0 < c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2 := by
  rcases hc with h | h | h
  · have := pow_pos (abs_pos.mpr h) 2
    rw [sq_abs] at this
    positivity
  · have := pow_pos (abs_pos.mpr h) 2
    rw [sq_abs] at this
    positivity
  · have := pow_pos (abs_pos.mpr h) 2
    rw [sq_abs] at this
    positivity

/-- **THE NEGATIVE DIRECTION.**  The center `z` has `|z| > 1`.  Then each three vectors
have a nontrivial combination with a link form of zero or less.  If the triple product `τ` of
the three vectors is zero, a null combination gives the value zero.  If not, the combination
that is equal to `τ z` gives the value `-τ² |z|²`.  This is the real-only step.  The link form
has the signature `(2, 1)`, and this lemma replaces the signature facts of CF1. -/
theorem exists_comb_linkForm_nonpos {z : Fin 3 → ℝ} (hz : 1 < z ⬝ᵥ z) (v₁ v₂ v₃ : Fin 3 → ℝ) :
    ∃ c₁ c₂ c₃ : ℝ, (c₁ ≠ 0 ∨ c₂ ≠ 0 ∨ c₃ ≠ 0) ∧
      linkForm z (c₁ • v₁ + c₂ • v₂ + c₃ • v₃) (c₁ • v₁ + c₂ • v₂ + c₃ • v₃) ≤ 0 := by
  by_cases hτ : v₁ ⬝ᵥ (v₂ ⨯₃ v₃) = 0
  · obtain ⟨c₁, c₂, c₃, hc, hnull⟩ := exists_null_comb hτ
    refine ⟨c₁, c₂, c₃, hc, ?_⟩
    rw [hnull]
    simp [linkForm]
  · refine ⟨z ⬝ᵥ (v₂ ⨯₃ v₃), z ⬝ᵥ (v₃ ⨯₃ v₁), z ⬝ᵥ (v₁ ⨯₃ v₂), ?_, ?_⟩
    · by_contra hall
      push Not at hall
      have h := cramer3 v₁ v₂ v₃ z
      rw [hall.1, hall.2.1, hall.2.2, zero_smul, zero_smul, zero_smul, add_zero,
        add_zero] at h
      have hz0 : z = 0 := (smul_eq_zero.mp h.symm).resolve_left hτ
      rw [hz0, dotProduct_zero] at hz
      linarith
    · rw [cramer3]
      have hself : linkForm z ((v₁ ⬝ᵥ (v₂ ⨯₃ v₃)) • z) ((v₁ ⬝ᵥ (v₂ ⨯₃ v₃)) • z)
          = (v₁ ⬝ᵥ (v₂ ⨯₃ v₃)) ^ 2 * linkForm z z z := by
        simp only [linkForm, dotProduct_smul, smul_dotProduct, smul_eq_mul]
        ring
      rw [hself, linkForm_self_center]
      nlinarith [sq_nonneg (v₁ ⬝ᵥ (v₂ ⨯₃ v₃))]

/-! ## The triangle law -/

/-- The arithmetic and geometric means: `C² = P Q` with `P, Q ≥ 0` gives `2 C ≤ P + Q`. -/
theorem two_mul_le_add_of_sq_eq {P Q C : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) (h : C ^ 2 = P * Q) :
    2 * C ≤ P + Q := by
  nlinarith [sq_nonneg (P - Q), mul_nonneg hP hQ]

/-- **THE LINK CONDITION IS AN EQUIVALENCE (TOOL B OF CF1, section 3.3).**  The center `z`
has `|z| > 1`.  Then the triple `z, x, y` is tight if and only if the two link excesses are not
negative and their product is the square of the link form.  The opposite direction uses the
identity `σ F = (σ t + (z ⬝ x) u + (z ⬝ y) w)² + α_x u² + 2 β u w + α_y w²` for the Gram
form `F`, with `σ = |z|² - 1`. -/
theorem isTightGap_iff_link {z x y : Fin 3 → ℝ} (hz : 1 < z ⬝ᵥ z) :
    IsTightGap (lightTripleGap z x y) ↔
      0 ≤ linkExcess z x ∧ 0 ≤ linkExcess z y ∧
        linkExcess z x * linkExcess z y = linkForm z x y ^ 2 := by
  refine ⟨link_reading hz, fun ⟨hax, hay, hxy⟩ => ?_⟩
  have hσ : 0 < z ⬝ᵥ z - 1 := sub_pos.mpr hz
  set rows : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![z, x, y] with hrows
  have hsum : rowsᵀ * rows - 1 = lightTripleGap z x y := by
    rw [transpose_mul_self_eq_sum_rows, Fin.sum_univ_three, lightTripleGap]
    rfl
  have hentry : rows * rowsᵀ - 1 = !![z ⬝ᵥ z - 1, z ⬝ᵥ x, z ⬝ᵥ y; z ⬝ᵥ x, x ⬝ᵥ x - 1, x ⬝ᵥ y;
      z ⬝ᵥ y, x ⬝ᵥ y, y ⬝ᵥ y - 1] := by
    ext i j
    rw [Matrix.sub_apply, Matrix.mul_apply']
    fin_cases i <;> fin_cases j <;> simp [hrows] <;>
      first
        | rfl
        | exact dotProduct_comm x z
        | exact dotProduct_comm y z
        | exact dotProduct_comm y x
  have hpsd : (rows * rowsᵀ - 1).PosSemidef := by
    rw [hentry]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun c => ?_
    · ext i j
      fin_cases i <;> fin_cases j <;> simp
    · have hc : c = ![c 0, c 1, c 2] := by
        funext i
        fin_cases i <;> rfl
      rw [star_trivial, hc, quad_sym3]
      have hamgm := two_mul_le_add_of_sq_eq (mul_nonneg hax (sq_nonneg (c 1)))
        (mul_nonneg hay (sq_nonneg (c 2))) (C := -(linkForm z x y * c 1 * c 2))
        (by linear_combination (-(c 1) ^ 2 * (c 2) ^ 2) * hxy)
      have hkey : (z ⬝ᵥ z - 1) * ((z ⬝ᵥ z - 1) * c 0 ^ 2 + (x ⬝ᵥ x - 1) * c 1 ^ 2
          + (y ⬝ᵥ y - 1) * c 2 ^ 2 + 2 * c 0 * c 1 * (z ⬝ᵥ x) + 2 * c 0 * c 2 * (z ⬝ᵥ y)
          + 2 * c 1 * c 2 * (x ⬝ᵥ y))
          = ((z ⬝ᵥ z - 1) * c 0 + (z ⬝ᵥ x) * c 1 + (z ⬝ᵥ y) * c 2) ^ 2
            + linkExcess z x * c 1 ^ 2 + 2 * linkForm z x y * c 1 * c 2
            + linkExcess z y * c 2 ^ 2 := by
        simp only [linkExcess, linkForm]
        ring
      have hnn : 0 ≤ (z ⬝ᵥ z - 1) * ((z ⬝ᵥ z - 1) * c 0 ^ 2 + (x ⬝ᵥ x - 1) * c 1 ^ 2
          + (y ⬝ᵥ y - 1) * c 2 ^ 2 + 2 * c 0 * c 1 * (z ⬝ᵥ x) + 2 * c 0 * c 2 * (z ⬝ᵥ y)
          + 2 * c 1 * c 2 * (x ⬝ᵥ y)) := by
        rw [hkey]
        nlinarith [sq_nonneg ((z ⬝ᵥ z - 1) * c 0 + (z ⬝ᵥ x) * c 1 + (z ⬝ᵥ y) * c 2)]
      exact nonneg_of_mul_nonneg_right hnn hσ
  refine ⟨?_, ?_⟩
  · rw [← hsum]
    exact (posSemidef_transpose_mul_sub_one_comm rows).mpr hpsd
  · rw [← hsum, det_transpose_mul_sub_one_comm, hentry, det_sym3]
    have hid : (z ⬝ᵥ z - 1) * ((z ⬝ᵥ z - 1) * (x ⬝ᵥ x - 1) * (y ⬝ᵥ y - 1)
        - (z ⬝ᵥ z - 1) * (x ⬝ᵥ y) ^ 2 - (z ⬝ᵥ x) ^ 2 * (y ⬝ᵥ y - 1)
        + 2 * (z ⬝ᵥ x) * (z ⬝ᵥ y) * (x ⬝ᵥ y) - (z ⬝ᵥ y) ^ 2 * (x ⬝ᵥ x - 1))
        = linkExcess z x * linkExcess z y - linkForm z x y ^ 2 := by
      simp only [linkExcess, linkForm]
      ring
    rw [hxy, sub_self] at hid
    exact (mul_eq_zero.mp hid).resolve_left hσ.ne'

/-- **A link matrix with a nonnegative triangle product is positive semidefinite.**  The
diagonal entries `a₁, a₂, a₃` are not negative.  The square of each off-diagonal entry is the
product of its two diagonal entries.  The product of the three off-diagonal entries is not
negative. -/
theorem linkMatrix_form_nonneg {a₁ a₂ a₃ b₁₂ b₁₃ b₂₃ : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (ha₃ : 0 ≤ a₃) (h₁₂ : a₁ * a₂ = b₁₂ ^ 2) (h₁₃ : a₁ * a₃ = b₁₃ ^ 2)
    (h₂₃ : a₂ * a₃ = b₂₃ ^ 2) (hprod : 0 ≤ b₁₂ * b₁₃ * b₂₃) (c₁ c₂ c₃ : ℝ) :
    0 ≤ a₁ * c₁ ^ 2 + a₂ * c₂ ^ 2 + a₃ * c₃ ^ 2 + 2 * c₁ * c₂ * b₁₂ + 2 * c₁ * c₃ * b₁₃
      + 2 * c₂ * c₃ * b₂₃ := by
  rcases ha₁.lt_or_eq with hpos | hzero
  · have hsplit : (b₁₂ * b₁₃ - a₁ * b₂₃) * (b₁₂ * b₁₃ + a₁ * b₂₃) = 0 := by
      linear_combination (b₁₃ ^ 2) * h₁₂.symm + a₁ * a₂ * h₁₃.symm - a₁ ^ 2 * h₂₃.symm
    have hkey : b₁₂ * b₁₃ = a₁ * b₂₃ := by
      rcases mul_eq_zero.mp hsplit with h | h
      · linarith
      · have hneg : b₁₂ * b₁₃ * b₂₃ = -(a₁ * b₂₃ ^ 2) := by linear_combination b₂₃ * h
        have hb : a₁ * b₂₃ ^ 2 = 0 := by nlinarith [mul_nonneg hpos.le (sq_nonneg b₂₃)]
        have hb' : b₂₃ = 0 := by
          rcases mul_eq_zero.mp hb with h' | h'
          · linarith
          · exact pow_eq_zero_iff (two_ne_zero) |>.mp h'
        have hzero : b₁₂ * b₁₃ = 0 := by
          rw [hb', mul_zero, add_zero] at h
          exact h
        rw [hb', mul_zero]
        exact hzero
    have hsq : a₁ * (a₁ * c₁ ^ 2 + a₂ * c₂ ^ 2 + a₃ * c₃ ^ 2 + 2 * c₁ * c₂ * b₁₂
        + 2 * c₁ * c₃ * b₁₃ + 2 * c₂ * c₃ * b₂₃)
        = (a₁ * c₁ + b₁₂ * c₂ + b₁₃ * c₃) ^ 2 := by
      linear_combination c₂ ^ 2 * h₁₂ + c₃ ^ 2 * h₁₃ - 2 * c₂ * c₃ * hkey
    have := sq_nonneg (a₁ * c₁ + b₁₂ * c₂ + b₁₃ * c₃)
    rw [← hsq] at this
    exact nonneg_of_mul_nonneg_right this hpos
  · have hb₁₂ : b₁₂ = 0 := by
      rw [← hzero, zero_mul] at h₁₂
      exact pow_eq_zero_iff two_ne_zero |>.mp h₁₂.symm
    have hb₁₃ : b₁₃ = 0 := by
      rw [← hzero, zero_mul] at h₁₃
      exact pow_eq_zero_iff two_ne_zero |>.mp h₁₃.symm
    rw [hb₁₂, hb₁₃, ← hzero]
    have hamgm := two_mul_le_add_of_sq_eq (mul_nonneg ha₂ (sq_nonneg c₂))
      (mul_nonneg ha₃ (sq_nonneg c₃)) (C := -(c₂ * c₃ * b₂₃)) (by
        linear_combination (c₂ * c₃) ^ 2 * h₂₃.symm)
    nlinarith

/-- **THE TRIANGLE LAW.**  The center `z` has `|z| > 1`, and the three triples
`z, x, y`, `z, x, w` and `z, y, w` are tight.  Then the product of the three link forms is
negative.  If not, the link matrix of `x, y, w` is positive semidefinite.  Then each
nontrivial combination of `x, y, w` has a positive link form, against
`Gtz.LinkConfig.exists_comb_linkForm_nonpos`.  Real-only. -/
theorem link_triangle {z x y w : Fin 3 → ℝ} (hz : 1 < z ⬝ᵥ z)
    (hxy : IsTightGap (lightTripleGap z x y)) (hxw : IsTightGap (lightTripleGap z x w))
    (hyw : IsTightGap (lightTripleGap z y w)) :
    linkForm z x y * linkForm z x w * linkForm z y w < 0 := by
  by_contra hnot
  push Not at hnot
  obtain ⟨hax, hay, hrxy⟩ := link_reading hz hxy
  obtain ⟨-, haw, hrxw⟩ := link_reading hz hxw
  obtain ⟨-, -, hryw⟩ := link_reading hz hyw
  obtain ⟨c₁, c₂, c₃, hc, hneg⟩ := exists_comb_linkForm_nonpos hz x y w
  rw [linkForm_comb_self] at hneg
  have hN := linkMatrix_form_nonneg hax hay haw hrxy hrxw hryw hnot c₁ c₂ c₃
  have hsq := sum_sq_pos hc
  have hσ : 0 < z ⬝ᵥ z - 1 := by linarith
  simp only [linkExcess] at hN
  nlinarith [mul_pos hσ hsq]

/-- **The sign rule at a hub.**  In a link triangle with the hub `u`, the link form of the
two other vectors is `-(β_uv β_uw) / α_u`. -/
theorem hub_sign {au av aw buv buw bvw : ℝ} (hau : 0 < au)
    (huv : au * av = buv ^ 2) (huw : au * aw = buw ^ 2) (hvw : av * aw = bvw ^ 2)
    (htri : buv * buw * bvw < 0) : au * bvw = -(buv * buw) := by
  have hsplit : (buv * buw + au * bvw) * (buv * buw - au * bvw) = 0 := by
    linear_combination (buw ^ 2) * huv.symm + au * av * huw.symm - au ^ 2 * hvw.symm
  rcases mul_eq_zero.mp hsplit with h | h
  · linarith
  · have hpos : buv * buw * bvw = au * bvw ^ 2 := by linear_combination bvw * h
    nlinarith [mul_nonneg hau.le (sq_nonneg bvw)]

/-- A negative product of three reals has three nonzero factors. -/
theorem ne_zero_of_mul_neg {a b c : ℝ} (h : a * b * c < 0) : a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h0 <;> rw [h0] at h <;> simp at h

/-- Two link excesses with a nonzero link form between them are positive. -/
theorem excess_pos_of_ne {a b β : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a * b = β ^ 2)
    (hβ : β ≠ 0) : 0 < a ∧ 0 < b := by
  have hpos : 0 < a * b := by
    rw [hab]
    exact lt_of_le_of_ne (sq_nonneg β) (Ne.symm (pow_ne_zero 2 hβ))
  constructor
  · rcases ha.lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at hpos
      exact absurd hpos (lt_irrefl 0)
  · rcases hb.lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hpos
      exact absurd hpos (lt_irrefl 0)

/-- A combination `a v + b w = 0` with `b ≠ 0` makes `w` a multiple of `v`. -/
theorem eq_smul_of_comb_eq_zero {a b : ℝ} {v w : Fin 3 → ℝ} (hb : b ≠ 0)
    (h : a • v + b • w = 0) : w = (-(a / b)) • v := by
  funext i
  have hi := congrFun h i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp
  linarith

/-- A combination `a v - b w = 0` with `b ≠ 0` makes `w` a multiple of `v`. -/
theorem eq_smul_of_sub_eq_zero {a b : ℝ} {v w : Fin 3 → ℝ} (hb : b ≠ 0)
    (h : a • v - b • w = 0) : w = (a / b) • v := by
  funext i
  have hi := congrFun h i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp
  linarith

/-- The link form of a vector with itself is its link excess plus `|z|² - 1`. -/
theorem linkForm_self_eq (z v : Fin 3 → ℝ) :
    linkForm z v v = linkExcess z v + (z ⬝ᵥ z - 1) := by
  simp only [linkExcess]
  ring

/-! ## LINK8 -/

/-- **LINK8, THE VECTOR FORM (CF1, section 3.4).**  The center `z` makes the eight triples
`z + {u, x}`, `z + {u, x'}`, `z + {u, y}`, `z + {u, y'}`, `z + {x, y}`, `z + {x, y'}`,
`z + {x', y}` and `z + {x', y'}` tight.  The link of `z` then holds `K₅` minus the matching
`{x, x'}, {y, y'}`.  Then `x'` is a multiple of `x`, or `y'` is a multiple of `y`, or `z` is a
unit vector orthogonal to the five other vectors.

The proof.  If `|z| = 1`, the zero diagonal entry gives the orthogonality.  If not, the four
triangles through the hub `u` give the signs (`Gtz.LinkConfig.hub_sign`).  If `u, y, y'` are
a frame, the vector `d = β_ux' x - β_ux x'` is link-orthogonal to the frame.  Then `d = 0`.  If
not, a null combination of `u, y, y'` has no `u` part (the link forms with `u` and with `x`).
Then `y'` is a multiple of `y`.  Real-only. -/
theorem link8_parallel_or_split {z u x x' y y' : Fin 3 → ℝ}
    (hux : IsTightGap (lightTripleGap z u x)) (hux' : IsTightGap (lightTripleGap z u x'))
    (huy : IsTightGap (lightTripleGap z u y)) (huy' : IsTightGap (lightTripleGap z u y'))
    (hxy : IsTightGap (lightTripleGap z x y)) (hxy' : IsTightGap (lightTripleGap z x y'))
    (hx'y : IsTightGap (lightTripleGap z x' y)) (hx'y' : IsTightGap (lightTripleGap z x' y')) :
    (∃ r : ℝ, x' = r • x) ∨ (∃ r : ℝ, y' = r • y) ∨
      (z ⬝ᵥ z = 1 ∧ z ⬝ᵥ u = 0 ∧ z ⬝ᵥ x = 0 ∧ z ⬝ᵥ x' = 0 ∧ z ⬝ᵥ y = 0 ∧ z ⬝ᵥ y' = 0) := by
  rcases (one_le_of_isTightGap hux).lt_or_eq with hz | hz
  swap
  · refine Or.inr (Or.inr ⟨hz.symm, ?_⟩)
    obtain ⟨e₁, e₂⟩ := dot_eq_zero_of_unit hux hz.symm
    obtain ⟨-, e₃⟩ := dot_eq_zero_of_unit hux' hz.symm
    obtain ⟨-, e₄⟩ := dot_eq_zero_of_unit huy hz.symm
    obtain ⟨-, e₅⟩ := dot_eq_zero_of_unit huy' hz.symm
    exact ⟨e₁, e₂, e₃, e₄, e₅⟩
  have hσ : 0 < z ⬝ᵥ z - 1 := sub_pos.mpr hz
  obtain ⟨hau, hax, rux⟩ := link_reading hz hux
  obtain ⟨-, -, rux'⟩ := link_reading hz hux'
  obtain ⟨-, hay, ruy⟩ := link_reading hz huy
  obtain ⟨-, -, ruy'⟩ := link_reading hz huy'
  obtain ⟨-, -, rxy⟩ := link_reading hz hxy
  obtain ⟨-, -, rxy'⟩ := link_reading hz hxy'
  obtain ⟨-, -, rx'y⟩ := link_reading hz hx'y
  obtain ⟨-, -, rx'y'⟩ := link_reading hz hx'y'
  have t₁ := link_triangle hz hux huy hxy
  have t₂ := link_triangle hz hux huy' hxy'
  have t₃ := link_triangle hz hux' huy hx'y
  have t₄ := link_triangle hz hux' huy' hx'y'
  obtain ⟨nux, nuy, -⟩ := ne_zero_of_mul_neg t₁
  obtain ⟨pu, -⟩ := excess_pos_of_ne hau hax rux nux
  obtain ⟨-, py⟩ := excess_pos_of_ne hau hay ruy nuy
  have s₁ := hub_sign pu rux ruy rxy t₁
  have s₂ := hub_sign pu rux ruy' rxy' t₂
  have s₃ := hub_sign pu rux' ruy rx'y t₃
  have s₄ := hub_sign pu rux' ruy' rx'y' t₄
  by_cases hτ : u ⬝ᵥ (y ⨯₃ y') = 0
  · right
    left
    obtain ⟨c₁, c₂, c₃, hc, hnull⟩ := exists_null_comb hτ
    have e₁ : c₁ * linkForm z u u + c₂ * linkForm z u y + c₃ * linkForm z u y' = 0 := by
      rw [← linkForm_comb_right, hnull]
      simp [linkForm]
    have e₂ : c₁ * linkForm z x u + c₂ * linkForm z x y + c₃ * linkForm z x y' = 0 := by
      rw [← linkForm_comb_right, hnull]
      simp [linkForm]
    rw [linkForm_comm z x u] at e₂
    rw [linkForm_self_eq] at e₁
    have k : linkForm z u x * (c₁ * (2 * linkExcess z u + (z ⬝ᵥ z - 1))) = 0 := by
      linear_combination (linkForm z u x) * e₁ + (linkExcess z u) * e₂ - c₂ * s₁ - c₃ * s₂
    have hc₁ : c₁ = 0 := by
      rcases mul_eq_zero.mp ((mul_eq_zero.mp k).resolve_left nux) with h | h
      · exact h
      · linarith
    rw [hc₁, zero_smul, zero_add] at hnull
    have hc₃ : c₃ ≠ 0 := by
      intro hc₃
      have hc₂ : c₂ ≠ 0 := by
        rcases hc with h | h | h
        · exact absurd hc₁ h
        · exact h
        · exact absurd hc₃ h
      rw [hc₃, zero_smul, add_zero] at hnull
      have hy0 : y = 0 := (smul_eq_zero.mp hnull).resolve_left hc₂
      rw [hy0] at py
      simp only [linkExcess, linkForm, dotProduct_zero, mul_zero, sub_zero, zero_sub] at py
      linarith
    exact ⟨_, eq_smul_of_comb_eq_zero hc₃ hnull⟩
  · left
    obtain ⟨d, hd⟩ : ∃ d : Fin 3 → ℝ, d = linkForm z u x' • x - linkForm z u x • x' :=
      ⟨_, rfl⟩
    have hdu : linkForm z u d = 0 := by
      rw [hd, linkForm_comb2_right]
      ring
    have hdy : linkForm z y d = 0 := by
      have k : linkExcess z u * linkForm z y d = 0 := by
        rw [hd, linkForm_comb2_right, linkForm_comm z y x, linkForm_comm z y x']
        linear_combination (linkForm z u x') * s₁ - (linkForm z u x) * s₃
      exact (mul_eq_zero.mp k).resolve_left pu.ne'
    have hdy' : linkForm z y' d = 0 := by
      have k : linkExcess z u * linkForm z y' d = 0 := by
        rw [hd, linkForm_comb2_right, linkForm_comm z y' x, linkForm_comm z y' x']
        linear_combination (linkForm z u x') * s₂ - (linkForm z u x) * s₄
      exact (mul_eq_zero.mp k).resolve_left pu.ne'
    obtain ⟨m, hm⟩ : ∃ m : Fin 3 → ℝ, m = (z ⬝ᵥ z - 1) • d - (z ⬝ᵥ d) • z := ⟨_, rfl⟩
    have hdot : ∀ v, linkForm z v d = 0 → m ⬝ᵥ v = 0 := fun v hv => by
      rw [hm, dotProduct_comm, ← linkForm_eq_dot]
      exact hv
    have hm0 : m = 0 := eq_zero_of_orthogonal_frame hτ (hdot u hdu) (hdot y hdy) (hdot y' hdy')
    have hzm : z ⬝ᵥ m = -(z ⬝ᵥ d) := by
      rw [hm, dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      ring
    have hzd : z ⬝ᵥ d = 0 := by
      rw [hm0, dotProduct_zero] at hzm
      linarith
    rw [hm, hzd, zero_smul, sub_zero] at hm0
    have hd0 : d = 0 := (smul_eq_zero.mp hm0).resolve_left hσ.ne'
    rw [hd] at hd0
    exact ⟨_, eq_smul_of_sub_eq_zero nux hd0⟩

/-! ## K4LINK -/

/-- Four vectors of `ℝ³` have a nontrivial null combination. -/
theorem exists_dep4 (v₁ v₂ v₃ v₄ : Fin 3 → ℝ) :
    ∃ c₁ c₂ c₃ c₄ : ℝ, (c₁ ≠ 0 ∨ c₂ ≠ 0 ∨ c₃ ≠ 0 ∨ c₄ ≠ 0) ∧
      c₁ • v₁ + c₂ • v₂ + c₃ • v₃ + c₄ • v₄ = 0 := by
  by_cases hτ : v₁ ⬝ᵥ (v₂ ⨯₃ v₃) = 0
  · obtain ⟨c₁, c₂, c₃, hc, hnull⟩ := exists_null_comb hτ
    refine ⟨c₁, c₂, c₃, 0, ?_, ?_⟩
    · rcases hc with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    · rw [hnull, zero_smul, add_zero]
  · refine ⟨v₄ ⬝ᵥ (v₂ ⨯₃ v₃), v₄ ⬝ᵥ (v₃ ⨯₃ v₁), v₄ ⬝ᵥ (v₁ ⨯₃ v₂), -(v₁ ⬝ᵥ (v₂ ⨯₃ v₃)),
      Or.inr (Or.inr (Or.inr (neg_ne_zero.mpr hτ))), ?_⟩
    rw [cramer3, neg_smul, add_neg_cancel]

/-- **The Cauchy-Schwarz bound for three terms.**  Each square `ξᵢ²` is `A ρᵢ eᵢ` with
`A, ρᵢ, eᵢ ≥ 0`.  Then `(ξ₁ + ξ₂ + ξ₃)² ≤ A (ρ₁ + ρ₂ + ρ₃) (e₁ + e₂ + e₃)`. -/
theorem sq_sum_le_of_cauchy {A ρ₁ ρ₂ ρ₃ e₁ e₂ e₃ ξ₁ ξ₂ ξ₃ : ℝ} (hA : 0 ≤ A) (hρ₁ : 0 ≤ ρ₁)
    (hρ₂ : 0 ≤ ρ₂) (hρ₃ : 0 ≤ ρ₃) (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂) (he₃ : 0 ≤ e₃)
    (h₁ : ξ₁ ^ 2 = A * ρ₁ * e₁) (h₂ : ξ₂ ^ 2 = A * ρ₂ * e₂) (h₃ : ξ₃ ^ 2 = A * ρ₃ * e₃) :
    (ξ₁ + ξ₂ + ξ₃) ^ 2 ≤ A * (ρ₁ + ρ₂ + ρ₃) * (e₁ + e₂ + e₃) := by
  have k₁₂ := two_mul_le_add_of_sq_eq (mul_nonneg (mul_nonneg hA hρ₁) he₂)
    (mul_nonneg (mul_nonneg hA hρ₂) he₁) (C := ξ₁ * ξ₂)
    (by linear_combination ξ₂ ^ 2 * h₁ + A * ρ₁ * e₁ * h₂)
  have k₁₃ := two_mul_le_add_of_sq_eq (mul_nonneg (mul_nonneg hA hρ₁) he₃)
    (mul_nonneg (mul_nonneg hA hρ₃) he₁) (C := ξ₁ * ξ₃)
    (by linear_combination ξ₃ ^ 2 * h₁ + A * ρ₁ * e₁ * h₃)
  have k₂₃ := two_mul_le_add_of_sq_eq (mul_nonneg (mul_nonneg hA hρ₂) he₃)
    (mul_nonneg (mul_nonneg hA hρ₃) he₂) (C := ξ₂ * ξ₃)
    (by linear_combination ξ₃ ^ 2 * h₂ + A * ρ₂ * e₂ * h₃)
  nlinarith

/-- **NO K4 LINK AT A CENTER OF NORM ABOVE ONE (CF1, section 6.1).**  The center `z` has
`|z| > 1`, and the six triples `z + p` (`p` a pair of `w₁, w₂, w₃, w₄`) are tight.  This is
not possible.  The three triangles through the hub `w₄` give the signs.  A null combination of
the four vectors gives `Σ ρᵢ = 1` with `ρᵢ = αᵢ / (2 αᵢ + |z|² - 1)`.  Then the Cauchy-Schwarz
bound makes the link form positive on each nontrivial combination of `w₁, w₂, w₃`, against
`Gtz.LinkConfig.exists_comb_linkForm_nonpos`.  Real-only. -/
theorem false_of_k4Link {z w₁ w₂ w₃ w₄ : Fin 3 → ℝ} (hz : 1 < z ⬝ᵥ z)
    (h₁₂ : IsTightGap (lightTripleGap z w₁ w₂)) (h₁₃ : IsTightGap (lightTripleGap z w₁ w₃))
    (h₁₄ : IsTightGap (lightTripleGap z w₁ w₄)) (h₂₃ : IsTightGap (lightTripleGap z w₂ w₃))
    (h₂₄ : IsTightGap (lightTripleGap z w₂ w₄)) (h₃₄ : IsTightGap (lightTripleGap z w₃ w₄)) :
    False := by
  have hσ : 0 < z ⬝ᵥ z - 1 := sub_pos.mpr hz
  obtain ⟨ha₁, ha₂, r₁₂⟩ := link_reading hz h₁₂
  obtain ⟨-, ha₃, r₁₃⟩ := link_reading hz h₁₃
  obtain ⟨-, ha₄, r₁₄⟩ := link_reading hz h₁₄
  obtain ⟨-, -, r₂₃⟩ := link_reading hz h₂₃
  obtain ⟨-, -, r₂₄⟩ := link_reading hz h₂₄
  obtain ⟨-, -, r₃₄⟩ := link_reading hz h₃₄
  have t₁₂ := link_triangle hz h₁₂ h₁₄ h₂₄
  have t₁₃ := link_triangle hz h₁₃ h₁₄ h₃₄
  have t₂₃ := link_triangle hz h₂₃ h₂₄ h₃₄
  obtain ⟨-, n₁₄, n₂₄⟩ := ne_zero_of_mul_neg t₁₂
  obtain ⟨-, -, n₃₄⟩ := ne_zero_of_mul_neg t₁₃
  obtain ⟨p₁, p₄⟩ := excess_pos_of_ne ha₁ ha₄ r₁₄ n₁₄
  obtain ⟨p₂, -⟩ := excess_pos_of_ne ha₂ ha₄ r₂₄ n₂₄
  obtain ⟨p₃, -⟩ := excess_pos_of_ne ha₃ ha₄ r₃₄ n₃₄
  have s₁₂ := hub_sign p₄ ((mul_comm _ _).trans r₁₄) ((mul_comm _ _).trans r₂₄) r₁₂
    (lt_of_eq_of_lt (by ring) t₁₂)
  have s₁₃ := hub_sign p₄ ((mul_comm _ _).trans r₁₄) ((mul_comm _ _).trans r₃₄) r₁₃
    (lt_of_eq_of_lt (by ring) t₁₃)
  have s₂₃ := hub_sign p₄ ((mul_comm _ _).trans r₂₄) ((mul_comm _ _).trans r₃₄) r₂₃
    (lt_of_eq_of_lt (by ring) t₂₃)
  -- the four link equations of a null combination
  obtain ⟨c₁, c₂, c₃, c₄, hc, hdep⟩ := exists_dep4 w₁ w₂ w₃ w₄
  have E : ∀ v, c₁ * linkForm z v w₁ + c₂ * linkForm z v w₂ + c₃ * linkForm z v w₃
      + c₄ * linkForm z v w₄ = 0 := fun v => by
    rw [← linkForm_comb4_right, hdep]
    simp [linkForm]
  have E₁ := E w₁
  have E₂ := E w₂
  have E₃ := E w₃
  have E₄ := E w₄
  rw [linkForm_comm z w₂ w₁] at E₂
  rw [linkForm_comm z w₃ w₁, linkForm_comm z w₃ w₂] at E₃
  rw [linkForm_comm z w₄ w₁, linkForm_comm z w₄ w₂, linkForm_comm z w₄ w₃] at E₄
  rw [linkForm_self_eq] at E₁ E₂ E₃ E₄
  -- a nontrivial combination of three vectors with a link form of zero or less
  obtain ⟨x₁, x₂, x₃, hx, hneg⟩ := exists_comb_linkForm_nonpos hz w₁ w₂ w₃
  rw [linkForm_comb_self, linkForm_self_eq, linkForm_self_eq, linkForm_self_eq] at hneg
  set σ := z ⬝ᵥ z - 1 with hσdef
  set α₁ := linkExcess z w₁ with hα₁
  set α₂ := linkExcess z w₂ with hα₂
  set α₃ := linkExcess z w₃ with hα₃
  set α₄ := linkExcess z w₄ with hα₄
  set β₁₂ := linkForm z w₁ w₂ with hβ₁₂
  set β₁₃ := linkForm z w₁ w₃ with hβ₁₃
  set β₂₃ := linkForm z w₂ w₃ with hβ₂₃
  set β₁₄ := linkForm z w₁ w₄ with hβ₁₄
  set β₂₄ := linkForm z w₂ w₄ with hβ₂₄
  set β₃₄ := linkForm z w₃ w₄ with hβ₃₄
  set Y := c₁ * β₁₄ + c₂ * β₂₄ + c₃ * β₃₄ - c₄ * α₄ with hY
  have k₁ : α₄ * ((2 * α₁ + σ) * (c₁ * β₁₄) - α₁ * Y) = 0 := by
    linear_combination (α₄ * β₁₄) * E₁ - c₂ * β₁₄ * s₁₂ - c₃ * β₁₄ * s₁₃
      + (α₄ * c₄ - c₂ * β₂₄ - c₃ * β₃₄) * r₁₄ - α₄ * α₁ * hY
  have k₂ : α₄ * ((2 * α₂ + σ) * (c₂ * β₂₄) - α₂ * Y) = 0 := by
    linear_combination (α₄ * β₂₄) * E₂ - c₁ * β₂₄ * s₁₂ - c₃ * β₂₄ * s₂₃
      + (α₄ * c₄ - c₁ * β₁₄ - c₃ * β₃₄) * r₂₄ - α₄ * α₂ * hY
  have k₃ : α₄ * ((2 * α₃ + σ) * (c₃ * β₃₄) - α₃ * Y) = 0 := by
    linear_combination (α₄ * β₃₄) * E₃ - c₁ * β₃₄ * s₁₃ - c₂ * β₃₄ * s₂₃
      + (α₄ * c₄ - c₁ * β₁₄ - c₂ * β₂₄) * r₃₄ - α₄ * α₃ * hY
  have k₄ : (2 * α₄ + σ) * (-(c₄ * α₄)) - α₄ * Y = 0 := by
    linear_combination (-α₄) * E₄ - α₄ * hY
  have k₁' := (mul_eq_zero.mp k₁).resolve_left p₄.ne'
  have k₂' := (mul_eq_zero.mp k₂).resolve_left p₄.ne'
  have k₃' := (mul_eq_zero.mp k₃).resolve_left p₄.ne'
  have hD₁ : 0 < 2 * α₁ + σ := by linarith
  have hD₂ : 0 < 2 * α₂ + σ := by linarith
  have hD₃ : 0 < 2 * α₃ + σ := by linarith
  have hD₄ : 0 < 2 * α₄ + σ := by linarith
  have hY0 : Y ≠ 0 := by
    intro hY0
    rw [hY0, mul_zero, sub_zero] at k₁' k₂' k₃' k₄
    have q₁ : c₁ = 0 := by
      rcases mul_eq_zero.mp k₁' with h | h
      · linarith
      · exact (mul_eq_zero.mp h).resolve_right n₁₄
    have q₂ : c₂ = 0 := by
      rcases mul_eq_zero.mp k₂' with h | h
      · linarith
      · exact (mul_eq_zero.mp h).resolve_right n₂₄
    have q₃ : c₃ = 0 := by
      rcases mul_eq_zero.mp k₃' with h | h
      · linarith
      · exact (mul_eq_zero.mp h).resolve_right n₃₄
    have q₄ : c₄ = 0 := by
      rcases mul_eq_zero.mp k₄ with h | h
      · linarith
      · exact (mul_eq_zero.mp (neg_eq_zero.mp h)).resolve_right p₄.ne'
    rcases hc with h | h | h | h
    · exact h q₁
    · exact h q₂
    · exact h q₃
    · exact h q₄
  -- the weights `ρᵢ = αᵢ / (2 αᵢ + σ)` sum to one
  set ρ₁ := α₁ / (2 * α₁ + σ) with hρ₁
  set ρ₂ := α₂ / (2 * α₂ + σ) with hρ₂
  set ρ₃ := α₃ / (2 * α₃ + σ) with hρ₃
  set ρ₄ := α₄ / (2 * α₄ + σ) with hρ₄
  have hρD₁ : ρ₁ * (2 * α₁ + σ) = α₁ := div_mul_cancel₀ α₁ hD₁.ne'
  have hρD₂ : ρ₂ * (2 * α₂ + σ) = α₂ := div_mul_cancel₀ α₂ hD₂.ne'
  have hρD₃ : ρ₃ * (2 * α₃ + σ) = α₃ := div_mul_cancel₀ α₃ hD₃.ne'
  have hρD₄ : ρ₄ * (2 * α₄ + σ) = α₄ := div_mul_cancel₀ α₄ hD₄.ne'
  have y₁ : c₁ * β₁₄ = ρ₁ * Y := by
    have h : (2 * α₁ + σ) * (c₁ * β₁₄ - ρ₁ * Y) = 0 := by
      linear_combination k₁' - Y * hρD₁
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hD₁.ne')
  have y₂ : c₂ * β₂₄ = ρ₂ * Y := by
    have h : (2 * α₂ + σ) * (c₂ * β₂₄ - ρ₂ * Y) = 0 := by
      linear_combination k₂' - Y * hρD₂
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hD₂.ne')
  have y₃ : c₃ * β₃₄ = ρ₃ * Y := by
    have h : (2 * α₃ + σ) * (c₃ * β₃₄ - ρ₃ * Y) = 0 := by
      linear_combination k₃' - Y * hρD₃
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hD₃.ne')
  have y₄ : -(c₄ * α₄) = ρ₄ * Y := by
    have h : (2 * α₄ + σ) * (-(c₄ * α₄) - ρ₄ * Y) = 0 := by
      linear_combination k₄ - Y * hρD₄
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hD₄.ne')
  have hsum : ρ₁ + ρ₂ + ρ₃ + ρ₄ = 1 := by
    have h : Y * (ρ₁ + ρ₂ + ρ₃ + ρ₄ - 1) = 0 := by
      linear_combination -y₁ - y₂ - y₃ - y₄ - hY
    have := (mul_eq_zero.mp h).resolve_left hY0
    linarith
  -- the Cauchy-Schwarz bound on the combination of `w₁, w₂, w₃`
  have hρ₁0 : 0 ≤ ρ₁ := div_nonneg ha₁ hD₁.le
  have hρ₂0 : 0 ≤ ρ₂ := div_nonneg ha₂ hD₂.le
  have hρ₃0 : 0 ≤ ρ₃ := div_nonneg ha₃ hD₃.le
  have hρ₄0 : 0 < ρ₄ := div_pos p₄ hD₄
  have hcs := sq_sum_le_of_cauchy p₄.le hρ₁0 hρ₂0 hρ₃0
    (mul_nonneg (sq_nonneg x₁) hD₁.le) (mul_nonneg (sq_nonneg x₂) hD₂.le)
    (mul_nonneg (sq_nonneg x₃) hD₃.le) (ξ₁ := x₁ * β₁₄) (ξ₂ := x₂ * β₂₄) (ξ₃ := x₃ * β₃₄)
    (by linear_combination (-x₁ ^ 2) * r₁₄ - α₄ * x₁ ^ 2 * hρD₁)
    (by linear_combination (-x₂ ^ 2) * r₂₄ - α₄ * x₂ ^ 2 * hρD₂)
    (by linear_combination (-x₃ ^ 2) * r₃₄ - α₄ * x₃ ^ 2 * hρD₃)
  have hQ : α₄ * (x₁ ^ 2 * (α₁ + σ) + x₂ ^ 2 * (α₂ + σ) + x₃ ^ 2 * (α₃ + σ)
      + 2 * x₁ * x₂ * β₁₂ + 2 * x₁ * x₃ * β₁₃ + 2 * x₂ * x₃ * β₂₃)
      = α₄ * (x₁ ^ 2 * (2 * α₁ + σ) + x₂ ^ 2 * (2 * α₂ + σ) + x₃ ^ 2 * (2 * α₃ + σ))
        - (x₁ * β₁₄ + x₂ * β₂₄ + x₃ * β₃₄) ^ 2 := by
    linear_combination 2 * x₁ * x₂ * s₁₂ + 2 * x₁ * x₃ * s₁₃ + 2 * x₂ * x₃ * s₂₃
      - x₁ ^ 2 * r₁₄ - x₂ ^ 2 * r₂₄ - x₃ ^ 2 * r₃₄
  have hsq := sum_sq_pos hx
  have he : σ * (x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2)
      ≤ x₁ ^ 2 * (2 * α₁ + σ) + x₂ ^ 2 * (2 * α₂ + σ) + x₃ ^ 2 * (2 * α₃ + σ) := by
    linarith [mul_nonneg (sq_nonneg x₁) ha₁, mul_nonneg (sq_nonneg x₂) ha₂,
      mul_nonneg (sq_nonneg x₃) ha₃]
  have hepos : 0 < x₁ ^ 2 * (2 * α₁ + σ) + x₂ ^ 2 * (2 * α₂ + σ) + x₃ ^ 2 * (2 * α₃ + σ) :=
    lt_of_lt_of_le (mul_pos hσ hsq) he
  have hlow : 0 < α₄ * ρ₄ * (x₁ ^ 2 * (2 * α₁ + σ) + x₂ ^ 2 * (2 * α₂ + σ)
      + x₃ ^ 2 * (2 * α₃ + σ)) := mul_pos (mul_pos p₄ hρ₄0) hepos
  have hρ₃sum : ρ₁ + ρ₂ + ρ₃ = 1 - ρ₄ := by linarith
  rw [hρ₃sum] at hcs
  linarith [mul_nonpos_of_nonneg_of_nonpos p₄.le hneg]

/-- **LEMMA K4LINK (CF1, section 6.1).**  The six triples `z + p` (`p` a pair of
`w₁, w₂, w₃, w₄`) are tight.  Then `z` is a unit vector orthogonal to the four vectors `wᵢ`.
Real-only. -/
theorem k4Link_unit_and_orthogonal {z w₁ w₂ w₃ w₄ : Fin 3 → ℝ}
    (h₁₂ : IsTightGap (lightTripleGap z w₁ w₂)) (h₁₃ : IsTightGap (lightTripleGap z w₁ w₃))
    (h₁₄ : IsTightGap (lightTripleGap z w₁ w₄)) (h₂₃ : IsTightGap (lightTripleGap z w₂ w₃))
    (h₂₄ : IsTightGap (lightTripleGap z w₂ w₄)) (h₃₄ : IsTightGap (lightTripleGap z w₃ w₄)) :
    z ⬝ᵥ z = 1 ∧ z ⬝ᵥ w₁ = 0 ∧ z ⬝ᵥ w₂ = 0 ∧ z ⬝ᵥ w₃ = 0 ∧ z ⬝ᵥ w₄ = 0 := by
  rcases (one_le_of_isTightGap h₁₂).lt_or_eq with hz | hz
  · exact (false_of_k4Link hz h₁₂ h₁₃ h₁₄ h₂₃ h₂₄ h₃₄).elim
  · obtain ⟨e₁, e₂⟩ := dot_eq_zero_of_unit h₁₂ hz.symm
    obtain ⟨-, e₃⟩ := dot_eq_zero_of_unit h₁₃ hz.symm
    obtain ⟨-, e₄⟩ := dot_eq_zero_of_unit h₁₄ hz.symm
    exact ⟨hz.symm, e₁, e₂, e₃, e₄⟩

/-- **SPLIT7, THE VECTOR FORM (CF1, section 6.2).**  The six triples `z + p` (`p` a pair of
`w₁, w₂, w₃, w₄`) and the triple `z, v, w₁` are tight.  Then `z` is a unit vector orthogonal
to the five vectors `w₁, w₂, w₃, w₄, v`.  Real-only. -/
theorem split7_unit_and_orthogonal {z w₁ w₂ w₃ w₄ v : Fin 3 → ℝ}
    (h₁₂ : IsTightGap (lightTripleGap z w₁ w₂)) (h₁₃ : IsTightGap (lightTripleGap z w₁ w₃))
    (h₁₄ : IsTightGap (lightTripleGap z w₁ w₄)) (h₂₃ : IsTightGap (lightTripleGap z w₂ w₃))
    (h₂₄ : IsTightGap (lightTripleGap z w₂ w₄)) (h₃₄ : IsTightGap (lightTripleGap z w₃ w₄))
    (hv : IsTightGap (lightTripleGap z v w₁)) :
    z ⬝ᵥ z = 1 ∧ z ⬝ᵥ w₁ = 0 ∧ z ⬝ᵥ w₂ = 0 ∧ z ⬝ᵥ w₃ = 0 ∧ z ⬝ᵥ w₄ = 0 ∧ z ⬝ᵥ v = 0 := by
  obtain ⟨hz, e₁, e₂, e₃, e₄⟩ := k4Link_unit_and_orthogonal h₁₂ h₁₃ h₁₄ h₂₃ h₂₄ h₃₄
  exact ⟨hz, e₁, e₂, e₃, e₄, (dot_eq_zero_of_unit hv hz).1⟩

/-- A vector orthogonal to the three vectors of a tight triple is zero, because the triple
product of a tight triple is not zero. -/
theorem eq_zero_of_orthogonal_tight {a b c m : Fin 3 → ℝ}
    (h : IsTightGap (lightTripleGap a b c)) (ha : m ⬝ᵥ a = 0) (hb : m ⬝ᵥ b = 0)
    (hc : m ⬝ᵥ c = 0) : m = 0 :=
  eq_zero_of_orthogonal_frame (triple_ne_zero_of_heavy h.1) ha hb hc

/-- **FAN7 (CF1, sections 3.2 and 6.1).**  The six triples `z + p` (`p` a pair of
`w₁, w₂, w₃, w₄`) and the triple `w₁, w₂, w₃` are not all tight.  The K4 link puts the four
vectors in the plane orthogonal to the unit vector `z`.  Real-only. -/
theorem false_of_fan7 {z w₁ w₂ w₃ w₄ : Fin 3 → ℝ}
    (h₁₂ : IsTightGap (lightTripleGap z w₁ w₂)) (h₁₃ : IsTightGap (lightTripleGap z w₁ w₃))
    (h₁₄ : IsTightGap (lightTripleGap z w₁ w₄)) (h₂₃ : IsTightGap (lightTripleGap z w₂ w₃))
    (h₂₄ : IsTightGap (lightTripleGap z w₂ w₄)) (h₃₄ : IsTightGap (lightTripleGap z w₃ w₄))
    (hface : IsTightGap (lightTripleGap w₁ w₂ w₃)) : False := by
  obtain ⟨hz, e₁, e₂, e₃, -⟩ := k4Link_unit_and_orthogonal h₁₂ h₁₃ h₁₄ h₂₃ h₂₄ h₃₄
  have hz0 := eq_zero_of_orthogonal_tight hface e₁ e₂ e₃
  rw [hz0, dotProduct_zero] at hz
  exact zero_ne_one hz

/-! ## PLANE8 -/

/-- **LEMMA P, THE PLANE LEMMA (CF1, section 2.1).**  The triple `l, j, k` is tight.  Then
the vectors `j`, `k` and `l` alone give a nonzero vector `n`.  The vector `n` is orthogonal to
each vector `q` that makes the two triples `l, j, q` and `l, k, q` tight.  If `|l| = 1`, the
vector `n` is `l`.  If the link excess of `j` is zero, the triangle law shows that there is no
such `q`.  If not, the hub sign rule at `j` gives `α_j β_kq = -β_jk β_jq`.  Then `q` is
link-orthogonal to `d = α_j k + β_jk j`, and `n` is `(|l|² - 1) d - (l ⬝ d) l`.  Real-only. -/
theorem exists_plane_of_tight {j k l : Fin 3 → ℝ} (hH : IsTightGap (lightTripleGap l j k)) :
    ∃ n : Fin 3 → ℝ, n ≠ 0 ∧ ∀ q : Fin 3 → ℝ, IsTightGap (lightTripleGap l j q) →
      IsTightGap (lightTripleGap l k q) → q ⬝ᵥ n = 0 := by
  have hl0 : l ≠ 0 := by
    intro h0
    have h := one_le_of_isTightGap hH
    rw [h0, dotProduct_zero] at h
    linarith
  rcases (one_le_of_isTightGap hH).lt_or_eq with hz | hz
  swap
  · refine ⟨l, hl0, fun q hjq _ => ?_⟩
    rw [dotProduct_comm]
    exact (dot_eq_zero_of_unit hjq hz.symm).2
  have hσ : 0 < l ⬝ᵥ l - 1 := sub_pos.mpr hz
  have hτ := triple_ne_zero_of_heavy hH.1
  obtain ⟨haj, hak, rjk⟩ := link_reading hz hH
  by_cases haj0 : linkExcess l j = 0
  · -- the triangle law needs a nonzero link form of `j, k`, but this link form is zero
    refine ⟨l, hl0, fun q hjq hkq => ?_⟩
    obtain ⟨njk, -, -⟩ := ne_zero_of_mul_neg (link_triangle hz hH hjq hkq)
    rw [haj0, zero_mul] at rjk
    exact absurd (pow_eq_zero_iff two_ne_zero |>.mp rjk.symm) njk
  obtain ⟨d, hd⟩ : ∃ d : Fin 3 → ℝ, d = linkExcess l j • k + linkForm l j k • j := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : Fin 3 → ℝ, n = (l ⬝ᵥ l - 1) • d - (l ⬝ᵥ d) • l := ⟨_, rfl⟩
  refine ⟨n, fun h0 => ?_, fun q hjq hkq => ?_⟩
  · -- the vector `n` is not zero, because `j` and `k` are not parallel
    have hln : l ⬝ᵥ n = -(l ⬝ᵥ d) := by
      rw [hn, dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      ring
    have hld : l ⬝ᵥ d = 0 := by
      rw [h0, dotProduct_zero] at hln
      linarith
    rw [hn, hld, zero_smul, sub_zero] at h0
    have hd0 : d = 0 := (smul_eq_zero.mp h0).resolve_left hσ.ne'
    rw [hd, add_comm] at hd0
    have hk := eq_smul_of_comb_eq_zero haj0 hd0
    apply hτ
    rw [hk, map_smul, cross_self, smul_zero, dotProduct_zero]
  · -- the vector `q` is orthogonal to `n`
    obtain ⟨-, -, rjq⟩ := link_reading hz hjq
    obtain ⟨-, -, rkq⟩ := link_reading hz hkq
    have t := link_triangle hz hH hjq hkq
    obtain ⟨njk, -, -⟩ := ne_zero_of_mul_neg t
    obtain ⟨pj, -⟩ := excess_pos_of_ne haj hak rjk njk
    have sgn := hub_sign pj rjk rjq rkq t
    have hexp : linkForm l q d = linkExcess l j * linkForm l k q
        + linkForm l j k * linkForm l j q := by
      rw [hd]
      simp only [linkForm, dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_comm q k,
        dotProduct_comm q j]
      ring
    have hdq : linkForm l q d = 0 := by
      rw [hexp]
      linear_combination sgn
    rw [hn, ← linkForm_eq_dot]
    exact hdq

/-- **PLANE8, THE VECTOR FORM (CF1, section 2.5).**  The triple `l, j, k` is tight, and each of
the three vectors `q₁, q₂, q₃` makes the two triples `l, j, qᵢ` and `l, k, qᵢ` tight.  Then
the three vectors `qᵢ` are orthogonal to one nonzero vector
(`Gtz.LinkConfig.exists_plane_of_tight`).  A tight triple has no such vector, and the triple
`q₁, q₂, q₃` is not tight.  Real-only. -/
theorem false_of_plane8 {j k l q₁ q₂ q₃ : Fin 3 → ℝ} (hH : IsTightGap (lightTripleGap l j k))
    (h₁ : IsTightGap (lightTripleGap l j q₁)) (h₁' : IsTightGap (lightTripleGap l k q₁))
    (h₂ : IsTightGap (lightTripleGap l j q₂)) (h₂' : IsTightGap (lightTripleGap l k q₂))
    (h₃ : IsTightGap (lightTripleGap l j q₃)) (h₃' : IsTightGap (lightTripleGap l k q₃))
    (hc : IsTightGap (lightTripleGap q₁ q₂ q₃)) : False := by
  obtain ⟨n, hn, hplane⟩ := exists_plane_of_tight hH
  apply hn
  refine eq_zero_of_orthogonal_tight hc ?_ ?_ ?_
  · rw [dotProduct_comm]
    exact hplane q₁ h₁ h₁'
  · rw [dotProduct_comm]
    exact hplane q₂ h₂ h₂'
  · rw [dotProduct_comm]
    exact hplane q₃ h₃ h₃'

/-! ## From the scaled atoms of a crux to the design atoms -/

/-- The scaled atom of a crux is a positive multiple of the design atom. -/
theorem cruxScaledAtom_eq_smul (crux : SixThreeCrux) (a : Fin 6) :
    ∃ κ : ℝ, 0 < κ ∧ cruxScaledAtom crux a = κ • crux.design.atom a := by
  obtain ⟨multiplier, selection, hdata⟩ := crux.exists_multiplier_isChartStationaryData
  exact ⟨_, div_pos (Real.sqrt_pos.mpr (crux.design.weight_pos a))
    (Real.sqrt_pos.mpr (crux.weight_add_value_pos hdata a)), rfl⟩

/-- Two distinct labels with parallel scaled atoms give a parallel pair of the design. -/
theorem hasParallelPair_of_scaled (crux : SixThreeCrux) {a b : Fin 6} (hab : a ≠ b) {r : ℝ}
    (h : cruxScaledAtom crux b = r • cruxScaledAtom crux a) : HasParallelPair crux.design := by
  obtain ⟨κa, -, ha⟩ := cruxScaledAtom_eq_smul crux a
  obtain ⟨κb, hκb, hb⟩ := cruxScaledAtom_eq_smul crux b
  refine ⟨a, b, κb⁻¹ * r * κa, hab, ?_⟩
  rw [ha, hb] at h
  have hback : crux.design.atom b = κb⁻¹ • (κb • crux.design.atom b) := by
    rw [smul_smul, inv_mul_cancel₀ hκb.ne', one_smul]
  rw [hback, h, smul_smul, smul_smul]

/-- **A design atom orthogonal to the five other atoms is not compatible with the co-singleton
field.**  The
co-singleton gap at `z` has the value `-|g_z|²` at `g_z`, against
`Gtz.HasStrictlyDominatingCoSingletons`. -/
theorem false_of_orthogonal_atom (crux : SixThreeCrux) (z : Fin 6)
    (hz : crux.design.atom z ≠ 0)
    (horth : ∀ w, w ≠ z → crux.design.atom w ⬝ᵥ crux.design.atom z = 0) : False := by
  have hpos := (crux.hasStrictlyDominatingCoSingletons z).dotProduct_mulVec_pos hz
  rw [star_trivial] at hpos
  have hmul : subsetSum crux.design {z}ᶜ *ᵥ crux.design.atom z = 0 := by
    rw [subsetSum, Matrix.sum_mulVec]
    refine Finset.sum_eq_zero fun w hw => ?_
    rw [atomMatrix, vecMulVec_mulVec_eq, horth w (by simpa using hw), zero_smul]
  rw [sub_mulVec, hmul, one_mulVec, zero_sub, dotProduct_neg] at hpos
  have := dot_self_pos hz
  linarith

/-- **The split case at a crux.**  A unit scaled atom orthogonal to the five other scaled
atoms is not compatible with the co-singleton field. -/
theorem false_of_scaled_split (crux : SixThreeCrux) (z : Fin 6)
    (hunit : cruxScaledAtom crux z ⬝ᵥ cruxScaledAtom crux z = 1)
    (horth : ∀ w, w ≠ z → cruxScaledAtom crux z ⬝ᵥ cruxScaledAtom crux w = 0) : False := by
  obtain ⟨κz, hκz, hz⟩ := cruxScaledAtom_eq_smul crux z
  apply false_of_orthogonal_atom crux z
  · intro h0
    rw [hz, h0, smul_zero, dotProduct_zero] at hunit
    exact zero_ne_one hunit
  · intro w hw
    obtain ⟨κw, hκw, hwe⟩ := cruxScaledAtom_eq_smul crux w
    have h := horth w hw
    rw [hz, hwe, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at h
    rw [dotProduct_comm]
    rcases mul_eq_zero.mp h with h₁ | h₁
    · exact absurd h₁ hκw.ne'
    · exact (mul_eq_zero.mp h₁).resolve_left hκz.ne'

/-- Six distinct labels of `Fin 6` are all the labels. -/
theorem eq_of_distinct6 {a b c d e f : Fin 6} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hae : a ≠ e) (haf : a ≠ f) (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hbf : b ≠ f)
    (hcd : c ≠ d) (hce : c ≠ e) (hcf : c ≠ f) (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f)
    (w : Fin 6) : w = a ∨ w = b ∨ w = c ∨ w = d ∨ w = e ∨ w = f := by
  have hinj : Function.Injective (![a, b, c, d, e, f] : Fin 6 → Fin 6) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  obtain ⟨i, hi⟩ := (Finite.injective_iff_surjective.mp hinj) w
  fin_cases i <;> simp at hi <;> simp [← hi]

end LinkConfig

open LinkConfig

/-- A LINK8 configuration in a family of triples of `Fin 6`: six distinct labels, and the
eight triples `z + {u, x}`, `z + {u, x'}`, `z + {u, y}`, `z + {u, y'}`, `z + {x, y}`,
`z + {x, y'}`, `z + {x', y}` and `z + {x', y'}` in the family. -/
def IsLinkEightConfiguration (family : Finset (Finset (Fin 6))) (z u x x' y y' : Fin 6) :
    Prop :=
  z ≠ u ∧ z ≠ x ∧ z ≠ x' ∧ z ≠ y ∧ z ≠ y' ∧ u ≠ x ∧ u ≠ x' ∧ u ≠ y ∧ u ≠ y' ∧ x ≠ x' ∧
    x ≠ y ∧ x ≠ y' ∧ x' ≠ y ∧ x' ≠ y' ∧ y ≠ y' ∧
    {z, u, x} ∈ family ∧ {z, u, x'} ∈ family ∧ {z, u, y} ∈ family ∧ {z, u, y'} ∈ family ∧
    {z, x, y} ∈ family ∧ {z, x, y'} ∈ family ∧ {z, x', y} ∈ family ∧ {z, x', y'} ∈ family

/-- A SPLIT7 configuration in a family of triples of `Fin 6`: six distinct labels, the six
triples `z + p` (`p` a pair of `w₁, w₂, w₃, w₄`) and the triple `z, v, w₁` in the family. -/
def IsSplitSevenConfiguration (family : Finset (Finset (Fin 6))) (z w₁ w₂ w₃ w₄ v : Fin 6) :
    Prop :=
  z ≠ w₁ ∧ z ≠ w₂ ∧ z ≠ w₃ ∧ z ≠ w₄ ∧ z ≠ v ∧ w₁ ≠ w₂ ∧ w₁ ≠ w₃ ∧ w₁ ≠ w₄ ∧ w₁ ≠ v ∧
    w₂ ≠ w₃ ∧ w₂ ≠ w₄ ∧ w₂ ≠ v ∧ w₃ ≠ w₄ ∧ w₃ ≠ v ∧ w₄ ≠ v ∧
    {z, w₁, w₂} ∈ family ∧ {z, w₁, w₃} ∈ family ∧ {z, w₁, w₄} ∈ family ∧
    {z, w₂, w₃} ∈ family ∧ {z, w₂, w₄} ∈ family ∧ {z, w₃, w₄} ∈ family ∧ {z, v, w₁} ∈ family

/-- A FAN7 configuration in a family of triples of `Fin 6`: five distinct labels, the six
triples `z + p` (`p` a pair of `w₁, w₂, w₃, w₄`) and the triple `w₁, w₂, w₃` in the
family. -/
def IsFanSevenConfiguration (family : Finset (Finset (Fin 6))) (z w₁ w₂ w₃ w₄ : Fin 6) :
    Prop :=
  z ≠ w₁ ∧ z ≠ w₂ ∧ z ≠ w₃ ∧ z ≠ w₄ ∧ w₁ ≠ w₂ ∧ w₁ ≠ w₃ ∧ w₁ ≠ w₄ ∧ w₂ ≠ w₃ ∧ w₂ ≠ w₄ ∧
    w₃ ≠ w₄ ∧
    {z, w₁, w₂} ∈ family ∧ {z, w₁, w₃} ∈ family ∧ {z, w₁, w₄} ∈ family ∧
    {z, w₂, w₃} ∈ family ∧ {z, w₂, w₄} ∈ family ∧ {z, w₃, w₄} ∈ family ∧
    {w₁, w₂, w₃} ∈ family

/-- **NO CRUX HAS A LINK8 IN ITS ARGMAX FAMILY (CF1, section 3.4).**  The eight argmax triples
are tight for the scaled atoms (`Gtz.SixThreeCrux.isTightGap_cruxScaledAtom`).  LINK8
(`Gtz.LinkConfig.link8_parallel_or_split`) gives a parallel pair, against
`Gtz.SixThreeCrux.hasNoParallelPair`, or a unit scaled atom orthogonal to the five other
scaled atoms, against `Gtz.SixThreeCrux.hasStrictlyDominatingCoSingletons`.  Real-only. -/
theorem SixThreeCrux.false_of_linkEight_mem_chartArgmaxFamily (crux : SixThreeCrux)
    {z u x x' y y' : Fin 6}
    (hconfig : IsLinkEightConfiguration (chartArgmaxFamily (chartPointOfDesign crux.design))
      z u x x' y y') : False := by
  obtain ⟨hzu, hzx, hzx', hzy, hzy', hux, hux', huy, huy', hxx', hxy, hxy', hx'y, hx'y', hyy',
    m₁, m₂, m₃, m₄, m₅, m₆, m₇, m₈⟩ := hconfig
  have t₁ := crux.isTightGap_cruxScaledAtom hzu hzx hux m₁
  have t₂ := crux.isTightGap_cruxScaledAtom hzu hzx' hux' m₂
  have t₃ := crux.isTightGap_cruxScaledAtom hzu hzy huy m₃
  have t₄ := crux.isTightGap_cruxScaledAtom hzu hzy' huy' m₄
  have t₅ := crux.isTightGap_cruxScaledAtom hzx hzy hxy m₅
  have t₆ := crux.isTightGap_cruxScaledAtom hzx hzy' hxy' m₆
  have t₇ := crux.isTightGap_cruxScaledAtom hzx' hzy hx'y m₇
  have t₈ := crux.isTightGap_cruxScaledAtom hzx' hzy' hx'y' m₈
  rcases link8_parallel_or_split t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ with
    ⟨r, hr⟩ | ⟨r, hr⟩ | ⟨hunit, e₁, e₂, e₃, e₄, e₅⟩
  · exact crux.hasNoParallelPair (hasParallelPair_of_scaled crux hxx' hr)
  · exact crux.hasNoParallelPair (hasParallelPair_of_scaled crux hyy' hr)
  · refine false_of_scaled_split crux z hunit fun w hw => ?_
    rcases eq_of_distinct6 hzu hzx hzx' hzy hzy' hux hux' huy huy' hxx' hxy hxy' hx'y hx'y'
      hyy' w with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hw
    · exact e₁
    · exact e₂
    · exact e₃
    · exact e₄
    · exact e₅

/-- **NO CRUX HAS A SPLIT7 IN ITS ARGMAX FAMILY (CF1, section 6.2).**  K4LINK
(`Gtz.LinkConfig.split7_unit_and_orthogonal`) makes the scaled atom `z` a unit vector
orthogonal to the five other scaled atoms, against
`Gtz.SixThreeCrux.hasStrictlyDominatingCoSingletons`.  Real-only. -/
theorem SixThreeCrux.false_of_splitSeven_mem_chartArgmaxFamily (crux : SixThreeCrux)
    {z w₁ w₂ w₃ w₄ v : Fin 6}
    (hconfig : IsSplitSevenConfiguration (chartArgmaxFamily (chartPointOfDesign crux.design))
      z w₁ w₂ w₃ w₄ v) : False := by
  obtain ⟨hz₁, hz₂, hz₃, hz₄, hzv, h₁₂, h₁₃, h₁₄, h₁v, h₂₃, h₂₄, h₂v, h₃₄, h₃v, h₄v,
    m₁₂, m₁₃, m₁₄, m₂₃, m₂₄, m₃₄, mv⟩ := hconfig
  have t₁₂ := crux.isTightGap_cruxScaledAtom hz₁ hz₂ h₁₂ m₁₂
  have t₁₃ := crux.isTightGap_cruxScaledAtom hz₁ hz₃ h₁₃ m₁₃
  have t₁₄ := crux.isTightGap_cruxScaledAtom hz₁ hz₄ h₁₄ m₁₄
  have t₂₃ := crux.isTightGap_cruxScaledAtom hz₂ hz₃ h₂₃ m₂₃
  have t₂₄ := crux.isTightGap_cruxScaledAtom hz₂ hz₄ h₂₄ m₂₄
  have t₃₄ := crux.isTightGap_cruxScaledAtom hz₃ hz₄ h₃₄ m₃₄
  have tv := crux.isTightGap_cruxScaledAtom hzv hz₁ h₁v.symm mv
  obtain ⟨hunit, e₁, e₂, e₃, e₄, e₅⟩ :=
    split7_unit_and_orthogonal t₁₂ t₁₃ t₁₄ t₂₃ t₂₄ t₃₄ tv
  refine false_of_scaled_split crux z hunit fun w hw => ?_
  rcases eq_of_distinct6 hz₁ hz₂ hz₃ hz₄ hzv h₁₂ h₁₃ h₁₄ h₁v h₂₃ h₂₄ h₂v h₃₄ h₃v h₄v w with
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl hw
  · exact e₁
  · exact e₂
  · exact e₃
  · exact e₄
  · exact e₅

/-- **NO CRUX HAS A FAN7 IN ITS ARGMAX FAMILY (CF1, section 3.2).**  The proof uses only the
tightness of the argmax triples (`Gtz.LinkConfig.false_of_fan7`), and no other crux field.
Real-only. -/
theorem SixThreeCrux.false_of_fanSeven_mem_chartArgmaxFamily (crux : SixThreeCrux)
    {z w₁ w₂ w₃ w₄ : Fin 6}
    (hconfig : IsFanSevenConfiguration (chartArgmaxFamily (chartPointOfDesign crux.design))
      z w₁ w₂ w₃ w₄) : False := by
  obtain ⟨hz₁, hz₂, hz₃, hz₄, h₁₂, h₁₃, h₁₄, h₂₃, h₂₄, h₃₄,
    m₁₂, m₁₃, m₁₄, m₂₃, m₂₄, m₃₄, mf⟩ := hconfig
  exact false_of_fan7 (crux.isTightGap_cruxScaledAtom hz₁ hz₂ h₁₂ m₁₂)
    (crux.isTightGap_cruxScaledAtom hz₁ hz₃ h₁₃ m₁₃)
    (crux.isTightGap_cruxScaledAtom hz₁ hz₄ h₁₄ m₁₄)
    (crux.isTightGap_cruxScaledAtom hz₂ hz₃ h₂₃ m₂₃)
    (crux.isTightGap_cruxScaledAtom hz₂ hz₄ h₂₄ m₂₄)
    (crux.isTightGap_cruxScaledAtom hz₃ hz₄ h₃₄ m₃₄)
    (crux.isTightGap_cruxScaledAtom h₁₂ h₁₃ h₂₃ mf)

/-- A PLANE8 configuration in a family of triples of `Fin 6`: six distinct labels, the triple
`l, j, k`, the six triples `l, j, cᵢ` and `l, k, cᵢ`, and the triple `c₁, c₂, c₃` in the
family. -/
def IsPlaneEightConfiguration (family : Finset (Finset (Fin 6))) (l j k c₁ c₂ c₃ : Fin 6) :
    Prop :=
  l ≠ j ∧ l ≠ k ∧ j ≠ k ∧ l ≠ c₁ ∧ l ≠ c₂ ∧ l ≠ c₃ ∧ j ≠ c₁ ∧ j ≠ c₂ ∧ j ≠ c₃ ∧ k ≠ c₁ ∧
    k ≠ c₂ ∧ k ≠ c₃ ∧ c₁ ≠ c₂ ∧ c₁ ≠ c₃ ∧ c₂ ≠ c₃ ∧
    {l, j, k} ∈ family ∧ {l, j, c₁} ∈ family ∧ {l, k, c₁} ∈ family ∧ {l, j, c₂} ∈ family ∧
    {l, k, c₂} ∈ family ∧ {l, j, c₃} ∈ family ∧ {l, k, c₃} ∈ family ∧ {c₁, c₂, c₃} ∈ family

/-- **NO CRUX HAS A PLANE8 IN ITS ARGMAX FAMILY (CF1, section 2.5).**  The proof uses only the
tightness of the argmax triples (`Gtz.LinkConfig.false_of_plane8`), and no other crux field.
Real-only. -/
theorem SixThreeCrux.false_of_planeEight_mem_chartArgmaxFamily (crux : SixThreeCrux)
    {l j k c₁ c₂ c₃ : Fin 6}
    (hconfig : IsPlaneEightConfiguration (chartArgmaxFamily (chartPointOfDesign crux.design))
      l j k c₁ c₂ c₃) : False := by
  obtain ⟨hlj, hlk, hjk, hl₁, hl₂, hl₃, hj₁, hj₂, hj₃, hk₁, hk₂, hk₃, h₁₂, h₁₃, h₂₃,
    mH, m₁, m₁', m₂, m₂', m₃, m₃', mc⟩ := hconfig
  exact false_of_plane8 (crux.isTightGap_cruxScaledAtom hlj hlk hjk mH)
    (crux.isTightGap_cruxScaledAtom hlj hl₁ hj₁ m₁)
    (crux.isTightGap_cruxScaledAtom hlk hl₁ hk₁ m₁')
    (crux.isTightGap_cruxScaledAtom hlj hl₂ hj₂ m₂)
    (crux.isTightGap_cruxScaledAtom hlk hl₂ hk₂ m₂')
    (crux.isTightGap_cruxScaledAtom hlj hl₃ hj₃ m₃)
    (crux.isTightGap_cruxScaledAtom hlk hl₃ hk₃ m₃')
    (crux.isTightGap_cruxScaledAtom h₁₂ h₁₃ h₂₃ mc)

/-! ## The count lemma: fifteen triples hold a C-configuration or a LINK8 -/

namespace LinkConfig

/-- **A light label.**  A family of a maximum of five triples of `Fin 6` has a label that is
in two of the triples or less.  The six counts of the triples through a label have the sum
`3 |family| ≤ 15`.  Six counts of three or more have the sum `18` or more. -/
theorem exists_label_deg_le_two (missing : Finset (Finset (Fin 6)))
    (hcard : ∀ T ∈ missing, T.card = 3) (hsize : missing.card ≤ 5) :
    ∃ z : Fin 6, (missing.filter fun T => z ∈ T).card ≤ 2 := by
  by_contra hcon
  push Not at hcon
  have hcount : ∀ T ∈ missing, (Finset.univ.filter fun w : Fin 6 => w ∈ T).card = 3 := by
    intro T hT
    have hset : (Finset.univ.filter fun w : Fin 6 => w ∈ T) = T := by
      ext w
      simp
    rw [hset, hcard T hT]
  have hswap : ∑ w : Fin 6, (missing.filter fun T => w ∈ T).card
      = ∑ T ∈ missing, (Finset.univ.filter fun w : Fin 6 => w ∈ T).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [Finset.sum_congr rfl hcount, Finset.sum_const, smul_eq_mul] at hswap
  have hlow : ∑ _w : Fin 6, 3 ≤ ∑ w : Fin 6, (missing.filter fun T => w ∈ T).card :=
    Finset.sum_le_sum fun w _ => hcon w
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hlow
  omega

/-- A finite set with a maximum of two elements that holds two distinct elements holds no
other element. -/
theorem eq_or_eq_of_card_le_two {s : Finset (Finset (Fin 6))} (hs : s.card ≤ 2)
    {A B C : Finset (Fin 6)} (hA : A ∈ s) (hB : B ∈ s) (hC : C ∈ s) (hAB : A ≠ B) :
    C = A ∨ C = B := by
  by_contra hne
  push Not at hne
  have hsub : ({A, B, C} : Finset (Finset (Fin 6))) ⊆ s := by
    intro S hS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl | rfl
    · exact hA
    · exact hB
    · exact hC
  have h3 : ({A, B, C} : Finset (Finset (Fin 6))).card = 3 :=
    Finset.card_eq_three.mpr ⟨A, B, C, hAB, Ne.symm hne.1, Ne.symm hne.2, rfl⟩
  have := Finset.card_le_card hsub
  omega

/-- A triple that holds the label `z` is `{z, p, q}` for two other distinct labels. -/
theorem exists_pair_of_mem {T : Finset (Fin 6)} (hT : T.card = 3) {z : Fin 6} (hz : z ∈ T) :
    ∃ p q : Fin 6, p ≠ q ∧ p ≠ z ∧ q ≠ z ∧ T = {z, p, q} := by
  have h2 : (T.erase z).card = 2 := by
    rw [Finset.card_erase_of_mem hz, hT]
  obtain ⟨p, q, hpq, hpqT⟩ := Finset.card_eq_two.mp h2
  have hp : p ∈ T.erase z := by
    rw [hpqT]
    simp
  have hq : q ∈ T.erase z := by
    rw [hpqT]
    simp
  refine ⟨p, q, hpq, Finset.ne_of_mem_erase hp, Finset.ne_of_mem_erase hq, ?_⟩
  rw [← Finset.insert_erase hz, hpqT]

/-- Outside three distinct labels of `Fin 6` there are two more distinct labels. -/
theorem exists_two_outside {z p q : Fin 6} (hzp : z ≠ p) (hzq : z ≠ q) (hpq : p ≠ q) :
    ∃ r s : Fin 6, r ≠ s ∧ r ≠ z ∧ r ≠ p ∧ r ≠ q ∧ s ≠ z ∧ s ≠ p ∧ s ≠ q := by
  have h3 : ((Finset.univ : Finset (Fin 6)) \ {z, p, q}).card = 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_eq_three.mpr ⟨z, p, q, hzp, hzq, hpq, rfl⟩]
  obtain ⟨r, s, t, hrs, -, -, hrst⟩ := Finset.card_eq_three.mp h3
  have hr : r ∈ (Finset.univ : Finset (Fin 6)) \ {z, p, q} := by
    rw [hrst]
    simp
  have hs : s ∈ (Finset.univ : Finset (Fin 6)) \ {z, p, q} := by
    rw [hrst]
    simp
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, not_or] at hr hs
  exact ⟨r, s, hrs, hr.1, hr.2.1, hr.2.2, hs.1, hs.2.1, hs.2.2⟩

/-- The four labels `z + 1`, `z + 2`, `z + 3` and `z + 4` of `Fin 6` are distinct, and they
are not `z`. -/
theorem shift4_ne (z : Fin 6) :
    z + 1 ≠ z + 2 ∧ z + 1 ≠ z + 3 ∧ z + 1 ≠ z + 4 ∧ z + 2 ≠ z + 3 ∧ z + 2 ≠ z + 4 ∧
      z + 3 ≠ z + 4 ∧ z + 1 ≠ z ∧ z + 2 ≠ z ∧ z + 3 ≠ z ∧ z + 4 ≠ z := by
  fin_cases z <;> decide

/-- **A pair cover gives a C-configuration.**  The label `w` and the pair `{c, c'}` (off `w`)
have this property: each triple that is not in the family and does not contain `w` contains
`c` and `c'`.  Then the triple `{j, k, l}` of the three remaining labels, with `c` and `c'`,
is a C-configuration.  The kernel proof of `Gtz.exists_isCConfiguration_of_seventeen_le_card`
uses the same method. -/
theorem exists_isCConfiguration_of_cover (family : Finset (Finset (Fin 6))) (w c c' : Fin 6)
    (hcc' : c ≠ c') (hcw : c ≠ w) (hc'w : c' ≠ w)
    (hcov : ∀ T : Finset (Fin 6), T.card = 3 → T ∉ family → w ∉ T → c ∈ T ∧ c' ∈ T) :
    ∃ j k l c c' : Fin 6, IsCConfiguration family j k l c c' := by
  have hthree : ((Finset.univ : Finset (Fin 6)) \ {w, c, c'}).card = 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_eq_three.mpr ⟨w, c, c', hcw.symm, hc'w.symm, hcc', rfl⟩]
  obtain ⟨j, k, l, hjk, hjl, hkl, hH⟩ := Finset.card_eq_three.mp hthree
  have hmemH : ∀ x, x ∈ ({j, k, l} : Finset (Fin 6)) → x ≠ w ∧ x ≠ c ∧ x ≠ c' := by
    intro x hx
    rw [← hH] at hx
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, not_or] at hx
    exact hx
  obtain ⟨hjw, hjc, hjc'⟩ := hmemH j (by simp)
  obtain ⟨hkw, hkc, hkc'⟩ := hmemH k (by simp)
  obtain ⟨hlw, hlc, hlc'⟩ := hmemH l (by simp)
  have hin : ∀ T : Finset (Fin 6), T.card = 3 → w ∉ T → ¬ (c ∈ T ∧ c' ∈ T) → T ∈ family := by
    intro T hT hwT hnot
    by_contra hTF
    exact hnot (hcov T hT hTF hwT)
  refine ⟨j, k, l, c, c', hjk, hjl, hkl, hjc.symm, hkc.symm, hlc.symm, hjc'.symm, hkc'.symm,
    hlc'.symm, hcc', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hin _ (Finset.card_eq_three.mpr ⟨j, k, l, hjk, hjl, hkl, rfl⟩)
      (by simp [hjw.symm, hkw.symm, hlw.symm]) (by simp [hjc.symm, hkc.symm, hlc.symm])
  · exact hin _ (Finset.card_eq_three.mpr ⟨c, k, l, hkc.symm, hlc.symm, hkl, rfl⟩)
      (by simp [hcw.symm, hkw.symm, hlw.symm]) (by simp [hcc'.symm, hkc'.symm, hlc'.symm])
  · exact hin _ (Finset.card_eq_three.mpr ⟨c, j, l, hjc.symm, hlc.symm, hjl, rfl⟩)
      (by simp [hcw.symm, hjw.symm, hlw.symm]) (by simp [hcc'.symm, hjc'.symm, hlc'.symm])
  · exact hin _ (Finset.card_eq_three.mpr ⟨c, j, k, hjc.symm, hkc.symm, hjk, rfl⟩)
      (by simp [hcw.symm, hjw.symm, hkw.symm]) (by simp [hcc'.symm, hjc'.symm, hkc'.symm])
  · exact hin _ (Finset.card_eq_three.mpr ⟨c', k, l, hkc'.symm, hlc'.symm, hkl, rfl⟩)
      (by simp [hc'w.symm, hkw.symm, hlw.symm]) (by simp [hcc', hkc.symm, hlc.symm])
  · exact hin _ (Finset.card_eq_three.mpr ⟨c', j, l, hjc'.symm, hlc'.symm, hjl, rfl⟩)
      (by simp [hc'w.symm, hjw.symm, hlw.symm]) (by simp [hcc', hjc.symm, hlc.symm])
  · exact hin _ (Finset.card_eq_three.mpr ⟨c', j, k, hjc'.symm, hkc'.symm, hjk, rfl⟩)
      (by simp [hc'w.symm, hjw.symm, hkw.symm]) (by simp [hcc', hjc.symm, hkc.symm])

/-- **A matching cover gives a LINK8.**  The labels `z, x, x', y, y'` are distinct.  Each
triple that is not in the family and contains `z` contains the pair `{x, x'}` or the pair
`{y, y'}`.  Then the sixth label `u` makes a LINK8 configuration. -/
theorem exists_isLinkEightConfiguration_of_cover (family : Finset (Finset (Fin 6)))
    {z x x' y y' : Fin 6} (hxx' : x ≠ x') (hxy : x ≠ y) (hxy' : x ≠ y') (hx'y : x' ≠ y)
    (hx'y' : x' ≠ y') (hyy' : y ≠ y') (hxz : x ≠ z) (hx'z : x' ≠ z) (hyz : y ≠ z)
    (hy'z : y' ≠ z)
    (hcov : ∀ T : Finset (Fin 6), T.card = 3 → T ∉ family → z ∈ T →
      (x ∈ T ∧ x' ∈ T) ∨ (y ∈ T ∧ y' ∈ T)) :
    ∃ u : Fin 6, IsLinkEightConfiguration family z u x x' y y' := by
  obtain ⟨u, hu⟩ : ∃ u : Fin 6, u ∉ ({z, x, x', y, y'} : Finset (Fin 6)) := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ : Finset (Fin 6)) ⊆ {z, x, x', y, y'} := fun u _ => hall u
    have c₀ := Finset.card_le_card hsub
    have c₁ := Finset.card_insert_le z ({x, x', y, y'} : Finset (Fin 6))
    have c₂ := Finset.card_insert_le x ({x', y, y'} : Finset (Fin 6))
    have c₃ := Finset.card_insert_le x' ({y, y'} : Finset (Fin 6))
    have c₄ := Finset.card_insert_le y ({y'} : Finset (Fin 6))
    rw [Finset.card_singleton] at c₄
    rw [Finset.card_univ, Fintype.card_fin] at c₀
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
  obtain ⟨huz, hux, hux', huy, huy'⟩ := hu
  have key : ∀ T : Finset (Fin 6), T.card = 3 → z ∈ T → ¬ (x ∈ T ∧ x' ∈ T) →
      ¬ (y ∈ T ∧ y' ∈ T) → T ∈ family := by
    intro T hT hzT h₁ h₂
    by_contra hTF
    rcases hcov T hT hTF hzT with h | h
    · exact h₁ h
    · exact h₂ h
  refine ⟨u, Ne.symm huz, Ne.symm hxz, Ne.symm hx'z, Ne.symm hyz, Ne.symm hy'z, hux,
    hux', huy, huy', hxx', hxy, hxy', hx'y, hx'y', hyy', ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · exact key _ (Finset.card_eq_three.mpr ⟨z, u, x, Ne.symm huz, hxz.symm, hux, rfl⟩)
      (by simp) (by simp [hx'z, Ne.symm hux', hxx'.symm]) (by simp [hyz, Ne.symm huy, hxy.symm])
  · exact key _ (Finset.card_eq_three.mpr ⟨z, u, x', Ne.symm huz, hx'z.symm, hux', rfl⟩)
      (by simp) (by simp [hxz, Ne.symm hux, hxx']) (by simp [hyz, Ne.symm huy, hx'y.symm])
  · exact key _ (Finset.card_eq_three.mpr ⟨z, u, y, Ne.symm huz, hyz.symm, huy, rfl⟩)
      (by simp) (by simp [hxz, Ne.symm hux, hxy]) (by simp [hy'z, Ne.symm huy', hyy'.symm])
  · exact key _ (Finset.card_eq_three.mpr ⟨z, u, y', Ne.symm huz, hy'z.symm, huy', rfl⟩)
      (by simp) (by simp [hxz, Ne.symm hux, hxy']) (by simp [hyz, Ne.symm huy, hyy'])
  · exact key _ (Finset.card_eq_three.mpr ⟨z, x, y, hxz.symm, hyz.symm, hxy, rfl⟩)
      (by simp) (by simp [hx'z, hxx'.symm, hx'y]) (by simp [hy'z, hxy'.symm, hyy'.symm])
  · exact key _ (Finset.card_eq_three.mpr ⟨z, x, y', hxz.symm, hy'z.symm, hxy', rfl⟩)
      (by simp) (by simp [hx'z, hxx'.symm, hx'y']) (by simp [hyz, hxy.symm, hyy'])
  · exact key _ (Finset.card_eq_three.mpr ⟨z, x', y, hx'z.symm, hyz.symm, hx'y, rfl⟩)
      (by simp) (by simp [hxz, hxx', hxy]) (by simp [hy'z, hx'y'.symm, hyy'.symm])
  · exact key _ (Finset.card_eq_three.mpr ⟨z, x', y', hx'z.symm, hy'z.symm, hx'y', rfl⟩)
      (by simp) (by simp [hxz, hxx', hxy']) (by simp [hyz, hx'y.symm, hyy'])

end LinkConfig

/-- **FIFTEEN TRIPLES HOLD A C-CONFIGURATION OR A LINK8.**  Each family of fifteen or more
triples of `Fin 6` contains a C-configuration or a LINK8 configuration.  A maximum of five
triples are missing.  A label `z` is in two missing triples or less
(`Gtz.LinkConfig.exists_label_deg_le_two`).

If no two missing triples through `z` have a second common label, the missing triples through
`z` make a matching of the link of `z`.  Then the family has a LINK8 at `z`.  If not, the two
missing triples through `z` have the common label `a`.  Put `Q` for the four labels that are
not `z` or `a`.  A missing triple that does not contain `a` is `Q` minus one label.

If two labels `v, v'` of `Q` have `Q - v` and `Q - v'` in the family, the label `a` and the
pair `{v, v'}` give a C-configuration.  If one label `v` has `Q - v` in the family, the label
`v` and the pair `{z, a}` give a C-configuration.  If no label has it, six triples are missing.
A script (not a kernel fact) did a test of this case split on all families with a maximum of
five missing triples. -/
theorem exists_cConfiguration_or_linkEight_of_fifteen_le_card
    (family : Finset (Finset (Fin 6))) (hfamily : ∀ T ∈ family, T.card = 3)
    (hcard : 15 ≤ family.card) :
    (∃ j k l c c' : Fin 6, IsCConfiguration family j k l c c') ∨
      (∃ z u x x' y y' : Fin 6, IsLinkEightConfiguration family z u x x' y y') := by
  have hsub : family ⊆ Finset.powersetCard 3 (Finset.univ : Finset (Fin 6)) :=
    fun T hT => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hfamily T hT⟩
  have hallCard : (Finset.powersetCard 3 (Finset.univ : Finset (Fin 6))).card = 20 := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rfl
  obtain ⟨missing, hmissing⟩ : ∃ missing : Finset (Finset (Fin 6)),
      missing = Finset.powersetCard 3 (Finset.univ : Finset (Fin 6)) \ family := ⟨_, rfl⟩
  have hmissingCard : missing.card ≤ 5 := by
    rw [hmissing, Finset.card_sdiff_of_subset hsub, hallCard]
    omega
  have hmissingTriple : ∀ T ∈ missing, T.card = 3 := fun T hT => by
    rw [hmissing] at hT
    exact (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hT).1).2
  have hmem : ∀ T : Finset (Fin 6), T.card = 3 → T ∉ family → T ∈ missing := fun T hT hTF => by
    rw [hmissing]
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hT⟩, hTF⟩
  have hnot : ∀ T ∈ missing, T ∉ family := fun T hT => by
    rw [hmissing] at hT
    exact (Finset.mem_sdiff.mp hT).2
  obtain ⟨z, hz⟩ := LinkConfig.exists_label_deg_le_two missing hmissingTriple hmissingCard
  by_cases hcherry : ∃ T₁ ∈ missing, ∃ T₂ ∈ missing, T₁ ≠ T₂ ∧ z ∈ T₁ ∧ z ∈ T₂ ∧
      ∃ a : Fin 6, a ≠ z ∧ a ∈ T₁ ∧ a ∈ T₂
  · left
    obtain ⟨T₁, hT₁, T₂, hT₂, h₁₂, hz₁, hz₂, a, haz, ha₁, ha₂⟩ := hcherry
    have hza : ∀ T ∈ missing, z ∈ T → T = T₁ ∨ T = T₂ := fun T hT hzT =>
      LinkConfig.eq_or_eq_of_card_le_two hz (Finset.mem_filter.mpr ⟨hT₁, hz₁⟩)
        (Finset.mem_filter.mpr ⟨hT₂, hz₂⟩) (Finset.mem_filter.mpr ⟨hT, hzT⟩) h₁₂
    have hzaa : ∀ T ∈ missing, z ∈ T → a ∈ T := fun T hT hzT => by
      rcases hza T hT hzT with rfl | rfl
      · exact ha₁
      · exact ha₂
    obtain ⟨Q, hQ⟩ : ∃ Q : Finset (Fin 6), Q = (Finset.univ.erase z).erase a := ⟨_, rfl⟩
    have hmemQ : ∀ v, v ∈ Q ↔ v ≠ z ∧ v ≠ a := fun v => by
      rw [hQ, Finset.mem_erase, Finset.mem_erase]
      simp only [Finset.mem_univ, and_true]
      exact and_comm
    have hQcard : Q.card = 4 := by
      rw [hQ, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨haz, Finset.mem_univ a⟩),
        Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ, Fintype.card_fin]
    have havoid : ∀ T ∈ missing, a ∉ T → T ⊆ Q := by
      intro T hT haT v hv
      rw [hmemQ]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rw [h] at hv
        exact haT (hzaa T hT hv)
      · rw [h] at hv
        exact haT hv
    have heq : ∀ T : Finset (Fin 6), T.card = 3 → T ⊆ Q → ∀ v ∈ Q, v ∉ T → T = Q.erase v := by
      intro T hT hTQ v hvQ hvT
      apply Finset.eq_of_subset_of_card_le
      · intro t ht
        rw [Finset.mem_erase]
        exact ⟨fun h => hvT (h ▸ ht), hTQ ht⟩
      · rw [Finset.card_erase_of_mem hvQ]
        omega
    by_cases hS2 : ∃ v ∈ Q, ∃ v' ∈ Q, v ≠ v' ∧ Q.erase v ∈ family ∧ Q.erase v' ∈ family
    · obtain ⟨v, hvQ, v', hv'Q, hvv', hvF, hv'F⟩ := hS2
      refine LinkConfig.exists_isCConfiguration_of_cover family a v v' hvv'
        ((hmemQ v).mp hvQ).2 ((hmemQ v').mp hv'Q).2 fun T hT hTF haT => ?_
      have hTQ := havoid T (hmem T hT hTF) haT
      constructor
      · by_contra hvT
        rw [heq T hT hTQ v hvQ hvT] at hTF
        exact hTF hvF
      · by_contra hv'T
        rw [heq T hT hTQ v' hv'Q hv'T] at hTF
        exact hTF hv'F
    · push Not at hS2
      -- at most one label `v` of `Q` has `Q - v` in the family
      have hpresent : (Q.filter fun v => Q.erase v ∈ family).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun v hv v' hv' => ?_
        rw [Finset.mem_filter] at hv hv'
        by_contra hne
        exact hS2 v hv.1 v' hv'.1 hne hv.2 hv'.2
      have hsplitQ := Finset.card_filter_add_card_filter_not
        (s := Q) (fun v => Q.erase v ∈ family)
      rw [hQcard] at hsplitQ
      -- the missing triples that avoid `a`
      have himage : (Q.filter fun v => Q.erase v ∉ family).image (fun v => Q.erase v)
          ⊆ missing.filter fun T => a ∉ T := by
        intro T hT
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hT
        rw [Finset.mem_filter] at hv
        refine Finset.mem_filter.mpr ⟨hmem _ ?_ hv.2, ?_⟩
        · rw [Finset.card_erase_of_mem hv.1, hQcard]
        · intro haQ
          exact ((hmemQ a).mp (Finset.mem_of_mem_erase haQ)).2 rfl
      have hinj : Set.InjOn (fun v => Q.erase v) ↑(Q.filter fun v => Q.erase v ∉ family) := by
        intro v hv v' hv' hvv'
        by_contra hne
        have hvQ := (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).1
        have hmemv : v ∈ Q.erase v' := Finset.mem_erase.mpr ⟨hne, hvQ⟩
        have hvv : v ∈ Q.erase v := by
          have h' : (fun v => Q.erase v) v = (fun v => Q.erase v) v' := hvv'
          simp only at h'
          rw [h']
          exact hmemv
        exact (Finset.notMem_erase v Q) hvv
      have havoidCard := Finset.card_le_card himage
      rw [Finset.card_image_of_injOn hinj] at havoidCard
      have hmissSplit := Finset.card_filter_add_card_filter_not
        (s := missing) (fun T => a ∈ T)
      have hholdCard : 2 ≤ (missing.filter fun T => a ∈ T).card := by
        have hsub2 : ({T₁, T₂} : Finset (Finset (Fin 6))) ⊆ missing.filter fun T => a ∈ T := by
          intro S hS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hS
          rcases hS with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨hT₁, ha₁⟩
          · exact Finset.mem_filter.mpr ⟨hT₂, ha₂⟩
        have := Finset.card_le_card hsub2
        rw [Finset.card_pair h₁₂] at this
        exact this
      -- one label `v` of `Q` has `Q - v` in the family
      obtain ⟨v, hvQ, hvF⟩ : ∃ v ∈ Q, Q.erase v ∈ family := by
        by_contra hnone
        push Not at hnone
        have hzero : (Q.filter fun v => Q.erase v ∈ family).card = 0 :=
          Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun v hv => hnone v hv)
        omega
      have hholdTwo : (missing.filter fun T => a ∈ T).card ≤ 2 := by omega
      refine LinkConfig.exists_isCConfiguration_of_cover family v z a haz.symm
        ((hmemQ v).mp hvQ).1.symm ((hmemQ v).mp hvQ).2.symm fun T hT hTF hvT => ?_
      have hTm := hmem T hT hTF
      by_cases haT : a ∈ T
      · rcases LinkConfig.eq_or_eq_of_card_le_two hholdTwo (Finset.mem_filter.mpr ⟨hT₁, ha₁⟩)
          (Finset.mem_filter.mpr ⟨hT₂, ha₂⟩) (Finset.mem_filter.mpr ⟨hTm, haT⟩) h₁₂ with
          rfl | rfl
        · exact ⟨hz₁, ha₁⟩
        · exact ⟨hz₂, ha₂⟩
      · exfalso
        have hTQ := havoid T hTm haT
        rw [heq T hT hTQ v hvQ hvT] at hTF
        exact hTF hvF
  · right
    push Not at hcherry
    obtain ⟨p, q, r, s, hpq, hpr, hps, hqr, hqs, hrs, hpz, hqz, hrz, hsz, hcov⟩ :
        ∃ p q r s : Fin 6, p ≠ q ∧ p ≠ r ∧ p ≠ s ∧ q ≠ r ∧ q ≠ s ∧ r ≠ s ∧ p ≠ z ∧ q ≠ z ∧
          r ≠ z ∧ s ≠ z ∧ ∀ T ∈ missing, z ∈ T → (p ∈ T ∧ q ∈ T) ∨ (r ∈ T ∧ s ∈ T) := by
      have hcases : (missing.filter fun T => z ∈ T).card = 0 ∨
          (missing.filter fun T => z ∈ T).card = 1 ∨
          (missing.filter fun T => z ∈ T).card = 2 := by omega
      rcases hcases with h0 | h1 | h2
      · obtain ⟨n₁₂, n₁₃, n₁₄, n₂₃, n₂₄, n₃₄, n₁, n₂, n₃, n₄⟩ := LinkConfig.shift4_ne z
        refine ⟨z + 1, z + 2, z + 3, z + 4, n₁₂, n₁₃, n₁₄, n₂₃, n₂₄, n₃₄, n₁, n₂, n₃, n₄,
          fun T hT hzT => ?_⟩
        have hin : T ∈ missing.filter fun T => z ∈ T := Finset.mem_filter.mpr ⟨hT, hzT⟩
        rw [Finset.card_eq_zero.mp h0] at hin
        exact absurd hin (Finset.notMem_empty T)
      · obtain ⟨T₁, hT₁⟩ := Finset.card_eq_one.mp h1
        have hT₁m : T₁ ∈ missing.filter fun T => z ∈ T := by
          rw [hT₁]
          exact Finset.mem_singleton_self T₁
        obtain ⟨hT₁miss, hzT₁⟩ := Finset.mem_filter.mp hT₁m
        obtain ⟨p, q, hpq, hpz, hqz, hT₁eq⟩ := LinkConfig.exists_pair_of_mem
          (hmissingTriple T₁ hT₁miss) hzT₁
        obtain ⟨r, s, hrs, hrz, hrp, hrq, hsz, hsp, hsq⟩ :=
          LinkConfig.exists_two_outside hpz.symm hqz.symm hpq
        refine ⟨p, q, r, s, hpq, hrp.symm, hsp.symm, hrq.symm, hsq.symm, hrs, hpz, hqz, hrz,
          hsz, fun T hT hzT => Or.inl ?_⟩
        have hin : T ∈ missing.filter fun T => z ∈ T := Finset.mem_filter.mpr ⟨hT, hzT⟩
        rw [hT₁, Finset.mem_singleton] at hin
        rw [hin, hT₁eq]
        simp
      · obtain ⟨T₁, T₂, h₁₂, hT₁₂⟩ := Finset.card_eq_two.mp h2
        have hT₁m : T₁ ∈ missing.filter fun T => z ∈ T := by
          rw [hT₁₂]
          simp
        have hT₂m : T₂ ∈ missing.filter fun T => z ∈ T := by
          rw [hT₁₂]
          simp
        obtain ⟨hT₁miss, hzT₁⟩ := Finset.mem_filter.mp hT₁m
        obtain ⟨hT₂miss, hzT₂⟩ := Finset.mem_filter.mp hT₂m
        obtain ⟨p, q, hpq, hpz, hqz, hT₁eq⟩ := LinkConfig.exists_pair_of_mem
          (hmissingTriple T₁ hT₁miss) hzT₁
        obtain ⟨r, s, hrs, hrz, hsz, hT₂eq⟩ := LinkConfig.exists_pair_of_mem
          (hmissingTriple T₂ hT₂miss) hzT₂
        have hfree := hcherry T₁ hT₁miss T₂ hT₂miss h₁₂ hzT₁ hzT₂
        have hp₂ : p ∉ T₂ := hfree p hpz (by rw [hT₁eq]; simp)
        have hq₂ : q ∉ T₂ := hfree q hqz (by rw [hT₁eq]; simp)
        rw [hT₂eq] at hp₂ hq₂
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp₂ hq₂
        refine ⟨p, q, r, s, hpq, hp₂.2.1, hp₂.2.2, hq₂.2.1, hq₂.2.2, hrs, hpz, hqz, hrz, hsz,
          fun T hT hzT => ?_⟩
        have hin : T ∈ missing.filter fun T => z ∈ T := Finset.mem_filter.mpr ⟨hT, hzT⟩
        rw [hT₁₂, Finset.mem_insert, Finset.mem_singleton] at hin
        rcases hin with rfl | rfl
        · left
          rw [hT₁eq]
          simp
        · right
          rw [hT₂eq]
          simp
    obtain ⟨u, hu⟩ := LinkConfig.exists_isLinkEightConfiguration_of_cover family hpq hpr hps
      hqr hqs hrs hpz hqz hrz hsz fun T hT hTF hzT => hcov T (hmem T hT hTF) hzT
    exact ⟨z, u, p, q, r, s, hu⟩

/-! ## The rungs fifteen and sixteen -/

/-- **A MAXIMUM OF FOURTEEN ACTIVE BLOCKS AT A CRUX.**  A crux with fifteen or more argmax
triples holds a C-configuration or a LINK8 in its argmax family
(`Gtz.exists_cConfiguration_or_linkEight_of_fifteen_le_card`).  No crux holds one
(`Gtz.SixThreeCrux.false_of_cConfiguration_mem_chartArgmaxFamily`,
`Gtz.SixThreeCrux.false_of_linkEight_mem_chartArgmaxFamily`).  Real-only. -/
theorem SixThreeCrux.card_chartArgmaxFamily_le_fourteen (crux : SixThreeCrux) :
    (chartArgmaxFamily (chartPointOfDesign crux.design)).card ≤ 14 := by
  by_contra hmany
  have hfamily : ∀ T ∈ chartArgmaxFamily (chartPointOfDesign crux.design), T.card = 3 :=
    fun T hT => ((mem_chartArgmaxFamily_iff _ T).mp hT).1
  rcases exists_cConfiguration_or_linkEight_of_fifteen_le_card _ hfamily (by omega) with
    ⟨j, k, l, c, c', hconfig⟩ | ⟨z, u, x, x', y, y', hconfig⟩
  · exact crux.false_of_cConfiguration_mem_chartArgmaxFamily hconfig
  · exact crux.false_of_linkEight_mem_chartArgmaxFamily hconfig

/-- **THE RUNGS FIFTEEN TO TWENTY OF THE INDEX LADDER.**  No `(6,3)` counterexample has
fifteen or more active blocks.  The remaining counts of the ladder are `5` to `14`.
Real-only. -/
theorem isSixThreeActiveCountExcluded_of_fifteen_le (count : ℕ) (hcount : 15 ≤ count) :
    IsSixThreeActiveCountExcluded count := by
  intro crux hequal
  have hceiling := crux.card_chartArgmaxFamily_le_fourteen
  omega

end Gtz
