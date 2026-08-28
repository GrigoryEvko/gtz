/-
# The captured-plane frame: nine singular gaps, live shadows, and the conic trichotomy

The capture theorem `Gtz.exists_dependent_of_pairMinorNonneg_of_coMinorNonneg`
produces a DEPENDENT triple at a primitive `(6,3)` tie that satisfies the support
law and strict pair-minor positivity.  This module builds the frame of that
captured plane.  The three in-atoms span one plane `P`, and the cross product
`c = g_x x g_y` is the one normal for every in-pair.

## The deliverables

* **A1** `Gtz.captured_mixed_bracket_ne_zero` — each mixed triple has a bracket
  that is not zero.  A second zero bracket on an in-pair puts four atoms in one
  plane, against the landed coplanar cap.
* **A2** `Gtz.captured_mixed_gapDet_eq_zero` — the nine mixed triples dominate
  with EXACTLY singular gaps.  The support law converts A1 into domination, and
  a dominator at a tie has gap determinant zero.
* **A4** `Gtz.captured_criticality` — the criticality identity.  At each in-pair
  `{i, j}` and each out-label `w`:

      `pairAdjugateForm D i j (g_w) = (l_w - 1) * pairGapMinor g_i g_j` .

  The engine is one universal identity,
  `Gtz.tripleGapDet_eq_pairGapMinor_mul_sub_pairAdjugateForm`, assembled from
  the landed `Gtz.discriminantTie` bridge and the landed FirstTouch identity.
  `Gtz.captured_criticality_shadow` is the same law read at the shadow, with
  the leverage split `l_w = l_sigma + nu^2 / (c . c)`.
* **A3** `Gtz.captured_shadow_ne_zero` — every shadow is a vector that is not
  zero.  A zero shadow makes the atom normal to `P`, the criticality identity
  reads `(l_w - 1) * pairGapMinor = 0`, and the all-heavy law with the
  strict pair minor rejects that.
* **A5** `Gtz.captured_shadow_on_conic` — the two conic forms `Q1` and `Q2`
  (`Gtz.capturedConicOne`, `Gtz.capturedConicTwo`, chart matrices in the basis
  `(g_x, g_y)`) are null at every shadow.  The scalar form is
  `Gtz.captured_shadow_on_conic_scalar`; the cross-multiplied difference of two
  criticality identities cancels the whole right side.
* **A6** `Gtz.captured_conic_ne_zero` — the two conic forms are not zero.  A
  zero form makes `c . (g_x x g_z) = 0` or `c . (g_y x g_z) = 0` through three
  chart evaluations, and `Gtz.captured_pairing_xz_ne_zero` with its mirror
  rejects the two pairings.
* **A7** `Gtz.captured_line_or_proportional` — the trichotomy.  Either all
  shadows are pairwise parallel, or `Q2 = rho . Q1` with `rho` not zero.  Two
  non-parallel shadows are two independent null vectors, and the null-pair
  lemma `Gtz.quadNullPair_smul_eq` reads each form as one product of two lines.

## The chart and the normalization

The chart is the basis `(g_x, g_y)` of `P`.  The chart coordinates of a shadow
are the CLEARED Cramer numerators `Gtz.capturedCoord`; the denominator is
`c . c`, and `Gtz.captured_shadow_resolution` states the exact resolution

    `(c . c) • sigma_w  =  chi_0 • g_x + chi_1 • g_y` .

The A4 normalization is denominator-free: the adjugate quadratic of the in-pair
at the out-atom equals `(l_w - 1)` times the pair minor, with factor ONE.

## Reuse

The quadratic `Gtz.pairAdjugateForm` is the landed FirstTouch form; this module
adds the polar `Gtz.adjPolarForm`, the chart matrix `Gtz.adjForm`, and no new
quadratic.  Mathlib supplies `cross_dot_cross`; the tree supplies
`Gtz.cross_dot_left`, `Gtz.cross_dot_right`, `Gtz.cross_dot_erased_eq_bracket`,
`Gtz.false_of_two_vanishing_brackets_on_pair`,
`Gtz.gapDet_eq_zero_of_dominates_of_isTie` and
`Gtz.allHeavy_of_isPrimitiveDesign_of_isTie_sixThree`.

[MEASURED 2026-08-28, `scratchpad/gate.py`, exact rational arithmetic, 200
random draws for each check.  Ten identity families passed: the universal A4
identity, the oblique resolution, Binet-Cauchy, the cross of a plane
combination, the two Cramer identities `Z1` and `Z2`, the nine A6 chart
evaluations, the null-pair lemma, the coplanar leverage identity, the shadow
Pythagoras with the resolution, and the two final linear steps of A6.]
-/
import Gtz.Wave.WeightedDetCapture
import Gtz.Wave.OffPairMomentProducer
import Gtz.Wave.KOneTransverse
import Gtz.Wave.AdjugateDowndateReadings
import Gtz.Design.SphereExistence
import Gtz.Design.FirstTouch
import Gtz.LinAlg.PsdKit

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

open Matrix

variable {m : ℕ}

/-! ## 1. Cross-product calculus

Three componentwise identities.  Each one closes by `ring` on each of the three
coordinates.  Mathlib's `cross_dot_cross` supplies the Binet-Cauchy pairing, so
this module does not restate it. -/

set_option linter.unusedSimpArgs false in
/-- **The oblique resolution.**  The pair `(a, b)` and its cross product hold
every vector: the squared cross norm times the vector is the normal reading
times the normal plus the two cleared Cramer numerators times the pair. -/
theorem crossProduct_pair_resolution (a b v : Fin 3 → ℝ) :
    (crossProduct a b ⬝ᵥ crossProduct a b) • v
      = (v ⬝ᵥ crossProduct a b) • crossProduct a b
        + ((b ⬝ᵥ b) * (a ⬝ᵥ v) - (a ⬝ᵥ b) * (b ⬝ᵥ v)) • a
        + ((a ⬝ᵥ a) * (b ⬝ᵥ v) - (a ⬝ᵥ b) * (a ⬝ᵥ v)) • b := by
  have hcomp : ∀ coord : Fin 3,
      (crossProduct a b ⬝ᵥ crossProduct a b) * v coord
        = (v ⬝ᵥ crossProduct a b) * crossProduct a b coord
          + ((b ⬝ᵥ b) * (a ⬝ᵥ v) - (a ⬝ᵥ b) * (b ⬝ᵥ v)) * a coord
          + ((a ⬝ᵥ a) * (b ⬝ᵥ v) - (a ⬝ᵥ b) * (a ⬝ᵥ v)) * b coord := by
    intro coord
    match coord with
    | 0 =>
      simp only [cross_apply, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
      ring
    | 1 =>
      simp only [cross_apply, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
      ring
    | 2 =>
      simp only [cross_apply, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
      ring
  funext coord
  exact hcomp coord

/-- A cross product of two scaled vectors is the product of the scales times the
cross product. -/
theorem crossProduct_smul_smul (r s : ℝ) (u v : Fin 3 → ℝ) :
    crossProduct (r • u) (s • v) = (r * s) • crossProduct u v := by
  rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul, mul_comm s r]

set_option linter.unusedSimpArgs false in
/-- The cross product of two combinations of one pair is the coordinate
determinant times the cross product of the pair. -/
theorem crossProduct_planeComb (a b : Fin 3 → ℝ) (s t s' t' : ℝ) :
    crossProduct (s • a + t • b) (s' • a + t' • b)
      = (s * t' - t * s') • crossProduct a b := by
  have hcomp : ∀ coord : Fin 3,
      crossProduct (s • a + t • b) (s' • a + t' • b) coord
        = (s * t' - t * s') * crossProduct a b coord := by
    intro coord
    match coord with
    | 0 =>
      simp only [cross_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
      ring
    | 1 =>
      simp only [cross_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
      ring
    | 2 =>
      simp only [cross_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
      ring
  funext coord
  exact hcomp coord

/-! ## 2. The pair adjugate: polar, chart matrix, and the universal identity

The quadratic is the landed `Gtz.pairAdjugateForm`.  This section adds its
polar, the `2 x 2` chart matrix in a basis of two atoms, and the identity that
reads the triple gap determinant through the adjugate. -/

/-- **The polar of the pair adjugate form.**  The diagonal of this polar is the
landed `Gtz.pairAdjugateForm`. -/
noncomputable def adjPolarForm (D : WeightedDesign m 3) (i j : Fin m)
    (u v : Fin 3 → ℝ) : ℝ :=
  heavyExcess D j * ((D.atom i ⬝ᵥ u) * (D.atom i ⬝ᵥ v))
    - atomPairing D i j
        * ((D.atom i ⬝ᵥ u) * (D.atom j ⬝ᵥ v) + (D.atom i ⬝ᵥ v) * (D.atom j ⬝ᵥ u))
    + heavyExcess D i * ((D.atom j ⬝ᵥ u) * (D.atom j ⬝ᵥ v))

/-- The polar at a repeated probe is the pair adjugate form. -/
theorem adjPolarForm_self (D : WeightedDesign m 3) (i j : Fin m) (v : Fin 3 → ℝ) :
    adjPolarForm D i j v v = pairAdjugateForm D i j v := by
  simp only [adjPolarForm, pairAdjugateForm]
  ring

/-- **The chart matrix of a pair adjugate.**  The `2 x 2` matrix of the adjugate
form of the pair `(i, j)`, read in the basis `(D.atom x, D.atom y)`.  The two
off-diagonal entries are one expression, so the matrix is symmetric by
construction. -/
noncomputable def adjForm (D : WeightedDesign m 3) (x y i j : Fin m) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of
    ![![adjPolarForm D i j (D.atom x) (D.atom x), adjPolarForm D i j (D.atom x) (D.atom y)],
      ![adjPolarForm D i j (D.atom x) (D.atom y), adjPolarForm D i j (D.atom y) (D.atom y)]]

/-- **The chart evaluation.**  The quadratic value of the chart matrix at a
coordinate vector is the pair adjugate form at the plane combination. -/
theorem adjForm_quad_eval (D : WeightedDesign m 3) (x y i j : Fin m) (α β : ℝ) :
    (![α, β] : Fin 2 → ℝ) ⬝ᵥ (adjForm D x y i j *ᵥ ![α, β])
      = pairAdjugateForm D i j (α • D.atom x + β • D.atom y) := by
  simp only [pairAdjugateForm, dotProduct_add, dotProduct_smul, smul_eq_mul]
  simp only [adjForm, adjPolarForm, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- The pair adjugate form is quadratic under a scale. -/
theorem pairAdjugateForm_smul (D : WeightedDesign m 3) (i j : Fin m) (r : ℝ)
    (v : Fin 3 → ℝ) :
    pairAdjugateForm D i j (r • v) = r ^ 2 * pairAdjugateForm D i j v := by
  simp only [pairAdjugateForm, dotProduct_smul, smul_eq_mul]
  ring

/-- The pair adjugate form does not read a direction that both atoms of the
pair annihilate. -/
theorem pairAdjugateForm_sub_orthogonal (D : WeightedDesign m 3) (i j : Fin m)
    (v n : Fin 3 → ℝ) (r : ℝ) (hi : D.atom i ⬝ᵥ n = 0) (hj : D.atom j ⬝ᵥ n = 0) :
    pairAdjugateForm D i j (v - r • n) = pairAdjugateForm D i j v := by
  simp only [pairAdjugateForm, dotProduct_sub, dotProduct_smul, smul_eq_mul, hi, hj,
    mul_zero, sub_zero]

/-- **THE UNIVERSAL A4 IDENTITY.**  The triple gap determinant is the pair
minor times the third leverage excess, minus the pair adjugate form at the
third atom.  Assembled from the landed `Gtz.discriminantTie_eq_tripleGapDet`,
`Gtz.discriminantTie_rotate`, the landed FirstTouch identity and
`Gtz.pairGapExcessOf_eq_pairGapMinor`. -/
theorem tripleGapDet_eq_pairGapMinor_mul_sub_pairAdjugateForm (D : WeightedDesign m 3)
    (i j w : Fin m) :
    tripleGapDet (D.atom i) (D.atom j) (D.atom w)
      = (leverageOf (D.atom w) - 1) * pairGapMinor (D.atom i) (D.atom j)
        - pairAdjugateForm D i j (D.atom w) := by
  rw [← discriminantTie_eq_tripleGapDet, discriminantTie_rotate,
    discriminantTie_eq_heavyExcess_mul_pairGapExcessOf_sub_pairAdjugateForm,
    pairGapExcessOf_eq_pairGapMinor]
  simp only [heavyExcess]

/-! ## 3. The captured plane and its normal -/

/-- **The plane normal is not zero.**  Primitivity makes the two base atoms
non-parallel, and a cross product of non-parallel atoms is not zero. -/
theorem captured_normal_ne_zero (D : WeightedDesign 6 3) (hprim : IsPrimitiveDesign D)
    {x y : Fin 6} (hxy : x ≠ y) :
    crossProduct (D.atom x) (D.atom y) ≠ 0 :=
  crossProduct_atom_ne_zero_of_not_hasParallelPair D
    ((isPrimitiveDesign_iff_not_hasParallelPair D).mp hprim) hxy

/-- **The third in-atom reads the normal to zero.**  The reading is the bracket
of the dependent triple, through `Gtz.cross_dot_erased_eq_bracket` and the
cyclic law. -/
theorem captured_normal_dot_z (D : WeightedDesign 6 3) {x y z : Fin 6}
    (hdep : tripleBracket (D.atom x) (D.atom y) (D.atom z) = 0) :
    D.atom z ⬝ᵥ crossProduct (D.atom x) (D.atom y) = 0 := by
  rw [cross_dot_erased_eq_bracket, tripleBracket_cyclic]
  exact hdep

/-! ## 4. A1: each mixed bracket is not zero -/

/-- **A1.**  Under the captured plane, every mixed triple — an in-pair and an
out-label — has a bracket that is not zero.  A second zero bracket on the
in-pair would give the landed Lemma A its two zero brackets. -/
theorem captured_mixed_bracket_ne_zero (D : WeightedDesign 6 3) (htie : IsTie D)
    (hprim : IsPrimitiveDesign D) {x y z : Fin 6}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hdep : tripleBracket (D.atom x) (D.atom y) (D.atom z) = 0) :
    ∀ i ∈ ({x, y, z} : Finset (Fin 6)), ∀ j ∈ ({x, y, z} : Finset (Fin 6)), i ≠ j →
      ∀ w ∉ ({x, y, z} : Finset (Fin 6)),
        tripleBracket (D.atom i) (D.atom j) (D.atom w) ≠ 0 := by
  have hyzx : tripleBracket (D.atom y) (D.atom z) (D.atom x) = 0 := by
    rw [← tripleBracket_cyclic]; exact hdep
  have hyxz : tripleBracket (D.atom y) (D.atom x) (D.atom z) = 0 := by
    rw [tripleBracket_swapLeft, hdep, neg_zero]
  have hxzy : tripleBracket (D.atom x) (D.atom z) (D.atom y) = 0 := by
    rw [tripleBracket_swapRight, hdep, neg_zero]
  have hzxy : tripleBracket (D.atom z) (D.atom x) (D.atom y) = 0 := by
    rw [tripleBracket_cyclic]; exact hdep
  have hzyx : tripleBracket (D.atom z) (D.atom y) (D.atom x) = 0 := by
    rw [tripleBracket_swapLeft, hyzx, neg_zero]
  intro i hi j hj hij w hw hbr
  have hxw : x ≠ w := fun h => hw (h ▸ Finset.mem_insert_self x {y, z})
  have hyw : y ≠ w := fun h =>
    hw (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self y {z}))
  have hzw : z ≠ w := fun h =>
    hw (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self z)))
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
  · exact hij rfl
  · exact false_of_two_vanishing_brackets_on_pair D hprim htie hij hxz hxw hyz hyw hzw
      hdep hbr
  · exact false_of_two_vanishing_brackets_on_pair D hprim htie hij hxy hxw hyz.symm hzw hyw
      hxzy hbr
  · exact false_of_two_vanishing_brackets_on_pair D hprim htie hij hyz hyw hxz hxw hzw
      hyxz hbr
  · exact hij rfl
  · exact false_of_two_vanishing_brackets_on_pair D hprim htie hij hxy.symm hyw hxz.symm hzw hxw
      hyzx hbr
  · exact false_of_two_vanishing_brackets_on_pair D hprim htie hij hyz.symm hzw hxy hxw hyw
      hzxy hbr
  · exact false_of_two_vanishing_brackets_on_pair D hprim htie hij hxz.symm hzw hxy.symm hyw hxw
      hzyx hbr
  · exact hij rfl

/-! ## 5. A2: the nine mixed gaps are exactly singular -/

/-- **A2.**  Every mixed triple dominates through the support law, and a
dominator at a tie has a gap determinant that is exactly zero. -/
theorem captured_mixed_gapDet_eq_zero (D : WeightedDesign 6 3) (htie : IsTie D)
    (hprim : IsPrimitiveDesign D)
    (hlaw : ∀ x y z : Fin 6, x ≠ y → x ≠ z → y ≠ z →
      tripleBracket (D.atom x) (D.atom y) (D.atom z) ≠ 0 →
        Dominates D ({x, y, z} : Finset (Fin 6)))
    {x y z : Fin 6} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hdep : tripleBracket (D.atom x) (D.atom y) (D.atom z) = 0) :
    ∀ i ∈ ({x, y, z} : Finset (Fin 6)), ∀ j ∈ ({x, y, z} : Finset (Fin 6)), i ≠ j →
      ∀ w ∉ ({x, y, z} : Finset (Fin 6)),
        (subsetSum D ({i, j, w} : Finset (Fin 6)) - 1).det = 0 := by
  intro i hi j hj hij w hw
  have hbr := captured_mixed_bracket_ne_zero D htie hprim hxy hxz hyz hdep i hi j hj hij w hw
  have hiw : i ≠ w := fun h => hw (h ▸ hi)
  have hjw : j ≠ w := fun h => hw (h ▸ hj)
  have hcard : ({i, j, w} : Finset (Fin 6)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hij, hiw]),
      Finset.card_insert_of_notMem (by simp [hjw]), Finset.card_singleton]
  exact gapDet_eq_zero_of_dominates_of_isTie D htie hcard (hlaw i j w hij hiw hjw hbr)

/-! ## 6. A4: the criticality identities -/

/-- **A4, denominator-free.**  At each in-pair and each out-label the pair
adjugate form of the out-atom equals the leverage excess times the pair minor,
with factor ONE.  This is the zero of A2 read through the universal identity. -/
theorem captured_criticality (D : WeightedDesign 6 3) (htie : IsTie D)
    (hprim : IsPrimitiveDesign D)
    (hlaw : ∀ x y z : Fin 6, x ≠ y → x ≠ z → y ≠ z →
      tripleBracket (D.atom x) (D.atom y) (D.atom z) ≠ 0 →
        Dominates D ({x, y, z} : Finset (Fin 6)))
    {x y z : Fin 6} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hdep : tripleBracket (D.atom x) (D.atom y) (D.atom z) = 0) :
    ∀ i ∈ ({x, y, z} : Finset (Fin 6)), ∀ j ∈ ({x, y, z} : Finset (Fin 6)), i ≠ j →
      ∀ w ∉ ({x, y, z} : Finset (Fin 6)),
        pairAdjugateForm D i j (D.atom w)
          = (leverageOf (D.atom w) - 1) * pairGapMinor (D.atom i) (D.atom j) := by
  intro i hi j hj hij w hw
  have hdet := captured_mixed_gapDet_eq_zero D htie hprim hlaw hxy hxz hyz hdep
    i hi j hj hij w hw
  have hiw : i ≠ w := fun h => hw (h ▸ hi)
  have hjw : j ≠ w := fun h => hw (h ▸ hj)
  rw [subsetSum_gapDet_eq_tripleGapDet D i j w hij hiw hjw,
    tripleGapDet_eq_pairGapMinor_mul_sub_pairAdjugateForm] at hdet
  linarith [hdet]

/-! ## 7. A3: every shadow is a vector that is not zero -/

/-- **A3 (Kill 1).**  A zero shadow makes the out-atom a multiple of the
normal, the two readings of the in-pair become zero, and the criticality identity
reads `(l_w - 1) * pairGapMinor = 0` against the all-heavy law and the strict
pair minor. -/
theorem captured_shadow_ne_zero (D : WeightedDesign 6 3) (htie : IsTie D)
    (hprim : IsPrimitiveDesign D)
    (hlaw : ∀ x y z : Fin 6, x ≠ y → x ≠ z → y ≠ z →
      tripleBracket (D.atom x) (D.atom y) (D.atom z) ≠ 0 →
        Dominates D ({x, y, z} : Finset (Fin 6)))
    (hminor : ∀ a b : Fin 6, a ≠ b → 0 < pairGapMinor (D.atom a) (D.atom b))
    {x y z : Fin 6} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hdep : tripleBracket (D.atom x) (D.atom y) (D.atom z) = 0) :
    ∀ w ∉ ({x, y, z} : Finset (Fin 6)),
      D.atom w - ((D.atom w ⬝ᵥ crossProduct (D.atom x) (D.atom y))
          / (crossProduct (D.atom x) (D.atom y) ⬝ᵥ crossProduct (D.atom x) (D.atom y)))
        • crossProduct (D.atom x) (D.atom y) ≠ 0 := by
  intro w hw hzero
  set c := crossProduct (D.atom x) (D.atom y) with hc
  have hcollapse : D.atom w = ((D.atom w ⬝ᵥ c) / (c ⬝ᵥ c)) • c := sub_eq_zero.mp hzero
  have hx0 : D.atom x ⬝ᵥ c = 0 := by rw [hc]; exact cross_dot_left _ _
  have hy0 : D.atom y ⬝ᵥ c = 0 := by rw [hc]; exact cross_dot_right _ _
  have hxr : D.atom x ⬝ᵥ D.atom w = 0 := by
    rw [hcollapse, dotProduct_smul, smul_eq_mul, hx0, mul_zero]
  have hyr : D.atom y ⬝ᵥ D.atom w = 0 := by
    rw [hcollapse, dotProduct_smul, smul_eq_mul, hy0, mul_zero]
  have hcrit := captured_criticality D htie hprim hlaw hxy hxz hyz hdep
    x (Finset.mem_insert_self x {y, z})
    y (Finset.mem_insert_of_mem (Finset.mem_insert_self y {z})) hxy w hw
  have hzeroForm : pairAdjugateForm D x y (D.atom w) = 0 := by
    simp only [pairAdjugateForm, hxr, hyr]
    ring
  rw [hzeroForm] at hcrit
  have hheavy := allHeavy_of_isPrimitiveDesign_of_isTie_sixThree D hprim htie w
  have hpgm := hminor x y hxy
  nlinarith [hcrit, hheavy, hpgm]

/-! ## 8. The shadow readings, the leverage split, and A4 at the shadow -/

/-- The pair adjugate form of an in-pair reads the shadow and the atom the same
way, because the two in-atoms annihilate the normal. -/
theorem captured_shadow_reading_eq (D : WeightedDesign 6 3) {x y z : Fin 6}
    (hdep : tripleBracket (D.atom x) (D.atom y) (D.atom z) = 0) :
    ∀ i ∈ ({x, y, z} : Finset (Fin 6)), ∀ j ∈ ({x, y, z} : Finset (Fin 6)), ∀ w : Fin 6,
      pairAdjugateForm D i j
          (D.atom w - ((D.atom w ⬝ᵥ crossProduct (D.atom x) (D.atom y))
              / (crossProduct (D.atom x) (D.atom y) ⬝ᵥ crossProduct (D.atom x) (D.atom y)))
            • crossProduct (D.atom x) (D.atom y))
        = pairAdjugateForm D i j (D.atom w) := by
  intro i hi j hj w
  have hread : ∀ l ∈ ({x, y, z} : Finset (Fin 6)),
      D.atom l ⬝ᵥ crossProduct (D.atom x) (D.atom y) = 0 := by
    intro l hl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl
    · exact cross_dot_left _ _
    · exact cross_dot_right _ _
    · exact captured_normal_dot_z D hdep
  exact pairAdjugateForm_sub_orthogonal D i j (D.atom w) _ _ (hread i hi) (hread j hj)

/-- **The leverage split of a shadow.**  The atom spends its leverage on the
shadow and on the squared reading against the normal. -/
theorem captured_shadow_leverage_split (D : WeightedDesign 6 3)
    (hprim : IsPrimitiveDesign D) {x y : Fin 6} (hxy : x ≠ y) (w : Fin 6) :
    leverageOf (D.atom w - ((D.atom w ⬝ᵥ crossProduct (D.atom x) (D.atom y))
          / (crossProduct (D.atom x) (D.atom y) ⬝ᵥ crossProduct (D.atom x) (D.atom y)))
        • crossProduct (D.atom x) (D.atom y))
      = leverageOf (D.atom w)
        - (D.atom w ⬝ᵥ crossProduct (D.atom x) (D.atom y)) ^ 2
          / (crossProduct (D.atom x) (D.atom y) ⬝ᵥ crossProduct (D.atom x) (D.atom y)) := by
  set c := crossProduct (D.atom x) (D.atom y) with hc
  have hγ : c ⬝ᵥ c ≠ 0 :=
    ne_of_gt (dotProduct_self_pos (by rw [hc]; exact captured_normal_ne_zero D hprim hxy))
  have hcw : c ⬝ᵥ D.atom w = D.atom w ⬝ᵥ c := dotProduct_comm _ _
  rw [leverageOf_eq_dotProduct, leverageOf_eq_dotProduct]
  simp only [dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    hcw]
  field_simp
  ring

/-- **A4 at the shadow.**  The pair adjugate form of an in-pair at the shadow
equals the pair minor times `l_sigma + nu ^ 2 / (c . c) - 1`.  This is the
criticality identity with the leverage split in place. -/
theorem captured_criticality_shadow (D : WeightedDesign 6 3) (htie : IsTie D)
    (hprim : IsPrimitiveDesign D)
    (hlaw : ∀ x y z : Fin 6, x ≠ y → x ≠ z → y ≠ z →
      tripleBracket (D.atom x) (D.atom y) (D.atom z) ≠ 0 →
        Dominates D ({x, y, z} : Finset (Fin 6)))
    {x y z : Fin 6} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hdep : tripleBracket (D.atom x) (D.atom y) (D.atom z) = 0) :
    ∀ i ∈ ({x, y, z} : Finset (Fin 6)), ∀ j ∈ ({x, y, z} : Finset (Fin 6)), i ≠ j →
      ∀ w ∉ ({x, y, z} : Finset (Fin 6)),
        pairAdjugateForm D i j
            (D.atom w - ((D.atom w ⬝ᵥ crossProduct (D.atom x) (D.atom y))
                / (crossProduct (D.atom x) (D.atom y) ⬝ᵥ crossProduct (D.atom x) (D.atom y)))
              • crossProduct (D.atom x) (D.atom y))
          = (leverageOf (D.atom w - ((D.atom w ⬝ᵥ crossProduct (D.atom x) (D.atom y))
                  / (crossProduct (D.atom x) (D.atom y)
                      ⬝ᵥ crossProduct (D.atom x) (D.atom y)))
                • crossProduct (D.atom x) (D.atom y))
              + (D.atom w ⬝ᵥ crossProduct (D.atom x) (D.atom y)) ^ 2
                / (crossProduct (D.atom x) (D.atom y) ⬝ᵥ crossProduct (D.atom x) (D.atom y))
              - 1)
            * pairGapMinor (D.atom i) (D.atom j) := by
  intro i hi j hj hij w hw
  rw [captured_shadow_reading_eq D hdep i hi j hj w,
    captured_criticality D htie hprim hlaw hxy hxz hyz hdep i hi j hj hij w hw,
    captured_shadow_leverage_split D hprim hxy w]
  ring

/-! ## 9. A5: every shadow is null for the two conic forms -/

/-- **The first conic form** `Q1`, as a chart matrix in the basis
`(D.atom x, D.atom y)`:

    `Q1 = pairGapMinor g_x g_z • adjForm x y - pairGapMinor g_x g_y • adjForm x z` . -/
noncomputable def capturedConicOne (D : WeightedDesign m 3) (x y z : Fin m) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  pairGapMinor (D.atom x) (D.atom z) • adjForm D x y x y
    - pairGapMinor (D.atom x) (D.atom y) • adjForm D x y x z

/-- **The second conic form** `Q2`, as a chart matrix in the basis
`(D.atom x, D.atom y)`:

    `Q2 = pairGapMinor g_y g_z • adjForm x y - pairGapMinor g_x g_y • adjForm y z` . -/
noncomputable def capturedConicTwo (D : WeightedDesign m 3) (x y z : Fin m) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  pairGapMinor (D.atom y) (D.atom z) • adjForm D x y x y
    - pairGapMinor (D.atom x) (D.atom y) • adjForm D x y y z

/-- The chart evaluation of the first conic form. -/
theorem capturedConicOne_quad_eval (D : WeightedDesign m 3) (x y z : Fin m) (α β : ℝ) :
    (![α, β] : Fin 2 → ℝ) ⬝ᵥ (capturedConicOne D x y z *ᵥ ![α, β])
      = pairGapMinor (D.atom x) (D.atom z)
          * pairAdjugateForm D x y (α • D.atom x + β • D.atom y)
        - pairGapMinor (D.atom x) (D.atom y)
          * pairAdjugateForm D x z (α • D.atom x + β • D.atom y) := by
  rw [← adjForm_quad_eval D x y x y α β, ← adjForm_quad_eval D x y x z α β]
  simp only [capturedConicOne, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul]

/-- The chart evaluation of the second conic form. -/
theorem capturedConicTwo_quad_eval (D : WeightedDesign m 3) (x y z : Fin m) (α β : ℝ) :
    (![α, β] : Fin 2 → ℝ) ⬝ᵥ (capturedConicTwo D x y z *ᵥ ![α, β])
      = pairGapMinor (D.atom y) (D.atom z)
          * pairAdjugateForm D x y (α • D.atom x + β • D.atom y)
        - pairGapMinor (D.atom x) (D.atom y)
          * pairAdjugateForm D y z (α • D.atom x + β • D.atom y) := by
  rw [← adjForm_quad_eval D x y x y α β, ← adjForm_quad_eval D x y y z α β]
  simp only [capturedConicTwo, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul]

/-- **A5, scalar form.**  The two conic combinations of pair adjugate forms
are zero at every shadow.  The two criticality identities share the factor
`l_w - 1`, and the cross multiplication cancels it. -/
theorem captured_shadow_on_conic_scalar (D : WeightedDesign 6 3) (htie : IsTie D)
    (hprim : IsPrimitiveDesign D)
    (hlaw : ∀ x y z : Fin 6, x ≠ y → x ≠ z → y ≠ z →
      tripleBracket (D.atom x) (D.atom y) (D.atom z) ≠ 0 →
        Dominates D ({x, y, z} : Finset (Fin 6)))
    {x y z : Fin 6} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hdep : tripleBracket (D.atom x) (D.atom y) (D.atom z) = 0) :
    ∀ w ∉ ({x, y, z} : Finset (Fin 6)),
      pairGapMinor (D.atom x) (D.atom z) * pairAdjugateForm D x y
            (D.atom w - ((D.atom w ⬝ᵥ crossProduct (D.atom x) (D.atom y))
                / (crossProduct (D.atom x) (D.atom y) ⬝ᵥ crossProduct (D.atom x) (D.atom y)))
              • crossProduct (D.atom x) (D.atom y))
          - pairGapMinor (D.atom x) (D.atom y) * pairAdjugateForm D x z
            (D.atom w - ((D.atom w ⬝ᵥ crossProduct (D.atom x) (D.atom y))
                / (crossProduct (D.atom x) (D.atom y) ⬝ᵥ crossProduct (D.atom x) (D.atom y)))
              • crossProduct (D.atom x) (D.atom y)) = 0
        ∧ pairGapMinor (D.atom y) (D.atom z) * pairAdjugateForm D x y
            (D.atom w - ((D.atom w ⬝ᵥ crossProduct (D.atom x) (D.atom y))
                / (crossProduct (D.atom x) (D.atom y) ⬝ᵥ crossProduct (D.atom x) (D.atom y)))
              • crossProduct (D.atom x) (D.atom y))
          - pairGapMinor (D.atom x) (D.atom y) * pairAdjugateForm D y z
            (D.atom w - ((D.atom w ⬝ᵥ crossProduct (D.atom x) (D.atom y))
                / (crossProduct (D.atom x) (D.atom y) ⬝ᵥ crossProduct (D.atom x) (D.atom y)))
              • crossProduct (D.atom x) (D.atom y)) = 0 := by
  intro w hw
  have hmx : x ∈ ({x, y, z} : Finset (Fin 6)) := Finset.mem_insert_self x {y, z}
  have hmy : y ∈ ({x, y, z} : Finset (Fin 6)) :=
    Finset.mem_insert_of_mem (Finset.mem_insert_self y {z})
  have hmz : z ∈ ({x, y, z} : Finset (Fin 6)) :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self z))
  have hxyF := captured_shadow_reading_eq D hdep x hmx y hmy w
  have hxzF := captured_shadow_reading_eq D hdep x hmx z hmz w
  have hyzF := captured_shadow_reading_eq D hdep y hmy z hmz w
  have hxyC := captured_criticality D htie hprim hlaw hxy hxz hyz hdep x hmx y hmy hxy w hw
  have hxzC := captured_criticality D htie hprim hlaw hxy hxz hyz hdep x hmx z hmz hxz w hw
  have hyzC := captured_criticality D htie hprim hlaw hxy hxz hyz hdep y hmy z hmz hyz w hw
  constructor
  · rw [hxyF, hxzF, hxyC, hxzC]; ring
  · rw [hxyF, hyzF, hxyC, hyzC]; ring

/-- **The chart coordinates of a shadow**, cleared by the denominator
`c . c`: the two Cramer numerators of the readings against the base pair. -/
noncomputable def capturedCoord (D : WeightedDesign m 3) (x y w : Fin m) : Fin 2 → ℝ :=
  ![(D.atom y ⬝ᵥ D.atom y) * (D.atom x ⬝ᵥ D.atom w)
      - (D.atom x ⬝ᵥ D.atom y) * (D.atom y ⬝ᵥ D.atom w),
    (D.atom x ⬝ᵥ D.atom x) * (D.atom y ⬝ᵥ D.atom w)
      - (D.atom x ⬝ᵥ D.atom y) * (D.atom x ⬝ᵥ D.atom w)]

/-- The first chart coordinate, written out. -/
theorem capturedCoord_zero (D : WeightedDesign m 3) (x y w : Fin m) :
    capturedCoord D x y w 0
      = (D.atom y ⬝ᵥ D.atom y) * (D.atom x ⬝ᵥ D.atom w)
        - (D.atom x ⬝ᵥ D.atom y) * (D.atom y ⬝ᵥ D.atom w) := rfl

/-- The second chart coordinate, written out. -/
theorem capturedCoord_one (D : WeightedDesign m 3) (x y w : Fin m) :
    capturedCoord D x y w 1
      = (D.atom x ⬝ᵥ D.atom x) * (D.atom y ⬝ᵥ D.atom w)
        - (D.atom x ⬝ᵥ D.atom y) * (D.atom x ⬝ᵥ D.atom w) := rfl

/-- **The shadow resolution.**  The squared cross norm times the shadow is the
chart combination of the base pair at the cleared Cramer coordinates. -/
theorem captured_shadow_resolution (D : WeightedDesign 6 3)
    (hprim : IsPrimitiveDesign D) {x y : Fin 6} (hxy : x ≠ y) (w : Fin 6) :
    (crossProduct (D.atom x) (D.atom y) ⬝ᵥ crossProduct (D.atom x) (D.atom y))
        • (D.atom w - ((D.atom w ⬝ᵥ crossProduct (D.atom x) (D.atom y))
            / (crossProduct (D.atom x) (D.atom y) ⬝ᵥ crossProduct (D.atom x) (D.atom y)))
          • crossProduct (D.atom x) (D.atom y))
      = capturedCoord D x y w 0 • D.atom x + capturedCoord D x y w 1 • D.atom y := by
  set c := crossProduct (D.atom x) (D.atom y) with hc
  set σ : Fin 3 → ℝ := D.atom w - ((D.atom w ⬝ᵥ c) / (c ⬝ᵥ c)) • c with hσ
  have hγ : c ⬝ᵥ c ≠ 0 :=
    ne_of_gt (dotProduct_self_pos (by rw [hc]; exact captured_normal_ne_zero D hprim hxy))
  have hx0 : D.atom x ⬝ᵥ c = 0 := by rw [hc]; exact cross_dot_left _ _
  have hy0 : D.atom y ⬝ᵥ c = 0 := by rw [hc]; exact cross_dot_right _ _
  have hσc : σ ⬝ᵥ c = 0 := by
    rw [hσ, sub_dotProduct, smul_dotProduct, smul_eq_mul]
    field_simp
    ring
  have hxσ : D.atom x ⬝ᵥ σ = D.atom x ⬝ᵥ D.atom w := by
    rw [hσ, dotProduct_sub, dotProduct_smul, smul_eq_mul, hx0, mul_zero, sub_zero]
  have hyσ : D.atom y ⬝ᵥ σ = D.atom y ⬝ᵥ D.atom w := by
    rw [hσ, dotProduct_sub, dotProduct_smul, smul_eq_mul, hy0, mul_zero, sub_zero]
  have hres := crossProduct_pair_resolution (D.atom x) (D.atom y) σ
  rw [← hc, hσc, hxσ, hyσ, zero_smul, zero_add] at hres
  rw [hres, capturedCoord_zero, capturedCoord_one]

/-- **A5 (matrix form).**  The cleared chart coordinates of every shadow are a
null vector of the two conic forms. -/
theorem captured_shadow_on_conic (D : WeightedDesign 6 3) (htie : IsTie D)
    (hprim : IsPrimitiveDesign D)
    (hlaw : ∀ x y z : Fin 6, x ≠ y → x ≠ z → y ≠ z →
      tripleBracket (D.atom x) (D.atom y) (D.atom z) ≠ 0 →
        Dominates D ({x, y, z} : Finset (Fin 6)))
    {x y z : Fin 6} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hdep : tripleBracket (D.atom x) (D.atom y) (D.atom z) = 0) :
    ∀ w ∉ ({x, y, z} : Finset (Fin 6)),
      capturedCoord D x y w ⬝ᵥ (capturedConicOne D x y z *ᵥ capturedCoord D x y w) = 0
        ∧ capturedCoord D x y w ⬝ᵥ (capturedConicTwo D x y z *ᵥ capturedCoord D x y w) = 0 := by
  intro w hw
  obtain ⟨h1, h2⟩ := captured_shadow_on_conic_scalar D htie hprim hlaw hxy hxz hyz hdep w hw
  have hvec : (![capturedCoord D x y w 0, capturedCoord D x y w 1] : Fin 2 → ℝ)
      = capturedCoord D x y w := by
    funext idx
    fin_cases idx <;> rfl
  have hres := captured_shadow_resolution D hprim hxy w
  have hsq : ∀ i j : Fin 6,
      pairAdjugateForm D i j
          (capturedCoord D x y w 0 • D.atom x + capturedCoord D x y w 1 • D.atom y)
        = (crossProduct (D.atom x) (D.atom y) ⬝ᵥ crossProduct (D.atom x) (D.atom y)) ^ 2
          * pairAdjugateForm D i j
            (D.atom w - ((D.atom w ⬝ᵥ crossProduct (D.atom x) (D.atom y))
                / (crossProduct (D.atom x) (D.atom y) ⬝ᵥ crossProduct (D.atom x) (D.atom y)))
              • crossProduct (D.atom x) (D.atom y)) := by
    intro i j
    rw [← hres, pairAdjugateForm_smul]
  constructor
  · rw [← hvec, capturedConicOne_quad_eval, hsq, hsq]
    linear_combination
      ((crossProduct (D.atom x) (D.atom y) ⬝ᵥ crossProduct (D.atom x) (D.atom y)) ^ 2) * h1
  · rw [← hvec, capturedConicTwo_quad_eval, hsq, hsq]
    linear_combination
      ((crossProduct (D.atom x) (D.atom y) ⬝ᵥ crossProduct (D.atom x) (D.atom y)) ^ 2) * h2

/-! ## 10. The two cross pairings of the captured plane are not zero -/

/-- **The `(x, z)` cross pairing is not zero.**  The normal and the cross
product of `(g_x, g_z)` both annihilate the independent pair `(g_x, g_z)`, so
the resolution makes the normal a multiple of that cross product. -/
theorem captured_pairing_xz_ne_zero (D : WeightedDesign 6 3)
    (hprim : IsPrimitiveDesign D) {x y z : Fin 6} (hxy : x ≠ y) (hxz : x ≠ z)
    (hdep : tripleBracket (D.atom x) (D.atom y) (D.atom z) = 0) :
    crossProduct (D.atom x) (D.atom y) ⬝ᵥ crossProduct (D.atom x) (D.atom z) ≠ 0 := by
  intro h0
  set c := crossProduct (D.atom x) (D.atom y) with hc
  have hcne : c ≠ 0 := by rw [hc]; exact captured_normal_ne_zero D hprim hxy
  have hnne : crossProduct (D.atom x) (D.atom z) ≠ 0 :=
    captured_normal_ne_zero D hprim hxz
  have hx0 : D.atom x ⬝ᵥ c = 0 := by rw [hc]; exact cross_dot_left _ _
  have hz0 : D.atom z ⬝ᵥ c = 0 := by rw [hc]; exact captured_normal_dot_z D hdep
  have hres := crossProduct_pair_resolution (D.atom x) (D.atom z) c
  simp only [hx0, hz0, mul_zero, sub_zero, zero_smul, add_zero, h0] at hres
  have hpos := dotProduct_self_pos hnne
  have hczero : c = 0 := by
    funext coord
    have hcomp := congrFun hres coord
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcomp ⊢
    rcases mul_eq_zero.mp hcomp with hbad | hgood
    · exact absurd hbad (ne_of_gt hpos)
    · exact hgood
  exact hcne hczero

/-- **The `(y, z)` cross pairing is not zero.**  The mirror statement. -/
theorem captured_pairing_yz_ne_zero (D : WeightedDesign 6 3)
    (hprim : IsPrimitiveDesign D) {x y z : Fin 6} (hxy : x ≠ y) (hyz : y ≠ z)
    (hdep : tripleBracket (D.atom x) (D.atom y) (D.atom z) = 0) :
    crossProduct (D.atom x) (D.atom y) ⬝ᵥ crossProduct (D.atom y) (D.atom z) ≠ 0 := by
  intro h0
  set c := crossProduct (D.atom x) (D.atom y) with hc
  have hcne : c ≠ 0 := by rw [hc]; exact captured_normal_ne_zero D hprim hxy
  have hnne : crossProduct (D.atom y) (D.atom z) ≠ 0 :=
    captured_normal_ne_zero D hprim hyz
  have hy0 : D.atom y ⬝ᵥ c = 0 := by rw [hc]; exact cross_dot_right _ _
  have hz0 : D.atom z ⬝ᵥ c = 0 := by rw [hc]; exact captured_normal_dot_z D hdep
  have hres := crossProduct_pair_resolution (D.atom y) (D.atom z) c
  simp only [hy0, hz0, mul_zero, sub_zero, zero_smul, add_zero, h0] at hres
  have hpos := dotProduct_self_pos hnne
  have hczero : c = 0 := by
    funext coord
    have hcomp := congrFun hres coord
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcomp ⊢
    rcases mul_eq_zero.mp hcomp with hbad | hgood
    · exact absurd hbad (ne_of_gt hpos)
    · exact hgood
  exact hcne hczero

/-! ## 11. A6: the two conic forms are not zero -/

/-- **A6 (Kill 2).**  The two conic forms are matrices that are not zero.  A
zero form gives one polynomial family over the chart.  Three chart evaluations
and the Cramer identities make one cross pairing of the captured plane
zero, against the two pairing lemmas. -/
theorem captured_conic_ne_zero (D : WeightedDesign 6 3) (htie : IsTie D)
    (hprim : IsPrimitiveDesign D)
    (hminor : ∀ a b : Fin 6, a ≠ b → 0 < pairGapMinor (D.atom a) (D.atom b))
    {x y z : Fin 6} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hdep : tripleBracket (D.atom x) (D.atom y) (D.atom z) = 0) :
    capturedConicOne D x y z ≠ 0 ∧ capturedConicTwo D x y z ≠ 0 := by
  have hxx : D.atom x ⬝ᵥ D.atom x = leverageOf (D.atom x) :=
    (leverageOf_eq_dotProduct _).symm
  have hyy : D.atom y ⬝ᵥ D.atom y = leverageOf (D.atom y) :=
    (leverageOf_eq_dotProduct _).symm
  have hyx : D.atom y ⬝ᵥ D.atom x = D.atom x ⬝ᵥ D.atom y := dotProduct_comm _ _
  have hzx : D.atom z ⬝ᵥ D.atom x = D.atom x ⬝ᵥ D.atom z := dotProduct_comm _ _
  have hzy : D.atom z ⬝ᵥ D.atom y = D.atom y ⬝ᵥ D.atom z := dotProduct_comm _ _
  have hheavy := allHeavy_of_isPrimitiveDesign_of_isTie_sixThree D hprim htie
  have hLx : leverageOf (D.atom x) - 1 ≠ 0 := ne_of_gt (by linarith [hheavy x])
  have hLy : leverageOf (D.atom y) - 1 ≠ 0 := ne_of_gt (by linarith [hheavy y])
  -- the two cross pairings, in scalar letters
  have hkapne : leverageOf (D.atom x) * (D.atom y ⬝ᵥ D.atom z)
      - (D.atom x ⬝ᵥ D.atom y) * (D.atom x ⬝ᵥ D.atom z) ≠ 0 := by
    intro h0
    apply captured_pairing_xz_ne_zero D hprim hxy hxz hdep
    rw [cross_dot_cross]
    linear_combination h0 + (D.atom y ⬝ᵥ D.atom z) * hxx - (D.atom x ⬝ᵥ D.atom z) * hyx
  have hlamne : (D.atom x ⬝ᵥ D.atom y) * (D.atom y ⬝ᵥ D.atom z)
      - leverageOf (D.atom y) * (D.atom x ⬝ᵥ D.atom z) ≠ 0 := by
    intro h0
    apply captured_pairing_yz_ne_zero D hprim hxy hyz hdep
    rw [cross_dot_cross]
    linear_combination h0 - (D.atom x ⬝ᵥ D.atom z) * hyy
  constructor
  · intro hQ1
    have hfam : ∀ α β : ℝ,
        pairGapMinor (D.atom x) (D.atom z)
            * pairAdjugateForm D x y (α • D.atom x + β • D.atom y)
          = pairGapMinor (D.atom x) (D.atom y)
            * pairAdjugateForm D x z (α • D.atom x + β • D.atom y) := by
      intro α β
      have h0 : (![α, β] : Fin 2 → ℝ) ⬝ᵥ (capturedConicOne D x y z *ᵥ ![α, β]) = 0 := by
        rw [hQ1, Matrix.zero_mulVec, dotProduct_zero]
      rw [capturedConicOne_quad_eval] at h0
      linarith
    have hE1 := hfam (-(D.atom x ⬝ᵥ D.atom y)) (leverageOf (D.atom x))
    have hE2 := hfam (leverageOf (D.atom y)) (-(D.atom x ⬝ᵥ D.atom y))
    have hE3 := hfam (leverageOf (D.atom y) - (D.atom x ⬝ᵥ D.atom y))
      (leverageOf (D.atom x) - (D.atom x ⬝ᵥ D.atom y))
    simp only [pairAdjugateForm, dotProduct_add, dotProduct_smul, smul_eq_mul, heavyExcess,
      atomPairing, hxx, hyy, hyx, hzx, hzy] at hE1 hE2 hE3
    have hA : (leverageOf (D.atom x) - 1)
        * (pairGapMinor (D.atom x) (D.atom z)
          * (leverageOf (D.atom x) * leverageOf (D.atom y) - (D.atom x ⬝ᵥ D.atom y) ^ 2) ^ 2)
        = (leverageOf (D.atom x) - 1)
          * (pairGapMinor (D.atom x) (D.atom y)
            * (leverageOf (D.atom x) * (D.atom y ⬝ᵥ D.atom z)
              - (D.atom x ⬝ᵥ D.atom y) * (D.atom x ⬝ᵥ D.atom z)) ^ 2) := by
      linear_combination hE1
    have hA' := mul_left_cancel₀ hLx hA
    have hB : pairGapMinor (D.atom x) (D.atom z)
        * ((D.atom x ⬝ᵥ D.atom y)
          * (leverageOf (D.atom x) * leverageOf (D.atom y) - (D.atom x ⬝ᵥ D.atom y) ^ 2) ^ 2)
        = pairGapMinor (D.atom x) (D.atom y)
          * ((leverageOf (D.atom x) * (D.atom y ⬝ᵥ D.atom z)
              - (D.atom x ⬝ᵥ D.atom y) * (D.atom x ⬝ᵥ D.atom z))
            * ((D.atom x ⬝ᵥ D.atom z)
                * (leverageOf (D.atom x) * leverageOf (D.atom y)
                  - (D.atom x ⬝ᵥ D.atom y) ^ 2)
              + (leverageOf (D.atom x) - 1)
                * ((D.atom x ⬝ᵥ D.atom y) * (D.atom y ⬝ᵥ D.atom z)
                  - leverageOf (D.atom y) * (D.atom x ⬝ᵥ D.atom z)))) := by
      linear_combination (-(1 : ℝ) / 2) * hE3 + ((1 : ℝ) / 2) * hE1 + ((1 : ℝ) / 2) * hE2
    have hkey : pairGapMinor (D.atom x) (D.atom y)
        * ((leverageOf (D.atom x) * (D.atom y ⬝ᵥ D.atom z)
            - (D.atom x ⬝ᵥ D.atom y) * (D.atom x ⬝ᵥ D.atom z))
          * ((D.atom x ⬝ᵥ D.atom y) * (D.atom y ⬝ᵥ D.atom z)
            - leverageOf (D.atom y) * (D.atom x ⬝ᵥ D.atom z))) = 0 := by
      linear_combination hB - (D.atom x ⬝ᵥ D.atom y) * hA'
    rcases mul_eq_zero.mp hkey with hm | hkl
    · exact absurd hm (ne_of_gt (hminor x y hxy))
    · rcases mul_eq_zero.mp hkl with hk | hl
      · exact hkapne hk
      · exact hlamne hl
  · intro hQ2
    have hfam : ∀ α β : ℝ,
        pairGapMinor (D.atom y) (D.atom z)
            * pairAdjugateForm D x y (α • D.atom x + β • D.atom y)
          = pairGapMinor (D.atom x) (D.atom y)
            * pairAdjugateForm D y z (α • D.atom x + β • D.atom y) := by
      intro α β
      have h0 : (![α, β] : Fin 2 → ℝ) ⬝ᵥ (capturedConicTwo D x y z *ᵥ ![α, β]) = 0 := by
        rw [hQ2, Matrix.zero_mulVec, dotProduct_zero]
      rw [capturedConicTwo_quad_eval] at h0
      linarith
    have hF1 := hfam (-(D.atom x ⬝ᵥ D.atom y)) (leverageOf (D.atom x))
    have hF2 := hfam (leverageOf (D.atom y)) (-(D.atom x ⬝ᵥ D.atom y))
    have hF3 := hfam (leverageOf (D.atom y) - (D.atom x ⬝ᵥ D.atom y))
      (leverageOf (D.atom x) - (D.atom x ⬝ᵥ D.atom y))
    simp only [pairAdjugateForm, dotProduct_add, dotProduct_smul, smul_eq_mul, heavyExcess,
      atomPairing, hxx, hyy, hyx, hzx, hzy] at hF1 hF2 hF3
    have hA : (leverageOf (D.atom y) - 1)
        * (pairGapMinor (D.atom y) (D.atom z)
          * (leverageOf (D.atom x) * leverageOf (D.atom y) - (D.atom x ⬝ᵥ D.atom y) ^ 2) ^ 2)
        = (leverageOf (D.atom y) - 1)
          * (pairGapMinor (D.atom x) (D.atom y)
            * ((D.atom x ⬝ᵥ D.atom y) * (D.atom y ⬝ᵥ D.atom z)
              - leverageOf (D.atom y) * (D.atom x ⬝ᵥ D.atom z)) ^ 2) := by
      linear_combination hF2
    have hA' := mul_left_cancel₀ hLy hA
    have hB : pairGapMinor (D.atom y) (D.atom z)
        * ((D.atom x ⬝ᵥ D.atom y)
          * (leverageOf (D.atom x) * leverageOf (D.atom y) - (D.atom x ⬝ᵥ D.atom y) ^ 2) ^ 2)
        = pairGapMinor (D.atom x) (D.atom y)
          * (((D.atom x ⬝ᵥ D.atom y) * (D.atom y ⬝ᵥ D.atom z)
              - leverageOf (D.atom y) * (D.atom x ⬝ᵥ D.atom z))
            * ((leverageOf (D.atom y) - 1)
                * (leverageOf (D.atom x) * (D.atom y ⬝ᵥ D.atom z)
                  - (D.atom x ⬝ᵥ D.atom y) * (D.atom x ⬝ᵥ D.atom z))
              - (D.atom y ⬝ᵥ D.atom z)
                * (leverageOf (D.atom x) * leverageOf (D.atom y)
                  - (D.atom x ⬝ᵥ D.atom y) ^ 2))) := by
      linear_combination (-(1 : ℝ) / 2) * hF3 + ((1 : ℝ) / 2) * hF1 + ((1 : ℝ) / 2) * hF2
    have hkey : pairGapMinor (D.atom x) (D.atom y)
        * (((D.atom x ⬝ᵥ D.atom y) * (D.atom y ⬝ᵥ D.atom z)
            - leverageOf (D.atom y) * (D.atom x ⬝ᵥ D.atom z))
          * (leverageOf (D.atom x) * (D.atom y ⬝ᵥ D.atom z)
            - (D.atom x ⬝ᵥ D.atom y) * (D.atom x ⬝ᵥ D.atom z))) = 0 := by
      linear_combination hB - (D.atom x ⬝ᵥ D.atom y) * hA'
    rcases mul_eq_zero.mp hkey with hm | hkl
    · exact absurd hm (ne_of_gt (hminor x y hxy))
    · rcases mul_eq_zero.mp hkl with hl | hk
      · exact hlamne hl
      · exact hkapne hk

/-! ## 12. The null-pair lemma and the shadow cross identity -/

/-- **The `2 x 2` null-pair lemma.**  A symmetric form with two null vectors is
equal, up to the mixed value, to the explicit product of the two null lines.
The coordinate determinant clears every denominator. -/
theorem quadNullPair_smul_eq {Q : Matrix (Fin 2) (Fin 2) ℝ} (hsymm : Q 0 1 = Q 1 0)
    {u v : Fin 2 → ℝ} (hu : u ⬝ᵥ (Q *ᵥ u) = 0) (hv : v ⬝ᵥ (Q *ᵥ v) = 0) :
    (u 0 * v 1 - u 1 * v 0) ^ 2 • Q
      = (u ⬝ᵥ (Q *ᵥ v)) • Matrix.of
          ![![-2 * (u 1 * v 1), u 0 * v 1 + u 1 * v 0],
            ![u 0 * v 1 + u 1 * v 0, -2 * (u 0 * v 0)]] := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two] at hu hv
  rw [← hsymm] at hu hv
  have hβ : u ⬝ᵥ (Q *ᵥ v)
      = u 0 * (Q 0 0 * v 0 + Q 0 1 * v 1) + u 1 * (Q 0 1 * v 0 + Q 1 1 * v 1) := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    rw [← hsymm]
  have h00 : (u 0 * v 1 - u 1 * v 0) ^ 2 * Q 0 0
      = (u ⬝ᵥ (Q *ᵥ v)) * (-2 * (u 1 * v 1)) := by
    linear_combination v 1 ^ 2 * hu + u 1 ^ 2 * hv + (2 * (u 1 * v 1)) * hβ
  have h01 : (u 0 * v 1 - u 1 * v 0) ^ 2 * Q 0 1
      = (u ⬝ᵥ (Q *ᵥ v)) * (u 0 * v 1 + u 1 * v 0) := by
    linear_combination (-(v 0 * v 1)) * hu + (-(u 0 * u 1)) * hv
      + (-(u 0 * v 1 + u 1 * v 0)) * hβ
  have h10 : (u 0 * v 1 - u 1 * v 0) ^ 2 * Q 1 0
      = (u ⬝ᵥ (Q *ᵥ v)) * (u 0 * v 1 + u 1 * v 0) := by
    rw [← hsymm]
    exact h01
  have h11 : (u 0 * v 1 - u 1 * v 0) ^ 2 * Q 1 1
      = (u ⬝ᵥ (Q *ᵥ v)) * (-2 * (u 0 * v 0)) := by
    linear_combination v 0 ^ 2 * hu + u 0 ^ 2 * hv + (2 * (u 0 * v 0)) * hβ
  ext i j
  fin_cases i <;> fin_cases j
  · exact h00
  · exact h01
  · exact h10
  · exact h11

/-- **The cross of two shadows.**  The fourth power of the cross norm scales
the shadow cross onto the normal, with the coordinate determinant of the two
cleared Cramer coordinate vectors as the factor. -/
theorem captured_shadow_cross_eq (D : WeightedDesign 6 3)
    (hprim : IsPrimitiveDesign D) {x y : Fin 6} (hxy : x ≠ y) (v w : Fin 6) :
    ((crossProduct (D.atom x) (D.atom y) ⬝ᵥ crossProduct (D.atom x) (D.atom y)) ^ 2)
        • crossProduct
          (D.atom v - ((D.atom v ⬝ᵥ crossProduct (D.atom x) (D.atom y))
              / (crossProduct (D.atom x) (D.atom y) ⬝ᵥ crossProduct (D.atom x) (D.atom y)))
            • crossProduct (D.atom x) (D.atom y))
          (D.atom w - ((D.atom w ⬝ᵥ crossProduct (D.atom x) (D.atom y))
              / (crossProduct (D.atom x) (D.atom y) ⬝ᵥ crossProduct (D.atom x) (D.atom y)))
            • crossProduct (D.atom x) (D.atom y))
      = (capturedCoord D x y v 0 * capturedCoord D x y w 1
          - capturedCoord D x y v 1 * capturedCoord D x y w 0)
        • crossProduct (D.atom x) (D.atom y) := by
  set c := crossProduct (D.atom x) (D.atom y) with hc
  set σv : Fin 3 → ℝ := D.atom v - ((D.atom v ⬝ᵥ c) / (c ⬝ᵥ c)) • c with hσv
  set σw : Fin 3 → ℝ := D.atom w - ((D.atom w ⬝ᵥ c) / (c ⬝ᵥ c)) • c with hσw
  have hres_v := captured_shadow_resolution D hprim hxy v
  have hres_w := captured_shadow_resolution D hprim hxy w
  rw [← hc, ← hσv] at hres_v
  rw [← hc, ← hσw] at hres_w
  have hstep : crossProduct ((c ⬝ᵥ c) • σv) ((c ⬝ᵥ c) • σw)
      = ((c ⬝ᵥ c) * (c ⬝ᵥ c)) • crossProduct σv σw := crossProduct_smul_smul _ _ _ _
  rw [hres_v, hres_w, crossProduct_planeComb, ← hc] at hstep
  have hpow : ((c ⬝ᵥ c) ^ 2) • crossProduct σv σw
      = ((c ⬝ᵥ c) * (c ⬝ᵥ c)) • crossProduct σv σw := by
    rw [sq]
  rw [hpow, ← hstep]

/-! ## 13. A7: the trichotomy -/

/-- If the scale is not zero and the scaled matrix is zero, the matrix is zero. -/
private theorem matrix_eq_zero_of_smul {r : ℝ} (hr : r ≠ 0)
    {Q : Matrix (Fin 2) (Fin 2) ℝ} (h : r • Q = 0) : Q = 0 := by
  ext i j
  have hcomp := congrFun (congrFun h i) j
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hcomp ⊢
  rcases mul_eq_zero.mp hcomp with hbad | hgood
  · exact absurd hbad hr
  · exact hgood

/-- A scale that is not zero cancels from a matrix equation. -/
private theorem matrix_smul_cancel {r : ℝ} (hr : r ≠ 0)
    {P Q : Matrix (Fin 2) (Fin 2) ℝ} (h : r • P = r • Q) : P = Q := by
  ext i j
  have hcomp := congrFun (congrFun h i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at hcomp
  exact mul_left_cancel₀ hr hcomp

/-- If the scale is not zero and the scaled vector is zero, the vector is zero. -/
private theorem vector_eq_zero_of_smul {r : ℝ} (hr : r ≠ 0)
    {u : Fin 3 → ℝ} (h : r • u = 0) : u = 0 := by
  funext coord
  have hcomp := congrFun h coord
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcomp ⊢
  rcases mul_eq_zero.mp hcomp with hbad | hgood
  · exact absurd hbad hr
  · exact hgood

/-- **A7 (the trichotomy).**  Either every two shadows are parallel, or the
second conic form is a multiple of the first at a ratio that is not zero.  Two
non-parallel shadows give two independent null vectors, the null-pair lemma
pins the two forms to one common frame, and A6 makes the two mixed values not
zero. -/
theorem captured_line_or_proportional (D : WeightedDesign 6 3) (htie : IsTie D)
    (hprim : IsPrimitiveDesign D)
    (hlaw : ∀ x y z : Fin 6, x ≠ y → x ≠ z → y ≠ z →
      tripleBracket (D.atom x) (D.atom y) (D.atom z) ≠ 0 →
        Dominates D ({x, y, z} : Finset (Fin 6)))
    (hminor : ∀ a b : Fin 6, a ≠ b → 0 < pairGapMinor (D.atom a) (D.atom b))
    {x y z : Fin 6} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hdep : tripleBracket (D.atom x) (D.atom y) (D.atom z) = 0) :
    (∀ v w : Fin 6, v ∉ ({x, y, z} : Finset (Fin 6)) → w ∉ ({x, y, z} : Finset (Fin 6)) →
        crossProduct
          (D.atom v - ((D.atom v ⬝ᵥ crossProduct (D.atom x) (D.atom y))
              / (crossProduct (D.atom x) (D.atom y) ⬝ᵥ crossProduct (D.atom x) (D.atom y)))
            • crossProduct (D.atom x) (D.atom y))
          (D.atom w - ((D.atom w ⬝ᵥ crossProduct (D.atom x) (D.atom y))
              / (crossProduct (D.atom x) (D.atom y) ⬝ᵥ crossProduct (D.atom x) (D.atom y)))
            • crossProduct (D.atom x) (D.atom y)) = 0)
      ∨ ∃ ρ : ℝ, ρ ≠ 0 ∧ capturedConicTwo D x y z = ρ • capturedConicOne D x y z := by
  by_cases hcol : ∀ v w : Fin 6, v ∉ ({x, y, z} : Finset (Fin 6)) →
      w ∉ ({x, y, z} : Finset (Fin 6)) →
      crossProduct
        (D.atom v - ((D.atom v ⬝ᵥ crossProduct (D.atom x) (D.atom y))
            / (crossProduct (D.atom x) (D.atom y) ⬝ᵥ crossProduct (D.atom x) (D.atom y)))
          • crossProduct (D.atom x) (D.atom y))
        (D.atom w - ((D.atom w ⬝ᵥ crossProduct (D.atom x) (D.atom y))
            / (crossProduct (D.atom x) (D.atom y) ⬝ᵥ crossProduct (D.atom x) (D.atom y)))
          • crossProduct (D.atom x) (D.atom y)) = 0
  · exact Or.inl hcol
  · right
    push Not at hcol
    obtain ⟨v₀, w₀, hv₀, hw₀, hcross⟩ := hcol
    have hγ2ne : (crossProduct (D.atom x) (D.atom y)
        ⬝ᵥ crossProduct (D.atom x) (D.atom y)) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (ne_of_gt (dotProduct_self_pos (captured_normal_ne_zero D hprim hxy)))
    set uc : Fin 2 → ℝ := capturedCoord D x y v₀ with huc
    set vc : Fin 2 → ℝ := capturedCoord D x y w₀ with hvc
    have hΔne : uc 0 * vc 1 - uc 1 * vc 0 ≠ 0 := by
      intro h0
      have hzero := captured_shadow_cross_eq D hprim hxy v₀ w₀
      rw [← huc, ← hvc, h0, zero_smul] at hzero
      exact hcross (vector_eq_zero_of_smul hγ2ne hzero)
    obtain ⟨hn1v, hn2v⟩ :=
      captured_shadow_on_conic D htie hprim hlaw hxy hxz hyz hdep v₀ hv₀
    obtain ⟨hn1w, hn2w⟩ :=
      captured_shadow_on_conic D htie hprim hlaw hxy hxz hyz hdep w₀ hw₀
    rw [← huc] at hn1v hn2v
    rw [← hvc] at hn1w hn2w
    have hsymm1 : capturedConicOne D x y z 0 1 = capturedConicOne D x y z 1 0 := rfl
    have hsymm2 : capturedConicTwo D x y z 0 1 = capturedConicTwo D x y z 1 0 := rfl
    have hkey1 := quadNullPair_smul_eq hsymm1 hn1v hn1w
    have hkey2 := quadNullPair_smul_eq hsymm2 hn2v hn2w
    obtain ⟨hQ1ne, hQ2ne⟩ :=
      captured_conic_ne_zero D htie hprim hminor hxy hxz hyz hdep
    have hΔ2ne : (uc 0 * vc 1 - uc 1 * vc 0) ^ 2 ≠ 0 := pow_ne_zero 2 hΔne
    have hβ1ne : uc ⬝ᵥ (capturedConicOne D x y z *ᵥ vc) ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at hkey1
      exact hQ1ne (matrix_eq_zero_of_smul hΔ2ne hkey1)
    have hβ2ne : uc ⬝ᵥ (capturedConicTwo D x y z *ᵥ vc) ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at hkey2
      exact hQ2ne (matrix_eq_zero_of_smul hΔ2ne hkey2)
    refine ⟨(uc ⬝ᵥ (capturedConicTwo D x y z *ᵥ vc))
        / (uc ⬝ᵥ (capturedConicOne D x y z *ᵥ vc)),
      div_ne_zero hβ2ne hβ1ne, ?_⟩
    have hcoeff_ne : uc ⬝ᵥ (capturedConicOne D x y z *ᵥ vc)
        * (uc 0 * vc 1 - uc 1 * vc 0) ^ 2 ≠ 0 := mul_ne_zero hβ1ne hΔ2ne
    have hprop : (uc ⬝ᵥ (capturedConicOne D x y z *ᵥ vc)
          * (uc 0 * vc 1 - uc 1 * vc 0) ^ 2) • capturedConicTwo D x y z
        = (uc ⬝ᵥ (capturedConicTwo D x y z *ᵥ vc)
          * (uc 0 * vc 1 - uc 1 * vc 0) ^ 2) • capturedConicOne D x y z := by
      calc (uc ⬝ᵥ (capturedConicOne D x y z *ᵥ vc)
            * (uc 0 * vc 1 - uc 1 * vc 0) ^ 2) • capturedConicTwo D x y z
          = (uc ⬝ᵥ (capturedConicOne D x y z *ᵥ vc))
              • (((uc 0 * vc 1 - uc 1 * vc 0) ^ 2) • capturedConicTwo D x y z) := by
            rw [smul_smul]
        _ = (uc ⬝ᵥ (capturedConicOne D x y z *ᵥ vc))
              • ((uc ⬝ᵥ (capturedConicTwo D x y z *ᵥ vc)) • Matrix.of
                ![![-2 * (uc 1 * vc 1), uc 0 * vc 1 + uc 1 * vc 0],
                  ![uc 0 * vc 1 + uc 1 * vc 0, -2 * (uc 0 * vc 0)]]) := by
            rw [hkey2]
        _ = (uc ⬝ᵥ (capturedConicTwo D x y z *ᵥ vc))
              • ((uc ⬝ᵥ (capturedConicOne D x y z *ᵥ vc)) • Matrix.of
                ![![-2 * (uc 1 * vc 1), uc 0 * vc 1 + uc 1 * vc 0],
                  ![uc 0 * vc 1 + uc 1 * vc 0, -2 * (uc 0 * vc 0)]]) := by
            rw [smul_smul, smul_smul, mul_comm]
        _ = (uc ⬝ᵥ (capturedConicTwo D x y z *ᵥ vc))
              • (((uc 0 * vc 1 - uc 1 * vc 0) ^ 2) • capturedConicOne D x y z) := by
            rw [hkey1]
        _ = (uc ⬝ᵥ (capturedConicTwo D x y z *ᵥ vc)
              * (uc 0 * vc 1 - uc 1 * vc 0) ^ 2) • capturedConicOne D x y z := by
            rw [smul_smul]
    refine matrix_smul_cancel hcoeff_ne ?_
    rw [hprop, smul_smul]
    congr 1
    have hcoeffEq := div_mul_cancel₀ (uc ⬝ᵥ (capturedConicTwo D x y z *ᵥ vc)) hβ1ne
    linear_combination (-((uc 0 * vc 1 - uc 1 * vc 0) ^ 2)) * hcoeffEq

end Gtz

