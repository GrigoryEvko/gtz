/-
# The minor criterion and the Z-lemma of the double plane (agent LA4, unwired)

This file gives kernel proofs of two lemmas of agent CL1 (report cl1, sections 3.1, 3.4,
3.6 and 8).  Three vectors `x, y, z` of `ℝ³` are tight when
`Gtz.IsTightGap (Gtz.lightTripleGap x y z)` holds: the sum of the three atoms minus the
identity is positive semidefinite and singular.

## The minor criterion

Each pair of the triple `a, b, c` is in a tight triple.  Then the diagonal entries and the
three `2 × 2` principal minors of the Gram gap of `a, b, c` are not negative.  So the sign
of one determinant gives the level of the triple:

* `Gtz.LinkConfig.isTightGap_iff_det_eq_zero_of_covered`: the triple is tight if and only
  if the determinant of its gap is zero.
* `Gtz.LinkConfig.posDef_iff_det_pos_of_covered`: the gap is positive definite if and only
  if the determinant is positive.
* `Gtz.LinkConfig.not_posSemidef_iff_det_neg_of_covered`: the gap is not positive
  semidefinite if and only if the determinant is negative.
* `Gtz.LinkConfig.level_trichotomy_of_covered`: one of the three levels occurs.

The proof uses the test of the principal minors for a `3 × 3` form
(`Gtz.LinkConfig.form3_nonneg`).  The hand proof of CL1 is field-blind.  The statements of
this file are for the real field.

## The double plane DP8 and the Z-lemma

DP8 is a set of six vectors `u, w, h, h', q, q'` with the eight tight triples `u w h`,
`u w h'`, `u w q`, `u w q'`, `u h q`, `u h q'`, `w h' q` and `w h' q'`.  Lemma P
(`Gtz.LinkConfig.exists_plane_of_tight`) at the center `u` and at the center `w` puts `q`
and `q'` in two planes.  So `q` is parallel to `q'`, or the two normals are parallel
(`Gtz.LinkConfig.dp8_cross_eq_zero_or_normals_parallel`).

* `Gtz.LinkConfig.exists_plane_of_tight_not_mem`: the strong form of Lemma P.  The center
  `l` has `|l| > 1`, and one vector completes the two pairs of `l`.  Then the normal `n` of
  Lemma P has `k ⬝ n > 0`.  A vector of the tight triple is not in its own plane.
* `Gtz.LinkConfig.cross_eq_zero_of_dp8_satelliteZ` (THE Z-LEMMA): DP8, the tight triple
  `Z = u h h'` and `|w| > 1` give `q × q' = 0`.  Then `q'` is a real multiple of `q`
  (`Gtz.LinkConfig.exists_smul_of_dp8_satelliteZ`).

The proof.  Lemma P at the center `u` gives a nonzero normal `n`, and `q`, `q'` and `h'`
are orthogonal to `n`.  The strong form at the center `w` gives a normal `n'`, with `q` and
`q'` orthogonal to `n'` and `h' ⬝ n' > 0`.  If `q × q' ≠ 0`, the two normals are multiples
of `q × q'`.  Then `h' ⬝ n = 0` gives `h' ⬝ n' = 0`, against `h' ⬝ n' > 0`.

## The crux forms

`Gtz.SixThreeCrux.false_of_dp8Z_mem_chartArgmaxFamily`: no crux has DP8 and `Z` in its
argmax family.  The nine triples are tight for the scaled atoms
(`Gtz.SixThreeCrux.isTightGap_cruxScaledAtom`), and each scaled atom has a square norm above
one (`Gtz.SixThreeCrux.one_lt_cruxScaledAtom_dot`).  The Z-lemma makes the scaled atoms
`q` and `q'` parallel, against `Gtz.SixThreeCrux.hasNoParallelPair`.
`Gtz.SixThreeCrux.false_of_dp8ZPrime_mem_chartArgmaxFamily` gives the same result for the
triple `Z' = w h h'`, by the symmetry `(u w)(h h')` of DP8.

## The field

The Z-lemma is real-only.  The real field enters through Lemma P: the triangle law and the
hub sign rule of the link form (`Gtz.LinkConfig.link_triangle`, `Gtz.LinkConfig.hub_sign`).
A numerical pass of CL1 (report cl1, section 2.10, not a kernel fact) finds complex points
of DP8 and `Z` with no parallel pair.

## Reused names

`Gtz.lightTripleGap`, `Gtz.IsTightGap`, `Gtz.cruxScaledAtom`, `Gtz.LightAtom.gap_swap`,
`Gtz.LightAtom.dot_self_pos`, `Gtz.LightAtom.triple_ne_zero_of_heavy`,
`Gtz.LinkConfig.gram_of_isTightGap`, `Gtz.LinkConfig.quad_sym3`, `Gtz.LinkConfig.det_sym3`,
`Gtz.LinkConfig.linkForm`, `Gtz.LinkConfig.linkExcess`, `Gtz.LinkConfig.linkForm_eq_dot`,
`Gtz.LinkConfig.linkForm_self_eq`, `Gtz.LinkConfig.linkForm_comm`,
`Gtz.LinkConfig.link_reading`, `Gtz.LinkConfig.link_triangle`, `Gtz.LinkConfig.hub_sign`,
`Gtz.LinkConfig.ne_zero_of_mul_neg`, `Gtz.LinkConfig.excess_pos_of_ne`,
`Gtz.LinkConfig.exists_plane_of_tight`, `Gtz.LinkConfig.eq_smul_of_sub_eq_zero`,
`Gtz.LinkConfig.hasParallelPair_of_scaled`, `Gtz.SpectralChain.eq_smul_cross_of_orthogonal`,
`Gtz.SpectralChain.sq_le_mul_of_forall_nonneg`, `Gtz.TightFour.isTightGap_of_eq`,
`Gtz.SixThreeCrux.isTightGap_cruxScaledAtom`, `Gtz.SixThreeCrux.one_lt_cruxScaledAtom_dot`,
`Gtz.transpose_mul_self_eq_sum_rows`, `Gtz.posSemidef_transpose_mul_sub_one_comm` and
`Gtz.det_transpose_mul_sub_one_comm` come from the tree.
-/
import Mathlib
import Gtz.Wave.TightFourSet

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

namespace LinkConfig

open LightAtom

/-! ## The test of the principal minors -/

/-- **The test of the principal minors for a `2 × 2` form.**  The diagonal entries `P` and
`S` are not negative, and `R² ≤ P S`.  Then the form `P u² + 2 R u w + S w²` is not
negative. -/
theorem form2_nonneg {P R S : ℝ} (hP : 0 ≤ P) (hS : 0 ≤ S) (hR : R ^ 2 ≤ P * S) (u w : ℝ) :
    0 ≤ P * u ^ 2 + 2 * R * u * w + S * w ^ 2 := by
  rcases hP.lt_or_eq with hP | hP
  · have key : P * (P * u ^ 2 + 2 * R * u * w + S * w ^ 2)
        = (P * u + R * w) ^ 2 + (P * S - R ^ 2) * w ^ 2 := by ring
    have hmul : 0 ≤ P * (P * u ^ 2 + 2 * R * u * w + S * w ^ 2) := by
      rw [key]
      exact add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (sq_nonneg w))
    exact nonneg_of_mul_nonneg_right hmul hP
  · rw [← hP, zero_mul] at hR
    have hR0 : R = 0 := pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm hR (sq_nonneg R))
    rw [hR0, ← hP]
    have hw := mul_nonneg hS (sq_nonneg w)
    linarith

/-- **The test of the principal minors for a `3 × 3` form.**  The symmetric matrix with the
rows `(A, B, C)`, `(B, D, E)` and `(C, E, F)` has diagonal entries that are not negative,
three `2 × 2` principal minors that are not negative, and a determinant that is not
negative.  Then its
quadratic form is not negative.  If `A > 0`, the identity
`A Q = (A t + B u + C w)² + Q₂ (u, w)` gives a `2 × 2` form `Q₂` with the determinant
`A det`.  If `A = 0`, the entries `B` and `C` are zero. -/
theorem form3_nonneg {A B C D E F : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D) (hF : 0 ≤ F)
    (hAD : B ^ 2 ≤ A * D) (hAF : C ^ 2 ≤ A * F) (hDF : E ^ 2 ≤ D * F)
    (hdet : 0 ≤ A * D * F - A * E ^ 2 - B ^ 2 * F + 2 * B * C * E - C ^ 2 * D) (t u w : ℝ) :
    0 ≤ A * t ^ 2 + D * u ^ 2 + F * w ^ 2 + 2 * t * u * B + 2 * t * w * C
      + 2 * u * w * E := by
  rcases hA.lt_or_eq with hA | hA
  · have hminor : (A * E - B * C) ^ 2 ≤ (A * D - B ^ 2) * (A * F - C ^ 2) := by
      nlinarith [mul_nonneg hA.le hdet]
    have h2 := form2_nonneg (by linarith) (by linarith) hminor u w
    have key : A * (A * t ^ 2 + D * u ^ 2 + F * w ^ 2 + 2 * t * u * B + 2 * t * w * C
        + 2 * u * w * E) = (A * t + B * u + C * w) ^ 2 + ((A * D - B ^ 2) * u ^ 2
          + 2 * (A * E - B * C) * u * w + (A * F - C ^ 2) * w ^ 2) := by ring
    have hmul : 0 ≤ A * (A * t ^ 2 + D * u ^ 2 + F * w ^ 2 + 2 * t * u * B + 2 * t * w * C
        + 2 * u * w * E) := by
      rw [key]
      exact add_nonneg (sq_nonneg _) h2
    exact nonneg_of_mul_nonneg_right hmul hA
  · rw [← hA, zero_mul] at hAD hAF
    have hB : B = 0 := pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm hAD (sq_nonneg B))
    have hC : C = 0 := pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm hAF (sq_nonneg C))
    have h2 := form2_nonneg hD hF hDF u w
    rw [hB, hC, ← hA]
    linarith

/-! ## The Gram gap of three vectors -/

/-- **The rows of three vectors.**  For the matrix `R` with the rows `a, b, c`, the matrix
`Rᵀ R - 1` is the triple gap, and `R Rᵀ - 1` is the Gram matrix of the three vectors minus
the identity. -/
theorem exists_rows_gram (a b c : Fin 3 → ℝ) :
    ∃ rows : Matrix (Fin 3) (Fin 3) ℝ, rowsᵀ * rows - 1 = lightTripleGap a b c ∧
      rows * rowsᵀ - 1 = !![a ⬝ᵥ a - 1, a ⬝ᵥ b, a ⬝ᵥ c; a ⬝ᵥ b, b ⬝ᵥ b - 1, b ⬝ᵥ c;
        a ⬝ᵥ c, b ⬝ᵥ c, c ⬝ᵥ c - 1] := by
  refine ⟨Matrix.of ![a, b, c], ?_, ?_⟩
  · rw [transpose_mul_self_eq_sum_rows, Fin.sum_univ_three, lightTripleGap]
    rfl
  · ext i j
    rw [Matrix.sub_apply, Matrix.mul_apply']
    fin_cases i <;> fin_cases j <;> simp <;>
      first
        | rfl
        | exact dotProduct_comm b a
        | exact dotProduct_comm c a
        | exact dotProduct_comm c b

/-- **The determinant of a triple gap is the determinant of the Gram gap.**  The square
transpose flip `det (Rᵀ R - 1) = det (R Rᵀ - 1)` gives the determinant of the Gram matrix of
`a, b, c` minus the identity. -/
theorem det_lightTripleGap_eq (a b c : Fin 3 → ℝ) :
    (lightTripleGap a b c).det = (a ⬝ᵥ a - 1) * (b ⬝ᵥ b - 1) * (c ⬝ᵥ c - 1)
      - (a ⬝ᵥ a - 1) * (b ⬝ᵥ c) ^ 2 - (a ⬝ᵥ b) ^ 2 * (c ⬝ᵥ c - 1)
      + 2 * (a ⬝ᵥ b) * (a ⬝ᵥ c) * (b ⬝ᵥ c) - (a ⬝ᵥ c) ^ 2 * (b ⬝ᵥ b - 1) := by
  obtain ⟨rows, hsum, hentry⟩ := exists_rows_gram a b c
  rw [← hsum, det_transpose_mul_sub_one_comm, hentry, det_sym3]

/-- **A nonnegative Gram form gives a positive semidefinite triple gap.**  The quadratic form
of the Gram matrix of `a, b, c` minus the identity is not negative.  Then the triple gap of
`a, b, c` is positive semidefinite, by the square transpose flip. -/
theorem posSemidef_lightTripleGap_of_form {a b c : Fin 3 → ℝ}
    (hform : ∀ t u w : ℝ, 0 ≤ (a ⬝ᵥ a - 1) * t ^ 2 + (b ⬝ᵥ b - 1) * u ^ 2
      + (c ⬝ᵥ c - 1) * w ^ 2 + 2 * t * u * (a ⬝ᵥ b) + 2 * t * w * (a ⬝ᵥ c)
      + 2 * u * w * (b ⬝ᵥ c)) :
    (lightTripleGap a b c).PosSemidef := by
  obtain ⟨rows, hsum, hentry⟩ := exists_rows_gram a b c
  have hpsd : (rows * rowsᵀ - 1).PosSemidef := by
    rw [hentry]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
    · ext i j
      fin_cases i <;> fin_cases j <;> simp
    · have hv : v = ![v 0, v 1, v 2] := by
        funext i
        fin_cases i <;> rfl
      rw [star_trivial, hv, quad_sym3]
      linarith [hform (v 0) (v 1) (v 2)]
  rw [← hsum]
  exact (posSemidef_transpose_mul_sub_one_comm rows).mpr hpsd

/-! ## The minor criterion -/

/-- **THE MINOR CRITERION, THE POSITIVE SEMIDEFINITE PART (CL1, section 3.1).**  Each pair
of the triple `a, b, c` is in a tight triple: `a, b, p` and `a, c, q` and `b, c, r` are
tight.  The determinant of the gap of `a, b, c` is not negative.  Then this gap is positive
semidefinite.

The proof.  The Gram forms of the three tight triples give the diagonal entries
`|a|² - 1, |b|² - 1, |c|² - 1 ≥ 0` and the three `2 × 2` principal minors
(`Gtz.SpectralChain.sq_le_mul_of_forall_nonneg`).  The test of the principal minors
(`Gtz.LinkConfig.form3_nonneg`) makes the Gram form of `a, b, c` nonnegative.  The proof
needs no heavy vector. -/
theorem posSemidef_of_covered {a b c p q r : Fin 3 → ℝ}
    (hab : IsTightGap (lightTripleGap a b p)) (hac : IsTightGap (lightTripleGap a c q))
    (hbc : IsTightGap (lightTripleGap b c r)) (hdet : 0 ≤ (lightTripleGap a b c).det) :
    (lightTripleGap a b c).PosSemidef := by
  have gab := (gram_of_isTightGap hab).1
  have gac := (gram_of_isTightGap hac).1
  have gbc := (gram_of_isTightGap hbc).1
  have hA : 0 ≤ a ⬝ᵥ a - 1 := by
    have k := gab 1 0 0
    linarith
  have hD : 0 ≤ b ⬝ᵥ b - 1 := by
    have k := gab 0 1 0
    linarith
  have hF : 0 ≤ c ⬝ᵥ c - 1 := by
    have k := gac 0 1 0
    linarith
  have hAD : (a ⬝ᵥ b) ^ 2 ≤ (a ⬝ᵥ a - 1) * (b ⬝ᵥ b - 1) :=
    SpectralChain.sq_le_mul_of_forall_nonneg (A := a ⬝ᵥ a - 1) (B := a ⬝ᵥ b)
      (C := b ⬝ᵥ b - 1) fun s t => by
        have k := gab s t 0
        linarith
  have hAF : (a ⬝ᵥ c) ^ 2 ≤ (a ⬝ᵥ a - 1) * (c ⬝ᵥ c - 1) :=
    SpectralChain.sq_le_mul_of_forall_nonneg (A := a ⬝ᵥ a - 1) (B := a ⬝ᵥ c)
      (C := c ⬝ᵥ c - 1) fun s t => by
        have k := gac s t 0
        linarith
  have hDF : (b ⬝ᵥ c) ^ 2 ≤ (b ⬝ᵥ b - 1) * (c ⬝ᵥ c - 1) :=
    SpectralChain.sq_le_mul_of_forall_nonneg (A := b ⬝ᵥ b - 1) (B := b ⬝ᵥ c)
      (C := c ⬝ᵥ c - 1) fun s t => by
        have k := gbc s t 0
        linarith
  rw [det_lightTripleGap_eq] at hdet
  exact posSemidef_lightTripleGap_of_form fun t u w =>
    form3_nonneg hA hD hF hAD hAF hDF hdet t u w

/-- **THE MINOR CRITERION, THE TIGHT LEVEL.**  Each pair of the triple `a, b, c` is in a
tight triple, and the determinant of the gap of `a, b, c` is zero.  Then `a, b, c` is
tight. -/
theorem isTightGap_of_covered {a b c p q r : Fin 3 → ℝ}
    (hab : IsTightGap (lightTripleGap a b p)) (hac : IsTightGap (lightTripleGap a c q))
    (hbc : IsTightGap (lightTripleGap b c r)) (hdet : (lightTripleGap a b c).det = 0) :
    IsTightGap (lightTripleGap a b c) :=
  ⟨posSemidef_of_covered hab hac hbc hdet.ge, hdet⟩

/-- **THE MINOR CRITERION, THE LEVEL ABOVE.**  Each pair of the triple `a, b, c` is in a
tight triple, and the determinant of the gap of `a, b, c` is positive.  Then the gap is
positive definite. -/
theorem posDef_of_covered {a b c p q r : Fin 3 → ℝ}
    (hab : IsTightGap (lightTripleGap a b p)) (hac : IsTightGap (lightTripleGap a c q))
    (hbc : IsTightGap (lightTripleGap b c r)) (hdet : 0 < (lightTripleGap a b c).det) :
    (lightTripleGap a b c).PosDef :=
  (posSemidef_of_covered hab hac hbc hdet.le).posDef_iff_det_ne_zero.mpr hdet.ne'

/-- **THE LEVEL BELOW.**  A gap with a negative determinant is not positive semidefinite.
This part needs no tight triple. -/
theorem not_posSemidef_of_det_neg {a b c : Fin 3 → ℝ} (hdet : (lightTripleGap a b c).det < 0) :
    ¬ (lightTripleGap a b c).PosSemidef :=
  fun hpsd => absurd hpsd.det_nonneg (not_le.mpr hdet)

/-- **THE MINOR CRITERION AS AN EQUIVALENCE, THE POSITIVE SEMIDEFINITE PART.**  Each pair of
the triple `a, b, c` is in a tight triple.  Then the gap of `a, b, c` is positive
semidefinite if and only if its determinant is not negative. -/
theorem posSemidef_iff_det_nonneg_of_covered {a b c p q r : Fin 3 → ℝ}
    (hab : IsTightGap (lightTripleGap a b p)) (hac : IsTightGap (lightTripleGap a c q))
    (hbc : IsTightGap (lightTripleGap b c r)) :
    (lightTripleGap a b c).PosSemidef ↔ 0 ≤ (lightTripleGap a b c).det :=
  ⟨fun hpsd => hpsd.det_nonneg, posSemidef_of_covered hab hac hbc⟩

/-- **THE MINOR CRITERION AS AN EQUIVALENCE, THE TIGHT LEVEL.**  Each pair of the triple
`a, b, c` is in a tight triple.  Then `a, b, c` is tight if and only if the determinant of
its gap is zero. -/
theorem isTightGap_iff_det_eq_zero_of_covered {a b c p q r : Fin 3 → ℝ}
    (hab : IsTightGap (lightTripleGap a b p)) (hac : IsTightGap (lightTripleGap a c q))
    (hbc : IsTightGap (lightTripleGap b c r)) :
    IsTightGap (lightTripleGap a b c) ↔ (lightTripleGap a b c).det = 0 :=
  ⟨fun htight => htight.2, isTightGap_of_covered hab hac hbc⟩

/-- **THE MINOR CRITERION AS AN EQUIVALENCE, THE LEVEL ABOVE.**  Each pair of the triple
`a, b, c` is in a tight triple.  Then the gap of `a, b, c` is positive definite if and only
if its determinant is positive. -/
theorem posDef_iff_det_pos_of_covered {a b c p q r : Fin 3 → ℝ}
    (hab : IsTightGap (lightTripleGap a b p)) (hac : IsTightGap (lightTripleGap a c q))
    (hbc : IsTightGap (lightTripleGap b c r)) :
    (lightTripleGap a b c).PosDef ↔ 0 < (lightTripleGap a b c).det :=
  ⟨fun hpd => hpd.det_pos, posDef_of_covered hab hac hbc⟩

/-- **THE MINOR CRITERION AS AN EQUIVALENCE, THE LEVEL BELOW.**  Each pair of the triple
`a, b, c` is in a tight triple.  Then the gap of `a, b, c` is not positive semidefinite if
and only if its determinant is negative. -/
theorem not_posSemidef_iff_det_neg_of_covered {a b c p q r : Fin 3 → ℝ}
    (hab : IsTightGap (lightTripleGap a b p)) (hac : IsTightGap (lightTripleGap a c q))
    (hbc : IsTightGap (lightTripleGap b c r)) :
    ¬ (lightTripleGap a b c).PosSemidef ↔ (lightTripleGap a b c).det < 0 := by
  rw [posSemidef_iff_det_nonneg_of_covered hab hac hbc, not_le]

/-- **THE THREE LEVELS (CL1, section 3.1).**  Each pair of the triple `a, b, c` is in a tight
triple.  Then `a, b, c` is tight, or its gap is positive definite, or its gap is not
positive semidefinite.  The sign of the determinant selects the level: zero, positive or
negative. -/
theorem level_trichotomy_of_covered {a b c p q r : Fin 3 → ℝ}
    (hab : IsTightGap (lightTripleGap a b p)) (hac : IsTightGap (lightTripleGap a c q))
    (hbc : IsTightGap (lightTripleGap b c r)) :
    ((lightTripleGap a b c).det = 0 ∧ IsTightGap (lightTripleGap a b c)) ∨
      (0 < (lightTripleGap a b c).det ∧ (lightTripleGap a b c).PosDef) ∨
      ((lightTripleGap a b c).det < 0 ∧ ¬ (lightTripleGap a b c).PosSemidef) := by
  rcases lt_trichotomy (lightTripleGap a b c).det 0 with hneg | hzero | hpos
  · exact Or.inr (Or.inr ⟨hneg, not_posSemidef_of_det_neg hneg⟩)
  · exact Or.inl ⟨hzero, isTightGap_of_covered hab hac hbc hzero⟩
  · exact Or.inr (Or.inl ⟨hpos, posDef_of_covered hab hac hbc hpos⟩)

/-! ## The strong form of Lemma P -/

/-- **LEMMA P, THE STRONG FORM (CL1, section 3.6).**  The center `l` has `|l| > 1`, the
triple `l, j, k` is tight, and the vector `q₀` makes the two triples `l, j, q₀` and
`l, k, q₀` tight.  Then a vector `n` has `k ⬝ n > 0`, and `n` is orthogonal to each vector
`q` that makes the two triples `l, j, q` and `l, k, q` tight.  So the vector `k` is not in
the plane of Lemma P.

The proof.  The triangle law at `q₀` makes the link form `β_jk` of `j, k` nonzero, and the
link excess `α_j` positive.  The normal of `Gtz.LinkConfig.exists_plane_of_tight` is
`n = (|l|² - 1) d - (l ⬝ d) l` with `d = α_j k + β_jk j`.  The link form gives
`k ⬝ n = α_j (α_k + |l|² - 1) + β_jk² = α_j (2 α_k + |l|² - 1) > 0`.  The hub sign rule at `j`
makes each completion `q` orthogonal to `n`.  Real-only. -/
theorem exists_plane_of_tight_not_mem {j k l : Fin 3 → ℝ} (hl : 1 < l ⬝ᵥ l)
    (hH : IsTightGap (lightTripleGap l j k)) {q₀ : Fin 3 → ℝ}
    (hq₀ : IsTightGap (lightTripleGap l j q₀)) (hq₀' : IsTightGap (lightTripleGap l k q₀)) :
    ∃ n : Fin 3 → ℝ, 0 < k ⬝ᵥ n ∧ ∀ q : Fin 3 → ℝ, IsTightGap (lightTripleGap l j q) →
      IsTightGap (lightTripleGap l k q) → q ⬝ᵥ n = 0 := by
  have hσ : 0 < l ⬝ᵥ l - 1 := sub_pos.mpr hl
  obtain ⟨haj, hak, rjk⟩ := link_reading hl hH
  obtain ⟨njk, -, -⟩ := ne_zero_of_mul_neg (link_triangle hl hH hq₀ hq₀')
  obtain ⟨pj, -⟩ := excess_pos_of_ne haj hak rjk njk
  obtain ⟨d, hd⟩ : ∃ d : Fin 3 → ℝ, d = linkExcess l j • k + linkForm l j k • j := ⟨_, rfl⟩
  refine ⟨(l ⬝ᵥ l - 1) • d - (l ⬝ᵥ d) • l, ?_, fun q hjq hkq => ?_⟩
  · -- the reading of `k` is `α_j (2 α_k + |l|² - 1)`
    rw [← linkForm_eq_dot]
    have hexp : linkForm l k d = linkExcess l j * linkForm l k k
        + linkForm l j k * linkForm l k j := by
      rw [hd]
      simp only [linkForm, dotProduct_add, dotProduct_smul, smul_eq_mul]
      ring
    rw [hexp, linkForm_self_eq, linkForm_comm l k j]
    nlinarith [mul_pos pj hσ, mul_nonneg pj.le hak]
  · -- each completion is orthogonal to the normal
    obtain ⟨-, -, rjq⟩ := link_reading hl hjq
    obtain ⟨-, -, rkq⟩ := link_reading hl hkq
    have sgn := hub_sign pj rjk rjq rkq (link_triangle hl hH hjq hkq)
    have hexp : linkForm l q d = linkExcess l j * linkForm l k q
        + linkForm l j k * linkForm l j q := by
      rw [hd]
      simp only [linkForm, dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_comm q k,
        dotProduct_comm q j]
      ring
    rw [← linkForm_eq_dot, hexp]
    linear_combination sgn

/-! ## Two normals of one plane -/

/-- **TWO NORMALS OF ONE PLANE.**  The vectors `q` and `q'` are not parallel, and they are
orthogonal to the nonzero vector `n` and to the vector `n'`.  Then each vector `x` that is
orthogonal to `n` is orthogonal to `n'`.  The two normals are multiples of `q × q'`
(`Gtz.SpectralChain.eq_smul_cross_of_orthogonal`). -/
theorem dot_eq_zero_of_two_normals {q q' x n n' : Fin 3 → ℝ} (hc : q ⨯₃ q' ≠ 0)
    (hn : n ≠ 0) (hqn : q ⬝ᵥ n = 0) (hq'n : q' ⬝ᵥ n = 0) (hxn : x ⬝ᵥ n = 0)
    (hqn' : q ⬝ᵥ n' = 0) (hq'n' : q' ⬝ᵥ n' = 0) : x ⬝ᵥ n' = 0 := by
  have e := SpectralChain.eq_smul_cross_of_orthogonal hc ((dotProduct_comm n q).trans hqn)
    ((dotProduct_comm n q').trans hq'n)
  have e' := SpectralChain.eq_smul_cross_of_orthogonal hc ((dotProduct_comm n' q).trans hqn')
    ((dotProduct_comm n' q').trans hq'n')
  have hr : (n ⬝ᵥ (q ⨯₃ q')) / ((q ⨯₃ q') ⬝ᵥ (q ⨯₃ q')) ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at e
    exact hn e
  have hxc : x ⬝ᵥ (q ⨯₃ q') = 0 := by
    rw [e, dotProduct_smul, smul_eq_mul] at hxn
    exact (mul_eq_zero.mp hxn).resolve_left hr
  rw [e', dotProduct_smul, hxc, smul_zero]

/-- Two multiples of one vector have a zero cross product. -/
theorem smul_cross_smul_self (r r' : ℝ) (c : Fin 3 → ℝ) : (r • c) ⨯₃ (r' • c) = 0 := by
  simp [cross_self]

/-- **A zero cross product gives a multiple.**  If `q × q' = 0`, then
`|q|² q' = (q ⬝ q') q`.  This is the identity `q × (q × q') = (q ⬝ q') q - |q|² q'`. -/
theorem smul_eq_of_cross_eq_zero {q q' : Fin 3 → ℝ} (h : q ⨯₃ q' = 0) :
    (q ⬝ᵥ q) • q' = (q ⬝ᵥ q') • q := by
  have key : (q ⬝ᵥ q) • q' = (q ⬝ᵥ q') • q - q ⨯₃ (q ⨯₃ q') := by
    funext i
    fin_cases i <;> simp [cross_apply, dotProduct, Fin.sum_univ_three] <;> ring
  rw [key, h]
  simp

/-! ## The double plane DP8 -/

/-- **THE DP8 DICHOTOMY (CL1, section 3.4).**  The six vectors `u, w, h, h', q, q'` make the
eight triples `u w h`, `u w h'`, `u w q`, `u w q'`, `u h q`, `u h q'`, `w h' q` and `w h' q'`
tight.  Lemma P (`Gtz.LinkConfig.exists_plane_of_tight`) at the center `u` and at the center
`w` gives two nonzero normals `n` and `n'`.  Each vector that completes the two pairs `u w`
and `u h` is orthogonal to `n`, and each vector that completes the two pairs `w u` and `w h'`
is orthogonal to `n'`.  Then `q × q' = 0` or `n × n' = 0`: the vectors `q, q'` are parallel,
or the two planes are the same plane `span (q, q')`.  The second branch is not empty (CL1,
section 2.6, a numerical fact).  Real-only. -/
theorem dp8_cross_eq_zero_or_normals_parallel {u w h h' q q' : Fin 3 → ℝ}
    (hH : IsTightGap (lightTripleGap u w h)) (hH' : IsTightGap (lightTripleGap w u h'))
    (h₁ : IsTightGap (lightTripleGap u w q)) (h₂ : IsTightGap (lightTripleGap u h q))
    (h₃ : IsTightGap (lightTripleGap w h' q)) (h₁' : IsTightGap (lightTripleGap u w q'))
    (h₂' : IsTightGap (lightTripleGap u h q')) (h₃' : IsTightGap (lightTripleGap w h' q')) :
    ∃ n n' : Fin 3 → ℝ, n ≠ 0 ∧ n' ≠ 0 ∧
      (∀ x : Fin 3 → ℝ, IsTightGap (lightTripleGap u w x) →
        IsTightGap (lightTripleGap u h x) → x ⬝ᵥ n = 0) ∧
      (∀ x : Fin 3 → ℝ, IsTightGap (lightTripleGap w u x) →
        IsTightGap (lightTripleGap w h' x) → x ⬝ᵥ n' = 0) ∧
      (q ⨯₃ q' = 0 ∨ n ⨯₃ n' = 0) := by
  have h₁w : IsTightGap (lightTripleGap w u q) := by
    rw [gap_swap]
    exact h₁
  have h₁w' : IsTightGap (lightTripleGap w u q') := by
    rw [gap_swap]
    exact h₁'
  obtain ⟨n, hn, hplane⟩ := exists_plane_of_tight hH
  obtain ⟨n', hn', hplane'⟩ := exists_plane_of_tight hH'
  refine ⟨n, n', hn, hn', hplane, hplane', ?_⟩
  by_cases hc : q ⨯₃ q' = 0
  · exact Or.inl hc
  · right
    have e := SpectralChain.eq_smul_cross_of_orthogonal hc
      ((dotProduct_comm n q).trans (hplane q h₁ h₂))
      ((dotProduct_comm n q').trans (hplane q' h₁' h₂'))
    have e' := SpectralChain.eq_smul_cross_of_orthogonal hc
      ((dotProduct_comm n' q).trans (hplane' q h₁w h₃))
      ((dotProduct_comm n' q').trans (hplane' q' h₁w' h₃'))
    rw [e, e']
    exact smul_cross_smul_self _ _ _

/-- **THE Z-LEMMA (CL1, section 3.6).**  The six vectors `u, w, h, h', q, q'` make DP8 tight
(the eight triples `u w h`, `u w h'`, `u w q`, `u w q'`, `u h q`, `u h q'`, `w h' q` and
`w h' q'`), and the triple `Z = u h h'` is tight.  The vector `w` has `|w| > 1`.  Then
`q × q' = 0`.

The proof.  Lemma P at the center `u` (`Gtz.LinkConfig.exists_plane_of_tight`) gives a
nonzero normal `n`.  The vectors `q` and `q'` complete the pairs `u w` and `u h`, and `h'`
completes them through `u w h'` and `Z`.  So `q`, `q'` and `h'` are orthogonal to `n`.  The
strong form at the center `w` (`Gtz.LinkConfig.exists_plane_of_tight_not_mem`, with the
completion `q`) gives a normal `n'` with `q` and `q'` orthogonal to `n'` and `h' ⬝ n' > 0`.
If `q × q' ≠ 0`, then `h' ⬝ n' = 0` (`Gtz.LinkConfig.dot_eq_zero_of_two_normals`), against
`h' ⬝ n' > 0`.  Real-only. -/
theorem cross_eq_zero_of_dp8_satelliteZ {u w h h' q q' : Fin 3 → ℝ} (hw : 1 < w ⬝ᵥ w)
    (hH : IsTightGap (lightTripleGap u w h)) (hH' : IsTightGap (lightTripleGap w u h'))
    (h₁ : IsTightGap (lightTripleGap u w q)) (h₂ : IsTightGap (lightTripleGap u h q))
    (h₃ : IsTightGap (lightTripleGap w h' q)) (h₁' : IsTightGap (lightTripleGap u w q'))
    (h₂' : IsTightGap (lightTripleGap u h q')) (h₃' : IsTightGap (lightTripleGap w h' q'))
    (hZ : IsTightGap (lightTripleGap u h h')) :
    q ⨯₃ q' = 0 := by
  have hH'u : IsTightGap (lightTripleGap u w h') := by
    rw [gap_swap]
    exact hH'
  have h₁w : IsTightGap (lightTripleGap w u q) := by
    rw [gap_swap]
    exact h₁
  have h₁w' : IsTightGap (lightTripleGap w u q') := by
    rw [gap_swap]
    exact h₁'
  obtain ⟨n, hn, hplane⟩ := exists_plane_of_tight hH
  obtain ⟨n', hh'n', hplane'⟩ := exists_plane_of_tight_not_mem hw hH' h₁w h₃
  by_contra hc
  have hzero := dot_eq_zero_of_two_normals hc hn (hplane q h₁ h₂) (hplane q' h₁' h₂')
    (hplane h' hH'u hZ) (hplane' q h₁w h₃) (hplane' q' h₁w' h₃')
  rw [hzero] at hh'n'
  exact lt_irrefl 0 hh'n'

/-- **THE Z-LEMMA, THE MULTIPLE FORM.**  DP8 and the triple `Z = u h h'` are tight, and
`|w| > 1`.  Then `q'` is a real multiple of `q`.  The vector `q` is not zero, because the
triple `u w q` is tight.  Real-only. -/
theorem exists_smul_of_dp8_satelliteZ {u w h h' q q' : Fin 3 → ℝ} (hw : 1 < w ⬝ᵥ w)
    (hH : IsTightGap (lightTripleGap u w h)) (hH' : IsTightGap (lightTripleGap w u h'))
    (h₁ : IsTightGap (lightTripleGap u w q)) (h₂ : IsTightGap (lightTripleGap u h q))
    (h₃ : IsTightGap (lightTripleGap w h' q)) (h₁' : IsTightGap (lightTripleGap u w q'))
    (h₂' : IsTightGap (lightTripleGap u h q')) (h₃' : IsTightGap (lightTripleGap w h' q'))
    (hZ : IsTightGap (lightTripleGap u h h')) :
    ∃ r : ℝ, q' = r • q := by
  have hc := cross_eq_zero_of_dp8_satelliteZ hw hH hH' h₁ h₂ h₃ h₁' h₂' h₃' hZ
  have hq : q ≠ 0 := by
    intro h0
    apply triple_ne_zero_of_heavy h₁.1
    simp [h0]
  exact ⟨_, eq_smul_of_sub_eq_zero (dot_self_pos hq).ne'
    (sub_eq_zero.mpr (smul_eq_of_cross_eq_zero hc).symm)⟩

end LinkConfig

/-! ## The crux forms -/

/-- A DP8 configuration in a family of triples of `Fin 6`: six distinct labels
`u, w, h, h', q, q'` and the eight triples `u w h`, `u w h'`, `u w q`, `u w q'`, `u h q`,
`u h q'`, `w h' q` and `w h' q'` in the family. -/
def IsDoublePlaneConfiguration (family : Finset (Finset (Fin 6))) (u w h h' q q' : Fin 6) :
    Prop :=
  Function.Injective ![u, w, h, h', q, q'] ∧
    {u, w, h} ∈ family ∧ {u, w, h'} ∈ family ∧ {u, w, q} ∈ family ∧ {u, w, q'} ∈ family ∧
    {u, h, q} ∈ family ∧ {u, h, q'} ∈ family ∧ {w, h', q} ∈ family ∧ {w, h', q'} ∈ family

/-- **NO CRUX HAS DP8 AND Z IN ITS ARGMAX FAMILY (CL1, section 3.6).**  The eight triples of
DP8 and the triple `Z = u h h'` are not all in the argmax family of a crux.  The nine triples
are tight for the scaled atoms (`Gtz.SixThreeCrux.isTightGap_cruxScaledAtom`), and the
scaled atom of `w` has a square norm above one
(`Gtz.SixThreeCrux.one_lt_cruxScaledAtom_dot`).  The Z-lemma
(`Gtz.LinkConfig.exists_smul_of_dp8_satelliteZ`) makes the scaled atom of `q'` a multiple of
the scaled atom of `q`, against `Gtz.SixThreeCrux.hasNoParallelPair`
(`Gtz.LinkConfig.hasParallelPair_of_scaled`).  Real-only. -/
theorem SixThreeCrux.false_of_dp8Z_mem_chartArgmaxFamily (crux : SixThreeCrux)
    {u w h h' q q' : Fin 6}
    (hdp : IsDoublePlaneConfiguration (chartArgmaxFamily (chartPointOfDesign crux.design))
      u w h h' q q')
    (hZ : ({u, h, h'} : Finset (Fin 6)) ∈ chartArgmaxFamily (chartPointOfDesign crux.design)) :
    False := by
  obtain ⟨hinj, m₁, m₂, m₃, m₄, m₅, m₆, m₇, m₈⟩ := hdp
  have d : ∀ i j : Fin 6, i ≠ j →
      (![u, w, h, h', q, q'] : Fin 6 → Fin 6) i ≠ ![u, w, h, h', q, q'] j :=
    fun i j hij => hinj.ne hij
  have duw : u ≠ w := d 0 1 (by decide)
  have duh : u ≠ h := d 0 2 (by decide)
  have duh' : u ≠ h' := d 0 3 (by decide)
  have duq : u ≠ q := d 0 4 (by decide)
  have duq' : u ≠ q' := d 0 5 (by decide)
  have dwh : w ≠ h := d 1 2 (by decide)
  have dwh' : w ≠ h' := d 1 3 (by decide)
  have dwq : w ≠ q := d 1 4 (by decide)
  have dwq' : w ≠ q' := d 1 5 (by decide)
  have dhh' : h ≠ h' := d 2 3 (by decide)
  have dhq : h ≠ q := d 2 4 (by decide)
  have dhq' : h ≠ q' := d 2 5 (by decide)
  have dh'q : h' ≠ q := d 3 4 (by decide)
  have dh'q' : h' ≠ q' := d 3 5 (by decide)
  have dqq' : q ≠ q' := d 4 5 (by decide)
  have t₁ := crux.isTightGap_cruxScaledAtom duw duh dwh m₁
  have t₂ := crux.isTightGap_cruxScaledAtom duw duh' dwh' m₂
  have t₃ := crux.isTightGap_cruxScaledAtom duw duq dwq m₃
  have t₄ := crux.isTightGap_cruxScaledAtom duw duq' dwq' m₄
  have t₅ := crux.isTightGap_cruxScaledAtom duh duq dhq m₅
  have t₆ := crux.isTightGap_cruxScaledAtom duh duq' dhq' m₆
  have t₇ := crux.isTightGap_cruxScaledAtom dwh' dwq dh'q m₇
  have t₈ := crux.isTightGap_cruxScaledAtom dwh' dwq' dh'q' m₈
  have tZ := crux.isTightGap_cruxScaledAtom duh duh' dhh' hZ
  have t₂' : IsTightGap (lightTripleGap (cruxScaledAtom crux w) (cruxScaledAtom crux u)
      (cruxScaledAtom crux h')) :=
    TightFour.isTightGap_of_eq t₂ (by simp only [lightTripleGap]; abel)
  obtain ⟨r, hr⟩ := LinkConfig.exists_smul_of_dp8_satelliteZ
    (crux.one_lt_cruxScaledAtom_dot w) t₁ t₂' t₃ t₅ t₇ t₄ t₆ t₈ tZ
  exact crux.hasNoParallelPair (LinkConfig.hasParallelPair_of_scaled crux dqq' hr)

/-- **NO CRUX HAS DP8 AND Z' IN ITS ARGMAX FAMILY.**  The eight triples of DP8 and the triple
`Z' = w h h'` are not all in the argmax family of a crux.  The relabel `(u w)(h h')` keeps
DP8 and takes `Z'` to `Z`.  So `Gtz.SixThreeCrux.false_of_dp8Z_mem_chartArgmaxFamily` at the
labels `w, u, h', h, q, q'` gives the result.  Real-only. -/
theorem SixThreeCrux.false_of_dp8ZPrime_mem_chartArgmaxFamily (crux : SixThreeCrux)
    {u w h h' q q' : Fin 6}
    (hdp : IsDoublePlaneConfiguration (chartArgmaxFamily (chartPointOfDesign crux.design))
      u w h h' q q')
    (hZ' : ({w, h, h'} : Finset (Fin 6)) ∈ chartArgmaxFamily (chartPointOfDesign crux.design)) :
    False := by
  obtain ⟨hinj, m₁, m₂, m₃, m₄, m₅, m₆, m₇, m₈⟩ := hdp
  have hσ : Function.Injective (![w, u, h', h, q, q'] : Fin 6 → Fin 6) := by
    have e : (![w, u, h', h, q, q'] : Fin 6 → Fin 6)
        = ![u, w, h, h', q, q'] ∘ ![1, 0, 3, 2, 4, 5] := by
      funext i
      fin_cases i <;> rfl
    rw [e]
    exact hinj.comp (by decide)
  refine crux.false_of_dp8Z_mem_chartArgmaxFamily (u := w) (w := u) (h := h') (h' := h)
    (q := q) (q' := q') ⟨hσ, ?_, ?_, ?_, ?_, m₇, m₈, m₅, m₆⟩ ?_
  · rw [Finset.insert_comm w u {h'}]
    exact m₂
  · rw [Finset.insert_comm w u {h}]
    exact m₁
  · rw [Finset.insert_comm w u {q}]
    exact m₃
  · rw [Finset.insert_comm w u {q'}]
    exact m₄
  · rw [Finset.pair_comm h' h]
    exact hZ'

end Gtz
