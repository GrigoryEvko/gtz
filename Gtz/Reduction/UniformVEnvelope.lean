/-
# V on the rank-one envelope, at the level of the design

The Prop `Gtz.UniformSecondDeterminantPositive` (V) of `Gtz/Reduction/UniformTopTwoChain.lean`
asks for a second positive triple determinant at a TOP1 failure.  The fork SH4 found the exact
extremal locus of V: the charts where the block `P[C1]` of the top triple has rank one, so
`K[C1] = diag(-1/6, -1/6, μ_3 - 1/6)` in its own frame.  It landed the margin law on that locus
under a normal form of the two blocks (`Gtz.envelope_exists_ne_of_level_gt`).

This module removes the normal-form hypotheses.  Its only input is the rank-one condition on the
projection block of one triple.

## The results

* **The invariants of a rank-one gap block.**  For `K = v vᵀ - (1/6) 1` on `Fin 3` with
  `m = |v|²` the determinant is `(6m - 1)/216`, the second invariant is `1/12 - m/3`, the trace
  is `m - 1/2`, and the candidate cubic `3 det K - (4/3) e_2(K) + (13/18) tr K - 5/9` is
  `(5/4)(m - 5/6)`.  Every one is a ring identity.
* **The mirror on the envelope.**  The complement of the triple dominates exactly when
  `m ≤ 5/6`, and the triple itself never dominates.
* **V on the envelope, at the level of the design.**  At a uniform design whose projection
  block `P[S]` is a dyad `v vᵀ`, the failure of `Sᶜ` to dominate gives a triple other than `S`
  with a positive determinant.  The proof is the landed cubic route
  `Gtz.exists_ne_of_candidate_cubic_pos`.  No normal form and no argmax hypothesis enter.
* **The complement normal form.**  If `P[S] = a aᵀ` with `0 < m = |a|² < 1`, then the
  complement block is `P[Sᶜ] = 1 - m n nᵀ` for a unit vector `n`, and the cross block is
  `√(1 - m) a nᵀ`.  The proof is that `R = P[Sᶜ] - 1 + m n nᵀ` is symmetric with `R R = -R`
  and trace zero, so its squared entries total zero.  This is the half of the SH4 normal form
  that SH4 did not land.
* **The sharp margin law on the envelope, at the level of the design.**  With the normal form,
  the landed `Gtz.exists_candidate_ge_envelope_level` gives a candidate at or above
  `(5/36)(m - 5/6)` at every rank-one design with `0 < m < 1`.
* **Three parallel atoms are the envelope.**  If the three atoms of `S` are multiples of one
  vector, the block `P[S]` is a dyad.
* **The real-only step of V near the envelope.**  Off the envelope the nine candidates move at
  order `√μ_1` with a coefficient grid `α_i β_r` whose rows and columns total zero.  A nonzero
  real grid with total zero has a positive entry, and a real dyad of two nonzero vectors is
  nonzero.  Over the complex numbers the grid is `Re(α_i β_r)`, and it can vanish although both
  factors are nonzero.  The two sides are landed as `Gtz.exists_pos_mul_of_sum_eq_zero` and
  `Gtz.exists_complex_zeroSum_re_mul_eq_zero`.
* **The rotation rate of a weak dominator.**  For a kernel vector `E` of the gap block of `S`,
  `Σ_{c ∉ S} (P E)_c² = Σ_{c ∈ S} t_c (1 - t_c) E_c²`, which is `(5/36) |E|²` at uniform weight.
  So one chart rotation destroys every weak dominator at first order, at fixed weights, in either
  field (`Gtz.sum_compl_sq_mulVec_of_kernel`).
* **The twisted collinear chart and its phase law.**  The Hermitian chart with blocks
  `m u uᵀ + e w wᵀ`, `1 - m u uᵀ - e w wᵀ` and cross block `s u uᵀ + (c + d i) r w wᵀ` is a
  projector of trace three under `s² = m(1 - m)`, `r² = e(1 - e)`, `c² + d² = 1`, and its twenty
  determinants are `216 D_T = A_T(e, m) + c r s B_T` with `A_T` bilinear and `B_T` an integer
  grid of total zero on the nine candidates.  The real twist `c = ±1` keeps the rise, the
  imaginary twist `c = 0` removes it.
* **An exact complex refutation of V next to tie C.**  At `m = 49/58`, `e = 1/10`, `s = 21/58`,
  `r = 3/10`, `c = 0`, `d = 1` the chart has entries in `ℚ(i)`, `D_{C1} > 0` is the only positive
  determinant, and no triple dominates (`Gtz.twistedGaussian_no_dominator`).
-/
import Mathlib
import Gtz.Reduction.CandidateColumnIdentities

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Gtz

open Matrix

/-! ## 1. The invariants of a rank-one gap block -/

/-- The rank-one gap block `v vᵀ - (1/6) 1` on `Fin 3`. -/
noncomputable def rankOneGapBlock (v : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.vecMulVec v v - (1 / 6 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)

/-- The entries of the rank-one gap block. -/
theorem rankOneGapBlock_apply (v : Fin 3 → ℝ) (i j : Fin 3) :
    rankOneGapBlock v i j = v i * v j - (if i = j then 1 / 6 else 0) := by
  simp only [rankOneGapBlock, Matrix.sub_apply, Matrix.vecMulVec_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  split_ifs <;> ring

/-- **The determinant of a rank-one gap block** is `(6m - 1)/216` with `m = |v|²`. -/
theorem det_rankOneGapBlock (v : Fin 3 → ℝ) :
    (rankOneGapBlock v).det = (6 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) - 1) / 216 := by
  simp only [Matrix.det_fin_three, rankOneGapBlock_apply]
  simp
  ring

/-- **The second invariant of a rank-one gap block** is `1/12 - m/3`. -/
theorem secondInvariant_rankOneGapBlock (v : Fin 3 → ℝ) :
    secondInvariantOfThree (rankOneGapBlock v) = 1 / 12 - (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) / 3 := by
  simp only [secondInvariantOfThree, rankOneGapBlock_apply]
  simp
  ring

/-- **The trace of a rank-one gap block** is `m - 1/2`. -/
theorem trace_rankOneGapBlock (v : Fin 3 → ℝ) :
    (rankOneGapBlock v).trace = (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) - 1 / 2 := by
  simp only [Matrix.trace_fin_three, rankOneGapBlock_apply]
  simp
  ring

/-- **THE CANDIDATE CUBIC ON THE ENVELOPE.**  At a rank-one gap block the candidate cubic of
`Gtz.exists_ne_of_candidate_cubic_pos` is `(5/4)(m - 5/6)`.  So it is positive exactly when
`m > 5/6`, which is the failure of the complement to dominate. -/
theorem candidateCubic_rankOneGapBlock (v : Fin 3 → ℝ) :
    3 * (rankOneGapBlock v).det - 4 / 3 * secondInvariantOfThree (rankOneGapBlock v)
      + 13 / 18 * (rankOneGapBlock v).trace - 5 / 9
      = 5 / 4 * ((v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) - 5 / 6) := by
  rw [det_rankOneGapBlock, secondInvariant_rankOneGapBlock, trace_rankOneGapBlock]
  ring

/-- The reflected rank-one gap block `(2/3) 1 - K` is `(5/6) 1 - v vᵀ`. -/
theorem twoThirds_sub_rankOneGapBlock (v : Fin 3 → ℝ) :
    (2 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - rankOneGapBlock v
      = (5 / 6 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - Matrix.vecMulVec v v := by
  rw [rankOneGapBlock]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  ring

/-- The quadratic form of `(5/6) 1 - v vᵀ`. -/
theorem dotProduct_fiveSixths_sub_vecMulVec (v x : Fin 3 → ℝ) :
    x ⬝ᵥ (((5 / 6 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - Matrix.vecMulVec v v) *ᵥ x)
      = 5 / 6 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) - (v 0 * x 0 + v 1 * x 1 + v 2 * x 2) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, Matrix.one_apply, Fin.sum_univ_three, smul_eq_mul]
  simp
  ring

/-- **The mirror on the envelope, first half.**  If `m ≤ 5/6`, the reflected block
`(5/6) 1 - v vᵀ` is positive semidefinite.  The proof is Cauchy-Schwarz on `Fin 3`. -/
theorem posSemidef_fiveSixths_sub_vecMulVec_of_le (v : Fin 3 → ℝ)
    (hle : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 ≤ 5 / 6) :
    ((5 / 6 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - Matrix.vecMulVec v v).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, Matrix.one_apply, star_trivial, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; ring
    · simp only [hij, Ne.symm hij, ite_false]; ring
  · rw [star_trivial, dotProduct_fiveSixths_sub_vecMulVec]
    have hcs : (v 0 * x 0 + v 1 * x 1 + v 2 * x 2) ^ 2
        ≤ (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by
      nlinarith [sq_nonneg (v 0 * x 1 - v 1 * x 0), sq_nonneg (v 0 * x 2 - v 2 * x 0),
        sq_nonneg (v 1 * x 2 - v 2 * x 1)]
    have hx : 0 ≤ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hle hx]

/-- **The mirror on the envelope, second half.**  If `m > 5/6`, the reflected block
`(5/6) 1 - v vᵀ` is not positive semidefinite.  The test vector is `v` itself, where the form
is `m (5/6 - m) < 0`. -/
theorem not_posSemidef_fiveSixths_sub_vecMulVec_of_gt (v : Fin 3 → ℝ)
    (hgt : 5 / 6 < v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) :
    ¬ ((5 / 6 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - Matrix.vecMulVec v v).PosSemidef := by
  intro hpsd
  have hform := hpsd.dotProduct_mulVec_nonneg v
  rw [star_trivial, dotProduct_fiveSixths_sub_vecMulVec] at hform
  have hsq : (v 0 * v 0 + v 1 * v 1 + v 2 * v 2) ^ 2
      = (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) := by ring
  rw [hsq] at hform
  have hmpos : 0 < v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by linarith
  nlinarith [mul_lt_mul_of_pos_left hgt hmpos]

/-- The quadratic form of the rank-one gap block. -/
theorem dotProduct_rankOneGapBlock (v x : Fin 3 → ℝ) :
    x ⬝ᵥ (rankOneGapBlock v *ᵥ x)
      = (v 0 * x 0 + v 1 * x 1 + v 2 * x 2) ^ 2 - (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) / 6 := by
  simp only [dotProduct, Matrix.mulVec, rankOneGapBlock_apply, Fin.sum_univ_three]
  simp
  ring

/-- **A rank-one gap block is never positive semidefinite.**  One of the three cross products
of `v` with a coordinate vector is a nonzero vector orthogonal to `v`, and on it the form is
`-|x|²/6 < 0`.  At `v = 0` the coordinate vector itself is the test vector. -/
theorem not_posSemidef_rankOneGapBlock (v : Fin 3 → ℝ) : ¬ (rankOneGapBlock v).PosSemidef := by
  intro hpsd
  have htest : ∀ x : Fin 3 → ℝ, v 0 * x 0 + v 1 * x 1 + v 2 * x 2 = 0 →
      x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≠ 0 → False := by
    intro x horth hne
    have hform := hpsd.dotProduct_mulVec_nonneg x
    rw [star_trivial, dotProduct_rankOneGapBlock, horth] at hform
    have hpos : 0 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 :=
      lt_of_le_of_ne (by positivity) (Ne.symm hne)
    linarith
  by_cases h2 : v 1 ^ 2 + v 2 ^ 2 = 0
  · have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]
    have h2' : v 2 = 0 := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]
    exact htest ![0, 1, 0] (by simp [h1]) (by simp)
  · have horth : v 0 * (![0, v 2, -v 1] : Fin 3 → ℝ) 0 + v 1 * (![0, v 2, -v 1] : Fin 3 → ℝ) 1
        + v 2 * (![0, v 2, -v 1] : Fin 3 → ℝ) 2 = 0 := by simp; ring
    have hne : (![0, v 2, -v 1] : Fin 3 → ℝ) 0 ^ 2 + (![0, v 2, -v 1] : Fin 3 → ℝ) 1 ^ 2
        + (![0, v 2, -v 1] : Fin 3 → ℝ) 2 ^ 2 ≠ 0 := by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, neg_sq]
      intro hzero
      exact h2 (by linarith)
    exact htest _ horth hne

/-! ## 2. V on the envelope, at the level of the design -/

/-- **The gap block of a rank-one projection block.**  If the projection block of an injective
enumeration is the dyad `v vᵀ`, its gap block is the rank-one gap block of `v`. -/
theorem gapBlock_eq_rankOneGapBlock (D : WeightedDesign 6 3) {pick : Fin 3 → Fin 6}
    (hinj : Function.Injective pick) (v : Fin 3 → ℝ)
    (hrank : ∀ i j, projectionOfDesign D (pick i) (pick j) = v i * v j) :
    gapBlock D pick = rankOneGapBlock v := by
  rw [gapBlock_eq_projectionBlock_sub D hinj, rankOneGapBlock]
  ext i j
  simp only [Matrix.sub_apply, Matrix.submatrix_apply, Matrix.vecMulVec_apply, hrank]

/-- **The mirror on the envelope.**  At a uniform design whose block `P[S]` is the dyad
`v vᵀ`, the complement `Sᶜ` dominates exactly when `m = |v|² ≤ 5/6`. -/
theorem dominates_compl_iff_of_rankOne (D : WeightedDesign 6 3)
    (huniform : ∀ c, D.weight c = 1 / 6) {S : Finset (Fin 6)} (hS : S.card = 3)
    (v : Fin 3 → ℝ)
    (hrank : ∀ i j, projectionOfDesign D (S.orderEmbOfFin hS i) (S.orderEmbOfFin hS j)
      = v i * v j) :
    Dominates D Sᶜ ↔ v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 ≤ 5 / 6 := by
  rw [dominates_compl_iff_posSemidef_twoThirds_sub_gapBlock D huniform hS,
    gapBlock_eq_rankOneGapBlock D (S.orderEmbOfFin hS).injective v hrank,
    twoThirds_sub_rankOneGapBlock]
  constructor
  · intro hpsd
    by_contra hgt
    exact not_posSemidef_fiveSixths_sub_vecMulVec_of_gt v (lt_of_not_ge hgt) hpsd
  · exact posSemidef_fiveSixths_sub_vecMulVec_of_le v

/-- **The top triple never dominates on the envelope.**  At a uniform design whose block
`P[S]` is a dyad, the gap block of `S` has the eigenvalue `-1/6` twice, so `S` fails. -/
theorem not_dominates_of_rankOne (D : WeightedDesign 6 3)
    (huniform : ∀ c, D.weight c = 1 / 6) {S : Finset (Fin 6)} (hS : S.card = 3)
    (v : Fin 3 → ℝ)
    (hrank : ∀ i j, projectionOfDesign D (S.orderEmbOfFin hS i) (S.orderEmbOfFin hS j)
      = v i * v j) :
    ¬ Dominates D S := by
  rw [dominates_iff_posSemidef_gapBlock D huniform hS,
    gapBlock_eq_rankOneGapBlock D (S.orderEmbOfFin hS).injective v hrank]
  exact not_posSemidef_rankOneGapBlock v

/-- **The top determinant on the envelope** is `(6m - 1)/216`, with no normal form. -/
theorem uniformTripleDet_of_rankOne (D : WeightedDesign 6 3) {S : Finset (Fin 6)}
    (hS : S.card = 3) (v : Fin 3 → ℝ)
    (hrank : ∀ i j, projectionOfDesign D (S.orderEmbOfFin hS i) (S.orderEmbOfFin hS j)
      = v i * v j) :
    uniformTripleDet D S = (6 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) - 1) / 216 := by
  rw [uniformTripleDet_eq_det_gapBlock D hS,
    gapBlock_eq_rankOneGapBlock D (S.orderEmbOfFin hS).injective v hrank, det_rankOneGapBlock]

/-- The determinant of `(5/6) 1 - v vᵀ` is `(25/36)(5/6 - m)`. -/
theorem det_fiveSixths_sub_vecMulVec (v : Fin 3 → ℝ) :
    ((5 / 6 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - Matrix.vecMulVec v v).det
      = 25 / 36 * (5 / 6 - (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) := by
  simp only [Matrix.det_fin_three, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.vecMulVec_apply, smul_eq_mul]
  simp
  ring

/-- **The complement determinant on the envelope** is `(25/36)(5/6 - m)`, with no normal
form.  It is the determinant mirror applied to the rank-one gap block. -/
theorem uniformTripleDet_compl_of_rankOne (D : WeightedDesign 6 3) {S : Finset (Fin 6)}
    (hS : S.card = 3) (v : Fin 3 → ℝ)
    (hrank : ∀ i j, projectionOfDesign D (S.orderEmbOfFin hS i) (S.orderEmbOfFin hS j)
      = v i * v j) :
    uniformTripleDet D Sᶜ = 25 / 36 * (5 / 6 - (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) := by
  rw [uniformTripleDet_compl_eq_det_twoThirds_sub_gapBlock D hS,
    gapBlock_eq_rankOneGapBlock D (S.orderEmbOfFin hS).injective v hrank,
    twoThirds_sub_rankOneGapBlock, det_fiveSixths_sub_vecMulVec]

/-- **V ON THE ENVELOPE, AT THE LEVEL OF THE DESIGN.**  At a uniform design whose block `P[S]`
is a dyad `v vᵀ`, if the complement `Sᶜ` fails to dominate, some triple other than `S` has a
positive determinant.  The failure of `Sᶜ` is `m > 5/6`, the candidate cubic is
`(5/4)(m - 5/6) > 0`, and the landed cubic route closes.  No normal form of the complement and
no argmax hypothesis enter. -/
theorem exists_ne_pos_of_rankOne_of_not_dominates_compl (D : WeightedDesign 6 3)
    (huniform : ∀ c, D.weight c = 1 / 6) {S : Finset (Fin 6)} (hS : S.card = 3)
    (v : Fin 3 → ℝ)
    (hrank : ∀ i j, projectionOfDesign D (S.orderEmbOfFin hS i) (S.orderEmbOfFin hS j)
      = v i * v j)
    (hnot : ¬ Dominates D Sᶜ) :
    ∃ T ∈ uniformTriples, T ≠ S ∧ 0 < uniformTripleDet D T := by
  have hgt : 5 / 6 < v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
    by_contra hle
    exact hnot ((dominates_compl_iff_of_rankOne D huniform hS v hrank).mpr (not_lt.mp hle))
  refine exists_ne_of_candidate_cubic_pos D hS ?_
  rw [gapBlock_eq_rankOneGapBlock D (S.orderEmbOfFin hS).injective v hrank,
    candidateCubic_rankOneGapBlock]
  linarith

/-- **V restricted to the envelope.**  The Prop `Gtz.UniformSecondDeterminantPositive` holds at
every design whose top block `P[C1]` is a dyad.  The argmax, the failure of `C1` and the sign of
`D_{C1}` are not used: only the failure of `C1ᶜ` is. -/
theorem uniformSecondDeterminantPositive_of_rankOne (D : WeightedDesign 6 3)
    (huniform : ∀ c, D.weight c = 1 / 6) (C1 : Finset (Fin 6)) (hC1mem : C1 ∈ uniformTriples)
    (v : Fin 3 → ℝ)
    (hrank : ∀ i j, projectionOfDesign D (C1.orderEmbOfFin (mem_uniformTriples.mp hC1mem) i)
      (C1.orderEmbOfFin (mem_uniformTriples.mp hC1mem) j) = v i * v j)
    (_hmax : ∀ T ∈ uniformTriples, uniformTripleDet D T ≤ uniformTripleDet D C1)
    (_hnot : ¬ Dominates D C1) (hnotc : ¬ Dominates D C1ᶜ) (_hpos : 0 < uniformTripleDet D C1) :
    ∃ T ∈ uniformTriples, T ≠ C1 ∧ 0 < uniformTripleDet D T :=
  exists_ne_pos_of_rankOne_of_not_dominates_compl D huniform (mem_uniformTriples.mp hC1mem) v
    hrank hnotc

/-- **Three parallel atoms make the envelope.**  If the three atoms of a triple are multiples
`s_i u` of one vector `u`, the projection block of the triple is the dyad `v vᵀ` with
`v_i = √t_i s_i |u|`. -/
theorem rankOne_of_atoms_parallel (D : WeightedDesign 6 3) (pick : Fin 3 → Fin 6)
    (u : Fin 3 → ℝ) (scale : Fin 3 → ℝ) (hpar : ∀ i, D.atom (pick i) = scale i • u) :
    ∀ i j, projectionOfDesign D (pick i) (pick j)
      = (Real.sqrt (D.weight (pick i)) * scale i * Real.sqrt (u ⬝ᵥ u))
        * (Real.sqrt (D.weight (pick j)) * scale j * Real.sqrt (u ⬝ᵥ u)) := by
  intro i j
  rw [projectionOfDesign_apply, hpar i, hpar j, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    smul_eq_mul]
  have hsq : Real.sqrt (u ⬝ᵥ u) * Real.sqrt (u ⬝ᵥ u) = u ⬝ᵥ u :=
    Real.mul_self_sqrt (dotProduct_self_star_nonneg u)
  calc Real.sqrt (D.weight (pick i)) * Real.sqrt (D.weight (pick j))
        * (scale i * (scale j * (u ⬝ᵥ u)))
      = Real.sqrt (D.weight (pick i)) * Real.sqrt (D.weight (pick j))
        * (scale i * (scale j * (Real.sqrt (u ⬝ᵥ u) * Real.sqrt (u ⬝ᵥ u)))) := by rw [hsq]
    _ = _ := by ring

/-! ## 3. The complement normal form of a rank-one chart -/

/-- **THE CORE OF THE COMPLEMENT NORMAL FORM.**  Let `Q` be a symmetric `3 x 3` array and `g` a
vector with `|g|² = s > 0`, `s = 1 - m`, such that `Q Q = Q - m g gᵀ`, `Q g = s g` and
`tr Q = 3 - m`.  Then `Q = 1 - (m/s) g gᵀ`.

The proof: `R = Q - 1 + (m/s) g gᵀ` is symmetric with `R R = -R` and trace zero, so the total
of its nine squared entries is `tr(R R) = -tr R = 0`.  This is the half of the SH4 envelope
normal form that SH4 left unlanded, and it needs no inverse and no eigenvalue. -/
theorem compl_normalForm_core (Q : Fin 3 → Fin 3 → ℝ) (g : Fin 3 → ℝ) (m s : ℝ)
    (hsym : ∀ i j, Q i j = Q j i)
    (hsq : ∀ i j, Q i 0 * Q 0 j + Q i 1 * Q 1 j + Q i 2 * Q 2 j = Q i j - m * (g i * g j))
    (heig : ∀ i, Q i 0 * g 0 + Q i 1 * g 1 + Q i 2 * g 2 = s * g i)
    (hnorm : g 0 ^ 2 + g 1 ^ 2 + g 2 ^ 2 = s)
    (htr : Q 0 0 + Q 1 1 + Q 2 2 = 3 - m)
    (hsm : s = 1 - m) (hspos : 0 < s) :
    ∀ i j, Q i j = (if i = j then 1 else 0) - m / s * (g i * g j) := by
  set c := m / s with hc
  have hcs : c * s = m := by rw [hc]; field_simp
  clear_value c
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  have heigT : ∀ j, g 0 * Q 0 j + g 1 * Q 1 j + g 2 * Q 2 j = s * g j := by
    intro j
    rw [hsym 0 j, hsym 1 j, hsym 2 j, ← heig j]
    ring
  set R : Fin 3 → Fin 3 → ℝ := fun i j => Q i j - (if i = j then 1 else 0) + c * (g i * g j)
    with hR
  have hRR : ∀ i j, R i 0 * R 0 j + R i 1 * R 1 j + R i 2 * R 2 j = -R i j := by
    have e00 : R 0 0 * R 0 0 + R 0 1 * R 1 0 + R 0 2 * R 2 0 = -R 0 0 := by
      simp only [hR, h01, h02, h12, h10, h20, h21, ite_true, ite_false, eq_self_iff_true]
      linear_combination hsq 0 0 + c * g 0 * heig 0 + c * g 0 * heigT 0
        + c ^ 2 * g 0 * g 0 * hnorm + g 0 * g 0 * (1 + c) * hcs + g 0 * g 0 * c * hsm
    have e01 : R 0 0 * R 0 1 + R 0 1 * R 1 1 + R 0 2 * R 2 1 = -R 0 1 := by
      simp only [hR, h01, h02, h12, h10, h20, h21, ite_true, ite_false, eq_self_iff_true]
      linear_combination hsq 0 1 + c * g 1 * heig 0 + c * g 0 * heigT 1
        + c ^ 2 * g 0 * g 1 * hnorm + g 0 * g 1 * (1 + c) * hcs + g 0 * g 1 * c * hsm
    have e02 : R 0 0 * R 0 2 + R 0 1 * R 1 2 + R 0 2 * R 2 2 = -R 0 2 := by
      simp only [hR, h01, h02, h12, h10, h20, h21, ite_true, ite_false, eq_self_iff_true]
      linear_combination hsq 0 2 + c * g 2 * heig 0 + c * g 0 * heigT 2
        + c ^ 2 * g 0 * g 2 * hnorm + g 0 * g 2 * (1 + c) * hcs + g 0 * g 2 * c * hsm
    have e10 : R 1 0 * R 0 0 + R 1 1 * R 1 0 + R 1 2 * R 2 0 = -R 1 0 := by
      simp only [hR, h01, h02, h12, h10, h20, h21, ite_true, ite_false, eq_self_iff_true]
      linear_combination hsq 1 0 + c * g 0 * heig 1 + c * g 1 * heigT 0
        + c ^ 2 * g 1 * g 0 * hnorm + g 1 * g 0 * (1 + c) * hcs + g 1 * g 0 * c * hsm
    have e11 : R 1 0 * R 0 1 + R 1 1 * R 1 1 + R 1 2 * R 2 1 = -R 1 1 := by
      simp only [hR, h01, h02, h12, h10, h20, h21, ite_true, ite_false, eq_self_iff_true]
      linear_combination hsq 1 1 + c * g 1 * heig 1 + c * g 1 * heigT 1
        + c ^ 2 * g 1 * g 1 * hnorm + g 1 * g 1 * (1 + c) * hcs + g 1 * g 1 * c * hsm
    have e12 : R 1 0 * R 0 2 + R 1 1 * R 1 2 + R 1 2 * R 2 2 = -R 1 2 := by
      simp only [hR, h01, h02, h12, h10, h20, h21, ite_true, ite_false, eq_self_iff_true]
      linear_combination hsq 1 2 + c * g 2 * heig 1 + c * g 1 * heigT 2
        + c ^ 2 * g 1 * g 2 * hnorm + g 1 * g 2 * (1 + c) * hcs + g 1 * g 2 * c * hsm
    have e20 : R 2 0 * R 0 0 + R 2 1 * R 1 0 + R 2 2 * R 2 0 = -R 2 0 := by
      simp only [hR, h01, h02, h12, h10, h20, h21, ite_true, ite_false, eq_self_iff_true]
      linear_combination hsq 2 0 + c * g 0 * heig 2 + c * g 2 * heigT 0
        + c ^ 2 * g 2 * g 0 * hnorm + g 2 * g 0 * (1 + c) * hcs + g 2 * g 0 * c * hsm
    have e21 : R 2 0 * R 0 1 + R 2 1 * R 1 1 + R 2 2 * R 2 1 = -R 2 1 := by
      simp only [hR, h01, h02, h12, h10, h20, h21, ite_true, ite_false, eq_self_iff_true]
      linear_combination hsq 2 1 + c * g 1 * heig 2 + c * g 2 * heigT 1
        + c ^ 2 * g 2 * g 1 * hnorm + g 2 * g 1 * (1 + c) * hcs + g 2 * g 1 * c * hsm
    have e22 : R 2 0 * R 0 2 + R 2 1 * R 1 2 + R 2 2 * R 2 2 = -R 2 2 := by
      simp only [hR, h01, h02, h12, h10, h20, h21, ite_true, ite_false, eq_self_iff_true]
      linear_combination hsq 2 2 + c * g 2 * heig 2 + c * g 2 * heigT 2
        + c ^ 2 * g 2 * g 2 * hnorm + g 2 * g 2 * (1 + c) * hcs + g 2 * g 2 * c * hsm
    intro i j
    fin_cases i <;> fin_cases j
    · exact e00
    · exact e01
    · exact e02
    · exact e10
    · exact e11
    · exact e12
    · exact e20
    · exact e21
    · exact e22
  have hRsym : ∀ i j, R i j = R j i := by
    intro i j
    simp only [hR]
    rw [hsym i j]
    by_cases hij : i = j
    · subst hij; ring
    · simp only [hij, Ne.symm hij, ite_false]; ring
  have htrR : R 0 0 + R 1 1 + R 2 2 = 0 := by
    simp only [hR, ite_true, eq_self_iff_true]
    linear_combination htr + c * hnorm + hcs
  have hsum : R 0 0 ^ 2 + R 0 1 ^ 2 + R 0 2 ^ 2 + R 1 0 ^ 2 + R 1 1 ^ 2 + R 1 2 ^ 2
      + R 2 0 ^ 2 + R 2 1 ^ 2 + R 2 2 ^ 2 = 0 := by
    have h0 := hRR 0 0
    have h1 := hRR 1 1
    have h2 := hRR 2 2
    rw [hRsym 1 0, hRsym 2 0] at h0
    rw [hRsym 0 1, hRsym 2 1] at h1
    rw [hRsym 0 2, hRsym 1 2] at h2
    linear_combination h0 + h1 + h2 - htrR
  have hzero : ∀ i j, R i j = 0 := by
    have z00 : R 0 0 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
      (le_antisymm (by linarith [hsum, sq_nonneg (R 0 0), sq_nonneg (R 0 1), sq_nonneg (R 0 2), sq_nonneg (R 1 0), sq_nonneg (R 1 1), sq_nonneg (R 1 2), sq_nonneg (R 2 0), sq_nonneg (R 2 1), sq_nonneg (R 2 2)]) (sq_nonneg _))
    have z01 : R 0 1 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
      (le_antisymm (by linarith [hsum, sq_nonneg (R 0 0), sq_nonneg (R 0 1), sq_nonneg (R 0 2), sq_nonneg (R 1 0), sq_nonneg (R 1 1), sq_nonneg (R 1 2), sq_nonneg (R 2 0), sq_nonneg (R 2 1), sq_nonneg (R 2 2)]) (sq_nonneg _))
    have z02 : R 0 2 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
      (le_antisymm (by linarith [hsum, sq_nonneg (R 0 0), sq_nonneg (R 0 1), sq_nonneg (R 0 2), sq_nonneg (R 1 0), sq_nonneg (R 1 1), sq_nonneg (R 1 2), sq_nonneg (R 2 0), sq_nonneg (R 2 1), sq_nonneg (R 2 2)]) (sq_nonneg _))
    have z10 : R 1 0 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
      (le_antisymm (by linarith [hsum, sq_nonneg (R 0 0), sq_nonneg (R 0 1), sq_nonneg (R 0 2), sq_nonneg (R 1 0), sq_nonneg (R 1 1), sq_nonneg (R 1 2), sq_nonneg (R 2 0), sq_nonneg (R 2 1), sq_nonneg (R 2 2)]) (sq_nonneg _))
    have z11 : R 1 1 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
      (le_antisymm (by linarith [hsum, sq_nonneg (R 0 0), sq_nonneg (R 0 1), sq_nonneg (R 0 2), sq_nonneg (R 1 0), sq_nonneg (R 1 1), sq_nonneg (R 1 2), sq_nonneg (R 2 0), sq_nonneg (R 2 1), sq_nonneg (R 2 2)]) (sq_nonneg _))
    have z12 : R 1 2 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
      (le_antisymm (by linarith [hsum, sq_nonneg (R 0 0), sq_nonneg (R 0 1), sq_nonneg (R 0 2), sq_nonneg (R 1 0), sq_nonneg (R 1 1), sq_nonneg (R 1 2), sq_nonneg (R 2 0), sq_nonneg (R 2 1), sq_nonneg (R 2 2)]) (sq_nonneg _))
    have z20 : R 2 0 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
      (le_antisymm (by linarith [hsum, sq_nonneg (R 0 0), sq_nonneg (R 0 1), sq_nonneg (R 0 2), sq_nonneg (R 1 0), sq_nonneg (R 1 1), sq_nonneg (R 1 2), sq_nonneg (R 2 0), sq_nonneg (R 2 1), sq_nonneg (R 2 2)]) (sq_nonneg _))
    have z21 : R 2 1 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
      (le_antisymm (by linarith [hsum, sq_nonneg (R 0 0), sq_nonneg (R 0 1), sq_nonneg (R 0 2), sq_nonneg (R 1 0), sq_nonneg (R 1 1), sq_nonneg (R 1 2), sq_nonneg (R 2 0), sq_nonneg (R 2 1), sq_nonneg (R 2 2)]) (sq_nonneg _))
    have z22 : R 2 2 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
      (le_antisymm (by linarith [hsum, sq_nonneg (R 0 0), sq_nonneg (R 0 1), sq_nonneg (R 0 2), sq_nonneg (R 1 0), sq_nonneg (R 1 1), sq_nonneg (R 1 2), sq_nonneg (R 2 0), sq_nonneg (R 2 1), sq_nonneg (R 2 2)]) (sq_nonneg _))
    intro i j
    fin_cases i <;> fin_cases j
    · exact z00
    · exact z01
    · exact z02
    · exact z10
    · exact z11
    · exact z12
    · exact z20
    · exact z21
    · exact z22
  intro i j
  have := hzero i j
  simp only [hR] at this
  linarith

/-- A sum over the six labels splits along a triple and its complement, both read along their
order embeddings. -/
theorem sum_split_triple_compl (S : Finset (Fin 6)) (hS : S.card = 3) (f : Fin 6 → ℝ) :
    ∑ y, f y = ∑ i : Fin 3, f (S.orderEmbOfFin hS i)
      + ∑ r : Fin 3, f (Sᶜ.orderEmbOfFin (card_compl_three hS) r) := by
  rw [← sum_over_triple_eq_sum_fin f hS, ← sum_over_triple_eq_sum_fin f (card_compl_three hS),
    Finset.sum_add_sum_compl]

/-- The entries of the uniform chart gap. -/
theorem uniformGap_apply_eq (D : WeightedDesign 6 3) (x y : Fin 6) :
    uniformGap D x y = projectionOfDesign D x y - (if x = y then 1 / 6 else 0) := by
  simp only [uniformGap, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> ring

/-- **THE COMPLEMENT NORMAL FORM OF A RANK-ONE CHART.**  At a design whose block `P[S]` is the
dyad `a aᵀ` with `0 < m = |a|² < 1`, there is a unit vector `n` on the complement such that the
cross block is `√(1 - m) a nᵀ` and the complement block is `1 - m n nᵀ`.  In gap units these
are exactly the four hypotheses of the SH4 envelope theorems. -/
theorem rankOne_normalForm (D : WeightedDesign 6 3) {S : Finset (Fin 6)} (hS : S.card = 3)
    (a : Fin 3 → ℝ) (m : ℝ) (hmpos : 0 < m) (hmlt : m < 1)
    (hrank : ∀ i j, projectionOfDesign D (S.orderEmbOfFin hS i) (S.orderEmbOfFin hS j)
      = a i * a j)
    (hsuma : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = m) :
    ∃ n : Fin 3 → ℝ, n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1
      ∧ (∀ i r, uniformGap D (S.orderEmbOfFin hS i) (Sᶜ.orderEmbOfFin (card_compl_three hS) r)
          = Real.sqrt (1 - m) * a i * n r)
      ∧ (∀ r, uniformGap D (Sᶜ.orderEmbOfFin (card_compl_three hS) r)
          (Sᶜ.orderEmbOfFin (card_compl_three hS) r) = 5 / 6 - m * n r ^ 2)
      ∧ (∀ r s, r ≠ s → uniformGap D (Sᶜ.orderEmbOfFin (card_compl_three hS) r)
          (Sᶜ.orderEmbOfFin (card_compl_three hS) s) = -(m * n r * n s)) := by
  set lab1 := S.orderEmbOfFin hS with hlab1
  set lab2 := Sᶜ.orderEmbOfFin (card_compl_three hS) with hlab2
  have hsplit : ∀ f : Fin 6 → ℝ, ∑ y, f y = ∑ i : Fin 3, f (lab1 i) + ∑ r : Fin 3, f (lab2 r) :=
    sum_split_triple_compl S hS
  obtain ⟨g, hcross, hnormg⟩ :=
    rankOne_cross_dyad D (⇑lab1) (⇑lab2) a m hmpos hsplit hrank hsuma
  obtain ⟨i0, hi0⟩ := exists_ne_zero_of_sum_sq_pos hmpos hsuma
  set Q : Fin 3 → Fin 3 → ℝ := fun r s => projectionOfDesign D (lab2 r) (lab2 s) with hQ
  have hsym : ∀ r s, Q r s = Q s r := fun r s => projectionOfDesign_symm D (lab2 s) (lab2 r)
  -- the eigenvector law from the entry `(lab1 i0, lab2 s)` of `P P = P`
  have heigT : ∀ s, g 0 * Q 0 s + g 1 * Q 1 s + g 2 * Q 2 s = (1 - m) * g s := by
    intro s
    have hmul := congrFun (congrFun (projectionOfDesign_mul_self D) (lab1 i0)) (lab2 s)
    rw [Matrix.mul_apply, hsplit] at hmul
    simp only [Fin.sum_univ_three, hrank, hcross] at hmul
    have hfac : a i0 * (g 0 * Q 0 s + g 1 * Q 1 s + g 2 * Q 2 s - (1 - m) * g s) = 0 := by
      simp only [hQ]
      linear_combination hmul - (a i0 * g s) * hsuma
    rcases mul_eq_zero.mp hfac with h | h
    · exact absurd h hi0
    · linarith
  have heig : ∀ r, Q r 0 * g 0 + Q r 1 * g 1 + Q r 2 * g 2 = (1 - m) * g r := by
    intro r
    rw [hsym r 0, hsym r 1, hsym r 2, ← heigT r]
    ring
  -- the square law from the entry `(lab2 r, lab2 s)` of `P P = P`
  have hsq : ∀ r s, Q r 0 * Q 0 s + Q r 1 * Q 1 s + Q r 2 * Q 2 s = Q r s - m * (g r * g s) := by
    intro r s
    have hmul := congrFun (congrFun (projectionOfDesign_mul_self D) (lab2 r)) (lab2 s)
    rw [Matrix.mul_apply, hsplit] at hmul
    have hsymc : ∀ i : Fin 3, projectionOfDesign D (lab2 r) (lab1 i)
        = projectionOfDesign D (lab1 i) (lab2 r) :=
      fun i => projectionOfDesign_symm D (lab1 i) (lab2 r)
    simp only [Fin.sum_univ_three, hsymc, hcross] at hmul
    simp only [hQ]
    linear_combination hmul - (g r * g s) * hsuma
  -- the trace law
  have htr : Q 0 0 + Q 1 1 + Q 2 2 = 3 - m := by
    have ht := trace_projectionOfDesign D
    rw [Matrix.trace, hsplit] at ht
    simp only [Matrix.diag, Fin.sum_univ_three, hrank] at ht
    simp only [hQ]
    push_cast at ht
    linarith
  have hspos : 0 < 1 - m := by linarith
  have hcore := compl_normalForm_core Q g m (1 - m) hsym hsq heig hnormg htr rfl hspos
  -- the unit vector
  set w := Real.sqrt (1 - m) with hw
  have hwpos : 0 < w := Real.sqrt_pos.mpr hspos
  have hwsq : w * w = 1 - m := Real.mul_self_sqrt hspos.le
  have hwsq2 : w ^ 2 = 1 - m := by rw [sq]; exact hwsq
  refine ⟨fun r => g r / w, ?_, ?_, ?_, ?_⟩
  · have : (g 0 / w) ^ 2 + (g 1 / w) ^ 2 + (g 2 / w) ^ 2
        = (g 0 ^ 2 + g 1 ^ 2 + g 2 ^ 2) / (w * w) := by
      field_simp
    rw [this, hnormg, hwsq, div_self (ne_of_gt hspos)]
  · intro i r
    have hne : lab1 i ≠ lab2 r := by
      intro h
      have h1 := Finset.orderEmbOfFin_mem S hS i
      have h2 := Finset.orderEmbOfFin_mem Sᶜ (card_compl_three hS) r
      rw [← hlab1] at h1
      rw [← hlab2, ← h] at h2
      exact (Finset.mem_compl.mp h2) h1
    rw [uniformGap_apply_eq, if_neg hne, sub_zero, hcross i r]
    field_simp
  · intro r
    rw [uniformGap_apply_eq, if_pos rfl]
    have := hcore r r
    simp only [hQ, ite_true] at this
    rw [this]
    field_simp
    rw [hwsq2]
    ring
  · intro r s hrs
    have hne : lab2 r ≠ lab2 s := fun h => hrs (lab2.injective h)
    rw [uniformGap_apply_eq, if_neg hne]
    have := hcore r s
    simp only [hQ, if_neg hrs] at this
    rw [this]
    field_simp
    rw [hwsq2]
    ring

/-! ## 4. The sharp margin law on the envelope, at the level of the design -/

/-- A candidate gap block at or above a level gives a triple away from `S` at or above it. -/
private theorem candidate_witness_ge (D : WeightedDesign 6 3) {S : Finset (Fin 6)}
    (hS : S.card = 3) {r s : Fin 3} (hrs : r ≠ s) (i : Fin 3) (level : ℝ)
    (hge : level ≤ (gapBlock D ![S.orderEmbOfFin hS i,
      Sᶜ.orderEmbOfFin (card_compl_three hS) r,
      Sᶜ.orderEmbOfFin (card_compl_three hS) s]).det) :
    ∃ T ∈ uniformTriples, T ≠ S ∧ level ≤ uniformTripleDet D T := by
  rw [det_gapBlock_cycle D (S.orderEmbOfFin hS i) (Sᶜ.orderEmbOfFin (card_compl_three hS) r)
    (Sᶜ.orderEmbOfFin (card_compl_three hS) s)] at hge
  refine ⟨_, mem_uniformTriples.mpr ?_, candidate_image_ne hS r s i, ?_⟩
  · rw [Finset.card_image_of_injective _ (candidate_injective hS i hrs), Finset.card_univ,
      Fintype.card_fin]
  · rw [uniformTripleDet_image_eq_det_gapBlock D (candidate_injective hS i hrs)]
    exact hge

/-- **THE SHARP MARGIN LAW ON THE ENVELOPE, AT THE LEVEL OF THE DESIGN.**  At every design whose
block `P[S]` is a dyad `a aᵀ` with `0 < m = |a|² < 1`, some triple other than `S`, in fact a
candidate that meets `S` in one atom, has a determinant at or above `(5/36)(m - 5/6)`.  The
bound is sharp on the collinear family.  The only input is the rank of `P[S]`: the normal form
of the other two blocks is `Gtz.rankOne_normalForm`. -/
theorem exists_ne_ge_envelope_level_of_rankOne (D : WeightedDesign 6 3) {S : Finset (Fin 6)}
    (hS : S.card = 3) (a : Fin 3 → ℝ) (m : ℝ) (hmpos : 0 < m) (hmlt : m < 1)
    (hrank : ∀ i j, projectionOfDesign D (S.orderEmbOfFin hS i) (S.orderEmbOfFin hS j)
      = a i * a j)
    (hsuma : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = m) :
    ∃ T ∈ uniformTriples, T ≠ S ∧ 5 / 36 * (m - 5 / 6) ≤ uniformTripleDet D T := by
  obtain ⟨n, hsumn, hcross, hdiag2, hoff2⟩ := rankOne_normalForm D hS a m hmpos hmlt hrank hsuma
  have hdiag1 : ∀ i, uniformGap D (S.orderEmbOfFin hS i) (S.orderEmbOfFin hS i) = a i ^ 2 - 1 / 6 := by
    intro i
    rw [uniformGap_apply_eq, if_pos rfl, hrank i i, sq]
  have hc : Real.sqrt (1 - m) ^ 2 = 1 - m := Real.sq_sqrt (by linarith)
  obtain ⟨i, u, hiu⟩ := exists_candidate_ge_envelope_level D (S.orderEmbOfFin hS)
    (Sᶜ.orderEmbOfFin (card_compl_three hS)) a n (Real.sqrt (1 - m)) m hdiag1 hcross hdiag2
    hoff2 hc hmpos.le hsuma hsumn
  fin_cases u
  · exact candidate_witness_ge D hS (show (1 : Fin 3) ≠ 2 by decide) i _
      (hiu 1 2 (by decide) (by decide) (by decide))
  · exact candidate_witness_ge D hS (show (0 : Fin 3) ≠ 2 by decide) i _
      (hiu 0 2 (by decide) (by decide) (by decide))
  · exact candidate_witness_ge D hS (show (0 : Fin 3) ≠ 1 by decide) i _
      (hiu 0 1 (by decide) (by decide) (by decide))

/-- **The envelope margin law as a lower bound on the second determinant.**  At a rank-one
design with `5/6 < m < 1` the largest determinant away from `S` is at least
`(5/36)(m - 5/6) > 0`.  This is V on the envelope with its sharp margin. -/
theorem exists_ne_pos_margin_of_rankOne (D : WeightedDesign 6 3) {S : Finset (Fin 6)}
    (hS : S.card = 3) (a : Fin 3 → ℝ) (m : ℝ) (hmgt : 5 / 6 < m) (hmlt : m < 1)
    (hrank : ∀ i j, projectionOfDesign D (S.orderEmbOfFin hS i) (S.orderEmbOfFin hS j)
      = a i * a j)
    (hsuma : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = m) :
    ∃ T ∈ uniformTriples, T ≠ S ∧ 0 < 5 / 36 * (m - 5 / 6)
      ∧ 5 / 36 * (m - 5 / 6) ≤ uniformTripleDet D T := by
  obtain ⟨T, hT, hne, hge⟩ :=
    exists_ne_ge_envelope_level_of_rankOne D hS a m (by linarith) hmlt hrank hsuma
  exact ⟨T, hT, hne, by nlinarith, hge⟩

/-! ## 5. The real-only step of V near the envelope -/

/-- **A nonzero real array with total zero has a positive entry.**  This is the whole
real-only content of the first-order rise of the candidate maximum off the envelope: the nine
first-order coefficients total zero, because the nine candidates total the spectral cubic. -/
theorem exists_pos_of_sum_eq_zero_of_ne_zero {ι : Type*} [Fintype ι] (f : ι → ℝ)
    (hsum : ∑ i, f i = 0) (hne : f ≠ 0) : ∃ i, 0 < f i := by
  by_contra hcon
  push Not at hcon
  apply hne
  funext i
  have hle : ∀ j ∈ (Finset.univ : Finset ι), f j ≤ 0 := fun j _ => hcon j
  have hzero := (Finset.sum_eq_zero_iff_of_nonpos hle).mp hsum i (Finset.mem_univ i)
  simpa using hzero

/-- A real vector of total zero with a nonzero entry has a positive entry. -/
theorem exists_pos_of_sum_three_eq_zero (α : Fin 3 → ℝ) (hsum : α 0 + α 1 + α 2 = 0)
    (hne : α ≠ 0) : ∃ i, 0 < α i := by
  refine exists_pos_of_sum_eq_zero_of_ne_zero α ?_ hne
  rw [Fin.sum_univ_three]
  exact hsum

/-- **THE REAL RANK-ONE GRID HAS A POSITIVE ENTRY.**  If `α` and `β` are nonzero real vectors
of total zero, some entry of the dyad `α βᵀ` is positive.  At the extremal point of the
envelope all nine candidates tie at the level, and the first-order grid off the envelope is
`c α βᵀ` with `c > 0`, `α_i = u_i w_i` and `β_r = v_r z_r` for orthonormal frame columns.  So
the candidate maximum rises at order `√μ_1`. -/
theorem exists_pos_mul_of_sum_eq_zero (α β : Fin 3 → ℝ) (hα : α 0 + α 1 + α 2 = 0)
    (hβ : β 0 + β 1 + β 2 = 0) (hα0 : α ≠ 0) (hβ0 : β ≠ 0) : ∃ i r, 0 < α i * β r := by
  obtain ⟨i, hi⟩ := exists_pos_of_sum_three_eq_zero α hα hα0
  obtain ⟨r, hr⟩ := exists_pos_of_sum_three_eq_zero β hβ hβ0
  exact ⟨i, r, mul_pos hi hr⟩

/-- **THE ZERO-SUM LAW OF THE FIRST-ORDER GRID.**  The grid `α βᵀ` of two vectors of total zero
has every row total and every column total zero. -/
theorem sum_mul_eq_zero_of_sum_eq_zero (α β : Fin 3 → ℝ) (hα : α 0 + α 1 + α 2 = 0) (r : Fin 3) :
    α 0 * β r + α 1 * β r + α 2 * β r = 0 := by
  linear_combination β r * hα

/-- **THE COMPLEX GRID CAN VANISH.**  Over the complex numbers the first-order grid is the real
part `Re(α_i β_r)`.  With `α = (1, -1, 0)` and `β = (i, -i, 0)` both factors are nonzero with
total zero, and every one of the nine real parts is zero.  So the first-order rise of the
candidate maximum, which is automatic over `ℝ`, can be absent over `ℂ`, and the second order
decides there.  This is the real-only step of V near its envelope. -/
theorem exists_complex_zeroSum_re_mul_eq_zero :
    ∃ α β : Fin 3 → ℂ, α 0 + α 1 + α 2 = 0 ∧ β 0 + β 1 + β 2 = 0 ∧ α ≠ 0 ∧ β ≠ 0
      ∧ ∀ i r, (α i * β r).re = 0 := by
  refine ⟨![1, -1, 0], ![Complex.I, -Complex.I, 0], by simp, by simp, ?_, ?_, ?_⟩
  · intro h
    have := congrFun h 0
    simp at this
  · intro h
    have := congrFun h 0
    simp at this
  · intro i r
    fin_cases i <;> fin_cases r <;> simp

/-- The conjugate form of the complex grid vanishes too: `Re(α_i conj(β_r)) = 0` at the same
pair.  The Hermitian first-order grid has this form. -/
theorem exists_complex_zeroSum_re_mul_conj_eq_zero :
    ∃ α β : Fin 3 → ℂ, α 0 + α 1 + α 2 = 0 ∧ β 0 + β 1 + β 2 = 0 ∧ α ≠ 0 ∧ β ≠ 0
      ∧ ∀ i r, (α i * (starRingEnd ℂ) (β r)).re = 0 := by
  refine ⟨![1, -1, 0], ![Complex.I, -Complex.I, 0], by simp, by simp, ?_, ?_, ?_⟩
  · intro h
    have := congrFun h 0
    simp at this
  · intro h
    have := congrFun h 0
    simp at this
  · intro i r
    fin_cases i <;> fin_cases r <;> simp

/-! ## 6. The rotation rate of a weak dominator -/

/-- **THE ROTATION RATE OF A WEAK DOMINATOR, AT EVERY WEIGHT.**  Let `E` be a vector supported
on a subset `S` with `(P E)_c = t_c E_c` at every `c ∈ S`, that is a kernel vector of the gap
block `P[S] - diag t_S`.  Then the cross part of `P E` has squared norm
`Σ_{c ∉ S} (P E)_c² = Σ_{c ∈ S} t_c (1 - t_c) E_c²`.

This is the first-order rate of the rotation `dP = [X, P]` whose only block is
`X[S, Sᶜ] = -P[S, Sᶜ]`: along it `d/dε (Eᵀ K[S] E) = -2 Σ_{c ∉ S} (P E)_c²`, which is strictly
negative on the whole kernel.  So every weak dominator can be destroyed at first order by one
chart rotation, at fixed weights, in either field.  The proof is `P P = P` and the symmetry of
`P`: `E·(P E) = |P E|²`, split along `S` and `Sᶜ`. -/
theorem sum_compl_sq_mulVec_of_kernel {m k : ℕ} (D : WeightedDesign m k) (S : Finset (Fin m))
    (E : Fin m → ℝ) (hsupp : ∀ c, c ∉ S → E c = 0)
    (hker : ∀ c ∈ S, (projectionOfDesign D *ᵥ E) c = D.weight c * E c) :
    ∑ c ∈ Sᶜ, ((projectionOfDesign D *ᵥ E) c) ^ 2
      = ∑ c ∈ S, D.weight c * (1 - D.weight c) * E c ^ 2 := by
  set P := projectionOfDesign D with hP
  have hidem : P * P = P := projectionOfDesign_mul_self D
  have hsymm : Pᵀ = P := projectionOfDesign_transpose D
  -- `E ⬝ (P E) = (P E) ⬝ (P E)`
  have hquad : E ⬝ᵥ (P *ᵥ E) = (P *ᵥ E) ⬝ᵥ (P *ᵥ E) := by
    have h1 : P *ᵥ E = P *ᵥ (P *ᵥ E) := by rw [Matrix.mulVec_mulVec, hidem]
    conv_lhs => rw [h1]
    rw [Matrix.dotProduct_mulVec]
    congr 1
    rw [← Matrix.mulVec_transpose, hsymm]
  -- split both sides along `S` and `Sᶜ`
  have hleft : E ⬝ᵥ (P *ᵥ E) = ∑ c ∈ S, D.weight c * E c ^ 2 := by
    rw [dotProduct, ← Finset.sum_add_sum_compl S]
    have hzero : ∑ c ∈ Sᶜ, E c * (P *ᵥ E) c = 0 :=
      Finset.sum_eq_zero fun c hc => by rw [hsupp c (Finset.mem_compl.mp hc), zero_mul]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [hker c hc]
    ring
  have hright : (P *ᵥ E) ⬝ᵥ (P *ᵥ E)
      = ∑ c ∈ S, D.weight c ^ 2 * E c ^ 2 + ∑ c ∈ Sᶜ, ((P *ᵥ E) c) ^ 2 := by
    rw [dotProduct, ← Finset.sum_add_sum_compl S]
    congr 1
    · refine Finset.sum_congr rfl fun c hc => ?_
      rw [hker c hc]
      ring
    · exact Finset.sum_congr rfl fun c _ => by ring
  have htotal : ∑ c ∈ Sᶜ, ((P *ᵥ E) c) ^ 2
      = ∑ c ∈ S, D.weight c * E c ^ 2 - ∑ c ∈ S, D.weight c ^ 2 * E c ^ 2 := by
    linarith [hquad, hleft, hright]
  rw [htotal, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun c _ => by ring

/-- **The uniform rotation rate is `5/36`.**  At the uniform weight `1/6` the cross norm of a
kernel vector of `K[S]` is `(5/36) |E|²`, so the rotation lowers `Eᵀ K[S] E` at the rate
`-(5/18) |E|²` for every kernel vector, independent of the chart.  Verified at 256 bits at all
ten weak dominators of tie C (`logs/si4_rotation.log`). -/
theorem sum_compl_sq_mulVec_of_kernel_uniform (D : WeightedDesign 6 3)
    (huniform : ∀ c, D.weight c = 1 / 6) (S : Finset (Fin 6)) (E : Fin 6 → ℝ)
    (hsupp : ∀ c, c ∉ S → E c = 0)
    (hker : ∀ c ∈ S, (projectionOfDesign D *ᵥ E) c = 1 / 6 * E c) :
    ∑ c ∈ Sᶜ, ((projectionOfDesign D *ᵥ E) c) ^ 2 = 5 / 36 * ∑ c ∈ S, E c ^ 2 := by
  rw [sum_compl_sq_mulVec_of_kernel D S E hsupp fun c hc => by rw [huniform c]; exact hker c hc,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => by rw [huniform c]; ring

/-- **The rotation rate is strictly positive.**  A nonzero kernel vector supported on `S` has a
strictly positive cross norm, because every weight lies strictly between `0` and `1` when the
design has at least two atoms. -/
theorem sum_compl_sq_mulVec_pos_of_kernel {m k : ℕ} (D : WeightedDesign m k) (S : Finset (Fin m))
    (E : Fin m → ℝ) (hsupp : ∀ c, c ∉ S → E c = 0)
    (hker : ∀ c ∈ S, (projectionOfDesign D *ᵥ E) c = D.weight c * E c)
    (hlt : ∀ c, D.weight c < 1) (hne : ∃ c ∈ S, E c ≠ 0) :
    0 < ∑ c ∈ Sᶜ, ((projectionOfDesign D *ᵥ E) c) ^ 2 := by
  rw [sum_compl_sq_mulVec_of_kernel D S E hsupp hker]
  obtain ⟨c0, hc0, hE⟩ := hne
  have hterm : ∀ c ∈ S, 0 ≤ D.weight c * (1 - D.weight c) * E c ^ 2 := fun c _ =>
    mul_nonneg (mul_nonneg (D.weight_pos c).le (by linarith [hlt c])) (sq_nonneg _)
  have hpos : 0 < D.weight c0 * (1 - D.weight c0) * E c0 ^ 2 :=
    mul_pos (mul_pos (D.weight_pos c0) (by linarith [hlt c0])) (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hE)))
  exact lt_of_lt_of_le hpos (Finset.single_le_sum hterm hc0)


/-! ## 7. The twisted collinear chart: the phase law of V in closed form -/

/-- The pattern vector `(1, 1, -2, 1, 1, -2)`: the vector `w = (1, 1, -2)/√6` on each triple, up to
the factor `√6`. -/
def twistedPattern : Fin 6 → ℂ := ![1, 1, -2, 1, 1, -2]

/-- **THE TWISTED COLLINEAR CHART.**  With `u = (1,1,1)/√3` and `w = (1,1,-2)/√6`, the blocks are
`A = m u uᵀ + e w wᵀ`, `B = 1 - m u uᵀ - e w wᵀ` and the cross block `X = s u uᵀ + (c + d i) r w wᵀ`.
Under `s² = m(1 - m)`, `r² = e(1 - e)` and `c² + d² = 1` it is a Hermitian projector of trace
three.  At `e = 0` it is the landed collinear family, and the phase `c + d i` is the twist. -/
noncomputable def twistedCollinearChart (m e s r c d : ℝ) : Matrix (Fin 6) (Fin 6) ℂ := fun x y =>
  if x.val < 3 then
    (if y.val < 3 then (m : ℂ) / 3 + (e : ℂ) * twistedPattern x * twistedPattern y / 6
      else (s : ℂ) / 3 + ((c : ℂ) + (d : ℂ) * Complex.I) * (r : ℂ) * twistedPattern x
        * twistedPattern y / 6)
  else
    (if y.val < 3 then (s : ℂ) / 3 + ((c : ℂ) - (d : ℂ) * Complex.I) * (r : ℂ) * twistedPattern x
        * twistedPattern y / 6
      else (if x = y then 1 else 0) - (m : ℂ) / 3 - (e : ℂ) * twistedPattern x * twistedPattern y / 6)

/-- The twisted collinear chart is Hermitian. -/
theorem twistedCollinearChart_conjTranspose (m e s r c d : ℝ) :
    (twistedCollinearChart m e s r c d)ᴴ = twistedCollinearChart m e s r c d := by
  ext x y
  fin_cases x <;> fin_cases y <;>
    simp [twistedCollinearChart, twistedPattern, Matrix.conjTranspose_apply] <;>
    first | ring1 | (left; ring1) | simp

/-- The trace of the twisted collinear chart is three. -/
theorem twistedCollinearChart_trace (m e s r c d : ℝ) :
    (twistedCollinearChart m e s r c d).trace = 3 := by
  simp [Matrix.trace, Fin.sum_univ_six, twistedCollinearChart, twistedPattern]
  ring

/-- **The twisted collinear chart is idempotent** under the three relations. -/
theorem twistedCollinearChart_mul_self (m e s r c d : ℝ) (hsC : (s : ℂ) ^ 2 = (m : ℂ) * (1 - (m : ℂ)))
    (hrC : (r : ℂ) ^ 2 = (e : ℂ) * (1 - (e : ℂ))) (hcdC : (c : ℂ) ^ 2 + (d : ℂ) ^ 2 = 1) :
    twistedCollinearChart m e s r c d * twistedCollinearChart m e s r c d
      = twistedCollinearChart m e s r c d := by
  ext x y
  fin_cases x <;> fin_cases y
  · simp [Matrix.mul_apply, Fin.sum_univ_six, twistedCollinearChart, twistedPattern]
    linear_combination (1/3) * hsC + ((c : ℂ)^2/6 - (d : ℂ)^2*Complex.I^2/6) * hrC + ((e : ℂ)^2*Complex.I^2/6 - (e : ℂ)*Complex.I^2/6) * hcdC + (-(c : ℂ)^2*(e : ℂ)^2/6 + (c : ℂ)^2*(e : ℂ)/6 + (e : ℂ)^2/6 - (e : ℂ)/6) * Complex.I_sq
  · simp [Matrix.mul_apply, Fin.sum_univ_six, twistedCollinearChart, twistedPattern]
    linear_combination (1/3) * hsC + ((c : ℂ)^2/6 - (d : ℂ)^2*Complex.I^2/6) * hrC + ((e : ℂ)^2*Complex.I^2/6 - (e : ℂ)*Complex.I^2/6) * hcdC + (-(c : ℂ)^2*(e : ℂ)^2/6 + (c : ℂ)^2*(e : ℂ)/6 + (e : ℂ)^2/6 - (e : ℂ)/6) * Complex.I_sq
  · simp [Matrix.mul_apply, Fin.sum_univ_six, twistedCollinearChart, twistedPattern]
    linear_combination (1/3) * hsC + (-(c : ℂ)^2/3 + (d : ℂ)^2*Complex.I^2/3) * hrC + (-(e : ℂ)^2*Complex.I^2/3 + (e : ℂ)*Complex.I^2/3) * hcdC + ((c : ℂ)^2*(e : ℂ)^2/3 - (c : ℂ)^2*(e : ℂ)/3 - (e : ℂ)^2/3 + (e : ℂ)/3) * Complex.I_sq
  · simp [Matrix.mul_apply, Fin.sum_univ_six, twistedCollinearChart, twistedPattern]
    linear_combination (0 : ℂ)
  · simp [Matrix.mul_apply, Fin.sum_univ_six, twistedCollinearChart, twistedPattern]
    linear_combination (0 : ℂ)
  · simp [Matrix.mul_apply, Fin.sum_univ_six, twistedCollinearChart, twistedPattern]
    linear_combination (0 : ℂ)
  · simp [Matrix.mul_apply, Fin.sum_univ_six, twistedCollinearChart, twistedPattern]
    linear_combination (1/3) * hsC + ((c : ℂ)^2/6 - (d : ℂ)^2*Complex.I^2/6) * hrC + ((e : ℂ)^2*Complex.I^2/6 - (e : ℂ)*Complex.I^2/6) * hcdC + (-(c : ℂ)^2*(e : ℂ)^2/6 + (c : ℂ)^2*(e : ℂ)/6 + (e : ℂ)^2/6 - (e : ℂ)/6) * Complex.I_sq
  · simp [Matrix.mul_apply, Fin.sum_univ_six, twistedCollinearChart, twistedPattern]
    linear_combination (1/3) * hsC + ((c : ℂ)^2/6 - (d : ℂ)^2*Complex.I^2/6) * hrC + ((e : ℂ)^2*Complex.I^2/6 - (e : ℂ)*Complex.I^2/6) * hcdC + (-(c : ℂ)^2*(e : ℂ)^2/6 + (c : ℂ)^2*(e : ℂ)/6 + (e : ℂ)^2/6 - (e : ℂ)/6) * Complex.I_sq
  · simp [Matrix.mul_apply, Fin.sum_univ_six, twistedCollinearChart, twistedPattern]
    linear_combination (1/3) * hsC + (-(c : ℂ)^2/3 + (d : ℂ)^2*Complex.I^2/3) * hrC + (-(e : ℂ)^2*Complex.I^2/3 + (e : ℂ)*Complex.I^2/3) * hcdC + ((c : ℂ)^2*(e : ℂ)^2/3 - (c : ℂ)^2*(e : ℂ)/3 - (e : ℂ)^2/3 + (e : ℂ)/3) * Complex.I_sq
  · simp [Matrix.mul_apply, Fin.sum_univ_six, twistedCollinearChart, twistedPattern]
    linear_combination (0 : ℂ)
  · simp [Matrix.mul_apply, Fin.sum_univ_six, twistedCollinearChart, twistedPattern]
    linear_combination (0 : ℂ)
  · simp [Matrix.mul_apply, Fin.sum_univ_six, twistedCollinearChart, twistedPattern]
    linear_combination (0 : ℂ)
  · simp [Matrix.mul_apply, Fin.sum_univ_six, twistedCollinearChart, twistedPattern]
    linear_combination (1/3) * hsC + (-(c : ℂ)^2/3 + (d : ℂ)^2*Complex.I^2/3) * hrC + (-(e : ℂ)^2*Complex.I^2/3 + (e : ℂ)*Complex.I^2/3) * hcdC + ((c : ℂ)^2*(e : ℂ)^2/3 - (c : ℂ)^2*(e : ℂ)/3 - (e : ℂ)^2/3 + (e : ℂ)/3) * Complex.I_sq
  · simp [Matrix.mul_apply, Fin.sum_univ_six, twistedCollinearChart, twistedPattern]
    linear_combination (1/3) * hsC + (-(c : ℂ)^2/3 + (d : ℂ)^2*Complex.I^2/3) * hrC + (-(e : ℂ)^2*Complex.I^2/3 + (e : ℂ)*Complex.I^2/3) * hcdC + ((c : ℂ)^2*(e : ℂ)^2/3 - (c : ℂ)^2*(e : ℂ)/3 - (e : ℂ)^2/3 + (e : ℂ)/3) * Complex.I_sq
  · simp [Matrix.mul_apply, Fin.sum_univ_six, twistedCollinearChart, twistedPattern]
    linear_combination (1/3) * hsC + (2*(c : ℂ)^2/3 - 2*(d : ℂ)^2*Complex.I^2/3) * hrC + (2*(e : ℂ)^2*Complex.I^2/3 - 2*(e : ℂ)*Complex.I^2/3) * hcdC + (-2*(c : ℂ)^2*(e : ℂ)^2/3 + 2*(c : ℂ)^2*(e : ℂ)/3 + 2*(e : ℂ)^2/3 - 2*(e : ℂ)/3) * Complex.I_sq
  · simp [Matrix.mul_apply, Fin.sum_univ_six, twistedCollinearChart, twistedPattern]
    linear_combination (0 : ℂ)
  · simp [Matrix.mul_apply, Fin.sum_univ_six, twistedCollinearChart, twistedPattern]
    linear_combination (0 : ℂ)
  · simp [Matrix.mul_apply, Fin.sum_univ_six, twistedCollinearChart, twistedPattern]
    linear_combination (0 : ℂ)
  · simp [Matrix.mul_apply, Fin.sum_univ_six, twistedCollinearChart, twistedPattern]
    linear_combination (0 : ℂ)
  · simp [Matrix.mul_apply, Fin.sum_univ_six, twistedCollinearChart, twistedPattern]
    linear_combination (0 : ℂ)
  · simp [Matrix.mul_apply, Fin.sum_univ_six, twistedCollinearChart, twistedPattern]
    linear_combination (0 : ℂ)
  · simp [Matrix.mul_apply, Fin.sum_univ_six, twistedCollinearChart, twistedPattern]
    linear_combination (1/3) * hsC + ((c : ℂ)^2/6 - (d : ℂ)^2*Complex.I^2/6) * hrC + ((e : ℂ)^2*Complex.I^2/6 - (e : ℂ)*Complex.I^2/6) * hcdC + (-(c : ℂ)^2*(e : ℂ)^2/6 + (c : ℂ)^2*(e : ℂ)/6 + (e : ℂ)^2/6 - (e : ℂ)/6) * Complex.I_sq
  · simp [Matrix.mul_apply, Fin.sum_univ_six, twistedCollinearChart, twistedPattern]
    linear_combination (1/3) * hsC + ((c : ℂ)^2/6 - (d : ℂ)^2*Complex.I^2/6) * hrC + ((e : ℂ)^2*Complex.I^2/6 - (e : ℂ)*Complex.I^2/6) * hcdC + (-(c : ℂ)^2*(e : ℂ)^2/6 + (c : ℂ)^2*(e : ℂ)/6 + (e : ℂ)^2/6 - (e : ℂ)/6) * Complex.I_sq
  · simp [Matrix.mul_apply, Fin.sum_univ_six, twistedCollinearChart, twistedPattern]
    linear_combination (1/3) * hsC + (-(c : ℂ)^2/3 + (d : ℂ)^2*Complex.I^2/3) * hrC + (-(e : ℂ)^2*Complex.I^2/3 + (e : ℂ)*Complex.I^2/3) * hcdC + ((c : ℂ)^2*(e : ℂ)^2/3 - (c : ℂ)^2*(e : ℂ)/3 - (e : ℂ)^2/3 + (e : ℂ)/3) * Complex.I_sq
  · simp [Matrix.mul_apply, Fin.sum_univ_six, twistedCollinearChart, twistedPattern]
    linear_combination (0 : ℂ)
  · simp [Matrix.mul_apply, Fin.sum_univ_six, twistedCollinearChart, twistedPattern]
    linear_combination (0 : ℂ)
  · simp [Matrix.mul_apply, Fin.sum_univ_six, twistedCollinearChart, twistedPattern]
    linear_combination (0 : ℂ)
  · simp [Matrix.mul_apply, Fin.sum_univ_six, twistedCollinearChart, twistedPattern]
    linear_combination (1/3) * hsC + ((c : ℂ)^2/6 - (d : ℂ)^2*Complex.I^2/6) * hrC + ((e : ℂ)^2*Complex.I^2/6 - (e : ℂ)*Complex.I^2/6) * hcdC + (-(c : ℂ)^2*(e : ℂ)^2/6 + (c : ℂ)^2*(e : ℂ)/6 + (e : ℂ)^2/6 - (e : ℂ)/6) * Complex.I_sq
  · simp [Matrix.mul_apply, Fin.sum_univ_six, twistedCollinearChart, twistedPattern]
    linear_combination (1/3) * hsC + ((c : ℂ)^2/6 - (d : ℂ)^2*Complex.I^2/6) * hrC + ((e : ℂ)^2*Complex.I^2/6 - (e : ℂ)*Complex.I^2/6) * hcdC + (-(c : ℂ)^2*(e : ℂ)^2/6 + (c : ℂ)^2*(e : ℂ)/6 + (e : ℂ)^2/6 - (e : ℂ)/6) * Complex.I_sq
  · simp [Matrix.mul_apply, Fin.sum_univ_six, twistedCollinearChart, twistedPattern]
    linear_combination (1/3) * hsC + (-(c : ℂ)^2/3 + (d : ℂ)^2*Complex.I^2/3) * hrC + (-(e : ℂ)^2*Complex.I^2/3 + (e : ℂ)*Complex.I^2/3) * hcdC + ((c : ℂ)^2*(e : ℂ)^2/3 - (c : ℂ)^2*(e : ℂ)/3 - (e : ℂ)^2/3 + (e : ℂ)/3) * Complex.I_sq
  · simp [Matrix.mul_apply, Fin.sum_univ_six, twistedCollinearChart, twistedPattern]
    linear_combination (0 : ℂ)
  · simp [Matrix.mul_apply, Fin.sum_univ_six, twistedCollinearChart, twistedPattern]
    linear_combination (0 : ℂ)
  · simp [Matrix.mul_apply, Fin.sum_univ_six, twistedCollinearChart, twistedPattern]
    linear_combination (0 : ℂ)
  · simp [Matrix.mul_apply, Fin.sum_univ_six, twistedCollinearChart, twistedPattern]
    linear_combination (1/3) * hsC + (-(c : ℂ)^2/3 + (d : ℂ)^2*Complex.I^2/3) * hrC + (-(e : ℂ)^2*Complex.I^2/3 + (e : ℂ)*Complex.I^2/3) * hcdC + ((c : ℂ)^2*(e : ℂ)^2/3 - (c : ℂ)^2*(e : ℂ)/3 - (e : ℂ)^2/3 + (e : ℂ)/3) * Complex.I_sq
  · simp [Matrix.mul_apply, Fin.sum_univ_six, twistedCollinearChart, twistedPattern]
    linear_combination (1/3) * hsC + (-(c : ℂ)^2/3 + (d : ℂ)^2*Complex.I^2/3) * hrC + (-(e : ℂ)^2*Complex.I^2/3 + (e : ℂ)*Complex.I^2/3) * hcdC + ((c : ℂ)^2*(e : ℂ)^2/3 - (c : ℂ)^2*(e : ℂ)/3 - (e : ℂ)^2/3 + (e : ℂ)/3) * Complex.I_sq
  · simp [Matrix.mul_apply, Fin.sum_univ_six, twistedCollinearChart, twistedPattern]
    linear_combination (1/3) * hsC + (2*(c : ℂ)^2/3 - 2*(d : ℂ)^2*Complex.I^2/3) * hrC + (2*(e : ℂ)^2*Complex.I^2/3 - 2*(e : ℂ)*Complex.I^2/3) * hcdC + (-2*(c : ℂ)^2*(e : ℂ)^2/3 + 2*(c : ℂ)^2*(e : ℂ)/3 + 2*(e : ℂ)^2/3 - 2*(e : ℂ)/3) * Complex.I_sq

/-- The triple `(0, 1, 2)` of the twisted collinear chart:
`216 D = -36*e*m + 6*e + 6*m - 1`. -/
theorem twistedCollinearChart_det_012 (m e s r c d : ℝ) (hsC : (s : ℂ) ^ 2 = (m : ℂ) * (1 - (m : ℂ)))
    (hrC : (r : ℂ) ^ 2 = (e : ℂ) * (1 - (e : ℂ))) (hcdC : (c : ℂ) ^ 2 + (d : ℂ) ^ 2 = 1) :
    216 * ((twistedCollinearChart m e s r c d - (1 / 6 : ℂ) • 1).submatrix ![0, 1, 2] ![0, 1, 2]).det
      = -36*(e : ℂ)*(m : ℂ) + 6*(e : ℂ) + 6*(m : ℂ) - 1 := by
  rw [Matrix.det_fin_three]
  simp [twistedCollinearChart, twistedPattern, Matrix.submatrix_apply, Matrix.sub_apply]
  linear_combination (0 : ℂ)

/-- The triple `(0, 1, 3)` of the twisted collinear chart:
`216 D = 8*c*r*s + 8*e*m - 9*e - 14*m + 5`. -/
theorem twistedCollinearChart_det_013 (m e s r c d : ℝ) (hsC : (s : ℂ) ^ 2 = (m : ℂ) * (1 - (m : ℂ)))
    (hrC : (r : ℂ) ^ 2 = (e : ℂ) * (1 - (e : ℂ))) (hcdC : (c : ℂ) ^ 2 + (d : ℂ) ^ 2 = 1) :
    216 * ((twistedCollinearChart m e s r c d - (1 / 6 : ℂ) • 1).submatrix ![0, 1, 3] ![0, 1, 3]).det
      = 8*(c : ℂ)*(r : ℂ)*(s : ℂ) + 8*(e : ℂ)*(m : ℂ) - 9*(e : ℂ) - 14*(m : ℂ) + 5 := by
  rw [Matrix.det_fin_three]
  simp [twistedCollinearChart, twistedPattern, Matrix.submatrix_apply, Matrix.sub_apply]
  linear_combination (8) * hsC + (2*(c : ℂ)^2 - 2*(d : ℂ)^2*Complex.I^2) * hrC + (2*(e : ℂ)^2*Complex.I^2 - 2*(e : ℂ)*Complex.I^2) * hcdC + (-2*(c : ℂ)^2*(e : ℂ)^2 + 2*(c : ℂ)^2*(e : ℂ) + 2*(e : ℂ)^2 - 2*(e : ℂ)) * Complex.I_sq

/-- The triple `(0, 1, 4)` of the twisted collinear chart:
`216 D = 8*c*r*s + 8*e*m - 9*e - 14*m + 5`. -/
theorem twistedCollinearChart_det_014 (m e s r c d : ℝ) (hsC : (s : ℂ) ^ 2 = (m : ℂ) * (1 - (m : ℂ)))
    (hrC : (r : ℂ) ^ 2 = (e : ℂ) * (1 - (e : ℂ))) (hcdC : (c : ℂ) ^ 2 + (d : ℂ) ^ 2 = 1) :
    216 * ((twistedCollinearChart m e s r c d - (1 / 6 : ℂ) • 1).submatrix ![0, 1, 4] ![0, 1, 4]).det
      = 8*(c : ℂ)*(r : ℂ)*(s : ℂ) + 8*(e : ℂ)*(m : ℂ) - 9*(e : ℂ) - 14*(m : ℂ) + 5 := by
  rw [Matrix.det_fin_three]
  simp [twistedCollinearChart, twistedPattern, Matrix.submatrix_apply, Matrix.sub_apply]
  linear_combination (8) * hsC + (2*(c : ℂ)^2 - 2*(d : ℂ)^2*Complex.I^2) * hrC + (2*(e : ℂ)^2*Complex.I^2 - 2*(e : ℂ)*Complex.I^2) * hcdC + (-2*(c : ℂ)^2*(e : ℂ)^2 + 2*(c : ℂ)^2*(e : ℂ) + 2*(e : ℂ)^2 - 2*(e : ℂ)) * Complex.I_sq

/-- The triple `(0, 1, 5)` of the twisted collinear chart:
`216 D = -16*c*r*s + 20*e*m - 6*e - 14*m + 5`. -/
theorem twistedCollinearChart_det_015 (m e s r c d : ℝ) (hsC : (s : ℂ) ^ 2 = (m : ℂ) * (1 - (m : ℂ)))
    (hrC : (r : ℂ) ^ 2 = (e : ℂ) * (1 - (e : ℂ))) (hcdC : (c : ℂ) ^ 2 + (d : ℂ) ^ 2 = 1) :
    216 * ((twistedCollinearChart m e s r c d - (1 / 6 : ℂ) • 1).submatrix ![0, 1, 5] ![0, 1, 5]).det
      = -16*(c : ℂ)*(r : ℂ)*(s : ℂ) + 20*(e : ℂ)*(m : ℂ) - 6*(e : ℂ) - 14*(m : ℂ) + 5 := by
  rw [Matrix.det_fin_three]
  simp [twistedCollinearChart, twistedPattern, Matrix.submatrix_apply, Matrix.sub_apply]
  linear_combination (8) * hsC + (8*(c : ℂ)^2 - 8*(d : ℂ)^2*Complex.I^2) * hrC + (8*(e : ℂ)^2*Complex.I^2 - 8*(e : ℂ)*Complex.I^2) * hcdC + (-8*(c : ℂ)^2*(e : ℂ)^2 + 8*(c : ℂ)^2*(e : ℂ) + 8*(e : ℂ)^2 - 8*(e : ℂ)) * Complex.I_sq

/-- The triple `(0, 2, 3)` of the twisted collinear chart:
`216 D = -4*c*r*s + 50*e*m - 21*e - 14*m + 5`. -/
theorem twistedCollinearChart_det_023 (m e s r c d : ℝ) (hsC : (s : ℂ) ^ 2 = (m : ℂ) * (1 - (m : ℂ)))
    (hrC : (r : ℂ) ^ 2 = (e : ℂ) * (1 - (e : ℂ))) (hcdC : (c : ℂ) ^ 2 + (d : ℂ) ^ 2 = 1) :
    216 * ((twistedCollinearChart m e s r c d - (1 / 6 : ℂ) • 1).submatrix ![0, 2, 3] ![0, 2, 3]).det
      = -4*(c : ℂ)*(r : ℂ)*(s : ℂ) + 50*(e : ℂ)*(m : ℂ) - 21*(e : ℂ) - 14*(m : ℂ) + 5 := by
  rw [Matrix.det_fin_three]
  simp [twistedCollinearChart, twistedPattern, Matrix.submatrix_apply, Matrix.sub_apply]
  linear_combination (8 - 36*(e : ℂ)) * hsC + (-18*(c : ℂ)^2*(m : ℂ) + 5*(c : ℂ)^2 + 18*(d : ℂ)^2*Complex.I^2*(m : ℂ) - 5*(d : ℂ)^2*Complex.I^2) * hrC + (-18*(e : ℂ)^2*Complex.I^2*(m : ℂ) + 5*(e : ℂ)^2*Complex.I^2 + 18*(e : ℂ)*Complex.I^2*(m : ℂ) - 5*(e : ℂ)*Complex.I^2) * hcdC + (18*(c : ℂ)^2*(e : ℂ)^2*(m : ℂ) - 5*(c : ℂ)^2*(e : ℂ)^2 - 18*(c : ℂ)^2*(e : ℂ)*(m : ℂ) + 5*(c : ℂ)^2*(e : ℂ) - 18*(e : ℂ)^2*(m : ℂ) + 5*(e : ℂ)^2 + 18*(e : ℂ)*(m : ℂ) - 5*(e : ℂ)) * Complex.I_sq

/-- The triple `(0, 2, 4)` of the twisted collinear chart:
`216 D = -4*c*r*s + 50*e*m - 21*e - 14*m + 5`. -/
theorem twistedCollinearChart_det_024 (m e s r c d : ℝ) (hsC : (s : ℂ) ^ 2 = (m : ℂ) * (1 - (m : ℂ)))
    (hrC : (r : ℂ) ^ 2 = (e : ℂ) * (1 - (e : ℂ))) (hcdC : (c : ℂ) ^ 2 + (d : ℂ) ^ 2 = 1) :
    216 * ((twistedCollinearChart m e s r c d - (1 / 6 : ℂ) • 1).submatrix ![0, 2, 4] ![0, 2, 4]).det
      = -4*(c : ℂ)*(r : ℂ)*(s : ℂ) + 50*(e : ℂ)*(m : ℂ) - 21*(e : ℂ) - 14*(m : ℂ) + 5 := by
  rw [Matrix.det_fin_three]
  simp [twistedCollinearChart, twistedPattern, Matrix.submatrix_apply, Matrix.sub_apply]
  linear_combination (8 - 36*(e : ℂ)) * hsC + (-18*(c : ℂ)^2*(m : ℂ) + 5*(c : ℂ)^2 + 18*(d : ℂ)^2*Complex.I^2*(m : ℂ) - 5*(d : ℂ)^2*Complex.I^2) * hrC + (-18*(e : ℂ)^2*Complex.I^2*(m : ℂ) + 5*(e : ℂ)^2*Complex.I^2 + 18*(e : ℂ)*Complex.I^2*(m : ℂ) - 5*(e : ℂ)*Complex.I^2) * hcdC + (18*(c : ℂ)^2*(e : ℂ)^2*(m : ℂ) - 5*(c : ℂ)^2*(e : ℂ)^2 - 18*(c : ℂ)^2*(e : ℂ)*(m : ℂ) + 5*(c : ℂ)^2*(e : ℂ) - 18*(e : ℂ)^2*(m : ℂ) + 5*(e : ℂ)^2 + 18*(e : ℂ)*(m : ℂ) - 5*(e : ℂ)) * Complex.I_sq

/-- The triple `(0, 2, 5)` of the twisted collinear chart:
`216 D = 8*c*r*s + 8*e*m - 9*e - 14*m + 5`. -/
theorem twistedCollinearChart_det_025 (m e s r c d : ℝ) (hsC : (s : ℂ) ^ 2 = (m : ℂ) * (1 - (m : ℂ)))
    (hrC : (r : ℂ) ^ 2 = (e : ℂ) * (1 - (e : ℂ))) (hcdC : (c : ℂ) ^ 2 + (d : ℂ) ^ 2 = 1) :
    216 * ((twistedCollinearChart m e s r c d - (1 / 6 : ℂ) • 1).submatrix ![0, 2, 5] ![0, 2, 5]).det
      = 8*(c : ℂ)*(r : ℂ)*(s : ℂ) + 8*(e : ℂ)*(m : ℂ) - 9*(e : ℂ) - 14*(m : ℂ) + 5 := by
  rw [Matrix.det_fin_three]
  simp [twistedCollinearChart, twistedPattern, Matrix.submatrix_apply, Matrix.sub_apply]
  linear_combination (8 - 36*(e : ℂ)) * hsC + (-72*(c : ℂ)^2*(m : ℂ) + 20*(c : ℂ)^2 + 72*(d : ℂ)^2*Complex.I^2*(m : ℂ) - 20*(d : ℂ)^2*Complex.I^2) * hrC + (-72*(e : ℂ)^2*Complex.I^2*(m : ℂ) + 20*(e : ℂ)^2*Complex.I^2 + 72*(e : ℂ)*Complex.I^2*(m : ℂ) - 20*(e : ℂ)*Complex.I^2) * hcdC + (72*(c : ℂ)^2*(e : ℂ)^2*(m : ℂ) - 20*(c : ℂ)^2*(e : ℂ)^2 - 72*(c : ℂ)^2*(e : ℂ)*(m : ℂ) + 20*(c : ℂ)^2*(e : ℂ) - 72*(e : ℂ)^2*(m : ℂ) + 20*(e : ℂ)^2 + 72*(e : ℂ)*(m : ℂ) - 20*(e : ℂ)) * Complex.I_sq

/-- The triple `(0, 3, 4)` of the twisted collinear chart:
`216 D = -40*c*r*s - 40*e*m + 25*e + 30*m - 25`. -/
theorem twistedCollinearChart_det_034 (m e s r c d : ℝ) (hsC : (s : ℂ) ^ 2 = (m : ℂ) * (1 - (m : ℂ)))
    (hrC : (r : ℂ) ^ 2 = (e : ℂ) * (1 - (e : ℂ))) (hcdC : (c : ℂ) ^ 2 + (d : ℂ) ^ 2 = 1) :
    216 * ((twistedCollinearChart m e s r c d - (1 / 6 : ℂ) • 1).submatrix ![0, 3, 4] ![0, 3, 4]).det
      = -40*(c : ℂ)*(r : ℂ)*(s : ℂ) - 40*(e : ℂ)*(m : ℂ) + 25*(e : ℂ) + 30*(m : ℂ) - 25 := by
  rw [Matrix.det_fin_three]
  simp [twistedCollinearChart, twistedPattern, Matrix.submatrix_apply, Matrix.sub_apply]
  linear_combination (-40) * hsC + (-10*(c : ℂ)^2 + 10*(d : ℂ)^2*Complex.I^2) * hrC + (-10*(e : ℂ)^2*Complex.I^2 + 10*(e : ℂ)*Complex.I^2) * hcdC + (10*(c : ℂ)^2*(e : ℂ)^2 - 10*(c : ℂ)^2*(e : ℂ) - 10*(e : ℂ)^2 + 10*(e : ℂ)) * Complex.I_sq

/-- The triple `(0, 3, 5)` of the twisted collinear chart:
`216 D = 20*c*r*s - 34*e*m + 25*e + 30*m - 25`. -/
theorem twistedCollinearChart_det_035 (m e s r c d : ℝ) (hsC : (s : ℂ) ^ 2 = (m : ℂ) * (1 - (m : ℂ)))
    (hrC : (r : ℂ) ^ 2 = (e : ℂ) * (1 - (e : ℂ))) (hcdC : (c : ℂ) ^ 2 + (d : ℂ) ^ 2 = 1) :
    216 * ((twistedCollinearChart m e s r c d - (1 / 6 : ℂ) • 1).submatrix ![0, 3, 5] ![0, 3, 5]).det
      = 20*(c : ℂ)*(r : ℂ)*(s : ℂ) - 34*(e : ℂ)*(m : ℂ) + 25*(e : ℂ) + 30*(m : ℂ) - 25 := by
  rw [Matrix.det_fin_three]
  simp [twistedCollinearChart, twistedPattern, Matrix.submatrix_apply, Matrix.sub_apply]
  linear_combination (36*(e : ℂ) - 40) * hsC + (18*(c : ℂ)^2*(m : ℂ) - 25*(c : ℂ)^2 - 18*(d : ℂ)^2*Complex.I^2*(m : ℂ) + 25*(d : ℂ)^2*Complex.I^2) * hrC + (18*(e : ℂ)^2*Complex.I^2*(m : ℂ) - 25*(e : ℂ)^2*Complex.I^2 - 18*(e : ℂ)*Complex.I^2*(m : ℂ) + 25*(e : ℂ)*Complex.I^2) * hcdC + (-18*(c : ℂ)^2*(e : ℂ)^2*(m : ℂ) + 25*(c : ℂ)^2*(e : ℂ)^2 + 18*(c : ℂ)^2*(e : ℂ)*(m : ℂ) - 25*(c : ℂ)^2*(e : ℂ) + 18*(e : ℂ)^2*(m : ℂ) - 25*(e : ℂ)^2 - 18*(e : ℂ)*(m : ℂ) + 25*(e : ℂ)) * Complex.I_sq

/-- The triple `(0, 4, 5)` of the twisted collinear chart:
`216 D = 20*c*r*s - 34*e*m + 25*e + 30*m - 25`. -/
theorem twistedCollinearChart_det_045 (m e s r c d : ℝ) (hsC : (s : ℂ) ^ 2 = (m : ℂ) * (1 - (m : ℂ)))
    (hrC : (r : ℂ) ^ 2 = (e : ℂ) * (1 - (e : ℂ))) (hcdC : (c : ℂ) ^ 2 + (d : ℂ) ^ 2 = 1) :
    216 * ((twistedCollinearChart m e s r c d - (1 / 6 : ℂ) • 1).submatrix ![0, 4, 5] ![0, 4, 5]).det
      = 20*(c : ℂ)*(r : ℂ)*(s : ℂ) - 34*(e : ℂ)*(m : ℂ) + 25*(e : ℂ) + 30*(m : ℂ) - 25 := by
  rw [Matrix.det_fin_three]
  simp [twistedCollinearChart, twistedPattern, Matrix.submatrix_apply, Matrix.sub_apply]
  linear_combination (36*(e : ℂ) - 40) * hsC + (18*(c : ℂ)^2*(m : ℂ) - 25*(c : ℂ)^2 - 18*(d : ℂ)^2*Complex.I^2*(m : ℂ) + 25*(d : ℂ)^2*Complex.I^2) * hrC + (18*(e : ℂ)^2*Complex.I^2*(m : ℂ) - 25*(e : ℂ)^2*Complex.I^2 - 18*(e : ℂ)*Complex.I^2*(m : ℂ) + 25*(e : ℂ)*Complex.I^2) * hcdC + (-18*(c : ℂ)^2*(e : ℂ)^2*(m : ℂ) + 25*(c : ℂ)^2*(e : ℂ)^2 + 18*(c : ℂ)^2*(e : ℂ)*(m : ℂ) - 25*(c : ℂ)^2*(e : ℂ) + 18*(e : ℂ)^2*(m : ℂ) - 25*(e : ℂ)^2 - 18*(e : ℂ)*(m : ℂ) + 25*(e : ℂ)) * Complex.I_sq

/-- The triple `(1, 2, 3)` of the twisted collinear chart:
`216 D = -4*c*r*s + 50*e*m - 21*e - 14*m + 5`. -/
theorem twistedCollinearChart_det_123 (m e s r c d : ℝ) (hsC : (s : ℂ) ^ 2 = (m : ℂ) * (1 - (m : ℂ)))
    (hrC : (r : ℂ) ^ 2 = (e : ℂ) * (1 - (e : ℂ))) (hcdC : (c : ℂ) ^ 2 + (d : ℂ) ^ 2 = 1) :
    216 * ((twistedCollinearChart m e s r c d - (1 / 6 : ℂ) • 1).submatrix ![1, 2, 3] ![1, 2, 3]).det
      = -4*(c : ℂ)*(r : ℂ)*(s : ℂ) + 50*(e : ℂ)*(m : ℂ) - 21*(e : ℂ) - 14*(m : ℂ) + 5 := by
  rw [Matrix.det_fin_three]
  simp [twistedCollinearChart, twistedPattern, Matrix.submatrix_apply, Matrix.sub_apply]
  linear_combination (8 - 36*(e : ℂ)) * hsC + (-18*(c : ℂ)^2*(m : ℂ) + 5*(c : ℂ)^2 + 18*(d : ℂ)^2*Complex.I^2*(m : ℂ) - 5*(d : ℂ)^2*Complex.I^2) * hrC + (-18*(e : ℂ)^2*Complex.I^2*(m : ℂ) + 5*(e : ℂ)^2*Complex.I^2 + 18*(e : ℂ)*Complex.I^2*(m : ℂ) - 5*(e : ℂ)*Complex.I^2) * hcdC + (18*(c : ℂ)^2*(e : ℂ)^2*(m : ℂ) - 5*(c : ℂ)^2*(e : ℂ)^2 - 18*(c : ℂ)^2*(e : ℂ)*(m : ℂ) + 5*(c : ℂ)^2*(e : ℂ) - 18*(e : ℂ)^2*(m : ℂ) + 5*(e : ℂ)^2 + 18*(e : ℂ)*(m : ℂ) - 5*(e : ℂ)) * Complex.I_sq

/-- The triple `(1, 2, 4)` of the twisted collinear chart:
`216 D = -4*c*r*s + 50*e*m - 21*e - 14*m + 5`. -/
theorem twistedCollinearChart_det_124 (m e s r c d : ℝ) (hsC : (s : ℂ) ^ 2 = (m : ℂ) * (1 - (m : ℂ)))
    (hrC : (r : ℂ) ^ 2 = (e : ℂ) * (1 - (e : ℂ))) (hcdC : (c : ℂ) ^ 2 + (d : ℂ) ^ 2 = 1) :
    216 * ((twistedCollinearChart m e s r c d - (1 / 6 : ℂ) • 1).submatrix ![1, 2, 4] ![1, 2, 4]).det
      = -4*(c : ℂ)*(r : ℂ)*(s : ℂ) + 50*(e : ℂ)*(m : ℂ) - 21*(e : ℂ) - 14*(m : ℂ) + 5 := by
  rw [Matrix.det_fin_three]
  simp [twistedCollinearChart, twistedPattern, Matrix.submatrix_apply, Matrix.sub_apply]
  linear_combination (8 - 36*(e : ℂ)) * hsC + (-18*(c : ℂ)^2*(m : ℂ) + 5*(c : ℂ)^2 + 18*(d : ℂ)^2*Complex.I^2*(m : ℂ) - 5*(d : ℂ)^2*Complex.I^2) * hrC + (-18*(e : ℂ)^2*Complex.I^2*(m : ℂ) + 5*(e : ℂ)^2*Complex.I^2 + 18*(e : ℂ)*Complex.I^2*(m : ℂ) - 5*(e : ℂ)*Complex.I^2) * hcdC + (18*(c : ℂ)^2*(e : ℂ)^2*(m : ℂ) - 5*(c : ℂ)^2*(e : ℂ)^2 - 18*(c : ℂ)^2*(e : ℂ)*(m : ℂ) + 5*(c : ℂ)^2*(e : ℂ) - 18*(e : ℂ)^2*(m : ℂ) + 5*(e : ℂ)^2 + 18*(e : ℂ)*(m : ℂ) - 5*(e : ℂ)) * Complex.I_sq

/-- The triple `(1, 2, 5)` of the twisted collinear chart:
`216 D = 8*c*r*s + 8*e*m - 9*e - 14*m + 5`. -/
theorem twistedCollinearChart_det_125 (m e s r c d : ℝ) (hsC : (s : ℂ) ^ 2 = (m : ℂ) * (1 - (m : ℂ)))
    (hrC : (r : ℂ) ^ 2 = (e : ℂ) * (1 - (e : ℂ))) (hcdC : (c : ℂ) ^ 2 + (d : ℂ) ^ 2 = 1) :
    216 * ((twistedCollinearChart m e s r c d - (1 / 6 : ℂ) • 1).submatrix ![1, 2, 5] ![1, 2, 5]).det
      = 8*(c : ℂ)*(r : ℂ)*(s : ℂ) + 8*(e : ℂ)*(m : ℂ) - 9*(e : ℂ) - 14*(m : ℂ) + 5 := by
  rw [Matrix.det_fin_three]
  simp [twistedCollinearChart, twistedPattern, Matrix.submatrix_apply, Matrix.sub_apply]
  linear_combination (8 - 36*(e : ℂ)) * hsC + (-72*(c : ℂ)^2*(m : ℂ) + 20*(c : ℂ)^2 + 72*(d : ℂ)^2*Complex.I^2*(m : ℂ) - 20*(d : ℂ)^2*Complex.I^2) * hrC + (-72*(e : ℂ)^2*Complex.I^2*(m : ℂ) + 20*(e : ℂ)^2*Complex.I^2 + 72*(e : ℂ)*Complex.I^2*(m : ℂ) - 20*(e : ℂ)*Complex.I^2) * hcdC + (72*(c : ℂ)^2*(e : ℂ)^2*(m : ℂ) - 20*(c : ℂ)^2*(e : ℂ)^2 - 72*(c : ℂ)^2*(e : ℂ)*(m : ℂ) + 20*(c : ℂ)^2*(e : ℂ) - 72*(e : ℂ)^2*(m : ℂ) + 20*(e : ℂ)^2 + 72*(e : ℂ)*(m : ℂ) - 20*(e : ℂ)) * Complex.I_sq

/-- The triple `(1, 3, 4)` of the twisted collinear chart:
`216 D = -40*c*r*s - 40*e*m + 25*e + 30*m - 25`. -/
theorem twistedCollinearChart_det_134 (m e s r c d : ℝ) (hsC : (s : ℂ) ^ 2 = (m : ℂ) * (1 - (m : ℂ)))
    (hrC : (r : ℂ) ^ 2 = (e : ℂ) * (1 - (e : ℂ))) (hcdC : (c : ℂ) ^ 2 + (d : ℂ) ^ 2 = 1) :
    216 * ((twistedCollinearChart m e s r c d - (1 / 6 : ℂ) • 1).submatrix ![1, 3, 4] ![1, 3, 4]).det
      = -40*(c : ℂ)*(r : ℂ)*(s : ℂ) - 40*(e : ℂ)*(m : ℂ) + 25*(e : ℂ) + 30*(m : ℂ) - 25 := by
  rw [Matrix.det_fin_three]
  simp [twistedCollinearChart, twistedPattern, Matrix.submatrix_apply, Matrix.sub_apply]
  linear_combination (-40) * hsC + (-10*(c : ℂ)^2 + 10*(d : ℂ)^2*Complex.I^2) * hrC + (-10*(e : ℂ)^2*Complex.I^2 + 10*(e : ℂ)*Complex.I^2) * hcdC + (10*(c : ℂ)^2*(e : ℂ)^2 - 10*(c : ℂ)^2*(e : ℂ) - 10*(e : ℂ)^2 + 10*(e : ℂ)) * Complex.I_sq

/-- The triple `(1, 3, 5)` of the twisted collinear chart:
`216 D = 20*c*r*s - 34*e*m + 25*e + 30*m - 25`. -/
theorem twistedCollinearChart_det_135 (m e s r c d : ℝ) (hsC : (s : ℂ) ^ 2 = (m : ℂ) * (1 - (m : ℂ)))
    (hrC : (r : ℂ) ^ 2 = (e : ℂ) * (1 - (e : ℂ))) (hcdC : (c : ℂ) ^ 2 + (d : ℂ) ^ 2 = 1) :
    216 * ((twistedCollinearChart m e s r c d - (1 / 6 : ℂ) • 1).submatrix ![1, 3, 5] ![1, 3, 5]).det
      = 20*(c : ℂ)*(r : ℂ)*(s : ℂ) - 34*(e : ℂ)*(m : ℂ) + 25*(e : ℂ) + 30*(m : ℂ) - 25 := by
  rw [Matrix.det_fin_three]
  simp [twistedCollinearChart, twistedPattern, Matrix.submatrix_apply, Matrix.sub_apply]
  linear_combination (36*(e : ℂ) - 40) * hsC + (18*(c : ℂ)^2*(m : ℂ) - 25*(c : ℂ)^2 - 18*(d : ℂ)^2*Complex.I^2*(m : ℂ) + 25*(d : ℂ)^2*Complex.I^2) * hrC + (18*(e : ℂ)^2*Complex.I^2*(m : ℂ) - 25*(e : ℂ)^2*Complex.I^2 - 18*(e : ℂ)*Complex.I^2*(m : ℂ) + 25*(e : ℂ)*Complex.I^2) * hcdC + (-18*(c : ℂ)^2*(e : ℂ)^2*(m : ℂ) + 25*(c : ℂ)^2*(e : ℂ)^2 + 18*(c : ℂ)^2*(e : ℂ)*(m : ℂ) - 25*(c : ℂ)^2*(e : ℂ) + 18*(e : ℂ)^2*(m : ℂ) - 25*(e : ℂ)^2 - 18*(e : ℂ)*(m : ℂ) + 25*(e : ℂ)) * Complex.I_sq

/-- The triple `(1, 4, 5)` of the twisted collinear chart:
`216 D = 20*c*r*s - 34*e*m + 25*e + 30*m - 25`. -/
theorem twistedCollinearChart_det_145 (m e s r c d : ℝ) (hsC : (s : ℂ) ^ 2 = (m : ℂ) * (1 - (m : ℂ)))
    (hrC : (r : ℂ) ^ 2 = (e : ℂ) * (1 - (e : ℂ))) (hcdC : (c : ℂ) ^ 2 + (d : ℂ) ^ 2 = 1) :
    216 * ((twistedCollinearChart m e s r c d - (1 / 6 : ℂ) • 1).submatrix ![1, 4, 5] ![1, 4, 5]).det
      = 20*(c : ℂ)*(r : ℂ)*(s : ℂ) - 34*(e : ℂ)*(m : ℂ) + 25*(e : ℂ) + 30*(m : ℂ) - 25 := by
  rw [Matrix.det_fin_three]
  simp [twistedCollinearChart, twistedPattern, Matrix.submatrix_apply, Matrix.sub_apply]
  linear_combination (36*(e : ℂ) - 40) * hsC + (18*(c : ℂ)^2*(m : ℂ) - 25*(c : ℂ)^2 - 18*(d : ℂ)^2*Complex.I^2*(m : ℂ) + 25*(d : ℂ)^2*Complex.I^2) * hrC + (18*(e : ℂ)^2*Complex.I^2*(m : ℂ) - 25*(e : ℂ)^2*Complex.I^2 - 18*(e : ℂ)*Complex.I^2*(m : ℂ) + 25*(e : ℂ)*Complex.I^2) * hcdC + (-18*(c : ℂ)^2*(e : ℂ)^2*(m : ℂ) + 25*(c : ℂ)^2*(e : ℂ)^2 + 18*(c : ℂ)^2*(e : ℂ)*(m : ℂ) - 25*(c : ℂ)^2*(e : ℂ) + 18*(e : ℂ)^2*(m : ℂ) - 25*(e : ℂ)^2 - 18*(e : ℂ)*(m : ℂ) + 25*(e : ℂ)) * Complex.I_sq

/-- The triple `(2, 3, 4)` of the twisted collinear chart:
`216 D = 80*c*r*s - 100*e*m + 70*e + 30*m - 25`. -/
theorem twistedCollinearChart_det_234 (m e s r c d : ℝ) (hsC : (s : ℂ) ^ 2 = (m : ℂ) * (1 - (m : ℂ)))
    (hrC : (r : ℂ) ^ 2 = (e : ℂ) * (1 - (e : ℂ))) (hcdC : (c : ℂ) ^ 2 + (d : ℂ) ^ 2 = 1) :
    216 * ((twistedCollinearChart m e s r c d - (1 / 6 : ℂ) • 1).submatrix ![2, 3, 4] ![2, 3, 4]).det
      = 80*(c : ℂ)*(r : ℂ)*(s : ℂ) - 100*(e : ℂ)*(m : ℂ) + 70*(e : ℂ) + 30*(m : ℂ) - 25 := by
  rw [Matrix.det_fin_three]
  simp [twistedCollinearChart, twistedPattern, Matrix.submatrix_apply, Matrix.sub_apply]
  linear_combination (-40) * hsC + (-40*(c : ℂ)^2 + 40*(d : ℂ)^2*Complex.I^2) * hrC + (-40*(e : ℂ)^2*Complex.I^2 + 40*(e : ℂ)*Complex.I^2) * hcdC + (40*(c : ℂ)^2*(e : ℂ)^2 - 40*(c : ℂ)^2*(e : ℂ) - 40*(e : ℂ)^2 + 40*(e : ℂ)) * Complex.I_sq

/-- The triple `(2, 3, 5)` of the twisted collinear chart:
`216 D = -40*c*r*s - 40*e*m + 25*e + 30*m - 25`. -/
theorem twistedCollinearChart_det_235 (m e s r c d : ℝ) (hsC : (s : ℂ) ^ 2 = (m : ℂ) * (1 - (m : ℂ)))
    (hrC : (r : ℂ) ^ 2 = (e : ℂ) * (1 - (e : ℂ))) (hcdC : (c : ℂ) ^ 2 + (d : ℂ) ^ 2 = 1) :
    216 * ((twistedCollinearChart m e s r c d - (1 / 6 : ℂ) • 1).submatrix ![2, 3, 5] ![2, 3, 5]).det
      = -40*(c : ℂ)*(r : ℂ)*(s : ℂ) - 40*(e : ℂ)*(m : ℂ) + 25*(e : ℂ) + 30*(m : ℂ) - 25 := by
  rw [Matrix.det_fin_three]
  simp [twistedCollinearChart, twistedPattern, Matrix.submatrix_apply, Matrix.sub_apply]
  linear_combination (36*(e : ℂ) - 40) * hsC + (72*(c : ℂ)^2*(m : ℂ) - 100*(c : ℂ)^2 - 72*(d : ℂ)^2*Complex.I^2*(m : ℂ) + 100*(d : ℂ)^2*Complex.I^2) * hrC + (72*(e : ℂ)^2*Complex.I^2*(m : ℂ) - 100*(e : ℂ)^2*Complex.I^2 - 72*(e : ℂ)*Complex.I^2*(m : ℂ) + 100*(e : ℂ)*Complex.I^2) * hcdC + (-72*(c : ℂ)^2*(e : ℂ)^2*(m : ℂ) + 100*(c : ℂ)^2*(e : ℂ)^2 + 72*(c : ℂ)^2*(e : ℂ)*(m : ℂ) - 100*(c : ℂ)^2*(e : ℂ) + 72*(e : ℂ)^2*(m : ℂ) - 100*(e : ℂ)^2 - 72*(e : ℂ)*(m : ℂ) + 100*(e : ℂ)) * Complex.I_sq

/-- The triple `(2, 4, 5)` of the twisted collinear chart:
`216 D = -40*c*r*s - 40*e*m + 25*e + 30*m - 25`. -/
theorem twistedCollinearChart_det_245 (m e s r c d : ℝ) (hsC : (s : ℂ) ^ 2 = (m : ℂ) * (1 - (m : ℂ)))
    (hrC : (r : ℂ) ^ 2 = (e : ℂ) * (1 - (e : ℂ))) (hcdC : (c : ℂ) ^ 2 + (d : ℂ) ^ 2 = 1) :
    216 * ((twistedCollinearChart m e s r c d - (1 / 6 : ℂ) • 1).submatrix ![2, 4, 5] ![2, 4, 5]).det
      = -40*(c : ℂ)*(r : ℂ)*(s : ℂ) - 40*(e : ℂ)*(m : ℂ) + 25*(e : ℂ) + 30*(m : ℂ) - 25 := by
  rw [Matrix.det_fin_three]
  simp [twistedCollinearChart, twistedPattern, Matrix.submatrix_apply, Matrix.sub_apply]
  linear_combination (36*(e : ℂ) - 40) * hsC + (72*(c : ℂ)^2*(m : ℂ) - 100*(c : ℂ)^2 - 72*(d : ℂ)^2*Complex.I^2*(m : ℂ) + 100*(d : ℂ)^2*Complex.I^2) * hrC + (72*(e : ℂ)^2*Complex.I^2*(m : ℂ) - 100*(e : ℂ)^2*Complex.I^2 - 72*(e : ℂ)*Complex.I^2*(m : ℂ) + 100*(e : ℂ)*Complex.I^2) * hcdC + (-72*(c : ℂ)^2*(e : ℂ)^2*(m : ℂ) + 100*(c : ℂ)^2*(e : ℂ)^2 + 72*(c : ℂ)^2*(e : ℂ)*(m : ℂ) - 100*(c : ℂ)^2*(e : ℂ) + 72*(e : ℂ)^2*(m : ℂ) - 100*(e : ℂ)^2 - 72*(e : ℂ)*(m : ℂ) + 100*(e : ℂ)) * Complex.I_sq

/-- The triple `(3, 4, 5)` of the twisted collinear chart:
`216 D = 180*e*m - 150*e - 150*m + 125`. -/
theorem twistedCollinearChart_det_345 (m e s r c d : ℝ) (hsC : (s : ℂ) ^ 2 = (m : ℂ) * (1 - (m : ℂ)))
    (hrC : (r : ℂ) ^ 2 = (e : ℂ) * (1 - (e : ℂ))) (hcdC : (c : ℂ) ^ 2 + (d : ℂ) ^ 2 = 1) :
    216 * ((twistedCollinearChart m e s r c d - (1 / 6 : ℂ) • 1).submatrix ![3, 4, 5] ![3, 4, 5]).det
      = 180*(e : ℂ)*(m : ℂ) - 150*(e : ℂ) - 150*(m : ℂ) + 125 := by
  rw [Matrix.det_fin_three]
  simp [twistedCollinearChart, twistedPattern, Matrix.submatrix_apply, Matrix.sub_apply]
  linear_combination (0 : ℂ)


/-! ## 8. The Gaussian twisted chart: an exact complex refutation of V next to tie C -/

open scoped ComplexOrder

/-- A `3 x 3` complex block whose determinant is a negative real number is not positive
semidefinite. -/
theorem not_posSemidef_of_det_eq_neg {M : Matrix (Fin 3) (Fin 3) ℂ} {x : ℝ} (hx : x < 0)
    (hdet : 216 * M.det = (x : ℂ)) : ¬ M.PosSemidef := by
  intro hpsd
  have hnn := hpsd.det_nonneg
  have hM : M.det = ((x / 216 : ℝ) : ℂ) := by
    rw [Complex.ofReal_div]
    rw [← hdet]
    push_cast
    ring
  rw [hM] at hnn
  have := Complex.zero_le_real.mp hnn
  linarith [div_neg_of_neg_of_pos hx (by norm_num : (0 : ℝ) < 216)]

/-- The three relations at the Gaussian point `m = 49/58`, `s = 21/58`, `e = 1/10`, `r = 3/10`,
`c = 0`, `d = 1`. -/
theorem twistedGaussian_relations :
    ((21 / 58 : ℝ) : ℂ) ^ 2 = ((49 / 58 : ℝ) : ℂ) * (1 - ((49 / 58 : ℝ) : ℂ))
      ∧ ((3 / 10 : ℝ) : ℂ) ^ 2 = ((1 / 10 : ℝ) : ℂ) * (1 - ((1 / 10 : ℝ) : ℂ))
      ∧ ((0 : ℝ) : ℂ) ^ 2 + ((1 : ℝ) : ℂ) ^ 2 = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> push_cast <;> norm_num

/-- **THE GAUSSIAN TWISTED CHART.**  The twisted collinear chart at `m = 49/58`, `e = 1/10`,
`s = 21/58`, `r = 3/10` and the imaginary twist `c = 0`, `d = 1`.  Its entries lie in `ℚ(i)`. -/
noncomputable def twistedGaussianChart : Matrix (Fin 6) (Fin 6) ℂ :=
  twistedCollinearChart (49 / 58) (1 / 10) (21 / 58) (3 / 10) 0 1

/-- The Gaussian twisted chart is a Hermitian projector of trace three. -/
theorem twistedGaussianChart_isProjector :
    twistedGaussianChartᴴ = twistedGaussianChart
      ∧ twistedGaussianChart * twistedGaussianChart = twistedGaussianChart
      ∧ twistedGaussianChart.trace = 3 := by
  obtain ⟨h1, h2, h3⟩ := twistedGaussian_relations
  exact ⟨twistedCollinearChart_conjTranspose _ _ _ _ _ _,
    twistedCollinearChart_mul_self _ _ _ _ _ _ h1 h2 h3,
    twistedCollinearChart_trace _ _ _ _ _ _⟩

/-- The triple `(0, 1, 2)` of the Gaussian twisted chart: `216 D = 236/145`. -/
theorem twistedGaussian_det_012 :
    216 * ((twistedGaussianChart - (1 / 6 : ℂ) • 1).submatrix ![0, 1, 2] ![0, 1, 2]).det
      = ((236/145 : ℝ) : ℂ) := by
  obtain ⟨h1, h2, h3⟩ := twistedGaussian_relations
  rw [twistedGaussianChart, twistedCollinearChart_det_012 _ _ _ _ _ _ h1 h2 h3]
  push_cast
  norm_num

/-- The triple `(0, 1, 3)` of the Gaussian twisted chart: `216 D = -409/58`. -/
theorem twistedGaussian_det_013 :
    216 * ((twistedGaussianChart - (1 / 6 : ℂ) • 1).submatrix ![0, 1, 3] ![0, 1, 3]).det
      = ((-409/58 : ℝ) : ℂ) := by
  obtain ⟨h1, h2, h3⟩ := twistedGaussian_relations
  rw [twistedGaussianChart, twistedCollinearChart_det_013 _ _ _ _ _ _ h1 h2 h3]
  push_cast
  norm_num

/-- The triple `(0, 1, 4)` of the Gaussian twisted chart: `216 D = -409/58`. -/
theorem twistedGaussian_det_014 :
    216 * ((twistedGaussianChart - (1 / 6 : ℂ) • 1).submatrix ![0, 1, 4] ![0, 1, 4]).det
      = ((-409/58 : ℝ) : ℂ) := by
  obtain ⟨h1, h2, h3⟩ := twistedGaussian_relations
  rw [twistedGaussianChart, twistedCollinearChart_det_014 _ _ _ _ _ _ h1 h2 h3]
  push_cast
  norm_num

/-- The triple `(0, 1, 5)` of the Gaussian twisted chart: `216 D = -832/145`. -/
theorem twistedGaussian_det_015 :
    216 * ((twistedGaussianChart - (1 / 6 : ℂ) • 1).submatrix ![0, 1, 5] ![0, 1, 5]).det
      = ((-832/145 : ℝ) : ℂ) := by
  obtain ⟨h1, h2, h3⟩ := twistedGaussian_relations
  rw [twistedGaussianChart, twistedCollinearChart_det_015 _ _ _ _ _ _ h1 h2 h3]
  push_cast
  norm_num

/-- The triple `(0, 2, 3)` of the Gaussian twisted chart: `216 D = -682/145`. -/
theorem twistedGaussian_det_023 :
    216 * ((twistedGaussianChart - (1 / 6 : ℂ) • 1).submatrix ![0, 2, 3] ![0, 2, 3]).det
      = ((-682/145 : ℝ) : ℂ) := by
  obtain ⟨h1, h2, h3⟩ := twistedGaussian_relations
  rw [twistedGaussianChart, twistedCollinearChart_det_023 _ _ _ _ _ _ h1 h2 h3]
  push_cast
  norm_num

/-- The triple `(0, 2, 4)` of the Gaussian twisted chart: `216 D = -682/145`. -/
theorem twistedGaussian_det_024 :
    216 * ((twistedGaussianChart - (1 / 6 : ℂ) • 1).submatrix ![0, 2, 4] ![0, 2, 4]).det
      = ((-682/145 : ℝ) : ℂ) := by
  obtain ⟨h1, h2, h3⟩ := twistedGaussian_relations
  rw [twistedGaussianChart, twistedCollinearChart_det_024 _ _ _ _ _ _ h1 h2 h3]
  push_cast
  norm_num

/-- The triple `(0, 2, 5)` of the Gaussian twisted chart: `216 D = -409/58`. -/
theorem twistedGaussian_det_025 :
    216 * ((twistedGaussianChart - (1 / 6 : ℂ) • 1).submatrix ![0, 2, 5] ![0, 2, 5]).det
      = ((-409/58 : ℝ) : ℂ) := by
  obtain ⟨h1, h2, h3⟩ := twistedGaussian_relations
  rw [twistedGaussianChart, twistedCollinearChart_det_025 _ _ _ _ _ _ h1 h2 h3]
  push_cast
  norm_num

/-- The triple `(0, 3, 4)` of the Gaussian twisted chart: `216 D = -31/58`. -/
theorem twistedGaussian_det_034 :
    216 * ((twistedGaussianChart - (1 / 6 : ℂ) • 1).submatrix ![0, 3, 4] ![0, 3, 4]).det
      = ((-31/58 : ℝ) : ℂ) := by
  obtain ⟨h1, h2, h3⟩ := twistedGaussian_relations
  rw [twistedGaussianChart, twistedCollinearChart_det_034 _ _ _ _ _ _ h1 h2 h3]
  push_cast
  norm_num

/-- The triple `(0, 3, 5)` of the Gaussian twisted chart: `216 D = -4/145`. -/
theorem twistedGaussian_det_035 :
    216 * ((twistedGaussianChart - (1 / 6 : ℂ) • 1).submatrix ![0, 3, 5] ![0, 3, 5]).det
      = ((-4/145 : ℝ) : ℂ) := by
  obtain ⟨h1, h2, h3⟩ := twistedGaussian_relations
  rw [twistedGaussianChart, twistedCollinearChart_det_035 _ _ _ _ _ _ h1 h2 h3]
  push_cast
  norm_num

/-- The triple `(0, 4, 5)` of the Gaussian twisted chart: `216 D = -4/145`. -/
theorem twistedGaussian_det_045 :
    216 * ((twistedGaussianChart - (1 / 6 : ℂ) • 1).submatrix ![0, 4, 5] ![0, 4, 5]).det
      = ((-4/145 : ℝ) : ℂ) := by
  obtain ⟨h1, h2, h3⟩ := twistedGaussian_relations
  rw [twistedGaussianChart, twistedCollinearChart_det_045 _ _ _ _ _ _ h1 h2 h3]
  push_cast
  norm_num

/-- The triple `(1, 2, 3)` of the Gaussian twisted chart: `216 D = -682/145`. -/
theorem twistedGaussian_det_123 :
    216 * ((twistedGaussianChart - (1 / 6 : ℂ) • 1).submatrix ![1, 2, 3] ![1, 2, 3]).det
      = ((-682/145 : ℝ) : ℂ) := by
  obtain ⟨h1, h2, h3⟩ := twistedGaussian_relations
  rw [twistedGaussianChart, twistedCollinearChart_det_123 _ _ _ _ _ _ h1 h2 h3]
  push_cast
  norm_num

/-- The triple `(1, 2, 4)` of the Gaussian twisted chart: `216 D = -682/145`. -/
theorem twistedGaussian_det_124 :
    216 * ((twistedGaussianChart - (1 / 6 : ℂ) • 1).submatrix ![1, 2, 4] ![1, 2, 4]).det
      = ((-682/145 : ℝ) : ℂ) := by
  obtain ⟨h1, h2, h3⟩ := twistedGaussian_relations
  rw [twistedGaussianChart, twistedCollinearChart_det_124 _ _ _ _ _ _ h1 h2 h3]
  push_cast
  norm_num

/-- The triple `(1, 2, 5)` of the Gaussian twisted chart: `216 D = -409/58`. -/
theorem twistedGaussian_det_125 :
    216 * ((twistedGaussianChart - (1 / 6 : ℂ) • 1).submatrix ![1, 2, 5] ![1, 2, 5]).det
      = ((-409/58 : ℝ) : ℂ) := by
  obtain ⟨h1, h2, h3⟩ := twistedGaussian_relations
  rw [twistedGaussianChart, twistedCollinearChart_det_125 _ _ _ _ _ _ h1 h2 h3]
  push_cast
  norm_num

/-- The triple `(1, 3, 4)` of the Gaussian twisted chart: `216 D = -31/58`. -/
theorem twistedGaussian_det_134 :
    216 * ((twistedGaussianChart - (1 / 6 : ℂ) • 1).submatrix ![1, 3, 4] ![1, 3, 4]).det
      = ((-31/58 : ℝ) : ℂ) := by
  obtain ⟨h1, h2, h3⟩ := twistedGaussian_relations
  rw [twistedGaussianChart, twistedCollinearChart_det_134 _ _ _ _ _ _ h1 h2 h3]
  push_cast
  norm_num

/-- The triple `(1, 3, 5)` of the Gaussian twisted chart: `216 D = -4/145`. -/
theorem twistedGaussian_det_135 :
    216 * ((twistedGaussianChart - (1 / 6 : ℂ) • 1).submatrix ![1, 3, 5] ![1, 3, 5]).det
      = ((-4/145 : ℝ) : ℂ) := by
  obtain ⟨h1, h2, h3⟩ := twistedGaussian_relations
  rw [twistedGaussianChart, twistedCollinearChart_det_135 _ _ _ _ _ _ h1 h2 h3]
  push_cast
  norm_num

/-- The triple `(1, 4, 5)` of the Gaussian twisted chart: `216 D = -4/145`. -/
theorem twistedGaussian_det_145 :
    216 * ((twistedGaussianChart - (1 / 6 : ℂ) • 1).submatrix ![1, 4, 5] ![1, 4, 5]).det
      = ((-4/145 : ℝ) : ℂ) := by
  obtain ⟨h1, h2, h3⟩ := twistedGaussian_relations
  rw [twistedGaussianChart, twistedCollinearChart_det_145 _ _ _ _ _ _ h1 h2 h3]
  push_cast
  norm_num

/-- The triple `(2, 3, 4)` of the Gaussian twisted chart: `216 D = -32/29`. -/
theorem twistedGaussian_det_234 :
    216 * ((twistedGaussianChart - (1 / 6 : ℂ) • 1).submatrix ![2, 3, 4] ![2, 3, 4]).det
      = ((-32/29 : ℝ) : ℂ) := by
  obtain ⟨h1, h2, h3⟩ := twistedGaussian_relations
  rw [twistedGaussianChart, twistedCollinearChart_det_234 _ _ _ _ _ _ h1 h2 h3]
  push_cast
  norm_num

/-- The triple `(2, 3, 5)` of the Gaussian twisted chart: `216 D = -31/58`. -/
theorem twistedGaussian_det_235 :
    216 * ((twistedGaussianChart - (1 / 6 : ℂ) • 1).submatrix ![2, 3, 5] ![2, 3, 5]).det
      = ((-31/58 : ℝ) : ℂ) := by
  obtain ⟨h1, h2, h3⟩ := twistedGaussian_relations
  rw [twistedGaussianChart, twistedCollinearChart_det_235 _ _ _ _ _ _ h1 h2 h3]
  push_cast
  norm_num

/-- The triple `(2, 4, 5)` of the Gaussian twisted chart: `216 D = -31/58`. -/
theorem twistedGaussian_det_245 :
    216 * ((twistedGaussianChart - (1 / 6 : ℂ) • 1).submatrix ![2, 4, 5] ![2, 4, 5]).det
      = ((-31/58 : ℝ) : ℂ) := by
  obtain ⟨h1, h2, h3⟩ := twistedGaussian_relations
  rw [twistedGaussianChart, twistedCollinearChart_det_245 _ _ _ _ _ _ h1 h2 h3]
  push_cast
  norm_num

/-- The triple `(3, 4, 5)` of the Gaussian twisted chart: `216 D = -44/29`. -/
theorem twistedGaussian_det_345 :
    216 * ((twistedGaussianChart - (1 / 6 : ℂ) • 1).submatrix ![3, 4, 5] ![3, 4, 5]).det
      = ((-44/29 : ℝ) : ℂ) := by
  obtain ⟨h1, h2, h3⟩ := twistedGaussian_relations
  rw [twistedGaussianChart, twistedCollinearChart_det_345 _ _ _ _ _ _ h1 h2 h3]
  push_cast
  norm_num

/-- The triple `(0, 1, 3)` fails at the Gaussian twisted chart. -/
theorem twistedGaussian_not_posSemidef_013 :
    ¬ ((twistedGaussianChart - (1 / 6 : ℂ) • 1).submatrix ![0, 1, 3] ![0, 1, 3]).PosSemidef :=
  not_posSemidef_of_det_eq_neg (by norm_num) twistedGaussian_det_013

/-- The triple `(0, 1, 4)` fails at the Gaussian twisted chart. -/
theorem twistedGaussian_not_posSemidef_014 :
    ¬ ((twistedGaussianChart - (1 / 6 : ℂ) • 1).submatrix ![0, 1, 4] ![0, 1, 4]).PosSemidef :=
  not_posSemidef_of_det_eq_neg (by norm_num) twistedGaussian_det_014

/-- The triple `(0, 1, 5)` fails at the Gaussian twisted chart. -/
theorem twistedGaussian_not_posSemidef_015 :
    ¬ ((twistedGaussianChart - (1 / 6 : ℂ) • 1).submatrix ![0, 1, 5] ![0, 1, 5]).PosSemidef :=
  not_posSemidef_of_det_eq_neg (by norm_num) twistedGaussian_det_015

/-- The triple `(0, 2, 3)` fails at the Gaussian twisted chart. -/
theorem twistedGaussian_not_posSemidef_023 :
    ¬ ((twistedGaussianChart - (1 / 6 : ℂ) • 1).submatrix ![0, 2, 3] ![0, 2, 3]).PosSemidef :=
  not_posSemidef_of_det_eq_neg (by norm_num) twistedGaussian_det_023

/-- The triple `(0, 2, 4)` fails at the Gaussian twisted chart. -/
theorem twistedGaussian_not_posSemidef_024 :
    ¬ ((twistedGaussianChart - (1 / 6 : ℂ) • 1).submatrix ![0, 2, 4] ![0, 2, 4]).PosSemidef :=
  not_posSemidef_of_det_eq_neg (by norm_num) twistedGaussian_det_024

/-- The triple `(0, 2, 5)` fails at the Gaussian twisted chart. -/
theorem twistedGaussian_not_posSemidef_025 :
    ¬ ((twistedGaussianChart - (1 / 6 : ℂ) • 1).submatrix ![0, 2, 5] ![0, 2, 5]).PosSemidef :=
  not_posSemidef_of_det_eq_neg (by norm_num) twistedGaussian_det_025

/-- The triple `(0, 3, 4)` fails at the Gaussian twisted chart. -/
theorem twistedGaussian_not_posSemidef_034 :
    ¬ ((twistedGaussianChart - (1 / 6 : ℂ) • 1).submatrix ![0, 3, 4] ![0, 3, 4]).PosSemidef :=
  not_posSemidef_of_det_eq_neg (by norm_num) twistedGaussian_det_034

/-- The triple `(0, 3, 5)` fails at the Gaussian twisted chart. -/
theorem twistedGaussian_not_posSemidef_035 :
    ¬ ((twistedGaussianChart - (1 / 6 : ℂ) • 1).submatrix ![0, 3, 5] ![0, 3, 5]).PosSemidef :=
  not_posSemidef_of_det_eq_neg (by norm_num) twistedGaussian_det_035

/-- The triple `(0, 4, 5)` fails at the Gaussian twisted chart. -/
theorem twistedGaussian_not_posSemidef_045 :
    ¬ ((twistedGaussianChart - (1 / 6 : ℂ) • 1).submatrix ![0, 4, 5] ![0, 4, 5]).PosSemidef :=
  not_posSemidef_of_det_eq_neg (by norm_num) twistedGaussian_det_045

/-- The triple `(1, 2, 3)` fails at the Gaussian twisted chart. -/
theorem twistedGaussian_not_posSemidef_123 :
    ¬ ((twistedGaussianChart - (1 / 6 : ℂ) • 1).submatrix ![1, 2, 3] ![1, 2, 3]).PosSemidef :=
  not_posSemidef_of_det_eq_neg (by norm_num) twistedGaussian_det_123

/-- The triple `(1, 2, 4)` fails at the Gaussian twisted chart. -/
theorem twistedGaussian_not_posSemidef_124 :
    ¬ ((twistedGaussianChart - (1 / 6 : ℂ) • 1).submatrix ![1, 2, 4] ![1, 2, 4]).PosSemidef :=
  not_posSemidef_of_det_eq_neg (by norm_num) twistedGaussian_det_124

/-- The triple `(1, 2, 5)` fails at the Gaussian twisted chart. -/
theorem twistedGaussian_not_posSemidef_125 :
    ¬ ((twistedGaussianChart - (1 / 6 : ℂ) • 1).submatrix ![1, 2, 5] ![1, 2, 5]).PosSemidef :=
  not_posSemidef_of_det_eq_neg (by norm_num) twistedGaussian_det_125

/-- The triple `(1, 3, 4)` fails at the Gaussian twisted chart. -/
theorem twistedGaussian_not_posSemidef_134 :
    ¬ ((twistedGaussianChart - (1 / 6 : ℂ) • 1).submatrix ![1, 3, 4] ![1, 3, 4]).PosSemidef :=
  not_posSemidef_of_det_eq_neg (by norm_num) twistedGaussian_det_134

/-- The triple `(1, 3, 5)` fails at the Gaussian twisted chart. -/
theorem twistedGaussian_not_posSemidef_135 :
    ¬ ((twistedGaussianChart - (1 / 6 : ℂ) • 1).submatrix ![1, 3, 5] ![1, 3, 5]).PosSemidef :=
  not_posSemidef_of_det_eq_neg (by norm_num) twistedGaussian_det_135

/-- The triple `(1, 4, 5)` fails at the Gaussian twisted chart. -/
theorem twistedGaussian_not_posSemidef_145 :
    ¬ ((twistedGaussianChart - (1 / 6 : ℂ) • 1).submatrix ![1, 4, 5] ![1, 4, 5]).PosSemidef :=
  not_posSemidef_of_det_eq_neg (by norm_num) twistedGaussian_det_145

/-- The triple `(2, 3, 4)` fails at the Gaussian twisted chart. -/
theorem twistedGaussian_not_posSemidef_234 :
    ¬ ((twistedGaussianChart - (1 / 6 : ℂ) • 1).submatrix ![2, 3, 4] ![2, 3, 4]).PosSemidef :=
  not_posSemidef_of_det_eq_neg (by norm_num) twistedGaussian_det_234

/-- The triple `(2, 3, 5)` fails at the Gaussian twisted chart. -/
theorem twistedGaussian_not_posSemidef_235 :
    ¬ ((twistedGaussianChart - (1 / 6 : ℂ) • 1).submatrix ![2, 3, 5] ![2, 3, 5]).PosSemidef :=
  not_posSemidef_of_det_eq_neg (by norm_num) twistedGaussian_det_235

/-- The triple `(2, 4, 5)` fails at the Gaussian twisted chart. -/
theorem twistedGaussian_not_posSemidef_245 :
    ¬ ((twistedGaussianChart - (1 / 6 : ℂ) • 1).submatrix ![2, 4, 5] ![2, 4, 5]).PosSemidef :=
  not_posSemidef_of_det_eq_neg (by norm_num) twistedGaussian_det_245

/-- The triple `(3, 4, 5)` fails at the Gaussian twisted chart. -/
theorem twistedGaussian_not_posSemidef_345 :
    ¬ ((twistedGaussianChart - (1 / 6 : ℂ) • 1).submatrix ![3, 4, 5] ![3, 4, 5]).PosSemidef :=
  not_posSemidef_of_det_eq_neg (by norm_num) twistedGaussian_det_345

/-- **The top triple fails at the Gaussian twisted chart.**  On the vector `(1, -1, 0)` the gap
form of `C1 = {0, 1, 2}` is `-1/3`, because the block of `C1` is constant on its first two
labels. -/
theorem twistedGaussian_not_posSemidef_012 :
    ¬ ((twistedGaussianChart - (1 / 6 : ℂ) • 1).submatrix ![0, 1, 2] ![0, 1, 2]).PosSemidef := by
  intro hpsd
  have hform := hpsd.dotProduct_mulVec_nonneg ![1, -1, 0]
  simp [twistedGaussianChart, twistedCollinearChart, twistedPattern, dotProduct, Matrix.mulVec,
    Fin.sum_univ_three, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.one_apply] at hform
  norm_num [Complex.le_def] at hform

/-- **NO TRIPLE DOMINATES AT THE GAUSSIAN TWISTED CHART.**  None of the twenty gap blocks
`P[C] - (1/6) 1` is positive semidefinite, so the chart is an exact complex counterexample to the
uniform `(6,3)` statement, with entries in `ℚ(i)`.  It is also an exact refutation of the complex
analogue of V: `D_{C1} = 236/(145·216) > 0` is the unique positive determinant and the largest
one, `C1` and `C1ᶜ` fail, and every other determinant is negative.  The chart sits on the twisted
collinear family, whose refutations accumulate at tie C (`logs/si4_nobuffer2.log`). -/
theorem twistedGaussian_no_dominator (a b c : Fin 6) (hab : a < b) (hbc : b < c) :
    ¬ ((twistedGaussianChart - (1 / 6 : ℂ) • 1).submatrix ![a, b, c] ![a, b, c]).PosSemidef := by
  fin_cases a <;> fin_cases b <;> fin_cases c
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hbc (by decide)
  · exact absurd hbc (by decide)
  · exact twistedGaussian_not_posSemidef_012
  · exact twistedGaussian_not_posSemidef_013
  · exact twistedGaussian_not_posSemidef_014
  · exact twistedGaussian_not_posSemidef_015
  · exact absurd hbc (by decide)
  · exact absurd hbc (by decide)
  · exact absurd hbc (by decide)
  · exact twistedGaussian_not_posSemidef_023
  · exact twistedGaussian_not_posSemidef_024
  · exact twistedGaussian_not_posSemidef_025
  · exact absurd hbc (by decide)
  · exact absurd hbc (by decide)
  · exact absurd hbc (by decide)
  · exact absurd hbc (by decide)
  · exact twistedGaussian_not_posSemidef_034
  · exact twistedGaussian_not_posSemidef_035
  · exact absurd hbc (by decide)
  · exact absurd hbc (by decide)
  · exact absurd hbc (by decide)
  · exact absurd hbc (by decide)
  · exact absurd hbc (by decide)
  · exact twistedGaussian_not_posSemidef_045
  · exact absurd hbc (by decide)
  · exact absurd hbc (by decide)
  · exact absurd hbc (by decide)
  · exact absurd hbc (by decide)
  · exact absurd hbc (by decide)
  · exact absurd hbc (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hbc (by decide)
  · exact absurd hbc (by decide)
  · exact absurd hbc (by decide)
  · exact twistedGaussian_not_posSemidef_123
  · exact twistedGaussian_not_posSemidef_124
  · exact twistedGaussian_not_posSemidef_125
  · exact absurd hbc (by decide)
  · exact absurd hbc (by decide)
  · exact absurd hbc (by decide)
  · exact absurd hbc (by decide)
  · exact twistedGaussian_not_posSemidef_134
  · exact twistedGaussian_not_posSemidef_135
  · exact absurd hbc (by decide)
  · exact absurd hbc (by decide)
  · exact absurd hbc (by decide)
  · exact absurd hbc (by decide)
  · exact absurd hbc (by decide)
  · exact twistedGaussian_not_posSemidef_145
  · exact absurd hbc (by decide)
  · exact absurd hbc (by decide)
  · exact absurd hbc (by decide)
  · exact absurd hbc (by decide)
  · exact absurd hbc (by decide)
  · exact absurd hbc (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hbc (by decide)
  · exact absurd hbc (by decide)
  · exact absurd hbc (by decide)
  · exact absurd hbc (by decide)
  · exact twistedGaussian_not_posSemidef_234
  · exact twistedGaussian_not_posSemidef_235
  · exact absurd hbc (by decide)
  · exact absurd hbc (by decide)
  · exact absurd hbc (by decide)
  · exact absurd hbc (by decide)
  · exact absurd hbc (by decide)
  · exact twistedGaussian_not_posSemidef_245
  · exact absurd hbc (by decide)
  · exact absurd hbc (by decide)
  · exact absurd hbc (by decide)
  · exact absurd hbc (by decide)
  · exact absurd hbc (by decide)
  · exact absurd hbc (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hbc (by decide)
  · exact absurd hbc (by decide)
  · exact absurd hbc (by decide)
  · exact absurd hbc (by decide)
  · exact absurd hbc (by decide)
  · exact twistedGaussian_not_posSemidef_345
  · exact absurd hbc (by decide)
  · exact absurd hbc (by decide)
  · exact absurd hbc (by decide)
  · exact absurd hbc (by decide)
  · exact absurd hbc (by decide)
  · exact absurd hbc (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hbc (by decide)
  · exact absurd hbc (by decide)
  · exact absurd hbc (by decide)
  · exact absurd hbc (by decide)
  · exact absurd hbc (by decide)
  · exact absurd hbc (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)

end Gtz
