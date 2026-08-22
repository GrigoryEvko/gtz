import Gtz.Quantitative.ChartHadamard
import Gtz.Wave.CorankOneRigidity
import Gtz.Reduction.Reductions
import Gtz.Wave.GaleSelfDualCell

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3200000

/-!
# The complementary straddle: `(6,3)` has `m = 2k`, so the twenty triples are ten pairs

At size `(6,3)` the complement of a triple is a triple.  The twenty candidate
selections are therefore TEN COMPLEMENTARY PAIRS, and each pair is governed by a
SINGLE symmetric matrix.  This module builds that normal form for GENERAL weights.

`Gtz.subsetSum_add_compl` already splits the unweighted total over a subset and
its complement, and `Gtz.GaleSelfDualCell` already records that `size = 2 · rank`
is the self-dual cell.  But every domination statement there passes through the
Naimark dual and holds only at a UNIFORM weight, where the unweighted total is a
multiple of the identity.  What no file carries is the pair normal form at a
GENERAL weight, where the unweighted total

    `subsetSum D Finset.univ  =  Σ_c g_c g_cᵀ`

is an arbitrary positive matrix.  The observation of this module is that the
general weight costs nothing: the total splits over ANY subset and its
complement, and Parseval bounds it from below by the reciprocal of the largest
weight.

## The normal form

Write `U = subsetSum D Finset.univ`, `P = U - 2·1` and, for a subset `C`,

    `complementDiff D C  =  2 · subsetSum D C - U` .

Then `complementDiff D Cᶜ = - complementDiff D C`, and the two gap matrices of a
complementary pair are the two SIGNS of one matrix against one background:

    `2 · (S_C  - 1)  =  P + complementDiff D C` ,
    `2 · (S_Cᶜ - 1)  =  P - complementDiff D C` .

So `C` dominates exactly when `P + complementDiff D C` is positive semidefinite,
and `Cᶜ` dominates exactly when `P - complementDiff D C` is.  A design where NO
triple dominates is exactly a design where, at every one of the ten pairs, the
matrix `complementDiff D C` escapes the order interval `[-P, P]` at BOTH ends.
That is `Gtz.tie_straddles_every_complementary_pair`.

## The background is positive

`Gtz.dotProduct_subsetSumUniv_mulVec_ge_of_weight_le` reads Parseval as one
inequality: every weight is at most `bound`, so

    `⟨v, v⟩  =  Σ_c t_c ⟨g_c, v⟩²  ≤  bound · Σ_c ⟨g_c, v⟩²  =  bound · ⟨v, U v⟩` .

Hence `U ⪰ (1/bound) · 1`.  When no weight exceeds one half, `P ⪰ 0`, and the
straddle is a genuine two-sided condition rather than a vacuous one.  Every
leverage at least two forces that hypothesis, because Parseval caps each share
`t_c · l_c` by one.

## The two-by-two straddle costs a determinant

A symmetric two-by-two form is positive semidefinite exactly when its trace and
its determinant are both nonnegative.  Reading that criterion at `1 - K` and at
`K + 1` gives four cases, and every one of them forces `det K < -1`
(`Gtz.det_lt_neg_one_of_straddle`).  No eigenvalue, no spectral theorem, and no
square root appears.  This is the elementary core of any straddle argument.

## One density can never certify a tie

`Gtz.exists_atom_trace_ge` is Parseval read against an arbitrary form: the
weights are a probability vector, so some single atom pairs with the form at
least as strongly as the identity does.  For a positive semidefinite form this
gives `Gtz.exists_subset_trace_ge`, hence the twenty convex sets

    `{ N ⪰ 0 , tr N = 1 : tr (N · (S_T - 1)) ≥ 0 }`

COVER the density body, while `T` dominates exactly when its set is the WHOLE
body.  A tie can therefore never be witnessed by a single density matrix, and
every averaged certificate of a tie is impossible before it is written.
-/

namespace Gtz

open Matrix Finset

variable {m k : ℕ}

/-! ## 1. The unweighted atom total -/

/-- The unweighted total is positive semidefinite, being a sum of rank-one atoms. -/
theorem subsetSumUniv_posSemidef (D : WeightedDesign m k) :
    (subsetSum D Finset.univ).PosSemidef := by
  unfold subsetSum
  exact Matrix.posSemidef_sum Finset.univ fun c _ => posSemidef_atomMatrix (D.atom c)

theorem subsetSumUniv_isHermitian (D : WeightedDesign m k) : (subsetSum D Finset.univ).IsHermitian :=
  (subsetSumUniv_posSemidef D).1

/-- The unweighted total acts on a probe by the SUM OF SQUARED READINGS. -/
theorem dotProduct_subsetSumUniv_mulVec (D : WeightedDesign m k) (probe : Fin k → ℝ) :
    probe ⬝ᵥ (subsetSum D Finset.univ *ᵥ probe) = ∑ c, (D.atom c ⬝ᵥ probe) ^ 2 := by
  unfold subsetSum
  rw [Matrix.sum_mulVec, dotProduct_sum]
  exact Finset.sum_congr rfl fun c _ => dotProduct_atomMatrix_mulVec_self (D.atom c) probe

/-- **PARSEVAL IS A FLOOR ON THE UNWEIGHTED TOTAL.**  If no weight exceeds `bound`
then the squared norm of every probe is at most `bound` times the total reading
energy.  One line: the weights are a probability vector, and each squared reading
is nonnegative. -/
theorem dotProduct_subsetSumUniv_mulVec_ge_of_weight_le (D : WeightedDesign m k)
    {bound : ℝ} (hbound : ∀ c, D.weight c ≤ bound) (probe : Fin k → ℝ) :
    probe ⬝ᵥ probe ≤ bound * (probe ⬝ᵥ (subsetSum D Finset.univ *ᵥ probe)) := by
  have hparseval := sum_weight_mul_sq_reading_eq_normSq D probe
  rw [dotProduct_subsetSumUniv_mulVec, Finset.mul_sum, ← hparseval]
  refine Finset.sum_le_sum fun c _ => ?_
  exact mul_le_mul_of_nonneg_right (hbound c) (sq_nonneg _)

/-- **THE TOTAL DOMINATES THE RECIPROCAL OF THE LARGEST WEIGHT.** -/
theorem subsetSumUniv_sub_smul_one_posSemidef (D : WeightedDesign m k)
    {bound : ℝ} (hpos : 0 < bound) (hbound : ∀ c, D.weight c ≤ bound) :
    (subsetSum D Finset.univ - (1 / bound) • (1 : Matrix (Fin k) (Fin k) ℝ)).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun probe => ?_⟩
  · exact ((subsetSumUniv_isHermitian D).sub (by
      simpa using (Matrix.isHermitian_one (n := Fin k) (α := ℝ)).smul (1 / bound)))
  · have hkey := dotProduct_subsetSumUniv_mulVec_ge_of_weight_le D hbound probe
    have hexpand : probe ⬝ᵥ ((subsetSum D Finset.univ - (1 / bound) • (1 : Matrix (Fin k) (Fin k) ℝ)) *ᵥ probe)
        = probe ⬝ᵥ (subsetSum D Finset.univ *ᵥ probe) - (1 / bound) * (probe ⬝ᵥ probe) := by
      simp [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul]
    rw [star_trivial, hexpand, sub_nonneg]
    have hscale : (1 / bound) * (probe ⬝ᵥ probe)
        ≤ (1 / bound) * (bound * (probe ⬝ᵥ (subsetSum D Finset.univ *ᵥ probe))) :=
      mul_le_mul_of_nonneg_left hkey (by positivity)
    have hclear : (1 / bound) * (bound * (probe ⬝ᵥ (subsetSum D Finset.univ *ᵥ probe)))
        = probe ⬝ᵥ (subsetSum D Finset.univ *ᵥ probe) := by
      field_simp
    linarith [hscale, hclear.le, hclear.ge]

/-! ## 2. The complementary decomposition, at a GENERAL weight -/

/-- **THE COMPLEMENT DIFFERENCE.**  One matrix per complementary pair. -/
def complementDiff (D : WeightedDesign m k) (selected : Finset (Fin m)) :
    Matrix (Fin k) (Fin k) ℝ :=
  (2 : ℝ) • subsetSum D selected - subsetSum D Finset.univ

/-- Passing to the complement flips the sign, so the pair carries ONE matrix. -/
theorem complementDiff_compl (D : WeightedDesign m k) (selected : Finset (Fin m)) :
    complementDiff D selectedᶜ = - complementDiff D selected := by
  have hsplit := subsetSum_add_compl D selected
  unfold complementDiff
  have hcompl : subsetSum D selectedᶜ = subsetSum D Finset.univ - subsetSum D selected := by
    rw [← hsplit]; abel
  rw [hcompl]
  module

/-- **THE GAP OF A SUBSET, IN THE PAIR NORMAL FORM.** -/
theorem two_smul_gap_eq (D : WeightedDesign m k) (selected : Finset (Fin m)) :
    (2 : ℝ) • (subsetSum D selected - 1)
      = (subsetSum D Finset.univ - (2 : ℝ) • 1) + complementDiff D selected := by
  unfold complementDiff
  module

/-- **THE GAP OF THE COMPLEMENT, IN THE PAIR NORMAL FORM.**  Same background, other
sign.  This is the whole point of the pairing. -/
theorem two_smul_gap_compl_eq (D : WeightedDesign m k) (selected : Finset (Fin m)) :
    (2 : ℝ) • (subsetSum D selectedᶜ - 1)
      = (subsetSum D Finset.univ - (2 : ℝ) • 1) - complementDiff D selected := by
  rw [two_smul_gap_eq D selectedᶜ, complementDiff_compl]
  abel

/-- Doubling neither creates nor destroys positive semidefiniteness. -/
theorem posSemidef_two_smul_iff (form : Matrix (Fin k) (Fin k) ℝ) :
    ((2 : ℝ) • form).PosSemidef ↔ form.PosSemidef := by
  constructor
  · intro hform
    have := hform.smul (by norm_num : (0:ℝ) ≤ 1 / 2)
    simpa [smul_smul] using this
  · intro hform
    exact hform.smul (by norm_num : (0:ℝ) ≤ 2)

/-- **DOMINATION IS THE POSITIVE SIGN OF THE PAIR.** -/
theorem dominates_iff_posSemidef_add_complementDiff (D : WeightedDesign m k)
    (selected : Finset (Fin m)) :
    Dominates D selected
      ↔ ((subsetSum D Finset.univ - (2 : ℝ) • 1) + complementDiff D selected).PosSemidef := by
  rw [← two_smul_gap_eq, posSemidef_two_smul_iff]
  rfl

/-- **DOMINATION OF THE COMPLEMENT IS THE NEGATIVE SIGN OF THE SAME PAIR.** -/
theorem dominates_compl_iff_posSemidef_sub_complementDiff (D : WeightedDesign m k)
    (selected : Finset (Fin m)) :
    Dominates D selectedᶜ
      ↔ ((subsetSum D Finset.univ - (2 : ℝ) • 1) - complementDiff D selected).PosSemidef := by
  rw [← two_smul_gap_compl_eq, posSemidef_two_smul_iff]
  rfl

/-- **THE STRADDLE.**  A complementary pair with no dominator is exactly a pair
whose difference matrix escapes the order interval `[-P, P]` at BOTH ends. -/
theorem straddle_iff_no_dominator (D : WeightedDesign m k) (selected : Finset (Fin m)) :
    (¬ Dominates D selected ∧ ¬ Dominates D selectedᶜ)
      ↔ (¬ ((subsetSum D Finset.univ - (2 : ℝ) • 1) + complementDiff D selected).PosSemidef
          ∧ ¬ ((subsetSum D Finset.univ - (2 : ℝ) • 1) - complementDiff D selected).PosSemidef) := by
  rw [dominates_iff_posSemidef_add_complementDiff,
    dominates_compl_iff_posSemidef_sub_complementDiff]

/-! ## 3. The ten pairs at `(6,3)` -/

/-- At `(6,3)` the complement of a triple is a triple. -/
theorem card_compl_eq_three (selected : Finset (Fin 6)) (hcard : selected.card = 3) :
    selectedᶜ.card = 3 := by
  have := Finset.card_compl selected
  simp only [Fintype.card_fin, hcard] at this
  omega

/-- **A TIE STRADDLES EVERY COMPLEMENTARY PAIR.**  If no triple of a `(6,3)` design
dominates, then at each of the ten pairs the difference matrix leaves the order
interval of the background at both ends.  Twenty conditions become ten two-sided
ones, and the background is the SAME matrix at every pair. -/
theorem tie_straddles_every_complementary_pair (D : WeightedDesign 6 3)
    (htie : ∀ selected : Finset (Fin 6), selected.card = 3 → ¬ Dominates D selected)
    (selected : Finset (Fin 6)) (hcard : selected.card = 3) :
    ¬ ((subsetSum D Finset.univ - (2 : ℝ) • 1) + complementDiff D selected).PosSemidef
      ∧ ¬ ((subsetSum D Finset.univ - (2 : ℝ) • 1) - complementDiff D selected).PosSemidef :=
  (straddle_iff_no_dominator D selected).mp
    ⟨htie selected hcard, htie selectedᶜ (card_compl_eq_three selected hcard)⟩

/-- **THE BACKGROUND IS POSITIVE WHEN NO WEIGHT REACHES ONE HALF.** -/
theorem background_posSemidef_of_weight_le_half (D : WeightedDesign m k)
    (hbound : ∀ c, D.weight c ≤ 1 / 2) :
    (subsetSum D Finset.univ - (2 : ℝ) • (1 : Matrix (Fin k) (Fin k) ℝ)).PosSemidef := by
  have hfloor := subsetSumUniv_sub_smul_one_posSemidef D (by norm_num : (0:ℝ) < 1 / 2) hbound
  have hrewrite : (1 : ℝ) / (1 / 2) = 2 := by norm_num
  rwa [hrewrite] at hfloor

/-- Parseval caps every share by one, so a leverage of at least two caps the
weight by one half.  This makes the hypothesis of the previous theorem geometric
rather than arithmetic. -/
theorem weight_le_half_of_two_le_leverage (D : WeightedDesign m k)
    (hshare : ∀ c, D.weight c * leverageOf (D.atom c) ≤ 1)
    (hlev : ∀ c, 2 ≤ leverageOf (D.atom c)) (c : Fin m) :
    D.weight c ≤ 1 / 2 := by
  have hw := D.weight_pos c
  nlinarith [hshare c, hlev c]

/-! ## 4. The two-by-two straddle costs a determinant -/

/-- **THE ELEMENTARY CORE OF A STRADDLE.**  A symmetric two-by-two form is positive
semidefinite exactly when its trace and its determinant are nonnegative.  Reading
that at `1 - K` and at `K + 1` leaves four cases, and each one forces the
determinant of `K` below `-1`.  No eigenvalue and no square root is used. -/
theorem det_lt_neg_one_of_straddle {traceValue detValue : ℝ}
    (hup : 2 - traceValue < 0 ∨ 1 - traceValue + detValue < 0)
    (hdown : traceValue + 2 < 0 ∨ 1 + traceValue + detValue < 0) :
    detValue < -1 := by
  rcases hup with hup | hup <;> rcases hdown with hdown | hdown <;> linarith

/-- The same conclusion, read as a floor on the squared Frobenius norm of a
symmetric two-by-two form: `tr (K²) = (tr K)² - 2 det K > 2`. -/
theorem two_lt_trace_sq_sub_two_mul_det_of_straddle {traceValue detValue : ℝ}
    (hup : 2 - traceValue < 0 ∨ 1 - traceValue + detValue < 0)
    (hdown : traceValue + 2 < 0 ∨ 1 + traceValue + detValue < 0) :
    2 < traceValue ^ 2 - 2 * detValue := by
  have hdet := det_lt_neg_one_of_straddle hup hdown
  nlinarith [sq_nonneg traceValue]

/-! ## 5. One density can never certify a tie -/

/-- The weights average the atom pairings of ANY form to the form's own trace. -/
theorem sum_weight_mul_trace_mul_atomMatrix (D : WeightedDesign m k)
    (form : Matrix (Fin k) (Fin k) ℝ) :
    ∑ c, D.weight c * Matrix.trace (form * atomMatrix (D.atom c)) = Matrix.trace form := by
  have hstep : ∑ c, D.weight c * Matrix.trace (form * atomMatrix (D.atom c))
      = Matrix.trace (form * ∑ c, D.weight c • atomMatrix (D.atom c)) := by
    rw [Matrix.mul_sum, Matrix.trace_sum]
    exact Finset.sum_congr rfl fun c _ => by
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  rw [hstep, D.isParseval, Matrix.mul_one]

/-- **PARSEVAL AGAINST AN ARBITRARY FORM.**  Some single atom pairs with the form at
least as strongly as the identity does.  The weights are a probability vector, so
their average cannot exceed every term. -/
theorem exists_atom_trace_ge (D : WeightedDesign m k) [NeZero m]
    (form : Matrix (Fin k) (Fin k) ℝ) :
    ∃ c : Fin m, Matrix.trace form ≤ Matrix.trace (form * atomMatrix (D.atom c)) := by
  by_contra hnone
  push_neg at hnone
  have hstrict : ∑ c, D.weight c * Matrix.trace (form * atomMatrix (D.atom c))
      < ∑ c, D.weight c * Matrix.trace form := by
    refine Finset.sum_lt_sum_of_nonempty ?_ fun c _ => ?_
    · exact Finset.univ_nonempty
    · exact mul_lt_mul_of_pos_left (hnone c) (D.weight_pos c)
  rw [sum_weight_mul_trace_mul_atomMatrix D form, ← Finset.sum_mul,
    D.weight_sum_one, one_mul] at hstrict
  exact lt_irrefl _ hstrict

/-- **NO SINGLE DENSITY CERTIFIES A TIE.**  For a positive semidefinite form, every
subset that contains the atom of the previous theorem pairs with the form at
least as strongly as the identity.  So the twenty trace conditions of a `(6,3)`
design COVER the density body, and a tie can never be witnessed by averaging
against one density matrix. -/
theorem exists_subset_trace_ge (D : WeightedDesign m k) [NeZero m]
    {form : Matrix (Fin k) (Fin k) ℝ} (hform : form.PosSemidef) :
    ∃ c : Fin m, ∀ selected : Finset (Fin m), c ∈ selected →
      Matrix.trace form ≤ Matrix.trace (form * subsetSum D selected) := by
  obtain ⟨c, hc⟩ := exists_atom_trace_ge D form
  refine ⟨c, fun selected hmem => ?_⟩
  have hexpand : Matrix.trace (form * subsetSum D selected)
      = ∑ d ∈ selected, Matrix.trace (form * atomMatrix (D.atom d)) := by
    unfold subsetSum
    rw [Matrix.mul_sum, Matrix.trace_sum]
  have hnonneg : ∀ d ∈ selected, d ≠ c →
      0 ≤ Matrix.trace (form * atomMatrix (D.atom d)) := by
    intro d _ _
    rw [trace_mul_atomMatrix]
    have := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hform).2 (D.atom d)
    rwa [star_trivial] at this
  rw [hexpand, ← Finset.add_sum_erase _ _ hmem]
  have hrest : 0 ≤ ∑ d ∈ selected.erase c, Matrix.trace (form * atomMatrix (D.atom d)) :=
    Finset.sum_nonneg fun d hd =>
      hnonneg d (Finset.mem_of_mem_erase hd) (Finset.ne_of_mem_erase hd)
  linarith [hc]

end Gtz
