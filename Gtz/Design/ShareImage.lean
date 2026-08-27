/-
Copyright (c) 2026 Grigory Evko. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
# The image of the share map, and why the share vector is field-blind

Write `s_c = Gtz.atomShare D c = t_c * |g_c|^2` for the SHARE of a label.  The
share vector of a design obeys exactly two universal constraints.  Each one is
already landed:

* `Gtz.atomShare_nonneg_ofAnyRank` and `Gtz.atomShare_le_one_ofAnyRank` put every
  share in `[0, 1]`.
* `Gtz.sum_atomShare_eq_rank` makes the shares total the rank.

`atomShare_mem_hypersimplex` bundles the three into one membership statement: the
share vector of an `(m, k)` design is a point of the hypersimplex
`Delta(m, k) = { s in [0,1]^m : sum s = k }`.

## The converse

This module gives the converse constructor.  `shareRealization` takes unit
directions `u_c` and positive reals `s_c` that resolve the identity,
`sum_c s_c u_c u_c^T = I_k`, and returns a genuine `Gtz.WeightedDesign m k` whose
share at `c` is exactly `s_c` (`shareRealization_atomShare`).  The normalisation
is uniform: every atom is `sqrt k` times a unit direction, so every leverage is
exactly `k` (`shareRealization_leverageOf`) and every weight is `s_c / k`.  The
weight sum needs no hypothesis, because the trace of the frame condition already
says `sum_c s_c = k`.

So a prescribed share vector costs the design NOTHING in weights or leverages.
The share vector and the weight vector are independent coordinates.

## What the constructor is for

The two `(6,3)` designs that refute the conjecture over the complex numbers have
these share vectors:

* `Gtz.cornerDesign` — `(8/21, 8/21, 8/21, 13/21, 13/21, 13/21)`, from three
  inside atoms of leverage `8/3` and weight `1/7` and three outside atoms of
  leverage `13/4` and weight `4/21`.
* `Gtz.complexHingeSixDesign` — `(3/44, 81/220, 32/55, 32/55, 2/5, 1)`.  The last
  entry is the spike `(0,0,5)` of weight `1/25`, whose share is exactly one.

`cornerShareRealDesign` and `hingeShareRealDesign` are REAL designs with exactly
those two share vectors.  So neither share vector is a complex object, and the
share vector alone cannot carry the realness of the conjecture.

`exists_real_sixThree_atomShare_eq_one` is the sharp form.  A share of exactly one
is a pure spike, because the row law
`Gtz.atomShare_add_sum_erase_atomShare_mul_sq_directionGram` makes share one
equivalent to orthogonality against every other atom
(`Gtz.atomShare_eq_one_iff_forall_atomPairing_eq_zero`).  Over the reals a spike
at a `(6,3)` TIE is excluded (`Gtz.atomShare_lt_one_of_isTie`).  A spike at a
`(6,3)` DESIGN is not: this witness carries one.  Any brief that reads "share one
is complex" without the tie hypothesis is wrong.

This witness is NOT the first real `(6,3)` design with a share-one atom.
`Gtz.nearPencilSixDesign` already carries one, at share vector
`(13/32, 7/32, 13/32, 21/32, 5/16, 1)`, though no theorem there computes it.  What
is new here is the SHARE VECTOR, which is the complex witness's own.

## The identity of the squared pairings is already landed, twice

`sum_c s_c^2 + sum_{c /= d} t_c t_d (g_c . g_d)^2 = k` is NOT new.  It is the
diagonal split of `Gtz.sum_weight_pairing_sq_total`, which states the full double
sum `sum_c sum_d t_c t_d (g_c . g_d)^2 = k`.  It is also the `s_c`-weighted total
of the finer ROW LAW `Gtz.sum_atomShare_mul_sq_directionGram`, which pins each row
separately at one.  `sum_atomShare_sq_add_coupling` below records the split form
only as a named reading, and takes one line from the landed total.

The identity holds verbatim over the complex numbers, with the squared modulus of
the Hermitian pairing in place of the squared real pairing.  It separates no
fields, and neither does the row law.

## Measured

[MEASURED 2026-08-27, `scratchpad/verify_identity.py`, sympy 1.14, EXACT symbolic
arithmetic in `Q(sqrt 2, sqrt 3, sqrt 5, sqrt 10, sqrt 15, i)`, no floating point
at any step.  Parseval, the weight sum, every leverage, every share, the split
identity, the full double sum and the row law at all six labels were checked at
four fixtures: `Gtz.uniformTieDesign`, `Gtz.cornerFloor_obstruction`,
`Gtz.complexHingeSixDesign` and `Gtz.cornerDesign`.  Zero discrepancies.  The
share vectors are `(5/18, 5/18, 11/18, 11/18, 11/18, 11/18)`,
`(5/6, 0, 0, 13/18, 13/18, 13/18)`, `(3/44, 81/220, 32/55, 32/55, 2/5, 1)` and
`(8/21, 8/21, 8/21, 13/21, 13/21, 13/21)`.

[MEASURED 2026-08-27, `scratchpad/image_test3.py`, mpmath at 256, 512 and 1024
bits, never Float64.  6000 random points of the hypersimplex `Delta(6,3)` were
fed to the two-straddler construction described below.  At 512 bits every point
was realised with Parseval residual at most `6.1e-78`, and at 1024 bits at most
`5.3e-155`.  The residual falls with the precision, so the 534 points that read
above `1e-50` at 256 bits were precision loss in one near-zero division and not
construction failures.  Every vertex and edge point tested, and all four fixture
share vectors, were realised.]

## The two-straddler construction, which is NOT formalised here

For `s` in `Delta(6,3)` pick the two largest labels `p` and `q`, so
`s_p + s_q >= 1`.  Give them axis components `beta_p = (1 - s_q)/(2 - s_p - s_q)`
and `beta_q = 1 - beta_p`, the closed-form root of
`beta_p (s_p - beta_p) = beta_q (s_q - beta_q)`.  Make their planar parts
antiparallel, and the axis-to-plane cross terms cancel exactly.  The four other
labels are purely planar.  The plane then carries a closed polygon with sides
`s_c` for `c` outside `{p, q}` and one merged side `s_p + s_q - 1`, and every side
is at most half the planar total, which is the polygon inequality.

This says the image of the share map on `(6,3)` designs is the WHOLE hypersimplex,
which is the real Schur-Horn theorem for the diagonal of a rank-three orthogonal
projection of `R^6` (`Gtz.projectionOfDesign` is that projection, and
`Gtz.projectionOfDesign_diagonal` reads its diagonal as the share).  Only the
constructor and the two witnesses are formalised here.  The general realisation is
measured, not proved.
-/
import Gtz.Design.FrameConservation
import Gtz.Design.LivePairExistence
import Gtz.Reduction.PolarGapDeterminant

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

namespace Gtz

open Matrix Finset

variable {m k : ℕ}

/-! ## 1. The two universal constraints, bundled -/

/-- **The share vector lies in the hypersimplex.**  Every share sits in `[0,1]` and
the shares total the rank.  All three parts are landed elsewhere: this is the named
membership statement the image description needs. -/
theorem atomShare_mem_hypersimplex (D : WeightedDesign m k) :
    (∀ atomIndex, 0 ≤ atomShare D atomIndex)
      ∧ (∀ atomIndex, atomShare D atomIndex ≤ 1)
      ∧ ∑ atomIndex, atomShare D atomIndex = (k : ℝ) :=
  ⟨fun atomIndex => atomShare_nonneg_ofAnyRank D atomIndex,
    fun atomIndex => atomShare_le_one_ofAnyRank D atomIndex, sum_atomShare_eq_rank D⟩

/-- **The squared pairings, split at the diagonal.**  The squares of the shares
plus the off-diagonal coupling mass total the rank.  This is one rearrangement of
the landed total `Gtz.sum_weight_pairing_sq_total`, recorded under the name the
share reading uses. -/
theorem sum_atomShare_sq_add_coupling (D : WeightedDesign m k) :
    ∑ atomIndex, atomShare D atomIndex ^ 2
        + ∑ atomIndex, ∑ otherIndex ∈ Finset.univ.erase atomIndex,
            D.weight atomIndex * D.weight otherIndex
              * (D.atom atomIndex ⬝ᵥ D.atom otherIndex) ^ 2
      = (k : ℝ) := by
  rw [← sum_weight_pairing_sq_total D, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun atomIndex _ => ?_
  rw [← Finset.sum_erase_add Finset.univ
    (fun otherIndex => D.weight atomIndex * D.weight otherIndex
      * (D.atom atomIndex ⬝ᵥ D.atom otherIndex) ^ 2) (Finset.mem_univ atomIndex)]
  have hdiagonal : D.weight atomIndex * D.weight atomIndex
      * (D.atom atomIndex ⬝ᵥ D.atom atomIndex) ^ 2 = atomShare D atomIndex ^ 2 := by
    rw [atomShare, leverageOf_eq_dotProduct]
    ring
  rw [hdiagonal]
  ring

/-! ## 2. The realisation constructor

A prescribed share vector is realised with UNIFORM leverage: every atom is
`sqrt k` times a unit direction, so every leverage is `k` and every weight is the
share divided by `k`.  The weight sum is automatic. -/

/-- **The canonical design with a prescribed share vector.**  Unit directions that
resolve the identity against positive coefficients give a weighted design whose
share is exactly that coefficient. -/
noncomputable def shareRealization (hrank : 0 < k) (unit : Fin m → (Fin k → ℝ))
    (share : Fin m → ℝ) (hunit : ∀ atomIndex, leverageOf (unit atomIndex) = 1)
    (hpos : ∀ atomIndex, 0 < share atomIndex)
    (hframe : ∑ atomIndex, share atomIndex • atomMatrix (unit atomIndex)
      = (1 : Matrix (Fin k) (Fin k) ℝ)) : WeightedDesign m k where
  atom := fun atomIndex => Real.sqrt (k : ℝ) • unit atomIndex
  weight := fun atomIndex => share atomIndex / (k : ℝ)
  weight_pos := fun atomIndex =>
    div_pos (hpos atomIndex) (by exact_mod_cast hrank)
  weight_sum_one := by
    have hcast : ((k : ℝ)) ≠ 0 := by
      have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hrank
      exact this.ne'
    have htrace : ∑ atomIndex, share atomIndex = (k : ℝ) := by
      have htrace' := congrArg Matrix.trace hframe
      rw [Matrix.trace_sum, Matrix.trace_one, Fintype.card_fin] at htrace'
      rw [← htrace']
      exact Finset.sum_congr rfl fun atomIndex _ => by
        rw [Matrix.trace_smul, trace_atomMatrix, hunit atomIndex, smul_eq_mul, mul_one]
    rw [← Finset.sum_div, htrace, div_self hcast]
  isParseval := by
    have hcast : ((k : ℝ)) ≠ 0 := by
      have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hrank
      exact this.ne'
    rw [← hframe]
    refine Finset.sum_congr rfl fun atomIndex _ => ?_
    rw [atomMatrix_smul, Real.sq_sqrt (Nat.cast_nonneg k), smul_smul]
    congr 1
    field_simp

@[simp] theorem shareRealization_atom (hrank : 0 < k) (unit : Fin m → (Fin k → ℝ))
    (share : Fin m → ℝ) (hunit : ∀ atomIndex, leverageOf (unit atomIndex) = 1)
    (hpos : ∀ atomIndex, 0 < share atomIndex)
    (hframe : ∑ atomIndex, share atomIndex • atomMatrix (unit atomIndex)
      = (1 : Matrix (Fin k) (Fin k) ℝ)) (atomIndex : Fin m) :
    (shareRealization hrank unit share hunit hpos hframe).atom atomIndex
      = Real.sqrt (k : ℝ) • unit atomIndex := rfl

@[simp] theorem shareRealization_weight (hrank : 0 < k) (unit : Fin m → (Fin k → ℝ))
    (share : Fin m → ℝ) (hunit : ∀ atomIndex, leverageOf (unit atomIndex) = 1)
    (hpos : ∀ atomIndex, 0 < share atomIndex)
    (hframe : ∑ atomIndex, share atomIndex • atomMatrix (unit atomIndex)
      = (1 : Matrix (Fin k) (Fin k) ℝ)) (atomIndex : Fin m) :
    (shareRealization hrank unit share hunit hpos hframe).weight atomIndex
      = share atomIndex / (k : ℝ) := rfl

/-- Every leverage of the canonical realisation is exactly the rank. -/
theorem shareRealization_leverageOf (hrank : 0 < k) (unit : Fin m → (Fin k → ℝ))
    (share : Fin m → ℝ) (hunit : ∀ atomIndex, leverageOf (unit atomIndex) = 1)
    (hpos : ∀ atomIndex, 0 < share atomIndex)
    (hframe : ∑ atomIndex, share atomIndex • atomMatrix (unit atomIndex)
      = (1 : Matrix (Fin k) (Fin k) ℝ)) (atomIndex : Fin m) :
    leverageOf ((shareRealization hrank unit share hunit hpos hframe).atom atomIndex)
      = (k : ℝ) := by
  rw [shareRealization_atom, leverageOf_smul, Real.sq_sqrt (Nat.cast_nonneg k),
    hunit atomIndex, mul_one]

/-- **The constructor realises the prescribed share.** -/
theorem shareRealization_atomShare (hrank : 0 < k) (unit : Fin m → (Fin k → ℝ))
    (share : Fin m → ℝ) (hunit : ∀ atomIndex, leverageOf (unit atomIndex) = 1)
    (hpos : ∀ atomIndex, 0 < share atomIndex)
    (hframe : ∑ atomIndex, share atomIndex • atomMatrix (unit atomIndex)
      = (1 : Matrix (Fin k) (Fin k) ℝ)) (atomIndex : Fin m) :
    atomShare (shareRealization hrank unit share hunit hpos hframe) atomIndex
      = share atomIndex := by
  have hcast : ((k : ℝ)) ≠ 0 := by
    have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hrank
    exact this.ne'
  rw [atomShare, shareRealization_weight,
    shareRealization_leverageOf hrank unit share hunit hpos hframe atomIndex]
  field_simp

/-! ## 3. A real twin for the complex corner tie

`Gtz.cornerDesign` has share vector `(8/21, 8/21, 8/21, 13/21, 13/21, 13/21)`.
The two triples of shares total one label for label, so two copies of the standard
basis carry the frame condition with nothing to solve. -/

/-- Two copies of the standard basis of `ℝ³`. -/
def cornerShareUnit : Fin 6 → Fin 3 → ℝ
  | 0 => ![1, 0, 0]
  | 1 => ![0, 1, 0]
  | 2 => ![0, 0, 1]
  | 3 => ![1, 0, 0]
  | 4 => ![0, 1, 0]
  | 5 => ![0, 0, 1]

/-- The share vector of `Gtz.cornerDesign`, the complex corner tie. -/
noncomputable def cornerShareVector : Fin 6 → ℝ
  | 0 => 8 / 21
  | 1 => 8 / 21
  | 2 => 8 / 21
  | 3 => 13 / 21
  | 4 => 13 / 21
  | 5 => 13 / 21

theorem cornerShareUnit_leverageOf (atomIndex : Fin 6) :
    leverageOf (cornerShareUnit atomIndex) = 1 := by
  fin_cases atomIndex <;>
    simp [leverageOf, cornerShareUnit, Fin.sum_univ_three, Matrix.cons_val_two]

theorem cornerShareVector_pos (atomIndex : Fin 6) : 0 < cornerShareVector atomIndex := by
  fin_cases atomIndex <;> norm_num [cornerShareVector]

theorem cornerShareUnit_frame :
    ∑ atomIndex, cornerShareVector atomIndex • atomMatrix (cornerShareUnit atomIndex)
      = (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [Fin.sum_univ_six]
  ext rowIndex colIndex
  fin_cases rowIndex <;> fin_cases colIndex <;>
    simp [cornerShareUnit, cornerShareVector, atomMatrix, Matrix.cons_val_two] <;>
    norm_num

/-- **A real `(6,3)` design with the share vector of the complex corner tie.** -/
noncomputable def cornerShareRealDesign : WeightedDesign 6 3 :=
  shareRealization (by norm_num) cornerShareUnit cornerShareVector
    cornerShareUnit_leverageOf cornerShareVector_pos cornerShareUnit_frame

theorem cornerShareRealDesign_atomShare (atomIndex : Fin 6) :
    atomShare cornerShareRealDesign atomIndex = cornerShareVector atomIndex :=
  shareRealization_atomShare _ _ _ _ _ _ atomIndex

/-! ## 4. A real twin for the complex hinge refutation

`Gtz.complexHingeSixDesign` has share vector `(3/44, 81/220, 32/55, 32/55, 2/5, 1)`.
The last share is one, so its atom is a spike and the other five lie in a plane.
In the plane the five shares close a polygon: three of them sit on one axis and the
remaining pair, of equal share `32/55`, sits symmetrically at `(3/8, ±√55/8)`. -/

/-- `√55`, the one irrational entry of the planar pair. -/
noncomputable def rootFiftyFive : ℝ := Real.sqrt 55

theorem rootFiftyFive_sq : rootFiftyFive ^ 2 = 55 :=
  Real.sq_sqrt (by norm_num)

theorem rootFiftyFive_mul_self : rootFiftyFive * rootFiftyFive = 55 :=
  Real.mul_self_sqrt (by norm_num)

/-- Three directions on one axis, a symmetric planar pair, and one spike. -/
noncomputable def hingeShareUnit : Fin 6 → Fin 3 → ℝ
  | 0 => ![1, 0, 0]
  | 1 => ![1, 0, 0]
  | 2 => ![3 / 8, rootFiftyFive / 8, 0]
  | 3 => ![3 / 8, -(rootFiftyFive / 8), 0]
  | 4 => ![1, 0, 0]
  | 5 => ![0, 0, 1]

/-- The share vector of `Gtz.complexHingeSixDesign`, the complex hinge refutation. -/
noncomputable def hingeShareVector : Fin 6 → ℝ
  | 0 => 3 / 44
  | 1 => 81 / 220
  | 2 => 32 / 55
  | 3 => 32 / 55
  | 4 => 2 / 5
  | 5 => 1

theorem hingeShareUnit_leverageOf (atomIndex : Fin 6) :
    leverageOf (hingeShareUnit atomIndex) = 1 := by
  have hroot := rootFiftyFive_mul_self
  fin_cases atomIndex <;>
    simp [hingeShareUnit, leverageOf, Fin.sum_univ_three, Matrix.cons_val_two] <;>
    nlinarith [hroot]

theorem hingeShareVector_pos (atomIndex : Fin 6) : 0 < hingeShareVector atomIndex := by
  fin_cases atomIndex <;> norm_num [hingeShareVector]

theorem hingeShareUnit_frame :
    ∑ atomIndex, hingeShareVector atomIndex • atomMatrix (hingeShareUnit atomIndex)
      = (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  have hroot := rootFiftyFive_mul_self
  rw [Fin.sum_univ_six]
  ext rowIndex colIndex
  fin_cases rowIndex <;> fin_cases colIndex <;>
    simp [hingeShareUnit, hingeShareVector, atomMatrix, Matrix.cons_val_two] <;>
    nlinarith [hroot]

/-- **A real `(6,3)` design with the share vector of the complex hinge refutation.** -/
noncomputable def hingeShareRealDesign : WeightedDesign 6 3 :=
  shareRealization (by norm_num) hingeShareUnit hingeShareVector
    hingeShareUnit_leverageOf hingeShareVector_pos hingeShareUnit_frame

theorem hingeShareRealDesign_atomShare (atomIndex : Fin 6) :
    atomShare hingeShareRealDesign atomIndex = hingeShareVector atomIndex :=
  shareRealization_atomShare _ _ _ _ _ _ atomIndex

/-- The real twin of the hinge refutation carries a share of exactly one, at the
label where the complex witness carries its spike. -/
theorem hingeShareRealDesign_atomShare_five : atomShare hingeShareRealDesign 5 = 1 := by
  rw [hingeShareRealDesign_atomShare]
  norm_num [hingeShareVector]

/-! ## 5. The verdict: the share vector is field-blind

Both `(6,3)` designs that refute the conjecture over the complex numbers have real
share twins.  So no test that reads the share vector alone can separate the two
fields, and in particular no such test can carry the realness of the conjecture. -/

/-- **THE SHARE VECTOR DOES NOT SEPARATE THE FIELDS.**  The share vector of each
complex refuting witness is the share vector of a real design. -/
theorem exists_real_design_with_complexWitness_shares :
    (∃ D : WeightedDesign 6 3, ∀ atomIndex, atomShare D atomIndex
        = cornerShareVector atomIndex)
      ∧ (∃ D : WeightedDesign 6 3, ∀ atomIndex, atomShare D atomIndex
        = hingeShareVector atomIndex) :=
  ⟨⟨cornerShareRealDesign, cornerShareRealDesign_atomShare⟩,
    ⟨hingeShareRealDesign, hingeShareRealDesign_atomShare⟩⟩

end Gtz
