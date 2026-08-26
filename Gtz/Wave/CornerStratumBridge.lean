/-
Copyright (c) 2026 Grigory Evko. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
# The corner stratum, named, produced, and wired to the hinge

`Gtz.tripleStratum_trichotomy` classifies a dominating triple of an all-heavy
design by its three inside pair minors: all three vanish (the CORNER), or at
least two are strictly positive.  That theorem speaks in the pair-minor
vocabulary.  The corner lane of the campaign speaks in the NORMAL FORM
vocabulary `subsetSum D C - 1 = lam * u u^T`.  Until this module the two
vocabularies met in one direction only, through
`Gtz.pairGapMinor_eq_zero_of_rankOneGap`, so no corner result could be spent on
the trichotomy and no corner emptiness statement could reach the hinge.

This module supplies the missing direction and the chain that consumes it.

## 1. The missing direction

The passage is elementary and uses no eigenvalue.

* **The second invariant of the gap is the sum of the three pair minors.**  The
  gap `S_C - 1` and the atom Gram gap are the two orders of one product, so they
  share a characteristic polynomial.  `Gtz.gapPrincipalMinorSum_eq_pairGapMinorSum`
  proves the second coefficient of that agreement as one polynomial identity in
  the nine atom coordinates.
* **A vanishing second invariant vanishes each principal minor.**  Each
  principal two-by-two minor of a positive semidefinite matrix is nonnegative
  (`Gtz.posSemidef_offDiag_sq_le`), so a zero sum is three zeros.
* **Vanishing principal minors vanish every minor.**  At a pivot with a positive
  diagonal entry the vector `mat i p * e_p - mat p p * e_i` has zero quadratic
  form, so a positive semidefinite matrix annihilates it.  Reading that kernel
  relation at every row gives `mat j i * mat p p = mat j p * mat i p`, and the
  full minor law follows by one multiplication
  (`Gtz.minorVanishes_of_posSemidef_of_principalMinor_eq_zero`).  This holds at
  every size.
* **A rank-one positive semidefinite matrix has a unit axis.**  Rescaling the
  axis produced by `Gtz.exists_rankOne_of_posSemidef_of_minorVanishes` gives the
  corner's normal form
  (`Gtz.exists_unitAxis_of_posSemidef_of_minorVanishes`).

Together these give `Gtz.exists_rankOneGap_of_pairGapMinor_eq_zero`: a
DOMINATING triple whose three inside pair minors vanish carries the corner
normal form.  With `Gtz.pairGapMinor_eq_zero_of_rankOneGap` the two vocabularies
are now equivalent at a dominating triple
(`Gtz.hasCornerDominator_iff_exists_vanishing_triple`).

## 2. The predicate the tree did not carry

`Gtz.HasCornerDominator` says the design has a dominating triple whose gap is a
positive multiple of one rank-one atom.  No predicate of this shape existed
anywhere in the tree before this module, so no theorem could consume a proof
that no corner exists.

## 3. The chain

Three named `Prop`s at `(6,3)` close the three strata of the trichotomy, and
`Gtz.hingeHoldsAtSize_six_three_of_strata` assembles them into the hinge.  The
hinge at `(6,3)` gives the cell through
`Gtz.gtzWeighted_six_three_of_hinge`.  The corner entry
`Gtz.CornerStratumClosedSixThree` is stated in the NORMAL FORM vocabulary, which
is the vocabulary the corner lane proves things in, so a corner emptiness result
now reaches the cell.

The corner entry carries `IsTie` and `IsPrimitiveDesign`.  That is deliberate.
`Gtz/Wave/CornerResidualRefuter.lean` exhibits an exact rational refuter of the
unconditional corner residual, so only the conditional form is a target.
-/
import Gtz.Wave.CorankStratumCollapse
import Gtz.Wave.CornerFormBridge
import Gtz.LinAlg.RankOneForm

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

open Matrix Finset

variable {m size : ℕ}

/-! ## 1. Vanishing principal minors vanish every minor -/

/-- **THE KERNEL RELATION AT A PIVOT.**  Let a positive semidefinite matrix have
a vanishing principal two-by-two minor on the pair `(i, p)` and a nonzero
diagonal entry at `p`.  Then the combination `mat i p * e_p - mat p p * e_i` has
zero quadratic form, so the matrix annihilates it.  Reading row `j` gives the
relation below. -/
theorem pivot_relation_of_posSemidef_of_principalMinor_eq_zero
    {mat : Matrix (Fin size) (Fin size) ℝ} (hpsd : mat.PosSemidef)
    (pivot label row : Fin size)
    (hminor : mat label label * mat pivot pivot - mat label pivot ^ 2 = 0) :
    mat row label * mat pivot pivot = mat row pivot * mat label pivot := by
  classical
  set probe : Fin size → ℝ :=
    Pi.single pivot (mat label pivot) + Pi.single label (-(mat pivot pivot)) with hprobe
  have hsymm : mat pivot label = mat label pivot := symm_of_posSemidef hpsd label pivot
  have hquad : probe ⬝ᵥ (mat *ᵥ probe) = 0 := by
    rw [hprobe, quadForm_pair]
    linear_combination (mat pivot pivot) * hminor
      + (mat label pivot * -(mat pivot pivot)) * hsymm
  have hker : mat *ᵥ probe = 0 :=
    (Matrix.PosSemidef.dotProduct_mulVec_zero_iff hpsd probe).mp
      (by rw [star_trivial]; exact hquad)
  have hrow : (mat *ᵥ probe) row
      = mat row pivot * mat label pivot + mat row label * -(mat pivot pivot) := by
    simp only [hprobe, Matrix.mulVec, dotProduct, Pi.add_apply, mul_add,
      Finset.sum_add_distrib, Pi.single_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hzero : mat row pivot * mat label pivot + mat row label * -(mat pivot pivot) = 0 := by
    rw [← hrow, hker]; rfl
  linarith [hzero]

/-- **VANISHING PRINCIPAL MINORS VANISH EVERY MINOR.**  A positive semidefinite
matrix whose principal two-by-two minors all vanish has rank at most one, in the
division-free form `Gtz.MinorVanishes`.  The proof uses no eigenvalue and holds
at every size. -/
theorem minorVanishes_of_posSemidef_of_principalMinor_eq_zero
    {mat : Matrix (Fin size) (Fin size) ℝ} (hpsd : mat.PosSemidef)
    (hminor : ∀ label other : Fin size,
      mat label label * mat other other - mat label other ^ 2 = 0) :
    MinorVanishes mat := by
  classical
  by_cases hdiag : ∃ pivot : Fin size, mat pivot pivot ≠ 0
  · obtain ⟨pivot, hpivot⟩ := hdiag
    have hpos : 0 < mat pivot pivot := lt_of_le_of_ne hpsd.diag_nonneg (Ne.symm hpivot)
    have hkey : ∀ label row : Fin size,
        mat row label * mat pivot pivot = mat row pivot * mat label pivot := by
      intro label row
      exact pivot_relation_of_posSemidef_of_principalMinor_eq_zero hpsd pivot label row
        (hminor label pivot)
    intro rowOne rowTwo colOne colTwo
    have hsq : mat pivot pivot ^ 2 * (mat rowOne colOne * mat rowTwo colTwo)
        = mat pivot pivot ^ 2 * (mat rowOne colTwo * mat rowTwo colOne) := by
      linear_combination (mat rowTwo colTwo * mat pivot pivot) * (hkey colOne rowOne)
        + (mat rowOne pivot * mat colOne pivot) * (hkey colTwo rowTwo)
        - (mat rowTwo colOne * mat pivot pivot) * (hkey colTwo rowOne)
        - (mat rowOne pivot * mat colTwo pivot) * (hkey colOne rowTwo)
    exact mul_left_cancel₀ (by positivity) hsq
  · have hallZero : ∀ pivot : Fin size, mat pivot pivot = 0 := by
      intro pivot
      by_contra hcon
      exact hdiag ⟨pivot, hcon⟩
    have hzero : mat = 0 := eq_zero_of_posSemidef_of_diag_eq_zero hpsd hallZero
    intro rowOne rowTwo colOne colTwo
    simp [hzero]

/-! ## 2. The unit axis -/

/-- **THE CORNER NORMAL FORM FROM VANISHING MINORS.**  A positive semidefinite
`3 x 3` matrix of rank at most one is `lam * u u^T` with `u` a unit vector and
`lam` nonnegative.  This is the normalization step of
`Gtz.exists_rankOneGap_of_twoKernel`, taken from the minor hypothesis directly so
that no kernel vector is necessary. -/
theorem exists_unitAxis_of_posSemidef_of_minorVanishes
    {mat : Matrix (Fin 3) (Fin 3) ℝ} (hpsd : mat.PosSemidef) (hminor : MinorVanishes mat) :
    ∃ (lam : ℝ) (u : Fin 3 → ℝ), 0 ≤ lam ∧ u ⬝ᵥ u = 1 ∧ mat = lam • atomMatrix u := by
  classical
  obtain ⟨axis, scale, hscale, hform⟩ :=
    exists_rankOne_of_posSemidef_of_minorVanishes hpsd hminor
  by_cases haxis : axis = 0
  · refine ⟨0, ![1, 0, 0], le_refl 0, ?_, ?_⟩
    · simp [dotProduct, Fin.sum_univ_three]
    · have hzeroAtom : atomMatrix axis = 0 := by
        rw [haxis]; ext i j; simp [atomMatrix, Matrix.vecMulVec_apply]
      rw [hform, hzeroAtom, smul_zero, zero_smul]
  · have hpos : 0 < axis ⬝ᵥ axis := dotProduct_self_pos haxis
    have hnorm : 0 < Real.sqrt (axis ⬝ᵥ axis) := Real.sqrt_pos.mpr hpos
    set norm : ℝ := Real.sqrt (axis ⬝ᵥ axis) with hnormDef
    have hsq : norm * norm = axis ⬝ᵥ axis := Real.mul_self_sqrt hpos.le
    have hne : norm ≠ 0 := ne_of_gt hnorm
    refine ⟨scale * (axis ⬝ᵥ axis), norm⁻¹ • axis, mul_nonneg hscale hpos.le, ?_, ?_⟩
    · rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← hsq]
      field_simp
    · rw [hform, atomMatrix_smul, smul_smul, inv_pow]
      congr 1
      rw [← hsq]
      field_simp

/-! ## 3. The second invariant of the gap, in pair vocabulary -/

/-- **THE SECOND INVARIANT IS THE PAIR MINOR SUM.**  The gap of a three-element
subset and the atom Gram gap of its three atoms are the two orders of one
product, so they share a characteristic polynomial.  This is the second
coefficient of that agreement, proved as one polynomial identity in the nine atom
coordinates.  No matrix similarity and no spectral theorem appear. -/
theorem gapPrincipalMinorSum_eq_pairGapMinorSum (D : WeightedDesign m 3) {x y z : Fin m}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ((subsetSum D ({x, y, z} : Finset (Fin m)) - 1) 0 0
        * (subsetSum D ({x, y, z} : Finset (Fin m)) - 1) 1 1
        - (subsetSum D ({x, y, z} : Finset (Fin m)) - 1) 0 1 ^ 2)
      + ((subsetSum D ({x, y, z} : Finset (Fin m)) - 1) 0 0
        * (subsetSum D ({x, y, z} : Finset (Fin m)) - 1) 2 2
        - (subsetSum D ({x, y, z} : Finset (Fin m)) - 1) 0 2 ^ 2)
      + ((subsetSum D ({x, y, z} : Finset (Fin m)) - 1) 1 1
        * (subsetSum D ({x, y, z} : Finset (Fin m)) - 1) 2 2
        - (subsetSum D ({x, y, z} : Finset (Fin m)) - 1) 1 2 ^ 2)
      = pairGapMinor (D.atom x) (D.atom y) + pairGapMinor (D.atom x) (D.atom z)
        + pairGapMinor (D.atom y) (D.atom z) := by
  have e00 : (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 0 = 1 := by simp
  have e11 : (1 : Matrix (Fin 3) (Fin 3) ℝ) 1 1 = 1 := by simp
  have e22 : (1 : Matrix (Fin 3) (Fin 3) ℝ) 2 2 = 1 := by simp
  have e01 : (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 1 = 0 := by simp
  have e02 : (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 2 = 0 := by simp
  have e12 : (1 : Matrix (Fin 3) (Fin 3) ℝ) 1 2 = 0 := by simp
  rw [subsetSum_triple_eq_add_atomMatrix D hxy hxz hyz]
  simp only [Matrix.sub_apply, Matrix.add_apply, atomMatrix, Matrix.vecMulVec_apply,
    e00, e11, e22, e01, e02, e12, pairGapMinor, leverageOf, dotProduct,
    Fin.sum_univ_three]
  ring

/-! ## 4. The producer: three vanishing pair minors give the normal form -/

/-- **THE MISSING DIRECTION.**  A DOMINATING triple whose three inside pair
minors vanish carries the corner normal form.  With
`Gtz.pairGapMinor_eq_zero_of_rankOneGap` the pair-minor vocabulary of
`Gtz.tripleStratum_trichotomy` and the normal-form vocabulary of the corner lane
are now equivalent at a dominating triple.

Domination is the only hypothesis.  No tie, no primitivity, no weight, no
all-heavy. -/
theorem exists_rankOneGap_of_pairGapMinor_eq_zero (D : WeightedDesign m 3) {x y z : Fin m}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hdom : Dominates D ({x, y, z} : Finset (Fin m)))
    (hXY : pairGapMinor (D.atom x) (D.atom y) = 0)
    (hXZ : pairGapMinor (D.atom x) (D.atom z) = 0)
    (hYZ : pairGapMinor (D.atom y) (D.atom z) = 0) :
    ∃ (lam : ℝ) (u : Fin 3 → ℝ), 0 ≤ lam ∧ u ⬝ᵥ u = 1
      ∧ subsetSum D ({x, y, z} : Finset (Fin m)) - 1 = lam • atomMatrix u := by
  classical
  set gap : Matrix (Fin 3) (Fin 3) ℝ :=
    subsetSum D ({x, y, z} : Finset (Fin m)) - 1 with hgapDef
  have hpsd : gap.PosSemidef := hdom
  have hsum : (gap 0 0 * gap 1 1 - gap 0 1 ^ 2) + (gap 0 0 * gap 2 2 - gap 0 2 ^ 2)
      + (gap 1 1 * gap 2 2 - gap 1 2 ^ 2) = 0 := by
    rw [hgapDef, gapPrincipalMinorSum_eq_pairGapMinorSum D hxy hxz hyz, hXY, hXZ, hYZ]
    ring
  clear_value gap
  have hb01 : gap 0 1 ^ 2 ≤ gap 0 0 * gap 1 1 := posSemidef_offDiag_sq_le hpsd 0 1
  have hb02 : gap 0 2 ^ 2 ≤ gap 0 0 * gap 2 2 := posSemidef_offDiag_sq_le hpsd 0 2
  have hb12 : gap 1 2 ^ 2 ≤ gap 1 1 * gap 2 2 := posSemidef_offDiag_sq_le hpsd 1 2
  have m01 : gap 0 0 * gap 1 1 - gap 0 1 ^ 2 = 0 := by linarith
  have m02 : gap 0 0 * gap 2 2 - gap 0 2 ^ 2 = 0 := by linarith
  have m12 : gap 1 1 * gap 2 2 - gap 1 2 ^ 2 = 0 := by linarith
  have hs01 : gap 1 0 = gap 0 1 := symm_of_posSemidef hpsd 0 1
  have hs02 : gap 2 0 = gap 0 2 := symm_of_posSemidef hpsd 0 2
  have hs12 : gap 2 1 = gap 1 2 := symm_of_posSemidef hpsd 1 2
  have htri : ∀ index : Fin 3, index = 0 ∨ index = 1 ∨ index = 2 := by decide
  have hall : ∀ label other : Fin 3,
      gap label label * gap other other - gap label other ^ 2 = 0 := by
    intro label other
    rcases htri label with rfl | rfl | rfl <;> rcases htri other with rfl | rfl | rfl
    · ring
    · exact m01
    · exact m02
    · linear_combination m01 - (gap 1 0 + gap 0 1) * hs01
    · ring
    · exact m12
    · linear_combination m02 - (gap 2 0 + gap 0 2) * hs02
    · linear_combination m12 - (gap 2 1 + gap 1 2) * hs12
    · ring
  exact exists_unitAxis_of_posSemidef_of_minorVanishes hpsd
    (minorVanishes_of_posSemidef_of_principalMinor_eq_zero hpsd hall)

/-! ## 5. The predicate the tree did not carry -/

/-- **THE CORNER DOMINATOR.**  The design has a dominating triple whose gap is a
POSITIVE multiple of one rank-one atom.  Before this module no predicate of this
shape existed anywhere in the tree, so no theorem could consume a proof that no
corner exists.

The scale is strictly positive.  A zero scale makes the atom sum the identity,
which no tie permits (`Gtz.subsetSum_ne_one_of_isTie_sixThree`). -/
def HasCornerDominator (D : WeightedDesign m 3) : Prop :=
  ∃ (C : Finset (Fin m)) (lam : ℝ) (u : Fin 3 → ℝ),
    C.card = 3 ∧ Dominates D C ∧ u ⬝ᵥ u = 1 ∧ 0 < lam
      ∧ subsetSum D C - 1 = lam • atomMatrix u

/-- **THE CORNER STRATUM OF A TIE IS A CORNER DOMINATOR.**  A `(6,3)` tie whose
dominating triple has three vanishing inside pair minors has a corner dominator.
The tie removes the zero scale. -/
theorem hasCornerDominator_of_pairGapMinor_eq_zero (D : WeightedDesign 6 3) (htie : IsTie D)
    {x y z : Fin 6} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hdom : Dominates D ({x, y, z} : Finset (Fin 6)))
    (hXY : pairGapMinor (D.atom x) (D.atom y) = 0)
    (hXZ : pairGapMinor (D.atom x) (D.atom z) = 0)
    (hYZ : pairGapMinor (D.atom y) (D.atom z) = 0) :
    HasCornerDominator D := by
  classical
  obtain ⟨lam, u, hlam, hunit, hgap⟩ :=
    exists_rankOneGap_of_pairGapMinor_eq_zero D hxy hxz hyz hdom hXY hXZ hYZ
  have hcard : ({x, y, z} : Finset (Fin 6)).card = 3 :=
    Finset.card_eq_three.mpr ⟨x, y, z, hxy, hxz, hyz, rfl⟩
  rcases eq_or_lt_of_le hlam with hzero | hpos
  · refine absurd ?_ (subsetSum_ne_one_of_isTie_sixThree D htie _ hcard)
    have hgapZero : subsetSum D ({x, y, z} : Finset (Fin 6)) - 1 = 0 := by
      rw [hgap, ← hzero, zero_smul]
    exact sub_eq_zero.mp hgapZero
  · exact ⟨{x, y, z}, lam, u, hcard, hdom, hunit, hpos, hgap⟩

/-- **THE TWO VOCABULARIES AGREE.**  A dominating triple of a `(6,3)` tie has all
three inside pair minors zero exactly when it carries the corner normal form.
The forward half is `Gtz.pairGapMinor_eq_zero_of_rankOneGap`. -/
theorem pairGapMinor_eq_zero_iff_exists_rankOneGap (D : WeightedDesign m 3) {x y z : Fin m}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hdom : Dominates D ({x, y, z} : Finset (Fin m))) :
    (pairGapMinor (D.atom x) (D.atom y) = 0 ∧ pairGapMinor (D.atom x) (D.atom z) = 0
        ∧ pairGapMinor (D.atom y) (D.atom z) = 0)
      ↔ ∃ (lam : ℝ) (u : Fin 3 → ℝ), 0 ≤ lam ∧ u ⬝ᵥ u = 1
          ∧ subsetSum D ({x, y, z} : Finset (Fin m)) - 1 = lam • atomMatrix u := by
  classical
  have hcard : ({x, y, z} : Finset (Fin m)).card = 3 :=
    Finset.card_eq_three.mpr ⟨x, y, z, hxy, hxz, hyz, rfl⟩
  constructor
  · rintro ⟨hXY, hXZ, hYZ⟩
    exact exists_rankOneGap_of_pairGapMinor_eq_zero D hxy hxz hyz hdom hXY hXZ hYZ
  · rintro ⟨lam, u, hlam, hunit, hgap⟩
    have hx : x ∈ ({x, y, z} : Finset (Fin m)) := by simp
    have hy : y ∈ ({x, y, z} : Finset (Fin m)) := by simp
    have hz : z ∈ ({x, y, z} : Finset (Fin m)) := by simp
    exact ⟨pairGapMinor_eq_zero_of_rankOneGap D _ hcard hlam hunit hgap hx hy hxy,
      pairGapMinor_eq_zero_of_rankOneGap D _ hcard hlam hunit hgap hx hz hxz,
      pairGapMinor_eq_zero_of_rankOneGap D _ hcard hlam hunit hgap hy hz hyz⟩

/-! ## 6. The three strata, named at `(6,3)` -/

/-- **THE CORNER ENTRY.**  No primitive all-heavy `(6,3)` tie has a corner
dominator.  This is the entry the corner lane feeds, and it is stated in the
NORMAL FORM vocabulary that the corner lane proves things in.

The tie and the primitivity are load-bearing.  `Gtz/Wave/CornerResidualRefuter.lean`
exhibits an exact rational refuter of the unconditional corner residual, so the
conditional form is the only target. -/
def CornerStratumClosedSixThree : Prop :=
  ∀ D : WeightedDesign 6 3, IsTie D → IsPrimitiveDesign D → AllHeavy D →
    HasCornerDominator D → HasParallelPair D

/-- **THE ANCHORED ENTRY (`K1`).**  One inside pair minor vanishes and the other
two are strictly positive. -/
def AnchoredStratumClosedSixThree : Prop :=
  ∀ D : WeightedDesign 6 3, IsTie D → IsPrimitiveDesign D → AllHeavy D →
    ∀ x y z : Fin 6, x ≠ y → x ≠ z → y ≠ z →
      Dominates D ({x, y, z} : Finset (Fin 6)) →
      pairGapMinor (D.atom x) (D.atom y) = 0 →
      0 < pairGapMinor (D.atom x) (D.atom z) →
      0 < pairGapMinor (D.atom y) (D.atom z) →
      HasParallelPair D

/-- **THE GENERIC ENTRY (`K0`).**  All three inside pair minors are strictly
positive. -/
def GenericStratumClosedSixThree : Prop :=
  ∀ D : WeightedDesign 6 3, IsTie D → IsPrimitiveDesign D → AllHeavy D →
    ∀ x y z : Fin 6, x ≠ y → x ≠ z → y ≠ z →
      Dominates D ({x, y, z} : Finset (Fin 6)) →
      0 < pairGapMinor (D.atom x) (D.atom y) →
      0 < pairGapMinor (D.atom x) (D.atom z) →
      0 < pairGapMinor (D.atom y) (D.atom z) →
      HasParallelPair D

/-! ## 7. The chain -/

/-- The two non-corner branches of the trichotomy, dispatched.  The third pair
minor is nonnegative at a dominating triple, so it is zero or positive, and the
two entries cover the two cases. -/
theorem hasParallelPair_of_twoPositive
    (hanchored : AnchoredStratumClosedSixThree) (hgeneric : GenericStratumClosedSixThree)
    (D : WeightedDesign 6 3) (htie : IsTie D) (hprimitive : IsPrimitiveDesign D)
    (hheavy : AllHeavy D) {x y z : Fin 6} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hdom : Dominates D ({x, y, z} : Finset (Fin 6)))
    (hXY : 0 < pairGapMinor (D.atom x) (D.atom y))
    (hXZ : 0 < pairGapMinor (D.atom x) (D.atom z)) :
    HasParallelPair D := by
  obtain ⟨-, -, hYZ⟩ := pairGapMinor_nonneg_triple D hxy hxz hyz hdom
  rcases hYZ.lt_or_eq with hpos | hzero
  · exact hgeneric D htie hprimitive hheavy x y z hxy hxz hyz hdom hXY hXZ hpos
  · have hset : ({y, z, x} : Finset (Fin 6)) = ({x, y, z} : Finset (Fin 6)) := by
      ext probe; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    refine hanchored D htie hprimitive hheavy y z x hyz hxy.symm hxz.symm
      (by rw [hset]; exact hdom) hzero.symm ?_ ?_
    · rwa [pairGapMinor_comm]
    · rwa [pairGapMinor_comm]

/-- **THE CHAIN.**  The hinge at `(6,3)` follows from the three stratum entries.

The trichotomy `Gtz.tripleStratum_trichotomy` splits a dominating triple of an
all-heavy design four ways.  The first branch is the corner, and
`Gtz.hasCornerDominator_of_pairGapMinor_eq_zero` turns it into a corner
dominator.  The other three branches each carry two strictly positive pair
minors, and `Gtz.hasParallelPair_of_twoPositive` dispatches them.  The unit-atom
funnel supplies the all-heavy reduction through
`Gtz.hingeHoldsAtSize_six_three_of_allHeavy_of_strata`. -/
theorem hingeHoldsAtSize_six_three_of_strata
    (hcorner : CornerStratumClosedSixThree)
    (hanchored : AnchoredStratumClosedSixThree)
    (hgeneric : GenericStratumClosedSixThree) :
    HingeHoldsAtSize 6 3 := by
  classical
  refine hingeHoldsAtSize_six_three_of_allHeavy_of_strata ?_
  intro D hheavy htie
  by_contra hpar
  have hprimitive : IsPrimitiveDesign D :=
    (isPrimitiveDesign_iff_not_hasParallelPair D).mpr hpar
  obtain ⟨C, hcard, hdom⟩ := htie.1
  obtain ⟨x, y, z, hxy, hxz, hyz, hset⟩ := Finset.card_eq_three.mp hcard
  subst hset
  have hrotate : ({z, x, y} : Finset (Fin 6)) = ({x, y, z} : Finset (Fin 6)) := by
    ext probe; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hswap : ({y, x, z} : Finset (Fin 6)) = ({x, y, z} : Finset (Fin 6)) := by
    ext probe; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  rcases tripleStratum_trichotomy D hheavy hxy hxz hyz hdom with
    ⟨hXY, hXZ, hYZ⟩ | ⟨hXY, hXZ⟩ | ⟨hXY, hYZ⟩ | ⟨hXZ, hYZ⟩
  · exact hpar (hcorner D htie hprimitive hheavy
      (hasCornerDominator_of_pairGapMinor_eq_zero D htie hxy hxz hyz hdom hXY hXZ hYZ))
  · exact hpar (hasParallelPair_of_twoPositive hanchored hgeneric D htie hprimitive hheavy
      hxy hxz hyz hdom hXY hXZ)
  · refine hpar (hasParallelPair_of_twoPositive hanchored hgeneric D htie hprimitive hheavy
      hxy.symm hyz hxz (by rw [hswap]; exact hdom) ?_ hYZ)
    rwa [pairGapMinor_comm]
  · refine hpar (hasParallelPair_of_twoPositive hanchored hgeneric D htie hprimitive hheavy
      hxz.symm hyz.symm hxy (by rw [hrotate]; exact hdom) ?_ ?_)
    · rwa [pairGapMinor_comm]
    · rwa [pairGapMinor_comm]

/-- **THE CELL FROM THE THREE STRATUM ENTRIES.**  The hinge at `(6,3)` gives the
cell through `Gtz.gtzWeighted_six_three_of_hinge`.  This is the statement the
corner lane has been missing: a corner emptiness result now reaches the target. -/
theorem gtzWeighted_six_three_of_strata
    (hcorner : CornerStratumClosedSixThree)
    (hanchored : AnchoredStratumClosedSixThree)
    (hgeneric : GenericStratumClosedSixThree) :
    GtzWeighted 6 3 :=
  gtzWeighted_six_three_of_hinge
    (hingeHoldsAtSize_six_three_of_strata hcorner hanchored hgeneric)

end Gtz
