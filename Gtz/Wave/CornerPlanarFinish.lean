/-
Copyright (c) 2026 Grigory Evko. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Gtz.Wave.CornerPlanarComplement
import Gtz.Wave.CorankTwoPlanarClosure
import Gtz.Design.LineClassObstructions
import Gtz.Quantitative.IsolatedBlockExclusion
import Gtz.Wave.CornerIsolatorBuild

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

/-!
# The planar complement of a corner: the parallel case, the rigidity, the residual

A corner of a `(6,3)` tie is a triple `C` whose gap is `lam • u uᵀ`.  The
complement moment is singular exactly when the three outside atoms lie in one
plane, and `w` is the normal of that plane.  `Gtz.CornerPlanarComplement` records
the reading ledger of `w`.  This module carries the branch four steps further.

## The parallel case is empty

If the normal is a multiple of the axis, then every outside atom is orthogonal to
the axis.  That is the hypothesis of `Gtz.corankTwoPlanar_absurd`, and the
reduction is a normalization of the axis to unit length.  The result is
`Gtz.planarCorner_axis_parallel_absurd`, and it needs no residual.

## The coplanar complement and the singular moment are one condition

`Gtz.exists_normal_of_subsetSum_det_eq_zero` and
`Gtz.subsetSum_det_eq_zero_of_normal` are the two directions.  A subset moment is
singular exactly when a nonzero direction reads zero at every atom of the subset.

## The reading rigidity

At every corner atom the two readings are proportional, with ONE scale for the
whole corner:

  `(1 - t_a) (g_a . w) (1 + lam |u|^2) = lam (u . w) (g_a . u)` .

That is `Gtz.planarCorner_reading_rigidity`.  It generalizes the corank-two
planar weight law, because at `w = u` it returns `t_a = 1 / (1 + lam)`.  The
proof is one linear dependency.  The corner atoms are a basis.  The co-weighted
resolution of the normal and the corner resolution of the axis are the same
multiple of the axis.

Four consequences follow.  Every corner atom reads the axis nonzero
(`Gtz.planarCorner_inside_axisReading_ne_zero`).  Each corner weight is a ratio
of the two readings (`Gtz.planarCorner_weight_eq`).  The squared weights and the
squared co-weights obey two new ledgers whose values carry no atom
(`Gtz.planarCorner_sq_weight_ledger`, `Gtz.planarCorner_sq_coweight_ledger`).

## The residual is ONE plane inequality

A mixed triple of one corner atom and two outside atoms dominates strictly
exactly when the corner atom is tall and one scalar inequality holds at every
probe of the outside plane.  The reduction is the completed square of
`Gtz.posDef_of_normalSurplus_planeCover`, and the statement is
`Gtz.planarCorner_mixed_posDef_of_planeGap`.

The ten census refusals, the outside triple, and every low corner atom are
already free.  So the whole branch closes the moment one tall corner atom and one
outside pair meet that inequality.  `Gtz.PlanarCornerPlaneGap` names it, and
`Gtz.corner_coplanarComplement_absurd` consumes it only for a normal that is not
a multiple of the axis.

## The erased-atom reading form

Part 9 records a corner identity that needs no planarity and no tie: the gap of
the five set that omits one atom reads every probe as the axis term plus the
outside readings minus the omitted reading (`Gtz.corner_erase_gap_form`).  At a
primitive `(6,3)` tie the five set clause turns it into a strict bound
(`Gtz.corner_erase_reading_lt`).  On the planar branch the probe that shifts a
plane direction along the normal kills the axis term, which gives
`Gtz.planarCorner_shifted_reading_lt` and the corollary that every outside PAIR
already spans the plane (`Gtz.planarCorner_outsidePair_spans`).

## What the residual buys

`Gtz.corner_compl_det_ne_zero` is the determinant hypothesis of the whole corner
isolator apparatus.  Part 8 restates the four theorems of
`Gtz/Wave/CornerIsolatorBuild.lean` with that hypothesis replaced by the
residual.

## FIELD legality

Realness comes from the package.  The floor on the atom sum and the strictness of
each five set are real clauses.  The five set clause fails at the complex witness
`Gtz.not_complexDominates_complexHingeSixDesign_erase_spike`.  The parallel case
consumes `Gtz.corankTwoPlanar_absurd`, which consumes rank-two GTZ, and the
rank-two constant is smaller than one over the complex numbers.  No step of this
module is available over the complex field.

[MEASURED before proving, outside Lean.  The stratum has a rational
parametrization.  The corner atoms are the columns of a square root of
`1 + lam u uᵀ`.  The three corner weights then solve three linear equations,
because no outside atom reads the normal.  The outside plane moment is the rest
of Parseval, and the outside directions plus the outside weights complete the
ten free parameters.  At 40000 random points of the stratum the two new ledgers
and the rigidity hold to `1.4e-14`, and a control that perturbs one weight breaks
all three.  The residual holds at every one of those points, with smallest margin
`0.25`.  Under a floor `delta` on the smallest weight the smallest margin of the
residual falls to zero linearly in `delta`, and the approach is the corank-two
planar boundary: `lam` goes to two, the axis goes to the normal, the outside
weight total goes to zero, and every corner atom becomes marginally tall.]
-/

namespace Gtz

open Matrix Finset

variable {m k : ℕ}

/-! ## Part 1 — the gap scale is positive on the planar branch -/

/-- **THE GAP SCALE IS POSITIVE.**  The gap term clears the squared length of the
normal, and the squared length is positive. -/
theorem planarCorner_gapScale_pos (D : WeightedDesign 6 3)
    (hprimitive : IsPrimitiveDesign D) (htie : IsTie D) (C : Finset (Fin 6))
    {lam : ℝ} {u w : Fin 3 → ℝ} (hw : w ≠ 0)
    (hgap : subsetSum D C - 1 = lam • atomMatrix u)
    (hplanar : ∀ d ∈ Cᶜ, D.atom d ⬝ᵥ w = 0) : 0 < lam := by
  have hlt := planarCorner_lt_lam_mul_sq D hprimitive htie C hw hgap hplanar
  have hwpos := dotProduct_self_pos hw
  nlinarith [sq_nonneg (u ⬝ᵥ w)]

/-- The axis of a planar corner is not the zero vector. -/
theorem planarCorner_axis_ne_zero (D : WeightedDesign 6 3)
    (hprimitive : IsPrimitiveDesign D) (htie : IsTie D) (C : Finset (Fin 6))
    {lam : ℝ} {u w : Fin 3 → ℝ} (hw : w ≠ 0)
    (hgap : subsetSum D C - 1 = lam • atomMatrix u)
    (hplanar : ∀ d ∈ Cᶜ, D.atom d ⬝ᵥ w = 0) : u ≠ 0 := by
  intro hzero
  have hdot := planarCorner_axis_dot_ne_zero D hprimitive htie C hw hgap hplanar
  rw [hzero, zero_dotProduct] at hdot
  exact hdot rfl

/-! ## Part 2 — the parallel case is empty -/

/-- **THE CORANK-TWO PLANAR CLOSURE WITHOUT THE UNIT CLAUSE.**  Scaling the axis
to unit length scales the gap scale by the squared length. -/
theorem corankTwoPlanar_absurd_of_ne_zero (D : WeightedDesign 6 3)
    (htie : IsTie D) (hprimitive : IsPrimitiveDesign D)
    (C : Finset (Fin 6)) (hcard : C.card = 3) {lam : ℝ} (hlam : 0 ≤ lam)
    {u : Fin 3 → ℝ} (hune : u ≠ 0)
    (hgap : subsetSum D C - 1 = lam • atomMatrix u)
    (houtside : ∀ d ∈ Cᶜ, D.atom d ⬝ᵥ u = 0) : False := by
  have hupos : 0 < u ⬝ᵥ u := dotProduct_self_pos hune
  set nrm : ℝ := Real.sqrt (u ⬝ᵥ u) with hnrm
  have hnrmpos : 0 < nrm := Real.sqrt_pos.mpr hupos
  have hnrmsq : nrm ^ 2 = u ⬝ᵥ u := Real.sq_sqrt hupos.le
  refine corankTwoPlanar_absurd D htie hprimitive C hcard
    (lam := lam * (u ⬝ᵥ u)) (by positivity) (u := nrm⁻¹ • u) ?_ ?_ ?_
  · rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    field_simp
    linarith [hnrmsq]
  · rw [atomMatrix_smul, smul_smul, hgap]
    congr 1
    field_simp
    nlinarith [hnrmsq]
  · intro d hd
    rw [dotProduct_smul, smul_eq_mul, houtside d hd, mul_zero]

/-- **THE PARALLEL PLANAR CORNER IS EMPTY.**  If the normal of the outside plane
is a multiple of the axis, then every outside atom is orthogonal to the axis, and
the corank-two planar closure refuses the configuration. -/
theorem planarCorner_axis_parallel_absurd (D : WeightedDesign 6 3)
    (htie : IsTie D) (hprimitive : IsPrimitiveDesign D)
    (C : Finset (Fin 6)) (hcard : C.card = 3) {lam : ℝ} (hlam : 0 ≤ lam)
    {u w : Fin 3 → ℝ} (hw : w ≠ 0) {scale : ℝ} (hpar : w = scale • u)
    (hgap : subsetSum D C - 1 = lam • atomMatrix u)
    (hplanar : ∀ d ∈ Cᶜ, D.atom d ⬝ᵥ w = 0) : False := by
  have hscale : scale ≠ 0 := by
    intro hzero
    rw [hzero, zero_smul] at hpar
    exact hw hpar
  have hune : u ≠ 0 := by
    intro hzero
    rw [hzero, smul_zero] at hpar
    exact hw hpar
  refine corankTwoPlanar_absurd_of_ne_zero D htie hprimitive C hcard hlam hune hgap ?_
  intro d hd
  have hread := hplanar d hd
  rw [hpar, dotProduct_smul, smul_eq_mul] at hread
  rcases mul_eq_zero.mp hread with hcon | hgood
  · exact absurd hcon hscale
  · exact hgood

/-! ## Part 3 — the coplanar complement and the singular moment are one condition -/

/-- **A SINGULAR MOMENT HAS A NORMAL.**  A subset moment with zero determinant
kills a nonzero vector, and the moment is a sum of squares at every probe, so
every atom of the subset reads that vector at zero. -/
theorem exists_normal_of_subsetSum_det_eq_zero (D : WeightedDesign m k)
    (E : Finset (Fin m)) (hdet : (subsetSum D E).det = 0) :
    ∃ w : Fin k → ℝ, w ≠ 0 ∧ ∀ d ∈ E, D.atom d ⬝ᵥ w = 0 := by
  obtain ⟨w, hwne, hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  refine ⟨w, hwne, fun d hd => ?_⟩
  have hform : ∑ c ∈ E, (D.atom c ⬝ᵥ w) ^ 2 = 0 := by
    rw [← dotProduct_subsetSum_mulVec_of_finset, hker, dotProduct_zero]
  have hterm : (D.atom d ⬝ᵥ w) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun c _ => sq_nonneg _).mp hform d hd
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hterm

/-- **A NORMAL MAKES THE MOMENT SINGULAR.**  The converse direction. -/
theorem subsetSum_det_eq_zero_of_normal (D : WeightedDesign m k)
    (E : Finset (Fin m)) {w : Fin k → ℝ} (hw : w ≠ 0)
    (hplanar : ∀ d ∈ E, D.atom d ⬝ᵥ w = 0) : (subsetSum D E).det = 0 :=
  Matrix.exists_mulVec_eq_zero_iff.mp
    ⟨w, hw, subsetSum_mulVec_eq_zero_of_commonOrthogonal D E hplanar⟩

/-! ## Part 4 — the reading rigidity -/

/-- Parseval as a vector expansion: the weighted readings of a direction resolve
that direction along the atoms. -/
theorem sum_weight_mul_reading_smul_atom (D : WeightedDesign m k) (v : Fin k → ℝ) :
    ∑ x, (D.weight x * (D.atom x ⬝ᵥ v)) • D.atom x = v := by
  have hparseval := congrArg (fun M : Matrix (Fin k) (Fin k) ℝ => M *ᵥ v) D.isParseval
  simp only [Matrix.sum_mulVec, Matrix.one_mulVec] at hparseval
  have hterm : ∀ x : Fin m, (D.weight x • atomMatrix (D.atom x)) *ᵥ v
      = (D.weight x * (D.atom x ⬝ᵥ v)) • D.atom x := by
    intro x
    rw [Matrix.smul_mulVec, atomMatrix_mulVec_eq_dot_smul, smul_smul]
  calc ∑ x, (D.weight x * (D.atom x ⬝ᵥ v)) • D.atom x
      = ∑ x, (D.weight x • atomMatrix (D.atom x)) *ᵥ v :=
        Finset.sum_congr rfl fun x _ => (hterm x).symm
    _ = v := hparseval

/-- **THE INSIDE RESOLUTION OF THE NORMAL.**  On the planar branch only the
corner atoms read the normal, so the weighted corner readings resolve the normal
itself. -/
theorem planarCorner_weighted_resolution (D : WeightedDesign m k)
    (C : Finset (Fin m)) {w : Fin k → ℝ}
    (hplanar : ∀ d ∈ Cᶜ, D.atom d ⬝ᵥ w = 0) :
    ∑ a ∈ C, (D.weight a * (D.atom a ⬝ᵥ w)) • D.atom a = w := by
  have hsplit := Finset.sum_add_sum_compl C
    fun x => (D.weight x * (D.atom x ⬝ᵥ w)) • D.atom x
  have hzero : ∑ d ∈ Cᶜ, (D.weight d * (D.atom d ⬝ᵥ w)) • D.atom d = 0 :=
    Finset.sum_eq_zero fun d hd => by rw [hplanar d hd, mul_zero, zero_smul]
  rw [hzero, add_zero, sum_weight_mul_reading_smul_atom] at hsplit
  exact hsplit

/-- **THE CO-WEIGHT RESOLUTION.**  The co-weighted corner readings of the normal
resolve the axis, scaled by the gap scale and the axis reading of the normal. -/
theorem planarCorner_coweight_resolution (D : WeightedDesign m k)
    (C : Finset (Fin m)) {lam : ℝ} {u w : Fin k → ℝ}
    (hgap : subsetSum D C - 1 = lam • atomMatrix u)
    (hplanar : ∀ d ∈ Cᶜ, D.atom d ⬝ᵥ w = 0) :
    ∑ a ∈ C, ((1 - D.weight a) * (D.atom a ⬝ᵥ w)) • D.atom a
      = (lam * (u ⬝ᵥ w)) • u := by
  have hcorner : subsetSum D C *ᵥ w = w + (lam * (u ⬝ᵥ w)) • u := by
    have hsum : subsetSum D C = 1 + lam • atomMatrix u := by
      rw [← hgap]; abel
    rw [hsum, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      atomMatrix_mulVec_eq_dot_smul, smul_smul]
  have hraw : ∑ a ∈ C, (D.atom a ⬝ᵥ w) • D.atom a = w + (lam * (u ⬝ᵥ w)) • u := by
    rw [← hcorner, subsetSum_mulVec_eq_sum]
  have hweighted := planarCorner_weighted_resolution D C hplanar
  have hexpand : ∑ a ∈ C, ((1 - D.weight a) * (D.atom a ⬝ᵥ w)) • D.atom a
      = (∑ a ∈ C, (D.atom a ⬝ᵥ w) • D.atom a)
        - ∑ a ∈ C, (D.weight a * (D.atom a ⬝ᵥ w)) • D.atom a := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← sub_smul]
    congr 1
    ring
  rw [hexpand, hraw, hweighted]
  abel

/-- **THE READING RIGIDITY OF A PLANAR CORNER.**  At every corner atom the
reading of the normal and the reading of the axis are proportional, with one
scale for the whole corner.

At `w = u` the statement returns the corank-two planar weight law
`t_a = 1 / (1 + lam)`.  The proof is one linear dependency: the corner atoms are
a basis, and the co-weighted resolution of the normal and the corner resolution
of the axis are the same multiple of the axis. -/
theorem planarCorner_reading_rigidity (D : WeightedDesign m 3)
    (C : Finset (Fin m)) (hcard : C.card = 3) {lam : ℝ} (hlam : 0 ≤ lam)
    {u w : Fin 3 → ℝ}
    (hgap : subsetSum D C - 1 = lam • atomMatrix u)
    (hplanar : ∀ d ∈ Cᶜ, D.atom d ⬝ᵥ w = 0) {a : Fin m} (ha : a ∈ C) :
    (1 - D.weight a) * (D.atom a ⬝ᵥ w) * (1 + lam * (u ⬝ᵥ u))
      = lam * (u ⬝ᵥ w) * (D.atom a ⬝ᵥ u) := by
  have haxis : ∑ b ∈ C, (D.atom b ⬝ᵥ u) • D.atom b = (1 + lam * (u ⬝ᵥ u)) • u := by
    have hsum : subsetSum D C = 1 + lam • atomMatrix u := by
      rw [← hgap]; abel
    have hval : subsetSum D C *ᵥ u = (1 + lam * (u ⬝ᵥ u)) • u := by
      rw [hsum, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
        atomMatrix_mulVec_eq_dot_smul, smul_smul, add_smul, one_smul]
    rw [← hval, subsetSum_mulVec_eq_sum]
  have hcombo : ∑ b ∈ C,
      ((1 - D.weight b) * (D.atom b ⬝ᵥ w) * (1 + lam * (u ⬝ᵥ u))
        - lam * (u ⬝ᵥ w) * (D.atom b ⬝ᵥ u)) • D.atom b = 0 := by
    have hsplit : ∀ b : Fin m,
        ((1 - D.weight b) * (D.atom b ⬝ᵥ w) * (1 + lam * (u ⬝ᵥ u))
            - lam * (u ⬝ᵥ w) * (D.atom b ⬝ᵥ u)) • D.atom b
          = (1 + lam * (u ⬝ᵥ u)) • (((1 - D.weight b) * (D.atom b ⬝ᵥ w)) • D.atom b)
            - (lam * (u ⬝ᵥ w)) • ((D.atom b ⬝ᵥ u) • D.atom b) := by
      intro b
      rw [smul_smul, smul_smul, ← sub_smul]
      congr 1
      ring
    rw [Finset.sum_congr rfl fun b _ => hsplit b, Finset.sum_sub_distrib,
      ← Finset.smul_sum, ← Finset.smul_sum,
      planarCorner_coweight_resolution D C hgap hplanar, haxis, smul_smul, smul_smul]
    rw [sub_eq_zero]
    congr 1
    ring
  have hkill := coeff_eq_zero_of_sum_smul_eq_zero_of_rankOneGap D C hcard hlam hgap
    (fun b => (1 - D.weight b) * (D.atom b ⬝ᵥ w) * (1 + lam * (u ⬝ᵥ u))
      - lam * (u ⬝ᵥ w) * (D.atom b ⬝ᵥ u)) hcombo ha
  linarith [hkill]

/-! ## Part 5 — what the rigidity gives -/

/-- **EVERY CORNER ATOM READS THE AXIS.**  The rigidity forces the axis reading
to carry the normal reading, and the normal reading is nonzero at a primitive
tie. -/
theorem planarCorner_inside_axisReading_ne_zero (D : WeightedDesign 6 3)
    (hprimitive : IsPrimitiveDesign D) (htie : IsTie D) (C : Finset (Fin 6))
    (hcard : C.card = 3) {lam : ℝ} {u w : Fin 3 → ℝ} (hw : w ≠ 0)
    (hgap : subsetSum D C - 1 = lam • atomMatrix u)
    (hplanar : ∀ d ∈ Cᶜ, D.atom d ⬝ᵥ w = 0) {a : Fin 6} (ha : a ∈ C) :
    D.atom a ⬝ᵥ u ≠ 0 := by
  have hlam := planarCorner_gapScale_pos D hprimitive htie C hw hgap hplanar
  have hune := planarCorner_axis_ne_zero D hprimitive htie C hw hgap hplanar
  have hupos : 0 < u ⬝ᵥ u := dotProduct_self_pos hune
  have hrig := planarCorner_reading_rigidity D C hcard hlam.le hgap hplanar ha
  have hread := planarCorner_inside_reading_ne_zero D hprimitive htie C hcard hw hplanar ha
  have hwt : D.weight a < 1 := weight_lt_one D (by norm_num) a
  intro hzero
  rw [hzero, mul_zero] at hrig
  rcases mul_eq_zero.mp hrig with hleft | hright
  · rcases mul_eq_zero.mp hleft with hone | hcon
    · linarith
    · exact hread hcon
  · nlinarith

/-- **THE WEIGHT OF A CORNER ATOM IS A RATIO OF ITS TWO READINGS.**  The planar
branch determines every corner weight from the corner data. -/
theorem planarCorner_weight_eq (D : WeightedDesign 6 3)
    (hprimitive : IsPrimitiveDesign D) (htie : IsTie D) (C : Finset (Fin 6))
    (hcard : C.card = 3) {lam : ℝ} {u w : Fin 3 → ℝ} (hw : w ≠ 0)
    (hgap : subsetSum D C - 1 = lam • atomMatrix u)
    (hplanar : ∀ d ∈ Cᶜ, D.atom d ⬝ᵥ w = 0) {a : Fin 6} (ha : a ∈ C) :
    D.weight a = 1 - lam * (u ⬝ᵥ w) * (D.atom a ⬝ᵥ u)
      / ((1 + lam * (u ⬝ᵥ u)) * (D.atom a ⬝ᵥ w)) := by
  have hlam := planarCorner_gapScale_pos D hprimitive htie C hw hgap hplanar
  have hune := planarCorner_axis_ne_zero D hprimitive htie C hw hgap hplanar
  have hupos : 0 < u ⬝ᵥ u := dotProduct_self_pos hune
  have hscale : (0:ℝ) < 1 + lam * (u ⬝ᵥ u) := by positivity
  have hread := planarCorner_inside_reading_ne_zero D hprimitive htie C hcard hw hplanar ha
  have hrig := planarCorner_reading_rigidity D C hcard hlam.le hgap hplanar ha
  field_simp
  linarith [hrig]

/-- **THE SQUARED-WEIGHT LEDGER.**  The rigidity turns the co-weight ledger into a
value for the squared weights that no atom enters. -/
theorem planarCorner_sq_weight_ledger (D : WeightedDesign 6 3)
    (hprimitive : IsPrimitiveDesign D) (htie : IsTie D) (C : Finset (Fin 6))
    (hcard : C.card = 3) {lam : ℝ} {u w : Fin 3 → ℝ} (hw : w ≠ 0)
    (hgap : subsetSum D C - 1 = lam • atomMatrix u)
    (hplanar : ∀ d ∈ Cᶜ, D.atom d ⬝ᵥ w = 0) :
    (∑ a ∈ C, (D.weight a) ^ 2 * (D.atom a ⬝ᵥ w) ^ 2) * (1 + lam * (u ⬝ᵥ u))
      = (w ⬝ᵥ w) * (1 + lam * (u ⬝ᵥ u)) - lam * (u ⬝ᵥ w) ^ 2 := by
  have hlam := planarCorner_gapScale_pos D hprimitive htie C hw hgap hplanar
  have hpolar : ∑ a ∈ C, D.weight a * ((D.atom a ⬝ᵥ w) * (D.atom a ⬝ᵥ u)) = w ⬝ᵥ u := by
    have hall := dotProduct_eq_sum_weight_mul_pair D w u
    have hsplit := Finset.sum_add_sum_compl C
      fun x => D.weight x * ((D.atom x ⬝ᵥ w) * (D.atom x ⬝ᵥ u))
    have hzero : ∑ d ∈ Cᶜ, D.weight d * ((D.atom d ⬝ᵥ w) * (D.atom d ⬝ᵥ u)) = 0 :=
      Finset.sum_eq_zero fun d hd => by rw [hplanar d hd]; ring
    rw [hzero, add_zero] at hsplit
    rw [hsplit, ← hall]
  have hmixed : (∑ a ∈ C, D.weight a * (1 - D.weight a) * (D.atom a ⬝ᵥ w) ^ 2)
      * (1 + lam * (u ⬝ᵥ u)) = lam * (u ⬝ᵥ w) ^ 2 := by
    have hterm : ∀ a ∈ C, D.weight a * (1 - D.weight a) * (D.atom a ⬝ᵥ w) ^ 2
        * (1 + lam * (u ⬝ᵥ u))
        = lam * (u ⬝ᵥ w) * (D.weight a * ((D.atom a ⬝ᵥ w) * (D.atom a ⬝ᵥ u))) := by
      intro a ha
      have hrig := planarCorner_reading_rigidity D C hcard hlam.le hgap hplanar ha
      linear_combination (D.weight a * (D.atom a ⬝ᵥ w)) * hrig
    calc (∑ a ∈ C, D.weight a * (1 - D.weight a) * (D.atom a ⬝ᵥ w) ^ 2)
          * (1 + lam * (u ⬝ᵥ u))
        = ∑ a ∈ C, D.weight a * (1 - D.weight a) * (D.atom a ⬝ᵥ w) ^ 2
            * (1 + lam * (u ⬝ᵥ u)) := Finset.sum_mul _ _ _
      _ = ∑ a ∈ C, lam * (u ⬝ᵥ w)
            * (D.weight a * ((D.atom a ⬝ᵥ w) * (D.atom a ⬝ᵥ u))) :=
          Finset.sum_congr rfl hterm
      _ = lam * (u ⬝ᵥ w)
            * ∑ a ∈ C, D.weight a * ((D.atom a ⬝ᵥ w) * (D.atom a ⬝ᵥ u)) :=
          (Finset.mul_sum _ _ _).symm
      _ = lam * (u ⬝ᵥ w) ^ 2 := by
          rw [hpolar, dotProduct_comm w u]
          ring
  have hweighted := planarCorner_weighted_ledger D C hplanar
  have hexpand : ∑ a ∈ C, D.weight a * (1 - D.weight a) * (D.atom a ⬝ᵥ w) ^ 2
      = (∑ a ∈ C, D.weight a * (D.atom a ⬝ᵥ w) ^ 2)
        - ∑ a ∈ C, (D.weight a) ^ 2 * (D.atom a ⬝ᵥ w) ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [hexpand, hweighted] at hmixed
  linarith [hmixed]

/-- **THE SQUARED CO-WEIGHT LEDGER.**  The co-weight side of the same
computation.  The value again carries no atom. -/
theorem planarCorner_sq_coweight_ledger (D : WeightedDesign 6 3)
    (hprimitive : IsPrimitiveDesign D) (htie : IsTie D) (C : Finset (Fin 6))
    (hcard : C.card = 3) {lam : ℝ} {u w : Fin 3 → ℝ} (hw : w ≠ 0)
    (hgap : subsetSum D C - 1 = lam • atomMatrix u)
    (hplanar : ∀ d ∈ Cᶜ, D.atom d ⬝ᵥ w = 0) :
    (∑ a ∈ C, (1 - D.weight a) ^ 2 * (D.atom a ⬝ᵥ w) ^ 2)
        * (1 + lam * (u ⬝ᵥ u)) ^ 2
      = lam ^ 2 * (u ⬝ᵥ w) ^ 2 * ((1 + lam * (u ⬝ᵥ u)) * (u ⬝ᵥ u)) := by
  have hlam := planarCorner_gapScale_pos D hprimitive htie C hw hgap hplanar
  have haxisSum : ∑ a ∈ C, (D.atom a ⬝ᵥ u) ^ 2 = (1 + lam * (u ⬝ᵥ u)) * (u ⬝ᵥ u) := by
    have hform := dominationGap_form D C u
    rw [hgap, Matrix.smul_mulVec, dotProduct_smul, dotProduct_atomMatrix_mulVec,
      smul_eq_mul] at hform
    nlinarith [hform]
  have hterm : ∀ a ∈ C, (1 - D.weight a) ^ 2 * (D.atom a ⬝ᵥ w) ^ 2
      * (1 + lam * (u ⬝ᵥ u)) ^ 2
      = lam ^ 2 * (u ⬝ᵥ w) ^ 2 * (D.atom a ⬝ᵥ u) ^ 2 := by
    intro a ha
    have hrig := planarCorner_reading_rigidity D C hcard hlam.le hgap hplanar ha
    linear_combination ((1 - D.weight a) * (D.atom a ⬝ᵥ w) * (1 + lam * (u ⬝ᵥ u))
      + lam * (u ⬝ᵥ w) * (D.atom a ⬝ᵥ u)) * hrig
  calc (∑ a ∈ C, (1 - D.weight a) ^ 2 * (D.atom a ⬝ᵥ w) ^ 2)
        * (1 + lam * (u ⬝ᵥ u)) ^ 2
      = ∑ a ∈ C, (1 - D.weight a) ^ 2 * (D.atom a ⬝ᵥ w) ^ 2
          * (1 + lam * (u ⬝ᵥ u)) ^ 2 := Finset.sum_mul _ _ _
    _ = ∑ a ∈ C, lam ^ 2 * (u ⬝ᵥ w) ^ 2 * (D.atom a ⬝ᵥ u) ^ 2 :=
        Finset.sum_congr rfl hterm
    _ = lam ^ 2 * (u ⬝ᵥ w) ^ 2 * ∑ a ∈ C, (D.atom a ⬝ᵥ u) ^ 2 :=
        (Finset.mul_sum _ _ _).symm
    _ = lam ^ 2 * (u ⬝ᵥ w) ^ 2 * ((1 + lam * (u ⬝ᵥ u)) * (u ⬝ᵥ u)) := by
        rw [haxisSum]

/-! ## Part 6 — the residual is one plane inequality -/

/-- **THE MIXED TRIPLE CRITERION.**  On the planar branch a triple of one corner
atom and two outside atoms dominates strictly exactly when the corner atom is
tall and one scalar inequality holds at every probe of the outside plane.

The engine is the completed square of `Gtz.posDef_of_normalSurplus_planeCover`.
Only the corner atom reads the normal, so the normal surplus is its squared
reading and the cross term is its plane reading times its normal reading. -/
theorem planarCorner_mixed_posDef_of_planeGap (D : WeightedDesign m 3)
    (C : Finset (Fin m)) {w : Fin 3 → ℝ} (hunit : w ⬝ᵥ w = 1)
    (hplanar : ∀ d ∈ Cᶜ, D.atom d ⬝ᵥ w = 0)
    {a d e : Fin m} (ha : a ∈ C) (hd : d ∈ Cᶜ) (he : e ∈ Cᶜ) (hde : d ≠ e)
    (htall : 1 < (D.atom a ⬝ᵥ w) ^ 2)
    (hplane : ∀ z : Fin 3 → ℝ, z ⬝ᵥ w = 0 → z ≠ 0 →
      (D.atom a ⬝ᵥ z) ^ 2 < ((D.atom a ⬝ᵥ w) ^ 2 - 1)
        * ((D.atom d ⬝ᵥ z) ^ 2 + (D.atom e ⬝ᵥ z) ^ 2 - z ⬝ᵥ z)) :
    (subsetSum D ({a, d, e} : Finset (Fin m)) - 1).PosDef := by
  classical
  have had : a ≠ d := fun hcon => (Finset.mem_compl.mp hd) (hcon ▸ ha)
  have hae : a ≠ e := fun hcon => (Finset.mem_compl.mp he) (hcon ▸ ha)
  have hdw : D.atom d ⬝ᵥ w = 0 := hplanar d hd
  have hew : D.atom e ⬝ᵥ w = 0 := hplanar e he
  have hanotin : a ∉ ({d, e} : Finset (Fin m)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨had, hae⟩
  have hdnotin : d ∉ ({e} : Finset (Fin m)) := by simpa using hde
  have hsum : ∀ f : Fin m → ℝ,
      ∑ c ∈ ({a, d, e} : Finset (Fin m)), f c = f a + f d + f e := by
    intro f
    rw [Finset.sum_insert hanotin, Finset.sum_insert hdnotin, Finset.sum_singleton]
    ring
  refine posDef_of_normalSurplus_planeCover D {a, d, e} w hunit ?_ ?_
  · rw [hsum fun c => (D.atom c ⬝ᵥ w) ^ 2, hdw, hew]
    simpa using htall
  · intro z hz hzne
    have hgapz := hplane z hz hzne
    rw [hsum fun c => (D.atom c ⬝ᵥ z) * (D.atom c ⬝ᵥ w),
      hsum fun c => (D.atom c ⬝ᵥ w) ^ 2, hsum fun c => (D.atom c ⬝ᵥ z) ^ 2,
      hdw, hew]
    have hstep : ((D.atom a ⬝ᵥ z) * (D.atom a ⬝ᵥ w) + (D.atom d ⬝ᵥ z) * 0
          + (D.atom e ⬝ᵥ z) * 0) ^ 2
        = (D.atom a ⬝ᵥ z) ^ 2 * (D.atom a ⬝ᵥ w) ^ 2 := by ring
    rw [hstep]
    nlinarith [hgapz]

/-- The residual of the planar branch of a corner: one tall corner atom and one
outside pair whose plane gap clears the tall atom's plane reading. -/
def PlanarCornerPlaneGap (D : WeightedDesign m 3) (C : Finset (Fin m))
    (w : Fin 3 → ℝ) : Prop :=
  ∃ a ∈ C, ∃ d ∈ Cᶜ, ∃ e ∈ Cᶜ, d ≠ e ∧ 1 < (D.atom a ⬝ᵥ w) ^ 2
    ∧ ∀ z : Fin 3 → ℝ, z ⬝ᵥ w = 0 → z ≠ 0 →
        (D.atom a ⬝ᵥ z) ^ 2 < ((D.atom a ⬝ᵥ w) ^ 2 - 1)
          * ((D.atom d ⬝ᵥ z) ^ 2 + (D.atom e ⬝ᵥ z) ^ 2 - z ⬝ᵥ z)

/-- **THE PLANAR BRANCH CLOSES ON THE PLANE GAP.**  A primitive tie with a planar
corner and a plane gap does not exist, because the mixed triple of the plane gap
dominates strictly. -/
theorem corner_coplanarComplement_absurd_of_planeGap (D : WeightedDesign 6 3)
    (htie : IsTie D) (C : Finset (Fin 6)) {w : Fin 3 → ℝ} (hunit : w ⬝ᵥ w = 1)
    (hplanar : ∀ d ∈ Cᶜ, D.atom d ⬝ᵥ w = 0)
    (hgapPlane : PlanarCornerPlaneGap D C w) : False := by
  classical
  obtain ⟨a, ha, d, hd, e, he, hde, htall, hplane⟩ := hgapPlane
  have had : a ≠ d := fun hcon => (Finset.mem_compl.mp hd) (hcon ▸ ha)
  have hae : a ≠ e := fun hcon => (Finset.mem_compl.mp he) (hcon ▸ ha)
  have hcard : ({a, d, e} : Finset (Fin 6)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨had, hae⟩), Finset.card_insert_of_notMem (by simpa using hde),
      Finset.card_singleton]
  exact htie.2 {a, d, e} hcard
    (planarCorner_mixed_posDef_of_planeGap D C hunit hplanar ha hd he hde htall hplane)

/-! ## Part 7 — the crown, on the residual -/

/-- **THE PLANAR COMPLEMENT OF A CORNER IS EMPTY, ON THE RESIDUAL.**  The parallel
case is discharged by the corank-two planar closure, so the hypothesis is needed
only for a normal that is not a multiple of the axis. -/
theorem corner_coplanarComplement_absurd (D : WeightedDesign 6 3)
    (hprimitive : IsPrimitiveDesign D) (htie : IsTie D)
    (C : Finset (Fin 6)) (hcard : C.card = 3) {lam : ℝ} (hlam : 0 ≤ lam)
    {u w : Fin 3 → ℝ} (hunit : w ⬝ᵥ w = 1)
    (hgap : subsetSum D C - 1 = lam • atomMatrix u)
    (hplanar : ∀ d ∈ Cᶜ, D.atom d ⬝ᵥ w = 0)
    (hresidual : (∀ scale : ℝ, w ≠ scale • u) → PlanarCornerPlaneGap D C w) :
    False := by
  have hw : w ≠ 0 := by
    intro hzero
    rw [hzero, zero_dotProduct] at hunit
    norm_num at hunit
  by_cases hpar : ∃ scale : ℝ, w = scale • u
  · obtain ⟨scale, hscale⟩ := hpar
    exact planarCorner_axis_parallel_absurd D htie hprimitive C hcard hlam hw
      hscale hgap hplanar
  · simp only [not_exists] at hpar
    exact corner_coplanarComplement_absurd_of_planeGap D htie C hunit hplanar
      (hresidual hpar)

/-- **THE OUTSIDE MOMENT OF A CORNER IS INVERTIBLE, ON THE RESIDUAL.**  This is
the hypothesis `hdet` of the whole corner isolator apparatus in
`Gtz/Wave/CornerIsolatorBuild.lean`. -/
theorem corner_compl_det_ne_zero (D : WeightedDesign 6 3)
    (hprimitive : IsPrimitiveDesign D) (htie : IsTie D)
    (C : Finset (Fin 6)) (hcard : C.card = 3) {lam : ℝ} (hlam : 0 ≤ lam)
    {u : Fin 3 → ℝ} (hgap : subsetSum D C - 1 = lam • atomMatrix u)
    (hresidual : ∀ w : Fin 3 → ℝ, w ⬝ᵥ w = 1 → (∀ d ∈ Cᶜ, D.atom d ⬝ᵥ w = 0) →
      (∀ scale : ℝ, w ≠ scale • u) → PlanarCornerPlaneGap D C w) :
    (subsetSum D Cᶜ).det ≠ 0 := by
  intro hdet
  obtain ⟨w, hwne, hnormal⟩ := exists_normal_of_subsetSum_det_eq_zero D Cᶜ hdet
  have hwpos : 0 < w ⬝ᵥ w := dotProduct_self_pos hwne
  set nrm : ℝ := Real.sqrt (w ⬝ᵥ w) with hnrm
  have hnrmpos : 0 < nrm := Real.sqrt_pos.mpr hwpos
  have hnrmsq : nrm ^ 2 = w ⬝ᵥ w := Real.sq_sqrt hwpos.le
  have hunit : (nrm⁻¹ • w) ⬝ᵥ (nrm⁻¹ • w) = 1 := by
    rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    field_simp
    linarith [hnrmsq]
  have hplanar : ∀ d ∈ Cᶜ, D.atom d ⬝ᵥ (nrm⁻¹ • w) = 0 := by
    intro d hd
    rw [dotProduct_smul, smul_eq_mul, hnormal d hd, mul_zero]
  exact corner_coplanarComplement_absurd D hprimitive htie C hcard hlam hunit hgap
    hplanar (hresidual (nrm⁻¹ • w) hunit hplanar)

/-! ## Part 8 — the isolator apparatus without its determinant hypothesis -/

/-- **THE CO-WEIGHT SOLVE, ON THE RESIDUAL.**  The determinant hypothesis of
`Gtz.exists_corner_coweight_isolate_of_isPrimitiveDesign_of_isTie` is discharged
by the planar branch. -/
theorem exists_corner_coweight_isolate_of_planarResidual (D : WeightedDesign 6 3)
    (hprimitive : IsPrimitiveDesign D) (htie : IsTie D) (C : Finset (Fin 6))
    (hcard : C.card = 3) {lam : ℝ} (hlam : 0 ≤ lam) {u : Fin 3 → ℝ}
    (hgap : subsetSum D C - 1 = lam • atomMatrix u)
    (hresidual : ∀ w : Fin 3 → ℝ, w ⬝ᵥ w = 1 → (∀ d ∈ Cᶜ, D.atom d ⬝ᵥ w = 0) →
      (∀ scale : ℝ, w ≠ scale • u) → PlanarCornerPlaneGap D C w)
    {a₀ : Fin 6} (ha₀ : a₀ ∈ C) :
    ∃ y : Fin 6 → Fin 6 → ℝ, (∀ d ∈ Cᶜ, y d d = 0)
      ∧ 1 - D.weight a₀ = lam * cornerPairForm D C y u :=
  exists_corner_coweight_isolate_of_isPrimitiveDesign_of_isTie D hprimitive htie C
    (card_compl_eq_three_of_card_eq_three C hcard) hgap
    (corner_compl_det_ne_zero D hprimitive htie C hcard hlam hgap hresidual) ha₀

/-- **THE CEILING, ON THE RESIDUAL.** -/
theorem exists_corner_gapScale_window_of_planarResidual (D : WeightedDesign 6 3)
    (hprimitive : IsPrimitiveDesign D) (htie : IsTie D) (C : Finset (Fin 6))
    (hcard : C.card = 3) {lam : ℝ} (hlam : 0 ≤ lam) {u : Fin 3 → ℝ}
    (hgap : subsetSum D C - 1 = lam • atomMatrix u)
    (hresidual : ∀ w : Fin 3 → ℝ, w ⬝ᵥ w = 1 → (∀ d ∈ Cᶜ, D.atom d ⬝ᵥ w = 0) →
      (∀ scale : ℝ, w ≠ scale • u) → PlanarCornerPlaneGap D C w)
    {a₀ : Fin 6} (ha₀ : a₀ ∈ C) :
    ∃ y : Fin 6 → Fin 6 → ℝ, (∀ d ∈ Cᶜ, y d d = 0)
      ∧ 0 < lam * cornerPairForm D C y u ∧ lam * cornerPairForm D C y u < 1 :=
  exists_corner_gapScale_window_of_isPrimitiveDesign_of_isTie D hprimitive htie C
    (card_compl_eq_three_of_card_eq_three C hcard) hgap
    (corner_compl_det_ne_zero D hprimitive htie C hcard hlam hgap hresidual) ha₀

/-- **THE EXACT GAP SCALE, ON THE RESIDUAL.** -/
theorem exists_corner_gapScale_exact_of_planarResidual (D : WeightedDesign 6 3)
    (hprimitive : IsPrimitiveDesign D) (htie : IsTie D) (C : Finset (Fin 6))
    (hcard : C.card = 3) {lam : ℝ} (hlam : 0 ≤ lam) {u : Fin 3 → ℝ}
    (hgap : subsetSum D C - 1 = lam • atomMatrix u)
    (hresidual : ∀ w : Fin 3 → ℝ, w ⬝ᵥ w = 1 → (∀ d ∈ Cᶜ, D.atom d ⬝ᵥ w = 0) →
      (∀ scale : ℝ, w ≠ scale • u) → PlanarCornerPlaneGap D C w) :
    ∃ Y : Fin 6 → Fin 6 → Fin 6 → ℝ, (∀ a ∈ C, ∀ d ∈ Cᶜ, Y a d d = 0)
      ∧ lam * ((∑ a ∈ C, cornerPairForm D C (Y a) u
            * (D.atom a ⬝ᵥ ((subsetSum D Cᶜ).adjugate *ᵥ D.atom a)))
          - u ⬝ᵥ ((subsetSum D Cᶜ).adjugate *ᵥ u))
        = (subsetSum D Cᶜ).det * ∑ d ∈ Cᶜ, D.weight d :=
  exists_corner_gapScale_exact_of_isPrimitiveDesign_of_isTie D hprimitive htie C hcard
    (card_compl_eq_three_of_card_eq_three C hcard) hgap
    (corner_compl_det_ne_zero D hprimitive htie C hcard hlam hgap hresidual)

/-- **THE GAP SCALE LEAVES THE SYSTEM, ON THE RESIDUAL.** -/
theorem exists_corner_lamFree_positivity_of_planarResidual (D : WeightedDesign 6 3)
    (hprimitive : IsPrimitiveDesign D) (htie : IsTie D) (C : Finset (Fin 6))
    (hcard : C.card = 3) {lam : ℝ} (hlam : 0 < lam) {u : Fin 3 → ℝ}
    (hgap : subsetSum D C - 1 = lam • atomMatrix u)
    (hresidual : ∀ w : Fin 3 → ℝ, w ⬝ᵥ w = 1 → (∀ d ∈ Cᶜ, D.atom d ⬝ᵥ w = 0) →
      (∀ scale : ℝ, w ≠ scale • u) → PlanarCornerPlaneGap D C w) :
    ∃ Y : Fin 6 → Fin 6 → Fin 6 → ℝ, (∀ a ∈ C, ∀ d ∈ Cᶜ, Y a d d = 0)
      ∧ ∀ d ∈ Cᶜ, (outsideCoord D C d u) ^ 2
        < ∑ a ∈ C, cornerPairForm D C (Y a) u * (outsideCoord D C d (D.atom a)) ^ 2 :=
  exists_corner_lamFree_positivity_of_isPrimitiveDesign_of_isTie D hprimitive htie C
    (card_compl_eq_three_of_card_eq_three C hcard) hlam hgap
    (corner_compl_det_ne_zero D hprimitive htie C hcard hlam.le hgap hresidual)

/-! ## Part 9 — the erased-atom reading form at a corner -/

/-- **THE ERASED-ATOM GAP FORM AT A CORNER.**  At a corner the gap of the five
set that omits one atom reads every probe as the axis term plus the outside
readings minus the omitted reading.  The corner atoms leave the statement, and no
planarity and no tie are necessary. -/
theorem corner_erase_gap_form (D : WeightedDesign m k) (C : Finset (Fin m))
    {lam : ℝ} {u : Fin k → ℝ}
    (hgap : subsetSum D C - 1 = lam • atomMatrix u)
    (a : Fin m) (probe : Fin k → ℝ) :
    probe ⬝ᵥ ((subsetSum D (Finset.univ.erase a) - 1) *ᵥ probe)
      = lam * (u ⬝ᵥ probe) ^ 2 + (∑ d ∈ Cᶜ, (D.atom d ⬝ᵥ probe) ^ 2)
        - (D.atom a ⬝ᵥ probe) ^ 2 := by
  have herase := dominationGap_form D (Finset.univ.erase a) probe
  have hall : (∑ c ∈ Finset.univ.erase a, (D.atom c ⬝ᵥ probe) ^ 2)
      + (D.atom a ⬝ᵥ probe) ^ 2 = ∑ c, (D.atom c ⬝ᵥ probe) ^ 2 :=
    Finset.sum_erase_add Finset.univ _ (Finset.mem_univ a)
  have hsplit := Finset.sum_add_sum_compl C fun c => (D.atom c ⬝ᵥ probe) ^ 2
  have hcorner : ∑ c ∈ C, (D.atom c ⬝ᵥ probe) ^ 2
      = probe ⬝ᵥ probe + lam * (u ⬝ᵥ probe) ^ 2 := by
    have hform := dominationGap_form D C probe
    rw [hgap, Matrix.smul_mulVec, dotProduct_smul, dotProduct_atomMatrix_mulVec,
      smul_eq_mul] at hform
    linarith
  rw [herase]
  linarith

/-- **THE AXIS AND THE OUTSIDE TRIPLE BEAT EVERY ATOM.**  At a primitive `(6,3)`
tie with a corner, the squared reading of any atom is less than the axis term
plus the outside readings, at every nonzero probe.  The five set clause supplies
the strictness, and that clause is real-only. -/
theorem corner_erase_reading_lt (D : WeightedDesign 6 3)
    (hprimitive : IsPrimitiveDesign D) (htie : IsTie D) (C : Finset (Fin 6))
    {lam : ℝ} {u : Fin 3 → ℝ}
    (hgap : subsetSum D C - 1 = lam • atomMatrix u)
    (a : Fin 6) {probe : Fin 3 → ℝ} (hprobe : probe ≠ 0) :
    (D.atom a ⬝ᵥ probe) ^ 2
      < lam * (u ⬝ᵥ probe) ^ 2 + ∑ d ∈ Cᶜ, (D.atom d ⬝ᵥ probe) ^ 2 := by
  have hfive : (subsetSum D (Finset.univ.erase a) - 1).PosDef :=
    (posDef_gap_erase_iff D (by norm_num) a).mpr
      (totalGapReading_lt_one_of_isPrimitiveDesign_of_isTie_sixThree D hprimitive htie a)
  have hpos := hfive.dotProduct_mulVec_pos hprobe
  rw [star_trivial, corner_erase_gap_form D C hgap a probe] at hpos
  linarith

/-- **THE OUTSIDE TRIPLE BEATS EVERY SHIFTED ATOM READING.**  On the planar
branch the axis term dies at the probe that shifts a plane direction along the
normal until the axis reads zero.  The outside readings do not change under that
shift, because no outside atom reads the normal. -/
theorem planarCorner_shifted_reading_lt (D : WeightedDesign 6 3)
    (hprimitive : IsPrimitiveDesign D) (htie : IsTie D) (C : Finset (Fin 6))
    {lam : ℝ} {u w : Fin 3 → ℝ} (hw : w ≠ 0)
    (hgap : subsetSum D C - 1 = lam • atomMatrix u)
    (hplanar : ∀ d ∈ Cᶜ, D.atom d ⬝ᵥ w = 0)
    (a : Fin 6) {z : Fin 3 → ℝ} (hz : z ⬝ᵥ w = 0) (hzne : z ≠ 0) :
    ((D.atom a ⬝ᵥ z) - (u ⬝ᵥ z) / (u ⬝ᵥ w) * (D.atom a ⬝ᵥ w)) ^ 2
      < ∑ d ∈ Cᶜ, (D.atom d ⬝ᵥ z) ^ 2 := by
  have hdot := planarCorner_axis_dot_ne_zero D hprimitive htie C hw hgap hplanar
  set shift : ℝ := (u ⬝ᵥ z) / (u ⬝ᵥ w) with hshift
  set probe : Fin 3 → ℝ := z - shift • w with hprobe
  have hread : ∀ v : Fin 3 → ℝ, v ⬝ᵥ probe = (v ⬝ᵥ z) - shift * (v ⬝ᵥ w) := by
    intro v
    rw [hprobe, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have haxis : u ⬝ᵥ probe = 0 := by
    rw [hread u, hshift]
    field_simp
    ring
  have hne : probe ≠ 0 := by
    intro hzero
    have hzeq : z = shift • w := by
      have := hprobe ▸ hzero
      rwa [sub_eq_zero] at this
    rw [hzeq, smul_dotProduct, smul_eq_mul] at hz
    rcases mul_eq_zero.mp hz with hs | hcon
    · rw [hzeq, hs, zero_smul] at hzne
      exact hzne rfl
    · exact absurd hcon (ne_of_gt (dotProduct_self_pos hw))
  have hmain := corner_erase_reading_lt D hprimitive htie C hgap a hne
  rw [haxis, hread (D.atom a)] at hmain
  have houtside : ∀ d ∈ Cᶜ, (D.atom d ⬝ᵥ probe) ^ 2 = (D.atom d ⬝ᵥ z) ^ 2 := by
    intro d hd
    rw [hread (D.atom d), hplanar d hd, mul_zero, sub_zero]
  rw [Finset.sum_congr rfl houtside] at hmain
  simpa using hmain

/-- **EVERY OUTSIDE PAIR SPANS THE PLANE.**  At a primitive `(6,3)` tie with a
planar corner, two outside atoms already read every nonzero plane direction with
a positive total.  So no outside pair is a single line. -/
theorem planarCorner_outsidePair_spans (D : WeightedDesign 6 3)
    (hprimitive : IsPrimitiveDesign D) (htie : IsTie D) (C : Finset (Fin 6))
    {lam : ℝ} {u w : Fin 3 → ℝ} (hw : w ≠ 0)
    (hgap : subsetSum D C - 1 = lam • atomMatrix u)
    (hplanar : ∀ d ∈ Cᶜ, D.atom d ⬝ᵥ w = 0)
    {d : Fin 6} (hd : d ∈ Cᶜ) {z : Fin 3 → ℝ} (hz : z ⬝ᵥ w = 0) (hzne : z ≠ 0) :
    0 < ∑ x ∈ (Cᶜ : Finset (Fin 6)).erase d, (D.atom x ⬝ᵥ z) ^ 2 := by
  have hmain := planarCorner_shifted_reading_lt D hprimitive htie C hw hgap hplanar
    d hz hzne
  rw [hplanar d hd, mul_zero, sub_zero] at hmain
  have hsplit : (∑ x ∈ (Cᶜ : Finset (Fin 6)).erase d, (D.atom x ⬝ᵥ z) ^ 2)
      + (D.atom d ⬝ᵥ z) ^ 2 = ∑ x ∈ Cᶜ, (D.atom x ⬝ᵥ z) ^ 2 :=
    Finset.sum_erase_add Cᶜ _ hd
  linarith

end Gtz
