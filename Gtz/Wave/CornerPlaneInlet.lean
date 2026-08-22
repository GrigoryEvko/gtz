import Gtz.Wave.CorankOnePlanePair
import Gtz.Wave.CornerReducedSystem
import Gtz.Wave.RefusalConeGeometry
import Gtz.Design.LineClassObstructions

/-!
# The rank-two plane inlet at a corner

A **corner** of a design is a `k`-subset `C` whose domination gap is rank one,
`S_C − 1 = lam • atomMatrix u`.  This module reads the corner on the plane
`u^perp` and wires the plane reading into the landed Schur producer.

## Two halves that were already in the tree

* `Gtz.exists_plane_covering_pair` (`Gtz/Wave/CorankOnePlanePair.lean`) aims
  rank-two GTZ at one plane: EVERY rank-three design carries, for every nonzero
  direction, a pair of labels whose atoms cover every reading of the orthogonal
  plane.
* `Gtz.posDef_of_normalSurplus_planeCover` (`Gtz/Design/LineClassObstructions.lean`)
  is the strict lift: an axis surplus plus a strict plane Schur inequality makes
  a label set a STRICT dominator, by one completed square.

Neither half had been pointed at a corner, and neither had a weak companion.
This module supplies both.

## What the corner adds

* `Gtz.corner_plane_parseval` — on `u^perp` the inside atoms of a corner are an
  UNWEIGHTED Parseval frame, exactly.  The corner triple has plane slack zero.
* `Gtz.corner_plane_shadow_total` — the inside plane shadows carry total leverage
  exactly two, whatever the gap scale is.
* `Gtz.corner_planePair_inside_reads_zero` — a pair INSIDE the corner covers the
  plane only if the third inside atom reads zero on the whole plane.  A covering
  pair thus meets the complement of the corner.
* `Gtz.corner_exists_axisReading_ge` — some inside atom reads the axis at least
  `(1 + lam) / 3`, so the axis surplus of a lifted triple is free once the gap
  scale is more than two.

## The inlet

`Gtz.plane_inlet_slack_nonneg` says the plane pair makes the Schur right-hand
side NONNEGATIVE at every label set that contains the pair.  This is what the
plane cover buys: it does not prove the Schur inequality, it stops the inequality
from being vacuously false.  `Gtz.corner_tie_inlet_refusal` then reads a tie
against the pair.

## FIELD legality

The plane pair comes from `Gtz.gtz_rank_two`, whose constant one is REAL-ONLY.
Over the complex numbers the rank-two constant is less than one, and a primitive
all-heavy complex corner tie exists.  The chain of this module therefore fails
over the complex numbers at exactly the step it must.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix Finset

variable {m k : ℕ}

/-! ## 1. The axis and plane split of a probe -/

/-- The plane part of a probe reads zero against the axis. -/
theorem inletSplit_dotProduct_axis {u : Fin k → ℝ} (hunit : u ⬝ᵥ u = 1)
    (y : Fin k → ℝ) : (y - (y ⬝ᵥ u) • u) ⬝ᵥ u = 0 := by
  rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, hunit, mul_one, sub_self]

/-- A probe is its plane part plus its axis part. -/
theorem inletSplit_add {u : Fin k → ℝ} (y : Fin k → ℝ) :
    (y - (y ⬝ᵥ u) • u) + (y ⬝ᵥ u) • u = y := by
  abel

/-- **Pythagoras at the axis.**  The squared length of a probe splits into the
squared length of its plane part and the square of its axis reading. -/
theorem inletSplit_dotProduct_self {u : Fin k → ℝ} (hunit : u ⬝ᵥ u = 1)
    (y : Fin k → ℝ) :
    y ⬝ᵥ y = (y - (y ⬝ᵥ u) • u) ⬝ᵥ (y - (y ⬝ᵥ u) • u) + (y ⬝ᵥ u) ^ 2 := by
  have hcomm : u ⬝ᵥ y = y ⬝ᵥ u := dotProduct_comm u y
  simp only [dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct,
    smul_eq_mul, hunit, hcomm]
  ring

/-- Every atom reads a probe as its plane reading plus the scaled axis reading. -/
theorem atom_dotProduct_inletSplit (g y : Fin k → ℝ) (u : Fin k → ℝ) :
    g ⬝ᵥ y = g ⬝ᵥ (y - (y ⬝ᵥ u) • u) + (y ⬝ᵥ u) * (g ⬝ᵥ u) := by
  rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
  ring

/-- **The gap form of a label set at a split probe.**  Three sums in the plane
part carry the whole quadratic form: the plane slack, the coupling, and the axis
surplus. -/
theorem inletGapForm_split (D : WeightedDesign m k) (T : Finset (Fin m))
    {u : Fin k → ℝ} (hunit : u ⬝ᵥ u = 1) (y : Fin k → ℝ) :
    y ⬝ᵥ ((subsetSum D T - 1) *ᵥ y)
      = ((∑ c ∈ T, (D.atom c ⬝ᵥ (y - (y ⬝ᵥ u) • u)) ^ 2)
            - (y - (y ⬝ᵥ u) • u) ⬝ᵥ (y - (y ⬝ᵥ u) • u))
        + 2 * (y ⬝ᵥ u)
            * (∑ c ∈ T, (D.atom c ⬝ᵥ u) * (D.atom c ⬝ᵥ (y - (y ⬝ᵥ u) • u)))
        + (y ⬝ᵥ u) ^ 2 * ((∑ c ∈ T, (D.atom c ⬝ᵥ u) ^ 2) - 1) := by
  classical
  set x : Fin k → ℝ := y - (y ⬝ᵥ u) • u with hx
  set s : ℝ := y ⬝ᵥ u with hs
  have hexpand : ∑ c ∈ T, (D.atom c ⬝ᵥ y) ^ 2
      = (∑ c ∈ T, (D.atom c ⬝ᵥ x) ^ 2)
        + 2 * s * (∑ c ∈ T, (D.atom c ⬝ᵥ u) * (D.atom c ⬝ᵥ x))
        + s ^ 2 * ∑ c ∈ T, (D.atom c ⬝ᵥ u) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [atom_dotProduct_inletSplit (D.atom c) y u, ← hx, ← hs]
    ring
  rw [dominationGap_form, hexpand, inletSplit_dotProduct_self hunit y, ← hx, ← hs]
  ring

/-! ## 2. The weak lift -/

/-- **THE LIFT, WEAK FORM.**  A label set that covers the plane of a unit axis,
carries a positive axis surplus, and satisfies the NON-STRICT plane Schur
inequality is a weak dominator.

This is the weak companion of the landed strict producer
`Gtz.posDef_of_normalSurplus_planeCover`, and it holds at every rank, not only at
rank three.  The strict producer needs no plane cover, because a strict Schur
inequality forces one.  The weak statement does need the cover, and that cover is
what `Gtz.exists_plane_covering_pair` supplies free of charge.

The proof is one completed square:
`d * (P + 2 s B + s^2 d) = (s d + B)^2 + (d P − B^2)`. -/
theorem dominates_of_planeCover_of_axisSurplus (D : WeightedDesign m k)
    (T : Finset (Fin m)) {u : Fin k → ℝ} (hunit : u ⬝ᵥ u = 1)
    (hcover : ∀ x : Fin k → ℝ, x ⬝ᵥ u = 0 →
      x ⬝ᵥ x ≤ ∑ c ∈ T, (D.atom c ⬝ᵥ x) ^ 2)
    (hsurplus : 0 < (∑ c ∈ T, (D.atom c ⬝ᵥ u) ^ 2) - 1)
    (hschur : ∀ x : Fin k → ℝ, x ⬝ᵥ u = 0 →
      (∑ c ∈ T, (D.atom c ⬝ᵥ u) * (D.atom c ⬝ᵥ x)) ^ 2
        ≤ ((∑ c ∈ T, (D.atom c ⬝ᵥ u) ^ 2) - 1)
            * ((∑ c ∈ T, (D.atom c ⬝ᵥ x) ^ 2) - x ⬝ᵥ x)) :
    Dominates D T := by
  classical
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨((Matrix.posSemidef_sum T fun c _ =>
        posSemidef_atomMatrix (D.atom c)).1).sub Matrix.isHermitian_one, fun y => ?_⟩
  rw [star_trivial, inletGapForm_split D T hunit y]
  set x : Fin k → ℝ := y - (y ⬝ᵥ u) • u with hx
  set s : ℝ := y ⬝ᵥ u with hs
  have hxperp : x ⬝ᵥ u = 0 := inletSplit_dotProduct_axis hunit y
  set d : ℝ := (∑ c ∈ T, (D.atom c ⬝ᵥ u) ^ 2) - 1 with hd
  set bee : ℝ := ∑ c ∈ T, (D.atom c ⬝ᵥ u) * (D.atom c ⬝ᵥ x) with hbee
  set pee : ℝ := (∑ c ∈ T, (D.atom c ⬝ᵥ x) ^ 2) - x ⬝ᵥ x with hpee
  have hpeeNonneg : 0 ≤ pee := by
    have hc := hcover x hxperp
    rw [hpee]
    linarith
  have hschurX : bee ^ 2 ≤ d * pee := hschur x hxperp
  have hgoal : 0 ≤ pee + 2 * s * bee + s ^ 2 * d := by
    rcases le_or_gt 0 (pee + 2 * s * bee + s ^ 2 * d) with hok | hbad
    · exact hok
    · exfalso
      nlinarith [hsurplus, hschurX, hpeeNonneg, sq_nonneg (s * d + bee), hbad]
  linarith

/-! ## 3. What the corner hands to the lift -/

/-- **THE INSIDE PLANE PARSEVAL.**  On the orthogonal plane of the corner axis the
inside atoms of a corner are an UNWEIGHTED Parseval frame: their squared readings
total the squared length of the probe exactly, with no gap scale left over.

The corner triple therefore has plane slack ZERO, which is why no proper subset of
it can cover the plane. -/
theorem corner_plane_parseval (D : WeightedDesign m 3) (C : Finset (Fin m))
    {lam : ℝ} {u : Fin 3 → ℝ} (hgap : subsetSum D C - 1 = lam • atomMatrix u)
    {x : Fin 3 → ℝ} (hx : x ⬝ᵥ u = 0) :
    ∑ c ∈ C, (D.atom c ⬝ᵥ x) ^ 2 = x ⬝ᵥ x := by
  have hcomm : u ⬝ᵥ x = 0 := by rw [dotProduct_comm]; exact hx
  rw [inside_quadForm_of_rankOneGap D C hgap x, hcomm]
  ring

/-- **THE INSIDE SHADOW TRACE.**  The plane shadows of the inside atoms of a corner
carry total leverage exactly two, whatever the gap scale is.

This is the unweighted corner reading of the plane trace.  The weighted reading
over the whole design is `Gtz.sum_weight_mul_shadowPairing_self`. -/
theorem corner_plane_shadow_total (D : WeightedDesign m 3) (C : Finset (Fin m))
    {lam : ℝ} {u : Fin 3 → ℝ} (hunit : u ⬝ᵥ u = 1)
    (hgap : subsetSum D C - 1 = lam • atomMatrix u) :
    ∑ c ∈ C, (leverageOf (D.atom c) - (D.atom c ⬝ᵥ u) ^ 2) = 2 := by
  classical
  have hsum : subsetSum D C = 1 + lam • atomMatrix u := by rw [← hgap]; abel
  have htraceLeft : Matrix.trace (subsetSum D C) = ∑ c ∈ C, leverageOf (D.atom c) := by
    rw [subsetSum, Matrix.trace_sum]
    exact Finset.sum_congr rfl fun c _ => trace_atomMatrix (D.atom c)
  have hleverageAxis : leverageOf u = 1 := by
    rw [leverageOf]
    have : u ⬝ᵥ u = ∑ i, u i ^ 2 := by
      simp only [dotProduct, sq]
    rw [← this]
    exact hunit
  have htraceRight : Matrix.trace (subsetSum D C) = 3 + lam := by
    rw [hsum, Matrix.trace_add, Matrix.trace_smul, trace_atomMatrix, hleverageAxis,
      Matrix.trace_one, smul_eq_mul, mul_one]
    norm_num
  have hleverageSum : ∑ c ∈ C, leverageOf (D.atom c) = 3 + lam := by
    rw [← htraceLeft, htraceRight]
  have haxisSum : ∑ c ∈ C, (D.atom c ⬝ᵥ u) ^ 2 = 1 + lam := by
    rw [inside_quadForm_of_rankOneGap D C hgap u, hunit]
    ring
  rw [Finset.sum_sub_distrib, hleverageSum, haxisSum]
  ring

/-- **NO PAIR INSIDE A CORNER COVERS ITS PLANE.**  The inside atoms tile the plane
exactly, so if two of them already cover it the third must read zero on the whole
plane, that is, it is parallel to the corner axis.

Consequence: at a corner with no inside atom parallel to the axis, every pair that
covers the plane meets the COMPLEMENT of the corner.  The plane pair delivered by
`Gtz.exists_plane_covering_pair` is therefore never an inside pair. -/
theorem corner_planePair_inside_reads_zero (D : WeightedDesign m 3) (C : Finset (Fin m))
    {lam : ℝ} {u : Fin 3 → ℝ} (hgap : subsetSum D C - 1 = lam • atomMatrix u)
    {p q r : Fin m} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hC : C = {p, q, r})
    (hcover : ∀ x : Fin 3 → ℝ, x ⬝ᵥ u = 0 →
      x ⬝ᵥ x ≤ (D.atom p ⬝ᵥ x) ^ 2 + (D.atom q ⬝ᵥ x) ^ 2)
    {x : Fin 3 → ℝ} (hx : x ⬝ᵥ u = 0) :
    D.atom r ⬝ᵥ x = 0 := by
  classical
  have htile := corner_plane_parseval D C hgap hx
  rw [hC, Finset.sum_insert (by simp [hpq, hpr]), Finset.sum_insert (by simp [hqr]),
    Finset.sum_singleton] at htile
  have hc := hcover x hx
  have hnonneg := sq_nonneg (D.atom r ⬝ᵥ x)
  have hsq : (D.atom r ⬝ᵥ x) ^ 2 = 0 := by linarith
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hsq

/-- **THE AXIS SURPLUS IS A PIGEONHOLE.**  The inside atoms of a corner read the
axis with total `1 + lam`, so one of them alone reads at least `(1 + lam) / 3`.

Once the gap scale is more than two, that single reading already exceeds one, and
the axis surplus of any label set containing this atom is free. -/
theorem corner_exists_axisReading_ge (D : WeightedDesign m 3) (C : Finset (Fin m))
    (hcard : C.card = 3) {lam : ℝ} {u : Fin 3 → ℝ} (hunit : u ⬝ᵥ u = 1)
    (hgap : subsetSum D C - 1 = lam • atomMatrix u) :
    ∃ e ∈ C, (1 + lam) / 3 ≤ (D.atom e ⬝ᵥ u) ^ 2 := by
  classical
  have hne : C.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨e, he, hmax⟩ := C.exists_max_image (fun c => (D.atom c ⬝ᵥ u) ^ 2) hne
  refine ⟨e, he, ?_⟩
  have haxisSum : ∑ c ∈ C, (D.atom c ⬝ᵥ u) ^ 2 = 1 + lam := by
    rw [inside_quadForm_of_rankOneGap D C hgap u, hunit]
    ring
  have hbound : ∑ c ∈ C, (D.atom c ⬝ᵥ u) ^ 2 ≤ C.card • (D.atom e ⬝ᵥ u) ^ 2 :=
    Finset.sum_le_card_nsmul C _ _ fun c hc => hmax c hc
  rw [haxisSum, hcard] at hbound
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at hbound
  linarith

/-- **A GAP SCALE ABOVE TWO MAKES THE AXIS SURPLUS FREE.**  Some inside atom of a
corner reads the axis above one as soon as the gap scale is more than two, and
every label set that contains that atom then carries a positive axis surplus.

This discharges the first of the two hypotheses of the strict producer
`Gtz.posDef_of_normalSurplus_planeCover` at a corner, unconditionally.  What
remains at such a corner is the Schur inequality alone. -/
theorem corner_exists_axisSurplus_of_two_lt_gapScale (D : WeightedDesign m 3)
    (C : Finset (Fin m)) (hcard : C.card = 3) {lam : ℝ} {u : Fin 3 → ℝ}
    (hunit : u ⬝ᵥ u = 1) (hgap : subsetSum D C - 1 = lam • atomMatrix u)
    (hlam : 2 < lam) :
    ∃ e ∈ C, ∀ T : Finset (Fin m), e ∈ T →
      1 < ∑ c ∈ T, (D.atom c ⬝ᵥ u) ^ 2 := by
  classical
  obtain ⟨e, he, hread⟩ := corner_exists_axisReading_ge D C hcard hunit hgap
  refine ⟨e, he, fun T hmem => ?_⟩
  have hsingle : (D.atom e ⬝ᵥ u) ^ 2 ≤ ∑ c ∈ T, (D.atom c ⬝ᵥ u) ^ 2 :=
    Finset.single_le_sum (f := fun c => (D.atom c ⬝ᵥ u) ^ 2)
      (fun c _ => sq_nonneg _) hmem
  linarith

/-! ## 4. The inlet -/

/-- **WHAT THE PLANE PAIR BUYS.**  Every rank-three design carries a pair of labels
covering the plane of any nonzero axis, and at every label set containing that pair
the plane slack is NONNEGATIVE at every in-plane probe.

The plane slack is the right-hand factor of the Schur inequality of
`Gtz.posDef_of_normalSurplus_planeCover`.  So the pair does not prove the Schur
inequality: it stops the inequality from being vacuously false, and it names the
label sets at which the strict lift is worth attempting. -/
theorem plane_inlet_slack_nonneg (D : WeightedDesign m 3) {u : Fin 3 → ℝ}
    (hne : u ≠ 0) :
    ∃ pairFirst pairSecond : Fin m, pairFirst ≠ pairSecond ∧
      ∀ T : Finset (Fin m), pairFirst ∈ T → pairSecond ∈ T →
        ∀ x : Fin 3 → ℝ, x ⬝ᵥ u = 0 →
          0 ≤ (∑ c ∈ T, (D.atom c ⬝ᵥ x) ^ 2) - x ⬝ᵥ x := by
  classical
  obtain ⟨pairFirst, pairSecond, hne', hcover⟩ := exists_plane_covering_pair D hne
  refine ⟨pairFirst, pairSecond, hne', fun T hfirst hsecond x hx => ?_⟩
  have hpair := hcover x hx
  have hsubset : ({pairFirst, pairSecond} : Finset (Fin m)) ⊆ T := by
    intro c hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl
    · exact hfirst
    · exact hsecond
  have hmono : ∑ c ∈ ({pairFirst, pairSecond} : Finset (Fin m)), (D.atom c ⬝ᵥ x) ^ 2
      ≤ ∑ c ∈ T, (D.atom c ⬝ᵥ x) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsubset fun c _ _ => sq_nonneg _
  rw [Finset.sum_insert (by simp [hne']), Finset.sum_singleton] at hmono
  linarith

/-- **THE INLET AT A CORNER, WEAK.**  At a corner, a label set that contains the
plane pair of the corner axis, carries a positive axis surplus, and satisfies the
non-strict Schur inequality is a weak dominator.

The plane cover hypothesis of `Gtz.dominates_of_planeCover_of_axisSurplus` is
discharged here by rank-two GTZ, so the two hypotheses that remain read the axis
and the coupling only. -/
theorem exists_plane_inlet_pair (D : WeightedDesign m 3) {u : Fin 3 → ℝ}
    (hunit : u ⬝ᵥ u = 1) :
    ∃ pairFirst pairSecond : Fin m, pairFirst ≠ pairSecond ∧
      ∀ T : Finset (Fin m), pairFirst ∈ T → pairSecond ∈ T →
        0 < (∑ c ∈ T, (D.atom c ⬝ᵥ u) ^ 2) - 1 →
        (∀ x : Fin 3 → ℝ, x ⬝ᵥ u = 0 →
          (∑ c ∈ T, (D.atom c ⬝ᵥ u) * (D.atom c ⬝ᵥ x)) ^ 2
            ≤ ((∑ c ∈ T, (D.atom c ⬝ᵥ u) ^ 2) - 1)
                * ((∑ c ∈ T, (D.atom c ⬝ᵥ x) ^ 2) - x ⬝ᵥ x)) →
        Dominates D T := by
  classical
  have hne : u ≠ 0 := by
    intro hzero
    rw [hzero] at hunit
    simp at hunit
  obtain ⟨pairFirst, pairSecond, hne', hcover⟩ := exists_plane_covering_pair D hne
  refine ⟨pairFirst, pairSecond, hne', fun T hfirst hsecond hsurplus hschur => ?_⟩
  refine dominates_of_planeCover_of_axisSurplus D T hunit (fun x hx => ?_) hsurplus hschur
  have hpair := hcover x hx
  have hsubset : ({pairFirst, pairSecond} : Finset (Fin m)) ⊆ T := by
    intro c hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl
    · exact hfirst
    · exact hsecond
  have hmono : ∑ c ∈ ({pairFirst, pairSecond} : Finset (Fin m)), (D.atom c ⬝ᵥ x) ^ 2
      ≤ ∑ c ∈ T, (D.atom c ⬝ᵥ x) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsubset fun c _ _ => sq_nonneg _
  rw [Finset.sum_insert (by simp [hne']), Finset.sum_singleton] at hmono
  linarith

/-- **THE CORNER TIE REFUSES THE INLET.**  At a tie, every card-three label set
fails the axis surplus or fails the STRICT plane Schur inequality, at every unit
axis.

This is the corner residual with the plane geometry removed.  Read it at the plane
pair of `Gtz.plane_inlet_slack_nonneg`: there the second factor of the Schur
product is nonnegative, so the refusal is a genuine inequality between the coupling
and the axis surplus, and never a sign accident. -/
theorem tie_inlet_refusal (D : WeightedDesign m 3) (htie : IsTie D)
    {u : Fin 3 → ℝ} (hunit : u ⬝ᵥ u = 1) (T : Finset (Fin m)) (hcard : T.card = 3) :
    (∑ c ∈ T, (D.atom c ⬝ᵥ u) ^ 2) ≤ 1 ∨
      ∃ x : Fin 3 → ℝ, x ⬝ᵥ u = 0 ∧ x ≠ 0 ∧
        ((∑ c ∈ T, (D.atom c ⬝ᵥ u) ^ 2) - 1)
            * ((∑ c ∈ T, (D.atom c ⬝ᵥ x) ^ 2) - x ⬝ᵥ x)
          ≤ (∑ c ∈ T, (D.atom c ⬝ᵥ u) * (D.atom c ⬝ᵥ x)) ^ 2 := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨hsurplus, hschur⟩ := hcon
  refine htie.2 T hcard (posDef_of_normalSurplus_planeCover D T u hunit hsurplus ?_)
  intro probe hperp hprobeNe
  have hstrict := hschur probe hperp hprobeNe
  have hcomm : ∀ c : Fin m, (D.atom c ⬝ᵥ probe) * (D.atom c ⬝ᵥ u)
      = (D.atom c ⬝ᵥ u) * (D.atom c ⬝ᵥ probe) := fun c => mul_comm _ _
  rw [Finset.sum_congr rfl fun c _ => hcomm c]
  linarith

/-- **THE CORNER RESIDUAL AT A GAP SCALE ABOVE TWO.**  At a tie with a corner whose
gap scale is more than two, some inside atom carries the axis surplus for every
label set that contains it, so every card-three label set through that atom must
fail the STRICT Schur inequality.

One inequality at one in-plane direction is all that stands between this corner and
a contradiction.  The axis half is discharged, the plane half is a theorem, and
`Gtz.plane_inlet_slack_nonneg` keeps the failing inequality from being a sign
accident at the label sets that also contain the plane pair. -/
theorem corner_tie_schur_refusal_of_two_lt_gapScale (D : WeightedDesign m 3)
    (htie : IsTie D) (C : Finset (Fin m)) (hcard : C.card = 3) {lam : ℝ}
    {u : Fin 3 → ℝ} (hunit : u ⬝ᵥ u = 1)
    (hgap : subsetSum D C - 1 = lam • atomMatrix u) (hlam : 2 < lam) :
    ∃ e ∈ C, ∀ T : Finset (Fin m), T.card = 3 → e ∈ T →
      ∃ x : Fin 3 → ℝ, x ⬝ᵥ u = 0 ∧ x ≠ 0 ∧
        ((∑ c ∈ T, (D.atom c ⬝ᵥ u) ^ 2) - 1)
            * ((∑ c ∈ T, (D.atom c ⬝ᵥ x) ^ 2) - x ⬝ᵥ x)
          ≤ (∑ c ∈ T, (D.atom c ⬝ᵥ u) * (D.atom c ⬝ᵥ x)) ^ 2 := by
  classical
  obtain ⟨e, he, hsurplus⟩ :=
    corner_exists_axisSurplus_of_two_lt_gapScale D C hcard hunit hgap hlam
  refine ⟨e, he, fun T hcardT hmem => ?_⟩
  rcases tie_inlet_refusal D htie hunit T hcardT with hbad | hgood
  · exact absurd (hsurplus T hmem) (not_lt.mpr hbad)
  · exact hgood

end Gtz
