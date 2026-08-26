/-
Copyright (c) 2026 Grigory Evko. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
# The corner-only configuration, and the mixed triples that a corner refuses

`Gtz.GenericDominatorSelectorSixThree` asks for one GENERIC dominating triple at
every primitive all-heavy `(6,3)` tie.  Its negation says that every dominator is
degenerate.  That negation splits into three configurations: every dominator is a
corner, every dominator is anchored, or the two kinds occur together.  This module
attacks the first configuration and names it `Gtz.AllDominatorsAreCorners`.

## 1. What the module adds

`Gtz/Wave/SelectorAttack.lean` prices nine of the twenty triples of a corner in the
DETERMINANT vocabulary.  A counting argument needs the DOMINATOR vocabulary, and
the passage costs one lemma: a dominating gap is positive semidefinite, so its
determinant is nonnegative.  Section 2 makes that passage and adds two laws that
the corner lane did not carry.

* `Gtz.corner_mixed_not_dominates_of_blindReading_ne_zero` — an outside atom that
  reads the blind direction of an inside pair at a nonzero value cannot complete
  that pair to a dominator.  The rate is `Gtz.pairAnchor_det_update`.
* `Gtz.corner_mixed_dominates_bracket_eq_zero` — THE AXIS PLANE LAW.  A mixed
  dominator puts its outside atom in the plane of the corner axis and the OPPOSITE
  inside atom.  The blind direction of the pair `{y, z}` is orthogonal to the axis
  and to `g_x`, so the plane it cuts is exactly that one.
* `Gtz.corner_outside_parallel_axis_of_three_mixed` — an outside atom that
  completes ALL THREE inside pairs to dominators is parallel to the corner axis.
  The three axis planes meet in the axis alone.

## 2. The counting position

Each inside pair of a corner refuses two of the three outside atoms
(`Gtz.corner_two_outside_not_dominates`), so at least six of the nine mixed triples
are not dominators (`Gtz.corner_six_mixed_not_dominates`).  A corner therefore
excludes six of the twenty triples, and the twelve triples it does not price are
the corner itself, three mixed ones, the nine triples with one inside atom, and the
complement.

That is not a contradiction, and the reason is recorded plainly.  The tree carries
NO unconditional floor on the number of dominators of a `(6,3)` tie.  The two
counting statements at that size,
`Gtz.seven_le_card_dominatingFamily_of_isTie_sixThree_of_light` and its primed
form, both need a LIGHT atom, which all-heaviness excludes.  And
`Gtz.card_dominatingFamily_not_matroid_invariant` records that the counting
programme has no room at `(6,3)`.  A tie whose only dominator is one corner
satisfies `Gtz.AllDominatorsAreCorners` with nothing left to count.  So the
corner-only configuration is not reachable by counting alone.

## 3. The complement branch, closed

`Gtz.not_rankOneGap_compl_of_rankOneGap` closes the complement branch outright.  No
design carries a rank-one gap on a selection of two labels or more AND a rank-one
gap on its complement.

The proof is three lines of energy.  Each gap kernel is a plane of the three-space,
so the two planes meet in a line.  A probe on that line makes each half read exactly
its own energy, so each half caps every one of its readings at that energy.  Parseval
puts the weighted mean of the readings at the same energy, and every weight is
positive, so EVERY reading equals the energy.  A half of three labels then reads
three times the energy it is allowed.

The statement needs no tie, no primitivity, no heaviness, and no sign on either
scale.  Its consequences here are
`Gtz.cornerOnly_compl_det_neg` — at a corner-only primitive `(6,3)` tie the
complement of a corner has a strictly negative gap determinant — and
`Gtz.cornerOnly_dominators_not_disjoint` — no two dominators of a corner-only design
are disjoint.

## 4. The measured position of the target

[MEASURED 2026-08-26, `scratchpad/corner/{co,cons,disj}.c`, C with OpenMP, 384
threads.  Two independent instruments agree.  The first minimises a penalty over
the whitened chart `g_c = L^{-1} v_c`.  The second builds the corner exactly: a
triple whose Gram is `I + a a'` realises a corner, its three atoms are the columns
of the matrix square root of that Gram, and the six weights then solve one linear
system of six equations, with `sum_c t_c = 1` as the single extra scalar equation.

Corner dominators at a primitive all-heavy `(6,3)` DESIGN, with no tie asked for:

- ONE corner: EXISTS.  Smallest weight `0.135`, leverages `1.84` thru `5.57`.
- TWO corners on a shared pair: EXIST.  Smallest weight `0.063`.
- THREE corners on a shared pair: EXIST.  Smallest weight `0.062`.
- FOUR corners: NOT FOUND.  The corner defect stalls at `6.5e-3` on a shared pair
  and at `1.35` on the four faces of a four-set.
- TWO DISJOINT corners: NOT FOUND.  Over four million exact samples and twenty
  thousand descent restarts the best smallest weight is `-0.099`, with the two
  corners exact to `6e-15`.  Every solution needs a negative weight.

At a TIE the picture changes.  ONE corner at a primitive all-heavy `(6,3)` tie is
NOT FOUND: the best smallest weight is `-0.015` against a tie residual of `2.5e-3`.
TWO corners at a tie are worse, at `-0.044` and `0.028`.  The tie hypothesis is
load-bearing, and the three-corner design above confirms it directly: it carries
three dominators on one pair, which
`Gtz.kOne_card_onPlane_outside_le_one` forbids at a tie and permits away from one.

The disjoint pair is closed by proof in section 5, and the measurement above
agrees with the proof at eighty digits.  At the best disjoint pair the two half
energies are `1` to twelve places and the weighted energy is `1` exactly, while the
six readings are `0.019, 0.080, 0.901, 0.999, 0.00035, 0.00023`.  The proof forces
all six to be `1` once every weight is positive, and the measured escape is exactly
the negative weight `-0.0990`.

One fact still blocks a proof of the target: the tree carries NO floor on the
number of dominators of a `(6,3)` tie.] -/
import Gtz.Wave.SelectorAttack
import Gtz.Wave.KOneTransverse
import Gtz.Wave.CornerDeterminantKill
import Gtz.Wave.MixedTripleBalance

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

open Matrix Finset

variable {m : ℕ}

/-! ## 1. A dominating mixed triple reads the blind direction at zero -/

/-- **THE MIXED REFUSAL, IN DOMINATOR VOCABULARY.**  At an all-heavy corner
`{x, y, z}` the live pair `{y, z}` fixes a blind direction.  An outside atom that
reads that direction at a nonzero value cannot complete the pair to a dominator.

The rate is `Gtz.pairAnchor_det_update`: the enlarged gap has determinant
`-(l_y + l_z - 2)·(g_d . w)^2`.  All-heaviness makes the first factor positive, and
a dominating gap has a nonnegative determinant. -/
theorem corner_mixed_not_dominates_of_blindReading_ne_zero (D : WeightedDesign m 3)
    {x y z d : Fin m} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hyd : y ≠ d) (hzd : z ≠ d)
    {lam : ℝ} (hlam : 0 < lam) {u : Fin 3 → ℝ} (hunit : u ⬝ᵥ u = 1)
    (hgap : subsetSum D ({x, y, z} : Finset (Fin m)) - 1 = lam • atomMatrix u)
    (hheavy : AllHeavy D)
    (hread : D.atom d ⬝ᵥ cornerBlindDir D u x ≠ 0) :
    ¬ Dominates D ({y, z, d} : Finset (Fin m)) := by
  intro hdom
  have hne := corner_cross_axis_ne_zero D hxy hxz hyz hlam hunit hgap hheavy
  have hwunit := cornerBlindDir_isUnit D hne
  have hanchor := corner_pairAnchor_of_blind D hxy hxz hyz hgap
    (cornerBlindDir_dot_axis D u x) (cornerBlindDir_dot_atom D u x)
  have hdet := pairAnchor_det_update (D.atom y) (D.atom z) (D.atom d)
    (cornerBlindDir D u x) hanchor hwunit
  have hnn : 0 ≤ (subsetSum D ({y, z, d} : Finset (Fin m)) - 1).det := hdom.det_nonneg
  rw [subsetSum_triple D hyz hyd hzd, hdet] at hnn
  have hA : 2 < leverageOf (D.atom y) + leverageOf (D.atom z) := by
    linarith [hheavy y, hheavy z]
  have hsq : 0 < (D.atom d ⬝ᵥ cornerBlindDir D u x) ^ 2 := by
    rcases (sq_nonneg (D.atom d ⬝ᵥ cornerBlindDir D u x)).lt_or_eq with hlt | heq
    · exact hlt
    · exact absurd (pow_eq_zero_iff (by norm_num)|>.mp heq.symm) hread
  nlinarith [hnn, hA, hsq]

/-- **THE AXIS PLANE LAW.**  A mixed triple of an all-heavy corner dominates only
when its outside atom lies in the plane of the corner axis and the OPPOSITE inside
atom.

The blind direction of the live pair `{y, z}` is the normalised cross product of
the axis with `g_x`, so the plane it cuts is exactly the plane of `u` and `g_x`.
The three inside pairs give three planes, and all three hold the axis. -/
theorem corner_mixed_dominates_bracket_eq_zero (D : WeightedDesign m 3)
    {x y z d : Fin m} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hyd : y ≠ d) (hzd : z ≠ d)
    {lam : ℝ} (hlam : 0 < lam) {u : Fin 3 → ℝ} (hunit : u ⬝ᵥ u = 1)
    (hgap : subsetSum D ({x, y, z} : Finset (Fin m)) - 1 = lam • atomMatrix u)
    (hheavy : AllHeavy D)
    (hdom : Dominates D ({y, z, d} : Finset (Fin m))) :
    D.atom d ⬝ᵥ crossProduct u (D.atom x) = 0 := by
  by_contra hbracket
  refine corner_mixed_not_dominates_of_blindReading_ne_zero D hxy hxz hyz hyd hzd
    hlam hunit hgap hheavy ?_ hdom
  have hne := corner_cross_axis_ne_zero D hxy hxz hyz hlam hunit hgap hheavy
  have hrootPos : 0 < Real.sqrt (crossProduct u (D.atom x) ⬝ᵥ crossProduct u (D.atom x)) :=
    Real.sqrt_pos.mpr (dotProduct_self_pos hne)
  rw [cornerBlindDir, normalizedDirection, dotProduct_smul, smul_eq_mul]
  exact mul_ne_zero (inv_ne_zero (ne_of_gt hrootPos)) hbracket

/-! ## 2. The three axis planes meet in the axis alone -/

/-- **AN OUTSIDE ATOM THAT COMPLETES ALL THREE INSIDE PAIRS IS PARALLEL TO THE
AXIS.**  The three axis planes of a corner hold the axis and one inside atom each.
An atom in all three is orthogonal to nothing but the axis direction.

The proof reads the corner gap at the cross product of the outside atom with the
axis.  That vector is orthogonal to all three inside atoms, and the corner gap
plus the identity is positive definite, so the vector is zero. -/
theorem corner_outside_parallel_axis_of_three_mixed (D : WeightedDesign m 3)
    {x y z d : Fin m} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hxd : x ≠ d) (hyd : y ≠ d) (hzd : z ≠ d)
    {lam : ℝ} (hlam : 0 < lam) {u : Fin 3 → ℝ} (hunit : u ⬝ᵥ u = 1)
    (hgap : subsetSum D ({x, y, z} : Finset (Fin m)) - 1 = lam • atomMatrix u)
    (hheavy : AllHeavy D)
    (hdomX : Dominates D ({y, z, d} : Finset (Fin m)))
    (hdomY : Dominates D ({x, z, d} : Finset (Fin m)))
    (hdomZ : Dominates D ({x, y, d} : Finset (Fin m))) :
    crossProduct (D.atom d) u = 0 := by
  classical
  have hsetY : ({y, x, z} : Finset (Fin m)) = ({x, y, z} : Finset (Fin m)) := by
    ext probe; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hsetZ : ({z, x, y} : Finset (Fin m)) = ({x, y, z} : Finset (Fin m)) := by
    ext probe; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hbx : D.atom d ⬝ᵥ crossProduct u (D.atom x) = 0 :=
    corner_mixed_dominates_bracket_eq_zero D hxy hxz hyz hyd hzd hlam hunit hgap
      hheavy hdomX
  have hby : D.atom d ⬝ᵥ crossProduct u (D.atom y) = 0 :=
    corner_mixed_dominates_bracket_eq_zero D hxy.symm hyz hxz hxd hzd hlam hunit
      (by rw [hsetY]; exact hgap) hheavy hdomY
  have hbz : D.atom d ⬝ᵥ crossProduct u (D.atom z) = 0 :=
    corner_mixed_dominates_bracket_eq_zero D hxz.symm hyz.symm hxy hxd hyd hlam hunit
      (by rw [hsetZ]; exact hgap) hheavy hdomZ
  set probe : Fin 3 → ℝ := crossProduct (D.atom d) u with hprobe
  have hblind : ∀ c : Fin m, D.atom d ⬝ᵥ crossProduct u (D.atom c) = 0 →
      D.atom c ⬝ᵥ probe = 0 := by
    intro c hc
    rw [hprobe, cross_dot_erased_eq_bracket, tripleBracket_cyclic]
    rw [cross_dot_erased_eq_bracket] at hc
    exact hc
  have hvx := hblind x hbx
  have hvy := hblind y hby
  have hvz := hblind z hbz
  have hatoms : probe ⬝ᵥ (subsetSum D ({x, y, z} : Finset (Fin m)) *ᵥ probe)
      = (D.atom x ⬝ᵥ probe) ^ 2 + (D.atom y ⬝ᵥ probe) ^ 2 + (D.atom z ⬝ᵥ probe) ^ 2 := by
    rw [subsetSum_triple D hxy hxz hyz, Matrix.add_mulVec, Matrix.add_mulVec,
      atomMatrix, atomMatrix, atomMatrix, vecMulVec_mulVec_eq, vecMulVec_mulVec_eq,
      vecMulVec_mulVec_eq, dotProduct_add, dotProduct_add, dotProduct_smul,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      dotProduct_comm probe (D.atom x), dotProduct_comm probe (D.atom y),
      dotProduct_comm probe (D.atom z)]
    ring
  have hform : probe ⬝ᵥ (subsetSum D ({x, y, z} : Finset (Fin m)) *ᵥ probe)
      = probe ⬝ᵥ probe + lam * (u ⬝ᵥ probe) ^ 2 := by
    rw [eq_add_of_sub_eq hgap, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      atomMatrix, vecMulVec_mulVec_eq, dotProduct_add, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, dotProduct_comm probe u]
    ring
  rw [hatoms, hvx, hvy, hvz] at hform
  by_contra hvne
  have hpos := dotProduct_self_pos hvne
  nlinarith [hpos, sq_nonneg (u ⬝ᵥ probe), hlam, hform]

/-! ## 3. The refusals of a corner, in dominator vocabulary -/

/-- **EACH INSIDE PAIR OF A CORNER REFUSES TWO OUTSIDE ATOMS.**  This is
`Gtz.corner_inherits_two_strict_refusals` with the determinant replaced by the
domination it forbids.

REAL.  The ingredient is `Gtz.hasNoCommonQuadric_of_isPrimitiveDesign_of_isTie`,
which fails at every complex six-point rank-three configuration. -/
theorem corner_two_outside_not_dominates (D : WeightedDesign 6 3)
    (hprimitive : IsPrimitiveDesign D) (htie : IsTie D) (hheavy : AllHeavy D)
    {x y z : Fin 6} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hdominates : Dominates D ({x, y, z} : Finset (Fin 6)))
    {lam : ℝ} (hlam : 0 < lam) {u : Fin 3 → ℝ} (hunit : u ⬝ᵥ u = 1)
    (hgap : subsetSum D ({x, y, z} : Finset (Fin 6)) - 1 = lam • atomMatrix u) :
    ∃ d ∈ (({x, y, z} : Finset (Fin 6))ᶜ), ∃ e ∈ (({x, y, z} : Finset (Fin 6))ᶜ),
      d ≠ e ∧ ¬ Dominates D ({y, z, d} : Finset (Fin 6))
        ∧ ¬ Dominates D ({y, z, e} : Finset (Fin 6)) := by
  obtain ⟨d, hd, e, he, hde, hdetD, hdetE⟩ :=
    corner_inherits_two_strict_refusals D hprimitive htie hheavy hxy hxz hyz
      hdominates hlam hunit hgap
  exact ⟨d, hd, e, he, hde,
    fun hdom => absurd hdom.det_nonneg (not_le.mpr hdetD),
    fun hdom => absurd hdom.det_nonneg (not_le.mpr hdetE)⟩

/-- **SIX OF THE NINE MIXED TRIPLES OF A CORNER ARE NOT DOMINATORS.**  Each of the
three inside pairs refuses two of the three outside atoms, and the three pairs are
distinct.

A corner therefore prices six of the twenty triples of the design.  It does not
price the corner itself, three mixed triples, the nine triples that hold one inside
atom, or the complement. -/
theorem corner_six_mixed_not_dominates (D : WeightedDesign 6 3)
    (hprimitive : IsPrimitiveDesign D) (htie : IsTie D) (hheavy : AllHeavy D)
    {x y z : Fin 6} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hdominates : Dominates D ({x, y, z} : Finset (Fin 6)))
    {lam : ℝ} (hlam : 0 < lam) {u : Fin 3 → ℝ} (hunit : u ⬝ᵥ u = 1)
    (hgap : subsetSum D ({x, y, z} : Finset (Fin 6)) - 1 = lam • atomMatrix u) :
    (∃ d ∈ (({x, y, z} : Finset (Fin 6))ᶜ), ∃ e ∈ (({x, y, z} : Finset (Fin 6))ᶜ),
        d ≠ e ∧ ¬ Dominates D ({y, z, d} : Finset (Fin 6))
          ∧ ¬ Dominates D ({y, z, e} : Finset (Fin 6)))
      ∧ (∃ d ∈ (({x, y, z} : Finset (Fin 6))ᶜ), ∃ e ∈ (({x, y, z} : Finset (Fin 6))ᶜ),
        d ≠ e ∧ ¬ Dominates D ({x, z, d} : Finset (Fin 6))
          ∧ ¬ Dominates D ({x, z, e} : Finset (Fin 6)))
      ∧ (∃ d ∈ (({x, y, z} : Finset (Fin 6))ᶜ), ∃ e ∈ (({x, y, z} : Finset (Fin 6))ᶜ),
        d ≠ e ∧ ¬ Dominates D ({x, y, d} : Finset (Fin 6))
          ∧ ¬ Dominates D ({x, y, e} : Finset (Fin 6))) := by
  obtain ⟨hone, htwo, hthree⟩ :=
    corner_inherits_refusals_all_pairs D hprimitive htie hheavy hxy hxz hyz
      hdominates hlam hunit hgap
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨d, hd, e, he, hde, hdetD, hdetE⟩ := hone
    exact ⟨d, hd, e, he, hde, fun h => absurd h.det_nonneg (not_le.mpr hdetD),
      fun h => absurd h.det_nonneg (not_le.mpr hdetE)⟩
  · obtain ⟨d, hd, e, he, hde, hdetD, hdetE⟩ := htwo
    exact ⟨d, hd, e, he, hde, fun h => absurd h.det_nonneg (not_le.mpr hdetD),
      fun h => absurd h.det_nonneg (not_le.mpr hdetE)⟩
  · obtain ⟨d, hd, e, he, hde, hdetD, hdetE⟩ := hthree
    exact ⟨d, hd, e, he, hde, fun h => absurd h.det_nonneg (not_le.mpr hdetD),
      fun h => absurd h.det_nonneg (not_le.mpr hdetE)⟩

/-! ## 4. The corner-only configuration -/

/-- **THE CORNER-ONLY CONFIGURATION.**  EVERY dominating triple of the design
carries the corner normal form.  This is the half of the negated selector that this
module attacks. -/
def AllDominatorsAreCorners (D : WeightedDesign m 3) : Prop :=
  ∀ C : Finset (Fin m), C.card = 3 → Dominates D C →
    ∃ (lam : ℝ) (u : Fin 3 → ℝ), 0 < lam ∧ u ⬝ᵥ u = 1
      ∧ subsetSum D C - 1 = lam • atomMatrix u

/-- **THE TARGET.**  No primitive all-heavy `(6,3)` tie has all its dominators
corners. -/
def CornerOnlyExcludedSixThree : Prop :=
  ∀ D : WeightedDesign 6 3, IsTie D → IsPrimitiveDesign D → AllHeavy D →
    ¬ AllDominatorsAreCorners D

/-- **ONE NON-CORNER DOMINATOR GIVES THE TARGET AT ONE DESIGN.**  A dominating
triple with a nonzero inside pair minor is not a corner. -/
theorem not_allDominatorsAreCorners_of_pairGapMinor_ne_zero (D : WeightedDesign m 3)
    {x y z : Fin m} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hdom : Dominates D ({x, y, z} : Finset (Fin m)))
    (hminor : pairGapMinor (D.atom x) (D.atom y) ≠ 0) :
    ¬ AllDominatorsAreCorners D := by
  intro hall
  have hcard : ({x, y, z} : Finset (Fin m)).card = 3 :=
    Finset.card_eq_three.mpr ⟨x, y, z, hxy, hxz, hyz, rfl⟩
  obtain ⟨lam, u, hlam, hunit, hgap⟩ := hall _ hcard hdom
  exact hminor (pairGapMinor_eq_zero_of_rankOneGap D _ hcard hlam.le hunit hgap
    (by simp) (by simp) hxy)

/-- **THE CORNER ENTRY GIVES THE TARGET.**  A tie has a dominator, and under the
corner-only configuration that dominator is a corner.  So the target is strictly
weaker than `Gtz.CornerStratumClosedSixThree`.

The converse fails.  A tie whose ONLY dominator is one corner satisfies the
corner-only configuration, and no landed statement excludes such a tie.  Section 2
of the module header records why. -/
theorem cornerOnlyExcludedSixThree_of_cornerStratumClosed
    (hcorner : CornerStratumClosedSixThree) : CornerOnlyExcludedSixThree := by
  intro D htie hprimitive hheavy hall
  obtain ⟨C, hcard, hdom⟩ := htie.1
  obtain ⟨lam, u, hlam, hunit, hgap⟩ := hall C hcard hdom
  exact (isPrimitiveDesign_iff_not_hasParallelPair D).mp hprimitive
    (hcorner D htie hprimitive hheavy ⟨C, lam, u, hcard, hdom, hunit, hlam, hgap⟩)

/-- **THE COMPLEMENT BRANCH OF THE CORNER-ONLY CONFIGURATION.**  At a corner-only
primitive `(6,3)` tie the complement of a corner splits in two ways.  Either its gap
determinant is strictly negative, or it is a SECOND corner, disjoint from the first.

The second branch is the one the measurement in the module header could not
realise.  Over four million exact samples and twenty thousand descent restarts a
disjoint corner pair always needs a negative weight. -/
theorem cornerOnly_compl_det_neg_or_disjoint_corner (D : WeightedDesign 6 3)
    (hprimitive : IsPrimitiveDesign D) (htie : IsTie D)
    (hall : AllDominatorsAreCorners D)
    (C : Finset (Fin 6)) (hcard : C.card = 3) {lam : ℝ} {u : Fin 3 → ℝ}
    (hgap : subsetSum D C - 1 = lam • atomMatrix u) :
    (subsetSum D Cᶜ - 1).det < 0
      ∨ ∃ (mu : ℝ) (p : Fin 3 → ℝ), 0 < mu ∧ p ⬝ᵥ p = 1
          ∧ subsetSum D Cᶜ - 1 = mu • atomMatrix p := by
  classical
  rcases corner_det_compl_neg_or_dominates_compl D hprimitive htie C hcard hgap with
    hneg | ⟨hdom, _⟩
  · exact Or.inl hneg
  · refine Or.inr (hall Cᶜ ?_ hdom)
    rw [Finset.card_compl, hcard]
    rfl

/-! ## 5. No complementary pair of corners -/

/-- **A NONZERO PROBE ORTHOGONAL TO TWO VECTORS AT RANK THREE.**  The plane
orthogonal to a unit vector meets the plane orthogonal to any second vector in a
line.  The cross product supplies the line, and the degenerate case sends the second
vector into the span of the first. -/
theorem exists_nonzero_orthogonal_pair_rankThree {first second : Fin 3 → ℝ}
    (hfirst : first ⬝ᵥ first = 1) :
    ∃ probe : Fin 3 → ℝ, probe ≠ 0 ∧ probe ⬝ᵥ first = 0 ∧ probe ⬝ᵥ second = 0 := by
  by_cases hcross : crossProduct first second = 0
  · obtain ⟨probe, hne, hortho⟩ := exists_nonzero_orthogonal_rankThree first
    refine ⟨probe, hne, hortho, ?_⟩
    have hlag : crossProduct first second ⬝ᵥ crossProduct first second
        = (first ⬝ᵥ first) * (second ⬝ᵥ second) - (first ⬝ᵥ second) ^ 2 :=
      cross_dotProduct_self first second
    rw [hcross, zero_dotProduct, hfirst, one_mul] at hlag
    have hsplit : (second - (first ⬝ᵥ second) • first) ⬝ᵥ
        (second - (first ⬝ᵥ second) • first) = 0 := by
      simp only [dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct,
        smul_eq_mul]
      rw [hfirst, dotProduct_comm second first]
      nlinarith [hlag]
    have hspan : second = (first ⬝ᵥ second) • first :=
      sub_eq_zero.mp (dotProduct_self_eq_zero.mp hsplit)
    rw [hspan, dotProduct_smul, smul_eq_mul, hortho, mul_zero]
  · refine ⟨crossProduct first second, hcross, ?_, ?_⟩
    · rw [dotProduct_comm]; exact cross_dot_left first second
    · rw [dotProduct_comm]; exact cross_dot_right first second

/-- **THE SPLIT ENERGY LAW.**  No probe reads the FULL energy of a design on both
halves of a complementary pair when one half holds two labels or more.

Each half caps every one of its own readings at the energy, because the readings of
a half are nonnegative and add to it.  Parseval then puts the weighted mean of the
readings at the energy as well, and every weight is positive, so every reading
equals the energy.  A half of two labels or more then reads at least twice the
energy it is allowed. -/
theorem not_split_unit_energy {k : ℕ} (D : WeightedDesign m k) (C : Finset (Fin m))
    {probe : Fin k → ℝ} (hne : probe ≠ 0) (hcard : 2 ≤ C.card)
    (hC : ∑ c ∈ C, (D.atom c ⬝ᵥ probe) ^ 2 = probe ⬝ᵥ probe)
    (hCc : ∑ c ∈ Cᶜ, (D.atom c ⬝ᵥ probe) ^ 2 = probe ⬝ᵥ probe) :
    False := by
  classical
  have hpos : 0 < probe ⬝ᵥ probe := dotProduct_self_pos hne
  have hcap : ∀ c : Fin m, (D.atom c ⬝ᵥ probe) ^ 2 ≤ probe ⬝ᵥ probe := by
    intro c
    by_cases hmem : c ∈ C
    · rw [← hC]
      exact Finset.single_le_sum (f := fun d => (D.atom d ⬝ᵥ probe) ^ 2)
        (fun d _ => sq_nonneg _) hmem
    · rw [← hCc]
      exact Finset.single_le_sum (f := fun d => (D.atom d ⬝ᵥ probe) ^ 2)
        (fun d _ => sq_nonneg _) (Finset.mem_compl.mpr hmem)
  have hzero : ∑ c, D.weight c * ((probe ⬝ᵥ probe) - (D.atom c ⬝ᵥ probe) ^ 2) = 0 := by
    have hsplit : ∑ c, D.weight c * ((probe ⬝ᵥ probe) - (D.atom c ⬝ᵥ probe) ^ 2)
        = (∑ c, D.weight c) * (probe ⬝ᵥ probe)
          - ∑ c, D.weight c * (D.atom c ⬝ᵥ probe) ^ 2 := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun c _ => by ring
    rw [hsplit, D.weight_sum_one, one_mul, parseval_weighted_sum_sq, sub_self]
  have hall : ∀ c : Fin m, (D.atom c ⬝ᵥ probe) ^ 2 = probe ⬝ᵥ probe := by
    intro c
    have hnn : ∀ d ∈ (Finset.univ : Finset (Fin m)),
        0 ≤ D.weight d * ((probe ⬝ᵥ probe) - (D.atom d ⬝ᵥ probe) ^ 2) :=
      fun d _ => mul_nonneg (D.weight_pos d).le (by linarith [hcap d])
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hzero c (Finset.mem_univ c)
    rcases mul_eq_zero.mp hterm with hw | hfactor
    · exact absurd hw (ne_of_gt (D.weight_pos c))
    · linarith [hfactor]
  have hsumC : ∑ c ∈ C, (D.atom c ⬝ᵥ probe) ^ 2 = (C.card : ℝ) * (probe ⬝ᵥ probe) := by
    rw [Finset.sum_congr rfl (fun c _ => hall c), Finset.sum_const, nsmul_eq_mul]
  rw [hsumC] at hC
  have hcardReal : (2 : ℝ) ≤ (C.card : ℝ) := by exact_mod_cast hcard
  nlinarith [hC, hpos, hcardReal]

/-- **NO COMPLEMENTARY PAIR OF RANK-ONE GAPS.**  A selection of two labels or more
whose gap is a multiple of one rank-one atom cannot have a complement whose gap is
also a multiple of one rank-one atom.

The two gap kernels are planes of the three-space, so they meet in a line.  A probe
on that line reads the full energy at every atom, and the selection then reads its
own cardinality times the energy against the one it is allowed.

The statement needs NO tie, NO primitivity, NO heaviness, and no sign on either
scale.  It kills the disjoint branch of `Gtz.AllDominatorsAreCorners` outright. -/
theorem not_rankOneGap_compl_of_rankOneGap (D : WeightedDesign m 3)
    (C : Finset (Fin m)) (hcard : 2 ≤ C.card)
    {lam : ℝ} {u : Fin 3 → ℝ} (hunit : u ⬝ᵥ u = 1)
    (hgap : subsetSum D C - 1 = lam • atomMatrix u)
    {mu : ℝ} {p : Fin 3 → ℝ}
    (hgapCompl : subsetSum D Cᶜ - 1 = mu • atomMatrix p) :
    False := by
  classical
  obtain ⟨probe, hne, hpu, hpp⟩ :=
    exists_nonzero_orthogonal_pair_rankThree (second := p) hunit
  have hquad : ∀ (E : Finset (Fin m)) (scale : ℝ) (axis : Fin 3 → ℝ),
      subsetSum D E - 1 = scale • atomMatrix axis → axis ⬝ᵥ probe = 0 →
      ∑ c ∈ E, (D.atom c ⬝ᵥ probe) ^ 2 = probe ⬝ᵥ probe := by
    intro E scale axis hform haxis
    have hbil : ∑ c ∈ E, (D.atom c ⬝ᵥ probe) ^ 2
        = probe ⬝ᵥ (subsetSum D E *ᵥ probe) := by
      rw [subsetSum_bilinearForm_eq_sum_mul]
      exact Finset.sum_congr rfl fun c _ => pow_two _
    have hread : probe ⬝ᵥ (subsetSum D E *ᵥ probe)
        = probe ⬝ᵥ probe + scale * (axis ⬝ᵥ probe) ^ 2 := by
      rw [eq_add_of_sub_eq hform, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
        atomMatrix, vecMulVec_mulVec_eq, dotProduct_add, dotProduct_smul, dotProduct_smul,
        smul_eq_mul, smul_eq_mul, dotProduct_comm probe axis]
      ring
    rw [hbil, hread, haxis]
    ring
  refine not_split_unit_energy D C hne hcard ?_ ?_
  · exact hquad C lam u hgap (by rw [dotProduct_comm]; exact hpu)
  · exact hquad Cᶜ mu p hgapCompl (by rw [dotProduct_comm]; exact hpp)

/-- **THE COMPLEMENT OF A CORNER IS REFUSED.**  At a corner-only primitive `(6,3)`
tie the complement of a corner has a strictly negative gap determinant, so it is not
a dominator.

The dichotomy of `Gtz.corner_det_compl_neg_or_dominates_compl` offers a second,
disjoint corner as the alternative, and
`Gtz.not_rankOneGap_compl_of_rankOneGap` refuses it. -/
theorem cornerOnly_compl_det_neg (D : WeightedDesign 6 3)
    (hprimitive : IsPrimitiveDesign D) (htie : IsTie D)
    (hall : AllDominatorsAreCorners D)
    (C : Finset (Fin 6)) (hcard : C.card = 3) {lam : ℝ} {u : Fin 3 → ℝ}
    (hunit : u ⬝ᵥ u = 1)
    (hgap : subsetSum D C - 1 = lam • atomMatrix u) :
    (subsetSum D Cᶜ - 1).det < 0 := by
  rcases cornerOnly_compl_det_neg_or_disjoint_corner D hprimitive htie hall C hcard hgap with
    hneg | ⟨mu, p, _, _, hgapCompl⟩
  · exact hneg
  · exact (not_rankOneGap_compl_of_rankOneGap D C (by omega) hunit hgap hgapCompl).elim

/-- **NO TWO DOMINATORS OF A CORNER-ONLY DESIGN ARE DISJOINT.**  Two disjoint
triples of `Fin 6` are complementary.  Under the corner-only configuration each of
the two carries a rank-one gap, and
`Gtz.not_rankOneGap_compl_of_rankOneGap` refuses that pair.

So the dominators of a corner-only `(6,3)` design form an intersecting family.  Ten
of the twenty triples of `Fin 6` are the partners of the other ten, and at most one
member of each such pair is a dominator. -/
theorem cornerOnly_dominators_not_disjoint (D : WeightedDesign 6 3)
    (hall : AllDominatorsAreCorners D)
    (C E : Finset (Fin 6)) (hC : C.card = 3) (hE : E.card = 3)
    (hdomC : Dominates D C) (hdomE : Dominates D E) (hdisjoint : Disjoint C E) :
    False := by
  classical
  have hcardCompl : Cᶜ.card = 3 := by rw [Finset.card_compl, hC]; rfl
  have hsubset : E ⊆ Cᶜ := fun label hlabel =>
    Finset.mem_compl.mpr fun hin => Finset.disjoint_left.mp hdisjoint hin hlabel
  have hEq : E = Cᶜ := Finset.eq_of_subset_of_card_le hsubset (by rw [hE, hcardCompl])
  obtain ⟨lam, u, _, hunit, hgap⟩ := hall C hC hdomC
  obtain ⟨mu, p, _, _, hgapCompl⟩ := hall E hE hdomE
  rw [hEq] at hgapCompl
  exact not_rankOneGap_compl_of_rankOneGap D C (by omega) hunit hgap hgapCompl

end Gtz
