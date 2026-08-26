/-
Copyright (c) 2026 Grigory Evko. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
# The corner stratum inherits the `K1` straddle

`Gtz.GenericDominatorSelectorSixThree` asks for ONE generic dominating triple at
every primitive all-heavy `(6,3)` tie.  `Gtz.hasGenericDominator_of_not_kOne_of_not_corner`
reduces it to the emptiness of the two degenerate strata, and the anchored stratum
has a real-only instrument for that purpose.  The corner stratum has none.

`Gtz/Wave/CornerParityLedger.lean` states the deficit plainly: every law the corner
lane owns is field-blind.  `Gtz/Wave/KOneStraddle.lean` owns the one real-only
instrument of the anchored lane, the STRADDLE, and it is spent on the anchored
stratum alone.  This module carries the straddle across.

## 1. Why the two strata are the same local object

A `K1` dominator has ONE vanishing inside pair minor.  A corner has THREE
(`Gtz.pairGapMinor_eq_zero_of_rankOneGap`).  Each vanishing pair minor is the same
statement: the pair fixes a unit direction (`Gtz.pairAnchor_wedge_eq`), and the
third inside atom is blind to it.  So a corner is not one anchored pair but THREE,
and every theorem of the anchor tower applies to each of them.

The anchor tower asks for four inputs: a unit direction `w`, the anchor equation
`(g_y g_y' + g_z g_z') w = w`, the blindness `g_x . w = 0`, and the strict wedge
floor `2 < l_y + l_z`.  A corner supplies all four, once the direction is built.

## 2. Building the direction

The corner gap `S_C - 1 = lam u u'` annihilates the whole plane `u^perp`, so the
direction must be orthogonal to the axis `u` and to the inside atom `g_x`.  The
cross product `u x g_x` is the candidate, and it is nonzero exactly when the atom
is not parallel to the axis.

`Gtz.corner_inside_planeLeverage_pos_triple` is that non-parallelism, and it is a
consequence of all-heaviness alone.  The three inside plane leverages total two
(the trace law minus the axis law) and each is strictly below one
(`Gtz.corner_inside_planeLeverage_lt_one`), so none of them is zero.  The two
landed laws were never subtracted from each other before.

## 3. What the corner gains

`Gtz.corner_inherits_two_strict_refusals` — EACH of the three inside pairs of a
corner strictly refuses TWO of the three outside atoms.  So at least six of the
nine triples that hold two inside atoms and one outside atom carry a strictly
negative gap determinant, and they are robustly refused: no tie hypothesis prices
them, and a small perturbation does not revive them.

`Gtz.corner_inherits_onPlane_cap` — for each inside pair, at most ONE outside atom
lies on the union of that pair's live plane and null plane.

Both are REAL.  Their proof runs through `Gtz.kOne_straddle`, whose ingredient is
`Gtz.hasNoCommonQuadric_of_isPrimitiveDesign_of_isTie`: a primitive `(6,3)` tie
lies on no conic, and the line-pair form of the two blind directions is a conic
that the three inside atoms already satisfy.  Over the complex numbers the same
six atoms always share a quadric (`Gtz.not_complexHasNoCommonQuadric_sixThree`),
so neither statement complexifies.

## 4. What this does NOT do

It does not close the corner stratum, and it does not prove the selector.  A
corner dominator survives all six refusals, because the refused triples are the
mixed ones and the corner triple itself is not among them.  The value is the
inlet: the corner lane now has a real-only law, and it prices nine of the twenty
triples instead of none.

## 5. The measured position of the target

[MEASURED 2026-08-26, `scratchpad/selector/sel2.c`, C with OpenMP, 96 threads,
1536 Adam restarts of 12000 steps each in the whitened chart
`g_c = L^{-1} v_c`, `L L' = sum_c t_c v_c v_c'`.

The search minimises, over primitive all-heavy `(6,3)` designs, the best generic
margin `max over dominators C of (min inside pair minor of C)`, with the tie
imposed as a penalty.  Against a floor `wf` on the smallest weight the residual is
`0.014` at `wf = 0`, `0.12` at `wf = 0.01`, and `0.47` at `wf = 0.05`.  The margin
is PROPORTIONAL TO THE SMALLEST WEIGHT and its infimum over the open simplex is
zero.  So the selector holds at every strictly positive weight vector and no
certificate with an absolute constant can prove it — the same wall
`Gtz.cornerFloor_obstruction` sets for the corner lane.

The optimiser's escape route is the complex witness's own mechanism: it drives one
atom to a SPIKE of leverage above one thousand at a weight near zero, and produces
exactly THREE dominating triples that all contain that spike, with the vanishing
pair minor always on the two non-spike atoms.  That is the configuration of
`Gtz.complexHingeSixDesign`, attempted over the reals.

The CORNER-ONLY sub-case is far safer.  Minimising instead the largest inside pair
minor over the dominators, which drives every dominator towards a corner, stalls at
`6.11` against `0.028` for the anchored flavour, and the best design found carries
dominators whose inside pair minors are near three — the split-tetrahedron value.
A real `(6,3)` design all of whose dominators are corners is far from existing.] -/
import Gtz.Wave.KOneStraddle
import Gtz.Wave.CornerBadTriangleMerge
import Gtz.Design.SphereExistence
import Gtz.Design.TightAntecedentMining

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

open Matrix Finset

variable {m : ℕ}

/-! ## 1. No inside atom of an all-heavy corner is parallel to the axis -/

/-- **THE THREE INSIDE PLANE LEVERAGES TOTAL TWO.**  The trace law puts the inside
leverages at `3 + lam` and the axis law puts the inside squared axis readings at
`1 + lam`.  The difference is free of the gap scale. -/
theorem corner_sum_planeLeverage (D : WeightedDesign m 3) {x y z : Fin m}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) {lam : ℝ} {u : Fin 3 → ℝ}
    (hunit : u ⬝ᵥ u = 1)
    (hgap : subsetSum D ({x, y, z} : Finset (Fin m)) - 1 = lam • atomMatrix u) :
    (leverageOf (D.atom x) - (D.atom x ⬝ᵥ u) ^ 2)
      + (leverageOf (D.atom y) - (D.atom y ⬝ᵥ u) ^ 2)
      + (leverageOf (D.atom z) - (D.atom z ⬝ᵥ u) ^ 2) = 2 := by
  have hcard : ({x, y, z} : Finset (Fin m)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]),
      Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton]
  have hlev := corner_sum_leverage D _ hcard hunit hgap
  have haxis := corner_axisProbe_total D hunit hgap
  rw [sum_over_triple (fun c => leverageOf (D.atom c)) hxy hxz hyz] at hlev
  rw [sum_over_triple (fun c => (D.atom c ⬝ᵥ u) ^ 2) hxy hxz hyz] at haxis
  linarith

/-- **NO INSIDE ATOM OF AN ALL-HEAVY CORNER IS PARALLEL TO THE AXIS.**  The three
inside plane leverages total two and each is strictly below one, so none of them
can be zero.

This subtracts two landed laws that were never combined.  All-heaviness enters
once, through `Gtz.corner_inside_planeLeverage_lt_one` at the two OTHER inside
atoms. -/
theorem corner_inside_planeLeverage_pos_triple (D : WeightedDesign m 3) {x y z : Fin m}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) {lam : ℝ} (hlam : 0 < lam)
    {u : Fin 3 → ℝ} (hunit : u ⬝ᵥ u = 1)
    (hgap : subsetSum D ({x, y, z} : Finset (Fin m)) - 1 = lam • atomMatrix u)
    (hheavy : AllHeavy D) :
    0 < leverageOf (D.atom x) - (D.atom x ⬝ᵥ u) ^ 2 := by
  have hcard : ({x, y, z} : Finset (Fin m)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]),
      Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton]
  have hmemY : y ∈ ({x, y, z} : Finset (Fin m)) := by simp
  have hmemZ : z ∈ ({x, y, z} : Finset (Fin m)) := by simp
  have hy := corner_inside_planeLeverage_lt_one D _ hcard hlam hunit hgap hmemY (hheavy y)
  have hz := corner_inside_planeLeverage_lt_one D _ hcard hlam hunit hgap hmemZ (hheavy z)
  have hsum := corner_sum_planeLeverage D hxy hxz hyz hunit hgap
  linarith

/-- **THE AXIS AND AN INSIDE ATOM SPAN A PLANE.**  The cross product of the corner
axis with an inside atom is nonzero, because the strict Cauchy-Schwarz gap is the
inside plane leverage. -/
theorem corner_cross_axis_ne_zero (D : WeightedDesign m 3) {x y z : Fin m}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) {lam : ℝ} (hlam : 0 < lam)
    {u : Fin 3 → ℝ} (hunit : u ⬝ᵥ u = 1)
    (hgap : subsetSum D ({x, y, z} : Finset (Fin m)) - 1 = lam • atomMatrix u)
    (hheavy : AllHeavy D) :
    crossProduct u (D.atom x) ≠ 0 := by
  have hpos := corner_inside_planeLeverage_pos_triple D hxy hxz hyz hlam hunit hgap hheavy
  refine (crossProduct_ne_zero_iff_sq_lt_mul u (D.atom x)).mpr ?_
  rw [hunit, one_mul, ← leverageOf_eq_dotProduct, dotProduct_comm u (D.atom x)]
  linarith

/-! ## 2. The blind direction of a corner, and the anchor it hands the live pair -/

/-- **THE BLIND DIRECTION OF A CORNER AT ONE INSIDE ATOM.**  The unit vector
orthogonal to both the corner axis and that atom. -/
noncomputable def cornerBlindDir (D : WeightedDesign m 3) (u : Fin 3 → ℝ) (x : Fin m) :
    Fin 3 → ℝ :=
  normalizedDirection (crossProduct u (D.atom x))

/-- The blind direction is a unit vector. -/
theorem cornerBlindDir_isUnit (D : WeightedDesign m 3) {u : Fin 3 → ℝ} {x : Fin m}
    (hne : crossProduct u (D.atom x) ≠ 0) :
    cornerBlindDir D u x ⬝ᵥ cornerBlindDir D u x = 1 :=
  normalizedDirection_isUnit _ hne

/-- The blind direction is orthogonal to the corner axis. -/
theorem cornerBlindDir_dot_axis (D : WeightedDesign m 3) (u : Fin 3 → ℝ) (x : Fin m) :
    cornerBlindDir D u x ⬝ᵥ u = 0 := by
  rw [cornerBlindDir, normalizedDirection, smul_dotProduct, smul_eq_mul,
    dotProduct_comm (crossProduct u (D.atom x)) u, cross_dot_left, mul_zero]

/-- The inside atom is blind to its own blind direction. -/
theorem cornerBlindDir_dot_atom (D : WeightedDesign m 3) (u : Fin 3 → ℝ) (x : Fin m) :
    D.atom x ⬝ᵥ cornerBlindDir D u x = 0 := by
  rw [cornerBlindDir, normalizedDirection, dotProduct_smul, smul_eq_mul,
    cross_dot_right, mul_zero]

/-- **THE CORNER ANCHORS ITS LIVE PAIR.**  A direction orthogonal to the corner
axis is killed by the whole corner gap.  If the third inside atom is also blind to
it, the remaining PAIR fixes it on its own.

This is the corner mirror of `Gtz.kOne_pairAnchor`, and it needs no tie, no
primitivity and no heaviness. -/
theorem corner_pairAnchor_of_blind (D : WeightedDesign m 3) {x y z : Fin m}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) {lam : ℝ} {u w : Fin 3 → ℝ}
    (hgap : subsetSum D ({x, y, z} : Finset (Fin m)) - 1 = lam • atomMatrix u)
    (hwu : w ⬝ᵥ u = 0) (hax : D.atom x ⬝ᵥ w = 0) :
    (atomMatrix (D.atom y) + atomMatrix (D.atom z)) *ᵥ w = w := by
  have hkill : (subsetSum D ({x, y, z} : Finset (Fin m)) - 1) *ᵥ w = 0 := by
    rw [hgap, Matrix.smul_mulVec, atomMatrix, vecMulVec_mulVec_eq,
      dotProduct_comm u w, hwu, zero_smul, smul_zero]
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero,
    subsetSum_triple D hxy hxz hyz, Matrix.add_mulVec, Matrix.add_mulVec,
    atomMatrix, vecMulVec_mulVec_eq] at hkill
  rw [hax] at hkill
  rw [Matrix.add_mulVec]
  simpa using hkill

/-- **THE CORNER GAP KILLS THE BLIND DIRECTION.**  The quadratic form of the corner
gap vanishes at any direction orthogonal to the axis. -/
theorem corner_gapForm_blind (D : WeightedDesign m 3) {x y z : Fin m} {lam : ℝ}
    {u w : Fin 3 → ℝ}
    (hgap : subsetSum D ({x, y, z} : Finset (Fin m)) - 1 = lam • atomMatrix u)
    (hwu : w ⬝ᵥ u = 0) :
    w ⬝ᵥ ((subsetSum D ({x, y, z} : Finset (Fin m)) - 1) *ᵥ w) = 0 := by
  rw [hgap, Matrix.smul_mulVec, atomMatrix, vecMulVec_mulVec_eq,
    dotProduct_comm u w, hwu, zero_smul, smul_zero, dotProduct_zero]

/-- **THE CORNER PACKAGE IN ANCHOR VOCABULARY.**  From an all-heavy corner at
`{x, y, z}` the pair `{y, z}` carries the four inputs of the whole anchor tower:
a unit direction, the anchor equation, the blindness of `x`, and the strict wedge
floor.

The wedge floor `2 < l_y + l_z` is all-heaviness read at the two live atoms, and
needs no corank argument. -/
theorem corner_anchorPackage (D : WeightedDesign m 3) {x y z : Fin m}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) {lam : ℝ} (hlam : 0 < lam)
    {u : Fin 3 → ℝ} (hunit : u ⬝ᵥ u = 1)
    (hgap : subsetSum D ({x, y, z} : Finset (Fin m)) - 1 = lam • atomMatrix u)
    (hheavy : AllHeavy D) :
    ∃ w : Fin 3 → ℝ, w ⬝ᵥ w = 1 ∧ D.atom x ⬝ᵥ w = 0
      ∧ (atomMatrix (D.atom y) + atomMatrix (D.atom z)) *ᵥ w = w
      ∧ w ⬝ᵥ ((subsetSum D ({x, y, z} : Finset (Fin m)) - 1) *ᵥ w) = 0
      ∧ 2 < leverageOf (D.atom y) + leverageOf (D.atom z) := by
  have hne := corner_cross_axis_ne_zero D hxy hxz hyz hlam hunit hgap hheavy
  refine ⟨cornerBlindDir D u x, cornerBlindDir_isUnit D hne,
    cornerBlindDir_dot_atom D u x, ?_, ?_, by linarith [hheavy y, hheavy z]⟩
  · exact corner_pairAnchor_of_blind D hxy hxz hyz hgap
      (cornerBlindDir_dot_axis D u x) (cornerBlindDir_dot_atom D u x)
  · exact corner_gapForm_blind D hgap (cornerBlindDir_dot_axis D u x)

/-! ## 3. The corner inherits the two real laws of the straddle -/

/-- **THE CORNER INHERITS THE TWO STRICT REFUSALS.**  Each inside pair of a corner
of a primitive `(6,3)` tie strictly refuses TWO of the three outside atoms: the
triple of the pair with either of them has strictly negative gap determinant.

The rate is `det(S_{yzd} - 1) = -(l_y + l_z - 2)(g_d . w)^2`
(`Gtz.pairAnchor_det_update`) and the straddle supplies two outside atoms that read
`w` at a nonzero value.

REAL.  `Gtz.kOne_straddle` consumes
`Gtz.hasNoCommonQuadric_of_isPrimitiveDesign_of_isTie`, which fails at every
complex six-point rank-three configuration
(`Gtz.not_complexHasNoCommonQuadric_sixThree`). -/
theorem corner_inherits_two_strict_refusals (D : WeightedDesign 6 3)
    (hprimitive : IsPrimitiveDesign D) (htie : IsTie D) (hheavy : AllHeavy D)
    {x y z : Fin 6} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hdominates : Dominates D ({x, y, z} : Finset (Fin 6)))
    {lam : ℝ} (hlam : 0 < lam) {u : Fin 3 → ℝ} (hunit : u ⬝ᵥ u = 1)
    (hgap : subsetSum D ({x, y, z} : Finset (Fin 6)) - 1 = lam • atomMatrix u) :
    ∃ d ∈ (({x, y, z} : Finset (Fin 6))ᶜ), ∃ e ∈ (({x, y, z} : Finset (Fin 6))ᶜ),
      d ≠ e ∧ (subsetSum D ({y, z, d} : Finset (Fin 6)) - 1).det < 0
        ∧ (subsetSum D ({y, z, e} : Finset (Fin 6)) - 1).det < 0 := by
  obtain ⟨w, hwunit, hax, hanchor, hnull, hA⟩ :=
    corner_anchorPackage D hxy hxz hyz hlam hunit hgap hheavy
  exact kOne_two_strict_refusals D hprimitive htie hxy hxz hyz hdominates hnull hwunit
    hax hanchor hA

/-- **THE CORNER INHERITS THE PLANE CAP.**  For each inside pair of a corner of a
primitive `(6,3)` tie, at most ONE of the three outside atoms lies on the union of
that pair's live plane and null plane.

REAL, by the same ingredient. -/
theorem corner_inherits_onPlane_cap (D : WeightedDesign 6 3)
    (hprimitive : IsPrimitiveDesign D) (htie : IsTie D) (hheavy : AllHeavy D)
    {x y z : Fin 6} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    {lam : ℝ} (hlam : 0 < lam) {u : Fin 3 → ℝ} (hunit : u ⬝ᵥ u = 1)
    (hgap : subsetSum D ({x, y, z} : Finset (Fin 6)) - 1 = lam • atomMatrix u) :
    ∃ w : Fin 3 → ℝ, w ⬝ᵥ w = 1 ∧ D.atom x ⬝ᵥ w = 0
      ∧ (((({x, y, z} : Finset (Fin 6))ᶜ)).filter (fun d =>
          (D.atom d ⬝ᵥ crossProduct (D.atom y) (D.atom z)) * (D.atom d ⬝ᵥ w) = 0)).card
        ≤ 1 := by
  obtain ⟨w, hwunit, hax, hanchor, hnull, hA⟩ :=
    corner_anchorPackage D hxy hxz hyz hlam hunit hgap hheavy
  exact ⟨w, hwunit, hax,
    kOne_card_onPlane_outside_le_one D hprimitive htie hxy hxz hyz hwunit hax hanchor hA⟩

/-- **SIX OF THE NINE MIXED TRIPLES OF A CORNER ARE STRICTLY REFUSED.**  The three
inside pairs of a corner each strictly refuse two outside atoms, and the three
pairs are distinct, so at least six of the nine triples that hold two inside atoms
and one outside atom carry a strictly negative gap determinant.

The three applications differ only by a relabelling of the inside triple, which the
symmetry of the corner normal form permits. -/
theorem corner_inherits_refusals_all_pairs (D : WeightedDesign 6 3)
    (hprimitive : IsPrimitiveDesign D) (htie : IsTie D) (hheavy : AllHeavy D)
    {x y z : Fin 6} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hdominates : Dominates D ({x, y, z} : Finset (Fin 6)))
    {lam : ℝ} (hlam : 0 < lam) {u : Fin 3 → ℝ} (hunit : u ⬝ᵥ u = 1)
    (hgap : subsetSum D ({x, y, z} : Finset (Fin 6)) - 1 = lam • atomMatrix u) :
    (∃ d ∈ (({x, y, z} : Finset (Fin 6))ᶜ), ∃ e ∈ (({x, y, z} : Finset (Fin 6))ᶜ),
        d ≠ e ∧ (subsetSum D ({y, z, d} : Finset (Fin 6)) - 1).det < 0
          ∧ (subsetSum D ({y, z, e} : Finset (Fin 6)) - 1).det < 0)
      ∧ (∃ d ∈ (({x, y, z} : Finset (Fin 6))ᶜ), ∃ e ∈ (({x, y, z} : Finset (Fin 6))ᶜ),
        d ≠ e ∧ (subsetSum D ({x, z, d} : Finset (Fin 6)) - 1).det < 0
          ∧ (subsetSum D ({x, z, e} : Finset (Fin 6)) - 1).det < 0)
      ∧ (∃ d ∈ (({x, y, z} : Finset (Fin 6))ᶜ), ∃ e ∈ (({x, y, z} : Finset (Fin 6))ᶜ),
        d ≠ e ∧ (subsetSum D ({x, y, d} : Finset (Fin 6)) - 1).det < 0
          ∧ (subsetSum D ({x, y, e} : Finset (Fin 6)) - 1).det < 0) := by
  classical
  have hsetY : ({y, x, z} : Finset (Fin 6)) = ({x, y, z} : Finset (Fin 6)) := by
    ext probe; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hsetZ : ({z, x, y} : Finset (Fin 6)) = ({x, y, z} : Finset (Fin 6)) := by
    ext probe; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  refine ⟨corner_inherits_two_strict_refusals D hprimitive htie hheavy hxy hxz hyz
      hdominates hlam hunit hgap, ?_, ?_⟩
  · have := corner_inherits_two_strict_refusals D hprimitive htie hheavy
      hxy.symm hyz hxz (by rw [hsetY]; exact hdominates) hlam hunit
      (by rw [hsetY]; exact hgap)
    rwa [hsetY] at this
  · have := corner_inherits_two_strict_refusals D hprimitive htie hheavy
      hxz.symm hyz.symm hxy (by rw [hsetZ]; exact hdominates) hlam hunit
      (by rw [hsetZ]; exact hgap)
    rwa [hsetZ] at this

/-! ## 4. The consequence list at a design with no generic dominator -/

/-- **WHAT A COUNTEREXAMPLE TO THE SELECTOR MUST LOOK LIKE.**  At a primitive
`(6,3)` tie with no generic dominating triple, the dominator that `Gtz.IsTie`
supplies is anchored or a corner, and either way it carries an anchored inside pair
with a blind third atom.

The four conclusions are the anchor package.  Every landed theorem of the anchor
tower — the strict wedge floor, the two weight caps, the bracket ledger, the
transverse Parseval, the two plane caps, and the real straddle — applies to that
pair, whichever stratum the dominator belongs to.

This is the working environment of the selector lane.  It is not a proof of the
selector: `Gtz.complexHingeSixDesign` satisfies every clause of it over the complex
numbers, with its spike as the blind atom and a planar pair as the anchored pair. -/
theorem noGenericDominator_anchorPackage (D : WeightedDesign 6 3)
    (htie : IsTie D) (hheavy : AllHeavy D) (hno : ¬ HasGenericDominator D) :
    ∃ (x y z : Fin 6) (w : Fin 3 → ℝ), x ≠ y ∧ x ≠ z ∧ y ≠ z
      ∧ Dominates D ({x, y, z} : Finset (Fin 6))
      ∧ pairGapMinor (D.atom y) (D.atom z) = 0
      ∧ w ⬝ᵥ w = 1 ∧ D.atom x ⬝ᵥ w = 0
      ∧ (atomMatrix (D.atom y) + atomMatrix (D.atom z)) *ᵥ w = w
      ∧ 2 < leverageOf (D.atom y) + leverageOf (D.atom z) := by
  classical
  rcases hasGenericDominator_or_hasKOneDominator_or_hasCornerDominator D hheavy htie with
    hgen | hone | hcorn
  · exact absurd hgen hno
  · obtain ⟨e, l, r, hel, her, hlr, hdom, hzero, hleft, hright⟩ := hone
    obtain ⟨w, hwunit, hline, hax, _, _⟩ :=
      exists_gapNullLine_of_kOne D htie hel her hlr hdom hzero hleft hright
    exact ⟨e, l, r, w, hel, her, hlr, hdom, hzero, hwunit, hax,
      kOne_pairAnchor D hel her hlr hdom hline.2.1 hax,
      kOne_two_lt_leverageSum_of_hasKOneDominator D htie hel her hlr hdom hzero hleft hright⟩
  · obtain ⟨C, lam, u, hcard, hdom, hunit, hlam, hgap⟩ := hcorn
    obtain ⟨x, y, z, hxy, hxz, hyz, hset⟩ := Finset.card_eq_three.mp hcard
    subst hset
    obtain ⟨w, hwunit, hax, hanchor, _, hA⟩ :=
      corner_anchorPackage D hxy hxz hyz hlam hunit hgap hheavy
    exact ⟨x, y, z, w, hxy, hxz, hyz, hdom,
      pairAnchor_wedge_eq hanchor hwunit, hwunit, hax, hanchor, hA⟩

end Gtz
