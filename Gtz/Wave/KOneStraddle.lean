/-
# The `K1` straddle: the outside atoms of a real `K1` tie sit on both sides of one
# line-pair conic

`Gtz/Wave/KOneComplexFeasibility.lean` is a NO-GO: the complex `(6,3)` hinge witness
is a primitive complex tie every one of whose dominators is `K1`, so no field-blind
instrument can empty this stratum.  `Gtz/Wave/KOneRealIngredient.lean` answered that
no-go with two plane counts.  This module answers it with a SIGN.

## The two distinguished directions

A `K1` dominator `C = {x, y, z}` has a null direction `w` that the live pair alone
anchors (`Gtz.kOne_pairAnchor`) and a transverse axis `nu = g_y x g_z` that is
orthogonal to `w` (`Gtz.pairAnchor_cross_dot_null`) and has squared length the wedge
`A = l_y + l_z - 1` (`Gtz.pairAnchor_cross_normSq`).  The three inside atoms are
blind, one way or the other, to the pair `(nu, w)`:

* the two live atoms read `nu` at zero, because a cross product is orthogonal to its
  own factors,
* the erased atom reads `w` at zero, by the definition of the stratum.

## Three new unconditional laws

* **`Gtz.pairAnchor_leverage_sub_one`** — `l_y - 1 = (l_y + l_z - 2)·(g_z . w)^2`.
  An identity of every anchored pair, two certificates long.  It prices the live
  leverage excess by the OPPOSITE squared reading, at the rate of the wedge excess.
  `Gtz.kOne_live_leverage_gt_one` reads off that ALL-HEAVY IS FREE ON THE LIVE PAIR:
  the strict wedge floor `Gtz.kOne_two_lt_leverageSum` and a live reading make it a
  strict inequality with no all-heavy hypothesis anywhere.
* **`Gtz.kOne_outside_mixed_mass`** — THE MIXED LEDGER,
  `sum over d outside of t_d·(g_d . nu)(g_d . w) = 0`.
  Parseval, read as a BILINEAR form at the two blind directions.  All three inside
  atoms drop out, one of them for each factor, and `nu . w = 0` empties the right
  side.  The stratum already carried the two DIAGONAL ledgers at these directions
  (`Gtz.kOne_transverse_parseval` at `nu`, `Gtz.kOne_outside_null_mass` at `w`);
  this is the off-diagonal one, and the three together are the whole `(nu, w)` block
  of Parseval outside the dominator.
* **`Gtz.kOne_nullProbe_pair_floor`, `Gtz.kOne_transverseProbe_pair_floor`** — the
  blind-direction refusal producers.  A dominating triple that holds the erased atom
  and two outside atoms needs those two to read `w` with squares totalling at least
  one; a dominating triple that holds ONE live atom and two outside atoms needs those
  two to read `nu` with squares totalling at least the wedge.  Nine of the sixteen
  avoiding refusals of `Gtz.kOne_isTie_iff_avoidingRefusals` are decided at a
  direction the triple is structurally blind to.

## The real law

`Gtz.crossNullForm nu w = nu w' + w nu'` is a nonzero symmetric form that annihilates
all three inside atoms.  Over `ℝ` a primitive `(6,3)` tie lies on NO conic
(`Gtz.hasNoCommonQuadric_of_isPrimitiveDesign_of_isTie`), so some outside atom must
escape it:

* **`Gtz.kOne_exists_outside_crossNull_ne_zero`** — some outside atom reads both blind
  directions.
* **`Gtz.kOne_straddle`** — with the mixed ledger, TWO outside atoms do, with OPPOSITE
  signs of `(g_d . nu)(g_d . w)`.
* **`Gtz.kOne_card_onPlane_outside_le_one`** — hence AT MOST ONE of the three outside
  atoms lies in the union of the live plane and the null plane.

That last count strictly sharpens both landed plane caps at once.
`Gtz.card_livePlane_others_le_one_of_kOne` allows one outside atom in the live plane
and `Gtz.card_nullPlane_others_le_two_of_kOne` allows two in the null plane, so
before this module the two planes together could hold all three outside atoms.  They
cannot.  `Gtz.kOne_two_strict_refusals` reads the same fact in the campaign's own
currency: `Gtz.kOne_exists_strict_refusal` produced ONE outside atom whose triple with
the live pair has strictly negative gap determinant, and there are TWO.

## The general law behind it

`Gtz.traceless_quadric_straddle` needs no stratum.  A nonzero symmetric form of TRACE
ZERO that annihilates the atoms of any label set of a primitive `(6,3)` tie is read
strictly positively by one atom outside that set and strictly negatively by another.
Parseval's master conservation law `Gtz.sum_weight_mul_quadForm_eq_trace` makes the
weighted quadratic average of a form its trace, so a traceless form averages to zero
over the outside, and the off-conic theorem stops the outside readings from all
vanishing.  The `K1` straddle is the instance at the line pair, whose trace is
`2·(nu . w) = 0` by `Gtz.crossNullForm_trace`.

## The boundary

`Gtz.hasParallelPair_of_isTie_of_kOne_reading_zero` closes the wall.  A vanishing live
reading makes the opposite live atom a UNIT ATOM by the leverage identity, and
`Gtz.hasParallelPair_of_isTie_sixThree_of_unitAtom` already closed the unit-atom
funnel.  The other wall raises the corank to two, which is the CORNER, a different
stratum; `Gtz.tripleStratum_trichotomy` leaves nothing in between.

The ingredient is the same stress count that
`Gtz.not_complexHasNoCommonQuadric_sixThree` denies over `ℂ`: six symmetric `3 x 3`
matrices span a SIX-dimensional space, six Hermitian ones sit in a NINE-dimensional
one.  So this is a `K1` law that the complex witness cannot satisfy, and it is the
first one in the campaign that is a sign rather than a count.

[MEASURED, `scratchpad/k1real/verify.jl`, 90242 accepted points of an exact `K1`
chart: the mixed ledger holds to `5.0e-16`, the leverage identity to `5.7e-14`, and
the two probe floors and the free refusals hold at every point.  At the complex
witness `Gtz.complexHingeSixDesign` the live plane of every dominator holds FIVE
atoms (`Gtz.card_livePlane_le_three_of_kOne` records the same contrast), so all three
outside atoms read `nu` at zero there and the straddle has no witness at all.]
-/
import Gtz.Wave.KOneRealIngredient
import Gtz.Wave.CorankStratumCollapse
import Gtz.Design.ConservationCalculus

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

namespace Gtz

open Matrix Finset

variable {m : ℕ}

/-! ## Part 1 — the live-pair leverage identity

The transverse split `l_y - beta_y^2 = A·beta_z^2` and the unit reading sum
`beta_y^2 + beta_z^2 = 1` add to one identity with no square roots. -/

/-- **THE LIVE LEVERAGE IDENTITY.**  At an anchored pair the leverage excess of one
live atom is the wedge excess times the OPPOSITE squared reading:

  `l_y - 1 = (l_y + l_z - 2)·(g_z . w)^2` .

Unconditional on every anchored pair, at every rank-three size. -/
theorem pairAnchor_leverage_sub_one {gy gz w : Fin 3 → ℝ}
    (hanchor : (atomMatrix gy + atomMatrix gz) *ᵥ w = w)
    (hunit : w ⬝ᵥ w = 1) :
    leverageOf gy - 1 = (leverageOf gy + leverageOf gz - 2) * (gz ⬝ᵥ w) ^ 2 := by
  have hsplit := pairAnchor_transverse_split hanchor hunit
  have hsum := pairAnchor_readings_sq_sum hanchor hunit
  linear_combination hsplit + hsum

/-- **ALL-HEAVY IS FREE ON THE LIVE PAIR.**  A genuine `K1` dominator has its live
atoms STRICTLY heavy, with no all-heavy hypothesis: the strict wedge floor
`Gtz.kOne_two_lt_leverageSum` makes the wedge excess positive and the surviving live
reading makes the square positive. -/
theorem kOne_live_leverage_gt_one (D : WeightedDesign 6 3)
    {x y z : Fin 6} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hdominates : Dominates D ({x, y, z} : Finset (Fin 6)))
    {w : Fin 3 → ℝ} (hline : GapNullLine D ({x, y, z} : Finset (Fin 6)) w)
    (hunit : w ⬝ᵥ w = 1) (hax : D.atom x ⬝ᵥ w = 0)
    (hbz : D.atom z ⬝ᵥ w ≠ 0) :
    1 < leverageOf (D.atom y) := by
  have hanchor := kOne_pairAnchor D hxy hxz hyz hdominates hline.2.1 hax
  have hid := pairAnchor_leverage_sub_one hanchor hunit
  have hA := kOne_two_lt_leverageSum D hxy hxz hyz hdominates hline hunit hax hbz
  have hq : 0 < (D.atom z ⬝ᵥ w) ^ 2 := by positivity
  nlinarith [hid, hA, hq]

/-- The mirror: the other live atom is strictly heavy once ITS opposite reading is
alive. -/
theorem kOne_live_leverage_gt_one_mirror (D : WeightedDesign 6 3)
    {x y z : Fin 6} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hdominates : Dominates D ({x, y, z} : Finset (Fin 6)))
    {w : Fin 3 → ℝ} (hline : GapNullLine D ({x, y, z} : Finset (Fin 6)) w)
    (hunit : w ⬝ᵥ w = 1) (hax : D.atom x ⬝ᵥ w = 0)
    (hbz : D.atom z ⬝ᵥ w ≠ 0) (hby : D.atom y ⬝ᵥ w ≠ 0) :
    1 < leverageOf (D.atom z) := by
  have hanchor := kOne_pairAnchor D hxy hxz hyz hdominates hline.2.1 hax
  have hanchor' : (atomMatrix (D.atom z) + atomMatrix (D.atom y)) *ᵥ w = w := by
    rw [add_comm]; exact hanchor
  have hid := pairAnchor_leverage_sub_one hanchor' hunit
  have hA := kOne_two_lt_leverageSum D hxy hxz hyz hdominates hline hunit hax hbz
  have hq : 0 < (D.atom y ⬝ᵥ w) ^ 2 := by positivity
  nlinarith [hid, hA, hq]

/-! ## Part 2 — the line-pair form of the two blind directions -/

/-- The symmetric form `u v' + v u'`.  Its quadratic function is twice the product of
the two readings, so its zero set is the union of the two planes normal to `u` and to
`v` — a LINE PAIR in the projective plane, the simplest degenerate conic. -/
def crossNullForm (u v : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.vecMulVec u v + Matrix.vecMulVec v u

/-- The line-pair form is symmetric. -/
theorem crossNullForm_transpose (u v : Fin 3 → ℝ) :
    (crossNullForm u v)ᵀ = crossNullForm u v := by
  rw [crossNullForm, Matrix.transpose_add, Matrix.transpose_vecMulVec,
    Matrix.transpose_vecMulVec, add_comm]

/-- **THE LINE-PAIR FORM READS THE PRODUCT OF THE TWO READINGS.** -/
theorem crossNullForm_apply (u v g : Fin 3 → ℝ) :
    g ⬝ᵥ (crossNullForm u v *ᵥ g) = 2 * ((g ⬝ᵥ u) * (g ⬝ᵥ v)) := by
  rw [crossNullForm, Matrix.add_mulVec, vecMulVec_mulVec_eq, vecMulVec_mulVec_eq,
    dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    dotProduct_comm g u, dotProduct_comm g v]
  ring

/-- The line-pair form of two orthogonal directions, one of them a unit vector and the
other nonzero, is a NONZERO matrix.  Read it at the first direction: it returns the
second, scaled by the first's squared length. -/
theorem crossNullForm_ne_zero {u v : Fin 3 → ℝ} (horth : v ⬝ᵥ u = 0)
    (hunit : v ⬝ᵥ v = 1) (hu : u ⬝ᵥ u ≠ 0) : crossNullForm u v ≠ 0 := by
  intro hzero
  have hval : v ⬝ᵥ (crossNullForm u v *ᵥ u) = u ⬝ᵥ u := by
    rw [crossNullForm, Matrix.add_mulVec, vecMulVec_mulVec_eq, vecMulVec_mulVec_eq,
      dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      horth, hunit]
    ring
  rw [hzero] at hval
  simp only [Matrix.zero_mulVec, dotProduct_zero] at hval
  exact hu hval.symm

/-! ## Part 3 — the mixed ledger

Parseval read as a bilinear form at the pair `(nu, w)`.  All three inside atoms drop
out, and the right side vanishes because the axis lies in the pair's own plane. -/

/-- **THE MIXED LEDGER OF `K1`.**  The outside readings of the two blind directions
are uncorrelated in the weighted sense:

  `sum over d outside C of t_d·(g_d . nu)·(g_d . w) = 0` ,  `nu = g_y x g_z` .

The two live atoms read `nu` at zero and the erased atom reads `w` at zero, so the
whole dominator drops out of Parseval's off-diagonal entry, and `nu . w = 0` empties
the right side.  This is the third and last exact `(nu, w)` ledger of the stratum. -/
theorem kOne_outside_mixed_mass (D : WeightedDesign m 3)
    {x y z : Fin m} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    {w : Fin 3 → ℝ} (hax : D.atom x ⬝ᵥ w = 0)
    (hanchor : (atomMatrix (D.atom y) + atomMatrix (D.atom z)) *ᵥ w = w) :
    ∑ d ∈ (({x, y, z} : Finset (Fin m))ᶜ),
        D.weight d * ((D.atom d ⬝ᵥ crossProduct (D.atom y) (D.atom z)) * (D.atom d ⬝ᵥ w))
      = 0 := by
  classical
  set nu : Fin 3 → ℝ := crossProduct (D.atom y) (D.atom z) with hnu
  have hpar := sum_weighted_atomPairing D nu w
  have hnw : nu ⬝ᵥ w = 0 := by
    rw [dotProduct_comm]; exact pairAnchor_cross_dot_null hanchor
  rw [hnw] at hpar
  have hsplit := Finset.sum_add_sum_compl ({x, y, z} : Finset (Fin m))
    (fun c => D.weight c * ((D.atom c ⬝ᵥ nu) * (D.atom c ⬝ᵥ w)))
  rw [hpar, Finset.sum_insert (by simp [hxy, hxz]),
    Finset.sum_insert (by simp [hyz]), Finset.sum_singleton] at hsplit
  have hyn : D.atom y ⬝ᵥ nu = 0 := cross_dot_left _ _
  have hzn : D.atom z ⬝ᵥ nu = 0 := cross_dot_right _ _
  rw [hyn, hzn, hax] at hsplit
  linear_combination hsplit

/-! ## Part 4 — the real law: the outside atoms straddle the line pair -/

/-- The line-pair form of a `K1` dominator annihilates all three inside atoms.  The
live pair because a cross product is orthogonal to its factors, the erased atom
because its null reading is zero. -/
theorem kOne_crossNullForm_inside (D : WeightedDesign m 3) {x y z : Fin m}
    {w : Fin 3 → ℝ} (hax : D.atom x ⬝ᵥ w = 0) :
    D.atom x ⬝ᵥ (crossNullForm (crossProduct (D.atom y) (D.atom z)) w *ᵥ D.atom x) = 0
      ∧ D.atom y
          ⬝ᵥ (crossNullForm (crossProduct (D.atom y) (D.atom z)) w *ᵥ D.atom y) = 0
      ∧ D.atom z
          ⬝ᵥ (crossNullForm (crossProduct (D.atom y) (D.atom z)) w *ᵥ D.atom z) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [crossNullForm_apply, hax]; ring
  · rw [crossNullForm_apply, cross_dot_left]; ring
  · rw [crossNullForm_apply, cross_dot_right]; ring

/-- **SOME OUTSIDE ATOM READS BOTH BLIND DIRECTIONS.**  THE REAL LAW.

The line pair `nu w' + w nu'` is a nonzero symmetric form vanishing on all three
inside atoms.  A primitive `(6,3)` tie lies on no conic
(`Gtz.hasNoCommonQuadric_of_isPrimitiveDesign_of_isTie`), whose ingredient is the
stress count `dim Sym_3(ℝ) = 6 = size`.  So the line pair cannot swallow the other
three atoms as well.

Over `ℂ` the same count reads `dim Herm_3(ℂ) = 9 > 6` and gives nothing
(`Gtz.not_complexHasNoCommonQuadric_sixThree`), which is exactly why the complex
hinge witness can put five atoms in one plane. -/
theorem kOne_exists_outside_crossNull_ne_zero (D : WeightedDesign 6 3)
    (hprimitive : IsPrimitiveDesign D) (htie : IsTie D)
    {x y z : Fin 6} {w : Fin 3 → ℝ} (hunit : w ⬝ᵥ w = 1) (hax : D.atom x ⬝ᵥ w = 0)
    (hanchor : (atomMatrix (D.atom y) + atomMatrix (D.atom z)) *ᵥ w = w)
    (hA : 2 < leverageOf (D.atom y) + leverageOf (D.atom z)) :
    ∃ d ∈ (({x, y, z} : Finset (Fin 6))ᶜ),
      (D.atom d ⬝ᵥ crossProduct (D.atom y) (D.atom z)) * (D.atom d ⬝ᵥ w) ≠ 0 := by
  classical
  set nu : Fin 3 → ℝ := crossProduct (D.atom y) (D.atom z) with hnu
  by_contra hnone
  push Not at hnone
  have hnn : nu ⬝ᵥ nu = leverageOf (D.atom y) + leverageOf (D.atom z) - 1 :=
    pairAnchor_cross_normSq hanchor hunit
  have hnune : nu ⬝ᵥ nu ≠ 0 := by rw [hnn]; linarith
  have hwn : w ⬝ᵥ nu = 0 := pairAnchor_cross_dot_null hanchor
  have hne : crossNullForm nu w ≠ 0 := crossNullForm_ne_zero hwn hunit hnune
  have hinside := kOne_crossNullForm_inside D (y := y) (z := z) hax
  have hquad : ∀ label : Fin 6,
      D.atom label ⬝ᵥ (crossNullForm nu w *ᵥ D.atom label) = 0 := by
    intro label
    by_cases hmem : label ∈ ({x, y, z} : Finset (Fin 6))
    · rcases Finset.mem_insert.mp hmem with heq | hmem2
      · rw [heq]; exact hinside.1
      · rcases Finset.mem_insert.mp hmem2 with heq | heq
        · rw [heq]; exact hinside.2.1
        · rw [Finset.mem_singleton.mp heq]; exact hinside.2.2
    · have hcompl : label ∈ (({x, y, z} : Finset (Fin 6))ᶜ) := Finset.mem_compl.mpr hmem
      rw [crossNullForm_apply, hnone label hcompl]
      ring
  exact sixThree_not_isTie_of_isPrimitiveDesign_of_commonQuadric D hprimitive
    (crossNullForm_transpose nu w) hne hquad htie

/-- **THE STRADDLE.**  The mixed ledger has a nonzero summand, so it has summands of
BOTH signs: two outside atoms read the pair `(nu, w)` with products of opposite sign.

Geometrically: the three outside atoms of a real `K1` tie cannot all sit on one side
of the line pair `(g_y x g_z) w' + w (g_y x g_z)'`, and cannot all sit on it. -/
theorem kOne_straddle (D : WeightedDesign 6 3)
    (hprimitive : IsPrimitiveDesign D) (htie : IsTie D)
    {x y z : Fin 6} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    {w : Fin 3 → ℝ} (hunit : w ⬝ᵥ w = 1) (hax : D.atom x ⬝ᵥ w = 0)
    (hanchor : (atomMatrix (D.atom y) + atomMatrix (D.atom z)) *ᵥ w = w)
    (hA : 2 < leverageOf (D.atom y) + leverageOf (D.atom z)) :
    (∃ d ∈ (({x, y, z} : Finset (Fin 6))ᶜ),
        0 < (D.atom d ⬝ᵥ crossProduct (D.atom y) (D.atom z)) * (D.atom d ⬝ᵥ w))
      ∧ (∃ e ∈ (({x, y, z} : Finset (Fin 6))ᶜ),
        (D.atom e ⬝ᵥ crossProduct (D.atom y) (D.atom z)) * (D.atom e ⬝ᵥ w) < 0) := by
  classical
  set nu : Fin 3 → ℝ := crossProduct (D.atom y) (D.atom z) with hnu
  set score : Fin 6 → ℝ := fun d => (D.atom d ⬝ᵥ nu) * (D.atom d ⬝ᵥ w) with hscore
  have hledger := kOne_outside_mixed_mass D hxy hxz hyz hax hanchor
  obtain ⟨d0, hd0mem, hd0⟩ := kOne_exists_outside_crossNull_ne_zero D hprimitive htie
    hunit hax hanchor hA
  constructor
  · by_contra hno
    push Not at hno
    have hall : ∀ d ∈ (({x, y, z} : Finset (Fin 6))ᶜ), D.weight d * score d = 0 := by
      refine (Finset.sum_eq_zero_iff_of_nonpos ?_).mp hledger
      intro d hd
      exact mul_nonpos_of_nonneg_of_nonpos (D.weight_pos d).le (hno d hd)
    have := hall d0 hd0mem
    rcases mul_eq_zero.mp this with hw | hs
    · exact absurd hw (ne_of_gt (D.weight_pos d0))
    · exact hd0 hs
  · by_contra hno
    push Not at hno
    have hall : ∀ d ∈ (({x, y, z} : Finset (Fin 6))ᶜ), D.weight d * score d = 0 := by
      refine (Finset.sum_eq_zero_iff_of_nonneg ?_).mp hledger
      intro d hd
      exact mul_nonneg (D.weight_pos d).le (hno d hd)
    have := hall d0 hd0mem
    rcases mul_eq_zero.mp this with hw | hs
    · exact absurd hw (ne_of_gt (D.weight_pos d0))
    · exact hd0 hs

/-- **AT MOST ONE OUTSIDE ATOM LIES ON THE LINE PAIR.**  The zero set of the line-pair
form is the union of the LIVE PLANE (normal `nu`) and the NULL PLANE (normal `w`), and
the straddle keeps two of the three outside atoms off it.

This sharpens `Gtz.card_livePlane_others_le_one_of_kOne` and
`Gtz.card_nullPlane_others_le_two_of_kOne` SIMULTANEOUSLY: those two allow one outside
atom in the live plane and two in the null plane, hence in principle all three of the
outside atoms somewhere in the union.  At most one is. -/
theorem kOne_card_onPlane_outside_le_one (D : WeightedDesign 6 3)
    (hprimitive : IsPrimitiveDesign D) (htie : IsTie D)
    {x y z : Fin 6} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    {w : Fin 3 → ℝ} (hunit : w ⬝ᵥ w = 1) (hax : D.atom x ⬝ᵥ w = 0)
    (hanchor : (atomMatrix (D.atom y) + atomMatrix (D.atom z)) *ᵥ w = w)
    (hA : 2 < leverageOf (D.atom y) + leverageOf (D.atom z)) :
    (((({x, y, z} : Finset (Fin 6))ᶜ)).filter (fun d =>
        (D.atom d ⬝ᵥ crossProduct (D.atom y) (D.atom z)) * (D.atom d ⬝ᵥ w) = 0)).card
      ≤ 1 := by
  classical
  obtain ⟨⟨d, hdmem, hdpos⟩, ⟨e, hemem, heneg⟩⟩ :=
    kOne_straddle D hprimitive htie hxy hxz hyz hunit hax hanchor hA
  set outside : Finset (Fin 6) := (({x, y, z} : Finset (Fin 6))ᶜ) with houtside
  set flat : Finset (Fin 6) := outside.filter (fun c =>
    (D.atom c ⬝ᵥ crossProduct (D.atom y) (D.atom z)) * (D.atom c ⬝ᵥ w) = 0) with hflat
  have hcardC : ({x, y, z} : Finset (Fin 6)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]),
      Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton]
  have hcardOut : outside.card = 3 := by
    rw [houtside, Finset.card_compl, hcardC]
    simp
  have hde : d ≠ e := by
    intro heq
    rw [heq] at hdpos
    linarith
  have hpair : ({d, e} : Finset (Fin 6)) ⊆ outside := by
    intro c hc
    rcases Finset.mem_insert.mp hc with heq | heq
    · rwa [heq]
    · rw [Finset.mem_singleton.mp heq]; exact hemem
  have hdisj : Disjoint flat ({d, e} : Finset (Fin 6)) := by
    rw [Finset.disjoint_right]
    intro c hc hcflat
    have hzero := (Finset.mem_filter.mp hcflat).2
    rcases Finset.mem_insert.mp hc with heq | heq
    · rw [heq] at hzero; linarith
    · rw [Finset.mem_singleton.mp heq] at hzero; linarith
  have hsub : flat ∪ ({d, e} : Finset (Fin 6)) ⊆ outside := by
    intro c hc
    rcases Finset.mem_union.mp hc with h | h
    · exact (Finset.mem_filter.mp h).1
    · exact hpair h
  have hcardPair : ({d, e} : Finset (Fin 6)).card = 2 := Finset.card_pair hde
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, hcardPair, hcardOut] at hle
  omega

/-- **TWO STRICT REFUSALS, NOT ONE.**  `Gtz.kOne_exists_strict_refusal` produces ONE
outside atom whose triple with the live pair has strictly negative gap determinant.
The straddle produces TWO of them, because a straddling atom reads `w` as well as
`nu`.

The rate is the same in both: `det(S_{yzd} - 1) = -(l_y + l_z - 2)·(g_d . w)^2`
(`Gtz.kOne_pairTriple_det`), and the strict wedge floor keeps the factor positive. -/
theorem kOne_two_strict_refusals (D : WeightedDesign 6 3)
    (hprimitive : IsPrimitiveDesign D) (htie : IsTie D)
    {x y z : Fin 6} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hdominates : Dominates D ({x, y, z} : Finset (Fin 6)))
    {w : Fin 3 → ℝ}
    (hnull : w ⬝ᵥ ((subsetSum D ({x, y, z} : Finset (Fin 6)) - 1) *ᵥ w) = 0)
    (hunit : w ⬝ᵥ w = 1) (hax : D.atom x ⬝ᵥ w = 0)
    (hanchor : (atomMatrix (D.atom y) + atomMatrix (D.atom z)) *ᵥ w = w)
    (hA : 2 < leverageOf (D.atom y) + leverageOf (D.atom z)) :
    ∃ d ∈ (({x, y, z} : Finset (Fin 6))ᶜ), ∃ e ∈ (({x, y, z} : Finset (Fin 6))ᶜ),
      d ≠ e ∧ (subsetSum D ({y, z, d} : Finset (Fin 6)) - 1).det < 0
        ∧ (subsetSum D ({y, z, e} : Finset (Fin 6)) - 1).det < 0 := by
  classical
  obtain ⟨⟨d, hdmem, hdpos⟩, ⟨e, hemem, heneg⟩⟩ :=
    kOne_straddle D hprimitive htie hxy hxz hyz hunit hax hanchor hA
  have hde : d ≠ e := by
    intro heq; rw [heq] at hdpos; linarith
  have hstep : ∀ c : Fin 6, c ∈ (({x, y, z} : Finset (Fin 6))ᶜ) →
      (D.atom c ⬝ᵥ crossProduct (D.atom y) (D.atom z)) * (D.atom c ⬝ᵥ w) ≠ 0 →
      (subsetSum D ({y, z, c} : Finset (Fin 6)) - 1).det < 0 := by
    intro c hcmem hcne
    have hnot := Finset.mem_compl.mp hcmem
    have hcy : c ≠ y := by intro heq; exact hnot (by simp [heq])
    have hcz : c ≠ z := by intro heq; exact hnot (by simp [heq])
    have hread : D.atom c ⬝ᵥ w ≠ 0 := fun hzero => hcne (by rw [hzero]; ring)
    have hsq : 0 < (D.atom c ⬝ᵥ w) ^ 2 := by positivity
    rw [kOne_pairTriple_det D hxy hxz hyz hdominates hnull hunit hax c hcy hcz]
    nlinarith [hA, hsq]
  exact ⟨d, hdmem, e, hemem, hde,
    hstep d hdmem (ne_of_gt hdpos), hstep e hemem (ne_of_lt heneg)⟩

/-! ## Part 5 — the blind-direction refusal producers

The nine avoiding triples that hold at most one live atom, or the erased atom and no
live atom, are decided at a direction they are structurally blind to. -/

/-- Every weakly dominating subset has a nonnegative gap form at every probe. -/
theorem kOne_gapForm_nonneg_of_dominates (D : WeightedDesign m 3) (C : Finset (Fin m))
    (hdominates : Dominates D C) (probe : Fin 3 → ℝ) :
    0 ≤ probe ⬝ᵥ ((subsetSum D C - 1) *ᵥ probe) := by
  have hstar : star probe = probe := by
    ext index; simp
  have hquad := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hdominates).2 probe
  rwa [hstar] at hquad

/-- **THE NULL-PROBE PAIR FLOOR.**  The erased atom is blind to the null direction, so
a dominating triple holding it and two other atoms needs those two to read the null
direction with squares totalling at least one.

Against the landed outside null mass `Gtz.kOne_outside_null_mass`, whose total is
`1 - t_y·beta_y^2 - t_z·beta_z^2 < 1`, this is the null half of the two-budget system
of the stratum. -/
theorem kOne_nullProbe_pair_floor (D : WeightedDesign m 3)
    {x d e : Fin m} (hxd : x ≠ d) (hxe : x ≠ e) (hde : d ≠ e)
    (hdominates : Dominates D ({x, d, e} : Finset (Fin m)))
    {w : Fin 3 → ℝ} (hunit : w ⬝ᵥ w = 1) (hax : D.atom x ⬝ᵥ w = 0) :
    1 ≤ (D.atom d ⬝ᵥ w) ^ 2 + (D.atom e ⬝ᵥ w) ^ 2 := by
  have hform := kOne_tripleGap_form D hxd hxe hde w
  have hnonneg := kOne_gapForm_nonneg_of_dominates D _ hdominates w
  rw [hform, hax, hunit] at hnonneg
  linarith [hnonneg]

/-- **THE TRANSVERSE-PROBE PAIR FLOOR.**  A live atom is blind to the transverse axis
of its own pair, so a dominating triple holding ONE live atom and two atoms outside
the pair needs those two to read the axis with squares totalling at least the wedge.

Against the landed transverse ledger `Gtz.kOne_transverse_parseval`, whose outside
total is `A - t_x·[xyz]^2 < A`, this is the transverse half of the two-budget system. -/
theorem kOne_transverseProbe_pair_floor (D : WeightedDesign m 3)
    {y z d e : Fin m} (hyd : y ≠ d) (hye : y ≠ e) (hde : d ≠ e)
    (hdominates : Dominates D ({y, d, e} : Finset (Fin m)))
    {w : Fin 3 → ℝ} (hunit : w ⬝ᵥ w = 1)
    (hanchor : (atomMatrix (D.atom y) + atomMatrix (D.atom z)) *ᵥ w = w) :
    leverageOf (D.atom y) + leverageOf (D.atom z) - 1
      ≤ (D.atom d ⬝ᵥ crossProduct (D.atom y) (D.atom z)) ^ 2
        + (D.atom e ⬝ᵥ crossProduct (D.atom y) (D.atom z)) ^ 2 := by
  set nu : Fin 3 → ℝ := crossProduct (D.atom y) (D.atom z) with hnu
  have hform := kOne_tripleGap_form D hyd hye hde nu
  have hnonneg := kOne_gapForm_nonneg_of_dominates D _ hdominates nu
  have hyn : D.atom y ⬝ᵥ nu = 0 := cross_dot_left _ _
  have hnn : nu ⬝ᵥ nu = leverageOf (D.atom y) + leverageOf (D.atom z) - 1 :=
    pairAnchor_cross_normSq hanchor hunit
  rw [hform, hyn, hnn] at hnonneg
  linarith [hnonneg]

/-- **THE TRANSVERSE THREAT CAP.**  The transverse floor meets the transverse ledger:
if a triple of one live atom and two outside atoms dominates, then

  `min(t_d, t_e)·(l_y + l_z - 1) + t_x·[xyz]^2 <= l_y + l_z - 1` .

The erased atom's own bracket share and the smaller of the two outside weights compete
for the SAME wedge budget.  With the strict bracket floor
`Gtz.kOne_bracket_gt_wedge` the erased share strictly exceeds `t_x·(l_y+l_z-1)`, so
the cap is strictly better than `min(t_d,t_e) + t_x <= 1`. -/
theorem kOne_transverseThreat_weight_cap (D : WeightedDesign m 3)
    {x y z d e : Fin m} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hyd : y ≠ d) (hye : y ≠ e) (hde : d ≠ e)
    (hdout : d ∈ (({x, y, z} : Finset (Fin m))ᶜ))
    (heout : e ∈ (({x, y, z} : Finset (Fin m))ᶜ))
    (hdominates : Dominates D ({y, d, e} : Finset (Fin m)))
    {w : Fin 3 → ℝ} (hunit : w ⬝ᵥ w = 1)
    (hanchor : (atomMatrix (D.atom y) + atomMatrix (D.atom z)) *ᵥ w = w) :
    min (D.weight d) (D.weight e) * (leverageOf (D.atom y) + leverageOf (D.atom z) - 1)
        + D.weight x * atomBracket D x y z ^ 2
      ≤ leverageOf (D.atom y) + leverageOf (D.atom z) - 1 := by
  classical
  set nu : Fin 3 → ℝ := crossProduct (D.atom y) (D.atom z) with hnu
  set A : ℝ := leverageOf (D.atom y) + leverageOf (D.atom z) - 1 with hA
  have hledger := kOne_transverse_parseval D hxy hxz hyz hunit hanchor
  have hfloor := kOne_transverseProbe_pair_floor D hyd hye hde hdominates hunit hanchor
  -- the two outside atoms are two summands of a nonnegative sum
  have hpairsub : ({d, e} : Finset (Fin m)) ⊆ (({x, y, z} : Finset (Fin m))ᶜ) := by
    intro c hc
    rcases Finset.mem_insert.mp hc with heq | heq
    · rwa [heq]
    · rw [Finset.mem_singleton.mp heq]; exact heout
  have hpartial : ∑ c ∈ ({d, e} : Finset (Fin m)), D.weight c * (D.atom c ⬝ᵥ nu) ^ 2
      ≤ ∑ c ∈ (({x, y, z} : Finset (Fin m))ᶜ), D.weight c * (D.atom c ⬝ᵥ nu) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hpairsub
      (fun c _ _ => mul_nonneg (D.weight_pos c).le (sq_nonneg _))
  rw [Finset.sum_insert (by simp [hde]), Finset.sum_singleton] at hpartial
  have hmin : 0 ≤ min (D.weight d) (D.weight e) :=
    le_min (D.weight_pos d).le (D.weight_pos e).le
  have hlow : min (D.weight d) (D.weight e)
      * ((D.atom d ⬝ᵥ nu) ^ 2 + (D.atom e ⬝ᵥ nu) ^ 2)
      ≤ D.weight d * (D.atom d ⬝ᵥ nu) ^ 2 + D.weight e * (D.atom e ⬝ᵥ nu) ^ 2 := by
    have h1 : min (D.weight d) (D.weight e) * (D.atom d ⬝ᵥ nu) ^ 2
        ≤ D.weight d * (D.atom d ⬝ᵥ nu) ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
    have h2 : min (D.weight d) (D.weight e) * (D.atom e ⬝ᵥ nu) ^ 2
        ≤ D.weight e * (D.atom e ⬝ᵥ nu) ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
    nlinarith [h1, h2]
  nlinarith [hledger, hfloor, hpartial, hlow, hmin]

/-! ## Part 8 — the boundary of the stratum

`K1` is the locus `q_yz = 0` inside the corank-one locus, so it has exactly two
boundaries.  A live READING can vanish, and a live minor `q_yx` or `q_zx` can vanish.
The first is the unit-atom funnel and closes here.  The second raises the corank to
two, which is the CORNER, a different stratum with all three minors zero; the
trichotomy `Gtz.tripleStratum_trichotomy` forbids the intermediate count of exactly
two at an all-heavy dominating triple, so nothing lies between.  The `K0` side is not
a boundary at all: `q_yz = 0` is the defining equation of the stratum. -/

/-- **A VANISHING LIVE READING IS A UNIT ATOM.**  Immediate from the live leverage
identity: the leverage excess of one live atom is a positive multiple of the
OPPOSITE squared reading. -/
theorem pairAnchor_leverage_eq_one_of_reading_zero {gy gz w : Fin 3 → ℝ}
    (hanchor : (atomMatrix gy + atomMatrix gz) *ᵥ w = w)
    (hunit : w ⬝ᵥ w = 1) (hbz : gz ⬝ᵥ w = 0) :
    leverageOf gy = 1 := by
  have hid := pairAnchor_leverage_sub_one hanchor hunit
  rw [hbz] at hid
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at hid
  linarith

/-- **THE `K1` BOUNDARY IS CLOSED.**  A `(6,3)` tie whose anchored pair loses a live
reading carries a parallel pair.  So the wall at which `K1` would degenerate toward
the corner is the unit-atom funnel, which
`Gtz.hasParallelPair_of_isTie_sixThree_of_unitAtom` already closed, and the `K1` lane
may work in the interior without a side hypothesis. -/
theorem hasParallelPair_of_isTie_of_kOne_reading_zero (D : WeightedDesign 6 3)
    (htie : IsTie D) {y z : Fin 6} {w : Fin 3 → ℝ} (hunit : w ⬝ᵥ w = 1)
    (hanchor : (atomMatrix (D.atom y) + atomMatrix (D.atom z)) *ᵥ w = w)
    (hbz : D.atom z ⬝ᵥ w = 0) : HasParallelPair D :=
  hasParallelPair_of_isTie_sixThree_of_unitAtom D htie y
    (pairAnchor_leverage_eq_one_of_reading_zero hanchor hunit hbz)

/-! ## Part 6 — the general law: a traceless conic through part of a tie

The `K1` straddle is one instance of a law that needs no stratum at all.  The
ingredient is the master conservation identity
`Gtz.sum_weight_mul_quadForm_eq_trace`: the weighted quadratic average of ANY square
form over a design is its trace.  A TRACELESS form therefore averages to zero, and
`Gtz.hasNoCommonQuadric_of_isPrimitiveDesign_of_isTie` forbids it from vanishing on
all six atoms. -/

/-- **A TRACELESS CONIC THROUGH PART OF A PRIMITIVE TIE IS STRADDLED BY THE REST.**

Let `form` be a nonzero symmetric `3 x 3` form of trace zero that annihilates every
atom of a label set `inside`.  Then some atom OUTSIDE that set reads it strictly
positively and some other reads it strictly negatively.

Two ingredients, one from each side.  Parseval says the weighted average of the
quadratic function is the trace, hence zero, and the inside contributes nothing.  A
primitive `(6,3)` tie lies on no conic, so the outside contributions are not all
zero.  A weighted average of not-all-zero numbers that vanishes has both signs.

The realness is entirely in the second ingredient: it is `dim Sym_3(ℝ) = 6 = size`,
which over `ℂ` reads `dim Herm_3(ℂ) = 9` and gives nothing. -/
theorem traceless_quadric_straddle (D : WeightedDesign 6 3)
    (hprimitive : IsPrimitiveDesign D) (htie : IsTie D) (inside : Finset (Fin 6))
    {form : Matrix (Fin 3) (Fin 3) ℝ} (hsym : formᵀ = form) (hne : form ≠ 0)
    (htrace : Matrix.trace form = 0)
    (hinside : ∀ c ∈ inside, D.atom c ⬝ᵥ (form *ᵥ D.atom c) = 0) :
    (∃ d ∈ insideᶜ, 0 < D.atom d ⬝ᵥ (form *ᵥ D.atom d))
      ∧ (∃ e ∈ insideᶜ, D.atom e ⬝ᵥ (form *ᵥ D.atom e) < 0) := by
  classical
  have hin : ∑ c ∈ inside, D.weight c * (D.atom c ⬝ᵥ (form *ᵥ D.atom c)) = 0 :=
    Finset.sum_eq_zero fun c hc => by rw [hinside c hc]; ring
  have hsub := sum_subset_weight_mul_quadForm_eq_trace_sub D inside form
  rw [hin, htrace] at hsub
  have hzero : ∑ d ∈ insideᶜ, D.weight d * (D.atom d ⬝ᵥ (form *ᵥ D.atom d)) = 0 := by
    linarith
  have hescape : ∃ d ∈ insideᶜ, D.atom d ⬝ᵥ (form *ᵥ D.atom d) ≠ 0 := by
    by_contra hno
    push Not at hno
    refine sixThree_not_isTie_of_isPrimitiveDesign_of_commonQuadric D hprimitive hsym hne
      (fun label => ?_) htie
    by_cases hmem : label ∈ inside
    · exact hinside label hmem
    · exact hno label (Finset.mem_compl.mpr hmem)
  obtain ⟨d0, hd0mem, hd0⟩ := hescape
  constructor
  · by_contra hno
    push Not at hno
    have hall : ∀ d ∈ insideᶜ,
        D.weight d * (D.atom d ⬝ᵥ (form *ᵥ D.atom d)) = 0 := by
      refine (Finset.sum_eq_zero_iff_of_nonpos ?_).mp hzero
      intro d hd
      exact mul_nonpos_of_nonneg_of_nonpos (D.weight_pos d).le (hno d hd)
    rcases mul_eq_zero.mp (hall d0 hd0mem) with hw | hs
    · exact absurd hw (ne_of_gt (D.weight_pos d0))
    · exact hd0 hs
  · by_contra hno
    push Not at hno
    have hall : ∀ d ∈ insideᶜ,
        D.weight d * (D.atom d ⬝ᵥ (form *ᵥ D.atom d)) = 0 := by
      refine (Finset.sum_eq_zero_iff_of_nonneg ?_).mp hzero
      intro d hd
      exact mul_nonneg (D.weight_pos d).le (hno d hd)
    rcases mul_eq_zero.mp (hall d0 hd0mem) with hw | hs
    · exact absurd hw (ne_of_gt (D.weight_pos d0))
    · exact hd0 hs

/-- The line pair of two ORTHOGONAL directions is traceless. -/
theorem crossNullForm_trace {u v : Fin 3 → ℝ} (horth : u ⬝ᵥ v = 0) :
    Matrix.trace (crossNullForm u v) = 0 := by
  rw [crossNullForm, Matrix.trace_add, Matrix.trace_vecMulVec, Matrix.trace_vecMulVec,
    horth, dotProduct_comm v u, horth]
  ring

/-- **THE CROSS-AXIS STRADDLE, AT EVERY PAIR OF EVERY PRIMITIVE TIE.**  Take any two
atoms `y, z` of a primitive `(6,3)` tie whose cross axis `nu = g_y x g_z` is nonzero —
which is every pair, because a primitive design has no parallel pair — and any UNIT
direction `probe` orthogonal to that axis.  Then of the FOUR remaining atoms, one
reads the product `(g . nu)(g . probe)` strictly positively and another strictly
negatively.

The line pair `nu probe' + probe nu'` annihilates `g_y` and `g_z` for free, because a
cross product is orthogonal to its factors, and it is traceless exactly because the
probe is orthogonal to the axis.  So this is a CIRCLE of straddles at every pair: the
probe ranges over the unit circle of the plane `nu^perp`.

The `K1` straddle `Gtz.kOne_straddle` is the member at `probe = w`, where the erased
atom drops out of the four as well and only the three outside atoms are left. -/
theorem crossAxis_straddle (D : WeightedDesign 6 3)
    (hprimitive : IsPrimitiveDesign D) (htie : IsTie D) (y z : Fin 6)
    (haxis : crossProduct (D.atom y) (D.atom z) ⬝ᵥ crossProduct (D.atom y) (D.atom z) ≠ 0)
    {probe : Fin 3 → ℝ} (hunit : probe ⬝ᵥ probe = 1)
    (horth : crossProduct (D.atom y) (D.atom z) ⬝ᵥ probe = 0) :
    (∃ d ∈ (({y, z} : Finset (Fin 6))ᶜ),
        0 < (D.atom d ⬝ᵥ crossProduct (D.atom y) (D.atom z)) * (D.atom d ⬝ᵥ probe))
      ∧ (∃ e ∈ (({y, z} : Finset (Fin 6))ᶜ),
        (D.atom e ⬝ᵥ crossProduct (D.atom y) (D.atom z)) * (D.atom e ⬝ᵥ probe) < 0) := by
  classical
  set nu : Fin 3 → ℝ := crossProduct (D.atom y) (D.atom z) with hnu
  have hprobeOrth : probe ⬝ᵥ nu = 0 := by rw [dotProduct_comm]; exact horth
  have hinside : ∀ c ∈ ({y, z} : Finset (Fin 6)),
      D.atom c ⬝ᵥ (crossNullForm nu probe *ᵥ D.atom c) = 0 := by
    intro c hc
    rcases Finset.mem_insert.mp hc with heq | heq
    · rw [heq, crossNullForm_apply, hnu, cross_dot_left]; ring
    · rw [Finset.mem_singleton.mp heq, crossNullForm_apply, hnu, cross_dot_right]; ring
  obtain ⟨⟨d, hdmem, hd⟩, ⟨e, hemem, he⟩⟩ :=
    traceless_quadric_straddle D hprimitive htie ({y, z} : Finset (Fin 6))
      (crossNullForm_transpose nu probe)
      (crossNullForm_ne_zero hprobeOrth hunit haxis)
      (crossNullForm_trace horth) hinside
  rw [crossNullForm_apply] at hd he
  exact ⟨⟨d, hdmem, by linarith⟩, ⟨e, hemem, by linarith⟩⟩

/-! ## Part 7 — the field contrast

The straddle is a `K1` law that the complex hinge witness cannot satisfy.  Every
dominator of `Gtz.complexHingeSixDesign` is `K1`
(`Gtz.complexHingeSix_every_dominator_isKOne`) and its live plane holds FIVE atoms
(`Gtz.card_livePlane_le_three_of_kOne` records the contrast), so all three outside
atoms of every dominator read the transverse axis at zero and no outside atom of the
witness is off the line pair at all. -/

/-- **WHERE THE FIELD ENTERS THE STRADDLE.**  Two clauses, packaged.

The first is the real law: a primitive `(6,3)` tie with a `K1` dominator has an
outside atom reading BOTH blind directions.  The second names the complex fact the
first cannot survive: the spike of `Gtz.complexHingeSixDesign` is orthogonal to the
five planar atoms, so the complex witness carries a line pair through all six of its
atoms and has no such outside atom. -/
theorem kOne_straddle_field_contrast :
    (∀ D : WeightedDesign 6 3, IsPrimitiveDesign D → IsTie D →
        ∀ x y z : Fin 6, ∀ w : Fin 3 → ℝ, w ⬝ᵥ w = 1 → D.atom x ⬝ᵥ w = 0 →
          (atomMatrix (D.atom y) + atomMatrix (D.atom z)) *ᵥ w = w →
          2 < leverageOf (D.atom y) + leverageOf (D.atom z) →
          ∃ d ∈ (({x, y, z} : Finset (Fin 6))ᶜ),
            (D.atom d ⬝ᵥ crossProduct (D.atom y) (D.atom z)) * (D.atom d ⬝ᵥ w) ≠ 0)
      ∧ (∀ label : Fin 6, label ≠ 5 →
          star (complexHingeSixAtom label) ⬝ᵥ complexHingeSixAtom 5 = 0) :=
  ⟨fun D hprimitive htie _x _y _z _w hunit hax hanchor hA =>
      kOne_exists_outside_crossNull_ne_zero D hprimitive htie hunit hax hanchor hA,
    fun label hlabel => complexHingeSixOrth label hlabel⟩

end Gtz
