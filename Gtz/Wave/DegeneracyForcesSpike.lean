/-
Copyright (c) 2026 Grigory Evko. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
# Degeneracy forces the spike

`Gtz.GenericDominatorSelectorSixThree` says that a primitive all-heavy `(6,3)`
tie has a dominating triple whose three inside pair minors are each positive.
Its contrapositive says that EVERY dominator of such a tie is degenerate.
`Gtz.noGenericDominator_anchorPackage` turns that contrapositive into one
anchored pair `{y, z}` with a blind third atom `x`.

This module prices the anchored package in the share currency, and it names the
one quantity that closes the selector.

## The exact share-defect law

`Gtz.kOne_transverse_parseval` reads the transverse axis `nu = g_y x g_z`, and
`Gtz.pairAnchor_bracket_master` expands the bracket of the blind atom.  Together
they give an IDENTITY, not an inequality:

  `Sum_{d outside} t_d (g_d . nu)^2 = A (1 - s_x) + t_x ((g_x.g_y)^2 + (g_x.g_z)^2)` ,

with `A = l_y + l_z - 1` the wedge of the anchored pair and `s_x = t_x l_x` the
share of the blind atom.  The landed `Gtz.anchored_outside_transverse_floor` is
this identity with the second term on the right dropped.  So the floor is sharp,
and its slack is exactly the coupling energy of the blind atom to the live pair.

## What the identity says

Divide by `A`, which is more than one at an anchored pair.  The share defect of
the BLIND atom is at most the outside transverse mass over the wedge:

  `1 - s_x <= (1 / A) Sum_{d outside} t_d (g_d . nu)^2` .

So the blind atom carries a share near one exactly when the three outside atoms
read the normal of the anchored plane weakly.  That is the mechanism, and it
matches the measurement: the escape to an all-degenerate dominator family drives
one atom to a share of one, and that atom is the blind one.

## The two named quantities

* **`Gtz.OutsideTransverseCeilingSixThree`** — a ceiling on the outside
  transverse mass, relative to the wedge.  This is the whole residual.
* **`Gtz.BlindShareCeilingSixThree`** — a ceiling on the share defect of a blind
  atom.  The identity turns the first into the second.

`Gtz.blindShareCeiling_of_outsideTransverseCeiling` is that step.

## The composition with the share floor

`Gtz.InsideShareFloorSixThree` (in `Gtz.Wave.SpikeQuantified`) gives a FLOOR on
the share defect of every inside atom of every dominator.  A ceiling below that
floor is a contradiction, and the contradiction IS the selector:

  `Gtz.genericDominatorSelectorSixThree_of_floor_of_ceiling` .

`Gtz.gtzWeighted_six_three_of_floor_of_ceiling` carries the same two inputs to
the cell, together with `Gtz.GenericStratumClosedSixThree`.

## The rigidity of the anchored pair

`Gtz.dotProduct_null_eq_zero_of_dominates_pairAnchor` says that the blind label
is not a choice.  At an anchored pair with the strict floor `2 < l_y + l_z`,
EVERY dominator that contains the pair has its third atom blind to the null
direction.  The determinant law `Gtz.pairAnchor_det_update` supplies the sign.

## Field

Every statement in this module holds over `C` as well.  The complex witness
`Gtz.complexHingeSixDesign` has no generic dominator and carries a share of
exactly one, so it SATISFIES both ceilings.  The realness lives in the FLOOR,
which the complex witness breaks, and not here.
-/
import Gtz.Wave.SelectorAttack
import Gtz.Wave.SpikeQuantified

namespace Gtz

open Matrix

variable {m : ℕ}

/-! ## The exact share-defect law at an anchored pair -/

/-- **THE OUTSIDE TRANSVERSE IDENTITY.**  Let `{y, z}` be an anchored pair with
unit null direction `w`, and let `x` be blind to `w`.  Then the weighted reading
of the transverse axis `g_y x g_z` by the three outside atoms is the wedge times
the share defect of the blind atom, plus the coupling energy of the blind atom to
the live pair.

This is an identity.  The landed `Gtz.anchored_outside_transverse_floor` is the
same statement with the last term dropped, so that floor is sharp and its slack
is named here. -/
theorem anchored_outside_transverse_identity (D : WeightedDesign m 3)
    {x y z : Fin m} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    {w : Fin 3 → ℝ} (hunit : w ⬝ᵥ w = 1) (hax : D.atom x ⬝ᵥ w = 0)
    (hanchor : (atomMatrix (D.atom y) + atomMatrix (D.atom z)) *ᵥ w = w) :
    ∑ d ∈ (({x, y, z} : Finset (Fin m))ᶜ),
        D.weight d * (D.atom d ⬝ᵥ crossProduct (D.atom y) (D.atom z)) ^ 2
      = (leverageOf (D.atom y) + leverageOf (D.atom z) - 1) * (1 - atomShare D x)
        + D.weight x * ((D.atom x ⬝ᵥ D.atom y) ^ 2 + (D.atom x ⬝ᵥ D.atom z) ^ 2) := by
  have hpar := kOne_transverse_parseval D hxy hxz hyz hunit hanchor
  have hmaster := pairAnchor_bracket_master hanchor hunit hax
  simp only [atomBracket] at hpar
  rw [hmaster] at hpar
  simp only [atomShare]
  linear_combination hpar

/-- **THE SHARE DEFECT OF THE BLIND ATOM IS AT MOST THE OUTSIDE TRANSVERSE MASS.**
The coupling term of the identity is nonnegative, so it may be dropped.

REDUNDANT WITH THE LANDED FLOOR.  The conclusion is identical to
`Gtz.anchored_outside_transverse_floor`, and the blind reading `hax` goes
unused there.  `Gtz.wedge_mul_one_sub_atomShare_le_outside_transverse_of_floor`
derives this statement from that floor in one application. -/
theorem wedge_mul_one_sub_atomShare_le_outside_transverse (D : WeightedDesign m 3)
    {x y z : Fin m} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    {w : Fin 3 → ℝ} (hunit : w ⬝ᵥ w = 1) (hax : D.atom x ⬝ᵥ w = 0)
    (hanchor : (atomMatrix (D.atom y) + atomMatrix (D.atom z)) *ᵥ w = w) :
    (leverageOf (D.atom y) + leverageOf (D.atom z) - 1) * (1 - atomShare D x)
      ≤ ∑ d ∈ (({x, y, z} : Finset (Fin m))ᶜ),
          D.weight d * (D.atom d ⬝ᵥ crossProduct (D.atom y) (D.atom z)) ^ 2 := by
  have hid := anchored_outside_transverse_identity D hxy hxz hyz hunit hax hanchor
  have hslack : 0 ≤ D.weight x * ((D.atom x ⬝ᵥ D.atom y) ^ 2 + (D.atom x ⬝ᵥ D.atom z) ^ 2) :=
    mul_nonneg (le_of_lt (D.weight_pos x)) (by positivity)
  linarith

/-- **THE COUPLING ENERGY IS THE SLACK.**  The landed floor
`Gtz.anchored_outside_transverse_floor` misses the outside transverse mass by
exactly the weighted coupling energy of the blind atom to the live pair. -/
theorem outside_transverse_sub_wedge_mul_shareDefect (D : WeightedDesign m 3)
    {x y z : Fin m} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    {w : Fin 3 → ℝ} (hunit : w ⬝ᵥ w = 1) (hax : D.atom x ⬝ᵥ w = 0)
    (hanchor : (atomMatrix (D.atom y) + atomMatrix (D.atom z)) *ᵥ w = w) :
    (∑ d ∈ (({x, y, z} : Finset (Fin m))ᶜ),
        D.weight d * (D.atom d ⬝ᵥ crossProduct (D.atom y) (D.atom z)) ^ 2)
        - (leverageOf (D.atom y) + leverageOf (D.atom z) - 1) * (1 - atomShare D x)
      = D.weight x * ((D.atom x ⬝ᵥ D.atom y) ^ 2 + (D.atom x ⬝ᵥ D.atom z) ^ 2) := by
  have hid := anchored_outside_transverse_identity D hxy hxz hyz hunit hax hanchor
  linarith

/-- **THE SHARE OF THE BLIND ATOM, IN BRACKET COORDINATES.**  The wedge times the
share of the blind atom is its weight times the squared bracket of the triple,
plus its coupling energy to the live pair. -/
theorem wedge_mul_atomShare_blind (D : WeightedDesign m 3)
    {x y z : Fin m}
    {w : Fin 3 → ℝ} (hunit : w ⬝ᵥ w = 1) (hax : D.atom x ⬝ᵥ w = 0)
    (hanchor : (atomMatrix (D.atom y) + atomMatrix (D.atom z)) *ᵥ w = w) :
    (leverageOf (D.atom y) + leverageOf (D.atom z) - 1) * atomShare D x
      = D.weight x * (atomBracket D x y z ^ 2
          + (D.atom x ⬝ᵥ D.atom y) ^ 2 + (D.atom x ⬝ᵥ D.atom z) ^ 2) := by
  have hmaster := pairAnchor_bracket_master hanchor hunit hax
  simp only [atomShare, atomBracket]
  linear_combination -D.weight x * hmaster

/-- **THE RESIDUAL HAS A SECOND FACE.**  A ceiling on the outside transverse mass
is the same statement as a floor on the weighted squared bracket of the blind
atom.  The transverse Parseval ledger splits the wedge between the two. -/
theorem outside_transverse_le_iff_bracket_mass_ge (D : WeightedDesign m 3)
    {x y z : Fin m} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    {w : Fin 3 → ℝ} (hunit : w ⬝ᵥ w = 1)
    (hanchor : (atomMatrix (D.atom y) + atomMatrix (D.atom z)) *ᵥ w = w)
    (level : ℝ) :
    (∑ d ∈ (({x, y, z} : Finset (Fin m))ᶜ),
        D.weight d * (D.atom d ⬝ᵥ crossProduct (D.atom y) (D.atom z)) ^ 2
      ≤ (leverageOf (D.atom y) + leverageOf (D.atom z) - 1) * level)
      ↔ (leverageOf (D.atom y) + leverageOf (D.atom z) - 1) * (1 - level)
          ≤ D.weight x * atomBracket D x y z ^ 2 := by
  have hpar := kOne_transverse_parseval D hxy hxz hyz hunit hanchor
  constructor <;> intro h <;> nlinarith [hpar, h]

/-! ## The blind label is not a choice -/

/-- **THE ANCHORED PAIR PICKS THE BLIND ATOM.**  At an anchored pair `{y, z}`
with the strict floor `2 < l_y + l_z`, every dominating triple that contains the
pair has its third atom blind to the null direction.

The determinant law `Gtz.pairAnchor_det_update` gives the value
`-(l_y + l_z - 2) (g_d . w)^2` for the gap determinant.  Domination makes that
determinant nonnegative, and the strict floor makes the first factor positive. -/
theorem dotProduct_null_eq_zero_of_dominates_pairAnchor (D : WeightedDesign m 3)
    {y z d : Fin m} (hdy : d ≠ y) (hdz : d ≠ z) (hyz : y ≠ z)
    {w : Fin 3 → ℝ} (hunit : w ⬝ᵥ w = 1)
    (hanchor : (atomMatrix (D.atom y) + atomMatrix (D.atom z)) *ᵥ w = w)
    (hA : 2 < leverageOf (D.atom y) + leverageOf (D.atom z))
    (hdominates : Dominates D ({d, y, z} : Finset (Fin m))) :
    D.atom d ⬝ᵥ w = 0 := by
  have hsum := subsetSum_triple_eq_add D hdy hdz hyz
  rw [Dominates, hsum] at hdominates
  have hshape :
      atomMatrix (D.atom d) + atomMatrix (D.atom y) + atomMatrix (D.atom z) - 1
        = atomMatrix (D.atom y) + atomMatrix (D.atom z) + atomMatrix (D.atom d) - 1 := by
    abel
  rw [hshape] at hdominates
  have hdet := hdominates.det_nonneg
  rw [pairAnchor_det_update (D.atom y) (D.atom z) (D.atom d) w hanchor hunit] at hdet
  have hsq : (D.atom d ⬝ᵥ w) ^ 2 ≤ 0 := by nlinarith [sq_nonneg (D.atom d ⬝ᵥ w)]
  have hzero : (D.atom d ⬝ᵥ w) ^ 2 = 0 := le_antisymm hsq (sq_nonneg _)
  exact sq_eq_zero_iff.mp hzero

/-! ## The two ceilings -/

/-- **THE RESIDUAL.**  A ceiling on the outside transverse mass of an anchored
pair, measured against the wedge `l_y + l_z - 1` and against a weight floor.

This is the only quantity the bridge still needs.  The measurement says that the
mass falls to zero as the dominator family becomes all-degenerate, and that the
outside atoms then lie in the plane of the anchored pair. -/
def OutsideTransverseCeilingSixThree (ceiling : ℝ → ℝ) : Prop :=
  ∀ D : WeightedDesign 6 3, IsTie D → IsPrimitiveDesign D → AllHeavy D →
    ∀ (x y z : Fin 6) (w : Fin 3 → ℝ), x ≠ y → x ≠ z → y ≠ z →
      Dominates D ({x, y, z} : Finset (Fin 6)) →
      w ⬝ᵥ w = 1 → D.atom x ⬝ᵥ w = 0 →
      (atomMatrix (D.atom y) + atomMatrix (D.atom z)) *ᵥ w = w →
      ∀ tau : ℝ, 0 < tau → (∀ c : Fin 6, tau ≤ D.weight c) →
        ∑ d ∈ (({x, y, z} : Finset (Fin 6))ᶜ),
            D.weight d * (D.atom d ⬝ᵥ crossProduct (D.atom y) (D.atom z)) ^ 2
          ≤ (leverageOf (D.atom y) + leverageOf (D.atom z) - 1) * ceiling tau

/-- **THE BRIDGE.**  At a primitive all-heavy `(6,3)` tie whose every dominator
is degenerate, some dominator carries an atom whose share defect is at most
`ceiling tau`, for every weight floor `tau`.

This is the statement that turns a share FLOOR into the selector.  A floor above
the ceiling leaves the hypothesis unsatisfiable, and the hypothesis is exactly
the negation of `Gtz.HasGenericDominator`. -/
def BlindShareCeilingSixThree (ceiling : ℝ → ℝ) : Prop :=
  ∀ D : WeightedDesign 6 3, IsTie D → IsPrimitiveDesign D → AllHeavy D →
    ¬ HasGenericDominator D →
    ∀ tau : ℝ, 0 < tau → (∀ c : Fin 6, tau ≤ D.weight c) →
      ∃ x y z : Fin 6, x ≠ y ∧ x ≠ z ∧ y ≠ z
        ∧ Dominates D ({x, y, z} : Finset (Fin 6))
        ∧ 1 - atomShare D x ≤ ceiling tau

/-- **THE IDENTITY DELIVERS THE BRIDGE.**  A ceiling on the outside transverse
mass is a ceiling on the share defect of the blind atom.

The anchor package supplies the anchored pair, the blind atom and the strict
floor `2 < l_y + l_z`.  The identity divides the mass by the wedge, which the
strict floor keeps above one. -/
theorem blindShareCeiling_of_outsideTransverseCeiling {ceiling : ℝ → ℝ}
    (houter : OutsideTransverseCeilingSixThree ceiling) :
    BlindShareCeilingSixThree ceiling := by
  intro D htie hprimitive hheavy hno tau htau hfloor
  obtain ⟨x, y, z, w, hxy, hxz, hyz, hdominates, _hminor, hunit, hax, hanchor, hA⟩ :=
    noGenericDominator_anchorPackage D htie hheavy hno
  refine ⟨x, y, z, hxy, hxz, hyz, hdominates, ?_⟩
  have hmass :=
    houter D htie hprimitive hheavy x y z w hxy hxz hyz hdominates hunit hax hanchor tau
      htau hfloor
  have hid :=
    wedge_mul_one_sub_atomShare_le_outside_transverse D hxy hxz hyz hunit hax hanchor
  have hwedge : 1 < leverageOf (D.atom y) + leverageOf (D.atom z) - 1 := by linarith
  have hstep :
      (leverageOf (D.atom y) + leverageOf (D.atom z) - 1) * (1 - atomShare D x)
        ≤ (leverageOf (D.atom y) + leverageOf (D.atom z) - 1) * ceiling tau :=
    le_trans hid hmass
  exact le_of_mul_le_mul_left hstep (by linarith)

/-! ## Every design carries a positive weight floor -/

/-- **THE WEIGHT FLOOR EXISTS.**  The six weights are positive and finite in
number, so the least of them is a positive floor. -/
theorem exists_pos_weight_floor_sixThree (D : WeightedDesign 6 3) :
    ∃ tau : ℝ, 0 < tau ∧ ∀ c : Fin 6, tau ≤ D.weight c := by
  classical
  obtain ⟨c0, -, hmin⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (Fin 6)) D.weight ⟨0, Finset.mem_univ 0⟩
  exact ⟨D.weight c0, D.weight_pos c0, fun c => hmin c (Finset.mem_univ c)⟩

/-! ## The selector, from a floor and a ceiling -/

/-- **THE FLOOR AND THE CEILING CLOSE THE SELECTOR.**  A share floor that stays
strictly above the blind-share ceiling makes an all-degenerate dominator family
impossible.  That is `Gtz.GenericDominatorSelectorSixThree`. -/
theorem genericDominatorSelectorSixThree_of_floor_of_ceiling
    {floorBound ceiling : ℝ → ℝ}
    (hstrict : ∀ tau : ℝ, 0 < tau → ceiling tau < floorBound tau)
    (hfloor : InsideShareFloorSixThree floorBound)
    (hceiling : BlindShareCeilingSixThree ceiling) :
    GenericDominatorSelectorSixThree := by
  intro D htie hprimitive hheavy
  by_contra hno
  obtain ⟨tau, htau, hweight⟩ := exists_pos_weight_floor_sixThree D
  obtain ⟨x, y, z, hxy, hxz, hyz, hdominates, hup⟩ :=
    hceiling D htie hprimitive hheavy hno tau htau hweight
  have hcard : ({x, y, z} : Finset (Fin 6)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]),
      Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton]
  have hmem : x ∈ ({x, y, z} : Finset (Fin 6)) := by simp
  have hlow :=
    hfloor D htie hprimitive ({x, y, z} : Finset (Fin 6)) hcard hdominates x hmem tau htau
      hweight
  have hgap := hstrict tau htau
  linarith

/-- **THE LINEAR JOIN.**  A share floor of linear shape `tau -> slope * tau` closes
the selector against any ceiling that stays below that line.

The sibling lane discharges `Gtz.InsideShareFloorSixThree` with the slope `5/11`.
So the residual target is explicit: at every anchored dominator of a primitive
all-heavy `(6,3)` tie with weight floor `tau`, the outside transverse mass must
stay below `(5/11) * tau * (l_y + l_z - 1)`. -/
theorem genericDominatorSelectorSixThree_of_linearFloor_of_ceiling
    {slope : ℝ} {ceiling : ℝ → ℝ}
    (hfloor : InsideShareFloorSixThree (fun tau => slope * tau))
    (hstrict : ∀ tau : ℝ, 0 < tau → ceiling tau < slope * tau)
    (hceiling : BlindShareCeilingSixThree ceiling) :
    GenericDominatorSelectorSixThree :=
  genericDominatorSelectorSixThree_of_floor_of_ceiling hstrict hfloor hceiling

/-- **THE RESIDUAL, IN ONE LINE.**  A linear share floor of slope `slope`, a
ceiling of that same shape but a smaller slope on the outside transverse mass,
and the generic stratum close the cell. -/
theorem gtzWeighted_six_three_of_linearFloor_of_linearOuterCeiling
    {slope rate : ℝ} (hrate : rate < slope)
    (hfloor : InsideShareFloorSixThree (fun tau => slope * tau))
    (houter : OutsideTransverseCeilingSixThree (fun tau => rate * tau))
    (hgeneric : GenericStratumClosedSixThree) :
    GtzWeighted 6 3 := by
  refine gtzWeighted_six_three_of_generic_of_selector ?_ hgeneric
  refine genericDominatorSelectorSixThree_of_linearFloor_of_ceiling hfloor ?_
    (blindShareCeiling_of_outsideTransverseCeiling houter)
  intro tau htau
  exact (mul_lt_mul_of_pos_right hrate htau)

/-- **THE CELL, FROM A FLOOR, A CEILING AND THE GENERIC STRATUM.** -/
theorem gtzWeighted_six_three_of_floor_of_ceiling
    {floorBound ceiling : ℝ → ℝ}
    (hstrict : ∀ tau : ℝ, 0 < tau → ceiling tau < floorBound tau)
    (hfloor : InsideShareFloorSixThree floorBound)
    (hceiling : BlindShareCeilingSixThree ceiling)
    (hgeneric : GenericStratumClosedSixThree) :
    GtzWeighted 6 3 :=
  gtzWeighted_six_three_of_generic_of_selector
    (genericDominatorSelectorSixThree_of_floor_of_ceiling hstrict hfloor hceiling) hgeneric

/-- **THE WHOLE BRIDGE IN ONE STEP.**  The residual ceiling on the outside
transverse mass, a share floor above it, and the generic stratum close the cell. -/
theorem gtzWeighted_six_three_of_floor_of_outsideTransverseCeiling
    {floorBound ceiling : ℝ → ℝ}
    (hstrict : ∀ tau : ℝ, 0 < tau → ceiling tau < floorBound tau)
    (hfloor : InsideShareFloorSixThree floorBound)
    (houter : OutsideTransverseCeilingSixThree ceiling)
    (hgeneric : GenericStratumClosedSixThree) :
    GtzWeighted 6 3 :=
  gtzWeighted_six_three_of_floor_of_ceiling hstrict hfloor
    (blindShareCeiling_of_outsideTransverseCeiling houter) hgeneric

end Gtz
