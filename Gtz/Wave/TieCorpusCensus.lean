/-
Copyright (c) 2026 Grigory Evko. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Gtz.Wave.StratumCensusFixtures
import Gtz.Wave.TieAtomRepeatRefutation
import Gtz.Wave.WiringWitnessFamily
import Gtz.Ties.NonUniformLeverageTie
import Gtz.Quantitative.GlobalMinimumRankThree
import Gtz.Wave.DiamondStratumCensus
import Gtz.Wave.FixtureDebts
import Gtz.Quantitative.UniformWeightTie
import Gtz.Design.EqualityLocus

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

/-!
# The dominator type of the owned ties

`Gtz.not_hasKOneDominator_of_forall_pairGapMinor_ne_zero` reads the dominator
type of a design off its pair minors alone, and needs no dominating set.  This
module runs that shortcut over the tie fixtures the repository owns.

Each fixture needs only its leverage table and its squared pairing table.  The
minor does not vanish on the diagonal either, because at leverage `l` it takes
the value one less twice `l`, and all-heavy keeps that away from zero.  So the
non-vanishing carries no distinctness hypothesis.
-/

namespace Gtz

open Matrix Finset

/-! ## The antipodal tetrahedron -/

/-- Every atom of the antipodal tetrahedron carries leverage three. -/
theorem antipodalTetraDesign_leverage (label : Fin 6) :
    leverageOf (antipodalTetraDesign.atom label) = 3 := by
  fin_cases label <;>
    norm_num [leverageOf, Fin.sum_univ_three, antipodalTetraDesign, antipodalTetraAtom,
      Matrix.cons_val_two]

/-- The antipodal tetrahedron is all-heavy. -/
theorem antipodalTetraDesign_allHeavy : AllHeavy antipodalTetraDesign := by
  intro label
  rw [antipodalTetraDesign_leverage]
  norm_num

/-- **NO PAIR MINOR OF THE ANTIPODAL TETRAHEDRON VANISHES.**  Every atom is a
sign vector, so every pairing is odd and every squared pairing is nine or one.
Against leverage three the two minor values are minus five and three. -/
theorem antipodalTetraDesign_pairGapMinor_ne_zero (x y : Fin 6) :
    pairGapMinor (antipodalTetraDesign.atom x) (antipodalTetraDesign.atom y) ≠ 0 := by
  fin_cases x <;> fin_cases y <;>
    norm_num [pairGapMinor, leverageOf, dotProduct, Fin.sum_univ_three,
      antipodalTetraDesign, antipodalTetraAtom, Matrix.cons_val_two]

/-- **THE ANTIPODAL TETRAHEDRON HAS NO `K1` DOMINATOR.** -/
theorem not_hasKOneDominator_antipodalTetraDesign :
    ¬ HasKOneDominator antipodalTetraDesign :=
  not_hasKOneDominator_of_forall_pairGapMinor_ne_zero antipodalTetraDesign
    fun x y _ => antipodalTetraDesign_pairGapMinor_ne_zero x y

/-- **AND NO CORNER DOMINATOR.**  At every dominating triple two of the three
inside pair minors are strictly positive. -/
theorem antipodalTetraDesign_two_pairGapMinor_pos {x y z : Fin 6}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hdom : Dominates antipodalTetraDesign ({x, y, z} : Finset (Fin 6))) :
    (0 < pairGapMinor (antipodalTetraDesign.atom x) (antipodalTetraDesign.atom y)
        ∧ 0 < pairGapMinor (antipodalTetraDesign.atom x) (antipodalTetraDesign.atom z))
      ∨ (0 < pairGapMinor (antipodalTetraDesign.atom x) (antipodalTetraDesign.atom y)
        ∧ 0 < pairGapMinor (antipodalTetraDesign.atom y) (antipodalTetraDesign.atom z))
      ∨ (0 < pairGapMinor (antipodalTetraDesign.atom x) (antipodalTetraDesign.atom z)
        ∧ 0 < pairGapMinor (antipodalTetraDesign.atom y) (antipodalTetraDesign.atom z)) :=
  two_pairGapMinor_pos_of_forall_ne_zero antipodalTetraDesign antipodalTetraDesign_allHeavy
    (fun x y _ => antipodalTetraDesign_pairGapMinor_ne_zero x y) hxy hxz hyz hdom

/-! ## The saturated frame at the threshold cell -/

/-- The threshold cell is all-heavy.  `Gtz.cellTieDesign_sixThree_allHeavy` gives
the weak reading, and `Gtz.AllHeavy` asks for the strict one. -/
theorem cellTieDesign_sixThree_isAllHeavy : AllHeavy cellTieDesign_sixThree := by
  intro label
  rw [cellTieDesign_sixThree_leverage]
  norm_num

/-- **NO PAIR MINOR OF THE THRESHOLD CELL VANISHES.**  Every leverage is three.
Two labels on one vertex carry the same atom, and the squared pairing is nine.
Two labels on different vertices pair to a unit, and the squared pairing is one.
The two minor values are minus five and three. -/
theorem cellTieDesign_sixThree_pairGapMinor_ne_zero (x y : Fin 6) :
    pairGapMinor (cellTieDesign_sixThree.atom x) (cellTieDesign_sixThree.atom y) ≠ 0 := by
  have hlevX := cellTieDesign_sixThree_leverage x
  have hlevY := cellTieDesign_sixThree_leverage y
  have hatomX : cellTieDesign_sixThree.atom x
      = saturatedFrameVector 3 (saturatedVertexOf 3 2 x) := rfl
  have hatomY : cellTieDesign_sixThree.atom y
      = saturatedFrameVector 3 (saturatedVertexOf 3 2 y) := rfl
  rw [pairGapMinor, hlevX, hlevY]
  by_cases hsame : saturatedVertexOf 3 2 x = saturatedVertexOf 3 2 y
  · have hdot : cellTieDesign_sixThree.atom x ⬝ᵥ cellTieDesign_sixThree.atom y = 3 := by
      rw [hatomX, hatomY, hsame]
      have := saturatedFrameVector_dot_self (rank := 3) (by norm_num)
        (saturatedVertexOf 3 2 y)
      rw [this]
      norm_num
    rw [hdot]
    norm_num
  · have hsq : (cellTieDesign_sixThree.atom x ⬝ᵥ cellTieDesign_sixThree.atom y) ^ 2 = 1 := by
      rw [hatomX, hatomY]
      exact saturatedFrameVector_dot_ne_sq (rank := 3) (by norm_num) _ _ hsame
    rw [hsq]
    norm_num

/-- **THE THRESHOLD CELL HAS NO `K1` DOMINATOR.** -/
theorem not_hasKOneDominator_cellTieDesign_sixThree :
    ¬ HasKOneDominator cellTieDesign_sixThree :=
  not_hasKOneDominator_of_forall_pairGapMinor_ne_zero cellTieDesign_sixThree
    fun x y _ => cellTieDesign_sixThree_pairGapMinor_ne_zero x y

/-- **AND NO CORNER DOMINATOR.** -/
theorem cellTieDesign_sixThree_two_pairGapMinor_pos {x y z : Fin 6}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hdom : Dominates cellTieDesign_sixThree ({x, y, z} : Finset (Fin 6))) :
    (0 < pairGapMinor (cellTieDesign_sixThree.atom x) (cellTieDesign_sixThree.atom y)
        ∧ 0 < pairGapMinor (cellTieDesign_sixThree.atom x) (cellTieDesign_sixThree.atom z))
      ∨ (0 < pairGapMinor (cellTieDesign_sixThree.atom x) (cellTieDesign_sixThree.atom y)
        ∧ 0 < pairGapMinor (cellTieDesign_sixThree.atom y) (cellTieDesign_sixThree.atom z))
      ∨ (0 < pairGapMinor (cellTieDesign_sixThree.atom x) (cellTieDesign_sixThree.atom z)
        ∧ 0 < pairGapMinor (cellTieDesign_sixThree.atom y) (cellTieDesign_sixThree.atom z)) :=
  two_pairGapMinor_pos_of_forall_ne_zero cellTieDesign_sixThree
    cellTieDesign_sixThree_isAllHeavy
    (fun x y _ => cellTieDesign_sixThree_pairGapMinor_ne_zero x y) hxy hxz hyz hdom

/-! ## The non-uniform leverage fixture -/

/-- The non-uniform leverage fixture is all-heavy.  Three atoms read `19/3` and
three read `4/3`. -/
theorem nonUniformLeverageTieDesign_allHeavy : AllHeavy nonUniformLeverageTieDesign := by
  intro label
  rw [nonUniformLeverageTieDesign_leverage]
  split <;> norm_num

/-- **NO PAIR MINOR OF THE NON-UNIFORM FIXTURE VANISHES.**  The leverages are
`19/3` and `4/3`, so the minor takes five values.  Off the diagonal they are
`64/3` between heavy atoms, `4/3` between a heavy atom and a light one, and
`-5/3` between light atoms.  On the diagonal they are `-35/3` at a heavy atom
and `-5/3` at a light one, because the three light atoms are equal. -/
theorem nonUniformLeverageTieDesign_pairGapMinor_ne_zero (x y : Fin 6) :
    pairGapMinor (nonUniformLeverageTieDesign.atom x)
      (nonUniformLeverageTieDesign.atom y) ≠ 0 := by
  fin_cases x <;> fin_cases y <;>
    norm_num [pairGapMinor, leverageOf, dotProduct, Fin.sum_univ_three,
      nonUniformLeverageTieDesign, nonUniformLeverageTieAtom, Matrix.cons_val_two]

/-- **THE NON-UNIFORM FIXTURE HAS NO `K1` DOMINATOR.** -/
theorem not_hasKOneDominator_nonUniformLeverageTieDesign :
    ¬ HasKOneDominator nonUniformLeverageTieDesign :=
  not_hasKOneDominator_of_forall_pairGapMinor_ne_zero nonUniformLeverageTieDesign
    fun x y _ => nonUniformLeverageTieDesign_pairGapMinor_ne_zero x y

/-- **AND NO CORNER DOMINATOR.** -/
theorem nonUniformLeverageTieDesign_two_pairGapMinor_pos {x y z : Fin 6}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hdom : Dominates nonUniformLeverageTieDesign ({x, y, z} : Finset (Fin 6))) :
    (0 < pairGapMinor (nonUniformLeverageTieDesign.atom x)
          (nonUniformLeverageTieDesign.atom y)
        ∧ 0 < pairGapMinor (nonUniformLeverageTieDesign.atom x)
          (nonUniformLeverageTieDesign.atom z))
      ∨ (0 < pairGapMinor (nonUniformLeverageTieDesign.atom x)
          (nonUniformLeverageTieDesign.atom y)
        ∧ 0 < pairGapMinor (nonUniformLeverageTieDesign.atom y)
          (nonUniformLeverageTieDesign.atom z))
      ∨ (0 < pairGapMinor (nonUniformLeverageTieDesign.atom x)
          (nonUniformLeverageTieDesign.atom z)
        ∧ 0 < pairGapMinor (nonUniformLeverageTieDesign.atom y)
          (nonUniformLeverageTieDesign.atom z)) :=
  two_pairGapMinor_pos_of_forall_ne_zero nonUniformLeverageTieDesign
    nonUniformLeverageTieDesign_allHeavy
    (fun x y _ => nonUniformLeverageTieDesign_pairGapMinor_ne_zero x y) hxy hxz hyz hdom

/-! ## The padded tetrahedron, at every padding -/

/-- Every atom of the padded tetrahedron carries leverage three. -/
theorem paddedTetraDesign_leverage (extra : ℕ) (label : Fin (3 + (extra + 1))) :
    leverageOf ((paddedTetraDesign extra).atom label) = 3 := by
  rw [leverageOf_eq_dotProduct, paddedTetraDesign_atom, tetraAtom_dot_self]

/-- The padded tetrahedron is all-heavy. -/
theorem paddedTetraDesign_allHeavy (extra : ℕ) : AllHeavy (paddedTetraDesign extra) := by
  intro label
  rw [paddedTetraDesign_leverage]
  norm_num

/-- **NO PAIR MINOR OF THE PADDED TETRAHEDRON VANISHES, AT ANY PADDING.**  Every
leverage is three.  Two labels on one vertex carry the same atom and pair to
three, and two labels on different vertices pair to a unit.  The two minor
values are minus five and three. -/
theorem paddedTetraDesign_pairGapMinor_ne_zero (extra : ℕ)
    (x y : Fin (3 + (extra + 1))) :
    pairGapMinor ((paddedTetraDesign extra).atom x)
      ((paddedTetraDesign extra).atom y) ≠ 0 := by
  rw [pairGapMinor, paddedTetraDesign_leverage, paddedTetraDesign_leverage,
    paddedTetraDesign_atom, paddedTetraDesign_atom]
  by_cases hsame : paddedTetraVertex extra x = paddedTetraVertex extra y
  · rw [hsame, tetraAtom_dot_self]
    norm_num
  · rw [tetraAtom_dot_sq_of_ne hsame]
    norm_num

/-- **THE PADDED TETRAHEDRON HAS NO `K1` DOMINATOR.** -/
theorem not_hasKOneDominator_paddedTetraDesign (extra : ℕ) :
    ¬ HasKOneDominator (paddedTetraDesign extra) :=
  not_hasKOneDominator_of_forall_pairGapMinor_ne_zero (paddedTetraDesign extra)
    fun x y _ => paddedTetraDesign_pairGapMinor_ne_zero extra x y

/-- **AND NO CORNER DOMINATOR.** -/
theorem paddedTetraDesign_two_pairGapMinor_pos (extra : ℕ)
    {x y z : Fin (3 + (extra + 1))} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hdom : Dominates (paddedTetraDesign extra) ({x, y, z} : Finset (Fin (3 + (extra + 1))))) :
    (0 < pairGapMinor ((paddedTetraDesign extra).atom x) ((paddedTetraDesign extra).atom y)
        ∧ 0 < pairGapMinor ((paddedTetraDesign extra).atom x)
          ((paddedTetraDesign extra).atom z))
      ∨ (0 < pairGapMinor ((paddedTetraDesign extra).atom x)
          ((paddedTetraDesign extra).atom y)
        ∧ 0 < pairGapMinor ((paddedTetraDesign extra).atom y)
          ((paddedTetraDesign extra).atom z))
      ∨ (0 < pairGapMinor ((paddedTetraDesign extra).atom x)
          ((paddedTetraDesign extra).atom z)
        ∧ 0 < pairGapMinor ((paddedTetraDesign extra).atom y)
          ((paddedTetraDesign extra).atom z)) :=
  two_pairGapMinor_pos_of_forall_ne_zero (paddedTetraDesign extra)
    (paddedTetraDesign_allHeavy extra)
    (fun x y _ => paddedTetraDesign_pairGapMinor_ne_zero extra x y) hxy hxz hyz hdom

/-! ## The split diamond -/

/-- **NO PAIR MINOR OF THE SPLIT DIAMOND VANISHES.**  Its six atoms are the
diamond's five with the spine repeated, so every pair minor is one of the
diamond's own. -/
theorem sixSplitDiamondDesign_pairGapMinor_ne_zero (x y : Fin 6) :
    pairGapMinor (sixSplitDiamondDesign.atom x) (sixSplitDiamondDesign.atom y) ≠ 0 := by
  rw [sixSplitDiamondDesign_atom_eq, sixSplitDiamondDesign_atom_eq]
  exact diamondDesign_pairGapMinor_ne_zero _ _

/-- **THE SPLIT DIAMOND HAS NO `K1` DOMINATOR.** -/
theorem not_hasKOneDominator_sixSplitDiamondDesign :
    ¬ HasKOneDominator sixSplitDiamondDesign :=
  not_hasKOneDominator_of_forall_pairGapMinor_ne_zero sixSplitDiamondDesign
    fun x y _ => sixSplitDiamondDesign_pairGapMinor_ne_zero x y

/-- **AND NO CORNER DOMINATOR.** -/
theorem sixSplitDiamondDesign_two_pairGapMinor_pos {x y z : Fin 6}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hdom : Dominates sixSplitDiamondDesign ({x, y, z} : Finset (Fin 6))) :
    (0 < pairGapMinor (sixSplitDiamondDesign.atom x) (sixSplitDiamondDesign.atom y)
        ∧ 0 < pairGapMinor (sixSplitDiamondDesign.atom x) (sixSplitDiamondDesign.atom z))
      ∨ (0 < pairGapMinor (sixSplitDiamondDesign.atom x) (sixSplitDiamondDesign.atom y)
        ∧ 0 < pairGapMinor (sixSplitDiamondDesign.atom y) (sixSplitDiamondDesign.atom z))
      ∨ (0 < pairGapMinor (sixSplitDiamondDesign.atom x) (sixSplitDiamondDesign.atom z)
        ∧ 0 < pairGapMinor (sixSplitDiamondDesign.atom y) (sixSplitDiamondDesign.atom z)) :=
  two_pairGapMinor_pos_of_forall_ne_zero sixSplitDiamondDesign
    sixSplitDiamondDesign_allHeavy
    (fun x y _ => sixSplitDiamondDesign_pairGapMinor_ne_zero x y) hxy hxz hyz hdom

/-! ## The uniform-weight tie -/

/-- **NO PAIR MINOR OF THE UNIFORM-WEIGHT TIE VANISHES.**  The leverages are
`5/3` at the two apex copies and `11/3` at the four rim atoms.  Every pairing is
rational or a rational multiple of the square root of ten, so every squared
pairing is rational.  Off the diagonal the minor reads `-7/3` between the apex
copies, `2/3` between an apex copy and a rim atom, and `5/3` or `20/3` between
rim atoms.  On the diagonal it reads `-7/3` at an apex copy and `-19/3` at a rim
atom. -/
theorem uniformTieDesign_pairGapMinor_ne_zero (x y : Fin 6) :
    pairGapMinor (uniformTieDesign.atom x) (uniformTieDesign.atom y) ≠ 0 := by
  fin_cases x <;> fin_cases y
  all_goals
    simp [uniformTieDesign_atom, uniformTieClassOf, pairGapMinor, leverageOf,
      dotProduct, Fin.sum_univ_three, uniformTieParentAtom]
  all_goals ring_nf
  all_goals
    norm_num [uniformTieApexLength_sq, uniformTieRimAxial_sq,
      uniformTieApexLength_mul_self, uniformTieRimAxial_mul_self]

/-- **THE UNIFORM-WEIGHT TIE HAS NO `K1` DOMINATOR.** -/
theorem not_hasKOneDominator_uniformTieDesign :
    ¬ HasKOneDominator uniformTieDesign :=
  not_hasKOneDominator_of_forall_pairGapMinor_ne_zero uniformTieDesign
    fun x y _ => uniformTieDesign_pairGapMinor_ne_zero x y

/-- **AND NO CORNER DOMINATOR.** -/
theorem uniformTieDesign_two_pairGapMinor_pos {x y z : Fin 6}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hdom : Dominates uniformTieDesign ({x, y, z} : Finset (Fin 6))) :
    (0 < pairGapMinor (uniformTieDesign.atom x) (uniformTieDesign.atom y)
        ∧ 0 < pairGapMinor (uniformTieDesign.atom x) (uniformTieDesign.atom z))
      ∨ (0 < pairGapMinor (uniformTieDesign.atom x) (uniformTieDesign.atom y)
        ∧ 0 < pairGapMinor (uniformTieDesign.atom y) (uniformTieDesign.atom z))
      ∨ (0 < pairGapMinor (uniformTieDesign.atom x) (uniformTieDesign.atom z)
        ∧ 0 < pairGapMinor (uniformTieDesign.atom y) (uniformTieDesign.atom z)) :=
  two_pairGapMinor_pos_of_forall_ne_zero uniformTieDesign uniformTieDesign_allHeavy
    (fun x y _ => uniformTieDesign_pairGapMinor_ne_zero x y) hxy hxz hyz hdom

/-! ## The bundled cycle, at every bundling and every rank

The leverage of a bundled cycle is landed, and the transfer current that proves
it also reads the CROSS pairing.  Only the arc of an edge enters, so the squared
pairing is an explicit rational function of the two arc sizes. -/

variable {edgeCount vertexRank : ℕ}

/-- **THE SQUARED PAIRING OF A BUNDLED CYCLE.**  The transfer current injected
across the second edge's arc reads the first edge's arc at its own drop, so the
squared pairing is the two selected conductances against that drop. -/
theorem sq_bundledCycle_pairing (bundling : CycleBundling edgeCount vertexRank)
    (hrank : 1 ≤ vertexRank) (firstEdge secondEdge : Fin edgeCount) :
    ((bundledCycleDesign bundling hrank).atom firstEdge
        ⬝ᵥ (bundledCycleDesign bundling hrank).atom secondEdge) ^ 2
      = ((edgeCount : ℝ) * bundling.graphInducedWeight (bundling.bundleOf firstEdge))
        * ((edgeCount : ℝ) * bundling.graphInducedWeight (bundling.bundleOf secondEdge))
        * (bundleCurrentDrops bundling (bundling.bundleOf secondEdge)
            (bundling.bundleOf firstEdge)) ^ 2 := by
  rw [bundledCycleDesign,
    sq_atomPairing_graphicAtom_of_solves (bundledCycleData bundling hrank) firstEdge
      secondEdge _ (bundleCurrent_solves bundling hrank secondEdge),
    bundledCycleData_selected_conductance, bundledCycleData_selected_conductance,
    show (bundledCycleData bundling hrank).graph.edgeVector firstEdge
        ⬝ᵥ potentialOfDrops (bundleCurrentDrops bundling (bundling.bundleOf secondEdge))
      = bundleCurrentDrops bundling (bundling.bundleOf secondEdge)
          (bundling.bundleOf firstEdge) from
      (bundledCycleGraph_edgeVector_dotProduct bundling.bundleOf firstEdge _).trans
        (cycleDropAt_potentialOfDrops _ (sum_bundleCurrentDrops bundling hrank _) _)]

/-- **NO PAIR MINOR OF THE HEAVY `(6,3)` BUNDLED CYCLE VANISHES.**  The arc sizes
are `(3,1,1,1)`, so the leverages are `5/3` and `13/3`.  Off the diagonal the
minor reads `-7/3` inside the triple arc, `5/3` between the triple arc and a
single arc, and `25/3` between two single arcs.  On the diagonal it reads `-7/3`
inside the triple arc and `-23/3` at a single arc. -/
theorem bundlingSixThreeHeavy_pairGapMinor_ne_zero (x y : Fin 6) :
    pairGapMinor ((bundledCycleDesign bundlingSixThreeHeavy (by norm_num)).atom x)
      ((bundledCycleDesign bundlingSixThreeHeavy (by norm_num)).atom y) ≠ 0 := by
  have hsize : ∀ p : Fin 4,
      bundleSize (![0, 0, 0, 1, 2, 3] : Fin 6 → Fin 4) p = ![3, 1, 1, 1] p := by decide
  rw [pairGapMinor, bundledCycle_leverage, bundledCycle_leverage, sq_bundledCycle_pairing]
  fin_cases x <;> fin_cases y <;>
    simp only [hsize, bundlingSixThreeHeavy, bundleCurrentDrops, bundleCurrentScale,
      CycleBundling.graphInducedWeight] <;>
    norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons,
      Matrix.head_cons, Fin.ext_iff]

/-- The heavy `(6,3)` bundled cycle is all-heavy.  The triple arc reads `5/3` and
each single arc reads `13/3`. -/
theorem bundlingSixThreeHeavy_allHeavy :
    AllHeavy (bundledCycleDesign bundlingSixThreeHeavy (by norm_num)) := by
  have hsize : ∀ p : Fin 4,
      bundleSize (![0, 0, 0, 1, 2, 3] : Fin 6 → Fin 4) p = ![3, 1, 1, 1] p := by decide
  intro label
  rw [bundledCycle_leverage]
  fin_cases label <;>
    simp only [hsize, bundlingSixThreeHeavy] <;>
    norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]

/-- **THE HEAVY `(6,3)` BUNDLED CYCLE HAS NO `K1` DOMINATOR.** -/
theorem not_hasKOneDominator_bundlingSixThreeHeavy :
    ¬ HasKOneDominator (bundledCycleDesign bundlingSixThreeHeavy (by norm_num)) :=
  not_hasKOneDominator_of_forall_pairGapMinor_ne_zero _
    fun x y _ => bundlingSixThreeHeavy_pairGapMinor_ne_zero x y

/-- **NO PAIR MINOR OF THE PAIRED `(6,3)` BUNDLED CYCLE VANISHES.**  The arc sizes
are `(2,2,1,1)`, so the leverages are `7/3` and `13/3`.  Off the diagonal the
minor reads `-11/3` inside a double arc, `4/3` between the two double arcs,
`10/3` between a double arc and a single arc, and `25/3` between two single arcs.
On the diagonal it reads `-11/3` at a double arc and `-23/3` at a single arc. -/
theorem bundlingSixThreePaired_pairGapMinor_ne_zero (x y : Fin 6) :
    pairGapMinor ((bundledCycleDesign bundlingSixThreePaired (by norm_num)).atom x)
      ((bundledCycleDesign bundlingSixThreePaired (by norm_num)).atom y) ≠ 0 := by
  have hsize : ∀ p : Fin 4,
      bundleSize (![0, 0, 1, 1, 2, 3] : Fin 6 → Fin 4) p = ![2, 2, 1, 1] p := by decide
  rw [pairGapMinor, bundledCycle_leverage, bundledCycle_leverage, sq_bundledCycle_pairing]
  fin_cases x <;> fin_cases y <;>
    simp only [hsize, bundlingSixThreePaired, bundleCurrentDrops, bundleCurrentScale,
      CycleBundling.graphInducedWeight] <;>
    norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons,
      Matrix.head_cons, Fin.ext_iff]

/-- The paired `(6,3)` bundled cycle is all-heavy. -/
theorem bundlingSixThreePaired_allHeavy :
    AllHeavy (bundledCycleDesign bundlingSixThreePaired (by norm_num)) := by
  have hsize : ∀ p : Fin 4,
      bundleSize (![0, 0, 1, 1, 2, 3] : Fin 6 → Fin 4) p = ![2, 2, 1, 1] p := by decide
  intro label
  rw [bundledCycle_leverage]
  fin_cases label <;>
    simp only [hsize, bundlingSixThreePaired] <;>
    norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]

/-- **THE PAIRED `(6,3)` BUNDLED CYCLE HAS NO `K1` DOMINATOR.** -/
theorem not_hasKOneDominator_bundlingSixThreePaired :
    ¬ HasKOneDominator (bundledCycleDesign bundlingSixThreePaired (by norm_num)) :=
  not_hasKOneDominator_of_forall_pairGapMinor_ne_zero _
    fun x y _ => bundlingSixThreePaired_pairGapMinor_ne_zero x y

/-! ## The split tetrahedron family, at every split -/

/-- **NO PAIR MINOR OF THE SPLIT TETRAHEDRON VANISHES, AT ANY SPLIT.**  The atoms
do not read the split parameters, so every leverage is three and the two minor
values are minus five and three. -/
theorem splitTetraDesign_pairGapMinor_ne_zero {splitA splitB : ℝ}
    (hAPos : 0 < splitA) (hALt : splitA < 1 / 4)
    (hBPos : 0 < splitB) (hBLt : splitB < 1 / 4) (x y : Fin 6) :
    pairGapMinor ((splitTetraDesign splitA splitB hAPos hALt hBPos hBLt).atom x)
      ((splitTetraDesign splitA splitB hAPos hALt hBPos hBLt).atom y) ≠ 0 := by
  have hlev : ∀ label : Fin 6,
      leverageOf ((splitTetraDesign splitA splitB hAPos hALt hBPos hBLt).atom label) = 3 := by
    intro label
    rw [leverageOf_eq_dotProduct, splitTetraDesign_atom, splitTetraAtom, tetraAtom_dot_self]
  rw [pairGapMinor, hlev, hlev]
  simp only [splitTetraDesign_atom, splitTetraAtom]
  by_cases hsame : splitTetraDirIndex x = splitTetraDirIndex y
  · rw [hsame, tetraAtom_dot_self]
    norm_num
  · rw [tetraAtom_dot_sq_of_ne hsame]
    norm_num

/-- **THE SPLIT TETRAHEDRON HAS NO `K1` DOMINATOR, AT ANY SPLIT.** -/
theorem not_hasKOneDominator_splitTetraDesign {splitA splitB : ℝ}
    (hAPos : 0 < splitA) (hALt : splitA < 1 / 4)
    (hBPos : 0 < splitB) (hBLt : splitB < 1 / 4) :
    ¬ HasKOneDominator (splitTetraDesign splitA splitB hAPos hALt hBPos hBLt) :=
  not_hasKOneDominator_of_forall_pairGapMinor_ne_zero _
    fun x y _ => splitTetraDesign_pairGapMinor_ne_zero hAPos hALt hBPos hBLt x y

/-! ## Every smooth dominator reads its null direction at every inside atom -/

/-- **A SMOOTH DOMINATOR HAS A NULL DIRECTION THAT EVERY INSIDE ATOM READS.**  A
tie admits no strict dominator, so the gap of a dominating triple is positive
semidefinite and singular, and it carries a null direction.  The dominator
resolves that direction as a combination of its own atoms, which rules out three
vanishing readings.  All-heavy rules out two, because a single surviving atom
would have to carry leverage one.  A design with no vanishing pair minor rules
out one, by `Gtz.pairGapMinor_eq_zero_of_one_nullReading_zero`.

So `Gtz.tightBalance` and the swap calculus apply at every dominator of such a
design, and not merely at a generic one. -/
theorem exists_nullDir_forall_reading_ne_zero {m : ℕ} (D : WeightedDesign m 3)
    (hheavy : AllHeavy D) (htie : IsTie D)
    (hne : ∀ p q : Fin m, p ≠ q → pairGapMinor (D.atom p) (D.atom q) ≠ 0)
    {x y z : Fin m} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hdom : Dominates D ({x, y, z} : Finset (Fin m))) :
    ∃ nullDir : Fin 3 → ℝ, nullDir ≠ 0
      ∧ (subsetSum D ({x, y, z} : Finset (Fin m)) - 1) *ᵥ nullDir = 0
      ∧ D.atom x ⬝ᵥ nullDir ≠ 0 ∧ D.atom y ⬝ᵥ nullDir ≠ 0
      ∧ D.atom z ⬝ᵥ nullDir ≠ 0 := by
  classical
  have hcard : ({x, y, z} : Finset (Fin m)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]),
      Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton]
  have hnotPosDef := htie.2 ({x, y, z} : Finset (Fin m)) hcard
  obtain ⟨nullDir, hnullNe, hkernel⟩ :=
    exists_kernelVec_of_posSemidef_not_posDef (transpose_subsetSum_sub_one D _) hdom hnotPosDef
  have hnull : nullDir ⬝ᵥ ((subsetSum D ({x, y, z} : Finset (Fin m)) - 1) *ᵥ nullDir) = 0 := by
    rw [hkernel, dotProduct_zero]
  have hres := dominator_resolves_nullDir D hdom hnull
  rw [sum_over_triple (fun c => (D.atom c ⬝ᵥ nullDir) • D.atom c) hxy hxz hyz] at hres
  -- A single surviving reading forces leverage one, which all-heavy forbids.
  have hsolo : ∀ w : Fin m, (D.atom w ⬝ᵥ nullDir) • D.atom w = nullDir →
      D.atom w ⬝ᵥ nullDir = 0 → False := by
    intro w hsingle hzero
    rw [hzero, zero_smul] at hsingle
    exact hnullNe hsingle.symm
  have hone : ∀ w : Fin m, (D.atom w ⬝ᵥ nullDir) • D.atom w = nullDir → False := by
    intro w hsingle
    by_cases hzero : D.atom w ⬝ᵥ nullDir = 0
    · exact hsolo w hsingle hzero
    · have hdot := congrArg (fun v => v ⬝ᵥ D.atom w) hsingle
      simp only [smul_dotProduct, smul_eq_mul] at hdot
      rw [← leverageOf_eq_dotProduct, dotProduct_comm nullDir (D.atom w)] at hdot
      have hcancel : (D.atom w ⬝ᵥ nullDir) * leverageOf (D.atom w)
          = (D.atom w ⬝ᵥ nullDir) * 1 := by rw [mul_one]; exact hdot
      have hlev := mul_left_cancel₀ hzero hcancel
      have hheavyW := hheavy w
      rw [hlev] at hheavyW
      exact lt_irrefl 1 hheavyW
  refine ⟨nullDir, hnullNe, hkernel, ?_, ?_, ?_⟩
  all_goals intro hzeroCase
  · by_cases hy : D.atom y ⬝ᵥ nullDir = 0
    · rw [hzeroCase, zero_smul, zero_add, hy, zero_smul, zero_add] at hres
      exact hone z hres
    · by_cases hz : D.atom z ⬝ᵥ nullDir = 0
      · rw [hzeroCase, zero_smul, zero_add, hz, zero_smul, add_zero] at hres
        exact hone y hres
      · have hset : ({y, z, x} : Finset (Fin m)) = {x, y, z} := by
          ext a; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        exact hne y z hyz
          (pairGapMinor_eq_zero_of_one_nullReading_zero D hyz (Ne.symm hxy) (Ne.symm hxz)
            (by rw [hset]; exact hdom) (by rw [hset]; exact hnull) hzeroCase hy hz)
  · by_cases hx : D.atom x ⬝ᵥ nullDir = 0
    · rw [hzeroCase, zero_smul, add_zero, hx, zero_smul, zero_add] at hres
      exact hone z hres
    · by_cases hz : D.atom z ⬝ᵥ nullDir = 0
      · rw [hzeroCase, zero_smul, add_zero, hz, zero_smul, add_zero] at hres
        exact hone x hres
      · have hset : ({x, z, y} : Finset (Fin m)) = {x, y, z} := by
          ext a; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        exact hne x z hxz
          (pairGapMinor_eq_zero_of_one_nullReading_zero D hxz hxy (Ne.symm hyz)
            (by rw [hset]; exact hdom) (by rw [hset]; exact hnull) hzeroCase hx hz)
  · by_cases hx : D.atom x ⬝ᵥ nullDir = 0
    · rw [hzeroCase, zero_smul, add_zero, hx, zero_smul, zero_add] at hres
      exact hone y hres
    · by_cases hy : D.atom y ⬝ᵥ nullDir = 0
      · rw [hzeroCase, zero_smul, add_zero, hy, zero_smul, add_zero] at hres
        exact hone x hres
      · exact hne x y hxy
          (pairGapMinor_eq_zero_of_one_nullReading_zero D hxy hxz hyz hdom hnull
            hzeroCase hx hy)

/-! ## The roll-up -/

/-- **EVERY OWNED `(6,3)` TIE IS SMOOTH.**  This is the dominator-type census of
`Gtz.completedSixThreeTieCensus`, entry for entry.  No owned tie carries a `K1`
dominator, and by `Gtz.two_pairGapMinor_pos_of_forall_ne_zero` none carries a
corner dominator either, so every dominating triple of every owned tie is `K0`.

The complex `(6,3)` tie is the opposite: every one of its dominators is `K1`. -/
theorem everyOwnedSixThreeTie_hasNoKOneDominator :
    ¬ HasKOneDominator uniformTieDesign
      ∧ ¬ HasKOneDominator (bundledCycleDesign bundlingSixThreeHeavy (by norm_num))
      ∧ ¬ HasKOneDominator (bundledCycleDesign bundlingSixThreePaired (by norm_num))
      ∧ ¬ HasKOneDominator chartSplitSixDesign
      ∧ ¬ HasKOneDominator sixSplitDiamondDesign
      ∧ ¬ HasKOneDominator (paddedTetraDesign 2)
      ∧ ¬ HasKOneDominator nonUniformLeverageTieDesign
      ∧ ¬ HasKOneDominator antipodalTetraDesign
      ∧ ¬ HasKOneDominator cellTieDesign_sixThree
      ∧ ∀ (splitA splitB : ℝ) (hAPos : 0 < splitA) (hALt : splitA < 1 / 4)
          (hBPos : 0 < splitB) (hBLt : splitB < 1 / 4),
          ¬ HasKOneDominator (splitTetraDesign splitA splitB hAPos hALt hBPos hBLt) :=
  ⟨not_hasKOneDominator_uniformTieDesign, not_hasKOneDominator_bundlingSixThreeHeavy,
    not_hasKOneDominator_bundlingSixThreePaired, not_hasKOneDominator_chartSplitSixDesign,
    not_hasKOneDominator_sixSplitDiamondDesign, not_hasKOneDominator_paddedTetraDesign 2,
    not_hasKOneDominator_nonUniformLeverageTieDesign,
    not_hasKOneDominator_antipodalTetraDesign, not_hasKOneDominator_cellTieDesign_sixThree,
    fun _ _ hAPos hALt hBPos hBLt =>
      not_hasKOneDominator_splitTetraDesign hAPos hALt hBPos hBLt⟩

end Gtz
