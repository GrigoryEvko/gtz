/-
# The theta primitive: `Theta_3` as an exact `(7,4)` tie

`Theta_k` is the graph with two HUBS, one CHORD between them, and `k`
internally disjoint paths of length two.  It has `k + 2` vertices and `2k + 1`
edges, so its graphic design sits at rank `k + 1` and size `2k + 1`.  Every
member of the family lands at `size = 2 * rank − 1`, exactly one below the cell
floor `2 * rank ≤ size`.  The member `k = 2` IS the landed diamond
(`Gtz.diamondData`).  This file lands the member `k = 3`, at the cell `(7,4)`.

Coordinates.  The vertices `0` and `1` are the two hubs, the vertices `2`, `3`
and `4` are the three midpoints, and `4 = Fin.last 4` is the ground.  The seven
edges are

    0 : 0-1                       (the chord)
    1 : 0-2   2 : 0-3   3 : 0-4   (the three edges at hub 0)
    4 : 1-2   5 : 1-3   6 : 1-4   (the three edges at hub 1)

with conductances `(3,5,5,5,5,5,5)` and uniform design weight `1/7`.  The chord
carries `k = 3` and each path edge carries `2k − 1 = 5`.  At `k = 2` the same
rule gives `(2,3,3,3,3)`, which is the diamond conductance on the nose.

What is PROVED here (kernel-checked, no `sorry`, no `native_decide`):

* `thetaThreeDesign` is a genuine weighted `(7,4)` design — Parseval comes from
  `graphicDesign`, connectivity is discharged by hand;
* `thetaThreeDesign_dominates_hubStar`: the subset `{0-1, 0-2, 0-3, 0-4}`
  dominates weakly, by the exact sum of squares
  `6 · gap = 2 (18 x₀ − 3 x₁ − 5 x₂ − 5 x₃)² + 25 (2 x₂ − x₃)² + 75 x₃²`;
* `thetaThreeDesign_no_strictDominator`: NO four-subset dominates strictly —
  each of the thirty-five subsets carries an explicit isotropic or negative
  direction.  Twenty of them are spanning trees, and each one ties exactly.
  The other fifteen miss the two edges of one path, and a potential supported
  on that midpoint makes the gap form strictly negative;
* `thetaThreeDesign_isTie`: the two halves packaged as `Gtz.IsTie`;
* `not_hasParallelPair_thetaThreeDesign`: the seven incidence rows are pairwise
  non-proportional;
* `not_hingeHoldsAtSize_seven_four`: the hinge is FALSE at the cell `(7,4)`.

MEASURED elsewhere, not claimed here: that the two leverage values of this
design are `2` and `13/3`, that the same construction gives a tie at every rank
from three up, and that the Naimark dual at `(7,3)` carries three parallel
pairs.
-/
import Mathlib
import Gtz.Core.Basic
import Gtz.Certificates.ResidueDissolution
import Gtz.Design.GraphicInstance
import Gtz.Design.EqualityLocus
import Gtz.Reduction.SplitTransfer

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 100000

namespace Gtz

open Matrix

/-! ## The graph, the data, the design -/

/-- `Theta_3`: two hubs, one chord, and three paths of length two, grounded at
the last vertex. -/
def thetaThreeGraph : MultigraphOnGround 7 4 where
  edgeTail := ![0, 0, 0, 0, 1, 1, 1]
  edgeHead := ![1, 2, 3, 4, 2, 3, 4]

/-- `Theta_3` is connected: every vertex is reachable from the ground. -/
theorem thetaThreeGraph_isGroundConnected :
    IsGroundConnected thetaThreeGraph Finset.univ := by
  have groundToHubZero : IsEdgeAdjacent thetaThreeGraph Finset.univ (Fin.last 4) 0 :=
    ⟨3, Finset.mem_univ 3, Or.inr ⟨rfl, rfl⟩⟩
  have groundToHubOne : IsEdgeAdjacent thetaThreeGraph Finset.univ (Fin.last 4) 1 :=
    ⟨6, Finset.mem_univ 6, Or.inr ⟨rfl, rfl⟩⟩
  have hubZeroToMidTwo : IsEdgeAdjacent thetaThreeGraph Finset.univ (0 : Fin 5) 2 :=
    ⟨1, Finset.mem_univ 1, Or.inl ⟨rfl, rfl⟩⟩
  have hubZeroToMidThree : IsEdgeAdjacent thetaThreeGraph Finset.univ (0 : Fin 5) 3 :=
    ⟨2, Finset.mem_univ 2, Or.inl ⟨rfl, rfl⟩⟩
  intro vertex
  fin_cases vertex
  · exact Relation.ReflTransGen.single groundToHubZero
  · exact Relation.ReflTransGen.single groundToHubOne
  · exact Relation.ReflTransGen.tail
      (Relation.ReflTransGen.single groundToHubZero) hubZeroToMidTwo
  · exact Relation.ReflTransGen.tail
      (Relation.ReflTransGen.single groundToHubZero) hubZeroToMidThree
  · exact Relation.ReflTransGen.refl

/-- The `Theta_3` design data: the chord carries `3`, each path edge carries
`5`, and the design weight is uniform at `1/7`. -/
noncomputable def thetaThreeData : GraphDesignData 7 4 where
  graph := thetaThreeGraph
  conductance := ![3, 5, 5, 5, 5, 5, 5]
  conductance_pos := by intro edge; fin_cases edge <;> norm_num
  weight := ![1/7, 1/7, 1/7, 1/7, 1/7, 1/7, 1/7]
  weight_pos := by intro edge; fin_cases edge <;> norm_num
  weight_sum_one := by
    simp only [Fin.sum_univ_seven, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.tail_cons, Matrix.cons_val]
    norm_num
  isGroundConnected := thetaThreeGraph_isGroundConnected

/-- The `Theta_3` weighted design at size `(7,4)`. -/
noncomputable def thetaThreeDesign : WeightedDesign 7 4 := graphicDesign thetaThreeData

/-! ## The gap form in potential drops -/

/-- The potential drops across the seven edges, in closed form. -/
def thetaThreeDrop (edge : Fin 7) (potential : Fin 4 → ℝ) : ℝ :=
  ![potential 0 - potential 1, potential 0 - potential 2, potential 0 - potential 3,
    potential 0, potential 1 - potential 2, potential 1 - potential 3, potential 1] edge

/-- The potential drop across edge 0. -/
theorem thetaThreeDrop_zero (potential : Fin 4 → ℝ) :
    thetaThreeDrop 0 potential = potential 0 - potential 1 := rfl

/-- The potential drop across edge 1. -/
theorem thetaThreeDrop_one (potential : Fin 4 → ℝ) :
    thetaThreeDrop 1 potential = potential 0 - potential 2 := rfl

/-- The potential drop across edge 2. -/
theorem thetaThreeDrop_two (potential : Fin 4 → ℝ) :
    thetaThreeDrop 2 potential = potential 0 - potential 3 := rfl

/-- The potential drop across edge 3. -/
theorem thetaThreeDrop_three (potential : Fin 4 → ℝ) :
    thetaThreeDrop 3 potential = potential 0 := rfl

/-- The potential drop across edge 4. -/
theorem thetaThreeDrop_four (potential : Fin 4 → ℝ) :
    thetaThreeDrop 4 potential = potential 1 - potential 2 := rfl

/-- The potential drop across edge 5. -/
theorem thetaThreeDrop_five (potential : Fin 4 → ℝ) :
    thetaThreeDrop 5 potential = potential 1 - potential 3 := rfl

/-- The potential drop across edge 6. -/
theorem thetaThreeDrop_six (potential : Fin 4 → ℝ) :
    thetaThreeDrop 6 potential = potential 1 := rfl

/-- The conductance of edge 0. -/
theorem thetaThreeConductance_zero : thetaThreeData.conductance 0 = 3 := rfl

/-- The conductance of edge 1. -/
theorem thetaThreeConductance_one : thetaThreeData.conductance 1 = 5 := rfl

/-- The conductance of edge 2. -/
theorem thetaThreeConductance_two : thetaThreeData.conductance 2 = 5 := rfl

/-- The conductance of edge 3. -/
theorem thetaThreeConductance_three : thetaThreeData.conductance 3 = 5 := rfl

/-- The conductance of edge 4. -/
theorem thetaThreeConductance_four : thetaThreeData.conductance 4 = 5 := rfl

/-- The conductance of edge 5. -/
theorem thetaThreeConductance_five : thetaThreeData.conductance 5 = 5 := rfl

/-- The conductance of edge 6. -/
theorem thetaThreeConductance_six : thetaThreeData.conductance 6 = 5 := rfl

/-- The closed-form drops ARE the grounded potential differences. -/
theorem thetaThreeDrop_eq_grounded (edge : Fin 7) (potential : Fin 4 → ℝ) :
    thetaThreeDrop edge potential
      = groundedPotential potential (thetaThreeData.graph.edgeTail edge)
        - groundedPotential potential (thetaThreeData.graph.edgeHead edge) := by
  fin_cases edge <;>
    simp [thetaThreeDrop, thetaThreeData, thetaThreeGraph, groundedPotential, Fin.snoc] <;>
    rfl

/-- **The gap form, selected minus full.** -/
theorem thetaThreeGap_form (edgeSet : Finset (Fin 7)) (potential : Fin 4 → ℝ) :
    potential ⬝ᵥ ((thetaThreeData.selectedLaplacian edgeSet
        - thetaThreeData.fullLaplacian) *ᵥ potential)
      = (∑ edge ∈ edgeSet,
            7 * thetaThreeData.conductance edge * thetaThreeDrop edge potential ^ 2)
        - ∑ edge : Fin 7,
            thetaThreeData.conductance edge * thetaThreeDrop edge potential ^ 2 := by
  rw [Matrix.sub_mulVec, dotProduct_sub, GraphDesignData.selectedLaplacian,
    GraphDesignData.fullLaplacian, laplacianOn_form, laplacianOn_form]
  refine congrArg₂ _ (Finset.sum_congr rfl fun edge _ => ?_)
    (Finset.sum_congr rfl fun edge _ => ?_)
  · have hweight : thetaThreeData.weight edge = 1 / 7 := by
      fin_cases edge <;> rfl
    rw [thetaThreeDrop_eq_grounded, hweight]; ring
  · rw [thetaThreeDrop_eq_grounded]

/-- **The gap form over the whole edge set**, with the selection as an
indicator. -/
theorem thetaThreeGap_form_indicator (edgeSet : Finset (Fin 7)) (potential : Fin 4 → ℝ) :
    potential ⬝ᵥ ((thetaThreeData.selectedLaplacian edgeSet
        - thetaThreeData.fullLaplacian) *ᵥ potential)
      = ∑ edge : Fin 7, ((if edge ∈ edgeSet then (7 : ℝ) else 0) - 1)
          * thetaThreeData.conductance edge * thetaThreeDrop edge potential ^ 2 := by
  have hsplit : ∑ edge ∈ edgeSet,
        7 * thetaThreeData.conductance edge * thetaThreeDrop edge potential ^ 2
      = ∑ edge : Fin 7, if edge ∈ edgeSet then
          7 * thetaThreeData.conductance edge * thetaThreeDrop edge potential ^ 2
        else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [thetaThreeGap_form, hsplit, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun edge _ => ?_
  by_cases hmem : edge ∈ edgeSet
  · rw [if_pos hmem, if_pos hmem]; ring
  · rw [if_neg hmem, if_neg hmem]; ring

/-- **The gap form, edge by edge.**  This seven-term expansion is the shape that
every certificate below consumes. -/
theorem thetaThreeGap_form_expanded (edgeSet : Finset (Fin 7)) (potential : Fin 4 → ℝ) :
    potential ⬝ᵥ ((thetaThreeData.selectedLaplacian edgeSet
        - thetaThreeData.fullLaplacian) *ᵥ potential)
        = ((if (0 : Fin 7) ∈ edgeSet then (7 : ℝ) else 0) - 1) * 3
          * (potential 0 - potential 1) ^ 2
          + ((if (1 : Fin 7) ∈ edgeSet then (7 : ℝ) else 0) - 1) * 5
          * (potential 0 - potential 2) ^ 2
          + ((if (2 : Fin 7) ∈ edgeSet then (7 : ℝ) else 0) - 1) * 5
          * (potential 0 - potential 3) ^ 2
          + ((if (3 : Fin 7) ∈ edgeSet then (7 : ℝ) else 0) - 1) * 5
          * potential 0 ^ 2
          + ((if (4 : Fin 7) ∈ edgeSet then (7 : ℝ) else 0) - 1) * 5
          * (potential 1 - potential 2) ^ 2
          + ((if (5 : Fin 7) ∈ edgeSet then (7 : ℝ) else 0) - 1) * 5
          * (potential 1 - potential 3) ^ 2
          + ((if (6 : Fin 7) ∈ edgeSet then (7 : ℝ) else 0) - 1) * 5
          * potential 1 ^ 2 := by
  rw [thetaThreeGap_form_indicator, Fin.sum_univ_seven]
  simp only [thetaThreeDrop_zero, thetaThreeDrop_one, thetaThreeDrop_two,
    thetaThreeDrop_three, thetaThreeDrop_four, thetaThreeDrop_five, thetaThreeDrop_six,
    thetaThreeConductance_zero, thetaThreeConductance_one, thetaThreeConductance_two,
    thetaThreeConductance_three, thetaThreeConductance_four,
    thetaThreeConductance_five, thetaThreeConductance_six]

/-- **The gap form at an explicit potential.**  The four coordinates are read
off the vector one time, so each of the thirty-five case computations is pure
arithmetic. -/
theorem thetaThreeGap_form_scalars (edgeSet : Finset (Fin 7))
    (hubZero hubOne midTwo midThree : ℝ) :
    (![hubZero, hubOne, midTwo, midThree] : Fin 4 → ℝ) ⬝ᵥ
        ((thetaThreeData.selectedLaplacian edgeSet - thetaThreeData.fullLaplacian) *ᵥ
          ![hubZero, hubOne, midTwo, midThree])
      = ((if (0 : Fin 7) ∈ edgeSet then (7 : ℝ) else 0) - 1) * 3 * (hubZero - hubOne) ^ 2
        + ((if (1 : Fin 7) ∈ edgeSet then (7 : ℝ) else 0) - 1) * 5 * (hubZero - midTwo) ^ 2
        + ((if (2 : Fin 7) ∈ edgeSet then (7 : ℝ) else 0) - 1) * 5 * (hubZero - midThree) ^ 2
        + ((if (3 : Fin 7) ∈ edgeSet then (7 : ℝ) else 0) - 1) * 5 * hubZero ^ 2
        + ((if (4 : Fin 7) ∈ edgeSet then (7 : ℝ) else 0) - 1) * 5 * (hubOne - midTwo) ^ 2
        + ((if (5 : Fin 7) ∈ edgeSet then (7 : ℝ) else 0) - 1) * 5 * (hubOne - midThree) ^ 2
        + ((if (6 : Fin 7) ∈ edgeSet then (7 : ℝ) else 0) - 1) * 5 * hubOne ^ 2 := by
  have hzero : (![hubZero, hubOne, midTwo, midThree] : Fin 4 → ℝ) 0 = hubZero := rfl
  have hone : (![hubZero, hubOne, midTwo, midThree] : Fin 4 → ℝ) 1 = hubOne := rfl
  have htwo : (![hubZero, hubOne, midTwo, midThree] : Fin 4 → ℝ) 2 = midTwo := rfl
  have hthree : (![hubZero, hubOne, midTwo, midThree] : Fin 4 → ℝ) 3 = midThree := rfl
  rw [thetaThreeGap_form_expanded, hzero, hone, htwo, hthree]

/-! ## The tie -/

/-- A nonzero direction with nonpositive gap form kills strict domination. -/
theorem thetaThreeGap_not_posDef_of_direction {edgeSet : Finset (Fin 7)}
    {potential : Fin 4 → ℝ} (hnonzero : potential ≠ 0)
    (hnonpos : potential ⬝ᵥ ((thetaThreeData.selectedLaplacian edgeSet
      - thetaThreeData.fullLaplacian) *ᵥ potential) ≤ 0) :
    ¬ (thetaThreeData.selectedLaplacian edgeSet - thetaThreeData.fullLaplacian).PosDef := by
  intro hposDef
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hposDef).2 hnonzero
  rw [star_trivial] at hpos
  linarith

/-- A vector with one nonzero coordinate is nonzero. -/
theorem thetaThreeWitness_ne_zero (potential : Fin 4 → ℝ) (coord : Fin 4) (value : ℝ)
    (hvalue : potential coord = value) (hne : value ≠ 0) : potential ≠ 0 := by
  intro hzero
  exact hne (by rw [← hvalue, hzero]; rfl)

/-- **The hub star with the chord dominates weakly.**  The gap form is the exact
sum of squares
`6 · gap = 2 (18 x₀ − 3 x₁ − 5 x₂ − 5 x₃)² + 25 (2 x₂ − x₃)² + 75 x₃²`. -/
theorem thetaThreeDesign_dominates_hubStar :
    Dominates thetaThreeDesign ({0, 1, 2, 3} : Finset (Fin 7)) := by
  rw [thetaThreeDesign, graphicDesign_dominates_iff]
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun potential => ?_⟩
  · refine isHermitian_of_transpose_eq ?_
    rw [Matrix.transpose_sub, thetaThreeData.selectedLaplacian_transpose,
      thetaThreeData.fullLaplacian_transpose]
  · rw [star_trivial, thetaThreeGap_form_expanded]
    norm_num +decide
    nlinarith [sq_nonneg (18 * potential 0 - 3 * potential 1 - 5 * potential 2
        - 5 * potential 3),
      sq_nonneg (2 * potential 2 - potential 3), sq_nonneg (potential 3)]

/-- **The thirty-five four-subsets of a seven-element index set.** -/
theorem thetaThreeFourSubsets : ∀ edgeSet : Finset (Fin 7), edgeSet.card = 4 →
    edgeSet = ({0, 1, 2, 3} : Finset (Fin 7)) ∨
      edgeSet = ({0, 1, 2, 4} : Finset (Fin 7)) ∨
      edgeSet = ({0, 1, 2, 5} : Finset (Fin 7)) ∨
      edgeSet = ({0, 1, 2, 6} : Finset (Fin 7)) ∨
      edgeSet = ({0, 1, 3, 4} : Finset (Fin 7)) ∨
      edgeSet = ({0, 1, 3, 5} : Finset (Fin 7)) ∨
      edgeSet = ({0, 1, 3, 6} : Finset (Fin 7)) ∨
      edgeSet = ({0, 1, 4, 5} : Finset (Fin 7)) ∨
      edgeSet = ({0, 1, 4, 6} : Finset (Fin 7)) ∨
      edgeSet = ({0, 1, 5, 6} : Finset (Fin 7)) ∨
      edgeSet = ({0, 2, 3, 4} : Finset (Fin 7)) ∨
      edgeSet = ({0, 2, 3, 5} : Finset (Fin 7)) ∨
      edgeSet = ({0, 2, 3, 6} : Finset (Fin 7)) ∨
      edgeSet = ({0, 2, 4, 5} : Finset (Fin 7)) ∨
      edgeSet = ({0, 2, 4, 6} : Finset (Fin 7)) ∨
      edgeSet = ({0, 2, 5, 6} : Finset (Fin 7)) ∨
      edgeSet = ({0, 3, 4, 5} : Finset (Fin 7)) ∨
      edgeSet = ({0, 3, 4, 6} : Finset (Fin 7)) ∨
      edgeSet = ({0, 3, 5, 6} : Finset (Fin 7)) ∨
      edgeSet = ({0, 4, 5, 6} : Finset (Fin 7)) ∨
      edgeSet = ({1, 2, 3, 4} : Finset (Fin 7)) ∨
      edgeSet = ({1, 2, 3, 5} : Finset (Fin 7)) ∨
      edgeSet = ({1, 2, 3, 6} : Finset (Fin 7)) ∨
      edgeSet = ({1, 2, 4, 5} : Finset (Fin 7)) ∨
      edgeSet = ({1, 2, 4, 6} : Finset (Fin 7)) ∨
      edgeSet = ({1, 2, 5, 6} : Finset (Fin 7)) ∨
      edgeSet = ({1, 3, 4, 5} : Finset (Fin 7)) ∨
      edgeSet = ({1, 3, 4, 6} : Finset (Fin 7)) ∨
      edgeSet = ({1, 3, 5, 6} : Finset (Fin 7)) ∨
      edgeSet = ({1, 4, 5, 6} : Finset (Fin 7)) ∨
      edgeSet = ({2, 3, 4, 5} : Finset (Fin 7)) ∨
      edgeSet = ({2, 3, 4, 6} : Finset (Fin 7)) ∨
      edgeSet = ({2, 3, 5, 6} : Finset (Fin 7)) ∨
      edgeSet = ({2, 4, 5, 6} : Finset (Fin 7)) ∨
      edgeSet = ({3, 4, 5, 6} : Finset (Fin 7)) := by decide

/-- **No four-subset dominates strictly.**  The twenty spanning trees tie
exactly, and the fifteen remaining subsets each miss the two edges of one
path. -/
theorem thetaThreeDesign_no_strictDominator (edgeSet : Finset (Fin 7))
    (hcard : edgeSet.card = 4) :
    ¬ (subsetSum thetaThreeDesign edgeSet - 1).PosDef := by
  rw [thetaThreeDesign, graphicDesign_posDef_iff]
  rcases thetaThreeFourSubsets edgeSet hcard with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h
  -- {0, 1, 2, 3}
  · exact thetaThreeGap_not_posDef_of_direction
      (thetaThreeWitness_ne_zero ![1, 6, 0, 0] 0 1 rfl one_ne_zero)
      (by rw [thetaThreeGap_form_scalars]; norm_num +decide)
  -- {0, 1, 2, 4}
  · exact thetaThreeGap_not_posDef_of_direction
      (thetaThreeWitness_ne_zero ![1, 1, 1, 1] 0 1 rfl one_ne_zero)
      (by rw [thetaThreeGap_form_scalars]; norm_num +decide)
  -- {0, 1, 2, 5}
  · exact thetaThreeGap_not_posDef_of_direction
      (thetaThreeWitness_ne_zero ![1, 1, 1, 1] 0 1 rfl one_ne_zero)
      (by rw [thetaThreeGap_form_scalars]; norm_num +decide)
  -- {0, 1, 2, 6}
  · exact thetaThreeGap_not_posDef_of_direction
      (thetaThreeWitness_ne_zero ![6, 1, 7, 7] 0 6 rfl (by norm_num))
      (by rw [thetaThreeGap_form_scalars]; norm_num +decide)
  -- {0, 1, 3, 4}
  · exact thetaThreeGap_not_posDef_of_direction
      (thetaThreeWitness_ne_zero ![0, 0, 0, 1] 3 1 rfl one_ne_zero)
      (by rw [thetaThreeGap_form_scalars]; norm_num +decide)
  -- {0, 1, 3, 5}
  · exact thetaThreeGap_not_posDef_of_direction
      (thetaThreeWitness_ne_zero ![1, 6, 0, 7] 0 1 rfl one_ne_zero)
      (by rw [thetaThreeGap_form_scalars]; norm_num +decide)
  -- {0, 1, 3, 6}
  · exact thetaThreeGap_not_posDef_of_direction
      (thetaThreeWitness_ne_zero ![0, 0, 0, 1] 3 1 rfl one_ne_zero)
      (by rw [thetaThreeGap_form_scalars]; norm_num +decide)
  -- {0, 1, 4, 5}
  · exact thetaThreeGap_not_posDef_of_direction
      (thetaThreeWitness_ne_zero ![1, 1, 1, 1] 0 1 rfl one_ne_zero)
      (by rw [thetaThreeGap_form_scalars]; norm_num +decide)
  -- {0, 1, 4, 6}
  · exact thetaThreeGap_not_posDef_of_direction
      (thetaThreeWitness_ne_zero ![0, 0, 0, 1] 3 1 rfl one_ne_zero)
      (by rw [thetaThreeGap_form_scalars]; norm_num +decide)
  -- {0, 1, 5, 6}
  · exact thetaThreeGap_not_posDef_of_direction
      (thetaThreeWitness_ne_zero ![6, 1, 7, 0] 0 6 rfl (by norm_num))
      (by rw [thetaThreeGap_form_scalars]; norm_num +decide)
  -- {0, 2, 3, 4}
  · exact thetaThreeGap_not_posDef_of_direction
      (thetaThreeWitness_ne_zero ![1, 6, 7, 0] 0 1 rfl one_ne_zero)
      (by rw [thetaThreeGap_form_scalars]; norm_num +decide)
  -- {0, 2, 3, 5}
  · exact thetaThreeGap_not_posDef_of_direction
      (thetaThreeWitness_ne_zero ![0, 0, 1, 0] 2 1 rfl one_ne_zero)
      (by rw [thetaThreeGap_form_scalars]; norm_num +decide)
  -- {0, 2, 3, 6}
  · exact thetaThreeGap_not_posDef_of_direction
      (thetaThreeWitness_ne_zero ![0, 0, 1, 0] 2 1 rfl one_ne_zero)
      (by rw [thetaThreeGap_form_scalars]; norm_num +decide)
  -- {0, 2, 4, 5}
  · exact thetaThreeGap_not_posDef_of_direction
      (thetaThreeWitness_ne_zero ![1, 1, 1, 1] 0 1 rfl one_ne_zero)
      (by rw [thetaThreeGap_form_scalars]; norm_num +decide)
  -- {0, 2, 4, 6}
  · exact thetaThreeGap_not_posDef_of_direction
      (thetaThreeWitness_ne_zero ![6, 1, 0, 7] 0 6 rfl (by norm_num))
      (by rw [thetaThreeGap_form_scalars]; norm_num +decide)
  -- {0, 2, 5, 6}
  · exact thetaThreeGap_not_posDef_of_direction
      (thetaThreeWitness_ne_zero ![0, 0, 1, 0] 2 1 rfl one_ne_zero)
      (by rw [thetaThreeGap_form_scalars]; norm_num +decide)
  -- {0, 3, 4, 5}
  · exact thetaThreeGap_not_posDef_of_direction
      (thetaThreeWitness_ne_zero ![1, 6, 7, 7] 0 1 rfl one_ne_zero)
      (by rw [thetaThreeGap_form_scalars]; norm_num +decide)
  -- {0, 3, 4, 6}
  · exact thetaThreeGap_not_posDef_of_direction
      (thetaThreeWitness_ne_zero ![0, 0, 0, 1] 3 1 rfl one_ne_zero)
      (by rw [thetaThreeGap_form_scalars]; norm_num +decide)
  -- {0, 3, 5, 6}
  · exact thetaThreeGap_not_posDef_of_direction
      (thetaThreeWitness_ne_zero ![0, 0, 1, 0] 2 1 rfl one_ne_zero)
      (by rw [thetaThreeGap_form_scalars]; norm_num +decide)
  -- {0, 4, 5, 6}
  · exact thetaThreeGap_not_posDef_of_direction
      (thetaThreeWitness_ne_zero ![6, 1, 0, 0] 0 6 rfl (by norm_num))
      (by rw [thetaThreeGap_form_scalars]; norm_num +decide)
  -- {1, 2, 3, 4}
  · exact thetaThreeGap_not_posDef_of_direction
      (thetaThreeWitness_ne_zero ![2, 12, 7, 0] 0 2 rfl (by norm_num))
      (by rw [thetaThreeGap_form_scalars]; norm_num +decide)
  -- {1, 2, 3, 5}
  · exact thetaThreeGap_not_posDef_of_direction
      (thetaThreeWitness_ne_zero ![2, 12, 0, 7] 0 2 rfl (by norm_num))
      (by rw [thetaThreeGap_form_scalars]; norm_num +decide)
  -- {1, 2, 3, 6}
  · exact thetaThreeGap_not_posDef_of_direction
      (thetaThreeWitness_ne_zero ![5, (-5), 7, 7] 0 5 rfl (by norm_num))
      (by rw [thetaThreeGap_form_scalars]; norm_num +decide)
  -- {1, 2, 4, 5}
  · exact thetaThreeGap_not_posDef_of_direction
      (thetaThreeWitness_ne_zero ![1, 1, 1, 1] 0 1 rfl one_ne_zero)
      (by rw [thetaThreeGap_form_scalars]; norm_num +decide)
  -- {1, 2, 4, 6}
  · exact thetaThreeGap_not_posDef_of_direction
      (thetaThreeWitness_ne_zero ![12, 2, 7, 14] 0 12 rfl (by norm_num))
      (by rw [thetaThreeGap_form_scalars]; norm_num +decide)
  -- {1, 2, 5, 6}
  · exact thetaThreeGap_not_posDef_of_direction
      (thetaThreeWitness_ne_zero ![12, 2, 14, 7] 0 12 rfl (by norm_num))
      (by rw [thetaThreeGap_form_scalars]; norm_num +decide)
  -- {1, 3, 4, 5}
  · exact thetaThreeGap_not_posDef_of_direction
      (thetaThreeWitness_ne_zero ![2, 12, 7, 14] 0 2 rfl (by norm_num))
      (by rw [thetaThreeGap_form_scalars]; norm_num +decide)
  -- {1, 3, 4, 6}
  · exact thetaThreeGap_not_posDef_of_direction
      (thetaThreeWitness_ne_zero ![0, 0, 0, 1] 3 1 rfl one_ne_zero)
      (by rw [thetaThreeGap_form_scalars]; norm_num +decide)
  -- {1, 3, 5, 6}
  · exact thetaThreeGap_not_posDef_of_direction
      (thetaThreeWitness_ne_zero ![(-5), 5, (-7), 7] 0 (-5) rfl (by norm_num))
      (by rw [thetaThreeGap_form_scalars]; norm_num +decide)
  -- {1, 4, 5, 6}
  · exact thetaThreeGap_not_posDef_of_direction
      (thetaThreeWitness_ne_zero ![12, 2, 7, 0] 0 12 rfl (by norm_num))
      (by rw [thetaThreeGap_form_scalars]; norm_num +decide)
  -- {2, 3, 4, 5}
  · exact thetaThreeGap_not_posDef_of_direction
      (thetaThreeWitness_ne_zero ![2, 12, 14, 7] 0 2 rfl (by norm_num))
      (by rw [thetaThreeGap_form_scalars]; norm_num +decide)
  -- {2, 3, 4, 6}
  · exact thetaThreeGap_not_posDef_of_direction
      (thetaThreeWitness_ne_zero ![5, (-5), (-7), 7] 0 5 rfl (by norm_num))
      (by rw [thetaThreeGap_form_scalars]; norm_num +decide)
  -- {2, 3, 5, 6}
  · exact thetaThreeGap_not_posDef_of_direction
      (thetaThreeWitness_ne_zero ![0, 0, 1, 0] 2 1 rfl one_ne_zero)
      (by rw [thetaThreeGap_form_scalars]; norm_num +decide)
  -- {2, 4, 5, 6}
  · exact thetaThreeGap_not_posDef_of_direction
      (thetaThreeWitness_ne_zero ![12, 2, 0, 7] 0 12 rfl (by norm_num))
      (by rw [thetaThreeGap_form_scalars]; norm_num +decide)
  -- {3, 4, 5, 6}
  · exact thetaThreeGap_not_posDef_of_direction
      (thetaThreeWitness_ne_zero ![(-5), 5, 7, 7] 0 (-5) rfl (by norm_num))
      (by rw [thetaThreeGap_form_scalars]; norm_num +decide)

/-- **`Theta_3` is an exact tie at `(7,4)`.** -/
theorem thetaThreeDesign_isTie : IsTie thetaThreeDesign :=
  ⟨⟨{0, 1, 2, 3}, by decide, thetaThreeDesign_dominates_hubStar⟩,
    thetaThreeDesign_no_strictDominator⟩

/-! ## No parallel pair, and the hinge at `(7,4)` -/

/-- The seven reduced incidence rows of `Theta_3`, grounded at the last
vertex. -/
theorem thetaThreeEdgeVector_eq (edge : Fin 7) :
    thetaThreeData.graph.edgeVector edge
      = ![![1, -1, 0, 0], ![1, 0, -1, 0], ![1, 0, 0, -1], ![1, 0, 0, 0],
          ![0, 1, -1, 0], ![0, 1, 0, -1], ![0, 1, 0, 0]] edge := by
  funext coord
  fin_cases edge <;> fin_cases coord <;>
    simp [thetaThreeData, thetaThreeGraph, MultigraphOnGround.edgeVector]

/-- **`Theta_3` has no parallel pair.**  The seven incidence rows are pairwise
non-proportional, and proportionality of atoms forces proportionality of
rows. -/
theorem not_hasParallelPair_thetaThreeDesign : ¬ HasParallelPair thetaThreeDesign := by
  rintro ⟨keptLabel, dropLabel, ratio, hdistinct, hparallel⟩
  obtain ⟨scale, hvec⟩ :=
    exists_edgeVector_parallel_of_graphicAtom_parallel thetaThreeData keptLabel dropLabel
      hparallel
  rw [thetaThreeEdgeVector_eq, thetaThreeEdgeVector_eq] at hvec
  have hfirstCoord := congrFun hvec 0
  have hsecondCoord := congrFun hvec 1
  have hthirdCoord := congrFun hvec 2
  have hfourthCoord := congrFun hvec 3
  clear hvec hparallel
  fin_cases keptLabel <;> fin_cases dropLabel
  all_goals (try exact absurd rfl hdistinct)
  all_goals (try norm_num [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons] at hfirstCoord)
  all_goals (try norm_num [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons] at hsecondCoord)
  all_goals (try norm_num [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons] at hthirdCoord)
  all_goals (try norm_num [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons] at hfourthCoord)
  all_goals linarith

/-- **The hinge is FALSE at `(7,4)`.**  `Theta_3` is an exact tie
(`Gtz.thetaThreeDesign_isTie`) with no parallel pair.  The cell `(7,4)` sits one
below the rank-four floor `8`, so the floor is sharp at rank four. -/
theorem not_hingeHoldsAtSize_seven_four : ¬ HingeHoldsAtSize 7 4 :=
  fun hhinge =>
    not_hasParallelPair_thetaThreeDesign (hhinge thetaThreeDesign thetaThreeDesign_isTie)

/-! ## The floor is sharp at rank four -/

/-- The cell `(7,4)` sits exactly one below the rank-four cell floor. -/
theorem thetaThreeCell_one_below_floor : 7 + 1 = 2 * 4 := by norm_num

/-- **A tie with no parallel pair at `(7,4)`.**  The existence form of the
refutation, for a consumer that wants the witness rather than the negation. -/
theorem exists_isTie_not_hasParallelPair_seven_four :
    ∃ D : WeightedDesign 7 4, IsTie D ∧ ¬ HasParallelPair D :=
  ⟨thetaThreeDesign, thetaThreeDesign_isTie, not_hasParallelPair_thetaThreeDesign⟩

/-- **THE RANK-FOUR FLOOR IS SHARP.**  The hinge fails at the cell one below the
rank-four floor.  The tree already refutes the hinge at every corank-one cell
(`Gtz.not_hingeHoldsAtSize_succ_rank`), but at rank four that reaches size five
only, and `5 < 7`.  So this cell is not covered by the corank-one family. -/
theorem hingeFloorSharp_rank_four :
    7 + 1 = 2 * 4 ∧ ¬ HingeHoldsAtSize 7 4 :=
  ⟨thetaThreeCell_one_below_floor, not_hingeHoldsAtSize_seven_four⟩

end Gtz
