/-
# The chordless theta: `K(2,3)` as an exact `(6,4)` tie

`Theta_k` is the graph with two HUBS, one CHORD between them, and `k` internally
disjoint paths of length two (`Gtz.thetaThreeGraph`).  Delete the chord and the
graph becomes the complete bipartite graph `K(2,k)`.  It has `k + 2` vertices and
`2k` edges, so its graphic design sits at rank `k + 1` and size `2k`.  The member
`k = 3` lands at the cell `(6,4)`, which is TWO below the rank-four cell floor
`2 * rank ≤ size`.  The chorded member at the same rank is the landed
`(7,4)` tie `Gtz.thetaThreeDesign`, one below the floor.

Coordinates.  The vertices `0` and `4` are the two hubs, the vertices `1`, `2`
and `3` are the three midpoints, and `4 = Fin.last 4` is the ground.  The six
edges are

    0 : 0-1   1 : 0-2   2 : 0-3   (the three edges at hub 0)
    3 : 1-4   4 : 2-4   5 : 3-4   (the three edges at the ground hub)

with conductance `1` on every edge and uniform design weight `1/6`.  No
conductance is tuned.  The uniform graph already sits on the boundary.  The
design is equileveraged: `Gtz.leverageOf` reads `4` at every atom, and the
weighted product `t_e * leverageOf` reads `2/3` at every atom.  The six weighted
products sum to `4`, the rank.

What is PROVED here (kernel-checked, no `sorry`, no `native_decide`):

* `chordlessThetaDesign` is a genuine weighted `(6,4)` design — Parseval comes
  from `graphicDesign`, connectivity is discharged by hand;
* `chordlessThetaDesign_dominates_hubStar`: the subset `{0-1, 0-2, 0-3, 1-4}`
  dominates weakly, by the exact sum of squares
  `3 · gap = 5 (3 x₀ − x₁ − x₂ − x₃)² + (5 x₁ − x₂ − x₃)² + 6 (x₂ − x₃)²`;
* `chordlessThetaDesign_no_strictDominator`: NO four-subset dominates strictly —
  each of the fifteen subsets carries an explicit isotropic or negative
  direction.  Twelve of them are spanning trees, and each one ties exactly.  The
  other three drop the two edges at one midpoint, and a potential supported on
  that midpoint makes the gap form equal to `−2`;
* `chordlessThetaDesign_isTie`: the two halves packaged as `Gtz.IsTie`;
* `not_hasParallelPair_chordlessThetaDesign`: the six incidence rows are pairwise
  non-proportional;
* `not_hingeHoldsAtSize_six_four`: the hinge is FALSE at the cell `(6,4)`;
* `not_hingeHoldsAtSize_rank_four_below_floor`: the hinge is FALSE at EVERY
  rank-four cell strictly below the floor.  The three cells `(5,4)`, `(6,4)`
  and `(7,4)` fill that band, and this file supplies the middle one.

MEASURED elsewhere, not claimed here: that `K(2,3)` is the ONLY connected simple
graph on five vertices and six edges whose uniform graphic design is a tie, and
that `Gtz.leverageOf` reads `4` at every atom of this design.  The other four
isomorphism classes each carry a strict dominator at uniform conductance.

MEASURED, and NOT mechanized at general rank: `K(2,k)` at unit conductance and
uniform weight is an exact tie at the cell `(2k, k+1)` for every `k` from two to
six.  That cell sits TWO below the floor at every rank, one cell lower than the
chorded theta family.  The exact counts are

    k = 2   cell (4,3)     4 subsets,   4 spanning trees, all 4 tie
    k = 3   cell (6,4)    15 subsets,  12 spanning trees, all 12 tie
    k = 4   cell (8,5)    56 subsets,  32 spanning trees, all 32 tie
    k = 5   cell (10,6)  210 subsets,  80 spanning trees, all 80 tie
    k = 6   cell (12,7)  792 subsets, 192 spanning trees, all 192 tie

and no subset dominates strictly at any member.  `Gtz.leverageOf` reads the rank
at every atom of every member.  The member `k = 2` sits at the cell `(4,3)`,
which `Gtz.not_hingeHoldsAtSize_four_three` already refutes.  A general-rank
mechanization of this family would refute the hinge at `size = 2 * rank - 2` at
every rank in one theorem.  This file mechanizes the member `k = 3` only.
-/
import Mathlib
import Gtz.Core.Basic
import Gtz.Certificates.ResidueDissolution
import Gtz.Design.GraphicInstance
import Gtz.Design.EqualityLocus
import Gtz.Design.ThetaPrimitive
import Gtz.Reduction.SplitTransfer
import Gtz.Wave.BandTieTower

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 100000

namespace Gtz

open Matrix

/-! ## The graph, the data, the design -/

/-- `K(2,3)`: two hubs and three internally disjoint paths of length two, with
no chord, grounded at the last vertex. -/
def chordlessThetaGraph : MultigraphOnGround 6 4 where
  edgeTail := ![0, 0, 0, 1, 2, 3]
  edgeHead := ![1, 2, 3, 4, 4, 4]

/-- `K(2,3)` is connected: every vertex is reachable from the ground. -/
theorem chordlessThetaGraph_isGroundConnected :
    IsGroundConnected chordlessThetaGraph Finset.univ := by
  have groundToMidOne : IsEdgeAdjacent chordlessThetaGraph Finset.univ (Fin.last 4) 1 :=
    ⟨3, Finset.mem_univ 3, Or.inr ⟨rfl, rfl⟩⟩
  have groundToMidTwo : IsEdgeAdjacent chordlessThetaGraph Finset.univ (Fin.last 4) 2 :=
    ⟨4, Finset.mem_univ 4, Or.inr ⟨rfl, rfl⟩⟩
  have groundToMidThree : IsEdgeAdjacent chordlessThetaGraph Finset.univ (Fin.last 4) 3 :=
    ⟨5, Finset.mem_univ 5, Or.inr ⟨rfl, rfl⟩⟩
  have midOneToHub : IsEdgeAdjacent chordlessThetaGraph Finset.univ (1 : Fin 5) 0 :=
    ⟨0, Finset.mem_univ 0, Or.inr ⟨rfl, rfl⟩⟩
  intro vertex
  fin_cases vertex
  · exact Relation.ReflTransGen.tail
      (Relation.ReflTransGen.single groundToMidOne) midOneToHub
  · exact Relation.ReflTransGen.single groundToMidOne
  · exact Relation.ReflTransGen.single groundToMidTwo
  · exact Relation.ReflTransGen.single groundToMidThree
  · exact Relation.ReflTransGen.refl

/-- The `K(2,3)` design data: unit conductance on every edge, and uniform design
weight `1/6`. -/
noncomputable def chordlessThetaData : GraphDesignData 6 4 where
  graph := chordlessThetaGraph
  conductance := ![1, 1, 1, 1, 1, 1]
  conductance_pos := by intro edge; fin_cases edge <;> norm_num
  weight := ![1/6, 1/6, 1/6, 1/6, 1/6, 1/6]
  weight_pos := by intro edge; fin_cases edge <;> norm_num
  weight_sum_one := by
    simp only [Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.tail_cons, Matrix.cons_val]
    norm_num
  isGroundConnected := chordlessThetaGraph_isGroundConnected

/-- The `K(2,3)` weighted design at size `(6,4)`. -/
noncomputable def chordlessThetaDesign : WeightedDesign 6 4 :=
  graphicDesign chordlessThetaData

/-! ## The gap form in potential drops -/

/-- The potential drops across the six edges, in closed form. -/
def chordlessThetaDrop (edge : Fin 6) (potential : Fin 4 → ℝ) : ℝ :=
  ![potential 0 - potential 1, potential 0 - potential 2, potential 0 - potential 3,
    potential 1, potential 2, potential 3] edge

/-- The potential drop across edge 0. -/
theorem chordlessThetaDrop_zero (potential : Fin 4 → ℝ) :
    chordlessThetaDrop 0 potential = potential 0 - potential 1 := rfl

/-- The potential drop across edge 1. -/
theorem chordlessThetaDrop_one (potential : Fin 4 → ℝ) :
    chordlessThetaDrop 1 potential = potential 0 - potential 2 := rfl

/-- The potential drop across edge 2. -/
theorem chordlessThetaDrop_two (potential : Fin 4 → ℝ) :
    chordlessThetaDrop 2 potential = potential 0 - potential 3 := rfl

/-- The potential drop across edge 3. -/
theorem chordlessThetaDrop_three (potential : Fin 4 → ℝ) :
    chordlessThetaDrop 3 potential = potential 1 := rfl

/-- The potential drop across edge 4. -/
theorem chordlessThetaDrop_four (potential : Fin 4 → ℝ) :
    chordlessThetaDrop 4 potential = potential 2 := rfl

/-- The potential drop across edge 5. -/
theorem chordlessThetaDrop_five (potential : Fin 4 → ℝ) :
    chordlessThetaDrop 5 potential = potential 3 := rfl

/-- Every conductance of the design is one. -/
theorem chordlessThetaConductance (edge : Fin 6) :
    chordlessThetaData.conductance edge = 1 := by
  fin_cases edge <;> rfl

/-- The closed-form drops ARE the grounded potential differences. -/
theorem chordlessThetaDrop_eq_grounded (edge : Fin 6) (potential : Fin 4 → ℝ) :
    chordlessThetaDrop edge potential
      = groundedPotential potential (chordlessThetaData.graph.edgeTail edge)
        - groundedPotential potential (chordlessThetaData.graph.edgeHead edge) := by
  fin_cases edge <;>
    simp [chordlessThetaDrop, chordlessThetaData, chordlessThetaGraph,
      groundedPotential, Fin.snoc] <;>
    rfl

/-- **The gap form, selected minus full.** -/
theorem chordlessThetaGap_form (edgeSet : Finset (Fin 6)) (potential : Fin 4 → ℝ) :
    potential ⬝ᵥ ((chordlessThetaData.selectedLaplacian edgeSet
        - chordlessThetaData.fullLaplacian) *ᵥ potential)
      = (∑ edge ∈ edgeSet,
            6 * chordlessThetaData.conductance edge
              * chordlessThetaDrop edge potential ^ 2)
        - ∑ edge : Fin 6,
            chordlessThetaData.conductance edge * chordlessThetaDrop edge potential ^ 2 := by
  rw [Matrix.sub_mulVec, dotProduct_sub, GraphDesignData.selectedLaplacian,
    GraphDesignData.fullLaplacian, laplacianOn_form, laplacianOn_form]
  refine congrArg₂ _ (Finset.sum_congr rfl fun edge _ => ?_)
    (Finset.sum_congr rfl fun edge _ => ?_)
  · have hweight : chordlessThetaData.weight edge = 1 / 6 := by
      fin_cases edge <;> rfl
    rw [chordlessThetaDrop_eq_grounded, hweight]; ring
  · rw [chordlessThetaDrop_eq_grounded]

/-- **The gap form over the whole edge set**, with the selection as an
indicator. -/
theorem chordlessThetaGap_form_indicator (edgeSet : Finset (Fin 6))
    (potential : Fin 4 → ℝ) :
    potential ⬝ᵥ ((chordlessThetaData.selectedLaplacian edgeSet
        - chordlessThetaData.fullLaplacian) *ᵥ potential)
      = ∑ edge : Fin 6, ((if edge ∈ edgeSet then (6 : ℝ) else 0) - 1)
          * chordlessThetaData.conductance edge * chordlessThetaDrop edge potential ^ 2 := by
  have hsplit : ∑ edge ∈ edgeSet,
        6 * chordlessThetaData.conductance edge * chordlessThetaDrop edge potential ^ 2
      = ∑ edge : Fin 6, if edge ∈ edgeSet then
          6 * chordlessThetaData.conductance edge * chordlessThetaDrop edge potential ^ 2
        else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [chordlessThetaGap_form, hsplit, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun edge _ => ?_
  by_cases hmem : edge ∈ edgeSet
  · rw [if_pos hmem, if_pos hmem]; ring
  · rw [if_neg hmem, if_neg hmem]; ring

/-- **The gap form, edge by edge.**  This six-term expansion is the shape that
every certificate below consumes. -/
theorem chordlessThetaGap_form_expanded (edgeSet : Finset (Fin 6))
    (potential : Fin 4 → ℝ) :
    potential ⬝ᵥ ((chordlessThetaData.selectedLaplacian edgeSet
        - chordlessThetaData.fullLaplacian) *ᵥ potential)
      = ((if (0 : Fin 6) ∈ edgeSet then (6 : ℝ) else 0) - 1)
          * (potential 0 - potential 1) ^ 2
        + ((if (1 : Fin 6) ∈ edgeSet then (6 : ℝ) else 0) - 1)
          * (potential 0 - potential 2) ^ 2
        + ((if (2 : Fin 6) ∈ edgeSet then (6 : ℝ) else 0) - 1)
          * (potential 0 - potential 3) ^ 2
        + ((if (3 : Fin 6) ∈ edgeSet then (6 : ℝ) else 0) - 1) * potential 1 ^ 2
        + ((if (4 : Fin 6) ∈ edgeSet then (6 : ℝ) else 0) - 1) * potential 2 ^ 2
        + ((if (5 : Fin 6) ∈ edgeSet then (6 : ℝ) else 0) - 1) * potential 3 ^ 2 := by
  rw [chordlessThetaGap_form_indicator, Fin.sum_univ_six]
  simp only [chordlessThetaDrop_zero, chordlessThetaDrop_one, chordlessThetaDrop_two,
    chordlessThetaDrop_three, chordlessThetaDrop_four, chordlessThetaDrop_five,
    chordlessThetaConductance, mul_one]

/-- **The gap form at an explicit potential.**  The four coordinates are read
off the vector one time, so each of the fifteen case computations is pure
arithmetic. -/
theorem chordlessThetaGap_form_scalars (edgeSet : Finset (Fin 6))
    (hub midOne midTwo midThree : ℝ) :
    (![hub, midOne, midTwo, midThree] : Fin 4 → ℝ) ⬝ᵥ
        ((chordlessThetaData.selectedLaplacian edgeSet
          - chordlessThetaData.fullLaplacian) *ᵥ ![hub, midOne, midTwo, midThree])
      = ((if (0 : Fin 6) ∈ edgeSet then (6 : ℝ) else 0) - 1) * (hub - midOne) ^ 2
        + ((if (1 : Fin 6) ∈ edgeSet then (6 : ℝ) else 0) - 1) * (hub - midTwo) ^ 2
        + ((if (2 : Fin 6) ∈ edgeSet then (6 : ℝ) else 0) - 1) * (hub - midThree) ^ 2
        + ((if (3 : Fin 6) ∈ edgeSet then (6 : ℝ) else 0) - 1) * midOne ^ 2
        + ((if (4 : Fin 6) ∈ edgeSet then (6 : ℝ) else 0) - 1) * midTwo ^ 2
        + ((if (5 : Fin 6) ∈ edgeSet then (6 : ℝ) else 0) - 1) * midThree ^ 2 := by
  have hzero : (![hub, midOne, midTwo, midThree] : Fin 4 → ℝ) 0 = hub := rfl
  have hone : (![hub, midOne, midTwo, midThree] : Fin 4 → ℝ) 1 = midOne := rfl
  have htwo : (![hub, midOne, midTwo, midThree] : Fin 4 → ℝ) 2 = midTwo := rfl
  have hthree : (![hub, midOne, midTwo, midThree] : Fin 4 → ℝ) 3 = midThree := rfl
  rw [chordlessThetaGap_form_expanded, hzero, hone, htwo, hthree]

/-! ## The tie -/

/-- A nonzero direction with nonpositive gap form kills strict domination. -/
theorem chordlessThetaGap_not_posDef_of_direction {edgeSet : Finset (Fin 6)}
    {potential : Fin 4 → ℝ} (hnonzero : potential ≠ 0)
    (hnonpos : potential ⬝ᵥ ((chordlessThetaData.selectedLaplacian edgeSet
      - chordlessThetaData.fullLaplacian) *ᵥ potential) ≤ 0) :
    ¬ (chordlessThetaData.selectedLaplacian edgeSet
        - chordlessThetaData.fullLaplacian).PosDef := by
  intro hposDef
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hposDef).2 hnonzero
  rw [star_trivial] at hpos
  linarith

/-- A vector with one nonzero coordinate is nonzero. -/
theorem chordlessThetaWitness_ne_zero (potential : Fin 4 → ℝ) (coord : Fin 4)
    (value : ℝ) (hvalue : potential coord = value) (hne : value ≠ 0) : potential ≠ 0 := by
  intro hzero
  exact hne (by rw [← hvalue, hzero]; rfl)

/-- **The hub star with one path edge dominates weakly.**  The gap form is the
exact sum of squares
`3 · gap = 5 (3 x₀ − x₁ − x₂ − x₃)² + (5 x₁ − x₂ − x₃)² + 6 (x₂ − x₃)²`, and it
vanishes at the potential `(4, 2, 5, 5)`. -/
theorem chordlessThetaDesign_dominates_hubStar :
    Dominates chordlessThetaDesign ({0, 1, 2, 3} : Finset (Fin 6)) := by
  rw [chordlessThetaDesign, graphicDesign_dominates_iff]
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun potential => ?_⟩
  · refine isHermitian_of_transpose_eq ?_
    rw [Matrix.transpose_sub, chordlessThetaData.selectedLaplacian_transpose,
      chordlessThetaData.fullLaplacian_transpose]
  · rw [star_trivial, chordlessThetaGap_form_expanded]
    norm_num +decide
    nlinarith [sq_nonneg (3 * potential 0 - potential 1 - potential 2 - potential 3),
      sq_nonneg (5 * potential 1 - potential 2 - potential 3),
      sq_nonneg (potential 2 - potential 3)]

/-- **No four-subset dominates strictly.**  The complement of a four-subset is a
pair, and the thirty-six ordered pairs reduce to fifteen computations. -/
theorem chordlessThetaDesign_no_strictDominator (edgeSet : Finset (Fin 6))
    (hcard : edgeSet.card = 4) :
    ¬ (subsetSum chordlessThetaDesign edgeSet - 1).PosDef := by
  rw [chordlessThetaDesign, graphicDesign_posDef_iff]
  have hcompl : edgeSetᶜ.card = 2 := by
    rw [Finset.card_compl, Fintype.card_fin, hcard]
  obtain ⟨first, second, hdistinct, hpair⟩ := Finset.card_eq_two.mp hcompl
  have hset : edgeSet = ({first, second} : Finset (Fin 6))ᶜ := by
    rw [← hpair, compl_compl]
  subst hset
  fin_cases first <;> fin_cases second
  -- (0,0)
  · exact absurd rfl hdistinct
  -- (0,1)
  · exact chordlessThetaGap_not_posDef_of_direction
      (chordlessThetaWitness_ne_zero ![4, -1, -1, 2] 0 4 rfl (by norm_num))
      (by rw [chordlessThetaGap_form_scalars]; norm_num +decide)
  -- (0,2)
  · exact chordlessThetaGap_not_posDef_of_direction
      (chordlessThetaWitness_ne_zero ![4, -1, 2, -1] 0 4 rfl (by norm_num))
      (by rw [chordlessThetaGap_form_scalars]; norm_num +decide)
  -- (0,3)
  · exact chordlessThetaGap_not_posDef_of_direction
      (chordlessThetaWitness_ne_zero ![0, 1, 0, 0] 1 1 rfl one_ne_zero)
      (by rw [chordlessThetaGap_form_scalars]; norm_num +decide)
  -- (0,4)
  · exact chordlessThetaGap_not_posDef_of_direction
      (chordlessThetaWitness_ne_zero ![4, -1, 5, 2] 0 4 rfl (by norm_num))
      (by rw [chordlessThetaGap_form_scalars]; norm_num +decide)
  -- (0,5)
  · exact chordlessThetaGap_not_posDef_of_direction
      (chordlessThetaWitness_ne_zero ![4, -1, 2, 5] 0 4 rfl (by norm_num))
      (by rw [chordlessThetaGap_form_scalars]; norm_num +decide)
  -- (1,0)
  · exact chordlessThetaGap_not_posDef_of_direction
      (chordlessThetaWitness_ne_zero ![4, -1, -1, 2] 0 4 rfl (by norm_num))
      (by rw [chordlessThetaGap_form_scalars]; norm_num +decide)
  -- (1,1)
  · exact absurd rfl hdistinct
  -- (1,2)
  · exact chordlessThetaGap_not_posDef_of_direction
      (chordlessThetaWitness_ne_zero ![4, 2, -1, -1] 0 4 rfl (by norm_num))
      (by rw [chordlessThetaGap_form_scalars]; norm_num +decide)
  -- (1,3)
  · exact chordlessThetaGap_not_posDef_of_direction
      (chordlessThetaWitness_ne_zero ![4, 5, -1, 2] 0 4 rfl (by norm_num))
      (by rw [chordlessThetaGap_form_scalars]; norm_num +decide)
  -- (1,4)
  · exact chordlessThetaGap_not_posDef_of_direction
      (chordlessThetaWitness_ne_zero ![0, 0, 1, 0] 2 1 rfl one_ne_zero)
      (by rw [chordlessThetaGap_form_scalars]; norm_num +decide)
  -- (1,5)
  · exact chordlessThetaGap_not_posDef_of_direction
      (chordlessThetaWitness_ne_zero ![4, 2, -1, 5] 0 4 rfl (by norm_num))
      (by rw [chordlessThetaGap_form_scalars]; norm_num +decide)
  -- (2,0)
  · exact chordlessThetaGap_not_posDef_of_direction
      (chordlessThetaWitness_ne_zero ![4, -1, 2, -1] 0 4 rfl (by norm_num))
      (by rw [chordlessThetaGap_form_scalars]; norm_num +decide)
  -- (2,1)
  · exact chordlessThetaGap_not_posDef_of_direction
      (chordlessThetaWitness_ne_zero ![4, 2, -1, -1] 0 4 rfl (by norm_num))
      (by rw [chordlessThetaGap_form_scalars]; norm_num +decide)
  -- (2,2)
  · exact absurd rfl hdistinct
  -- (2,3)
  · exact chordlessThetaGap_not_posDef_of_direction
      (chordlessThetaWitness_ne_zero ![4, 5, 2, -1] 0 4 rfl (by norm_num))
      (by rw [chordlessThetaGap_form_scalars]; norm_num +decide)
  -- (2,4)
  · exact chordlessThetaGap_not_posDef_of_direction
      (chordlessThetaWitness_ne_zero ![4, 2, 5, -1] 0 4 rfl (by norm_num))
      (by rw [chordlessThetaGap_form_scalars]; norm_num +decide)
  -- (2,5)
  · exact chordlessThetaGap_not_posDef_of_direction
      (chordlessThetaWitness_ne_zero ![0, 0, 0, 1] 3 1 rfl one_ne_zero)
      (by rw [chordlessThetaGap_form_scalars]; norm_num +decide)
  -- (3,0)
  · exact chordlessThetaGap_not_posDef_of_direction
      (chordlessThetaWitness_ne_zero ![0, 1, 0, 0] 1 1 rfl one_ne_zero)
      (by rw [chordlessThetaGap_form_scalars]; norm_num +decide)
  -- (3,1)
  · exact chordlessThetaGap_not_posDef_of_direction
      (chordlessThetaWitness_ne_zero ![4, 5, -1, 2] 0 4 rfl (by norm_num))
      (by rw [chordlessThetaGap_form_scalars]; norm_num +decide)
  -- (3,2)
  · exact chordlessThetaGap_not_posDef_of_direction
      (chordlessThetaWitness_ne_zero ![4, 5, 2, -1] 0 4 rfl (by norm_num))
      (by rw [chordlessThetaGap_form_scalars]; norm_num +decide)
  -- (3,3)
  · exact absurd rfl hdistinct
  -- (3,4)
  · exact chordlessThetaGap_not_posDef_of_direction
      (chordlessThetaWitness_ne_zero ![4, 5, 5, 2] 0 4 rfl (by norm_num))
      (by rw [chordlessThetaGap_form_scalars]; norm_num +decide)
  -- (3,5)
  · exact chordlessThetaGap_not_posDef_of_direction
      (chordlessThetaWitness_ne_zero ![4, 5, 2, 5] 0 4 rfl (by norm_num))
      (by rw [chordlessThetaGap_form_scalars]; norm_num +decide)
  -- (4,0)
  · exact chordlessThetaGap_not_posDef_of_direction
      (chordlessThetaWitness_ne_zero ![4, -1, 5, 2] 0 4 rfl (by norm_num))
      (by rw [chordlessThetaGap_form_scalars]; norm_num +decide)
  -- (4,1)
  · exact chordlessThetaGap_not_posDef_of_direction
      (chordlessThetaWitness_ne_zero ![0, 0, 1, 0] 2 1 rfl one_ne_zero)
      (by rw [chordlessThetaGap_form_scalars]; norm_num +decide)
  -- (4,2)
  · exact chordlessThetaGap_not_posDef_of_direction
      (chordlessThetaWitness_ne_zero ![4, 2, 5, -1] 0 4 rfl (by norm_num))
      (by rw [chordlessThetaGap_form_scalars]; norm_num +decide)
  -- (4,3)
  · exact chordlessThetaGap_not_posDef_of_direction
      (chordlessThetaWitness_ne_zero ![4, 5, 5, 2] 0 4 rfl (by norm_num))
      (by rw [chordlessThetaGap_form_scalars]; norm_num +decide)
  -- (4,4)
  · exact absurd rfl hdistinct
  -- (4,5)
  · exact chordlessThetaGap_not_posDef_of_direction
      (chordlessThetaWitness_ne_zero ![4, 2, 5, 5] 0 4 rfl (by norm_num))
      (by rw [chordlessThetaGap_form_scalars]; norm_num +decide)
  -- (5,0)
  · exact chordlessThetaGap_not_posDef_of_direction
      (chordlessThetaWitness_ne_zero ![4, -1, 2, 5] 0 4 rfl (by norm_num))
      (by rw [chordlessThetaGap_form_scalars]; norm_num +decide)
  -- (5,1)
  · exact chordlessThetaGap_not_posDef_of_direction
      (chordlessThetaWitness_ne_zero ![4, 2, -1, 5] 0 4 rfl (by norm_num))
      (by rw [chordlessThetaGap_form_scalars]; norm_num +decide)
  -- (5,2)
  · exact chordlessThetaGap_not_posDef_of_direction
      (chordlessThetaWitness_ne_zero ![0, 0, 0, 1] 3 1 rfl one_ne_zero)
      (by rw [chordlessThetaGap_form_scalars]; norm_num +decide)
  -- (5,3)
  · exact chordlessThetaGap_not_posDef_of_direction
      (chordlessThetaWitness_ne_zero ![4, 5, 2, 5] 0 4 rfl (by norm_num))
      (by rw [chordlessThetaGap_form_scalars]; norm_num +decide)
  -- (5,4)
  · exact chordlessThetaGap_not_posDef_of_direction
      (chordlessThetaWitness_ne_zero ![4, 2, 5, 5] 0 4 rfl (by norm_num))
      (by rw [chordlessThetaGap_form_scalars]; norm_num +decide)
  -- (5,5)
  · exact absurd rfl hdistinct

/-- **`K(2,3)` is an exact tie at `(6,4)`.** -/
theorem chordlessThetaDesign_isTie : IsTie chordlessThetaDesign :=
  ⟨⟨{0, 1, 2, 3}, by decide, chordlessThetaDesign_dominates_hubStar⟩,
    chordlessThetaDesign_no_strictDominator⟩

/-! ## No parallel pair, and the hinge at `(6,4)` -/

/-- The six reduced incidence rows of `K(2,3)`, grounded at the last vertex. -/
theorem chordlessThetaEdgeVector_eq (edge : Fin 6) :
    chordlessThetaData.graph.edgeVector edge
      = ![![1, -1, 0, 0], ![1, 0, -1, 0], ![1, 0, 0, -1], ![0, 1, 0, 0],
          ![0, 0, 1, 0], ![0, 0, 0, 1]] edge := by
  funext coord
  fin_cases edge <;> fin_cases coord <;>
    simp [chordlessThetaData, chordlessThetaGraph, MultigraphOnGround.edgeVector]

/-- **`K(2,3)` has no parallel pair.**  The six incidence rows are pairwise
non-proportional, and proportionality of atoms forces proportionality of
rows. -/
theorem not_hasParallelPair_chordlessThetaDesign :
    ¬ HasParallelPair chordlessThetaDesign := by
  rintro ⟨keptLabel, dropLabel, ratio, hdistinct, hparallel⟩
  obtain ⟨scale, hvec⟩ :=
    exists_edgeVector_parallel_of_graphicAtom_parallel chordlessThetaData keptLabel
      dropLabel hparallel
  rw [chordlessThetaEdgeVector_eq, chordlessThetaEdgeVector_eq] at hvec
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

/-- **The hinge is FALSE at `(6,4)`.**  `K(2,3)` is an exact tie
(`Gtz.chordlessThetaDesign_isTie`) with no parallel pair.  The cell `(6,4)` sits
two below the rank-four floor `8`. -/
theorem not_hingeHoldsAtSize_six_four : ¬ HingeHoldsAtSize 6 4 :=
  fun hhinge =>
    not_hasParallelPair_chordlessThetaDesign
      (hhinge chordlessThetaDesign chordlessThetaDesign_isTie)

/-- **A tie with no parallel pair at `(6,4)`.**  The existence form of the
refutation, for a consumer that wants the witness rather than the negation. -/
theorem exists_isTie_not_hasParallelPair_six_four :
    ∃ D : WeightedDesign 6 4, IsTie D ∧ ¬ HasParallelPair D :=
  ⟨chordlessThetaDesign, chordlessThetaDesign_isTie,
    not_hasParallelPair_chordlessThetaDesign⟩

/-- The cell `(6,4)` sits two below the rank-four cell floor. -/
theorem chordlessThetaCell_two_below_floor : 6 + 2 = 2 * 4 := by norm_num

/-! ## The rank-four sub-floor band -/

/-- **EVERY CELL BELOW THE RANK-FOUR FLOOR IS REFUTED.**  The rank-four floor is
`2 * 4 = 8`, and a `4`-subset needs `4 ≤ size`.  The three cells `(5,4)`, `(6,4)`
and `(7,4)` fill the band strictly between the rank and the floor, and the hinge
is false at each one.  The corank-one family
(`Gtz.not_hingeHoldsAtSize_succ_rank`) gives the first cell, this file gives the
second, and `Gtz.not_hingeHoldsAtSize_seven_four` gives the third.  At rank four
the floor is not only sharp.  No cell below it survives. -/
theorem not_hingeHoldsAtSize_rank_four_below_floor (size : ℕ)
    (hlow : 4 + 1 ≤ size) (hhigh : size + 1 ≤ 2 * 4) : ¬ HingeHoldsAtSize size 4 := by
  have hlower : 5 ≤ size := by omega
  have hupper : size ≤ 7 := by omega
  clear hlow hhigh
  interval_cases size
  · exact not_hingeHoldsAtSize_succ_rank (by norm_num)
  · exact not_hingeHoldsAtSize_six_four
  · exact not_hingeHoldsAtSize_seven_four

end Gtz
