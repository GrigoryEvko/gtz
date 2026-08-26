/-
# The theta primitive at rank five: `Theta_4` as an exact `(9,5)` tie

`Theta_k` is the graph with two HUBS, one CHORD between them, and `k`
internally disjoint paths of length two.  `Gtz/Design/ThetaPrimitive.lean` lands
the member `k = 3` at the cell `(7,4)`.  This file lands the member `k = 4` at
the cell `(9,5)`, which again sits exactly one below the cell floor
`2 * rank ≤ size`.

Coordinates.  The vertices `0` and `1` are the two hubs, the vertices `2`, `3`,
`4` and `5` are the four midpoints, and `5 = Fin.last 5` is the ground.  The
nine edges are

    0 : 0-1                                 (the chord)
    1 : 0-2   2 : 0-3   3 : 0-4   4 : 0-5   (the four edges at hub 0)
    5 : 1-2   6 : 1-3   7 : 1-4   8 : 1-5   (the four edges at hub 1)

with conductances `(4,7,7,7,7,7,7,7,7)` and uniform design weight `1/9`.  The
chord carries `k = 4` and each path edge carries `2k − 1 = 7`.

What is PROVED here (kernel-checked, no `sorry`, no `native_decide`):

* `thetaFourDesign` is a genuine weighted `(9,5)` design;
* `thetaFourDesign_dominates_hubStar`: the hub star with the chord dominates
  weakly, by the exact sum of squares
  `12 · gap = 3 (32 x₀ − 4 x₁ − 7 x₂ − 7 x₃ − 7 x₄)² + 49 (3 x₂ − x₃ − x₄)²
  + 98 (2 x₃ − x₄)² + 294 x₄²`;
* `thetaFourDesign_no_strictDominator`: NO five-subset dominates strictly.  Each
  of the one hundred and twenty-six subsets carries an explicit isotropic or
  negative direction.  Forty-eight of them are spanning trees, and each one ties
  exactly;
* `thetaFourDesign_isTie`, `not_hasParallelPair_thetaFourDesign`, and
  `not_hingeHoldsAtSize_nine_five`.

MEASURED elsewhere, not claimed here: that the two leverage values of this
design are `2` and `43/8`, and that the Naimark dual at `(9,4)` carries four
parallel pairs.
-/
import Mathlib
import Gtz.Core.Basic
import Gtz.Certificates.ResidueDissolution
import Gtz.Design.GraphicInstance
import Gtz.Design.EqualityLocus
import Gtz.Reduction.SplitTransfer

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 4000000

namespace Gtz

open Matrix

/-! ## The nine-term sum -/

/-- The nine-term expansion of a sum over `Fin 9`.  Mathlib carries
`Fin.sum_univ_eight` and stops there. -/
theorem thetaFour_sum_univ_nine (summand : Fin 9 → ℝ) :
    ∑ index, summand index
      = summand 0 + summand 1 + summand 2 + summand 3 + summand 4 + summand 5
        + summand 6 + summand 7 + summand 8 := by
  simp [Fin.sum_univ_succ]
  ring

/-! ## The graph, the data, the design -/

/-- `Theta_4`: two hubs, one chord, and four paths of length two, grounded at
the last vertex. -/
def thetaFourGraph : MultigraphOnGround 9 5 where
  edgeTail := ![0, 0, 0, 0, 0, 1, 1, 1, 1]
  edgeHead := ![1, 2, 3, 4, 5, 2, 3, 4, 5]

/-- `Theta_4` is connected: every vertex is reachable from the ground. -/
theorem thetaFourGraph_isGroundConnected :
    IsGroundConnected thetaFourGraph Finset.univ := by
  have groundToHubZero : IsEdgeAdjacent thetaFourGraph Finset.univ (Fin.last 5) 0 :=
    ⟨4, Finset.mem_univ 4, Or.inr ⟨rfl, rfl⟩⟩
  have groundToHubOne : IsEdgeAdjacent thetaFourGraph Finset.univ (Fin.last 5) 1 :=
    ⟨8, Finset.mem_univ 8, Or.inr ⟨rfl, rfl⟩⟩
  have hubZeroToMidTwo : IsEdgeAdjacent thetaFourGraph Finset.univ (0 : Fin 6) 2 :=
    ⟨1, Finset.mem_univ 1, Or.inl ⟨rfl, rfl⟩⟩
  have hubZeroToMidThree : IsEdgeAdjacent thetaFourGraph Finset.univ (0 : Fin 6) 3 :=
    ⟨2, Finset.mem_univ 2, Or.inl ⟨rfl, rfl⟩⟩
  have hubZeroToMidFour : IsEdgeAdjacent thetaFourGraph Finset.univ (0 : Fin 6) 4 :=
    ⟨3, Finset.mem_univ 3, Or.inl ⟨rfl, rfl⟩⟩
  intro vertex
  fin_cases vertex
  · exact Relation.ReflTransGen.single groundToHubZero
  · exact Relation.ReflTransGen.single groundToHubOne
  · exact Relation.ReflTransGen.tail
      (Relation.ReflTransGen.single groundToHubZero) hubZeroToMidTwo
  · exact Relation.ReflTransGen.tail
      (Relation.ReflTransGen.single groundToHubZero) hubZeroToMidThree
  · exact Relation.ReflTransGen.tail
      (Relation.ReflTransGen.single groundToHubZero) hubZeroToMidFour
  · exact Relation.ReflTransGen.refl

/-- The `Theta_4` design data. -/
noncomputable def thetaFourData : GraphDesignData 9 5 where
  graph := thetaFourGraph
  conductance := ![4, 7, 7, 7, 7, 7, 7, 7, 7]
  conductance_pos := by intro edge; fin_cases edge <;> norm_num
  weight := fun _ => 1/9
  weight_pos := fun _ => by norm_num
  weight_sum_one := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  isGroundConnected := thetaFourGraph_isGroundConnected

/-- The `Theta_4` weighted design at size `(9,5)`. -/
noncomputable def thetaFourDesign : WeightedDesign 9 5 := graphicDesign thetaFourData

/-! ## The gap form in potential drops -/

/-- The potential drops across the nine edges, in closed form. -/
def thetaFourDrop (edge : Fin 9) (potential : Fin 5 → ℝ) : ℝ :=
  ![potential 0 - potential 1, potential 0 - potential 2, potential 0 - potential 3,
    potential 0 - potential 4, potential 0, potential 1 - potential 2,
    potential 1 - potential 3, potential 1 - potential 4, potential 1] edge

/-- The potential drop across edge 0. -/
theorem thetaFourDrop_zero (potential : Fin 5 → ℝ) :
    thetaFourDrop 0 potential = potential 0 - potential 1 := rfl

/-- The potential drop across edge 1. -/
theorem thetaFourDrop_one (potential : Fin 5 → ℝ) :
    thetaFourDrop 1 potential = potential 0 - potential 2 := rfl

/-- The potential drop across edge 2. -/
theorem thetaFourDrop_two (potential : Fin 5 → ℝ) :
    thetaFourDrop 2 potential = potential 0 - potential 3 := rfl

/-- The potential drop across edge 3. -/
theorem thetaFourDrop_three (potential : Fin 5 → ℝ) :
    thetaFourDrop 3 potential = potential 0 - potential 4 := rfl

/-- The potential drop across edge 4. -/
theorem thetaFourDrop_four (potential : Fin 5 → ℝ) :
    thetaFourDrop 4 potential = potential 0 := rfl

/-- The potential drop across edge 5. -/
theorem thetaFourDrop_five (potential : Fin 5 → ℝ) :
    thetaFourDrop 5 potential = potential 1 - potential 2 := rfl

/-- The potential drop across edge 6. -/
theorem thetaFourDrop_six (potential : Fin 5 → ℝ) :
    thetaFourDrop 6 potential = potential 1 - potential 3 := rfl

/-- The potential drop across edge 7. -/
theorem thetaFourDrop_seven (potential : Fin 5 → ℝ) :
    thetaFourDrop 7 potential = potential 1 - potential 4 := rfl

/-- The potential drop across edge 8. -/
theorem thetaFourDrop_eight (potential : Fin 5 → ℝ) :
    thetaFourDrop 8 potential = potential 1 := rfl

/-- The conductance of edge 0. -/
theorem thetaFourConductance_zero : thetaFourData.conductance 0 = 4 := rfl

/-- The conductance of edge 1. -/
theorem thetaFourConductance_one : thetaFourData.conductance 1 = 7 := rfl

/-- The conductance of edge 2. -/
theorem thetaFourConductance_two : thetaFourData.conductance 2 = 7 := rfl

/-- The conductance of edge 3. -/
theorem thetaFourConductance_three : thetaFourData.conductance 3 = 7 := rfl

/-- The conductance of edge 4. -/
theorem thetaFourConductance_four : thetaFourData.conductance 4 = 7 := rfl

/-- The conductance of edge 5. -/
theorem thetaFourConductance_five : thetaFourData.conductance 5 = 7 := rfl

/-- The conductance of edge 6. -/
theorem thetaFourConductance_six : thetaFourData.conductance 6 = 7 := rfl

/-- The conductance of edge 7. -/
theorem thetaFourConductance_seven : thetaFourData.conductance 7 = 7 := rfl

/-- The conductance of edge 8. -/
theorem thetaFourConductance_eight : thetaFourData.conductance 8 = 7 := rfl

/-- The closed-form drops ARE the grounded potential differences. -/
theorem thetaFourDrop_eq_grounded (edge : Fin 9) (potential : Fin 5 → ℝ) :
    thetaFourDrop edge potential
      = groundedPotential potential (thetaFourData.graph.edgeTail edge)
        - groundedPotential potential (thetaFourData.graph.edgeHead edge) := by
  fin_cases edge <;>
    simp [thetaFourDrop, thetaFourData, thetaFourGraph, groundedPotential, Fin.snoc] <;>
    rfl

/-- **The gap form, selected minus full.** -/
theorem thetaFourGap_form (edgeSet : Finset (Fin 9)) (potential : Fin 5 → ℝ) :
    potential ⬝ᵥ ((thetaFourData.selectedLaplacian edgeSet
        - thetaFourData.fullLaplacian) *ᵥ potential)
      = (∑ edge ∈ edgeSet,
            9 * thetaFourData.conductance edge * thetaFourDrop edge potential ^ 2)
        - ∑ edge : Fin 9,
            thetaFourData.conductance edge * thetaFourDrop edge potential ^ 2 := by
  rw [Matrix.sub_mulVec, dotProduct_sub, GraphDesignData.selectedLaplacian,
    GraphDesignData.fullLaplacian, laplacianOn_form, laplacianOn_form]
  refine congrArg₂ _ (Finset.sum_congr rfl fun edge _ => ?_)
    (Finset.sum_congr rfl fun edge _ => ?_)
  · have hweight : thetaFourData.weight edge = 1 / 9 := by
      fin_cases edge <;> rfl
    rw [thetaFourDrop_eq_grounded, hweight]; ring
  · rw [thetaFourDrop_eq_grounded]

/-- **The gap form over the whole edge set**, with the selection as an
indicator. -/
theorem thetaFourGap_form_indicator (edgeSet : Finset (Fin 9)) (potential : Fin 5 → ℝ) :
    potential ⬝ᵥ ((thetaFourData.selectedLaplacian edgeSet
        - thetaFourData.fullLaplacian) *ᵥ potential)
      = ∑ edge : Fin 9, ((if edge ∈ edgeSet then (9 : ℝ) else 0) - 1)
          * thetaFourData.conductance edge * thetaFourDrop edge potential ^ 2 := by
  have hsplit : ∑ edge ∈ edgeSet,
        9 * thetaFourData.conductance edge * thetaFourDrop edge potential ^ 2
      = ∑ edge : Fin 9, if edge ∈ edgeSet then
          9 * thetaFourData.conductance edge * thetaFourDrop edge potential ^ 2
        else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [thetaFourGap_form, hsplit, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun edge _ => ?_
  by_cases hmem : edge ∈ edgeSet
  · rw [if_pos hmem, if_pos hmem]; ring
  · rw [if_neg hmem, if_neg hmem]; ring

/-- **The gap form, edge by edge.** -/
theorem thetaFourGap_form_expanded (edgeSet : Finset (Fin 9)) (potential : Fin 5 → ℝ) :
    potential ⬝ᵥ ((thetaFourData.selectedLaplacian edgeSet
        - thetaFourData.fullLaplacian) *ᵥ potential)
        = ((if (0 : Fin 9) ∈ edgeSet then (9 : ℝ) else 0) - 1) * 4
          * (potential 0 - potential 1) ^ 2
          + ((if (1 : Fin 9) ∈ edgeSet then (9 : ℝ) else 0) - 1) * 7
          * (potential 0 - potential 2) ^ 2
          + ((if (2 : Fin 9) ∈ edgeSet then (9 : ℝ) else 0) - 1) * 7
          * (potential 0 - potential 3) ^ 2
          + ((if (3 : Fin 9) ∈ edgeSet then (9 : ℝ) else 0) - 1) * 7
          * (potential 0 - potential 4) ^ 2
          + ((if (4 : Fin 9) ∈ edgeSet then (9 : ℝ) else 0) - 1) * 7
          * potential 0 ^ 2
          + ((if (5 : Fin 9) ∈ edgeSet then (9 : ℝ) else 0) - 1) * 7
          * (potential 1 - potential 2) ^ 2
          + ((if (6 : Fin 9) ∈ edgeSet then (9 : ℝ) else 0) - 1) * 7
          * (potential 1 - potential 3) ^ 2
          + ((if (7 : Fin 9) ∈ edgeSet then (9 : ℝ) else 0) - 1) * 7
          * (potential 1 - potential 4) ^ 2
          + ((if (8 : Fin 9) ∈ edgeSet then (9 : ℝ) else 0) - 1) * 7
          * potential 1 ^ 2 := by
  rw [thetaFourGap_form_indicator, thetaFour_sum_univ_nine]
  simp only [thetaFourDrop_zero, thetaFourDrop_one, thetaFourDrop_two,
    thetaFourDrop_three, thetaFourDrop_four, thetaFourDrop_five, thetaFourDrop_six,
    thetaFourDrop_seven, thetaFourDrop_eight, thetaFourConductance_zero,
    thetaFourConductance_one, thetaFourConductance_two, thetaFourConductance_three,
    thetaFourConductance_four, thetaFourConductance_five, thetaFourConductance_six,
    thetaFourConductance_seven, thetaFourConductance_eight]

/-- **The gap form at an explicit potential.** -/
theorem thetaFourGap_form_scalars (edgeSet : Finset (Fin 9))
    (hubZero hubOne midTwo midThree midFour : ℝ) :
    (![hubZero, hubOne, midTwo, midThree, midFour] : Fin 5 → ℝ) ⬝ᵥ
        ((thetaFourData.selectedLaplacian edgeSet - thetaFourData.fullLaplacian) *ᵥ
          ![hubZero, hubOne, midTwo, midThree, midFour])
        = ((if (0 : Fin 9) ∈ edgeSet then (9 : ℝ) else 0) - 1) * 4
          * (hubZero - hubOne) ^ 2
          + ((if (1 : Fin 9) ∈ edgeSet then (9 : ℝ) else 0) - 1) * 7
          * (hubZero - midTwo) ^ 2
          + ((if (2 : Fin 9) ∈ edgeSet then (9 : ℝ) else 0) - 1) * 7
          * (hubZero - midThree) ^ 2
          + ((if (3 : Fin 9) ∈ edgeSet then (9 : ℝ) else 0) - 1) * 7
          * (hubZero - midFour) ^ 2
          + ((if (4 : Fin 9) ∈ edgeSet then (9 : ℝ) else 0) - 1) * 7
          * hubZero ^ 2
          + ((if (5 : Fin 9) ∈ edgeSet then (9 : ℝ) else 0) - 1) * 7
          * (hubOne - midTwo) ^ 2
          + ((if (6 : Fin 9) ∈ edgeSet then (9 : ℝ) else 0) - 1) * 7
          * (hubOne - midThree) ^ 2
          + ((if (7 : Fin 9) ∈ edgeSet then (9 : ℝ) else 0) - 1) * 7
          * (hubOne - midFour) ^ 2
          + ((if (8 : Fin 9) ∈ edgeSet then (9 : ℝ) else 0) - 1) * 7
          * hubOne ^ 2 := by
  have hzero : (![hubZero, hubOne, midTwo, midThree, midFour] : Fin 5 → ℝ) 0 = hubZero := rfl
  have hone : (![hubZero, hubOne, midTwo, midThree, midFour] : Fin 5 → ℝ) 1 = hubOne := rfl
  have htwo : (![hubZero, hubOne, midTwo, midThree, midFour] : Fin 5 → ℝ) 2 = midTwo := rfl
  have hthree : (![hubZero, hubOne, midTwo, midThree, midFour] : Fin 5 → ℝ) 3 = midThree := rfl
  have hfour : (![hubZero, hubOne, midTwo, midThree, midFour] : Fin 5 → ℝ) 4 = midFour := rfl
  rw [thetaFourGap_form_expanded, hzero, hone, htwo, hthree, hfour]

/-! ## The tie -/

/-- A nonzero direction with nonpositive gap form kills strict domination. -/
theorem thetaFourGap_not_posDef_of_direction {edgeSet : Finset (Fin 9)}
    {potential : Fin 5 → ℝ} (hnonzero : potential ≠ 0)
    (hnonpos : potential ⬝ᵥ ((thetaFourData.selectedLaplacian edgeSet
      - thetaFourData.fullLaplacian) *ᵥ potential) ≤ 0) :
    ¬ (thetaFourData.selectedLaplacian edgeSet - thetaFourData.fullLaplacian).PosDef := by
  intro hposDef
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hposDef).2 hnonzero
  rw [star_trivial] at hpos
  linarith

/-- A vector with one nonzero coordinate is nonzero. -/
theorem thetaFourWitness_ne_zero (potential : Fin 5 → ℝ) (coord : Fin 5) (value : ℝ)
    (hvalue : potential coord = value) (hne : value ≠ 0) : potential ≠ 0 := by
  intro hzero
  exact hne (by rw [← hvalue, hzero]; rfl)

/-- **The hub star with the chord dominates weakly.** -/
theorem thetaFourDesign_dominates_hubStar :
    Dominates thetaFourDesign ({0, 1, 2, 3, 4} : Finset (Fin 9)) := by
  rw [thetaFourDesign, graphicDesign_dominates_iff]
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun potential => ?_⟩
  · refine isHermitian_of_transpose_eq ?_
    rw [Matrix.transpose_sub, thetaFourData.selectedLaplacian_transpose,
      thetaFourData.fullLaplacian_transpose]
  · rw [star_trivial, thetaFourGap_form_expanded]
    norm_num +decide
    nlinarith [sq_nonneg (32 * potential 0 - 4 * potential 1 - 7 * potential 2
        - 7 * potential 3 - 7 * potential 4),
      sq_nonneg (3 * potential 2 - potential 3 - potential 4),
      sq_nonneg (2 * potential 3 - potential 4), sq_nonneg (potential 4)]

/-- **The one hundred and twenty-six five-subsets of a nine-element index
set.** -/
theorem thetaFourFiveSubsets : ∀ edgeSet : Finset (Fin 9), edgeSet.card = 5 →
    edgeSet = ({0, 1, 2, 3, 4} : Finset (Fin 9)) ∨
      edgeSet = ({0, 1, 2, 3, 5} : Finset (Fin 9)) ∨
      edgeSet = ({0, 1, 2, 3, 6} : Finset (Fin 9)) ∨
      edgeSet = ({0, 1, 2, 3, 7} : Finset (Fin 9)) ∨
      edgeSet = ({0, 1, 2, 3, 8} : Finset (Fin 9)) ∨
      edgeSet = ({0, 1, 2, 4, 5} : Finset (Fin 9)) ∨
      edgeSet = ({0, 1, 2, 4, 6} : Finset (Fin 9)) ∨
      edgeSet = ({0, 1, 2, 4, 7} : Finset (Fin 9)) ∨
      edgeSet = ({0, 1, 2, 4, 8} : Finset (Fin 9)) ∨
      edgeSet = ({0, 1, 2, 5, 6} : Finset (Fin 9)) ∨
      edgeSet = ({0, 1, 2, 5, 7} : Finset (Fin 9)) ∨
      edgeSet = ({0, 1, 2, 5, 8} : Finset (Fin 9)) ∨
      edgeSet = ({0, 1, 2, 6, 7} : Finset (Fin 9)) ∨
      edgeSet = ({0, 1, 2, 6, 8} : Finset (Fin 9)) ∨
      edgeSet = ({0, 1, 2, 7, 8} : Finset (Fin 9)) ∨
      edgeSet = ({0, 1, 3, 4, 5} : Finset (Fin 9)) ∨
      edgeSet = ({0, 1, 3, 4, 6} : Finset (Fin 9)) ∨
      edgeSet = ({0, 1, 3, 4, 7} : Finset (Fin 9)) ∨
      edgeSet = ({0, 1, 3, 4, 8} : Finset (Fin 9)) ∨
      edgeSet = ({0, 1, 3, 5, 6} : Finset (Fin 9)) ∨
      edgeSet = ({0, 1, 3, 5, 7} : Finset (Fin 9)) ∨
      edgeSet = ({0, 1, 3, 5, 8} : Finset (Fin 9)) ∨
      edgeSet = ({0, 1, 3, 6, 7} : Finset (Fin 9)) ∨
      edgeSet = ({0, 1, 3, 6, 8} : Finset (Fin 9)) ∨
      edgeSet = ({0, 1, 3, 7, 8} : Finset (Fin 9)) ∨
      edgeSet = ({0, 1, 4, 5, 6} : Finset (Fin 9)) ∨
      edgeSet = ({0, 1, 4, 5, 7} : Finset (Fin 9)) ∨
      edgeSet = ({0, 1, 4, 5, 8} : Finset (Fin 9)) ∨
      edgeSet = ({0, 1, 4, 6, 7} : Finset (Fin 9)) ∨
      edgeSet = ({0, 1, 4, 6, 8} : Finset (Fin 9)) ∨
      edgeSet = ({0, 1, 4, 7, 8} : Finset (Fin 9)) ∨
      edgeSet = ({0, 1, 5, 6, 7} : Finset (Fin 9)) ∨
      edgeSet = ({0, 1, 5, 6, 8} : Finset (Fin 9)) ∨
      edgeSet = ({0, 1, 5, 7, 8} : Finset (Fin 9)) ∨
      edgeSet = ({0, 1, 6, 7, 8} : Finset (Fin 9)) ∨
      edgeSet = ({0, 2, 3, 4, 5} : Finset (Fin 9)) ∨
      edgeSet = ({0, 2, 3, 4, 6} : Finset (Fin 9)) ∨
      edgeSet = ({0, 2, 3, 4, 7} : Finset (Fin 9)) ∨
      edgeSet = ({0, 2, 3, 4, 8} : Finset (Fin 9)) ∨
      edgeSet = ({0, 2, 3, 5, 6} : Finset (Fin 9)) ∨
      edgeSet = ({0, 2, 3, 5, 7} : Finset (Fin 9)) ∨
      edgeSet = ({0, 2, 3, 5, 8} : Finset (Fin 9)) ∨
      edgeSet = ({0, 2, 3, 6, 7} : Finset (Fin 9)) ∨
      edgeSet = ({0, 2, 3, 6, 8} : Finset (Fin 9)) ∨
      edgeSet = ({0, 2, 3, 7, 8} : Finset (Fin 9)) ∨
      edgeSet = ({0, 2, 4, 5, 6} : Finset (Fin 9)) ∨
      edgeSet = ({0, 2, 4, 5, 7} : Finset (Fin 9)) ∨
      edgeSet = ({0, 2, 4, 5, 8} : Finset (Fin 9)) ∨
      edgeSet = ({0, 2, 4, 6, 7} : Finset (Fin 9)) ∨
      edgeSet = ({0, 2, 4, 6, 8} : Finset (Fin 9)) ∨
      edgeSet = ({0, 2, 4, 7, 8} : Finset (Fin 9)) ∨
      edgeSet = ({0, 2, 5, 6, 7} : Finset (Fin 9)) ∨
      edgeSet = ({0, 2, 5, 6, 8} : Finset (Fin 9)) ∨
      edgeSet = ({0, 2, 5, 7, 8} : Finset (Fin 9)) ∨
      edgeSet = ({0, 2, 6, 7, 8} : Finset (Fin 9)) ∨
      edgeSet = ({0, 3, 4, 5, 6} : Finset (Fin 9)) ∨
      edgeSet = ({0, 3, 4, 5, 7} : Finset (Fin 9)) ∨
      edgeSet = ({0, 3, 4, 5, 8} : Finset (Fin 9)) ∨
      edgeSet = ({0, 3, 4, 6, 7} : Finset (Fin 9)) ∨
      edgeSet = ({0, 3, 4, 6, 8} : Finset (Fin 9)) ∨
      edgeSet = ({0, 3, 4, 7, 8} : Finset (Fin 9)) ∨
      edgeSet = ({0, 3, 5, 6, 7} : Finset (Fin 9)) ∨
      edgeSet = ({0, 3, 5, 6, 8} : Finset (Fin 9)) ∨
      edgeSet = ({0, 3, 5, 7, 8} : Finset (Fin 9)) ∨
      edgeSet = ({0, 3, 6, 7, 8} : Finset (Fin 9)) ∨
      edgeSet = ({0, 4, 5, 6, 7} : Finset (Fin 9)) ∨
      edgeSet = ({0, 4, 5, 6, 8} : Finset (Fin 9)) ∨
      edgeSet = ({0, 4, 5, 7, 8} : Finset (Fin 9)) ∨
      edgeSet = ({0, 4, 6, 7, 8} : Finset (Fin 9)) ∨
      edgeSet = ({0, 5, 6, 7, 8} : Finset (Fin 9)) ∨
      edgeSet = ({1, 2, 3, 4, 5} : Finset (Fin 9)) ∨
      edgeSet = ({1, 2, 3, 4, 6} : Finset (Fin 9)) ∨
      edgeSet = ({1, 2, 3, 4, 7} : Finset (Fin 9)) ∨
      edgeSet = ({1, 2, 3, 4, 8} : Finset (Fin 9)) ∨
      edgeSet = ({1, 2, 3, 5, 6} : Finset (Fin 9)) ∨
      edgeSet = ({1, 2, 3, 5, 7} : Finset (Fin 9)) ∨
      edgeSet = ({1, 2, 3, 5, 8} : Finset (Fin 9)) ∨
      edgeSet = ({1, 2, 3, 6, 7} : Finset (Fin 9)) ∨
      edgeSet = ({1, 2, 3, 6, 8} : Finset (Fin 9)) ∨
      edgeSet = ({1, 2, 3, 7, 8} : Finset (Fin 9)) ∨
      edgeSet = ({1, 2, 4, 5, 6} : Finset (Fin 9)) ∨
      edgeSet = ({1, 2, 4, 5, 7} : Finset (Fin 9)) ∨
      edgeSet = ({1, 2, 4, 5, 8} : Finset (Fin 9)) ∨
      edgeSet = ({1, 2, 4, 6, 7} : Finset (Fin 9)) ∨
      edgeSet = ({1, 2, 4, 6, 8} : Finset (Fin 9)) ∨
      edgeSet = ({1, 2, 4, 7, 8} : Finset (Fin 9)) ∨
      edgeSet = ({1, 2, 5, 6, 7} : Finset (Fin 9)) ∨
      edgeSet = ({1, 2, 5, 6, 8} : Finset (Fin 9)) ∨
      edgeSet = ({1, 2, 5, 7, 8} : Finset (Fin 9)) ∨
      edgeSet = ({1, 2, 6, 7, 8} : Finset (Fin 9)) ∨
      edgeSet = ({1, 3, 4, 5, 6} : Finset (Fin 9)) ∨
      edgeSet = ({1, 3, 4, 5, 7} : Finset (Fin 9)) ∨
      edgeSet = ({1, 3, 4, 5, 8} : Finset (Fin 9)) ∨
      edgeSet = ({1, 3, 4, 6, 7} : Finset (Fin 9)) ∨
      edgeSet = ({1, 3, 4, 6, 8} : Finset (Fin 9)) ∨
      edgeSet = ({1, 3, 4, 7, 8} : Finset (Fin 9)) ∨
      edgeSet = ({1, 3, 5, 6, 7} : Finset (Fin 9)) ∨
      edgeSet = ({1, 3, 5, 6, 8} : Finset (Fin 9)) ∨
      edgeSet = ({1, 3, 5, 7, 8} : Finset (Fin 9)) ∨
      edgeSet = ({1, 3, 6, 7, 8} : Finset (Fin 9)) ∨
      edgeSet = ({1, 4, 5, 6, 7} : Finset (Fin 9)) ∨
      edgeSet = ({1, 4, 5, 6, 8} : Finset (Fin 9)) ∨
      edgeSet = ({1, 4, 5, 7, 8} : Finset (Fin 9)) ∨
      edgeSet = ({1, 4, 6, 7, 8} : Finset (Fin 9)) ∨
      edgeSet = ({1, 5, 6, 7, 8} : Finset (Fin 9)) ∨
      edgeSet = ({2, 3, 4, 5, 6} : Finset (Fin 9)) ∨
      edgeSet = ({2, 3, 4, 5, 7} : Finset (Fin 9)) ∨
      edgeSet = ({2, 3, 4, 5, 8} : Finset (Fin 9)) ∨
      edgeSet = ({2, 3, 4, 6, 7} : Finset (Fin 9)) ∨
      edgeSet = ({2, 3, 4, 6, 8} : Finset (Fin 9)) ∨
      edgeSet = ({2, 3, 4, 7, 8} : Finset (Fin 9)) ∨
      edgeSet = ({2, 3, 5, 6, 7} : Finset (Fin 9)) ∨
      edgeSet = ({2, 3, 5, 6, 8} : Finset (Fin 9)) ∨
      edgeSet = ({2, 3, 5, 7, 8} : Finset (Fin 9)) ∨
      edgeSet = ({2, 3, 6, 7, 8} : Finset (Fin 9)) ∨
      edgeSet = ({2, 4, 5, 6, 7} : Finset (Fin 9)) ∨
      edgeSet = ({2, 4, 5, 6, 8} : Finset (Fin 9)) ∨
      edgeSet = ({2, 4, 5, 7, 8} : Finset (Fin 9)) ∨
      edgeSet = ({2, 4, 6, 7, 8} : Finset (Fin 9)) ∨
      edgeSet = ({2, 5, 6, 7, 8} : Finset (Fin 9)) ∨
      edgeSet = ({3, 4, 5, 6, 7} : Finset (Fin 9)) ∨
      edgeSet = ({3, 4, 5, 6, 8} : Finset (Fin 9)) ∨
      edgeSet = ({3, 4, 5, 7, 8} : Finset (Fin 9)) ∨
      edgeSet = ({3, 4, 6, 7, 8} : Finset (Fin 9)) ∨
      edgeSet = ({3, 5, 6, 7, 8} : Finset (Fin 9)) ∨
      edgeSet = ({4, 5, 6, 7, 8} : Finset (Fin 9)) := by decide

/-- **No five-subset dominates strictly.** -/
theorem thetaFourDesign_no_strictDominator (edgeSet : Finset (Fin 9))
    (hcard : edgeSet.card = 5) :
    ¬ (subsetSum thetaFourDesign edgeSet - 1).PosDef := by
  rw [thetaFourDesign, graphicDesign_posDef_iff]
  rcases thetaFourFiveSubsets edgeSet hcard with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h
  -- {0, 1, 2, 3, 4}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![1, 8, 0, 0, 0] 0 1 rfl one_ne_zero)
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {0, 1, 2, 3, 5}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![1, 1, 1, 1, 1] 0 1 rfl one_ne_zero)
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {0, 1, 2, 3, 6}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![1, 1, 1, 1, 1] 0 1 rfl one_ne_zero)
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {0, 1, 2, 3, 7}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![1, 1, 1, 1, 1] 0 1 rfl one_ne_zero)
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {0, 1, 2, 3, 8}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![8, 1, 9, 9, 9] 0 8 rfl (by norm_num))
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {0, 1, 2, 4, 5}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![0, 0, 0, 0, 1] 4 1 rfl one_ne_zero)
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {0, 1, 2, 4, 6}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![0, 0, 0, 0, 1] 4 1 rfl one_ne_zero)
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {0, 1, 2, 4, 7}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![1, 8, 0, 0, 9] 0 1 rfl one_ne_zero)
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {0, 1, 2, 4, 8}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![0, 0, 0, 0, 1] 4 1 rfl one_ne_zero)
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {0, 1, 2, 5, 6}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![1, 1, 1, 1, 0] 0 1 rfl one_ne_zero)
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {0, 1, 2, 5, 7}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![1, 1, 1, 1, 1] 0 1 rfl one_ne_zero)
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {0, 1, 2, 5, 8}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![0, 0, 0, 0, 1] 4 1 rfl one_ne_zero)
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {0, 1, 2, 6, 7}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![1, 1, 1, 1, 1] 0 1 rfl one_ne_zero)
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {0, 1, 2, 6, 8}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![0, 0, 0, 0, 1] 4 1 rfl one_ne_zero)
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {0, 1, 2, 7, 8}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![8, 1, 9, 9, 0] 0 8 rfl (by norm_num))
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {0, 1, 3, 4, 5}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![0, 0, 0, 1, 0] 3 1 rfl one_ne_zero)
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {0, 1, 3, 4, 6}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![1, 8, 0, 9, 0] 0 1 rfl one_ne_zero)
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {0, 1, 3, 4, 7}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![0, 0, 0, 1, 0] 3 1 rfl one_ne_zero)
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {0, 1, 3, 4, 8}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![0, 0, 0, 1, 0] 3 1 rfl one_ne_zero)
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {0, 1, 3, 5, 6}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![1, 1, 1, 1, 1] 0 1 rfl one_ne_zero)
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {0, 1, 3, 5, 7}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![0, 0, 0, 1, 0] 3 1 rfl one_ne_zero)
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {0, 1, 3, 5, 8}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![0, 0, 0, 1, 0] 3 1 rfl one_ne_zero)
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {0, 1, 3, 6, 7}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![1, 1, 1, 1, 1] 0 1 rfl one_ne_zero)
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {0, 1, 3, 6, 8}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![8, 1, 9, 0, 9] 0 8 rfl (by norm_num))
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {0, 1, 3, 7, 8}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![0, 0, 0, 1, 0] 3 1 rfl one_ne_zero)
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {0, 1, 4, 5, 6}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![0, 0, 0, 0, 1] 4 1 rfl one_ne_zero)
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {0, 1, 4, 5, 7}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![0, 0, 0, 1, 0] 3 1 rfl one_ne_zero)
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {0, 1, 4, 5, 8}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![0, 0, 0, 1, 0] 3 1 rfl one_ne_zero)
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {0, 1, 4, 6, 7}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![1, 8, 0, 9, 9] 0 1 rfl one_ne_zero)
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {0, 1, 4, 6, 8}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![0, 0, 0, 0, 1] 4 1 rfl one_ne_zero)
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {0, 1, 4, 7, 8}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![0, 0, 0, 1, 0] 3 1 rfl one_ne_zero)
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {0, 1, 5, 6, 7}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![1, 1, 1, 1, 1] 0 1 rfl one_ne_zero)
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {0, 1, 5, 6, 8}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![0, 0, 0, 0, 1] 4 1 rfl one_ne_zero)
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {0, 1, 5, 7, 8}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![0, 0, 0, 1, 0] 3 1 rfl one_ne_zero)
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {0, 1, 6, 7, 8}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![8, 1, 9, 0, 0] 0 8 rfl (by norm_num))
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {0, 2, 3, 4, 5}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![1, 8, 9, 0, 0] 0 1 rfl one_ne_zero)
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {0, 2, 3, 4, 6}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![0, 0, 1, 0, 0] 2 1 rfl one_ne_zero)
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {0, 2, 3, 4, 7}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![0, 0, 1, 0, 0] 2 1 rfl one_ne_zero)
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {0, 2, 3, 4, 8}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![0, 0, 1, 0, 0] 2 1 rfl one_ne_zero)
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {0, 2, 3, 5, 6}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![1, 1, 1, 1, 1] 0 1 rfl one_ne_zero)
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {0, 2, 3, 5, 7}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![1, 1, 1, 1, 1] 0 1 rfl one_ne_zero)
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {0, 2, 3, 5, 8}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![8, 1, 0, 9, 9] 0 8 rfl (by norm_num))
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {0, 2, 3, 6, 7}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![0, 0, 1, 0, 0] 2 1 rfl one_ne_zero)
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {0, 2, 3, 6, 8}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![0, 0, 1, 0, 0] 2 1 rfl one_ne_zero)
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {0, 2, 3, 7, 8}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![0, 0, 1, 0, 0] 2 1 rfl one_ne_zero)
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {0, 2, 4, 5, 6}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![0, 0, 0, 0, 1] 4 1 rfl one_ne_zero)
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {0, 2, 4, 5, 7}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![1, 8, 9, 0, 9] 0 1 rfl one_ne_zero)
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {0, 2, 4, 5, 8}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![0, 0, 0, 0, 1] 4 1 rfl one_ne_zero)
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {0, 2, 4, 6, 7}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![0, 0, 1, 0, 0] 2 1 rfl one_ne_zero)
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {0, 2, 4, 6, 8}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![0, 0, 1, 0, 0] 2 1 rfl one_ne_zero)
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {0, 2, 4, 7, 8}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![0, 0, 1, 0, 0] 2 1 rfl one_ne_zero)
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {0, 2, 5, 6, 7}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![1, 1, 1, 1, 1] 0 1 rfl one_ne_zero)
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {0, 2, 5, 6, 8}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![0, 0, 0, 0, 1] 4 1 rfl one_ne_zero)
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {0, 2, 5, 7, 8}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![8, 1, 0, 9, 0] 0 8 rfl (by norm_num))
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {0, 2, 6, 7, 8}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![0, 0, 1, 0, 0] 2 1 rfl one_ne_zero)
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {0, 3, 4, 5, 6}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![1, 8, 9, 9, 0] 0 1 rfl one_ne_zero)
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {0, 3, 4, 5, 7}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![0, 0, 0, 1, 0] 3 1 rfl one_ne_zero)
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {0, 3, 4, 5, 8}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![0, 0, 0, 1, 0] 3 1 rfl one_ne_zero)
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {0, 3, 4, 6, 7}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![0, 0, 1, 0, 0] 2 1 rfl one_ne_zero)
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {0, 3, 4, 6, 8}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![0, 0, 1, 0, 0] 2 1 rfl one_ne_zero)
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {0, 3, 4, 7, 8}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![0, 0, 1, 0, 0] 2 1 rfl one_ne_zero)
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {0, 3, 5, 6, 7}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![1, 1, 1, 1, 1] 0 1 rfl one_ne_zero)
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {0, 3, 5, 6, 8}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![8, 1, 0, 0, 9] 0 8 rfl (by norm_num))
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {0, 3, 5, 7, 8}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![0, 0, 0, 1, 0] 3 1 rfl one_ne_zero)
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {0, 3, 6, 7, 8}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![0, 0, 1, 0, 0] 2 1 rfl one_ne_zero)
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {0, 4, 5, 6, 7}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![1, 8, 9, 9, 9] 0 1 rfl one_ne_zero)
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {0, 4, 5, 6, 8}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![0, 0, 0, 0, 1] 4 1 rfl one_ne_zero)
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {0, 4, 5, 7, 8}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![0, 0, 0, 1, 0] 3 1 rfl one_ne_zero)
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {0, 4, 6, 7, 8}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![0, 0, 1, 0, 0] 2 1 rfl one_ne_zero)
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {0, 5, 6, 7, 8}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![8, 1, 0, 0, 0] 0 8 rfl (by norm_num))
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {1, 2, 3, 4, 5}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![2, 16, 9, 0, 0] 0 2 rfl (by norm_num))
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {1, 2, 3, 4, 6}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![2, 16, 0, 9, 0] 0 2 rfl (by norm_num))
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {1, 2, 3, 4, 7}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![2, 16, 0, 0, 9] 0 2 rfl (by norm_num))
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {1, 2, 3, 4, 8}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![7, (-7), 9, 9, 9] 0 7 rfl (by norm_num))
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {1, 2, 3, 5, 6}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![1, 1, 1, 1, 1] 0 1 rfl one_ne_zero)
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {1, 2, 3, 5, 7}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![1, 1, 1, 1, 1] 0 1 rfl one_ne_zero)
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {1, 2, 3, 5, 8}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![16, 2, 9, 18, 18] 0 16 rfl (by norm_num))
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {1, 2, 3, 6, 7}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![1, 1, 1, 1, 1] 0 1 rfl one_ne_zero)
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {1, 2, 3, 6, 8}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![16, 2, 18, 9, 18] 0 16 rfl (by norm_num))
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {1, 2, 3, 7, 8}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![16, 2, 18, 18, 9] 0 16 rfl (by norm_num))
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {1, 2, 4, 5, 6}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![0, 0, 0, 0, 1] 4 1 rfl one_ne_zero)
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {1, 2, 4, 5, 7}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![2, 16, 9, 0, 18] 0 2 rfl (by norm_num))
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {1, 2, 4, 5, 8}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![0, 0, 0, 0, 1] 4 1 rfl one_ne_zero)
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {1, 2, 4, 6, 7}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![2, 16, 0, 9, 18] 0 2 rfl (by norm_num))
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {1, 2, 4, 6, 8}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![0, 0, 0, 0, 1] 4 1 rfl one_ne_zero)
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {1, 2, 4, 7, 8}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![(-7), 7, (-9), (-9), 9] 0 (-7) rfl (by norm_num))
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {1, 2, 5, 6, 7}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![1, 1, 1, 1, 1] 0 1 rfl one_ne_zero)
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {1, 2, 5, 6, 8}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![0, 0, 0, 0, 1] 4 1 rfl one_ne_zero)
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {1, 2, 5, 7, 8}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![16, 2, 9, 18, 0] 0 16 rfl (by norm_num))
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {1, 2, 6, 7, 8}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![16, 2, 18, 9, 0] 0 16 rfl (by norm_num))
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {1, 3, 4, 5, 6}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![2, 16, 9, 18, 0] 0 2 rfl (by norm_num))
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {1, 3, 4, 5, 7}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![0, 0, 0, 1, 0] 3 1 rfl one_ne_zero)
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {1, 3, 4, 5, 8}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![0, 0, 0, 1, 0] 3 1 rfl one_ne_zero)
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {1, 3, 4, 6, 7}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![2, 16, 0, 18, 9] 0 2 rfl (by norm_num))
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {1, 3, 4, 6, 8}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![7, (-7), 9, (-9), 9] 0 7 rfl (by norm_num))
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {1, 3, 4, 7, 8}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![0, 0, 0, 1, 0] 3 1 rfl one_ne_zero)
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {1, 3, 5, 6, 7}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![1, 1, 1, 1, 1] 0 1 rfl one_ne_zero)
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {1, 3, 5, 6, 8}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![16, 2, 9, 0, 18] 0 16 rfl (by norm_num))
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {1, 3, 5, 7, 8}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![0, 0, 0, 1, 0] 3 1 rfl one_ne_zero)
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {1, 3, 6, 7, 8}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![16, 2, 18, 0, 9] 0 16 rfl (by norm_num))
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {1, 4, 5, 6, 7}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![2, 16, 9, 18, 18] 0 2 rfl (by norm_num))
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {1, 4, 5, 6, 8}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![0, 0, 0, 0, 1] 4 1 rfl one_ne_zero)
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {1, 4, 5, 7, 8}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![0, 0, 0, 1, 0] 3 1 rfl one_ne_zero)
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {1, 4, 6, 7, 8}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![(-7), 7, (-9), 9, 9] 0 (-7) rfl (by norm_num))
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {1, 5, 6, 7, 8}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![16, 2, 9, 0, 0] 0 16 rfl (by norm_num))
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {2, 3, 4, 5, 6}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![2, 16, 18, 9, 0] 0 2 rfl (by norm_num))
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {2, 3, 4, 5, 7}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![2, 16, 18, 0, 9] 0 2 rfl (by norm_num))
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {2, 3, 4, 5, 8}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![7, (-7), (-9), 9, 9] 0 7 rfl (by norm_num))
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {2, 3, 4, 6, 7}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![0, 0, 1, 0, 0] 2 1 rfl one_ne_zero)
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {2, 3, 4, 6, 8}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![0, 0, 1, 0, 0] 2 1 rfl one_ne_zero)
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {2, 3, 4, 7, 8}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![0, 0, 1, 0, 0] 2 1 rfl one_ne_zero)
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {2, 3, 5, 6, 7}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![1, 1, 1, 1, 1] 0 1 rfl one_ne_zero)
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {2, 3, 5, 6, 8}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![16, 2, 0, 9, 18] 0 16 rfl (by norm_num))
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {2, 3, 5, 7, 8}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![16, 2, 0, 18, 9] 0 16 rfl (by norm_num))
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {2, 3, 6, 7, 8}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![0, 0, 1, 0, 0] 2 1 rfl one_ne_zero)
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {2, 4, 5, 6, 7}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![2, 16, 18, 9, 18] 0 2 rfl (by norm_num))
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {2, 4, 5, 6, 8}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![0, 0, 0, 0, 1] 4 1 rfl one_ne_zero)
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {2, 4, 5, 7, 8}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![(-7), 7, 9, (-9), 9] 0 (-7) rfl (by norm_num))
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {2, 4, 6, 7, 8}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![0, 0, 1, 0, 0] 2 1 rfl one_ne_zero)
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {2, 5, 6, 7, 8}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![16, 2, 0, 9, 0] 0 16 rfl (by norm_num))
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {3, 4, 5, 6, 7}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![2, 16, 18, 18, 9] 0 2 rfl (by norm_num))
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {3, 4, 5, 6, 8}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![7, (-7), (-9), (-9), 9] 0 7 rfl (by norm_num))
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {3, 4, 5, 7, 8}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![0, 0, 0, 1, 0] 3 1 rfl one_ne_zero)
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {3, 4, 6, 7, 8}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![0, 0, 1, 0, 0] 2 1 rfl one_ne_zero)
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {3, 5, 6, 7, 8}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![16, 2, 0, 0, 9] 0 16 rfl (by norm_num))
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)
  -- {4, 5, 6, 7, 8}
  · exact thetaFourGap_not_posDef_of_direction
      (thetaFourWitness_ne_zero ![(-7), 7, 9, 9, 9] 0 (-7) rfl (by norm_num))
      (by rw [thetaFourGap_form_scalars]; norm_num +decide)

/-- **`Theta_4` is an exact tie at `(9,5)`.** -/
theorem thetaFourDesign_isTie : IsTie thetaFourDesign :=
  ⟨⟨{0, 1, 2, 3, 4}, by decide, thetaFourDesign_dominates_hubStar⟩,
    thetaFourDesign_no_strictDominator⟩

/-! ## No parallel pair, and the hinge at `(9,5)` -/

/-- The nine reduced incidence rows of `Theta_4`, grounded at the last
vertex. -/
theorem thetaFourEdgeVector_eq (edge : Fin 9) :
    thetaFourData.graph.edgeVector edge
      = ![![1, -1, 0, 0, 0], ![1, 0, -1, 0, 0], ![1, 0, 0, -1, 0], ![1, 0, 0, 0, -1],
          ![1, 0, 0, 0, 0], ![0, 1, -1, 0, 0], ![0, 1, 0, -1, 0], ![0, 1, 0, 0, -1],
          ![0, 1, 0, 0, 0]] edge := by
  funext coord
  fin_cases edge <;> fin_cases coord <;>
    simp [thetaFourData, thetaFourGraph, MultigraphOnGround.edgeVector]

/-- **`Theta_4` has no parallel pair.** -/
theorem not_hasParallelPair_thetaFourDesign : ¬ HasParallelPair thetaFourDesign := by
  rintro ⟨keptLabel, dropLabel, ratio, hdistinct, hparallel⟩
  obtain ⟨scale, hvec⟩ :=
    exists_edgeVector_parallel_of_graphicAtom_parallel thetaFourData keptLabel dropLabel
      hparallel
  rw [thetaFourEdgeVector_eq, thetaFourEdgeVector_eq] at hvec
  have hfirstCoord := congrFun hvec 0
  have hsecondCoord := congrFun hvec 1
  have hthirdCoord := congrFun hvec 2
  have hfourthCoord := congrFun hvec 3
  have hfifthCoord := congrFun hvec 4
  clear hvec hparallel
  fin_cases keptLabel <;> fin_cases dropLabel
  all_goals (try exact absurd rfl hdistinct)
  all_goals (try norm_num [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.tail_cons,
    Matrix.head_cons] at hfirstCoord)
  all_goals (try norm_num [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.tail_cons,
    Matrix.head_cons] at hsecondCoord)
  all_goals (try norm_num [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.tail_cons,
    Matrix.head_cons] at hthirdCoord)
  all_goals (try norm_num [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.tail_cons,
    Matrix.head_cons] at hfourthCoord)
  all_goals (try norm_num [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.tail_cons,
    Matrix.head_cons] at hfifthCoord)
  all_goals linarith

/-- **The hinge is FALSE at `(9,5)`.**  `Theta_4` is an exact tie with no
parallel pair.  The cell `(9,5)` sits one below the rank-five floor `10`. -/
theorem not_hingeHoldsAtSize_nine_five : ¬ HingeHoldsAtSize 9 5 :=
  fun hhinge =>
    not_hasParallelPair_thetaFourDesign (hhinge thetaFourDesign thetaFourDesign_isTie)

/-- **THE RANK-FIVE FLOOR IS SHARP.** -/
theorem hingeFloorSharp_rank_five :
    9 + 1 = 2 * 5 ∧ ¬ HingeHoldsAtSize 9 5 :=
  ⟨by norm_num, not_hingeHoldsAtSize_nine_five⟩

end Gtz
