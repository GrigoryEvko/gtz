/-
# The `K4` census at `(6,3)`: the four stars, and the counting ledger

`K4` is the ONLY simple graph with six edges and rank three — rank three forces
four vertices, and a simple graph on four vertices has at most six edges — so the
`K4` designs are exactly the PRIMITIVE graphic `(6,3)` designs.  The campaign
owns the object (`Gtz.completeFourData`, and `Gtz.not_hasParallelPair_completeFourDesign`
for its primitivity) and owns ONE of its twenty triples
(`Gtz.completeFourData_dominates_strictly`, the star at the ground).  It does not
own the CENSUS.  This module computes it, at two conductance profiles, exactly
and rationally.

## The star census

  **`Gtz.card_dominatingFamily_completeFourDesign` — at unit conductance and
  uniform weight the dominating triples of `K4` are EXACTLY THE FOUR STARS.**

Twenty triples, four dominators, and the four are the vertex stars — one per
vertex of `K4`, the complement of each being a TRIANGLE.  The sixteen refusals
each come with an explicit small integer potential at which the gap form is
negative, so the census is a finite rational certificate end to end.

The mechanism is the COMPLEMENT LAW `Gtz.k4_gapValue_complement`: at a graphic
design the gap form of an edge set splits as

    `Σ_{e ∈ S} (c_e/w_e − c_e)·(dφ_e)²  −  Σ_{e ∉ S} c_e·(dφ_e)²` ,

the INSIDE EXCESS against the OUTSIDE network.  At a star of `K4` the outside is
a triangle, so a star dominates exactly when a diagonal form beats a triangle
Laplacian — the star-versus-triangle comparison.

## The heavy census, and the ledger

  **`Gtz.card_dominatingFamily_k4HeavyDesign`** — at conductance `(3,3,3,1,1,1)`
  (three on the star at the ground, one on the complementary triangle) with
  weight proportional to conductance, the count is TEN.

Ten is exactly the smallest dominating count MEASURED at any `(6,3)` tie.  So:

  **`Gtz.exists_isPrimitiveDesign_sixThree_ten_le_card_dominatingFamily`** — a
  PRIMITIVE `(6,3)` design attains ten dominating triples.

That is a kernel witness against the counting programme R1.c(i), which asked for
a CAP on the dominating count of a primitive `(6,3)` design strictly below a
FLOOR for `(6,3)` ties.  No such cap exists below ten, and ten is already the
measured floor, so the two bounds cannot separate.  The pair
`Gtz.card_dominatingFamily_completeFourDesign` and
`Gtz.card_dominatingFamily_k4HeavyDesign` also shows the count is not a function
of the matroid: the same six directions carry four dominators at one weighting
and ten at another.

## What is NOT proved here

Whether SOME `K4` design is a tie.  Both designs here carry a strictly dominating
triple, so neither is one, but the general `K4` design has eleven free parameters
and the question is open.  It is exactly the residual primitive graphic stratum
of `Gtz.HingeHoldsAtSize 6 3`: `Gtz.hasAllSixDirections_of_not_hasParallelPair`
already reduces every parallel-free graphic rank-three design on six or more
edges to `K4`.

[MEASURED, `scratchpad/domcount`.  The two censuses were computed in exact
rational arithmetic before being mechanized, and agree with the double-precision
sweep.  Over the `K4` stratum the quantity `max over the twenty triples of
(λ_min(S_C) − 1)` was minimized by adversarial descent from 3000 restarts in long
double: it stays POSITIVE and its infimum zero is approached only as the design
degenerates (one edge weight to one, the others to `1e-8`), never at an interior
point.  The four stars alone do NOT suffice: the best star margin reaches
`−0.61`.]
-/
import Gtz.Wave.PivotFourDominatingTriples
import Gtz.Design.SpGraphicCap

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4000000

namespace Gtz

open Matrix Finset

/-! ## 1. The drops of `K4`, and the gap form -/

/-- The six potential drops of `K4` in the three reduced coordinates: the three
star edges at the ground read a single coordinate, the three triangle edges read
a difference. -/
def completeFourDrop (reducedPotential : Fin 3 → ℝ) : Fin 6 → ℝ :=
  ![reducedPotential 0, reducedPotential 1, reducedPotential 2,
    reducedPotential 0 - reducedPotential 1, reducedPotential 0 - reducedPotential 2,
    reducedPotential 1 - reducedPotential 2]

@[simp] theorem completeFourDrop_zero (u : Fin 3 → ℝ) : completeFourDrop u 0 = u 0 := rfl
@[simp] theorem completeFourDrop_one (u : Fin 3 → ℝ) : completeFourDrop u 1 = u 1 := rfl
@[simp] theorem completeFourDrop_two (u : Fin 3 → ℝ) : completeFourDrop u 2 = u 2 := rfl
@[simp] theorem completeFourDrop_three (u : Fin 3 → ℝ) :
    completeFourDrop u 3 = u 0 - u 1 := rfl
@[simp] theorem completeFourDrop_four (u : Fin 3 → ℝ) :
    completeFourDrop u 4 = u 0 - u 2 := rfl
@[simp] theorem completeFourDrop_five (u : Fin 3 → ℝ) :
    completeFourDrop u 5 = u 1 - u 2 := rfl

/-- The drop of an edge is the grounded potential difference across it. -/
theorem completeFourDrop_spec (reducedPotential : Fin 3 → ℝ) (edge : Fin 6) :
    groundedPotential reducedPotential (completeFourGraph.edgeTail edge)
        - groundedPotential reducedPotential (completeFourGraph.edgeHead edge)
      = completeFourDrop reducedPotential edge := by
  have hzero := groundedPotential_four_zero reducedPotential
  have hone := groundedPotential_four_one reducedPotential
  have htwo := groundedPotential_four_two reducedPotential
  have hthree := groundedPotential_four_three reducedPotential
  fin_cases edge
  · show groundedPotential reducedPotential 0 - groundedPotential reducedPotential 3
        = reducedPotential 0
    rw [hzero, hthree, sub_zero]
  · show groundedPotential reducedPotential 1 - groundedPotential reducedPotential 3
        = reducedPotential 1
    rw [hone, hthree, sub_zero]
  · show groundedPotential reducedPotential 2 - groundedPotential reducedPotential 3
        = reducedPotential 2
    rw [htwo, hthree, sub_zero]
  · show groundedPotential reducedPotential 0 - groundedPotential reducedPotential 1
        = reducedPotential 0 - reducedPotential 1
    rw [hzero, hone]
  · show groundedPotential reducedPotential 0 - groundedPotential reducedPotential 2
        = reducedPotential 0 - reducedPotential 2
    rw [hzero, htwo]
  · show groundedPotential reducedPotential 1 - groundedPotential reducedPotential 2
        = reducedPotential 1 - reducedPotential 2
    rw [hone, htwo]

/-- **THE `K4` GAP FORM.**  Every domination question about a `K4` design is this
one identity, read at a different edge set: the rescaled selected Dirichlet
energy minus the full Dirichlet energy, both in the six drops. -/
theorem k4GapForm (data : GraphDesignData 6 3) (hgraph : data.graph = completeFourGraph)
    (edgeSet : Finset (Fin 6)) (reducedPotential : Fin 3 → ℝ) :
    reducedPotential ⬝ᵥ ((data.selectedLaplacian edgeSet - data.fullLaplacian)
        *ᵥ reducedPotential)
      = (∑ edge ∈ edgeSet, (data.conductance edge / data.weight edge)
            * completeFourDrop reducedPotential edge ^ 2)
        - ∑ edge, data.conductance edge * completeFourDrop reducedPotential edge ^ 2 := by
  rw [Matrix.sub_mulVec, dotProduct_sub, GraphDesignData.selectedLaplacian,
    GraphDesignData.fullLaplacian, laplacianOn_form, laplacianOn_form]
  congr 1
  · exact Finset.sum_congr rfl fun edge _ => by
      rw [hgraph, completeFourDrop_spec]
  · exact Finset.sum_congr rfl fun edge _ => by
      rw [hgraph, completeFourDrop_spec]

/-- **THE COMPLEMENT LAW.**  The gap form splits as the INSIDE EXCESS against the
OUTSIDE network: each selected edge contributes its conductance excess
`c_e/w_e − c_e`, each unselected edge its bare conductance, with a minus sign.

At a star of `K4` the outside is a triangle, so this reads a diagonal form
against a triangle Laplacian. -/
theorem k4_gapValue_complement (data : GraphDesignData 6 3)
    (hgraph : data.graph = completeFourGraph)
    (edgeSet : Finset (Fin 6)) (reducedPotential : Fin 3 → ℝ) :
    reducedPotential ⬝ᵥ ((data.selectedLaplacian edgeSet - data.fullLaplacian)
        *ᵥ reducedPotential)
      = (∑ edge ∈ edgeSet, (data.conductance edge / data.weight edge - data.conductance edge)
            * completeFourDrop reducedPotential edge ^ 2)
        - ∑ edge ∈ edgeSetᶜ, data.conductance edge
            * completeFourDrop reducedPotential edge ^ 2 := by
  classical
  rw [k4GapForm data hgraph edgeSet reducedPotential,
    ← Finset.sum_add_sum_compl edgeSet
      (fun edge => data.conductance edge * completeFourDrop reducedPotential edge ^ 2)]
  have hsplit : (∑ edge ∈ edgeSet,
        (data.conductance edge / data.weight edge - data.conductance edge)
          * completeFourDrop reducedPotential edge ^ 2)
      = (∑ edge ∈ edgeSet, (data.conductance edge / data.weight edge)
            * completeFourDrop reducedPotential edge ^ 2)
        - ∑ edge ∈ edgeSet, data.conductance edge
            * completeFourDrop reducedPotential edge ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun edge _ => by ring
  rw [hsplit]
  ring

/-! ## 2. Reading a census off the gap form -/

/-- A nonnegative gap form at every potential is domination. -/
theorem k4_dominates_of_form_nonneg (data : GraphDesignData 6 3) (edgeSet : Finset (Fin 6))
    (hform : ∀ reducedPotential : Fin 3 → ℝ, 0 ≤ reducedPotential ⬝ᵥ
      ((data.selectedLaplacian edgeSet - data.fullLaplacian) *ᵥ reducedPotential)) :
    Dominates (graphicDesign data) edgeSet := by
  rw [graphicDesign_dominates_iff]
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨isHermitian_of_transpose_eq ?_,
    fun reducedPotential => ?_⟩
  · rw [Matrix.transpose_sub, data.selectedLaplacian_transpose, data.fullLaplacian_transpose]
  · rw [star_trivial]
    exact hform reducedPotential

/-- A single potential of negative gap form refutes domination. -/
theorem k4_not_dominates_of_neg (data : GraphDesignData 6 3) (edgeSet : Finset (Fin 6))
    {reducedPotential : Fin 3 → ℝ}
    (hneg : reducedPotential ⬝ᵥ ((data.selectedLaplacian edgeSet - data.fullLaplacian)
      *ᵥ reducedPotential) < 0) :
    ¬ Dominates (graphicDesign data) edgeSet := by
  intro hdominates
  have hpsd := (graphicDesign_dominates_iff data edgeSet).mp hdominates
  have hvalue := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 reducedPotential
  rw [star_trivial] at hvalue
  linarith

/-! ## 3. The uniform `K4` design: the gap value at a triple -/

theorem completeFourData_graph : completeFourData.graph = completeFourGraph := rfl

theorem completeFourData_ratio (edge : Fin 6) :
    completeFourData.conductance edge / completeFourData.weight edge = 6 := by
  show (1 : ℝ) / (6 : ℝ)⁻¹ = 6
  norm_num

/-- The full Dirichlet energy of the uniform `K4` design. -/
theorem completeFourData_fullForm (reducedPotential : Fin 3 → ℝ) :
    (∑ edge, completeFourData.conductance edge
        * completeFourDrop reducedPotential edge ^ 2)
      = reducedPotential 0 ^ 2 + reducedPotential 1 ^ 2 + reducedPotential 2 ^ 2
        + (reducedPotential 0 - reducedPotential 1) ^ 2
        + (reducedPotential 0 - reducedPotential 2) ^ 2
        + (reducedPotential 1 - reducedPotential 2) ^ 2 := by
  rw [Fin.sum_univ_six]
  simp only [show ∀ edge : Fin 6, completeFourData.conductance edge = 1 from fun _ => rfl,
    completeFourDrop_zero, completeFourDrop_one, completeFourDrop_two,
    completeFourDrop_three, completeFourDrop_four, completeFourDrop_five]
  ring

/-- **THE UNIFORM `K4` GAP VALUE.**  Six times the three selected drops, against
the full Dirichlet energy. -/
theorem completeFourData_gapValue (first second third : Fin 6)
    (hfs : first ≠ second) (hft : first ≠ third) (hst : second ≠ third)
    (u : Fin 3 → ℝ) :
    u ⬝ᵥ ((completeFourData.selectedLaplacian {first, second, third}
        - completeFourData.fullLaplacian) *ᵥ u)
      = 6 * completeFourDrop u first ^ 2 + 6 * completeFourDrop u second ^ 2
          + 6 * completeFourDrop u third ^ 2
        - (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + (u 0 - u 1) ^ 2 + (u 0 - u 2) ^ 2
          + (u 1 - u 2) ^ 2) := by
  rw [k4GapForm completeFourData completeFourData_graph, completeFourData_fullForm,
    sum_over_triple _ hfs hft hst, completeFourData_ratio, completeFourData_ratio,
    completeFourData_ratio]

/-! ## 4. The uniform census: exactly the four stars -/

/-- uniform K4: `{0, 1, 2}` — the star at the ground vertex 3 — DOMINATES. -/
theorem completeFourData_dominates_012 :
    Dominates (graphicDesign completeFourData) {0, 1, 2} := by
  refine k4_dominates_of_form_nonneg completeFourData _ fun u => ?_
  rw [completeFourData_gapValue 0 1 2 (by decide) (by decide) (by decide)]
  simp only [completeFourDrop_zero, completeFourDrop_one, completeFourDrop_two,
    completeFourDrop_three, completeFourDrop_four, completeFourDrop_five]
  nlinarith [sq_nonneg ((3) * u 0 + u 1 + u 2), sq_nonneg ((8) * u 1 + (2) * u 2), sq_nonneg (u 2),
    sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 0 - u 1), sq_nonneg (u 0 - u 2),
    sq_nonneg (u 1 - u 2), sq_nonneg (u 0 + u 1 + u 2)]

/-- uniform K4: `{0, 1, 3}` — the triangle 013 — REFUSES, at the potential
`(0, 0, -1)` where the gap form reads `-3`. -/
theorem completeFourData_not_dominates_013 :
    ¬ Dominates (graphicDesign completeFourData) {0, 1, 3} := by
  refine k4_not_dominates_of_neg completeFourData _ (reducedPotential := ![0, 0, -1]) ?_
  rw [completeFourData_gapValue 0 1 3 (by decide) (by decide) (by decide)]
  simp only [completeFourDrop_zero, completeFourDrop_one, completeFourDrop_two,
    completeFourDrop_three, completeFourDrop_four, completeFourDrop_five]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons]

/-- uniform K4: `{0, 1, 4}` — a path — REFUSES, at the potential
`(-1, 1, -2)` where the gap form reads `-2`. -/
theorem completeFourData_not_dominates_014 :
    ¬ Dominates (graphicDesign completeFourData) {0, 1, 4} := by
  refine k4_not_dominates_of_neg completeFourData _ (reducedPotential := ![-1, 1, -2]) ?_
  rw [completeFourData_gapValue 0 1 4 (by decide) (by decide) (by decide)]
  simp only [completeFourDrop_zero, completeFourDrop_one, completeFourDrop_two,
    completeFourDrop_three, completeFourDrop_four, completeFourDrop_five]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons]

/-- uniform K4: `{0, 1, 5}` — a path — REFUSES, at the potential
`(-1, 1, 2)` where the gap form reads `-2`. -/
theorem completeFourData_not_dominates_015 :
    ¬ Dominates (graphicDesign completeFourData) {0, 1, 5} := by
  refine k4_not_dominates_of_neg completeFourData _ (reducedPotential := ![-1, 1, 2]) ?_
  rw [completeFourData_gapValue 0 1 5 (by decide) (by decide) (by decide)]
  simp only [completeFourDrop_zero, completeFourDrop_one, completeFourDrop_two,
    completeFourDrop_three, completeFourDrop_four, completeFourDrop_five]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons]

/-- uniform K4: `{0, 2, 3}` — a path — REFUSES, at the potential
`(-1, -2, 1)` where the gap form reads `-2`. -/
theorem completeFourData_not_dominates_023 :
    ¬ Dominates (graphicDesign completeFourData) {0, 2, 3} := by
  refine k4_not_dominates_of_neg completeFourData _ (reducedPotential := ![-1, -2, 1]) ?_
  rw [completeFourData_gapValue 0 2 3 (by decide) (by decide) (by decide)]
  simp only [completeFourDrop_zero, completeFourDrop_one, completeFourDrop_two,
    completeFourDrop_three, completeFourDrop_four, completeFourDrop_five]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons]

/-- uniform K4: `{0, 2, 4}` — the triangle 023 — REFUSES, at the potential
`(0, -1, 0)` where the gap form reads `-3`. -/
theorem completeFourData_not_dominates_024 :
    ¬ Dominates (graphicDesign completeFourData) {0, 2, 4} := by
  refine k4_not_dominates_of_neg completeFourData _ (reducedPotential := ![0, -1, 0]) ?_
  rw [completeFourData_gapValue 0 2 4 (by decide) (by decide) (by decide)]
  simp only [completeFourDrop_zero, completeFourDrop_one, completeFourDrop_two,
    completeFourDrop_three, completeFourDrop_four, completeFourDrop_five]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons]

/-- uniform K4: `{0, 2, 5}` — a path — REFUSES, at the potential
`(-1, 2, 1)` where the gap form reads `-2`. -/
theorem completeFourData_not_dominates_025 :
    ¬ Dominates (graphicDesign completeFourData) {0, 2, 5} := by
  refine k4_not_dominates_of_neg completeFourData _ (reducedPotential := ![-1, 2, 1]) ?_
  rw [completeFourData_gapValue 0 2 5 (by decide) (by decide) (by decide)]
  simp only [completeFourDrop_zero, completeFourDrop_one, completeFourDrop_two,
    completeFourDrop_three, completeFourDrop_four, completeFourDrop_five]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons]

/-- uniform K4: `{0, 3, 4}` — the star at vertex 0 — DOMINATES. -/
theorem completeFourData_dominates_034 :
    Dominates (graphicDesign completeFourData) {0, 3, 4} := by
  refine k4_dominates_of_form_nonneg completeFourData _ fun u => ?_
  rw [completeFourData_gapValue 0 3 4 (by decide) (by decide) (by decide)]
  simp only [completeFourDrop_zero, completeFourDrop_one, completeFourDrop_two,
    completeFourDrop_three, completeFourDrop_four, completeFourDrop_five]
  nlinarith [sq_nonneg ((15) * u 0 + (-5) * u 1 + (-5) * u 2), sq_nonneg ((20) * u 1 + (-10) * u 2), sq_nonneg (u 2),
    sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 0 - u 1), sq_nonneg (u 0 - u 2),
    sq_nonneg (u 1 - u 2), sq_nonneg (u 0 + u 1 + u 2)]

/-- uniform K4: `{0, 3, 5}` — a path — REFUSES, at the potential
`(-1, -2, -3)` where the gap form reads `-2`. -/
theorem completeFourData_not_dominates_035 :
    ¬ Dominates (graphicDesign completeFourData) {0, 3, 5} := by
  refine k4_not_dominates_of_neg completeFourData _ (reducedPotential := ![-1, -2, -3]) ?_
  rw [completeFourData_gapValue 0 3 5 (by decide) (by decide) (by decide)]
  simp only [completeFourDrop_zero, completeFourDrop_one, completeFourDrop_two,
    completeFourDrop_three, completeFourDrop_four, completeFourDrop_five]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons]

/-- uniform K4: `{0, 4, 5}` — a path — REFUSES, at the potential
`(-1, -3, -2)` where the gap form reads `-2`. -/
theorem completeFourData_not_dominates_045 :
    ¬ Dominates (graphicDesign completeFourData) {0, 4, 5} := by
  refine k4_not_dominates_of_neg completeFourData _ (reducedPotential := ![-1, -3, -2]) ?_
  rw [completeFourData_gapValue 0 4 5 (by decide) (by decide) (by decide)]
  simp only [completeFourDrop_zero, completeFourDrop_one, completeFourDrop_two,
    completeFourDrop_three, completeFourDrop_four, completeFourDrop_five]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons]

/-- uniform K4: `{1, 2, 3}` — a path — REFUSES, at the potential
`(-2, -1, 1)` where the gap form reads `-2`. -/
theorem completeFourData_not_dominates_123 :
    ¬ Dominates (graphicDesign completeFourData) {1, 2, 3} := by
  refine k4_not_dominates_of_neg completeFourData _ (reducedPotential := ![-2, -1, 1]) ?_
  rw [completeFourData_gapValue 1 2 3 (by decide) (by decide) (by decide)]
  simp only [completeFourDrop_zero, completeFourDrop_one, completeFourDrop_two,
    completeFourDrop_three, completeFourDrop_four, completeFourDrop_five]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons]

/-- uniform K4: `{1, 2, 4}` — a path — REFUSES, at the potential
`(-2, 1, -1)` where the gap form reads `-2`. -/
theorem completeFourData_not_dominates_124 :
    ¬ Dominates (graphicDesign completeFourData) {1, 2, 4} := by
  refine k4_not_dominates_of_neg completeFourData _ (reducedPotential := ![-2, 1, -1]) ?_
  rw [completeFourData_gapValue 1 2 4 (by decide) (by decide) (by decide)]
  simp only [completeFourDrop_zero, completeFourDrop_one, completeFourDrop_two,
    completeFourDrop_three, completeFourDrop_four, completeFourDrop_five]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons]

/-- uniform K4: `{1, 2, 5}` — the triangle 123 — REFUSES, at the potential
`(-1, 0, 0)` where the gap form reads `-3`. -/
theorem completeFourData_not_dominates_125 :
    ¬ Dominates (graphicDesign completeFourData) {1, 2, 5} := by
  refine k4_not_dominates_of_neg completeFourData _ (reducedPotential := ![-1, 0, 0]) ?_
  rw [completeFourData_gapValue 1 2 5 (by decide) (by decide) (by decide)]
  simp only [completeFourDrop_zero, completeFourDrop_one, completeFourDrop_two,
    completeFourDrop_three, completeFourDrop_four, completeFourDrop_five]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons]

/-- uniform K4: `{1, 3, 4}` — a path — REFUSES, at the potential
`(-2, -1, -3)` where the gap form reads `-2`. -/
theorem completeFourData_not_dominates_134 :
    ¬ Dominates (graphicDesign completeFourData) {1, 3, 4} := by
  refine k4_not_dominates_of_neg completeFourData _ (reducedPotential := ![-2, -1, -3]) ?_
  rw [completeFourData_gapValue 1 3 4 (by decide) (by decide) (by decide)]
  simp only [completeFourDrop_zero, completeFourDrop_one, completeFourDrop_two,
    completeFourDrop_three, completeFourDrop_four, completeFourDrop_five]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons]

/-- uniform K4: `{1, 3, 5}` — the star at vertex 1 — DOMINATES. -/
theorem completeFourData_dominates_135 :
    Dominates (graphicDesign completeFourData) {1, 3, 5} := by
  refine k4_dominates_of_form_nonneg completeFourData _ fun u => ?_
  rw [completeFourData_gapValue 1 3 5 (by decide) (by decide) (by decide)]
  simp only [completeFourDrop_zero, completeFourDrop_one, completeFourDrop_two,
    completeFourDrop_three, completeFourDrop_four, completeFourDrop_five]
  nlinarith [sq_nonneg ((3) * u 0 + (-5) * u 1 + u 2), sq_nonneg ((20) * u 1 + (-10) * u 2), sq_nonneg (u 2),
    sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 0 - u 1), sq_nonneg (u 0 - u 2),
    sq_nonneg (u 1 - u 2), sq_nonneg (u 0 + u 1 + u 2)]

/-- uniform K4: `{1, 4, 5}` — a path — REFUSES, at the potential
`(-3, -1, -2)` where the gap form reads `-2`. -/
theorem completeFourData_not_dominates_145 :
    ¬ Dominates (graphicDesign completeFourData) {1, 4, 5} := by
  refine k4_not_dominates_of_neg completeFourData _ (reducedPotential := ![-3, -1, -2]) ?_
  rw [completeFourData_gapValue 1 4 5 (by decide) (by decide) (by decide)]
  simp only [completeFourDrop_zero, completeFourDrop_one, completeFourDrop_two,
    completeFourDrop_three, completeFourDrop_four, completeFourDrop_five]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons]

/-- uniform K4: `{2, 3, 4}` — a path — REFUSES, at the potential
`(-2, -3, -1)` where the gap form reads `-2`. -/
theorem completeFourData_not_dominates_234 :
    ¬ Dominates (graphicDesign completeFourData) {2, 3, 4} := by
  refine k4_not_dominates_of_neg completeFourData _ (reducedPotential := ![-2, -3, -1]) ?_
  rw [completeFourData_gapValue 2 3 4 (by decide) (by decide) (by decide)]
  simp only [completeFourDrop_zero, completeFourDrop_one, completeFourDrop_two,
    completeFourDrop_three, completeFourDrop_four, completeFourDrop_five]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons]

/-- uniform K4: `{2, 3, 5}` — a path — REFUSES, at the potential
`(-3, -2, -1)` where the gap form reads `-2`. -/
theorem completeFourData_not_dominates_235 :
    ¬ Dominates (graphicDesign completeFourData) {2, 3, 5} := by
  refine k4_not_dominates_of_neg completeFourData _ (reducedPotential := ![-3, -2, -1]) ?_
  rw [completeFourData_gapValue 2 3 5 (by decide) (by decide) (by decide)]
  simp only [completeFourDrop_zero, completeFourDrop_one, completeFourDrop_two,
    completeFourDrop_three, completeFourDrop_four, completeFourDrop_five]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons]

/-- uniform K4: `{2, 4, 5}` — the star at vertex 2 — DOMINATES. -/
theorem completeFourData_dominates_245 :
    Dominates (graphicDesign completeFourData) {2, 4, 5} := by
  refine k4_dominates_of_form_nonneg completeFourData _ fun u => ?_
  rw [completeFourData_gapValue 2 4 5 (by decide) (by decide) (by decide)]
  simp only [completeFourDrop_zero, completeFourDrop_one, completeFourDrop_two,
    completeFourDrop_three, completeFourDrop_four, completeFourDrop_five]
  nlinarith [sq_nonneg ((3) * u 0 + u 1 + (-5) * u 2), sq_nonneg ((8) * u 1 + (-10) * u 2), sq_nonneg (u 2),
    sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 0 - u 1), sq_nonneg (u 0 - u 2),
    sq_nonneg (u 1 - u 2), sq_nonneg (u 0 + u 1 + u 2)]

/-- uniform K4: `{3, 4, 5}` — the triangle 012 — REFUSES, at the potential
`(-1, -1, -1)` where the gap form reads `-3`. -/
theorem completeFourData_not_dominates_345 :
    ¬ Dominates (graphicDesign completeFourData) {3, 4, 5} := by
  refine k4_not_dominates_of_neg completeFourData _ (reducedPotential := ![-1, -1, -1]) ?_
  rw [completeFourData_gapValue 3 4 5 (by decide) (by decide) (by decide)]
  simp only [completeFourDrop_zero, completeFourDrop_one, completeFourDrop_two,
    completeFourDrop_three, completeFourDrop_four, completeFourDrop_five]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons]

/-! ## 5. The heavy `K4` design -/

/-- Conductance three on the star at the ground, one on the complementary
triangle. -/
def k4HeavyConductance : Fin 6 → ℝ := ![3, 3, 3, 1, 1, 1]

@[simp] theorem k4HeavyConductance_zero : k4HeavyConductance 0 = 3 := rfl
@[simp] theorem k4HeavyConductance_one : k4HeavyConductance 1 = 3 := rfl
@[simp] theorem k4HeavyConductance_two : k4HeavyConductance 2 = 3 := rfl
@[simp] theorem k4HeavyConductance_three : k4HeavyConductance 3 = 1 := rfl
@[simp] theorem k4HeavyConductance_four : k4HeavyConductance 4 = 1 := rfl
@[simp] theorem k4HeavyConductance_five : k4HeavyConductance 5 = 1 := rfl

/-- **THE HEAVY `K4` DESIGN**: the same six directions, weight proportional to
conductance.  The conductance-to-weight ratio is the constant twelve. -/
noncomputable def k4HeavyData : GraphDesignData 6 3 where
  graph := completeFourGraph
  conductance := k4HeavyConductance
  conductance_pos := by
    intro edge
    fin_cases edge <;> simp [k4HeavyConductance]
  weight := fun edge => k4HeavyConductance edge / 12
  weight_pos := by
    intro edge
    fin_cases edge <;> simp [k4HeavyConductance]
  weight_sum_one := by
    rw [Fin.sum_univ_six]
    simp only [k4HeavyConductance_zero, k4HeavyConductance_one, k4HeavyConductance_two,
      k4HeavyConductance_three, k4HeavyConductance_four, k4HeavyConductance_five]
    norm_num
  isGroundConnected := completeFourGraph_isGroundConnected

theorem k4HeavyData_graph : k4HeavyData.graph = completeFourGraph := rfl

theorem k4HeavyData_ratio (edge : Fin 6) :
    k4HeavyData.conductance edge / k4HeavyData.weight edge = 12 := by
  show k4HeavyConductance edge / (k4HeavyConductance edge / 12) = 12
  fin_cases edge <;> simp [k4HeavyConductance] <;> norm_num

/-- The full Dirichlet energy of the heavy `K4` design. -/
theorem k4HeavyData_fullForm (u : Fin 3 → ℝ) :
    (∑ edge, k4HeavyData.conductance edge * completeFourDrop u edge ^ 2)
      = 3 * u 0 ^ 2 + 3 * u 1 ^ 2 + 3 * u 2 ^ 2
        + (u 0 - u 1) ^ 2 + (u 0 - u 2) ^ 2 + (u 1 - u 2) ^ 2 := by
  rw [Fin.sum_univ_six]
  simp only [show k4HeavyData.conductance = k4HeavyConductance from rfl,
    k4HeavyConductance_zero, k4HeavyConductance_one, k4HeavyConductance_two,
    k4HeavyConductance_three, k4HeavyConductance_four, k4HeavyConductance_five,
    completeFourDrop_zero, completeFourDrop_one, completeFourDrop_two,
    completeFourDrop_three, completeFourDrop_four, completeFourDrop_five]
  ring

/-- **THE HEAVY `K4` GAP VALUE.** -/
theorem k4HeavyData_gapValue (first second third : Fin 6)
    (hfs : first ≠ second) (hft : first ≠ third) (hst : second ≠ third)
    (u : Fin 3 → ℝ) :
    u ⬝ᵥ ((k4HeavyData.selectedLaplacian {first, second, third}
        - k4HeavyData.fullLaplacian) *ᵥ u)
      = 12 * completeFourDrop u first ^ 2 + 12 * completeFourDrop u second ^ 2
          + 12 * completeFourDrop u third ^ 2
        - (3 * u 0 ^ 2 + 3 * u 1 ^ 2 + 3 * u 2 ^ 2
          + (u 0 - u 1) ^ 2 + (u 0 - u 2) ^ 2 + (u 1 - u 2) ^ 2) := by
  rw [k4GapForm k4HeavyData k4HeavyData_graph, k4HeavyData_fullForm,
    sum_over_triple _ hfs hft hst, k4HeavyData_ratio, k4HeavyData_ratio, k4HeavyData_ratio]

/-- heavy K4: `{0, 1, 2}` — the star at the ground vertex 3 — DOMINATES. -/
theorem k4HeavyData_dominates_012 :
    Dominates (graphicDesign k4HeavyData) {0, 1, 2} := by
  refine k4_dominates_of_form_nonneg k4HeavyData _ fun u => ?_
  rw [k4HeavyData_gapValue 0 1 2 (by decide) (by decide) (by decide)]
  simp only [completeFourDrop_zero, completeFourDrop_one, completeFourDrop_two,
    completeFourDrop_three, completeFourDrop_four, completeFourDrop_five]
  nlinarith [sq_nonneg ((7) * u 0 + u 1 + u 2), sq_nonneg ((48) * u 1 + (6) * u 2), sq_nonneg (u 2),
    sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 0 - u 1), sq_nonneg (u 0 - u 2),
    sq_nonneg (u 1 - u 2), sq_nonneg (u 0 + u 1 + u 2)]

/-- heavy K4: `{0, 1, 3}` — the triangle 013 — REFUSES, at the potential
`(0, 0, -1)` where the gap form reads `-5`. -/
theorem k4HeavyData_not_dominates_013 :
    ¬ Dominates (graphicDesign k4HeavyData) {0, 1, 3} := by
  refine k4_not_dominates_of_neg k4HeavyData _ (reducedPotential := ![0, 0, -1]) ?_
  rw [k4HeavyData_gapValue 0 1 3 (by decide) (by decide) (by decide)]
  simp only [completeFourDrop_zero, completeFourDrop_one, completeFourDrop_two,
    completeFourDrop_three, completeFourDrop_four, completeFourDrop_five]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons]

/-- heavy K4: `{0, 1, 4}` — a path — DOMINATES. -/
theorem k4HeavyData_dominates_014 :
    Dominates (graphicDesign k4HeavyData) {0, 1, 4} := by
  refine k4_dominates_of_form_nonneg k4HeavyData _ fun u => ?_
  rw [k4HeavyData_gapValue 0 1 4 (by decide) (by decide) (by decide)]
  simp only [completeFourDrop_zero, completeFourDrop_one, completeFourDrop_two,
    completeFourDrop_three, completeFourDrop_four, completeFourDrop_five]
  nlinarith [sq_nonneg ((19) * u 0 + u 1 + (-11) * u 2), sq_nonneg ((132) * u 1 + (30) * u 2), sq_nonneg (u 2),
    sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 0 - u 1), sq_nonneg (u 0 - u 2),
    sq_nonneg (u 1 - u 2), sq_nonneg (u 0 + u 1 + u 2)]

/-- heavy K4: `{0, 1, 5}` — a path — DOMINATES. -/
theorem k4HeavyData_dominates_015 :
    Dominates (graphicDesign k4HeavyData) {0, 1, 5} := by
  refine k4_dominates_of_form_nonneg k4HeavyData _ fun u => ?_
  rw [k4HeavyData_gapValue 0 1 5 (by decide) (by decide) (by decide)]
  simp only [completeFourDrop_zero, completeFourDrop_one, completeFourDrop_two,
    completeFourDrop_three, completeFourDrop_four, completeFourDrop_five]
  nlinarith [sq_nonneg ((7) * u 0 + u 1 + u 2), sq_nonneg ((132) * u 1 + (-78) * u 2), sq_nonneg (u 2),
    sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 0 - u 1), sq_nonneg (u 0 - u 2),
    sq_nonneg (u 1 - u 2), sq_nonneg (u 0 + u 1 + u 2)]

/-- heavy K4: `{0, 2, 3}` — a path — DOMINATES. -/
theorem k4HeavyData_dominates_023 :
    Dominates (graphicDesign k4HeavyData) {0, 2, 3} := by
  refine k4_dominates_of_form_nonneg k4HeavyData _ fun u => ?_
  rw [k4HeavyData_gapValue 0 2 3 (by decide) (by decide) (by decide)]
  simp only [completeFourDrop_zero, completeFourDrop_one, completeFourDrop_two,
    completeFourDrop_three, completeFourDrop_four, completeFourDrop_five]
  nlinarith [sq_nonneg ((19) * u 0 + (-11) * u 1 + u 2), sq_nonneg ((12) * u 1 + (30) * u 2), sq_nonneg (u 2),
    sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 0 - u 1), sq_nonneg (u 0 - u 2),
    sq_nonneg (u 1 - u 2), sq_nonneg (u 0 + u 1 + u 2)]

/-- heavy K4: `{0, 2, 4}` — the triangle 023 — REFUSES, at the potential
`(0, -1, 0)` where the gap form reads `-5`. -/
theorem k4HeavyData_not_dominates_024 :
    ¬ Dominates (graphicDesign k4HeavyData) {0, 2, 4} := by
  refine k4_not_dominates_of_neg k4HeavyData _ (reducedPotential := ![0, -1, 0]) ?_
  rw [k4HeavyData_gapValue 0 2 4 (by decide) (by decide) (by decide)]
  simp only [completeFourDrop_zero, completeFourDrop_one, completeFourDrop_two,
    completeFourDrop_three, completeFourDrop_four, completeFourDrop_five]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons]

/-- heavy K4: `{0, 2, 5}` — a path — DOMINATES. -/
theorem k4HeavyData_dominates_025 :
    Dominates (graphicDesign k4HeavyData) {0, 2, 5} := by
  refine k4_dominates_of_form_nonneg k4HeavyData _ fun u => ?_
  rw [k4HeavyData_gapValue 0 2 5 (by decide) (by decide) (by decide)]
  simp only [completeFourDrop_zero, completeFourDrop_one, completeFourDrop_two,
    completeFourDrop_three, completeFourDrop_four, completeFourDrop_five]
  nlinarith [sq_nonneg ((7) * u 0 + u 1 + u 2), sq_nonneg ((48) * u 1 + (-78) * u 2), sq_nonneg (u 2),
    sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 0 - u 1), sq_nonneg (u 0 - u 2),
    sq_nonneg (u 1 - u 2), sq_nonneg (u 0 + u 1 + u 2)]

/-- heavy K4: `{0, 3, 4}` — the star at vertex 0 — DOMINATES. -/
theorem k4HeavyData_dominates_034 :
    Dominates (graphicDesign k4HeavyData) {0, 3, 4} := by
  refine k4_dominates_of_form_nonneg k4HeavyData _ fun u => ?_
  rw [k4HeavyData_gapValue 0 3 4 (by decide) (by decide) (by decide)]
  simp only [completeFourDrop_zero, completeFourDrop_one, completeFourDrop_two,
    completeFourDrop_three, completeFourDrop_four, completeFourDrop_five]
  nlinarith [sq_nonneg ((31) * u 0 + (-11) * u 1 + (-11) * u 2), sq_nonneg ((96) * u 1 + (-90) * u 2), sq_nonneg (u 2),
    sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 0 - u 1), sq_nonneg (u 0 - u 2),
    sq_nonneg (u 1 - u 2), sq_nonneg (u 0 + u 1 + u 2)]

/-- heavy K4: `{0, 3, 5}` — a path — REFUSES, at the potential
`(-1, -2, -2)` where the gap form reads `-5`. -/
theorem k4HeavyData_not_dominates_035 :
    ¬ Dominates (graphicDesign k4HeavyData) {0, 3, 5} := by
  refine k4_not_dominates_of_neg k4HeavyData _ (reducedPotential := ![-1, -2, -2]) ?_
  rw [k4HeavyData_gapValue 0 3 5 (by decide) (by decide) (by decide)]
  simp only [completeFourDrop_zero, completeFourDrop_one, completeFourDrop_two,
    completeFourDrop_three, completeFourDrop_four, completeFourDrop_five]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons]

/-- heavy K4: `{0, 4, 5}` — a path — REFUSES, at the potential
`(-1, -2, -2)` where the gap form reads `-5`. -/
theorem k4HeavyData_not_dominates_045 :
    ¬ Dominates (graphicDesign k4HeavyData) {0, 4, 5} := by
  refine k4_not_dominates_of_neg k4HeavyData _ (reducedPotential := ![-1, -2, -2]) ?_
  rw [k4HeavyData_gapValue 0 4 5 (by decide) (by decide) (by decide)]
  simp only [completeFourDrop_zero, completeFourDrop_one, completeFourDrop_two,
    completeFourDrop_three, completeFourDrop_four, completeFourDrop_five]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons]

/-- heavy K4: `{1, 2, 3}` — a path — DOMINATES. -/
theorem k4HeavyData_dominates_123 :
    Dominates (graphicDesign k4HeavyData) {1, 2, 3} := by
  refine k4_dominates_of_form_nonneg k4HeavyData _ fun u => ?_
  rw [k4HeavyData_gapValue 1 2 3 (by decide) (by decide) (by decide)]
  simp only [completeFourDrop_zero, completeFourDrop_one, completeFourDrop_two,
    completeFourDrop_three, completeFourDrop_four, completeFourDrop_five]
  nlinarith [sq_nonneg ((7) * u 0 + (-11) * u 1 + u 2), sq_nonneg ((12) * u 1 + (18) * u 2), sq_nonneg (u 2),
    sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 0 - u 1), sq_nonneg (u 0 - u 2),
    sq_nonneg (u 1 - u 2), sq_nonneg (u 0 + u 1 + u 2)]

/-- heavy K4: `{1, 2, 4}` — a path — DOMINATES. -/
theorem k4HeavyData_dominates_124 :
    Dominates (graphicDesign k4HeavyData) {1, 2, 4} := by
  refine k4_dominates_of_form_nonneg k4HeavyData _ fun u => ?_
  rw [k4HeavyData_gapValue 1 2 4 (by decide) (by decide) (by decide)]
  simp only [completeFourDrop_zero, completeFourDrop_one, completeFourDrop_two,
    completeFourDrop_three, completeFourDrop_four, completeFourDrop_five]
  nlinarith [sq_nonneg ((7) * u 0 + u 1 + (-11) * u 2), sq_nonneg ((48) * u 1 + (18) * u 2), sq_nonneg (u 2),
    sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 0 - u 1), sq_nonneg (u 0 - u 2),
    sq_nonneg (u 1 - u 2), sq_nonneg (u 0 + u 1 + u 2)]

/-- heavy K4: `{1, 2, 5}` — the triangle 123 — REFUSES, at the potential
`(-1, 0, 0)` where the gap form reads `-5`. -/
theorem k4HeavyData_not_dominates_125 :
    ¬ Dominates (graphicDesign k4HeavyData) {1, 2, 5} := by
  refine k4_not_dominates_of_neg k4HeavyData _ (reducedPotential := ![-1, 0, 0]) ?_
  rw [k4HeavyData_gapValue 1 2 5 (by decide) (by decide) (by decide)]
  simp only [completeFourDrop_zero, completeFourDrop_one, completeFourDrop_two,
    completeFourDrop_three, completeFourDrop_four, completeFourDrop_five]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons]

/-- heavy K4: `{1, 3, 4}` — a path — REFUSES, at the potential
`(-2, -1, -2)` where the gap form reads `-5`. -/
theorem k4HeavyData_not_dominates_134 :
    ¬ Dominates (graphicDesign k4HeavyData) {1, 3, 4} := by
  refine k4_not_dominates_of_neg k4HeavyData _ (reducedPotential := ![-2, -1, -2]) ?_
  rw [k4HeavyData_gapValue 1 3 4 (by decide) (by decide) (by decide)]
  simp only [completeFourDrop_zero, completeFourDrop_one, completeFourDrop_two,
    completeFourDrop_three, completeFourDrop_four, completeFourDrop_five]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons]

/-- heavy K4: `{1, 3, 5}` — the star at vertex 1 — DOMINATES. -/
theorem k4HeavyData_dominates_135 :
    Dominates (graphicDesign k4HeavyData) {1, 3, 5} := by
  refine k4_dominates_of_form_nonneg k4HeavyData _ fun u => ?_
  rw [k4HeavyData_gapValue 1 3 5 (by decide) (by decide) (by decide)]
  simp only [completeFourDrop_zero, completeFourDrop_one, completeFourDrop_two,
    completeFourDrop_three, completeFourDrop_four, completeFourDrop_five]
  nlinarith [sq_nonneg ((7) * u 0 + (-11) * u 1 + u 2), sq_nonneg ((96) * u 1 + (-66) * u 2), sq_nonneg (u 2),
    sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 0 - u 1), sq_nonneg (u 0 - u 2),
    sq_nonneg (u 1 - u 2), sq_nonneg (u 0 + u 1 + u 2)]

/-- heavy K4: `{1, 4, 5}` — a path — REFUSES, at the potential
`(-2, -1, -2)` where the gap form reads `-5`. -/
theorem k4HeavyData_not_dominates_145 :
    ¬ Dominates (graphicDesign k4HeavyData) {1, 4, 5} := by
  refine k4_not_dominates_of_neg k4HeavyData _ (reducedPotential := ![-2, -1, -2]) ?_
  rw [k4HeavyData_gapValue 1 4 5 (by decide) (by decide) (by decide)]
  simp only [completeFourDrop_zero, completeFourDrop_one, completeFourDrop_two,
    completeFourDrop_three, completeFourDrop_four, completeFourDrop_five]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons]

/-- heavy K4: `{2, 3, 4}` — a path — REFUSES, at the potential
`(-2, -2, -1)` where the gap form reads `-5`. -/
theorem k4HeavyData_not_dominates_234 :
    ¬ Dominates (graphicDesign k4HeavyData) {2, 3, 4} := by
  refine k4_not_dominates_of_neg k4HeavyData _ (reducedPotential := ![-2, -2, -1]) ?_
  rw [k4HeavyData_gapValue 2 3 4 (by decide) (by decide) (by decide)]
  simp only [completeFourDrop_zero, completeFourDrop_one, completeFourDrop_two,
    completeFourDrop_three, completeFourDrop_four, completeFourDrop_five]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons]

/-- heavy K4: `{2, 3, 5}` — a path — REFUSES, at the potential
`(-2, -2, -1)` where the gap form reads `-5`. -/
theorem k4HeavyData_not_dominates_235 :
    ¬ Dominates (graphicDesign k4HeavyData) {2, 3, 5} := by
  refine k4_not_dominates_of_neg k4HeavyData _ (reducedPotential := ![-2, -2, -1]) ?_
  rw [k4HeavyData_gapValue 2 3 5 (by decide) (by decide) (by decide)]
  simp only [completeFourDrop_zero, completeFourDrop_one, completeFourDrop_two,
    completeFourDrop_three, completeFourDrop_four, completeFourDrop_five]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons]

/-- heavy K4: `{2, 4, 5}` — the star at vertex 2 — DOMINATES. -/
theorem k4HeavyData_dominates_245 :
    Dominates (graphicDesign k4HeavyData) {2, 4, 5} := by
  refine k4_dominates_of_form_nonneg k4HeavyData _ fun u => ?_
  rw [k4HeavyData_gapValue 2 4 5 (by decide) (by decide) (by decide)]
  simp only [completeFourDrop_zero, completeFourDrop_one, completeFourDrop_two,
    completeFourDrop_three, completeFourDrop_four, completeFourDrop_five]
  nlinarith [sq_nonneg ((7) * u 0 + u 1 + (-11) * u 2), sq_nonneg ((48) * u 1 + (-66) * u 2), sq_nonneg (u 2),
    sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 0 - u 1), sq_nonneg (u 0 - u 2),
    sq_nonneg (u 1 - u 2), sq_nonneg (u 0 + u 1 + u 2)]

/-- heavy K4: `{3, 4, 5}` — the triangle 012 — REFUSES, at the potential
`(-1, -1, -1)` where the gap form reads `-9`. -/
theorem k4HeavyData_not_dominates_345 :
    ¬ Dominates (graphicDesign k4HeavyData) {3, 4, 5} := by
  refine k4_not_dominates_of_neg k4HeavyData _ (reducedPotential := ![-1, -1, -1]) ?_
  rw [k4HeavyData_gapValue 3 4 5 (by decide) (by decide) (by decide)]
  simp only [completeFourDrop_zero, completeFourDrop_one, completeFourDrop_two,
    completeFourDrop_three, completeFourDrop_four, completeFourDrop_five]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons]

/-! ## 7. The two censuses, and the counting ledger -/

set_option maxRecDepth 8000 in
/-- The twenty triples of a six-element ground set, enumerated. -/
theorem sixThree_triple_enumeration (selected : Finset (Fin 6)) (hcard : selected.card = 3) :
    selected = {0, 1, 2}
      ∨ selected = {0, 1, 3}
      ∨ selected = {0, 1, 4}
      ∨ selected = {0, 1, 5}
      ∨ selected = {0, 2, 3}
      ∨ selected = {0, 2, 4}
      ∨ selected = {0, 2, 5}
      ∨ selected = {0, 3, 4}
      ∨ selected = {0, 3, 5}
      ∨ selected = {0, 4, 5}
      ∨ selected = {1, 2, 3}
      ∨ selected = {1, 2, 4}
      ∨ selected = {1, 2, 5}
      ∨ selected = {1, 3, 4}
      ∨ selected = {1, 3, 5}
      ∨ selected = {1, 4, 5}
      ∨ selected = {2, 3, 4}
      ∨ selected = {2, 3, 5}
      ∨ selected = {2, 4, 5}
      ∨ selected = {3, 4, 5} := by
  revert hcard
  revert selected
  decide

open scoped Classical in
/-- **THE STAR CENSUS.**  The dominating triples of the uniform `K4` design are
EXACTLY the four vertex stars. -/
theorem dominatingFamily_completeFourDesign :
    dominatingFamily (graphicDesign completeFourData) 3
      = ({{0, 1, 2}, {0, 3, 4}, {1, 3, 5}, {2, 4, 5}} : Finset (Finset (Fin 6))) := by
  ext selected
  rw [mem_dominatingFamily_iff]
  constructor
  · rintro ⟨hcard, hdom⟩
    rcases sixThree_triple_enumeration selected hcard with
      rfl
      | rfl
      | rfl
      | rfl
      | rfl
      | rfl
      | rfl
      | rfl
      | rfl
      | rfl
      | rfl
      | rfl
      | rfl
      | rfl
      | rfl
      | rfl
      | rfl
      | rfl
      | rfl
      | rfl
    · simp
    · exact absurd hdom completeFourData_not_dominates_013
    · exact absurd hdom completeFourData_not_dominates_014
    · exact absurd hdom completeFourData_not_dominates_015
    · exact absurd hdom completeFourData_not_dominates_023
    · exact absurd hdom completeFourData_not_dominates_024
    · exact absurd hdom completeFourData_not_dominates_025
    · simp
    · exact absurd hdom completeFourData_not_dominates_035
    · exact absurd hdom completeFourData_not_dominates_045
    · exact absurd hdom completeFourData_not_dominates_123
    · exact absurd hdom completeFourData_not_dominates_124
    · exact absurd hdom completeFourData_not_dominates_125
    · exact absurd hdom completeFourData_not_dominates_134
    · simp
    · exact absurd hdom completeFourData_not_dominates_145
    · exact absurd hdom completeFourData_not_dominates_234
    · exact absurd hdom completeFourData_not_dominates_235
    · simp
    · exact absurd hdom completeFourData_not_dominates_345
  · intro hmem
    fin_cases hmem
    · exact ⟨by decide, completeFourData_dominates_012⟩
    · exact ⟨by decide, completeFourData_dominates_034⟩
    · exact ⟨by decide, completeFourData_dominates_135⟩
    · exact ⟨by decide, completeFourData_dominates_245⟩

open scoped Classical in
/-- **FOUR.**  The uniform `K4` design has exactly four dominating triples. -/
theorem card_dominatingFamily_completeFourDesign :
    (dominatingFamily (graphicDesign completeFourData) 3).card = 4 := by
  rw [dominatingFamily_completeFourDesign]
  decide

open scoped Classical in
/-- **THE HEAVY CENSUS.**  The dominating triples of the heavy `K4` design are
exactly the ten listed. -/
theorem dominatingFamily_k4HeavyDesign :
    dominatingFamily (graphicDesign k4HeavyData) 3
      = ({{0, 1, 2}, {0, 1, 4}, {0, 1, 5}, {0, 2, 3}, {0, 2, 5}, {0, 3, 4}, {1, 2, 3}, {1, 2, 4}, {1, 3, 5}, {2, 4, 5}} : Finset (Finset (Fin 6))) := by
  ext selected
  rw [mem_dominatingFamily_iff]
  constructor
  · rintro ⟨hcard, hdom⟩
    rcases sixThree_triple_enumeration selected hcard with
      rfl
      | rfl
      | rfl
      | rfl
      | rfl
      | rfl
      | rfl
      | rfl
      | rfl
      | rfl
      | rfl
      | rfl
      | rfl
      | rfl
      | rfl
      | rfl
      | rfl
      | rfl
      | rfl
      | rfl
    · simp
    · exact absurd hdom k4HeavyData_not_dominates_013
    · simp
    · simp
    · simp
    · exact absurd hdom k4HeavyData_not_dominates_024
    · simp
    · simp
    · exact absurd hdom k4HeavyData_not_dominates_035
    · exact absurd hdom k4HeavyData_not_dominates_045
    · simp
    · simp
    · exact absurd hdom k4HeavyData_not_dominates_125
    · exact absurd hdom k4HeavyData_not_dominates_134
    · simp
    · exact absurd hdom k4HeavyData_not_dominates_145
    · exact absurd hdom k4HeavyData_not_dominates_234
    · exact absurd hdom k4HeavyData_not_dominates_235
    · simp
    · exact absurd hdom k4HeavyData_not_dominates_345
  · intro hmem
    fin_cases hmem
    · exact ⟨by decide, k4HeavyData_dominates_012⟩
    · exact ⟨by decide, k4HeavyData_dominates_014⟩
    · exact ⟨by decide, k4HeavyData_dominates_015⟩
    · exact ⟨by decide, k4HeavyData_dominates_023⟩
    · exact ⟨by decide, k4HeavyData_dominates_025⟩
    · exact ⟨by decide, k4HeavyData_dominates_034⟩
    · exact ⟨by decide, k4HeavyData_dominates_123⟩
    · exact ⟨by decide, k4HeavyData_dominates_124⟩
    · exact ⟨by decide, k4HeavyData_dominates_135⟩
    · exact ⟨by decide, k4HeavyData_dominates_245⟩

open scoped Classical in
/-- **TEN.**  The heavy `K4` design has exactly ten dominating triples. -/
theorem card_dominatingFamily_k4HeavyDesign :
    (dominatingFamily (graphicDesign k4HeavyData) 3).card = 10 := by
  rw [dominatingFamily_k4HeavyDesign]
  decide

/-! ## 8. Primitivity, and the kernel witness against a dominating cap -/

/-- **THE HEAVY `K4` DESIGN IS PRIMITIVE.**  Parallelism of two graphic atoms
forces the two reduced incidence rows to be proportional, and the six rows of
`K4` are pairwise non-proportional — a fact of the GRAPH alone, so the landed
computation for the uniform design transfers verbatim. -/
theorem not_hasParallelPair_k4HeavyDesign :
    ¬ HasParallelPair (graphicDesign k4HeavyData) := by
  rintro ⟨keptLabel, dropLabel, ratio, hdistinct, hparallel⟩
  obtain ⟨scale, hrow⟩ :=
    exists_edgeVector_parallel_of_graphicAtom_parallel k4HeavyData keptLabel dropLabel hparallel
  have hsame : ∀ edge : Fin 6, k4HeavyData.graph.edgeVector edge
      = completeFourData.graph.edgeVector edge := fun _ => rfl
  rw [hsame, hsame, completeFourEdgeVector_eq, completeFourEdgeVector_eq] at hrow
  have hfirstCoord := congrFun hrow 0
  have hsecondCoord := congrFun hrow 1
  have hthirdCoord := congrFun hrow 2
  clear hrow hparallel
  fin_cases keptLabel <;> fin_cases dropLabel
  all_goals (try exact absurd rfl hdistinct)
  all_goals (try norm_num [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons] at hfirstCoord)
  all_goals (try norm_num [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons] at hsecondCoord)
  all_goals (try norm_num [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons] at hthirdCoord)
  all_goals (try linarith)
  all_goals (try simp_all)
  all_goals (try linarith)

theorem isPrimitiveDesign_completeFourDesign :
    IsPrimitiveDesign (graphicDesign completeFourData) :=
  (isPrimitiveDesign_iff_not_hasParallelPair _).mpr not_hasParallelPair_completeFourDesign

theorem isPrimitiveDesign_k4HeavyDesign :
    IsPrimitiveDesign (graphicDesign k4HeavyData) :=
  (isPrimitiveDesign_iff_not_hasParallelPair _).mpr not_hasParallelPair_k4HeavyDesign

open scoped Classical in
/-- **THE KERNEL WITNESS AGAINST A DOMINATING CAP.**  A primitive `(6,3)` design
attains TEN dominating triples.

Ten is the smallest dominating count measured at any `(6,3)` tie, so a cap on the
dominating count of a primitive `(6,3)` design cannot be placed below the floor
for ties: the counting programme "floor beats cap" has no room at `(6,3)`. -/
theorem exists_isPrimitiveDesign_sixThree_ten_le_card_dominatingFamily :
    ∃ D : WeightedDesign 6 3, IsPrimitiveDesign D ∧ 10 ≤ (dominatingFamily D 3).card :=
  ⟨graphicDesign k4HeavyData, isPrimitiveDesign_k4HeavyDesign,
    le_of_eq card_dominatingFamily_k4HeavyDesign.symm⟩

open scoped Classical in
/-- **THE COUNT IS NOT A MATROID INVARIANT.**  The same six directions — the six
edges of `K4` — carry FOUR dominating triples at one weighting and TEN at
another.  So no bound on the dominating count of a primitive `(6,3)` design can
be read off its matroid. -/
theorem card_dominatingFamily_not_matroid_invariant :
    (dominatingFamily (graphicDesign completeFourData) 3).card = 4
      ∧ (dominatingFamily (graphicDesign k4HeavyData) 3).card = 10
      ∧ completeFourData.graph = k4HeavyData.graph :=
  ⟨card_dominatingFamily_completeFourDesign, card_dominatingFamily_k4HeavyDesign, rfl⟩

end Gtz
