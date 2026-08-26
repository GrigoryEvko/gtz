/-
# The complete bipartite family `K(2,k)` at general rank

`K(2,k)` has two HUBS and `k` MIDPOINTS.  Every hub joins every midpoint, and
there is no chord.  The graph carries `k + 2` vertices and `2k` edges, so its
graphic design sits at rank `k + 1` and size `2k`.  The cell `(2k, k+1)` is TWO
below the cell floor `2 * rank ≤ size` at every rank.

This file mechanizes the whole family at once.  The member `k = 3` is the landed
`(6,4)` tie `Gtz.chordlessThetaDesign`, and this file reproves it as one case of
a general statement.

Coordinates.  The midpoint count is `mid + 1`, so the rank is `mid + 2` and the
size is `2 * mid + 2`.  The vertex `0` is the first hub, the vertices
`1 … mid+1` are the midpoints, and `Fin.last` is the ground, which is the second
hub.  The edge `Fin.castAdd` at a midpoint joins that midpoint to the hub `0`.
The edge `Fin.natAdd` at a midpoint joins that midpoint to the ground.  Every
conductance is `1` and every design weight is the uniform `1 / (2 * mid + 2)`.
No conductance is tuned.  The uniform graph already sits on the boundary.

## The two certificates

The gap form of an edge subset `C` reads, midpoint by midpoint,

    gap(p) = ∑ i, ( (2k·[A-edge i ∈ C] − 1)·(p 0 − p i.succ)²
                  + (2k·[B-edge i ∈ C] − 1)·(p i.succ)² ).

DOMINATION uses the star `C₀ = {A-edge 0} ∪ {every B-edge}`, and the exact
sum of squares, after multiplication by `k`,

    k · gap(p) = (k·p 0 − (2k−1)·u₀ + S)² + (2k−1)·(u₀ + S)²
                 + 2k · ((k−1)·Q − S²),

with `u_i = p i.succ`, `S = ∑_{i ≠ 0} u_i` and `Q = ∑_{i ≠ 0} u_i²`.  The last
bracket is the Cauchy–Schwarz slack over `k − 1` terms.  All three terms are
nonnegative, and the identity is exact.

NO STRICT DOMINATOR uses one uniform direction.  Put

    p 0 = 2(k−1),  p i.succ = k−1 if the midpoint `i` carries BOTH its edges,
                              2k−1 if it carries the hub edge only,
                              −1   if it carries the ground edge only.

At this direction the gap form collapses to the closed count

    gap(p) = 2(k−1)(2k−1) · ∑ i, ( k · (deg of midpoint i in C) − (k+1) ),

and the inner sum is `k·|C| − k·(k+1)`, which vanishes at `|C| = k + 1`.  The
direction is nonzero because `p 0 = 2(k−1) ≠ 0`.  A subset that leaves some
midpoint with no edge is handled by the coordinate direction at that midpoint,
where the gap form reads `−2`.

## What is PROVED here

Every statement below is kernel-checked.  There is no `sorry` and there is no
`native_decide`.

* `bipartiteHubDesign` is a genuine weighted design at the cell
  `(2 * mid + 2, mid + 2)`.  Parseval comes from `Gtz.graphicDesign`, and the
  connectivity of `K(2,k)` is discharged by hand at general `mid`;
* `bipartiteHubDesign_dominates_star`: the star subset dominates weakly;
* `bipartiteHubDesign_no_strictDominator`: NO subset of the rank size dominates
  strictly;
* `bipartiteHubDesign_isTie`: the two halves packaged as `Gtz.IsTie`;
* `not_hasParallelPair_bipartiteHubDesign`: the `2k` incidence rows are pairwise
  non-proportional;
* `not_hingeHoldsAtSize_two_below_floor`: **the hinge is FALSE at
  `(2 * rank − 2, rank)` for every rank `3 ≤ rank`.**  The rank-four member is
  the cell `(6,4)`, which `Gtz.not_hingeHoldsAtSize_six_four` also refutes from
  the concrete `K(2,3)`.  This file needs no import from that module;
* `exists_isTie_not_hasParallelPair_two_below_floor`: the same refutation in
  existence form;
* `bipartiteHubCell_two_below_floor`: the cell arithmetic `2·rank − 2 + 2 = 2·rank`.

MEASURED, and not claimed here: that every spanning tree of `K(2,k)` ties
exactly, and that the count of those trees is `k · 2^(k-1)`.  The proof below
needs neither fact.  It exhibits one dominating subset, and it kills strictness
at every subset with a single direction.  The tree count enters no statement.

MEASURED elsewhere, and not claimed here: that `Gtz.leverageOf` reads the rank
at every atom of every member of the family.
-/
import Mathlib
import Gtz.Core.Basic
import Gtz.Certificates.ResidueDissolution
import Gtz.Design.GraphicInstance
import Gtz.Reduction.SplitTransfer

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 100000

namespace Gtz

open Matrix

variable {mid : ℕ}

/-! ## The graph -/

/-- `K(2,k)` with `k = mid + 1` midpoints, grounded at the second hub.  The
first `mid + 1` edges join each midpoint to the hub `0`.  The last `mid + 1`
edges join each midpoint to the ground. -/
def bipartiteHubGraph (mid : ℕ) :
    MultigraphOnGround (mid + 1 + (mid + 1)) (mid + 1 + 1) where
  edgeTail :=
    Fin.addCases (motive := fun _ => Fin (mid + 1 + 1 + 1))
      (fun _ => 0) (fun i => (Fin.succ i).castSucc)
  edgeHead :=
    Fin.addCases (motive := fun _ => Fin (mid + 1 + 1 + 1))
      (fun i => (Fin.succ i).castSucc) (fun _ => Fin.last (mid + 1 + 1))

/-- The tail of a hub edge is the hub `0`. -/
@[simp] theorem bipartiteHubGraph_tail_castAdd (i : Fin (mid + 1)) :
    (bipartiteHubGraph mid).edgeTail (Fin.castAdd (mid + 1) i) = 0 := by
  simp [bipartiteHubGraph]

/-- The head of a hub edge is its midpoint. -/
@[simp] theorem bipartiteHubGraph_head_castAdd (i : Fin (mid + 1)) :
    (bipartiteHubGraph mid).edgeHead (Fin.castAdd (mid + 1) i)
      = (Fin.succ i).castSucc := by
  simp [bipartiteHubGraph]

/-- The tail of a ground edge is its midpoint. -/
@[simp] theorem bipartiteHubGraph_tail_natAdd (i : Fin (mid + 1)) :
    (bipartiteHubGraph mid).edgeTail (Fin.natAdd (mid + 1) i)
      = (Fin.succ i).castSucc := by
  simp only [bipartiteHubGraph, Fin.addCases_right]

/-- The head of a ground edge is the ground. -/
@[simp] theorem bipartiteHubGraph_head_natAdd (i : Fin (mid + 1)) :
    (bipartiteHubGraph mid).edgeHead (Fin.natAdd (mid + 1) i) = Fin.last (mid + 1 + 1) := by
  simp only [bipartiteHubGraph, Fin.addCases_right]

/-- `K(2,k)` is connected.  Every midpoint touches the ground directly, and the
hub touches the ground through the midpoint `0`. -/
theorem bipartiteHubGraph_isGroundConnected (mid : ℕ) :
    IsGroundConnected (bipartiteHubGraph mid) Finset.univ := by
  have groundToMid : ∀ i : Fin (mid + 1),
      IsEdgeAdjacent (bipartiteHubGraph mid) Finset.univ
        (Fin.last (mid + 1 + 1)) ((Fin.succ i).castSucc) := by
    intro i
    exact ⟨Fin.natAdd (mid + 1) i, Finset.mem_univ _,
      Or.inr ⟨bipartiteHubGraph_tail_natAdd i, bipartiteHubGraph_head_natAdd i⟩⟩
  have midToHub : IsEdgeAdjacent (bipartiteHubGraph mid) Finset.univ
      ((Fin.succ (0 : Fin (mid + 1))).castSucc) 0 :=
    ⟨Fin.castAdd (mid + 1) 0, Finset.mem_univ _,
      Or.inr ⟨bipartiteHubGraph_tail_castAdd 0, bipartiteHubGraph_head_castAdd 0⟩⟩
  intro vertex
  refine Fin.lastCases ?_ ?_ vertex
  · exact Relation.ReflTransGen.refl
  · intro coord
    refine Fin.cases ?_ ?_ coord
    · have hzero : ((0 : Fin (mid + 1 + 1)).castSucc)
          = (0 : Fin (mid + 1 + 1 + 1)) := Fin.castSucc_zero
      rw [hzero]
      exact Relation.ReflTransGen.tail
        (Relation.ReflTransGen.single (groundToMid 0)) midToHub
    · intro i
      exact Relation.ReflTransGen.single (groundToMid i)

/-! ## The design -/

/-- The `K(2,k)` design data: unit conductance on every edge, and the uniform
design weight `1 / (2 * mid + 2)`. -/
noncomputable def bipartiteHubData (mid : ℕ) :
    GraphDesignData (mid + 1 + (mid + 1)) (mid + 1 + 1) where
  graph := bipartiteHubGraph mid
  conductance := fun _ => 1
  conductance_pos := fun _ => one_pos
  weight := fun _ => 1 / ((mid + 1 + (mid + 1) : ℕ) : ℝ)
  weight_pos := by
    intro _
    have : (0 : ℝ) < ((mid + 1 + (mid + 1) : ℕ) : ℝ) := by positivity
    positivity
  weight_sum_one := by
    have hne : ((mid + 1 + (mid + 1) : ℕ) : ℝ) ≠ 0 := by positivity
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  isGroundConnected := bipartiteHubGraph_isGroundConnected mid

/-- The design data carries the `K(2,k)` graph. -/
@[simp] theorem bipartiteHubData_graph (mid : ℕ) :
    (bipartiteHubData mid).graph = bipartiteHubGraph mid := rfl

/-- The `K(2,k)` weighted design at the cell `(2 * mid + 2, mid + 2)`. -/
noncomputable def bipartiteHubDesign (mid : ℕ) :
    WeightedDesign (mid + 1 + (mid + 1)) (mid + 1 + 1) :=
  graphicDesign (bipartiteHubData mid)

/-! ## The gap form -/

/-- The grounded potential at the hub `0` is the reduced potential at the
coordinate `0`. -/
theorem bipartiteHub_groundedPotential_zero (potential : Fin (mid + 1 + 1) → ℝ) :
    groundedPotential potential (0 : Fin (mid + 1 + 1 + 1)) = potential 0 := by
  have hzero : (0 : Fin (mid + 1 + 1 + 1)) = Fin.castSucc (0 : Fin (mid + 1 + 1)) :=
    Fin.castSucc_zero.symm
  rw [hzero, groundedPotential_castSucc]

/-- The potential drop across an edge, in closed form. -/
def bipartiteHubDrop (mid : ℕ) (edge : Fin (mid + 1 + (mid + 1)))
    (potential : Fin (mid + 1 + 1) → ℝ) : ℝ :=
  Fin.addCases (motive := fun _ => ℝ)
    (fun i => potential 0 - potential (Fin.succ i))
    (fun i => potential (Fin.succ i)) edge

/-- The closed-form drops ARE the grounded potential differences. -/
theorem bipartiteHubDrop_eq_grounded (mid : ℕ) (edge : Fin (mid + 1 + (mid + 1)))
    (potential : Fin (mid + 1 + 1) → ℝ) :
    bipartiteHubDrop mid edge potential
      = groundedPotential potential ((bipartiteHubGraph mid).edgeTail edge)
        - groundedPotential potential ((bipartiteHubGraph mid).edgeHead edge) := by
  refine Fin.addCases ?_ ?_ edge
  · intro i
    rw [bipartiteHubDrop, Fin.addCases_left, bipartiteHubGraph_tail_castAdd,
      bipartiteHubGraph_head_castAdd, bipartiteHub_groundedPotential_zero,
      groundedPotential_castSucc]
  · intro i
    rw [bipartiteHubDrop, Fin.addCases_right, bipartiteHubGraph_tail_natAdd,
      bipartiteHubGraph_head_natAdd, groundedPotential_castSucc,
      groundedPotential_last, sub_zero]

/-- **The gap form, selected minus full**, as one sum over all edges with the
selection carried by an indicator. -/
theorem bipartiteHubGap_form_indicator (mid : ℕ)
    (edgeSet : Finset (Fin (mid + 1 + (mid + 1))))
    (potential : Fin (mid + 1 + 1) → ℝ) :
    potential ⬝ᵥ (((bipartiteHubData mid).selectedLaplacian edgeSet
        - (bipartiteHubData mid).fullLaplacian) *ᵥ potential)
      = ∑ edge : Fin (mid + 1 + (mid + 1)),
          ((if edge ∈ edgeSet then ((mid + 1 + (mid + 1) : ℕ) : ℝ) else 0) - 1)
            * bipartiteHubDrop mid edge potential ^ 2 := by
  have hne : ((mid + 1 + (mid + 1) : ℕ) : ℝ) ≠ 0 := by positivity
  rw [Matrix.sub_mulVec, dotProduct_sub, GraphDesignData.selectedLaplacian,
    GraphDesignData.fullLaplacian, laplacianOn_form, laplacianOn_form]
  have hselected : ∑ edge ∈ edgeSet,
        ((bipartiteHubData mid).conductance edge / (bipartiteHubData mid).weight edge) *
          (groundedPotential potential ((bipartiteHubData mid).graph.edgeTail edge)
            - groundedPotential potential ((bipartiteHubData mid).graph.edgeHead edge)) ^ 2
      = ∑ edge : Fin (mid + 1 + (mid + 1)),
          (if edge ∈ edgeSet then ((mid + 1 + (mid + 1) : ℕ) : ℝ) else 0)
            * bipartiteHubDrop mid edge potential ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ edgeSet)]
    have hleft : Finset.univ.filter (· ∈ edgeSet) = edgeSet := by
      ext edge; simp
    have hright : ∀ edge ∈ Finset.univ.filter (fun e => ¬ (e ∈ edgeSet)),
        (if edge ∈ edgeSet then ((mid + 1 + (mid + 1) : ℕ) : ℝ) else 0)
          * bipartiteHubDrop mid edge potential ^ 2 = 0 := by
      intro edge hedge
      simp only [Finset.mem_filter] at hedge
      rw [if_neg hedge.2, zero_mul]
    rw [Finset.sum_congr rfl hright, Finset.sum_const_zero, add_zero, hleft]
    refine Finset.sum_congr rfl fun edge hedge => ?_
    rw [if_pos hedge, bipartiteHubDrop_eq_grounded]
    show ((1 : ℝ) / (1 / ((mid + 1 + (mid + 1) : ℕ) : ℝ))) * _ = _
    rw [one_div_one_div, bipartiteHubData_graph]
  rw [hselected, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun edge _ => ?_
  rw [bipartiteHubDrop_eq_grounded, bipartiteHubData_graph]
  show _ - (1 : ℝ) * _ = _
  ring

/-- **The gap form, midpoint by midpoint.**  This is the shape that both
certificates below consume. -/
theorem bipartiteHubGap_form (mid : ℕ)
    (edgeSet : Finset (Fin (mid + 1 + (mid + 1))))
    (potential : Fin (mid + 1 + 1) → ℝ) :
    potential ⬝ᵥ (((bipartiteHubData mid).selectedLaplacian edgeSet
        - (bipartiteHubData mid).fullLaplacian) *ᵥ potential)
      = ∑ i : Fin (mid + 1),
          (((if Fin.castAdd (mid + 1) i ∈ edgeSet
                then ((mid + 1 + (mid + 1) : ℕ) : ℝ) else 0) - 1)
              * (potential 0 - potential (Fin.succ i)) ^ 2
            + ((if Fin.natAdd (mid + 1) i ∈ edgeSet
                  then ((mid + 1 + (mid + 1) : ℕ) : ℝ) else 0) - 1)
              * potential (Fin.succ i) ^ 2) := by
  rw [bipartiteHubGap_form_indicator, Fin.sum_univ_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [bipartiteHubDrop, bipartiteHubDrop, Fin.addCases_left, Fin.addCases_right]

/-! ## The star subset -/

/-- The star `C₀`: the hub edge at the midpoint `0`, together with every ground
edge.  It carries `mid + 2` edges, which is the rank. -/
def bipartiteHubStar (mid : ℕ) : Finset (Fin (mid + 1 + (mid + 1))) :=
  insert (Fin.castAdd (mid + 1) (0 : Fin (mid + 1)))
    (Finset.image (Fin.natAdd (mid + 1)) Finset.univ)

/-- A hub edge and a ground edge are never the same edge. -/
theorem bipartiteHub_castAdd_ne_natAdd (i j : Fin (mid + 1)) :
    Fin.castAdd (mid + 1) i ≠ Fin.natAdd (mid + 1) j := by
  intro hcontra
  have hval := congrArg Fin.val hcontra
  rw [Fin.val_castAdd, Fin.val_natAdd] at hval
  have := i.isLt
  omega

/-- Every ground edge lies in the star. -/
@[simp] theorem bipartiteHub_natAdd_mem_star (i : Fin (mid + 1)) :
    Fin.natAdd (mid + 1) i ∈ bipartiteHubStar mid :=
  Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))

/-- The hub edge at the midpoint `0` lies in the star. -/
@[simp] theorem bipartiteHub_castAdd_zero_mem_star (mid : ℕ) :
    Fin.castAdd (mid + 1) (0 : Fin (mid + 1)) ∈ bipartiteHubStar mid :=
  Finset.mem_insert_self _ _

/-- No other hub edge lies in the star. -/
@[simp] theorem bipartiteHub_castAdd_succ_not_mem_star (j : Fin mid) :
    Fin.castAdd (mid + 1) (Fin.succ j) ∉ bipartiteHubStar mid := by
  intro hmem
  rcases Finset.mem_insert.mp hmem with heq | himage
  · have hval := congrArg Fin.val heq
    rw [Fin.val_castAdd, Fin.val_castAdd] at hval
    simp at hval
  · obtain ⟨t, _, hteq⟩ := Finset.mem_image.mp himage
    exact bipartiteHub_castAdd_ne_natAdd _ _ hteq.symm

/-- The star carries `mid + 2` edges. -/
theorem bipartiteHubStar_card (mid : ℕ) : (bipartiteHubStar mid).card = mid + 1 + 1 := by
  have hinj : Function.Injective (Fin.natAdd (mid + 1) : Fin (mid + 1) → _) := by
    intro a b hab
    have hval := congrArg Fin.val hab
    rw [Fin.val_natAdd, Fin.val_natAdd] at hval
    exact Fin.ext (by omega)
  have hnot : Fin.castAdd (mid + 1) (0 : Fin (mid + 1))
      ∉ Finset.image (Fin.natAdd (mid + 1)) (Finset.univ : Finset (Fin (mid + 1))) := by
    intro hmem
    obtain ⟨t, _, hteq⟩ := Finset.mem_image.mp hmem
    exact bipartiteHub_castAdd_ne_natAdd _ _ hteq.symm
  rw [bipartiteHubStar, Finset.card_insert_of_notMem hnot,
    Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-! ## The star dominates -/

/-- The scalar inequality behind the star certificate.  Multiplied by `mid + 1`
the left side is the exact sum of squares
`A² + (2·mid+1)·(u + S)² + (2·mid+2)·(mid·Q − S²)`, and the last bracket is the
Cauchy–Schwarz slack over `mid` terms. -/
theorem bipartiteHubStar_form_nonneg (mid : ℕ) (hub first : ℝ) (rest : Fin mid → ℝ) :
    0 ≤ (2 * (mid : ℝ) + 1) * (hub - first) ^ 2 + (2 * (mid : ℝ) + 1) * first ^ 2
      + ∑ j : Fin mid, (-(hub - rest j) ^ 2 + (2 * (mid : ℝ) + 1) * rest j ^ 2) := by
  set total : ℝ := ∑ j : Fin mid, rest j with htotal
  set square : ℝ := ∑ j : Fin mid, rest j ^ 2 with hsquare
  have hcauchy : total ^ 2 ≤ (mid : ℝ) * square := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin mid))) (f := rest)
    rwa [Finset.card_univ, Fintype.card_fin] at this
  have hexpand : ∑ j : Fin mid, (-(hub - rest j) ^ 2 + (2 * (mid : ℝ) + 1) * rest j ^ 2)
      = (mid : ℝ) * (-hub ^ 2) + 2 * hub * total + 2 * (mid : ℝ) * square := by
    have hterm : ∀ j : Fin mid, -(hub - rest j) ^ 2 + (2 * (mid : ℝ) + 1) * rest j ^ 2
        = -hub ^ 2 + 2 * hub * rest j + 2 * (mid : ℝ) * rest j ^ 2 := by
      intro j; ring
    rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_add_distrib,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum, htotal, hsquare]
  rw [hexpand]
  have hkey : ((mid : ℝ) + 1) *
      ((2 * (mid : ℝ) + 1) * (hub - first) ^ 2 + (2 * (mid : ℝ) + 1) * first ^ 2
        + ((mid : ℝ) * (-hub ^ 2) + 2 * hub * total + 2 * (mid : ℝ) * square))
      = (((mid : ℝ) + 1) * hub - (2 * (mid : ℝ) + 1) * first + total) ^ 2
        + (2 * (mid : ℝ) + 1) * (first + total) ^ 2
        + (2 * (mid : ℝ) + 2) * ((mid : ℝ) * square - total ^ 2) := by ring
  have hslack : 0 ≤ (2 * (mid : ℝ) + 2) * ((mid : ℝ) * square - total ^ 2) := by
    have hnn : (0 : ℝ) ≤ (mid : ℝ) * square - total ^ 2 := by linarith
    positivity
  have hone : (0 : ℝ) < (mid : ℝ) + 1 := by positivity
  nlinarith [hkey, hslack, sq_nonneg (((mid : ℝ) + 1) * hub - (2 * (mid : ℝ) + 1) * first + total),
    mul_nonneg (by positivity : (0:ℝ) ≤ 2 * (mid : ℝ) + 1) (sq_nonneg (first + total)), hone]

/-- The size cast, once. -/
theorem bipartiteHub_size_cast (mid : ℕ) :
    ((mid + 1 + (mid + 1) : ℕ) : ℝ) = 2 * (mid : ℝ) + 2 := by push_cast; ring

/-- **The star dominates weakly.** -/
theorem bipartiteHubDesign_dominates_star (mid : ℕ) :
    Dominates (bipartiteHubDesign mid) (bipartiteHubStar mid) := by
  rw [bipartiteHubDesign, graphicDesign_dominates_iff]
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun potential => ?_⟩
  · refine isHermitian_of_transpose_eq ?_
    rw [Matrix.transpose_sub, (bipartiteHubData mid).selectedLaplacian_transpose,
      (bipartiteHubData mid).fullLaplacian_transpose]
  · rw [star_trivial, bipartiteHubGap_form, Fin.sum_univ_succ]
    have hrest : ∀ j : Fin mid,
        (((if Fin.castAdd (mid + 1) (Fin.succ j) ∈ bipartiteHubStar mid
              then ((mid + 1 + (mid + 1) : ℕ) : ℝ) else 0) - 1)
            * (potential 0 - potential (Fin.succ (Fin.succ j))) ^ 2
          + ((if Fin.natAdd (mid + 1) (Fin.succ j) ∈ bipartiteHubStar mid
                then ((mid + 1 + (mid + 1) : ℕ) : ℝ) else 0) - 1)
            * potential (Fin.succ (Fin.succ j)) ^ 2)
        = -(potential 0 - potential (Fin.succ (Fin.succ j))) ^ 2
          + (2 * (mid : ℝ) + 1) * potential (Fin.succ (Fin.succ j)) ^ 2 := by
      intro j
      rw [if_neg (bipartiteHub_castAdd_succ_not_mem_star j),
        if_pos (bipartiteHub_natAdd_mem_star (Fin.succ j)), bipartiteHub_size_cast]
      ring
    rw [Finset.sum_congr rfl fun j _ => hrest j,
      if_pos (bipartiteHub_castAdd_zero_mem_star mid),
      if_pos (bipartiteHub_natAdd_mem_star (0 : Fin (mid + 1))), bipartiteHub_size_cast]
    have hshape : (2 * (mid : ℝ) + 2 - 1) * (potential 0 - potential (Fin.succ 0)) ^ 2
        + (2 * (mid : ℝ) + 2 - 1) * potential (Fin.succ 0) ^ 2
        = (2 * (mid : ℝ) + 1) * (potential 0 - potential (Fin.succ 0)) ^ 2
          + (2 * (mid : ℝ) + 1) * potential (Fin.succ 0) ^ 2 := by ring
    rw [hshape]
    exact bipartiteHubStar_form_nonneg mid (potential 0) (potential (Fin.succ 0))
      (fun j => potential (Fin.succ (Fin.succ j)))

/-! ## No subset dominates strictly -/

/-- A nonzero direction with a nonpositive gap form kills strictness. -/
theorem bipartiteHubGap_not_posDef_of_direction {mid : ℕ}
    {edgeSet : Finset (Fin (mid + 1 + (mid + 1)))} {potential : Fin (mid + 1 + 1) → ℝ}
    (hnonzero : potential ≠ 0)
    (hnonpos : potential ⬝ᵥ (((bipartiteHubData mid).selectedLaplacian edgeSet
      - (bipartiteHubData mid).fullLaplacian) *ᵥ potential) ≤ 0) :
    ¬ ((bipartiteHubData mid).selectedLaplacian edgeSet
        - (bipartiteHubData mid).fullLaplacian).PosDef := by
  intro hposDef
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hposDef).2 hnonzero
  rw [star_trivial] at hpos
  linarith

/-- The coordinate direction at one midpoint. -/
def bipartiteHubSpike (mid : ℕ) (i : Fin (mid + 1)) : Fin (mid + 1 + 1) → ℝ :=
  fun coord => if coord = Fin.succ i then 1 else 0

/-- The spike direction is nonzero. -/
theorem bipartiteHubSpike_ne_zero (mid : ℕ) (i : Fin (mid + 1)) :
    bipartiteHubSpike mid i ≠ 0 := by
  intro hzero
  have hval : bipartiteHubSpike mid i (Fin.succ i) = 0 := by rw [hzero]; rfl
  rw [bipartiteHubSpike, if_pos rfl] at hval
  exact one_ne_zero hval

/-- **A midpoint with no edge makes the gap form read `−2`.** -/
theorem bipartiteHubSpike_gap (mid : ℕ) (edgeSet : Finset (Fin (mid + 1 + (mid + 1))))
    (i : Fin (mid + 1)) (hA : Fin.castAdd (mid + 1) i ∉ edgeSet)
    (hB : Fin.natAdd (mid + 1) i ∉ edgeSet) :
    bipartiteHubSpike mid i ⬝ᵥ (((bipartiteHubData mid).selectedLaplacian edgeSet
        - (bipartiteHubData mid).fullLaplacian) *ᵥ bipartiteHubSpike mid i) = -2 := by
  have hhub : bipartiteHubSpike mid i 0 = 0 := by
    rw [bipartiteHubSpike, if_neg (Ne.symm (Fin.succ_ne_zero i))]
  rw [bipartiteHubGap_form]
  rw [Finset.sum_eq_single i]
  · rw [if_neg hA, if_neg hB, hhub, bipartiteHubSpike, if_pos rfl]
    ring
  · intro j _ hjne
    have hzero : bipartiteHubSpike mid i (Fin.succ j) = 0 := by
      rw [bipartiteHubSpike, if_neg (fun hcontra => hjne (Fin.succ_injective _ hcontra))]
    rw [hzero, hhub]
    ring
  · intro hcontra
    exact absurd (Finset.mem_univ i) hcontra

/-- The uniform kernel direction of an edge subset.  The hub reads `2(k−1)`.  A
midpoint reads `k−1` when it carries both its edges, `2k−1` when it carries the
hub edge only, and `−1` when it carries the ground edge only. -/
noncomputable def bipartiteHubKernel (mid : ℕ)
    (edgeSet : Finset (Fin (mid + 1 + (mid + 1)))) : Fin (mid + 1 + 1) → ℝ :=
  Fin.cases (2 * (mid : ℝ))
    (fun i => if Fin.castAdd (mid + 1) i ∈ edgeSet then
                (if Fin.natAdd (mid + 1) i ∈ edgeSet then (mid : ℝ) else 2 * (mid : ℝ) + 1)
              else -1)

/-- The kernel direction reads `2(k−1)` at the hub. -/
@[simp] theorem bipartiteHubKernel_zero (mid : ℕ)
    (edgeSet : Finset (Fin (mid + 1 + (mid + 1)))) :
    bipartiteHubKernel mid edgeSet 0 = 2 * (mid : ℝ) := rfl

/-- The kernel direction at a midpoint. -/
@[simp] theorem bipartiteHubKernel_succ (mid : ℕ)
    (edgeSet : Finset (Fin (mid + 1 + (mid + 1)))) (i : Fin (mid + 1)) :
    bipartiteHubKernel mid edgeSet (Fin.succ i)
      = if Fin.castAdd (mid + 1) i ∈ edgeSet then
          (if Fin.natAdd (mid + 1) i ∈ edgeSet then (mid : ℝ) else 2 * (mid : ℝ) + 1)
        else -1 := rfl

/-- The kernel direction is nonzero whenever the rank is at least three. -/
theorem bipartiteHubKernel_ne_zero (mid : ℕ) (hmid : 1 ≤ mid)
    (edgeSet : Finset (Fin (mid + 1 + (mid + 1)))) :
    bipartiteHubKernel mid edgeSet ≠ 0 := by
  intro hzero
  have hval : bipartiteHubKernel mid edgeSet 0 = 0 := by rw [hzero]; rfl
  rw [bipartiteHubKernel_zero] at hval
  have hpos : (0 : ℝ) < (mid : ℝ) := by exact_mod_cast hmid
  linarith

/-- **The gap term at one midpoint, in closed form.**  The reading depends only
on the number of edges the midpoint carries. -/
theorem bipartiteHubKernel_term (mid : ℕ) (edgeSet : Finset (Fin (mid + 1 + (mid + 1))))
    (i : Fin (mid + 1))
    (hcover : Fin.castAdd (mid + 1) i ∈ edgeSet ∨ Fin.natAdd (mid + 1) i ∈ edgeSet) :
    (((if Fin.castAdd (mid + 1) i ∈ edgeSet then ((mid + 1 + (mid + 1) : ℕ) : ℝ) else 0) - 1)
        * (bipartiteHubKernel mid edgeSet 0
            - bipartiteHubKernel mid edgeSet (Fin.succ i)) ^ 2
      + ((if Fin.natAdd (mid + 1) i ∈ edgeSet then ((mid + 1 + (mid + 1) : ℕ) : ℝ) else 0) - 1)
        * bipartiteHubKernel mid edgeSet (Fin.succ i) ^ 2)
    = 2 * (mid : ℝ) * (2 * (mid : ℝ) + 1)
        * (((mid : ℝ) + 1)
            * ((if Fin.castAdd (mid + 1) i ∈ edgeSet then (1 : ℝ) else 0)
              + (if Fin.natAdd (mid + 1) i ∈ edgeSet then (1 : ℝ) else 0))
          - ((mid : ℝ) + 2)) := by
  rw [bipartiteHubKernel_zero, bipartiteHubKernel_succ, bipartiteHub_size_cast]
  rcases hcover with hA | hB
  · by_cases hB : Fin.natAdd (mid + 1) i ∈ edgeSet
    · simp only [hA, hB, if_true]; ring
    · simp only [hA, hB, if_true, if_false]; ring
  · by_cases hA : Fin.castAdd (mid + 1) i ∈ edgeSet
    · simp only [hA, hB, if_true]; ring
    · simp only [hA, hB, if_true, if_false]; ring

/-- The two indicators of a midpoint sum, over all midpoints, to the size of the
edge subset. -/
theorem bipartiteHub_indicator_sum (mid : ℕ)
    (edgeSet : Finset (Fin (mid + 1 + (mid + 1)))) :
    ∑ i : Fin (mid + 1),
        ((if Fin.castAdd (mid + 1) i ∈ edgeSet then (1 : ℝ) else 0)
          + (if Fin.natAdd (mid + 1) i ∈ edgeSet then (1 : ℝ) else 0))
      = (edgeSet.card : ℝ) := by
  have hall : ∑ edge : Fin (mid + 1 + (mid + 1)),
      (if edge ∈ edgeSet then (1 : ℝ) else 0) = (edgeSet.card : ℝ) := by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsplit := Fin.sum_univ_add
    (fun edge : Fin (mid + 1 + (mid + 1)) => if edge ∈ edgeSet then (1 : ℝ) else 0)
  rw [Finset.sum_add_distrib, ← hall, hsplit]

/-- **The kernel direction reads exactly zero at a covering subset of the rank
size.**  The closed count telescopes against the cardinality. -/
theorem bipartiteHubKernel_gap (mid : ℕ) (edgeSet : Finset (Fin (mid + 1 + (mid + 1))))
    (hcard : edgeSet.card = mid + 1 + 1)
    (hcover : ∀ i : Fin (mid + 1),
      Fin.castAdd (mid + 1) i ∈ edgeSet ∨ Fin.natAdd (mid + 1) i ∈ edgeSet) :
    bipartiteHubKernel mid edgeSet ⬝ᵥ
        (((bipartiteHubData mid).selectedLaplacian edgeSet
          - (bipartiteHubData mid).fullLaplacian) *ᵥ bipartiteHubKernel mid edgeSet) = 0 := by
  have hinner : ∑ i : Fin (mid + 1),
      (((mid : ℝ) + 1)
          * ((if Fin.castAdd (mid + 1) i ∈ edgeSet then (1 : ℝ) else 0)
            + (if Fin.natAdd (mid + 1) i ∈ edgeSet then (1 : ℝ) else 0))
        - ((mid : ℝ) + 2)) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, bipartiteHub_indicator_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcard]
    push_cast
    ring
  rw [bipartiteHubGap_form,
    Finset.sum_congr rfl fun i _ => bipartiteHubKernel_term mid edgeSet i (hcover i),
    ← Finset.mul_sum, hinner, mul_zero]

/-- **NO SUBSET OF THE RANK SIZE DOMINATES STRICTLY.**  A subset that leaves a
midpoint bare fails at the coordinate direction of that midpoint.  Every other
subset of the rank size ties exactly at the uniform kernel direction. -/
theorem bipartiteHubDesign_no_strictDominator (mid : ℕ) (hmid : 1 ≤ mid)
    (edgeSet : Finset (Fin (mid + 1 + (mid + 1)))) (hcard : edgeSet.card = mid + 1 + 1) :
    ¬ (subsetSum (bipartiteHubDesign mid) edgeSet - 1).PosDef := by
  rw [bipartiteHubDesign, graphicDesign_posDef_iff]
  by_cases hcover : ∀ i : Fin (mid + 1),
      Fin.castAdd (mid + 1) i ∈ edgeSet ∨ Fin.natAdd (mid + 1) i ∈ edgeSet
  · exact bipartiteHubGap_not_posDef_of_direction
      (bipartiteHubKernel_ne_zero mid hmid edgeSet)
      (le_of_eq (bipartiteHubKernel_gap mid edgeSet hcard hcover))
  · push_neg at hcover
    obtain ⟨i, hA, hB⟩ := hcover
    refine bipartiteHubGap_not_posDef_of_direction (bipartiteHubSpike_ne_zero mid i) ?_
    rw [bipartiteHubSpike_gap mid edgeSet i hA hB]
    norm_num

/-! ## The tie, the parallel pair, and the hinge -/

/-- **`K(2,k)` is an exact tie at the cell `(2·mid+2, mid+2)`.** -/
theorem bipartiteHubDesign_isTie (mid : ℕ) (hmid : 1 ≤ mid) :
    IsTie (bipartiteHubDesign mid) :=
  ⟨⟨bipartiteHubStar mid, bipartiteHubStar_card mid, bipartiteHubDesign_dominates_star mid⟩,
    fun edgeSet hcard => bipartiteHubDesign_no_strictDominator mid hmid edgeSet hcard⟩

/-! ## No parallel pair -/

/-- The reduced incidence row of a hub edge. -/
theorem bipartiteHubEdgeVector_castAdd (mid : ℕ) (i : Fin (mid + 1))
    (coord : Fin (mid + 1 + 1)) :
    (bipartiteHubGraph mid).edgeVector (Fin.castAdd (mid + 1) i) coord
      = (if coord = 0 then (1 : ℝ) else 0) - (if coord = Fin.succ i then (1 : ℝ) else 0) := by
  have hhub : ((0 : Fin (mid + 1 + 1 + 1)) = coord.castSucc) ↔ (coord = 0) := by
    rw [← Fin.castSucc_zero, Fin.castSucc_inj, eq_comm]
  have hmidpoint : ((Fin.succ i).castSucc = coord.castSucc) ↔ (coord = Fin.succ i) := by
    rw [Fin.castSucc_inj, eq_comm]
  rw [MultigraphOnGround.edgeVector, bipartiteHubGraph_tail_castAdd,
    bipartiteHubGraph_head_castAdd, if_congr hhub rfl rfl, if_congr hmidpoint rfl rfl]

/-- The reduced incidence row of a ground edge. -/
theorem bipartiteHubEdgeVector_natAdd (mid : ℕ) (i : Fin (mid + 1))
    (coord : Fin (mid + 1 + 1)) :
    (bipartiteHubGraph mid).edgeVector (Fin.natAdd (mid + 1) i) coord
      = (if coord = Fin.succ i then (1 : ℝ) else 0) := by
  have hmidpoint : ((Fin.succ i).castSucc = coord.castSucc) ↔ (coord = Fin.succ i) := by
    rw [Fin.castSucc_inj, eq_comm]
  have hground : ¬ (Fin.last (mid + 1 + 1) = coord.castSucc) := by
    intro hcontra
    exact absurd hcontra.symm (ne_of_lt (Fin.castSucc_lt_last coord))
  rw [MultigraphOnGround.edgeVector, bipartiteHubGraph_tail_natAdd,
    bipartiteHubGraph_head_natAdd, if_congr hmidpoint rfl rfl, if_neg hground, sub_zero]

/-- **`K(2,k)` has no parallel pair.**  The `2k` incidence rows are pairwise
non-proportional, and proportionality of atoms descends to the rows. -/
theorem not_hasParallelPair_bipartiteHubDesign (mid : ℕ) :
    ¬ HasParallelPair (bipartiteHubDesign mid) := by
  rintro ⟨keptLabel, dropLabel, ratio, hdistinct, hparallel⟩
  obtain ⟨scale, hvec⟩ :=
    exists_edgeVector_parallel_of_graphicAtom_parallel (bipartiteHubData mid)
      keptLabel dropLabel hparallel
  rw [bipartiteHubData_graph] at hvec
  induction keptLabel using Fin.addCases with
  | left kept =>
    induction dropLabel using Fin.addCases with
    | left drop =>
      have hne : Fin.succ drop ≠ Fin.succ kept := by
        intro hcontra
        exact hdistinct (congrArg (Fin.castAdd (mid + 1)) (Fin.succ_injective _ hcontra).symm)
      have hat := congrFun hvec (Fin.succ drop)
      rw [bipartiteHubEdgeVector_castAdd, Pi.smul_apply, smul_eq_mul,
        bipartiteHubEdgeVector_castAdd, if_neg (Fin.succ_ne_zero drop), if_pos rfl,
        if_neg hne] at hat
      norm_num at hat
    | right drop =>
      have hatHub := congrFun hvec 0
      rw [bipartiteHubEdgeVector_natAdd, Pi.smul_apply, smul_eq_mul,
        bipartiteHubEdgeVector_castAdd, if_neg (Ne.symm (Fin.succ_ne_zero drop)),
        if_pos rfl, if_neg (Ne.symm (Fin.succ_ne_zero kept))] at hatHub
      have hscale : scale = 0 := by linarith
      have hat := congrFun hvec (Fin.succ drop)
      rw [bipartiteHubEdgeVector_natAdd, Pi.smul_apply, smul_eq_mul,
        bipartiteHubEdgeVector_castAdd, if_pos rfl, hscale] at hat
      norm_num at hat
  | right kept =>
    induction dropLabel using Fin.addCases with
    | left drop =>
      have hat := congrFun hvec 0
      rw [bipartiteHubEdgeVector_castAdd, Pi.smul_apply, smul_eq_mul,
        bipartiteHubEdgeVector_natAdd, if_pos rfl,
        if_neg (Ne.symm (Fin.succ_ne_zero drop)),
        if_neg (Ne.symm (Fin.succ_ne_zero kept))] at hat
      norm_num at hat
    | right drop =>
      have hne : Fin.succ drop ≠ Fin.succ kept := by
        intro hcontra
        exact hdistinct (congrArg (Fin.natAdd (mid + 1)) (Fin.succ_injective _ hcontra).symm)
      have hat := congrFun hvec (Fin.succ drop)
      rw [bipartiteHubEdgeVector_natAdd, Pi.smul_apply, smul_eq_mul,
        bipartiteHubEdgeVector_natAdd, if_pos rfl, if_neg hne] at hat
      norm_num at hat

/-! ## The hinge, two below the floor, at every rank -/

/-- **THE HINGE IS FALSE TWO BELOW THE FLOOR, AT EVERY RANK.**  For every rank at
least three, the complete bipartite graph `K(2, rank − 1)` at unit conductance
and uniform weight is an exact tie with no parallel pair at the cell
`(2 · rank − 2, rank)`.  That cell sits two below the cell floor
`2 * rank ≤ size`. -/
theorem not_hingeHoldsAtSize_two_below_floor (rank : ℕ) (hrank : 3 ≤ rank) :
    ¬ HingeHoldsAtSize (2 * rank - 2) rank := by
  obtain ⟨mid, rfl⟩ : ∃ mid, rank = mid + 1 + 1 := ⟨rank - 2, by omega⟩
  have hmid : 1 ≤ mid := by omega
  have hsize : 2 * (mid + 1 + 1) - 2 = mid + 1 + (mid + 1) := by omega
  rw [hsize]
  intro hhinge
  exact not_hasParallelPair_bipartiteHubDesign mid
    (hhinge (bipartiteHubDesign mid) (bipartiteHubDesign_isTie mid hmid))

/-- **A tie with no parallel pair two below the floor, at every rank.**  The
existence form, for a consumer that wants the witness rather than the
negation. -/
theorem exists_isTie_not_hasParallelPair_two_below_floor (rank : ℕ) (hrank : 3 ≤ rank) :
    ∃ D : WeightedDesign (2 * rank - 2) rank, IsTie D ∧ ¬ HasParallelPair D := by
  obtain ⟨mid, rfl⟩ : ∃ mid, rank = mid + 1 + 1 := ⟨rank - 2, by omega⟩
  have hmid : 1 ≤ mid := by omega
  have hsize : 2 * (mid + 1 + 1) - 2 = mid + 1 + (mid + 1) := by omega
  rw [hsize]
  exact ⟨bipartiteHubDesign mid, bipartiteHubDesign_isTie mid hmid,
    not_hasParallelPair_bipartiteHubDesign mid⟩

/-- The cell of this family sits two below the floor. -/
theorem bipartiteHubCell_two_below_floor (rank : ℕ) (hrank : 3 ≤ rank) :
    2 * rank - 2 + 2 = 2 * rank := by omega

end Gtz
