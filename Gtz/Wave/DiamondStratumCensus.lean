/-
Copyright (c) 2026 Grigory Evko. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Gtz.Wave.StratumCensusFixtures
import Gtz.Design.DiamondLeverage
import Gtz.Reduction.SplitTransfer

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

/-!
# The dominator type of the diamond, the only landed primitive tie

`Gtz.diamondDesign` is the one primitive tie this tree owns.  It is a tie
(`Gtz.diamondDesign_isTie`), it carries no parallel pair
(`Gtz.not_hasParallelPair_diamondDesign`), and it is all-heavy
(`Gtz.diamondDesign_allHeavy`).  Its eight dominating triples are decided in
closed form by `Gtz.diamondDesign_dominates_iff`.  What no module records is the
TYPE of those dominators.

This module records it.  Every dominating triple of the diamond is smooth: the
design carries no `Gtz.HasKOneDominator` and no corner dominator, so at every
dominating triple two of the three inside pair minors are strictly positive.

The route is the shortcut of `Gtz.not_hasKOneDominator_of_forall_pairGapMinor_ne_zero`,
which reads the dominator type off the pair minors alone and never enumerates
the ten triples.  The pair minors need the squared pairings, and those need one
brick the tree lacked: the graphic pairing law.  Part 1 lands it.

The brick is stated in SQUARED form on purpose.  A graphic atom carries a square
root of the conductance-to-weight ratio, and the diamond's spine pairings are
irrational.  The square clears both roots at once, and the pair minor reads the
squared pairing anyway.
-/

namespace Gtz

open Matrix Finset

variable {edgeCount vertexRank : ℕ}

/-! ## Part 1 — the graphic pairing without inverting the Laplacian

`Gtz.leverageOf_graphicAtom_of_solves` reads an atom's leverage off a unit-current
potential.  Its pairing sibling was missing.  The proof is the same one, with the
two edges kept apart and the closing commutation moved to the front.
-/

/-- **THE GRAPHIC PAIRING, SQUARED, WITHOUT INVERTING THE LAPLACIAN.**  If
`potential` solves `L y = b_f` — the potential of a unit current injected across
the second edge — then the squared pairing of the two design atoms is the product
of the two conductance-to-weight ratios times the squared drop of that potential
across the first edge.

The squared form clears both square roots at once, and it is what a pair minor
reads. -/
theorem sq_atomPairing_graphicAtom_of_solves (data : GraphDesignData edgeCount vertexRank)
    (firstEdge secondEdge : Fin edgeCount) (potential : Fin vertexRank → ℝ)
    (hsolve : data.fullLaplacian *ᵥ potential = data.graph.edgeVector secondEdge) :
    ((graphicDesign data).atom firstEdge ⬝ᵥ (graphicDesign data).atom secondEdge) ^ 2
      = (data.conductance firstEdge / data.weight firstEdge)
        * (data.conductance secondEdge / data.weight secondEdge)
        * (data.graph.edgeVector firstEdge ⬝ᵥ potential) ^ 2 := by
  have hfirstRatio : (0 : ℝ) ≤ data.conductance firstEdge / data.weight firstEdge :=
    div_nonneg (data.conductance_pos firstEdge).le (data.weight_pos firstEdge).le
  have hsecondRatio : (0 : ℝ) ≤ data.conductance secondEdge / data.weight secondEdge :=
    div_nonneg (data.conductance_pos secondEdge).le (data.weight_pos secondEdge).le
  have hkey : (data.whitener * (data.whitener)ᵀ)
      *ᵥ data.graph.edgeVector secondEdge = potential := by
    rw [← hsolve, Matrix.mulVec_mulVec, whitener_gram_mul_fullLaplacian, Matrix.one_mulVec]
  have hquad : ((data.whitener)ᵀ *ᵥ data.graph.edgeVector firstEdge)
      ⬝ᵥ ((data.whitener)ᵀ *ᵥ data.graph.edgeVector secondEdge)
      = data.graph.edgeVector firstEdge ⬝ᵥ potential := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
      Matrix.mulVec_mulVec, hkey, dotProduct_comm]
  have hdot : (graphicDesign data).atom firstEdge ⬝ᵥ (graphicDesign data).atom secondEdge
      = Real.sqrt (data.conductance firstEdge / data.weight firstEdge)
        * Real.sqrt (data.conductance secondEdge / data.weight secondEdge)
        * (data.graph.edgeVector firstEdge ⬝ᵥ potential) := by
    rw [graphicDesign_atom, graphicDesign_atom, graphicAtom_eq_whitenedRow,
      graphicAtom_eq_whitenedRow, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, hquad]
    ring
  rw [hdot, mul_pow, mul_pow, Real.sq_sqrt hfirstRatio, Real.sq_sqrt hsecondRatio]

/-! ## Part 2 — the twenty-five squared pairings of the diamond

The five unit-current potentials are landed in `Gtz.DiamondLeverage`.  Each one
delivers a whole column of squared pairings through Part 1.
-/

/-- The squared pairings of the diamond, in closed form.  The spine is edge zero
and the four rim edges follow. -/
noncomputable def diamondSqPairing : Fin 5 → Fin 5 → ℝ :=
  ![![4, 3 / 2, 3 / 2, 3 / 2, 3 / 2],
    ![3 / 2, 169 / 16, 9 / 16, 49 / 16, 9 / 16],
    ![3 / 2, 9 / 16, 169 / 16, 9 / 16, 49 / 16],
    ![3 / 2, 49 / 16, 9 / 16, 169 / 16, 9 / 16],
    ![3 / 2, 9 / 16, 49 / 16, 9 / 16, 169 / 16]]

/-- The column of squared pairings against the spine. -/
theorem diamondDesign_sq_pairing_spine (firstEdge : Fin 5) :
    (diamondDesign.atom firstEdge ⬝ᵥ diamondDesign.atom 0) ^ 2
      = diamondSqPairing firstEdge 0 := by
  rw [show diamondDesign = graphicDesign diamondData from rfl,
    sq_atomPairing_graphicAtom_of_solves diamondData firstEdge 0 _
      diamondFullLaplacian_solves_spine, diamondEdgeVector_eq]
  fin_cases firstEdge <;>
    norm_num [diamondData, diamondSqPairing, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, Matrix.tail_cons]

/-- The column of squared pairings against the first rim edge. -/
theorem diamondDesign_sq_pairing_rimOne (firstEdge : Fin 5) :
    (diamondDesign.atom firstEdge ⬝ᵥ diamondDesign.atom 1) ^ 2
      = diamondSqPairing firstEdge 1 := by
  rw [show diamondDesign = graphicDesign diamondData from rfl,
    sq_atomPairing_graphicAtom_of_solves diamondData firstEdge 1 _
      diamondFullLaplacian_solves_rimOne, diamondEdgeVector_eq]
  fin_cases firstEdge <;>
    norm_num [diamondData, diamondSqPairing, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, Matrix.tail_cons]

/-- The column of squared pairings against the second rim edge. -/
theorem diamondDesign_sq_pairing_rimTwo (firstEdge : Fin 5) :
    (diamondDesign.atom firstEdge ⬝ᵥ diamondDesign.atom 2) ^ 2
      = diamondSqPairing firstEdge 2 := by
  rw [show diamondDesign = graphicDesign diamondData from rfl,
    sq_atomPairing_graphicAtom_of_solves diamondData firstEdge 2 _
      diamondFullLaplacian_solves_rimTwo, diamondEdgeVector_eq]
  fin_cases firstEdge <;>
    norm_num [diamondData, diamondSqPairing, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, Matrix.tail_cons]

/-- The column of squared pairings against the third rim edge. -/
theorem diamondDesign_sq_pairing_rimThree (firstEdge : Fin 5) :
    (diamondDesign.atom firstEdge ⬝ᵥ diamondDesign.atom 3) ^ 2
      = diamondSqPairing firstEdge 3 := by
  rw [show diamondDesign = graphicDesign diamondData from rfl,
    sq_atomPairing_graphicAtom_of_solves diamondData firstEdge 3 _
      diamondFullLaplacian_solves_rimThree, diamondEdgeVector_eq]
  fin_cases firstEdge <;>
    norm_num [diamondData, diamondSqPairing, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, Matrix.tail_cons]

/-- The column of squared pairings against the fourth rim edge. -/
theorem diamondDesign_sq_pairing_rimFour (firstEdge : Fin 5) :
    (diamondDesign.atom firstEdge ⬝ᵥ diamondDesign.atom 4) ^ 2
      = diamondSqPairing firstEdge 4 := by
  rw [show diamondDesign = graphicDesign diamondData from rfl,
    sq_atomPairing_graphicAtom_of_solves diamondData firstEdge 4 _
      diamondFullLaplacian_solves_rimFour, diamondEdgeVector_eq]
  fin_cases firstEdge <;>
    norm_num [diamondData, diamondSqPairing, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, Matrix.tail_cons]

/-- **THE TWENTY-FIVE SQUARED PAIRINGS.**  The five columns, assembled. -/
theorem diamondDesign_sq_pairing (firstEdge secondEdge : Fin 5) :
    (diamondDesign.atom firstEdge ⬝ᵥ diamondDesign.atom secondEdge) ^ 2
      = diamondSqPairing firstEdge secondEdge := by
  fin_cases secondEdge
  · exact diamondDesign_sq_pairing_spine firstEdge
  · exact diamondDesign_sq_pairing_rimOne firstEdge
  · exact diamondDesign_sq_pairing_rimTwo firstEdge
  · exact diamondDesign_sq_pairing_rimThree firstEdge
  · exact diamondDesign_sq_pairing_rimFour firstEdge

/-! ## Part 3 — the pair minors, and the dominator type -/

/-- The leverage of every diamond atom, uniformly in the edge. -/
theorem diamondDesign_leverage (edge : Fin 5) :
    leverageOf (diamondDesign.atom edge) = ![2, 13 / 4, 13 / 4, 13 / 4, 13 / 4] edge := by
  fin_cases edge
  · exact diamondDesign_leverage_spine
  · exact diamondDesign_leverage_rimOne
  · exact diamondDesign_leverage_rimTwo
  · exact diamondDesign_leverage_rimThree
  · exact diamondDesign_leverage_rimFour

/-- **NO PAIR MINOR OF THE DIAMOND VANISHES.**  The spine carries leverage two
and the rim carries thirteen quarters, so the minors take the values three
quarters at the four spine pairs, nine halves at four rim pairs, and two at the
two diagonals.  The diagonal entries are negative and also nonzero. -/
theorem diamondDesign_pairGapMinor_ne_zero (firstEdge secondEdge : Fin 5) :
    pairGapMinor (diamondDesign.atom firstEdge) (diamondDesign.atom secondEdge) ≠ 0 := by
  rw [pairGapMinor, diamondDesign_leverage, diamondDesign_leverage,
    diamondDesign_sq_pairing]
  fin_cases firstEdge <;> fin_cases secondEdge <;>
    norm_num [diamondSqPairing]

/-- **THE DIAMOND HAS NO `K1` DOMINATOR.**  This is the first dominator-type
verdict at a landed PRIMITIVE tie. -/
theorem not_hasKOneDominator_diamondDesign : ¬ HasKOneDominator diamondDesign :=
  not_hasKOneDominator_of_forall_pairGapMinor_ne_zero diamondDesign
    fun firstEdge secondEdge _ => diamondDesign_pairGapMinor_ne_zero firstEdge secondEdge

/-- **AND NO CORNER DOMINATOR.**  At each of the diamond's eight dominating
triples two of the three inside pair minors are strictly positive, so every
dominator is smooth. -/
theorem diamondDesign_two_pairGapMinor_pos {x y z : Fin 5}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hdom : Dominates diamondDesign ({x, y, z} : Finset (Fin 5))) :
    (0 < pairGapMinor (diamondDesign.atom x) (diamondDesign.atom y)
        ∧ 0 < pairGapMinor (diamondDesign.atom x) (diamondDesign.atom z))
      ∨ (0 < pairGapMinor (diamondDesign.atom x) (diamondDesign.atom y)
        ∧ 0 < pairGapMinor (diamondDesign.atom y) (diamondDesign.atom z))
      ∨ (0 < pairGapMinor (diamondDesign.atom x) (diamondDesign.atom z)
        ∧ 0 < pairGapMinor (diamondDesign.atom y) (diamondDesign.atom z)) :=
  two_pairGapMinor_pos_of_forall_ne_zero diamondDesign diamondDesign_allHeavy
    (fun firstEdge secondEdge _ => diamondDesign_pairGapMinor_ne_zero firstEdge secondEdge)
    hxy hxz hyz hdom

/-- **THE CENSUS, PACKAGED.**  The one primitive tie the tree owns is smooth at
every dominator, and it is a tie with no parallel pair. -/
theorem diamondDesign_isTie_primitive_and_smooth :
    IsTie diamondDesign ∧ ¬ HasParallelPair diamondDesign
      ∧ ¬ HasKOneDominator diamondDesign :=
  ⟨diamondDesign_isTie, not_hasParallelPair_diamondDesign,
    not_hasKOneDominator_diamondDesign⟩

end Gtz
