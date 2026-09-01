/-
# Recentered determinant slopes of the four total triples

Every triple of a `(4,3)` tie dominates weakly.  Its projection block has a
positive second invariant because every pair minor of a four-three tie is
strictly positive.  Dividing this positive chart cofactor by the positive
selected weight product gives the physical determinant scale.

For a path recentered by exact same-weight four-three ties, the physical gap
determinant slope of the total triple is exactly this positive scale times the
explicit chart tangent slope of its four-three null row.
-/
import Gtz.Wave.FourThreeNestedTraceKill
import Gtz.Wave.FiveThreeActiveCofactor

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3200000

namespace Gtz

open Matrix Finset Filter Topology

/-- The total triple omitting one label. -/
def fourThreeTotalTriple (excluded : Fin 4) : Finset (Fin 4) :=
  Finset.univ.erase excluded

theorem fourThreeTotalTriple_card (excluded : Fin 4) :
    (fourThreeTotalTriple excluded).card = 3 := by
  rw [fourThreeTotalTriple, Finset.card_erase_of_mem (Finset.mem_univ excluded),
    Finset.card_univ, Fintype.card_fin]

/-- Positive conversion factor from zero-weight chart slope to physical gap
determinant slope on one total triple. -/
noncomputable def fourThreeDeterminantScale
    (design : WeightedDesign 4 3) (excluded : Fin 4) : ℝ :=
  secondInvariantOfThree
      (projectionBlockGap design (fourThreeTotalTriple excluded)
        (fourThreeTotalTriple_card excluded))
    / (∏ label ∈ fourThreeTotalTriple excluded, design.weight label)

/-- Every total triple of a four-three tie has a strictly positive physical
determinant scale. -/
theorem fourThreeDeterminantScale_pos
    (design : WeightedDesign 4 3) (htie : IsTie design) (excluded : Fin 4) :
    0 < fourThreeDeterminantScale design excluded := by
  let selected := fourThreeTotalTriple excluded
  let hcard := fourThreeTotalTriple_card excluded
  have hdom : Dominates design selected :=
    (tieAtFourThree_isTotal design htie hcard).1
  have hlabels : selected.orderEmbOfFin hcard 0
      ≠ selected.orderEmbOfFin hcard 1 :=
    (selected.orderEmbOfFin hcard).injective.ne (by decide)
  have hsecond : 0 < secondInvariantOfThree
      (projectionBlockGap design selected hcard) :=
    secondInvariant_projectionBlockGap_pos_of_dominates_of_pair
      design selected hcard hdom
        (pairGapMinor_pos_of_isTie_fourThree design htie hlabels)
  have hweights : 0 < ∏ label ∈ selected, design.weight label :=
    Finset.prod_pos fun label _ => design.weight_pos label
  exact div_pos hsecond hweights

/-- **THE RECENTERED FOUR-THREE TOTAL-GAP SLOPE.**  If `second` is an exact
same-weight singular baseline, the first path's physical determinant divided
by the common scale tends to the positive block scale times the chart tangent
slope. -/
theorem tendsto_fourThree_recenteredTotalGapDet_div_scale
    (base : WeightedDesign 4 3) (hbaseTie : IsTie base)
    (coVector : Fin 4 → ℝ)
    (hcoUnit : ∑ index, coVector index*coVector index = 1)
    (hcoEntry : ∀ left right,
      complementProjection base left right = coVector left*coVector right)
    (excluded : Fin 4)
    (first second : ℕ → WeightedDesign 4 3)
    (hfirstProjection : Tendsto (fun n => projectionOfDesign (first n))
      atTop (nhds (projectionOfDesign base)))
    (hsecondProjection : Tendsto (fun n => projectionOfDesign (second n))
      atTop (nhds (projectionOfDesign base)))
    (hsecondWeight : Tendsto (fun n => (second n).weight)
      atTop (nhds base.weight))
    (hsameWeight : ∀ n, (first n).weight = (second n).weight)
    {scale : ℕ → ℝ} (hscalePos : ∀ n, 0 < scale n)
    (hscale : Tendsto scale atTop (nhds 0))
    {direction : Matrix (Fin 4) (Fin 4) ℝ}
    (hsecant : Tendsto
      (fun n => projectorPairSecant
        (projectionOfDesign (first n)) (projectionOfDesign (second n))
        (scale n)) atTop (nhds direction))
    (hsecondGap : ∀ n,
      (subsetSum (second n) (fourThreeTotalTriple excluded)-1).det = 0) :
    Tendsto (fun n =>
        (subsetSum (first n) (fourThreeTotalTriple excluded)-1).det / scale n)
      atTop (nhds
        (fourThreeDeterminantScale base excluded
          * chartTangentSlope (fourThreeUnitNullRow coVector excluded)
              direction 0)) := by
  let selected := fourThreeTotalTriple excluded
  let hcard := fourThreeTotalTriple_card excluded
  have htight := fourThreeUnitNullRow_isChartTight
    base hbaseTie coVector hcoUnit hcoEntry excluded
  have hdiff := tendsto_gapDet_sub_gapDet_div_scale_of_recentered
    base first second selected hcard
      (fourThreeUnitNullRow coVector excluded) htight
      hfirstProjection hsecondProjection hsecondWeight hsameWeight
      hscalePos hscale hsecant
  have hfirstOnly : Tendsto (fun n =>
      (subsetSum (first n) selected-1).det / scale n)
      atTop (nhds
        ((secondInvariantOfThree (projectionBlockGap base selected hcard)
            * chartTangentSlope (fourThreeUnitNullRow coVector excluded)
                direction 0)
          / (∏ label ∈ selected, base.weight label))) := by
    exact hdiff.congr' (Filter.Eventually.of_forall fun n => by
      rw [hsecondGap n, sub_zero])
  convert hfirstOnly using 1 <;>
    simp only [selected, hcard, fourThreeDeterminantScale] <;> ring

end Gtz
