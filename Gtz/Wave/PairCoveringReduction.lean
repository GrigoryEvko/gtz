import Gtz.Wave.CircuitComplementSylvester
import Gtz.Wave.ComplementPairDeterminantLaw
import Gtz.Wave.PairMinorTarget

/-!
# The pair family is a covering question

Every pair inside a weak dominator has a nonnegative pair minor.  So the whole
pair family follows from a purely combinatorial statement about the dominator
hypergraph of a primitive tie: that every pair of labels lies in at least one
weak dominator.

This converts one of the two open families of the campaign into a covering
question, which mentions no minor, no determinant and no chart.

At the `K4` circuit incidence of the three-branch atlas twelve of the fifteen
pairs are covered by the seven dominators.  The three uncovered pairs are
exactly the pairs of circuit atoms, so at that branch the pair family reduces
from fifteen pairs to three.
-/

namespace Gtz

open Matrix Finset

/-- Every pair of labels lies inside a weak dominator. -/
def PairCoveredByDominators (D : WeightedDesign 6 3) : Prop :=
  ∀ first second : Fin 6, first ≠ second →
    ∃ third : Fin 6, third ≠ first ∧ third ≠ second
      ∧ Dominates D {first, second, third}

/-- **A COVERED PAIR IS ADMISSIBLE.** -/
theorem pairGapMinor_nonneg_of_covered (D : WeightedDesign 6 3)
    (hcover : PairCoveredByDominators D) {first second : Fin 6}
    (hne : first ≠ second) :
    0 ≤ pairGapMinor (D.atom first) (D.atom second) := by
  obtain ⟨third, hthirdFirst, hthirdSecond, hdom⟩ := hcover first second hne
  exact pairGapMinor_nonneg_of_dominates_triple D first second third hne
    (Ne.symm hthirdFirst) (Ne.symm hthirdSecond) hdom

/-- **THE PAIR FAMILY IS A COVERING QUESTION.**  If every primitive tie covers
all of its pairs by weak dominators, the pair family holds. -/
theorem pairMinorNonnegSixThree_of_covering
    (hcover : ∀ D : WeightedDesign 6 3, IsTie D → IsPrimitiveDesign D →
      PairCoveredByDominators D) :
    PairMinorNonnegSixThree := by
  intro D htie hprimitive first second hne
  exact pairGapMinor_nonneg_of_covered D (hcover D htie hprimitive) hne

/-! ## The covering count at a `K4` circuit incidence -/

/-- A weak dominator makes all three of its pairs admissible. -/
theorem three_pairGapMinor_nonneg (D : WeightedDesign 6 3) {first second third : Fin 6}
    (hfs : first ≠ second) (hft : first ≠ third) (hst : second ≠ third)
    (hdom : Dominates D {first, second, third}) :
    (0 ≤ pairGapMinor (D.atom first) (D.atom second))
      ∧ (0 ≤ pairGapMinor (D.atom first) (D.atom third))
      ∧ (0 ≤ pairGapMinor (D.atom second) (D.atom third)) := by
  have hswapMid : ({first, third, second} : Finset (Fin 6)) = {first, second, third} := by
    ext label
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hswapHead : ({second, third, first} : Finset (Fin 6)) = {first, second, third} := by
    ext label
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  refine ⟨?_, ?_, ?_⟩
  · exact pairGapMinor_nonneg_of_dominates_triple D first second third hfs hft hst hdom
  · exact pairGapMinor_nonneg_of_dominates_triple D first third second hft hfs
      (Ne.symm hst) (by rw [hswapMid]; exact hdom)
  · exact pairGapMinor_nonneg_of_dominates_triple D second third first hst
      (Ne.symm hfs) (Ne.symm hft) (by rw [hswapHead]; exact hdom)

/-- **TWELVE OF THE FIFTEEN PAIRS ARE COVERED AT A `K4` INCIDENCE.**  The seven
dominators cover every pair except the three pairs of circuit atoms, so the pair
family reduces there from fifteen pairs to three. -/
theorem twelve_pairGapMinor_nonneg_of_kFourIncidence (D : WeightedDesign 6 3)
    {baseA baseB baseC circuitAB circuitAC circuitBC : Fin 6}
    (hAB : baseA ≠ baseB) (hAC : baseA ≠ baseC) (hBC : baseB ≠ baseC)
    (hAx : baseA ≠ circuitAB) (hBx : baseB ≠ circuitAB) (hCx : baseC ≠ circuitAB)
    (hAy : baseA ≠ circuitAC) (hBy : baseB ≠ circuitAC) (hCy : baseC ≠ circuitAC)
    (hAz : baseA ≠ circuitBC) (hBz : baseB ≠ circuitBC) (hCz : baseC ≠ circuitBC)
    (hbase : Dominates D {baseA, baseB, baseC})
    (hfanACx : Dominates D {baseA, baseC, circuitAB})
    (hfanBCx : Dominates D {baseB, baseC, circuitAB})
    (hfanABy : Dominates D {baseA, baseB, circuitAC})
    (hfanABz : Dominates D {baseA, baseB, circuitBC})
    (hfanACz : Dominates D {baseA, baseC, circuitBC}) :
    (0 ≤ pairGapMinor (D.atom baseA) (D.atom baseB))
      ∧ (0 ≤ pairGapMinor (D.atom baseA) (D.atom baseC))
      ∧ (0 ≤ pairGapMinor (D.atom baseB) (D.atom baseC))
      ∧ (0 ≤ pairGapMinor (D.atom baseA) (D.atom circuitAB))
      ∧ (0 ≤ pairGapMinor (D.atom baseC) (D.atom circuitAB))
      ∧ (0 ≤ pairGapMinor (D.atom baseB) (D.atom circuitAB))
      ∧ (0 ≤ pairGapMinor (D.atom baseA) (D.atom circuitAC))
      ∧ (0 ≤ pairGapMinor (D.atom baseB) (D.atom circuitAC))
      ∧ (0 ≤ pairGapMinor (D.atom baseA) (D.atom circuitBC))
      ∧ (0 ≤ pairGapMinor (D.atom baseB) (D.atom circuitBC))
      ∧ (0 ≤ pairGapMinor (D.atom baseC) (D.atom circuitBC)) := by
  obtain ⟨hab, hac, hbc⟩ := three_pairGapMinor_nonneg D hAB hAC hBC hbase
  obtain ⟨-, hax, hcx⟩ := three_pairGapMinor_nonneg D hAC hAx hCx hfanACx
  obtain ⟨-, hbx, -⟩ := three_pairGapMinor_nonneg D hBC hBx hCx hfanBCx
  obtain ⟨-, hay, hby⟩ := three_pairGapMinor_nonneg D hAB hAy hBy hfanABy
  obtain ⟨-, haz, hbz⟩ := three_pairGapMinor_nonneg D hAB hAz hBz hfanABz
  obtain ⟨-, -, hcz⟩ := three_pairGapMinor_nonneg D hAC hAz hCz hfanACz
  exact ⟨hab, hac, hbc, hax, hcx, hbx, hay, hby, haz, hbz, hcz⟩

end Gtz
