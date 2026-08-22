/-
Copyright (c) 2026 Grigory Evko. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Gtz.Wave.CoTripleAggregate

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000

/-!
# Complementation is a bijection on the twenty triples

`Gtz.det_totalGap_mul_coTripleMinor` reads a co-triple minor as the gap
determinant of the COMPLEMENTARY triple, and `Gtz.sum_det_gap_triple_totalGap`
totals the gap determinants over the triples themselves.  The two indexings
differ by complementation, and at size six complementation carries triples to
triples.

This module records that reindex, so an aggregate stated over complements reads
as the landed total with no further work.  Every co-triple minor of a design is
then a summand of one exact total, up to the common positive factor of the total
gap determinant.
-/

namespace Gtz

open Matrix Finset

/-- The complement of a triple of six labels is a triple. -/
theorem compl_mem_powersetCard_three_six {selected : Finset (Fin 6)}
    (hmem : selected ∈ (Finset.univ : Finset (Fin 6)).powersetCard 3) :
    (selectedᶜ : Finset (Fin 6)) ∈ (Finset.univ : Finset (Fin 6)).powersetCard 3 := by
  rw [Finset.mem_powersetCard_univ] at hmem ⊢
  rw [Finset.card_compl, hmem]
  norm_num

/-- **COMPLEMENTATION REINDEXES THE TWENTY TRIPLES.**  A total over the
complements of the triples equals the total over the triples. -/
theorem sum_compl_powersetCard_three_six (value : Finset (Fin 6) → ℝ) :
    ∑ selected ∈ (Finset.univ : Finset (Fin 6)).powersetCard 3, value (selectedᶜ)
      = ∑ selected ∈ (Finset.univ : Finset (Fin 6)).powersetCard 3, value selected := by
  refine Finset.sum_nbij' (fun selected => selectedᶜ) (fun selected => selectedᶜ)
    (fun a ha => compl_mem_powersetCard_three_six ha)
    (fun a ha => compl_mem_powersetCard_three_six ha)
    (fun a _ => compl_compl a) (fun a _ => compl_compl a) ?_
  intro a _
  rfl

/-- **THE AGGREGATE OVER COMPLEMENTS.**  The gap determinants of the complementary
triples total the same exact invariant as the gap determinants themselves.

Each summand is the total gap determinant times the co-triple minor of the
complementary triple, by `Gtz.det_totalGap_mul_coTripleMinor`. -/
theorem sum_det_gap_compl_triple_totalGap (D : WeightedDesign 6 3) :
    ∑ selected ∈ (Finset.univ : Finset (Fin 6)).powersetCard 3,
        (subsetSum D (selectedᶜ) - 1).det
      = (totalGap D).det - 3 * secondMinorSum (totalGap D)
        + 3 * Matrix.trace (totalGap D) - 1 := by
  rw [sum_compl_powersetCard_three_six (fun selected => (subsetSum D selected - 1).det)]
  exact sum_det_gap_triple_totalGap D

end Gtz
