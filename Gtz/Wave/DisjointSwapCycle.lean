/-
# Complementary mixed swaps as a bipartite potential/circulation system

Let `M` and `N` be the gaps of complementary triples.  On one inside/outside
edge `(c,i)`, the two complementary mixed gaps are

  `M + g_i g_iᵀ - g_c g_cᵀ`,
  `N + g_c g_cᵀ - g_i g_iᵀ`.

Adding their determinants cancels the two rank-one exchanges into one vertex
potential difference:

  `det M + det N + phi_i - phi_c - crossCost(c,i)`,

where `phi_v = g_vᵀ (adj M - adj N) g_v` and

  `crossCost(c,i) = (g_i × g_c)ᵀ (M+N) (g_i × g_c)`.

For a complementary subset pair of a design, `M+N` is the common background
`S_univ - 2I`.  At a primitive `(6,3)` tie this background is positive
definite, so every strict-minor edge has strictly positive cost.

On every alternating four-cycle of the `3 x 3` inside/outside grid, the base
determinants and all four vertex potentials cancel.  Moving a multiplier around
the cycle changes only the four cross costs.  This is the exact endpoint rule
behind the varying sparse supports seen in the joint epigraph search.

There is no fixed Monge orientation: the 90-decimal negative control in the
goal ledger has four-cycle values of both signs.  The theorem therefore keeps
the exact signed circulation and makes no false global sign claim.
-/
import Gtz.Wave.DisjointSwapAggregate
import Gtz.Wave.TotalGapSpectralFloor
import Gtz.Wave.FourSetPsdLayer

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix Finset

variable {m : ℕ}

/-- Swapping the two arguments of a cross product does not change its quadratic
reading against any matrix. -/
theorem crossProduct_swap_quadForm (form : Matrix (Fin 3) (Fin 3) ℝ)
    (left right : Fin 3 → ℝ) :
    crossProduct right left ⬝ᵥ (form *ᵥ crossProduct right left)
      = crossProduct left right ⬝ᵥ (form *ᵥ crossProduct left right) := by
  rw [← cross_anticomm left right, Matrix.mulVec_neg, neg_dotProduct,
    dotProduct_neg]
  ring

/-- The sum of the two complementary directed swap determinants on one edge. -/
noncomputable def pairedSwapDetSum
    (firstForm secondForm : Matrix (Fin 3) (Fin 3) ℝ)
    (added removed : Fin 3 → ℝ) : ℝ :=
  (firstForm + atomMatrix added - atomMatrix removed).det
    + (secondForm + atomMatrix removed - atomMatrix added).det

/-- The cross cost of one inside/outside edge against the common background. -/
noncomputable def pairedSwapCrossCost
    (background : Matrix (Fin 3) (Fin 3) ℝ)
    (added removed : Fin 3 → ℝ) : ℝ :=
  crossProduct added removed ⬝ᵥ (background *ᵥ crossProduct added removed)

/-- **THE PAIRED-EDGE POTENTIAL LAW.**  The two complementary swap
determinants equal the two base determinants, one adjugate-potential
difference, and one negative cross cost. -/
theorem pairedSwapDetSum_eq_potential_sub_cross
    (firstForm secondForm : Matrix (Fin 3) (Fin 3) ℝ)
    (added removed : Fin 3 → ℝ) :
    pairedSwapDetSum firstForm secondForm added removed
      = firstForm.det + secondForm.det
        + added ⬝ᵥ ((firstForm.adjugate - secondForm.adjugate) *ᵥ added)
        - removed ⬝ᵥ ((firstForm.adjugate - secondForm.adjugate) *ᵥ removed)
        - pairedSwapCrossCost (firstForm + secondForm) added removed := by
  rw [pairedSwapDetSum,
    det_add_sub_atomMatrix_eq_det_add_adjugate_sub_cross firstForm added removed,
    det_add_sub_atomMatrix_eq_det_add_adjugate_sub_cross secondForm removed added,
    crossProduct_swap_quadForm secondForm added removed]
  simp only [Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_sub, dotProduct_add,
    pairedSwapCrossCost]
  ring

/-- **THE FOUR-CYCLE CIRCULATION LAW.**  Around an alternating rectangle, all
base and vertex terms cancel.  Only the signed four-edge cross cost remains. -/
theorem pairedSwapDetSum_fourCycle
    (firstForm secondForm : Matrix (Fin 3) (Fin 3) ℝ)
    (addedFirst addedSecond removedFirst removedSecond : Fin 3 → ℝ) :
    pairedSwapDetSum firstForm secondForm addedFirst removedFirst
        + pairedSwapDetSum firstForm secondForm addedSecond removedSecond
        - pairedSwapDetSum firstForm secondForm addedSecond removedFirst
        - pairedSwapDetSum firstForm secondForm addedFirst removedSecond
      = -pairedSwapCrossCost (firstForm + secondForm) addedFirst removedFirst
        - pairedSwapCrossCost (firstForm + secondForm) addedSecond removedSecond
        + pairedSwapCrossCost (firstForm + secondForm) addedSecond removedFirst
        + pairedSwapCrossCost (firstForm + secondForm) addedFirst removedSecond := by
  rw [pairedSwapDetSum_eq_potential_sub_cross,
    pairedSwapDetSum_eq_potential_sub_cross,
    pairedSwapDetSum_eq_potential_sub_cross,
    pairedSwapDetSum_eq_potential_sub_cross]
  ring

/-! ## The complementary design specialization -/

/-- The two complementary subset gaps sum to the common positive-background
candidate `S_univ - 2I`. -/
theorem subsetGap_add_complGap_eq_background (D : WeightedDesign m 3)
    (C : Finset (Fin m)) :
    (subsetSum D C - 1) + (subsetSum D Cᶜ - 1)
      = subsetSum D Finset.univ - 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  have hsplit := subsetSum_add_compl D C
  rw [two_smul]
  rw [← hsplit]
  abel

/-- The paired mixed determinant on one design edge, with the complement
background and the two gap adjugates exposed. -/
theorem pairedSwapDetSum_subsetGap_eq
    (D : WeightedDesign m 3) (C : Finset (Fin m))
    (added removed : Fin 3 → ℝ) :
    pairedSwapDetSum (subsetSum D C - 1) (subsetSum D Cᶜ - 1) added removed
      = (subsetSum D C - 1).det + (subsetSum D Cᶜ - 1).det
        + added ⬝ᵥ (((subsetSum D C - 1).adjugate
            - (subsetSum D Cᶜ - 1).adjugate) *ᵥ added)
        - removed ⬝ᵥ (((subsetSum D C - 1).adjugate
            - (subsetSum D Cᶜ - 1).adjugate) *ᵥ removed)
        - pairedSwapCrossCost
            (subsetSum D Finset.univ - 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ))
            added removed := by
  rw [pairedSwapDetSum_eq_potential_sub_cross,
    subsetGap_add_complGap_eq_background]

/-- The four-cycle law on the actual disjoint swap grid. -/
theorem pairedSwapDetSum_subsetGap_fourCycle
    (D : WeightedDesign m 3) (C : Finset (Fin m))
    (addedFirst addedSecond removedFirst removedSecond : Fin 3 → ℝ) :
    pairedSwapDetSum (subsetSum D C - 1) (subsetSum D Cᶜ - 1)
          addedFirst removedFirst
        + pairedSwapDetSum (subsetSum D C - 1) (subsetSum D Cᶜ - 1)
          addedSecond removedSecond
        - pairedSwapDetSum (subsetSum D C - 1) (subsetSum D Cᶜ - 1)
          addedSecond removedFirst
        - pairedSwapDetSum (subsetSum D C - 1) (subsetSum D Cᶜ - 1)
          addedFirst removedSecond
      = -pairedSwapCrossCost
            (subsetSum D Finset.univ - 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ))
            addedFirst removedFirst
        - pairedSwapCrossCost
            (subsetSum D Finset.univ - 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ))
            addedSecond removedSecond
        + pairedSwapCrossCost
            (subsetSum D Finset.univ - 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ))
            addedSecond removedFirst
        + pairedSwapCrossCost
            (subsetSum D Finset.univ - 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ))
            addedFirst removedSecond := by
  rw [pairedSwapDetSum_fourCycle, subsetGap_add_complGap_eq_background]

/-- **EVERY COMPLEMENTARY MIXED EDGE HAS NONPOSITIVE PAIRED DETERMINANT AT A
STRICT-MINOR PRIMITIVE TIE.**  Both directed swaps are card-three gaps, so the
tie sign law applies to each separately. -/
theorem pairedSwapDetSum_nonpos_of_isTie
    (D : WeightedDesign 6 3) (htie : IsTie D) (hprimitive : IsPrimitiveDesign D)
    (hstrict : ∀ a b : Fin 6, a ≠ b → 0 < pairGapMinor (D.atom a) (D.atom b))
    (C : Finset (Fin 6)) (hcard : C.card = 3)
    {inside outside : Fin 6} (hinside : inside ∈ C) (houtside : outside ∈ Cᶜ) :
    pairedSwapDetSum (subsetSum D C - 1) (subsetSum D Cᶜ - 1)
      (D.atom outside) (D.atom inside) ≤ 0 := by
  have hheavy := allHeavy_of_isPrimitiveDesign_of_isTie_sixThree
    D hprimitive htie
  have hall :=
    (isTie_iff_forall_gapDet_nonpos_and_exists_gapDet_zero D hheavy hstrict).mp htie |>.1
  have houtNot : outside ∉ C := Finset.mem_compl.mp houtside
  have houtErase : outside ∉ C.erase inside :=
    fun hmem => houtNot (Finset.mem_of_mem_erase hmem)
  have hfirstCard : (insert outside (C.erase inside)).card = 3 := by
    rw [Finset.card_insert_of_notMem houtErase,
      Finset.card_erase_of_mem hinside, hcard]
  have hfirst := hall (insert outside (C.erase inside)) hfirstCard
  rw [fourSet_removal_gap D C houtNot hinside] at hfirst
  have hinNot : inside ∉ Cᶜ := by simpa using hinside
  have hinErase : inside ∉ Cᶜ.erase outside :=
    fun hmem => hinNot (Finset.mem_of_mem_erase hmem)
  have hcomplCard : Cᶜ.card = 3 := by
    rw [Finset.card_compl, hcard, Fintype.card_fin]
  have hsecondCard : (insert inside (Cᶜ.erase outside)).card = 3 := by
    rw [Finset.card_insert_of_notMem hinErase,
      Finset.card_erase_of_mem houtside, hcomplCard]
  have hsecond := hall (insert inside (Cᶜ.erase outside)) hsecondCard
  rw [fourSet_removal_gap D Cᶜ hinNot houtside] at hsecond
  rw [pairedSwapDetSum]
  linarith

/-- **THE EDGE POTENTIAL IS CAPPED BY THE POSITIVE BACKGROUND COST.**  This is
the paired determinant sign read through the exact potential law. -/
theorem pairedSwap_potential_le_cross_of_isTie
    (D : WeightedDesign 6 3) (htie : IsTie D) (hprimitive : IsPrimitiveDesign D)
    (hstrict : ∀ a b : Fin 6, a ≠ b → 0 < pairGapMinor (D.atom a) (D.atom b))
    (C : Finset (Fin 6)) (hcard : C.card = 3)
    {inside outside : Fin 6} (hinside : inside ∈ C) (houtside : outside ∈ Cᶜ) :
    (subsetSum D C - 1).det + (subsetSum D Cᶜ - 1).det
        + D.atom outside ⬝ᵥ (((subsetSum D C - 1).adjugate
            - (subsetSum D Cᶜ - 1).adjugate) *ᵥ D.atom outside)
        - D.atom inside ⬝ᵥ (((subsetSum D C - 1).adjugate
            - (subsetSum D Cᶜ - 1).adjugate) *ᵥ D.atom inside)
      ≤ pairedSwapCrossCost
          (subsetSum D Finset.univ - 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ))
          (D.atom outside) (D.atom inside) := by
  have hpair := pairedSwapDetSum_nonpos_of_isTie
    D htie hprimitive hstrict C hcard hinside houtside
  rw [pairedSwapDetSum_subsetGap_eq] at hpair
  linarith

/-- **EVERY STRICT-MINOR EDGE HAS POSITIVE BACKGROUND COST AT A PRIMITIVE
TIE.**  The common background is positive definite and a strict pair minor
makes the cross product nonzero. -/
theorem pairedSwapCrossCost_pos_of_isPrimitiveDesign_of_isTie
    (D : WeightedDesign 6 3) (hprimitive : IsPrimitiveDesign D) (htie : IsTie D)
    {inside outside : Fin 6}
    (hminor : 0 < pairGapMinor (D.atom inside) (D.atom outside)) :
    0 < pairedSwapCrossCost
      (subsetSum D Finset.univ - 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ))
      (D.atom outside) (D.atom inside) := by
  have hheavy := allHeavy_of_isPrimitiveDesign_of_isTie_sixThree
    D hprimitive htie
  have hcross : crossProduct (D.atom outside) (D.atom inside) ≠ 0 :=
    crossProduct_ne_zero_of_pairGapMinor_pos
      (D.atom outside) (D.atom inside) (hheavy outside) (hheavy inside)
      (by rw [pairGapMinor_comm]; exact hminor)
  have hpd := posDef_subsetSum_univ_sub_two_of_isPrimitiveDesign_of_isTie
    D hprimitive htie
  exact (Matrix.posDef_iff_dotProduct_mulVec.mp hpd).2 hcross

end Gtz
