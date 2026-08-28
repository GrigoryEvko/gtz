/-
# The second disjoint swap family: its exact adjugate/cross aggregate

`Gtz.CorankOneSignedWedge` prices the nine one-atom swaps around the
corank-one complementary dominator.  The other nine mixed triples are
one-atom swaps around the failing enemy triple, whose gap is not singular and
therefore needs a different ledger.

For an arbitrary base form `N`, the determinant exchange law gives

  `det(N + aaᵀ - rrᵀ)
    = det N + aᵀ adj(N) a - rᵀ adj(N) r
      - (a×r)ᵀ N (a×r)`.

Summing this over a card-three subset `T`, with co-weight `1-t_i` on the
removed labels and weight `t_c` on the added labels, Parseval collapses every
adjugate reading.  The exact result is

  `sum swaps = -tau_T tau_Tc det N + 2 outsideAdjReading - crossEnergy`.

Thus nonpositivity of the second mixed-refusal family gives one exact strict
adjugate/cross inequality when `det N < 0`.  It does not, by itself, reverse
the first family's cross-energy floor; a 90-decimal negative control is
recorded in the goal ledger.  The remaining disjoint proof must mix the
individual members of both families.
-/
import Gtz.Wave.CorankOneSignedWedge
import Gtz.Wave.CrossLedgerRigidity

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix Finset

variable {m : ℕ}

/-! ## The arbitrary-base exchange aggregate -/

/-- **A ONE-ATOM SWAP AT AN ARBITRARY BASE.**  The determinant is the base
determinant plus the added adjugate reading, minus the removed reading and the
cross energy. -/
theorem det_add_sub_atomMatrix_eq_det_add_adjugate_sub_cross
    (form : Matrix (Fin 3) (Fin 3) ℝ) (added removed : Fin 3 → ℝ) :
    (form + atomMatrix added - atomMatrix removed).det
      = form.det + added ⬝ᵥ (form.adjugate *ᵥ added)
        - removed ⬝ᵥ (form.adjugate *ᵥ removed)
        - crossProduct added removed
            ⬝ᵥ (form *ᵥ crossProduct added removed) := by
  have hexchange := det_add_atomMatrix_sub_atomMatrix_cross form added removed
  rw [det_add_atomMatrix_adjugate form added,
    det_add_atomMatrix_adjugate form removed] at hexchange
  linarith

/-- **THE ARBITRARY-BASE WEIGHTED SWAP AGGREGATE.**  This is the bilinear
bookkeeping behind both disjoint swap families, before Parseval specializes
the coefficient totals and adjugate readings. -/
theorem sum_mul_swapDet_eq_det_add_adjugate_sub_cross
    {index : Type*} [Fintype index] [DecidableEq index]
    (removedSet addedSet : Finset index) (vec : index → Fin 3 → ℝ)
    (removedCoef addedCoef : index → ℝ)
    (form : Matrix (Fin 3) (Fin 3) ℝ) :
    (∑ r ∈ removedSet, ∑ a ∈ addedSet, removedCoef r * addedCoef a
        * (form + atomMatrix (vec a) - atomMatrix (vec r)).det)
      = (∑ r ∈ removedSet, removedCoef r)
          * (∑ a ∈ addedSet, addedCoef a) * form.det
        + (∑ r ∈ removedSet, removedCoef r)
          * (∑ a ∈ addedSet,
              addedCoef a * (vec a ⬝ᵥ (form.adjugate *ᵥ vec a)))
        - (∑ a ∈ addedSet, addedCoef a)
          * (∑ r ∈ removedSet,
              removedCoef r * (vec r ⬝ᵥ (form.adjugate *ᵥ vec r)))
        - ∑ r ∈ removedSet, ∑ a ∈ addedSet, removedCoef r * addedCoef a
            * (crossProduct (vec a) (vec r)
              ⬝ᵥ (form *ᵥ crossProduct (vec a) (vec r))) := by
  have hstep : ∀ r ∈ removedSet, ∀ a ∈ addedSet,
      removedCoef r * addedCoef a
          * (form + atomMatrix (vec a) - atomMatrix (vec r)).det
        = removedCoef r * addedCoef a * form.det
          + removedCoef r * addedCoef a
              * (vec a ⬝ᵥ (form.adjugate *ᵥ vec a))
          - removedCoef r * addedCoef a
              * (vec r ⬝ᵥ (form.adjugate *ᵥ vec r))
          - removedCoef r * addedCoef a
              * (crossProduct (vec a) (vec r)
                ⬝ᵥ (form *ᵥ crossProduct (vec a) (vec r))) := by
    intro r _ a _
    rw [det_add_sub_atomMatrix_eq_det_add_adjugate_sub_cross]
    ring
  rw [Finset.sum_congr rfl fun r hr =>
    Finset.sum_congr rfl fun a ha => hstep r hr a ha]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hdetPart :
      (∑ r ∈ removedSet, ∑ a ∈ addedSet,
          removedCoef r * addedCoef a * form.det)
        = (∑ r ∈ removedSet, removedCoef r)
            * (∑ a ∈ addedSet, addedCoef a) * form.det := by
    have hfactor : (∑ a ∈ addedSet, addedCoef a * form.det)
        = (∑ a ∈ addedSet, addedCoef a) * form.det := by
      rw [Finset.sum_mul]
    calc
      _ = (∑ r ∈ removedSet, removedCoef r)
          * (∑ a ∈ addedSet, addedCoef a * form.det) := by
            rw [Finset.sum_mul_sum]
            refine Finset.sum_congr rfl fun r _ => ?_
            refine Finset.sum_congr rfl fun a _ => ?_
            ring
      _ = _ := by rw [hfactor]; ring
  have haddPart :
      (∑ r ∈ removedSet, ∑ a ∈ addedSet,
          removedCoef r * addedCoef a
            * (vec a ⬝ᵥ (form.adjugate *ᵥ vec a)))
        = (∑ r ∈ removedSet, removedCoef r)
            * (∑ a ∈ addedSet,
                addedCoef a * (vec a ⬝ᵥ (form.adjugate *ᵥ vec a))) := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  have hremovePart :
      (∑ r ∈ removedSet, ∑ a ∈ addedSet,
          removedCoef r * addedCoef a
            * (vec r ⬝ᵥ (form.adjugate *ᵥ vec r)))
        = (∑ a ∈ addedSet, addedCoef a)
            * (∑ r ∈ removedSet,
                removedCoef r * (vec r ⬝ᵥ (form.adjugate *ᵥ vec r))) := by
    calc
      _ = (∑ r ∈ removedSet,
            removedCoef r * (vec r ⬝ᵥ (form.adjugate *ᵥ vec r)))
          * (∑ a ∈ addedSet, addedCoef a) := by
            rw [Finset.sum_mul_sum]
            refine Finset.sum_congr rfl fun r _ => ?_
            refine Finset.sum_congr rfl fun a _ => ?_
            ring
      _ = _ := by ring
  rw [hdetPart, haddPart, hremovePart]

/-! ## Parseval collapse at a complementary card-three pair -/

/-- The unweighted adjugate readings of a card-three subset gap total three
base determinants plus the adjugate trace. -/
theorem sum_subset_adjugateReading_eq_three_mul_det_add_trace
    (D : WeightedDesign m 3) (T : Finset (Fin m)) :
    (∑ i ∈ T, D.atom i
        ⬝ᵥ ((subsetSum D T - 1).adjugate *ᵥ D.atom i))
      = 3 * (subsetSum D T - 1).det
        + Matrix.trace (subsetSum D T - 1).adjugate := by
  set form : Matrix (Fin 3) (Fin 3) ℝ := subsetSum D T - 1 with hform
  have hsum : subsetSum D T = form + 1 := by rw [hform]; abel
  rw [sum_readings_eq_trace D T form.adjugate, hsum,
    Matrix.mul_add, Matrix.adjugate_mul, Matrix.mul_one,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one]
  simp only [smul_eq_mul, Fintype.card_fin]
  norm_num
  ring

/-- The co-weighted adjugate readings on a card-three subset equal three base
determinants plus the weighted adjugate readings on its complement. -/
theorem sum_subset_one_sub_weight_mul_adjugateReading_eq
    (D : WeightedDesign m 3) (T : Finset (Fin m)) :
    (∑ i ∈ T, (1 - D.weight i)
        * (D.atom i ⬝ᵥ ((subsetSum D T - 1).adjugate *ᵥ D.atom i)))
      = 3 * (subsetSum D T - 1).det
        + ∑ c ∈ Tᶜ, D.weight c
            * (D.atom c ⬝ᵥ ((subsetSum D T - 1).adjugate *ᵥ D.atom c)) := by
  have hunweighted := sum_subset_adjugateReading_eq_three_mul_det_add_trace
    D T
  have hall := sum_weight_mul_reading_eq_trace_gen D (subsetSum D T - 1).adjugate
  have hsplit := Finset.sum_add_sum_compl T
    (fun label => D.weight label
      * (D.atom label ⬝ᵥ ((subsetSum D T - 1).adjugate *ᵥ D.atom label)))
  rw [hall] at hsplit
  have hterm : ∀ i : Fin m,
      (1 - D.weight i)
          * (D.atom i ⬝ᵥ ((subsetSum D T - 1).adjugate *ᵥ D.atom i))
        = (D.atom i ⬝ᵥ ((subsetSum D T - 1).adjugate *ᵥ D.atom i))
          - D.weight i
            * (D.atom i ⬝ᵥ ((subsetSum D T - 1).adjugate *ᵥ D.atom i)) := by
    intro i
    ring
  rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_sub_distrib,
    hunweighted]
  linarith

/-- **THE SECOND DISJOINT SWAP FAMILY, EXACTLY.**  Let `T` be a card-three
subset and use its own gap as base.  The co-weight/weight sum of all nine swaps
from `T` into its complement is

`-tau_T tau_Tc det(gap_T) + 2 outsideAdjReading - crossEnergy`.

No tie, domination, independence, or sign hypothesis is used. -/
theorem sum_secondFamily_swapGapDet_eq
    (D : WeightedDesign m 3) (T : Finset (Fin m)) (hcard : T.card = 3) :
    (∑ i ∈ T, ∑ c ∈ Tᶜ, (1 - D.weight i) * D.weight c
        * ((subsetSum D T - 1) + atomMatrix (D.atom c)
          - atomMatrix (D.atom i)).det)
      = -(∑ i ∈ T, D.weight i) * (∑ c ∈ Tᶜ, D.weight c)
          * (subsetSum D T - 1).det
        + 2 * (∑ c ∈ Tᶜ, D.weight c
            * (D.atom c ⬝ᵥ ((subsetSum D T - 1).adjugate *ᵥ D.atom c)))
        - ∑ i ∈ T, ∑ c ∈ Tᶜ, (1 - D.weight i) * D.weight c
            * (crossProduct (D.atom c) (D.atom i)
              ⬝ᵥ ((subsetSum D T - 1) *ᵥ
                crossProduct (D.atom c) (D.atom i))) := by
  have hmass : (∑ i ∈ T, D.weight i) + ∑ c ∈ Tᶜ, D.weight c = 1 := by
    have hsplit := Finset.sum_add_sum_compl T D.weight
    rw [D.weight_sum_one] at hsplit
    exact hsplit
  have hcoMass : (∑ i ∈ T, (1 - D.weight i))
      = 3 - ∑ i ∈ T, D.weight i := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, hcard]
    simp only [nsmul_eq_mul]
    norm_num
  have hread := sum_subset_one_sub_weight_mul_adjugateReading_eq D T
  have hgeneral := sum_mul_swapDet_eq_det_add_adjugate_sub_cross
    T Tᶜ D.atom (fun i => 1 - D.weight i) D.weight (subsetSum D T - 1)
  rw [hcoMass, hread] at hgeneral
  calc
    _ = (3 - ∑ i ∈ T, D.weight i) * (∑ c ∈ Tᶜ, D.weight c)
          * (subsetSum D T - 1).det
        + (3 - ∑ i ∈ T, D.weight i)
          * (∑ c ∈ Tᶜ, D.weight c
              * (D.atom c ⬝ᵥ ((subsetSum D T - 1).adjugate *ᵥ D.atom c)))
        - (∑ c ∈ Tᶜ, D.weight c)
          * (3 * (subsetSum D T - 1).det
            + ∑ c ∈ Tᶜ, D.weight c
              * (D.atom c ⬝ᵥ ((subsetSum D T - 1).adjugate *ᵥ D.atom c)))
        - ∑ i ∈ T, ∑ c ∈ Tᶜ, (1 - D.weight i) * D.weight c
            * (crossProduct (D.atom c) (D.atom i)
              ⬝ᵥ ((subsetSum D T - 1) *ᵥ
                crossProduct (D.atom c) (D.atom i))) := hgeneral
    _ = _ := by
      linear_combination
        -(∑ c ∈ Tᶜ, D.weight c
          * (D.atom c ⬝ᵥ ((subsetSum D T - 1).adjugate *ᵥ D.atom c))) * hmass

/-- **NONPOSITIVE SECOND-FAMILY SWAPS GIVE THE ADJUGATE/CROSS CEILING.** -/
theorem two_mul_compl_adjugateReading_le_cross_add_mass_mul_det
    (D : WeightedDesign m 3) (T : Finset (Fin m)) (hcard : T.card = 3)
    (hrefusal : ∀ i ∈ T, ∀ c ∈ Tᶜ,
      ((subsetSum D T - 1) + atomMatrix (D.atom c)
        - atomMatrix (D.atom i)).det ≤ 0) :
    2 * (∑ c ∈ Tᶜ, D.weight c
        * (D.atom c ⬝ᵥ ((subsetSum D T - 1).adjugate *ᵥ D.atom c)))
      ≤ ∑ i ∈ T, ∑ c ∈ Tᶜ, (1 - D.weight i) * D.weight c
          * (crossProduct (D.atom c) (D.atom i)
            ⬝ᵥ ((subsetSum D T - 1) *ᵥ
              crossProduct (D.atom c) (D.atom i)))
        + (∑ i ∈ T, D.weight i) * (∑ c ∈ Tᶜ, D.weight c)
            * (subsetSum D T - 1).det := by
  have hsize : 2 ≤ m := by
    have hle := Finset.card_le_univ T
    rw [hcard] at hle
    have hthree : 3 ≤ m := by simpa using hle
    omega
  have hsumNonpos :
      (∑ i ∈ T, ∑ c ∈ Tᶜ, (1 - D.weight i) * D.weight c
        * ((subsetSum D T - 1) + atomMatrix (D.atom c)
          - atomMatrix (D.atom i)).det) ≤ 0 := by
    refine Finset.sum_nonpos fun i hi => Finset.sum_nonpos fun c hc => ?_
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (by linarith [design_weight_lt_one D hsize i])
        (D.weight_pos c).le)
      (hrefusal i hi c hc)
  have hidentity := sum_secondFamily_swapGapDet_eq D T hcard
  linarith

/-- **STRICT ENEMY FAILURE MAKES THE SECOND-FAMILY CEILING STRICT.**  This is
the exact aggregate consequence of the second nine refusals in the disjoint
coexistence hypotheses. -/
theorem two_mul_compl_adjugateReading_lt_cross_of_swapDet_nonpos_of_gapDet_neg
    (D : WeightedDesign m 3) (T : Finset (Fin m)) (hcard : T.card = 3)
    (hcompl : Tᶜ.Nonempty)
    (hrefusal : ∀ i ∈ T, ∀ c ∈ Tᶜ,
      ((subsetSum D T - 1) + atomMatrix (D.atom c)
        - atomMatrix (D.atom i)).det ≤ 0)
    (henemy : (subsetSum D T - 1).det < 0) :
    2 * (∑ c ∈ Tᶜ, D.weight c
        * (D.atom c ⬝ᵥ ((subsetSum D T - 1).adjugate *ᵥ D.atom c)))
      < ∑ i ∈ T, ∑ c ∈ Tᶜ, (1 - D.weight i) * D.weight c
          * (crossProduct (D.atom c) (D.atom i)
            ⬝ᵥ ((subsetSum D T - 1) *ᵥ
              crossProduct (D.atom c) (D.atom i))) := by
  have hce : 0 < ∑ c ∈ Tᶜ, D.weight c := by
    exact Finset.sum_pos' (fun c _ => (D.weight_pos c).le)
      ⟨hcompl.choose, hcompl.choose_spec, D.weight_pos hcompl.choose⟩
  have hte : 0 < ∑ i ∈ T, D.weight i :=
    Finset.sum_pos' (fun i _ => (D.weight_pos i).le)
      ⟨T.orderEmbOfFin hcard 0, T.orderEmbOfFin_mem hcard 0,
        D.weight_pos (T.orderEmbOfFin hcard 0)⟩
  have hweak := two_mul_compl_adjugateReading_le_cross_add_mass_mul_det
    D T hcard hrefusal
  have hneg : (∑ i ∈ T, D.weight i) * (∑ c ∈ Tᶜ, D.weight c)
      * (subsetSum D T - 1).det < 0 :=
    mul_neg_of_pos_of_neg (mul_pos hte hce) henemy
  linarith

/-- **THE SECOND MIXED-REFUSAL STRICT CEILING AT A PRIMITIVE TIE.**  Under the
disjoint coexistence hypotheses, the tie sign law supplies all nine
nonpositive swaps and the independent enemy supplies the negative base
determinant. -/
theorem two_mul_compl_adjugateReading_lt_cross_of_isTie_of_gapDet_neg
    (D : WeightedDesign 6 3) (htie : IsTie D) (hprimitive : IsPrimitiveDesign D)
    (hstrict : ∀ a b : Fin 6, a ≠ b → 0 < pairGapMinor (D.atom a) (D.atom b))
    (T : Finset (Fin 6)) (hcard : T.card = 3)
    (henemy : (subsetSum D T - 1).det < 0) :
    2 * (∑ c ∈ Tᶜ, D.weight c
        * (D.atom c ⬝ᵥ ((subsetSum D T - 1).adjugate *ᵥ D.atom c)))
      < ∑ i ∈ T, ∑ c ∈ Tᶜ, (1 - D.weight i) * D.weight c
          * (crossProduct (D.atom c) (D.atom i)
            ⬝ᵥ ((subsetSum D T - 1) *ᵥ
              crossProduct (D.atom c) (D.atom i))) := by
  have hheavy := allHeavy_of_isPrimitiveDesign_of_isTie_sixThree
    D hprimitive htie
  have hall :=
    (isTie_iff_forall_gapDet_nonpos_and_exists_gapDet_zero D hheavy hstrict).mp htie |>.1
  have hcomplCard : Tᶜ.card = 3 := by
    rw [Finset.card_compl, hcard, Fintype.card_fin]
  have hcompl : Tᶜ.Nonempty := Finset.card_pos.mp (by rw [hcomplCard]; norm_num)
  apply two_mul_compl_adjugateReading_lt_cross_of_swapDet_nonpos_of_gapDet_neg
    D T hcard hcompl _ henemy
  intro i hi c hc
  have hcNot : c ∉ T := Finset.mem_compl.mp hc
  have hcErase : c ∉ T.erase i := fun hmem => hcNot (Finset.mem_of_mem_erase hmem)
  have hcardSwap : (insert c (T.erase i)).card = 3 := by
    rw [Finset.card_insert_of_notMem hcErase, Finset.card_erase_of_mem hi, hcard]
  have hdet := hall (insert c (T.erase i)) hcardSwap
  rw [fourSet_removal_gap D T hcNot hi] at hdet
  exact hdet

end Gtz
