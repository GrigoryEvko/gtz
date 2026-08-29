/-
# The three pair-row budgets of an enemy triple

The weighted pair-complement row is already landed as
`weighted_tripleGapDet_pairCompl`.  This module only gives it the consumer
needed by Target A: at a primitive strict-pair tie, the weighted depth of an
enemy is bounded by the nonnegative debt of each of its three pairs.
-/
import Gtz.Wave.PairComplementBudget
import Gtz.Wave.TieSignLaw
import Gtz.Wave.GapDetPositiveInadmissible
import Gtz.Wave.CorankStratumCollapse

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

variable {m : ℕ}

/-- The negative of the landed pair-row budget.  At a tie it is nonnegative. -/
noncomputable def pairGapDetDebt (D : WeightedDesign m 3) (a b : Fin m) : ℝ :=
  (leverageOf (D.atom a) - 1) * (1 - D.weight b)
    + (leverageOf (D.atom b) - 1) * (1 - D.weight a)
    - 2 * pairGapMinor (D.atom a) (D.atom b) * (D.weight a + D.weight b)

/-- **ONE ROW PRICES ONE ENEMY COMPLETION.**  If every completion through a
pair has nonpositive gap determinant, then the weighted negative depth of any
one completion is at most the pair-row debt. -/
theorem weight_mul_neg_tripleGapDet_le_pairGapDetDebt
    (D : WeightedDesign m 3) {a b e : Fin m}
    (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e)
    (hnonpos : ∀ c, c ≠ a → c ≠ b →
      tripleGapDet (D.atom a) (D.atom b) (D.atom c) ≤ 0) :
    D.weight e * (-tripleGapDet (D.atom a) (D.atom b) (D.atom e))
      ≤ pairGapDetDebt D a b := by
  classical
  have heMem : e ∈ ({a, b} : Finset (Fin m))ᶜ := by
    simp [Ne.symm hae, Ne.symm hbe]
  have hterm : D.weight e * (-tripleGapDet (D.atom a) (D.atom b) (D.atom e))
      ≤ ∑ c ∈ ({a, b} : Finset (Fin m))ᶜ,
          D.weight c * (-tripleGapDet (D.atom a) (D.atom b) (D.atom c)) := by
    refine Finset.single_le_sum
      (f := fun c => D.weight c *
        (-tripleGapDet (D.atom a) (D.atom b) (D.atom c)))
      (fun c hc => ?_) heMem
    have hmem := Finset.mem_compl.mp hc
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
    exact mul_nonneg (D.weight_pos c).le (neg_nonneg.mpr (hnonpos c hmem.1 hmem.2))
  have hrow := weighted_tripleGapDet_pairCompl D hab
  rw [pairGapDetDebt]
  calc
    D.weight e * (-tripleGapDet (D.atom a) (D.atom b) (D.atom e))
        ≤ ∑ c ∈ ({a, b} : Finset (Fin m))ᶜ,
            D.weight c * (-tripleGapDet (D.atom a) (D.atom b) (D.atom c)) := hterm
    _ = -∑ c ∈ ({a, b} : Finset (Fin m))ᶜ,
            D.weight c * tripleGapDet (D.atom a) (D.atom b) (D.atom c) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun c _ => by ring
    _ = _ := by linarith

/-- At a primitive strict-pair tie, the sign law supplies the nonpositive row
needed by the preceding theorem. -/
theorem enemy_weightedDepth_le_pairGapDetDebt_of_primitiveTie
    (D : WeightedDesign 6 3) (htie : IsTie D) (hprim : IsPrimitiveDesign D)
    (hstrict : ∀ x y : Fin 6, x ≠ y →
      0 < pairGapMinor (D.atom x) (D.atom y))
    {a b e : Fin 6} (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e) :
    D.weight e * (-tripleGapDet (D.atom a) (D.atom b) (D.atom e))
      ≤ pairGapDetDebt D a b := by
  have hheavy := allHeavy_of_isPrimitiveDesign_of_isTie_sixThree D hprim htie
  refine weight_mul_neg_tripleGapDet_le_pairGapDetDebt D hab hae hbe ?_
  intro c hca hcb
  exact tripleGapDet_nonpos_of_pairGapMinor_pos D htie.2 hab
    (Ne.symm hca) (Ne.symm hcb) (hstrict a b hab) (hheavy a) (hheavy b)

/-- **THE THREE ENEMY BUDGETS.**  Each pair of an independent enemy prices
the enemy's weighted determinant depth. -/
theorem enemy_three_pairGapDetDebts
    (D : WeightedDesign 6 3) (htie : IsTie D) (hprim : IsPrimitiveDesign D)
    (hstrict : ∀ x y : Fin 6, x ≠ y →
      0 < pairGapMinor (D.atom x) (D.atom y))
    {a b e : Fin 6} (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e) :
    D.weight e * (-tripleGapDet (D.atom a) (D.atom b) (D.atom e))
        ≤ pairGapDetDebt D a b
      ∧ D.weight b * (-tripleGapDet (D.atom a) (D.atom b) (D.atom e))
        ≤ pairGapDetDebt D a e
      ∧ D.weight a * (-tripleGapDet (D.atom a) (D.atom b) (D.atom e))
        ≤ pairGapDetDebt D b e := by
  constructor
  · exact enemy_weightedDepth_le_pairGapDetDebt_of_primitiveTie
      D htie hprim hstrict hab hae hbe
  constructor
  · have hrow := enemy_weightedDepth_le_pairGapDetDebt_of_primitiveTie
      D htie hprim hstrict hae hab (Ne.symm hbe)
    rwa [tripleGapDet_swap] at hrow
  · have hrow := enemy_weightedDepth_le_pairGapDetDebt_of_primitiveTie
      D htie hprim hstrict hbe (Ne.symm hab) (Ne.symm hae)
    rwa [tripleGapDet_rotate] at hrow

end Gtz
