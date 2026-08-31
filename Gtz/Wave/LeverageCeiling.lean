/-
# The leverage ceiling of the pair family

The pair family caps EVERY leverage of a primitive `(6,3)` tie by the leverage
total less five.  This is the first ceiling of the campaign: the earlier work
carries floors only.

## The row

Fix an atom `a`.  The fifteen pair minors have a row through `a`, and that row
is exact at every `(6,3)` design (`Gtz.sum_erase_pairGapMinor_row_sixThree`):

  `sum_{b != a} m_ab = (l_a - 1) (L - 5 - l_a) + l_a^2 - R_a`

with `L` the leverage total and `R_a` the row of squared pairings of the atom
`a` against the whole design.  The row `R_a` carries its own diagonal term
`l_a^2`, so it is at least `l_a^2` (`Gtz.sq_leverage_le_pairingRow`).

## The ceiling

At a primitive tie the pair family makes the whole row nonnegative.  The row
identity then reads `0 <= (l_a - 1) (L - 5 - l_a)`, and the all-heavy law makes
the first factor positive.  The second factor is nonnegative:

  `l_a <= L - 5`   (`Gtz.leverage_le_leverageTotal_sub_five_of_pairMinorNonneg`).

## The sharp form

Parseval reads the weighted row exactly: `sum_b t_b c_ab^2 = l_a`
(`Gtz.sum_weight_mul_sq_pairing_right`).  Every weight is at most one, so the
unweighted off-diagonal row is at least the weighted one, which gives the sharp
ceiling `Gtz.leverage_mul_one_sub_share_le_of_pairMinorNonneg`:

  `l_a (1 - t_a l_a) <= (l_a - 1) (L - 5 - l_a)`.

The landed share cap `Gtz.weight_mul_leverage_le_one` makes the left side
nonnegative, so the sharp form contains the plain ceiling.
-/
import Gtz.Wave.LeverageSpectralFloor
import Gtz.Ties.AllTied
import Gtz.Reduction.FrameDropDescent

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

/-! ## 1. The pairing row of one atom -/

/-- The row of squared pairings of one atom against the whole design.  The
diagonal term of this row is the square of the leverage of that atom. -/
noncomputable def pairingRow {m : ℕ} (D : WeightedDesign m 3) (a : Fin m) : ℝ :=
  ∑ b, (D.atom a ⬝ᵥ D.atom b) ^ 2

/-- **THE DIAGONAL IS IN THE ROW.**  The squared leverage is one term of the
pairing row, and every other term is a square. -/
theorem sq_leverage_le_pairingRow {m : ℕ} (D : WeightedDesign m 3) (a : Fin m) :
    leverageOf (D.atom a) ^ 2 ≤ pairingRow D a := by
  classical
  have hterm : (D.atom a ⬝ᵥ D.atom a) ^ 2 = leverageOf (D.atom a) ^ 2 := by
    rw [dotProduct_self_eq_leverage]
  rw [← hterm]
  exact Finset.single_le_sum (f := fun b => (D.atom a ⬝ᵥ D.atom b) ^ 2)
    (fun b _ => sq_nonneg _) (Finset.mem_univ a)

/-- **THE OFF-DIAGONAL ROW IS THE ROW LESS ITS DIAGONAL.** -/
theorem sum_erase_sq_pairing_eq {m : ℕ} (D : WeightedDesign m 3) (a : Fin m) :
    ∑ b ∈ Finset.univ.erase a, (D.atom a ⬝ᵥ D.atom b) ^ 2
      = pairingRow D a - leverageOf (D.atom a) ^ 2 := by
  classical
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ a), pairingRow,
    dotProduct_self_eq_leverage]

/-! ## 2. The exact pair-minor row at size six -/

/-- **THE PAIR-MINOR ROW.**  Exact at every `(6,3)` design, with no tie
hypothesis and no sign hypothesis. -/
theorem sum_erase_pairGapMinor_row_sixThree (D : WeightedDesign 6 3) (a : Fin 6) :
    ∑ b ∈ Finset.univ.erase a, pairGapMinor (D.atom a) (D.atom b)
      = (leverageOf (D.atom a) - 1)
          * ((∑ c, leverageOf (D.atom c)) - 5 - leverageOf (D.atom a))
        + leverageOf (D.atom a) ^ 2 - pairingRow D a := by
  classical
  have hfull : ∑ b, pairGapMinor (D.atom a) (D.atom b)
      = (leverageOf (D.atom a) - 1) * ((∑ c, leverageOf (D.atom c)) - 6)
        - pairingRow D a := by
    simp only [pairGapMinor, pairingRow]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_leverage_sub_one_sixThree]
  have hself : pairGapMinor (D.atom a) (D.atom a)
      = (leverageOf (D.atom a) - 1) ^ 2 - leverageOf (D.atom a) ^ 2 := by
    rw [pairGapMinor, dotProduct_self_eq_leverage]
    ring
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ a), hfull, hself]
  ring

/-! ## 3. The ceiling -/

/-- **THE SHARP ROW CAP.**  At a primitive `(6,3)` tie the pair family caps the
off-diagonal pairing row of every atom. -/
theorem sum_erase_sq_pairing_le_of_pairMinorNonneg (hpair : PairMinorNonnegSixThree)
    (D : WeightedDesign 6 3) (htie : IsTie D) (hprimitive : IsPrimitiveDesign D)
    (a : Fin 6) :
    ∑ b ∈ Finset.univ.erase a, (D.atom a ⬝ᵥ D.atom b) ^ 2
      ≤ (leverageOf (D.atom a) - 1)
          * ((∑ c, leverageOf (D.atom c)) - 5 - leverageOf (D.atom a)) := by
  classical
  have hrow : 0 ≤ ∑ b ∈ Finset.univ.erase a, pairGapMinor (D.atom a) (D.atom b) :=
    Finset.sum_nonneg fun b hb =>
      hpair D htie hprimitive a b (Finset.ne_of_mem_erase hb).symm
  rw [sum_erase_pairGapMinor_row_sixThree D a] at hrow
  rw [sum_erase_sq_pairing_eq D a]
  linarith

/-- **THE LEVERAGE CEILING.**  At a primitive `(6,3)` tie the pair family caps
every leverage by the leverage total less five.  The all-heavy law supplies the
positive factor, and the off-diagonal row supplies the nonnegative left side. -/
theorem leverage_le_leverageTotal_sub_five_of_pairMinorNonneg
    (hpair : PairMinorNonnegSixThree) (D : WeightedDesign 6 3) (htie : IsTie D)
    (hprimitive : IsPrimitiveDesign D) (a : Fin 6) :
    leverageOf (D.atom a) ≤ (∑ c, leverageOf (D.atom c)) - 5 := by
  classical
  have hcap := sum_erase_sq_pairing_le_of_pairMinorNonneg hpair D htie hprimitive a
  have hnonneg : 0 ≤ ∑ b ∈ Finset.univ.erase a, (D.atom a ⬝ᵥ D.atom b) ^ 2 :=
    Finset.sum_nonneg fun b _ => sq_nonneg _
  have hheavy := allHeavy_of_isPrimitiveDesign_of_isTie_sixThree D hprimitive htie a
  nlinarith [hcap, hnonneg, hheavy]

/-! ## 4. The sharp ceiling through Parseval -/

/-- **THE WEIGHTED OFF-DIAGONAL ROW.**  Parseval reads it exactly. -/
theorem sum_erase_weight_mul_sq_pairing_eq {m : ℕ} (D : WeightedDesign m 3) (a : Fin m) :
    ∑ b ∈ Finset.univ.erase a, D.weight b * (D.atom a ⬝ᵥ D.atom b) ^ 2
      = leverageOf (D.atom a) - D.weight a * leverageOf (D.atom a) ^ 2 := by
  classical
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ a), sum_weight_mul_sq_pairing_right D a,
    dotProduct_self_eq_leverage]

/-- **THE SHARP CEILING.**  At a primitive `(6,3)` tie the pair family caps the
leverage of every atom against its own share.  The weighted row is a termwise
lower bound for the unweighted row, because every weight is at most one. -/
theorem leverage_mul_one_sub_share_le_of_pairMinorNonneg
    (hpair : PairMinorNonnegSixThree) (D : WeightedDesign 6 3) (htie : IsTie D)
    (hprimitive : IsPrimitiveDesign D) (a : Fin 6) :
    leverageOf (D.atom a) * (1 - D.weight a * leverageOf (D.atom a))
      ≤ (leverageOf (D.atom a) - 1)
          * ((∑ c, leverageOf (D.atom c)) - 5 - leverageOf (D.atom a)) := by
  classical
  have hmono : ∑ b ∈ Finset.univ.erase a, D.weight b * (D.atom a ⬝ᵥ D.atom b) ^ 2
      ≤ ∑ b ∈ Finset.univ.erase a, (D.atom a ⬝ᵥ D.atom b) ^ 2 := by
    refine Finset.sum_le_sum fun b _ => ?_
    have hsq : (0 : ℝ) ≤ (D.atom a ⬝ᵥ D.atom b) ^ 2 := sq_nonneg _
    nlinarith [weight_le_one D b, hsq]
  have hcap := sum_erase_sq_pairing_le_of_pairMinorNonneg hpair D htie hprimitive a
  rw [sum_erase_weight_mul_sq_pairing_eq D a] at hmono
  nlinarith [hmono, hcap]

/-- **THE SHARP CEILING CONTAINS THE PLAIN ONE.**  The landed share cap makes
the left side of the sharp ceiling nonnegative. -/
theorem zero_le_leverage_mul_one_sub_share {m k : ℕ} [NeZero k] (D : WeightedDesign m k)
    (a : Fin m) :
    0 ≤ leverageOf (D.atom a) * (1 - D.weight a * leverageOf (D.atom a)) := by
  have hshare := weight_mul_leverage_le_one D a
  have hlev := leverageOf_nonneg (D.atom a)
  nlinarith [hshare, hlev]

end Gtz
