import Gtz.Design.RankTwoTieCriterion
import Gtz.Ties.FiveThreeAnchoredKill

/-!
# The rank-two triple gap identity, and the split of the (5,2) regularity target

`Gtz.FiveTwoTieTripleGapRegular` asks that every triple of a `(5,2)` tie carry a
nonsingular gap.  This module splits that target into two named rank-two
residuals through one exact identity:

    det (S_T - 1)  =  pgf(a,b) + pgf(a,c) + pgf(b,c) + (l_a + l_b + l_c - 2)

for every triple `T = {a, b, c}` of every `(m, 2)` design, where `pgf` is the
landed `Gtz.pairGapForm`.  The identity is unconditional.  The case analysis
over the three pair brackets then decides the sign of the determinant:

- No bracket vanishes, and the cross pairs are flat (`pgf = 0`): the
  determinant is `l_a + l_b + l_c - 2`, positive under heaviness.
- Exactly one bracket vanishes: the determinant is the third leverage less one,
  positive under heaviness.
- Two brackets through one atom vanish: the third vanishes too, because
  parallelism is transitive through a nonzero atom.  The determinant is
  `1 - l_a - l_b - l_c`, negative under heaviness.

So the regularity target follows from TWO rank-two statements:

1. `Gtz.FiveTwoTieAllHeavy` — every atom of a `(5,2)` tie is heavy.
2. `Gtz.CrossPairGapFlatFiveTwo` — every non-parallel pair of an all-heavy
   `(5,2)` tie has a vanished pair gap form.

The second residual is the rank-two mirror of the `(6,3)` pair-minor families:
the tie half (`pgf <= 0` at heavy pairs) is landed here from the strict-pair
refusal, so the remaining half was exactly `0 <= pgf` at non-parallel pairs.
This module removes every step of the route except the two residual
statements.  CLOSED: `Gtz.Ties.RankTwoTieStructure` proves the two residuals
(`Gtz.fiveTwoTieAllHeavy_holds`, `Gtz.crossPairGapFlatFiveTwo_holds`) and
composes them into `Gtz.fiveTwoTieTripleGapRegular_holds`.
-/

namespace Gtz

open Matrix Finset

variable {m k : ℕ}

/-! ## Part 1 — the triple unfolding and the exact identity -/

/-- A three-element subset sum is the sum of its three atom matrices. -/
theorem subsetSum_triple_of_ne (D : WeightedDesign m k) {a b c : Fin m}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    subsetSum D {a, b, c}
      = atomMatrix (D.atom a) + atomMatrix (D.atom b) + atomMatrix (D.atom c) := by
  rw [subsetSum, Finset.sum_insert (by simp [hab, hac]),
    Finset.sum_insert (by simpa using hbc), Finset.sum_singleton, add_assoc]

/-- **THE RANK-TWO TRIPLE GAP IDENTITY.**  The gap determinant of a triple is
the sum of its three pair gap forms plus the leverage total less two.
Unconditional, at every `(m, 2)` design. -/
theorem det_tripleGap_eq_sum_pairGapForm_rankTwo (D : WeightedDesign m 2)
    {a b c : Fin m} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (subsetSum D {a, b, c} - 1).det
      = pairGapForm D a b + pairGapForm D a c + pairGapForm D b c
        + (leverageOf (D.atom a) + leverageOf (D.atom b) + leverageOf (D.atom c) - 2) := by
  rw [subsetSum_triple_of_ne D hab hac hbc, Matrix.det_fin_two, pairGapForm, pairGapForm,
    pairGapForm]
  simp only [Matrix.sub_apply, Matrix.add_apply, atomMatrix, Matrix.vecMulVec_apply,
    leverageOf, dotProduct, Fin.sum_univ_two, Matrix.one_apply, Fin.isValue]
  norm_num
  ring

/-! ## Part 2 — the tie half of the flatness residual -/

/-- **THE PAIR GAP FORM OF A TIE IS NONPOSITIVE AT A HEAVY PIVOT.**  A positive
value would make the pair a strict dominator through the landed rank-two
Sylvester test, and a tie refuses every strict pair. -/
theorem pairGapForm_nonpos_of_isTie_of_one_lt_leverage (D : WeightedDesign m 2)
    (htie : IsTie D) {a b : Fin m} (hab : a ≠ b)
    (hheavy : 1 < leverageOf (D.atom a)) :
    pairGapForm D a b ≤ 0 := by
  by_contra hpos
  push_neg at hpos
  exact htie.2 {a, b} (Finset.card_pair hab)
    (posDef_pairGap_of_pairGapForm_pos D hab hheavy hpos)

/-! ## Part 3 — bracket antisymmetry and transitivity -/

/-- The pair bracket changes sign under the swap of its labels. -/
theorem pairBracket_antisymm (D : WeightedDesign m 2) (a b : Fin m) :
    pairBracket D a b = -pairBracket D b a := by
  rw [pairBracket, pairBracket]
  ring

/-- A heavy atom is nonzero. -/
theorem atom_ne_zero_of_one_lt_leverage (D : WeightedDesign m k) {a : Fin m}
    (hheavy : 1 < leverageOf (D.atom a)) : D.atom a ≠ 0 := by
  intro hzero
  have hzeroLev : leverageOf (0 : Fin k → ℝ) = 0 := by simp [leverageOf]
  rw [hzero, hzeroLev] at hheavy
  linarith

/-- **PARALLELISM IS TRANSITIVE THROUGH A NONZERO ATOM.**  Two vanished
brackets through one nonzero atom vanish the third bracket. -/
theorem pairBracket_eq_zero_trans (D : WeightedDesign m 2) {a b c : Fin m}
    (ha : D.atom a ≠ 0) (hab : pairBracket D a b = 0) (hac : pairBracket D a c = 0) :
    pairBracket D b c = 0 := by
  rw [pairBracket] at hab hac ⊢
  have hcase : D.atom a 0 ≠ 0 ∨ D.atom a 1 ≠ 0 := by
    by_contra hboth
    push_neg at hboth
    exact ha (funext fun i => by fin_cases i <;> simp [hboth.1, hboth.2])
  rcases hcase with h0 | h1
  · have hkey : D.atom a 0 * (D.atom b 0 * D.atom c 1 - D.atom b 1 * D.atom c 0) = 0 := by
      linear_combination D.atom b 0 * hac - D.atom c 0 * hab
    have := mul_eq_zero.mp hkey
    rcases this with h | h
    · exact absurd h h0
    · linarith
  · have hkey : D.atom a 1 * (D.atom b 0 * D.atom c 1 - D.atom b 1 * D.atom c 0) = 0 := by
      linear_combination D.atom b 1 * hac - D.atom c 1 * hab
    have := mul_eq_zero.mp hkey
    rcases this with h | h
    · exact absurd h h1
    · linarith

/-! ## Part 4 — the two named residuals and the composition -/

/-- **RESIDUAL ONE: heaviness at `(5,2)` ties.**  Every atom of a `(5,2)` tie
has leverage above one.  The per-atom class weight law forces every class
leverage above one.  CLOSED: `Gtz.fiveTwoTieAllHeavy_holds` in
`Gtz.Ties.RankTwoTieStructure`, through
`Gtz.leverage_mul_classWeight_of_isTie_rankTwo`. -/
def FiveTwoTieAllHeavy : Prop :=
  ∀ D : WeightedDesign 5 2, IsTie D → AllHeavy D

/-- **RESIDUAL TWO: cross-pair flatness at `(5,2)` ties.**  Every non-parallel
pair of an all-heavy `(5,2)` tie has a vanished pair gap form.  The tie half
(`pgf <= 0`) is `Gtz.pairGapForm_nonpos_of_isTie_of_one_lt_leverage`, and the
remaining half was `0 <= pgf` at non-parallel pairs — the rank-two mirror of
the `(6,3)` pair-minor nonnegativity family.  CLOSED:
`Gtz.crossPairGapFlatFiveTwo_holds` in `Gtz.Ties.RankTwoTieStructure`. -/
def CrossPairGapFlatFiveTwo : Prop :=
  ∀ D : WeightedDesign 5 2, IsTie D → AllHeavy D →
    ∀ a b : Fin 5, a ≠ b → pairBracket D a b ≠ 0 → pairGapForm D a b = 0

/-- **THE SPLIT OF THE RANK-TWO REGULARITY TARGET.**  The two residuals give
`Gtz.FiveTwoTieTripleGapRegular`: the triple gap identity turns the
determinant into the three pair gap forms plus the leverage total, and the
bracket case analysis leaves a strictly positive value at zero or one vanished
bracket and a strictly negative value at three. -/
theorem fiveTwoTieTripleGapRegular_of_crossFlat_of_allHeavy
    (hheavy : FiveTwoTieAllHeavy) (hflat : CrossPairGapFlatFiveTwo) :
    FiveTwoTieTripleGapRegular := by
  intro D htie T hcard
  obtain ⟨a, b, c, hab, hac, hbc, hT⟩ := Finset.card_eq_three.mp hcard
  subst hT
  have hall := hheavy D htie
  have hA := hall a
  have hB := hall b
  have hC := hall c
  rw [det_tripleGap_eq_sum_pairGapForm_rankTwo D hab hac hbc]
  have hbrAB := pairGapForm_eq_pairBracket_sq_sub D a b
  have hbrAC := pairGapForm_eq_pairBracket_sq_sub D a c
  have hbrBC := pairGapForm_eq_pairBracket_sq_sub D b c
  by_cases hzAB : pairBracket D a b = 0
  · by_cases hzAC : pairBracket D a c = 0
    · -- two brackets through `a` vanish, so all three vanish
      have hzBC : pairBracket D b c = 0 :=
        pairBracket_eq_zero_trans D (atom_ne_zero_of_one_lt_leverage D hA) hzAB hzAC
      rw [hzAB] at hbrAB
      rw [hzAC] at hbrAC
      rw [hzBC] at hbrBC
      nlinarith [hA, hB, hC]
    · by_cases hzBC : pairBracket D b c = 0
      · -- brackets through `b` vanish on the two sides, so the third vanishes
        have hzac' : pairBracket D a c = 0 := by
          have hba : pairBracket D b a = 0 := by
            rw [pairBracket_antisymm D b a, hzAB, neg_zero]
          have := pairBracket_eq_zero_trans D
            (atom_ne_zero_of_one_lt_leverage D hB) hba hzBC
          exact this
        exact absurd hzac' hzAC
      · -- only the bracket of `{a, b}` vanishes
        have hflAC := hflat D htie hall a c hac hzAC
        have hflBC := hflat D htie hall b c hbc hzBC
        rw [hzAB] at hbrAB
        rw [hflAC, hflBC]
        nlinarith [hC]
  · by_cases hzAC : pairBracket D a c = 0
    · by_cases hzBC : pairBracket D b c = 0
      · -- brackets through `c` vanish on the two sides, so the third vanishes
        have hca : pairBracket D c a = 0 := by
          rw [pairBracket_antisymm D c a, hzAC, neg_zero]
        have hcb : pairBracket D c b = 0 := by
          rw [pairBracket_antisymm D c b, hzBC, neg_zero]
        have := pairBracket_eq_zero_trans D
          (atom_ne_zero_of_one_lt_leverage D hC) hca hcb
        exact absurd this hzAB
      · -- only the bracket of `{a, c}` vanishes
        have hflAB := hflat D htie hall a b hab hzAB
        have hflBC := hflat D htie hall b c hbc hzBC
        rw [hzAC] at hbrAC
        rw [hflAB, hflBC]
        nlinarith [hB]
    · by_cases hzBC : pairBracket D b c = 0
      · -- only the bracket of `{b, c}` vanishes
        have hflAB := hflat D htie hall a b hab hzAB
        have hflAC := hflat D htie hall a c hac hzAC
        rw [hzBC] at hbrBC
        rw [hflAB, hflAC]
        nlinarith [hA]
      · -- no bracket vanishes: all three cross pairs are flat
        have hflAB := hflat D htie hall a b hab hzAB
        have hflAC := hflat D htie hall a c hac hzAC
        have hflBC := hflat D htie hall b c hbc hzBC
        rw [hflAB, hflAC, hflBC]
        nlinarith [hA, hB, hC]

/-- **THE ANCHORED `(5,3)` KILL FROM THE TWO RANK-TWO RESIDUALS.**  The
composition with the landed sharp determinant bridge: under heaviness and
cross-pair flatness at `(5,2)` ties, no `(5,3)` tie carries a pair anchor. -/
theorem no_pairAnchor_of_isTie_fiveThree_of_crossFlat_of_allHeavy
    (hheavy : FiveTwoTieAllHeavy) (hflat : CrossPairGapFlatFiveTwo)
    (D : WeightedDesign 5 3) (htie : IsTie D) {y z : Fin 5} (hyz : y ≠ z)
    {w : Fin 3 → ℝ} (hunit : w ⬝ᵥ w = 1) :
    (atomMatrix (D.atom y) + atomMatrix (D.atom z)) *ᵥ w ≠ w :=
  no_pairAnchor_of_isTie_fiveThree
    (fiveTwoTieTripleGapRegular_of_crossFlat_of_allHeavy hheavy hflat) D htie hyz hunit

end Gtz
