/-
# The blind shared-pair repair floor in pair currency

The exact null readings were already landed in
`Gtz.pairGapMinor_eq_pairMinorTotal_mul_reading_design`; this module does not
duplicate them.  It composes that currency with two newer facts:

* the weak pair family makes every four-set dominate;
* a member blind to the dominator's null probe forces every dominating
  completion of the enemy four-set to read at least as strongly as the
  dominator member.

The probe then disappears.  If `{a,b,w}` is the singular dominator, `e` is
blind, and `f` lies outside the enemy `{a,b,e}`, then

  `m_ab <= pairAdjForm(a,b,w; f)`.

The conclusion is polynomial in pair data and atom pairings.  It is the first
shared-pair inequality produced by the pair family beyond the raw reading
floor.
-/
import Gtz.Wave.CoexistenceReduction
import Gtz.Wave.ProbeFreeParsevalBudget
import Gtz.Wave.FourSetPsdLayer

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix Finset

/-- **THE BLIND SHARED-PAIR FLOOR, PROBE FREE.** -/
theorem pairGapMinor_le_pairAdjForm_of_blind_sharedPair
    (hfamily : PairMinorNonnegSixThree)
    (D : WeightedDesign 6 3) (htie : IsTie D) (hprim : IsPrimitiveDesign D)
    (hstrict : ∀ x y : Fin 6, x ≠ y → 0 < pairGapMinor (D.atom x) (D.atom y))
    {a b e w f : Fin 6}
    (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e)
    (haw : a ≠ w) (hbw : b ≠ w)
    (hf : f ∉ ({a, b, e} : Finset (Fin 6)))
    {unitProbe : Fin 3 → ℝ}
    (hnull : (subsetSum D ({a, b, w} : Finset (Fin 6)) - 1) *ᵥ unitProbe = 0)
    (hunit : unitProbe ⬝ᵥ unitProbe = 1)
    (hblind : D.atom e ⬝ᵥ unitProbe = 0) :
    pairGapMinor (D.atom a) (D.atom b)
      ≤ pairAdjForm (D.atom a) (D.atom b) (D.atom w) (D.atom f) := by
  have hfourCard : (insert f ({a, b, e} : Finset (Fin 6))).card = 4 := by
    rw [Finset.card_insert_of_notMem hf, card_triple_eq hab hae hbe]
  have hfour : Dominates D (insert f ({a, b, e} : Finset (Fin 6))) :=
    dominates_fourSet_of_pairMinorNonneg hfamily D htie hprim _ hfourCard
  have hreading := blind_enemy_forces_complement_floor D hab hae hbe haw hbw
    hf hfour hnull hblind
  have hfix := subsetSum_mulVec_eq_self_of_gap_mulVec_zero D hnull
  have hrep := nullProbe_reproduction_triple D hab haw hbw hfix
  have hdiag := pairGapMinor_eq_pairMinorTotal_mul_reading_third
    (D.atom a) (D.atom b) (D.atom w) unitProbe hrep hunit
  have hprobe := pairMinorTotal_mul_reading_sq
    (D.atom a) (D.atom b) (D.atom w) unitProbe (D.atom f) hrep hunit
  have htotal : 0 < pairMinorTotal (D.atom a) (D.atom b) (D.atom w) := by
    rw [pairMinorTotal]
    linarith [hstrict a b hab, hstrict a w haw, hstrict b w hbw]
  have hscaled := mul_le_mul_of_nonneg_left hreading htotal.le
  rw [← hdiag, hprobe] at hscaled
  exact hscaled

/-- Every label in the enemy complement obeys the probe-free floor. -/
theorem forall_compl_pairGapMinor_le_pairAdjForm_of_blind_sharedPair
    (hfamily : PairMinorNonnegSixThree)
    (D : WeightedDesign 6 3) (htie : IsTie D) (hprim : IsPrimitiveDesign D)
    (hstrict : ∀ x y : Fin 6, x ≠ y → 0 < pairGapMinor (D.atom x) (D.atom y))
    {a b e w : Fin 6}
    (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e)
    (haw : a ≠ w) (hbw : b ≠ w)
    {unitProbe : Fin 3 → ℝ}
    (hnull : (subsetSum D ({a, b, w} : Finset (Fin 6)) - 1) *ᵥ unitProbe = 0)
    (hunit : unitProbe ⬝ᵥ unitProbe = 1)
    (hblind : D.atom e ⬝ᵥ unitProbe = 0) :
    ∀ f ∈ ({a, b, e} : Finset (Fin 6))ᶜ,
      pairGapMinor (D.atom a) (D.atom b)
        ≤ pairAdjForm (D.atom a) (D.atom b) (D.atom w) (D.atom f) := by
  intro f hf
  exact pairGapMinor_le_pairAdjForm_of_blind_sharedPair hfamily D htie hprim hstrict
    hab hae hbe haw hbw (Finset.mem_compl.mp hf) hnull hunit hblind

/-- **THE WEIGHTED COMPLEMENT FLOOR.**  Sum the pointwise pair-currency floor
with the positive Parseval weights. -/
theorem pairGapMinor_mul_complWeight_le_pairAdjForm_complBudget_of_blind_sharedPair
    (hfamily : PairMinorNonnegSixThree)
    (D : WeightedDesign 6 3) (htie : IsTie D) (hprim : IsPrimitiveDesign D)
    (hstrict : ∀ x y : Fin 6, x ≠ y → 0 < pairGapMinor (D.atom x) (D.atom y))
    {a b e w : Fin 6}
    (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e)
    (haw : a ≠ w) (hbw : b ≠ w)
    {unitProbe : Fin 3 → ℝ}
    (hnull : (subsetSum D ({a, b, w} : Finset (Fin 6)) - 1) *ᵥ unitProbe = 0)
    (hunit : unitProbe ⬝ᵥ unitProbe = 1)
    (hblind : D.atom e ⬝ᵥ unitProbe = 0) :
    pairGapMinor (D.atom a) (D.atom b)
        * (∑ f ∈ ({a, b, e} : Finset (Fin 6))ᶜ, D.weight f)
      ≤ ∑ f ∈ ({a, b, e} : Finset (Fin 6))ᶜ,
          D.weight f * pairAdjForm (D.atom a) (D.atom b) (D.atom w) (D.atom f) := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun f hf => by
    have hterm := mul_le_mul_of_nonneg_left
      (forall_compl_pairGapMinor_le_pairAdjForm_of_blind_sharedPair
        hfamily D htie hprim hstrict hab hae hbe haw hbw hnull hunit hblind f hf)
      (D.weight_pos f).le
    simpa [mul_comm] using hterm

/-- The enemy-complement budget, exactly.  The blind enemy contributes zero;
the two shared atoms contribute the opposite pair minors. -/
theorem pairAdjForm_enemyCompl_budget_eq_of_blind_sharedPair
    (D : WeightedDesign 6 3)
    {a b e w : Fin 6} (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e)
    (haw : a ≠ w) (hbw : b ≠ w)
    {unitProbe : Fin 3 → ℝ}
    (hnull : (subsetSum D ({a, b, w} : Finset (Fin 6)) - 1) *ᵥ unitProbe = 0)
    (hunit : unitProbe ⬝ᵥ unitProbe = 1)
    (hblind : D.atom e ⬝ᵥ unitProbe = 0) :
    (∑ f ∈ ({a, b, e} : Finset (Fin 6))ᶜ,
        D.weight f * pairAdjForm (D.atom a) (D.atom b) (D.atom w) (D.atom f))
      = pairMinorTotal (D.atom a) (D.atom b) (D.atom w)
        - D.weight a * pairGapMinor (D.atom b) (D.atom w)
        - D.weight b * pairGapMinor (D.atom a) (D.atom w) := by
  have hfix := subsetSum_mulVec_eq_self_of_gap_mulVec_zero D hnull
  have hrep := nullProbe_reproduction_triple D hab haw hbw hfix
  have hbudget := pairAdjForm_weighted_budget D hab haw hbw hfix hunit
  have hezero : pairAdjForm (D.atom a) (D.atom b) (D.atom w) (D.atom e) = 0 := by
    rw [← pairMinorTotal_mul_reading_sq
      (D.atom a) (D.atom b) (D.atom w) unitProbe (D.atom e) hrep hunit,
      hblind, pow_two, mul_zero, mul_zero]
  have hinside :
      (∑ f ∈ ({a, b, e} : Finset (Fin 6)),
        D.weight f * pairAdjForm (D.atom a) (D.atom b) (D.atom w) (D.atom f))
        = D.weight a * pairGapMinor (D.atom b) (D.atom w)
          + D.weight b * pairGapMinor (D.atom a) (D.atom w) := by
    rw [Finset.sum_insert (by simp [hab, hae]),
      Finset.sum_insert (by simp [hbe]), Finset.sum_singleton,
      pairAdjForm_self (D.atom a) (D.atom b) (D.atom w) unitProbe hrep hunit,
      pairAdjForm_self_second (D.atom a) (D.atom b) (D.atom w) unitProbe hrep hunit,
      hezero, mul_zero, add_zero]
  have hsplit := Finset.sum_add_sum_compl ({a, b, e} : Finset (Fin 6))
    (fun f => D.weight f * pairAdjForm
      (D.atom a) (D.atom b) (D.atom w) (D.atom f))
  rw [hbudget, hinside] at hsplit
  linarith

/-- **THE EXACT POSITIVE SLACK.**  Subtract the shared-pair minor times the
enemy-complement weight from the preceding budget.  Everything left is a sum
of three strictly positive pair-currency terms. -/
theorem pairAdjForm_enemyCompl_budget_sub_pairGapMinor_mass_eq
    (D : WeightedDesign 6 3)
    {a b e w : Fin 6} (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e)
    (haw : a ≠ w) (hbw : b ≠ w)
    {unitProbe : Fin 3 → ℝ}
    (hnull : (subsetSum D ({a, b, w} : Finset (Fin 6)) - 1) *ᵥ unitProbe = 0)
    (hunit : unitProbe ⬝ᵥ unitProbe = 1)
    (hblind : D.atom e ⬝ᵥ unitProbe = 0) :
    (∑ f ∈ ({a, b, e} : Finset (Fin 6))ᶜ,
        D.weight f * pairAdjForm (D.atom a) (D.atom b) (D.atom w) (D.atom f))
        - pairGapMinor (D.atom a) (D.atom b)
          * (∑ f ∈ ({a, b, e} : Finset (Fin 6))ᶜ, D.weight f)
      = (1 - D.weight a) * pairGapMinor (D.atom b) (D.atom w)
        + (1 - D.weight b) * pairGapMinor (D.atom a) (D.atom w)
        + (D.weight a + D.weight b + D.weight e)
          * pairGapMinor (D.atom a) (D.atom b) := by
  have hbudget := pairAdjForm_enemyCompl_budget_eq_of_blind_sharedPair
    D hab hae hbe haw hbw hnull hunit hblind
  have hweightSplit := Finset.sum_add_sum_compl ({a, b, e} : Finset (Fin 6)) D.weight
  have hinsideWeight :
      (∑ f ∈ ({a, b, e} : Finset (Fin 6)), D.weight f)
        = D.weight a + D.weight b + D.weight e := by
    rw [Finset.sum_insert (by simp [hab, hae]),
      Finset.sum_insert (by simp [hbe]), Finset.sum_singleton]
    ring
  rw [D.weight_sum_one, hinsideWeight] at hweightSplit
  rw [hbudget, pairMinorTotal]
  linear_combination -pairGapMinor (D.atom a) (D.atom b) * hweightSplit

/-- The exact slack is strictly positive under the shared-pair hypotheses. -/
theorem pairGapMinor_mul_complWeight_lt_pairAdjForm_complBudget_of_blind_sharedPair
    (D : WeightedDesign 6 3)
    (hstrict : ∀ x y : Fin 6, x ≠ y → 0 < pairGapMinor (D.atom x) (D.atom y))
    {a b e w : Fin 6} (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e)
    (haw : a ≠ w) (hbw : b ≠ w)
    {unitProbe : Fin 3 → ℝ}
    (hnull : (subsetSum D ({a, b, w} : Finset (Fin 6)) - 1) *ᵥ unitProbe = 0)
    (hunit : unitProbe ⬝ᵥ unitProbe = 1)
    (hblind : D.atom e ⬝ᵥ unitProbe = 0) :
    pairGapMinor (D.atom a) (D.atom b)
        * (∑ f ∈ ({a, b, e} : Finset (Fin 6))ᶜ, D.weight f)
      < ∑ f ∈ ({a, b, e} : Finset (Fin 6))ᶜ,
          D.weight f * pairAdjForm (D.atom a) (D.atom b) (D.atom w) (D.atom f) := by
  have hgap := pairAdjForm_enemyCompl_budget_sub_pairGapMinor_mass_eq
    D hab hae hbe haw hbw hnull hunit hblind
  have hwa : 0 < 1 - D.weight a := by
    linarith [design_weight_lt_one D (by norm_num) a]
  have hwb : 0 < 1 - D.weight b := by
    linarith [design_weight_lt_one D (by norm_num) b]
  have hsumWeight : 0 < D.weight a + D.weight b + D.weight e := by
    linarith [D.weight_pos a, D.weight_pos b, D.weight_pos e]
  have hfirst := mul_pos hwa (hstrict b w hbw)
  have hsecond := mul_pos hwb (hstrict a w haw)
  have hthird := mul_pos hsumWeight (hstrict a b hab)
  nlinarith

/-- **A STRICT COMPLEMENTARY LABEL EXISTS.**  The strict weighted slack forces
one atom outside the enemy to beat the shared-pair minor in adjugate currency. -/
theorem exists_compl_pairGapMinor_lt_pairAdjForm_of_blind_sharedPair
    (D : WeightedDesign 6 3)
    (hstrict : ∀ x y : Fin 6, x ≠ y → 0 < pairGapMinor (D.atom x) (D.atom y))
    {a b e w : Fin 6} (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e)
    (haw : a ≠ w) (hbw : b ≠ w)
    {unitProbe : Fin 3 → ℝ}
    (hnull : (subsetSum D ({a, b, w} : Finset (Fin 6)) - 1) *ᵥ unitProbe = 0)
    (hunit : unitProbe ⬝ᵥ unitProbe = 1)
    (hblind : D.atom e ⬝ᵥ unitProbe = 0) :
    ∃ f ∈ ({a, b, e} : Finset (Fin 6))ᶜ,
      pairGapMinor (D.atom a) (D.atom b)
        < pairAdjForm (D.atom a) (D.atom b) (D.atom w) (D.atom f) := by
  have htotal :=
    pairGapMinor_mul_complWeight_lt_pairAdjForm_complBudget_of_blind_sharedPair
      D hstrict hab hae hbe haw hbw hnull hunit hblind
  by_contra hnone
  push Not at hnone
  have hupper :
      (∑ f ∈ ({a, b, e} : Finset (Fin 6))ᶜ,
        D.weight f * pairAdjForm (D.atom a) (D.atom b) (D.atom w) (D.atom f))
        ≤ pairGapMinor (D.atom a) (D.atom b)
          * (∑ f ∈ ({a, b, e} : Finset (Fin 6))ᶜ, D.weight f) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun f hf => by
      have hterm := mul_le_mul_of_nonneg_left (hnone f hf) (D.weight_pos f).le
      simpa [mul_comm] using hterm
  linarith

end Gtz
