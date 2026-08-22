/-
# The peak law: a selection that does not carry the largest reading always passes

`Gtz.dominates_iff_dependencyBound_compl` removes the atoms from domination: a
`k`-subset `C` dominates exactly when every linear dependency `z` of the atoms obeys

    `∑_{c ∈ C} z_c²/(1 - t_c)  ≤  ∑_{c ∉ C} z_c²/t_c` .

`Gtz/Wave/KernelChartLaws.lean` names the READING `h_c(z) = z_c²/(t_c(1 - t_c))` and
proves the DIRECTIONAL THEOREM: at any single dependency the `k` labels of LEAST
reading pass.  That produces ONE passing subset per dependency out of `C(m,k)`.
This module replaces it by a law that produces `C(m-1,k)` of them.

## 1. The peak law

Write `Gtz.dualNormSq D z = ∑_c z_c²/t_c`.  Two rewritings of the reading,
`(1 - t_c) h_c = z_c²/t_c` and `t_c h_c = z_c²/(1 - t_c)`, turn the criterion into

    **`Gtz.depSlack_eq_dualNormSq_sub_dependencyReading`:**
    `depSlack D C z = dualNormSq D z − ∑_{c ∈ C} h_c(z)` ,

so `C` passes at `z` exactly when its readings total at most the ambient square norm,
and the ambient square norm is itself the CO-WEIGHTED total of all six readings
(`Gtz.sum_coWeight_mul_dependencyReading`).  Three lines then give

  **`Gtz.sum_dependencyReading_le_dualNormSq_of_peak_notMem` — THE PEAK LAW.**  If some
  label `d ∉ C` has `h_c(z) ≤ h_d(z)` for every `c ∈ C`, then `C` passes at `z`.

    `∑_{c ∈ C} h_c = ∑_{c ∈ C}(1 - t_c)h_c + ∑_{c ∈ C} t_c h_c`
                  `≤ ∑_{c ∈ C}(1 - t_c)h_c + h_d ∑_{c ∈ C} t_c`
                  `≤ ∑_{c ∈ C}(1 - t_c)h_c + (1 - t_d) h_d  ≤  ∑_c (1 - t_c)h_c` ,

  because `∑_{c ∈ C} t_c ≤ 1 - t_d` whenever `d ∉ C`.

No cardinality hypothesis, no rank, no size: it holds at every subset of every design.
It STRICTLY CONTAINS the directional theorem, because `Gtz.IsLowerFor` compares every
selected reading with every unselected one while the peak law compares only the two
MAXIMA (`Gtz.sum_dependencyReading_le_dualNormSq_of_isLowerFor`).  At `(6,3)` the
directional theorem certifies one triple per dependency and the peak law certifies ten.

**The contrapositive is the structure of failure.**
`Gtz.exists_peak_mem_of_dualNormSq_lt` — a subset that fails at a dependency CONTAINS a
label of maximal reading.  So at `(6,3)` the failing triples at one dependency all lie in
the star of one label, three stars miss the complementary triple, and

  **`Gtz.dominates_compl_of_peak_support_sixThree`:** if three labels carry a maximal
  reading between them at every dependency, the complementary triple DOMINATES.

Equivalently a `(6,3)` counterexample needs FOUR labels each of which is the strict peak
of some dependency of its own.

## 2. The complement-sum law

Feeding the peak law to the whole label set less its own peak gives
`∑_{c ≠ d} h_c ≤ dualNormSq` at the peak `d`, and subtracting that from a failure gives

  **`Gtz.exists_dependencyReading_gt_sum_compl_of_dualNormSq_lt`:** a failing subset
  carries, at the failing dependency, a label whose reading exceeds the TOTAL of all the
  readings outside the subset.

  **`Gtz.dominates_of_forall_dependencyReading_le_sum_compl`:** hence `C` dominates as
  soon as every selected label's reading is capped by the outside total at every
  dependency — `|C|` scalar conditions, and no determinant.

## 3. The complement criterion, and the level law

Moving the whole selected side across leaves a criterion that does not mention `C` on the
left at all:

  **`Gtz.dominates_iff_sum_weight_mul_dependencyReading_le_sum_compl`:**
  `Dominates D C  ↔  ∀ z ,  ∑_c t_c h_c(z)  ≤  ∑_{c ∉ C} h_c(z)` .

The left side is the `t`-weighted MEAN of all `m` readings and the right side is a total
over the complement only.  So domination of a `k`-subset is a statement about its
`(m - k)`-set, tested against one fixed form on the dependency space.  Two consequences:

* **`Gtz.dominates_of_level_cap_of_level_floor` — THE LEVEL LAW.**  If some `β` caps the
  weighted mean, `∑_c t_c h_c ≤ β · dualNormSq`, and floors the complementary total,
  `β · dualNormSq ≤ ∑_{c ∉ C} h_c`, at every dependency, then `C` dominates.

* The landed atom cap `Gtz.sq_le_weight_mul_coShare_mul_dualNormSq` supplies the cap with
  `β = Gtz.weightedDualRatio D := ∑_c t_c (1 - s_c)/(1 - t_c)`
  (`Gtz.sum_weight_mul_dependencyReading_le`), and
  `Gtz.weightedDualRatio_lt_one_of_allHeavy` puts that number below one on the whole
  residual cell.  So

  **`Gtz.dominates_of_weightedDualRatio_le_sum_compl`:** a `k`-subset whose complementary
  readings never fall below `weightedDualRatio D · dualNormSq` DOMINATES.

## 4. The budget of an all-heavy design

`Gtz.depBudget D z z = dualNormSq D z − ∑_c t_c h_c(z)`
(`Gtz.depBudget_self_eq_dualNormSq_sub`), so the same cap prices it:

  **`Gtz.depBudget_self_pos_of_allHeavy`:** at an ALL-HEAVY design the budget is
  STRICTLY positive at every nonzero dependency, with margin
  `(1 - weightedDualRatio D)·dualNormSq`.

The landed `Gtz.depBudget_self_nonneg_of_weight_le_half` needs every weight below one
half.  All-heaviness replaces that hypothesis, and all-heaviness is free at `(6,3)`
(`Gtz.gtzWeightedHeavy_six_three_iff_gtzWeighted_six_three`).  Hence
`Gtz.depSlack_compl_pos_of_depSlack_nonpos_of_allHeavy`: at `size = 2·rank` the two
members of a complementary pair are never both refused at one dependency, and the
refused one's partner succeeds STRICTLY.

## 5. Two names for one function

`Gtz.coLeverageRatio` (Gtz/Reduction/DiagonalRungs.lean) and `Gtz.dualRatio`
(Gtz/Wave/DependencyAtomCap.lean) are the SAME function, `(1 - s_c)/(1 - t_c)`, defined
twice under two names in two vocabularies.  `Gtz.coLeverageRatio_eq_dualRatio` records it,
so the doubled criterion of `Gtz/Wave/PrimitiveTiePackage.lean` and the share-and-weight
test of `Gtz/Wave/DependencyAtomCap.lean` speak of one quantity.

## The field verdict

Every statement here is FIELD-BLIND: the reading is a square, the peak law is an ordering
of nonnegative reals against positive weights, and the atom cap is one Cauchy-Schwarz.
Each transports to `ℂ` with `Complex.normSq` in place of the square.  By
`Gtz/Complex/ComplexTransportLedger.lean` no field-blind instrument can prove
`Gtz.HingeHoldsAtSize 6 3`, which `Gtz.complexHingeSixDesign` refutes.  These are
DOMINATION tools — every conclusion is `Gtz.Dominates` — and `Gtz.GtzWeighted 6 3` is NOT
refuted over `ℂ`, so the ceiling does not apply to the target they aim at.

Against the four hard constraints: nothing here is quantitative (no absolute constant is
claimed and the level `β` is a design invariant, not a margin), nothing factors through
the spectrum of `∑_c g_c g_cᵀ`, nothing is matroid-combinatorial (the weights are
load-bearing in every statement), and nothing relaxes `σ_max²`.

[MEASURED before proving, `scratchpad/selection`, double precision, 190 threads.  Designs
were built in the PRIMAL chart by whitening — `g_c = A^{-1/2} h_c` with
`A = ∑ t_c h_c h_cᵀ` — with Parseval residual `0` at `1e-9` over 40000 designs, and the
dependency space was taken as the kernel of the `3 × 6` atom matrix.

THE PEAK LAW: `0` violations in `320000000` triple-versus-dependency tests, worst excess
`0`.  THE ATOM CAP in reading form, `h_c ≤ dualRatio_c · dualNormSq`: `0` violations over
the same run.  Soundness of the three criteria over `181676` all-heavy designs and all
twenty triples each: the complement-sum criterion `0` violations, the level law at
`β = weightedDualRatio` `0` violations, the level law at `β = λ_max` of the weighted form
`0` violations.

FIRING RATES over those `181676` designs, per design: complement-sum `55.2%`,
level law at `weightedDualRatio` `66.3%`, level law at the sharp level `93.6%`, the landed
light triple `∑_{c ∈ C} dualRatio_c ≤ 1` `55.0%`, and their UNION `94.6%`.  The peak
support criterion of part 1 fires at `1.19%` of designs sampled uniformly in the corank
chart, where the peak support has size three at `773` of `64951` designs and size five or
six at `76%` of them.

NOT PROVED, measured only, and recorded so a successor does not re-derive it: in the
corank chart the design is the pair (rank-three projection `Π` on `ℝ⁶`, weights `t`), the
reading is `h_c(z) = ⟨v_c, y⟩²` with `v_c = Π-row / √(1 - t_c)`, domination of `C` is
`∑_{c ∈ C} v_c v_cᵀ ⪯ 1`, `dualRatio_c = |v_c|²`, and `∑_c v_c v_cᵀ = 1 + M` with
`M = ∑_c t_c v_c v_cᵀ`, `tr M = weightedDualRatio D`.  In that chart
`∑_{|C| = 3} det(1 − ∑_{c ∈ C} v_c v_cᵀ) = 1 − 3 tr M + 3 e₂(M) − e₃(M)`, which is
NEGATIVE at `99%` of all-heavy designs, and the volume-weighted version is negative at
`92%`: both aggregates are DEAD.  An adversarial descent on `min_{|C|=3} λ_max(∑_{c ∈ C}
v_c v_cᵀ)` over the fourteen chart parameters, `40000` restarts of `3000` steps, reached
`0.9999382899` and never exceeded one.  Every all-heavy design sampled carried a
dominating triple of co-leverage total at most two, so the doubled criterion of
`Gtz/Wave/PrimitiveTiePackage.lean` is not the obstruction.] -/
import Gtz.Wave.KernelChartLaws
import Gtz.Wave.DependencyAtomCap
import Gtz.Reduction.DiagonalRungs
import Gtz.Quantitative.SevenThreeCollapse

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

open Matrix Finset

variable {m k : ℕ}

/-! ## Part 1 — the three totals of the reading

Every statement below runs on one dictionary: the co-weighted total of the readings is
the ambient square norm, the plain total exceeds it by the weighted mean, and the slack of
a subset is the ambient norm less the subset's own total. -/

/-- **THE CO-WEIGHTED TOTAL IS THE AMBIENT SQUARE NORM.**  `(1 - t_c) h_c = z_c²/t_c`
at every label, so the co-weighted readings rebuild `Gtz.dualNormSq`. -/
theorem sum_coWeight_mul_dependencyReading (D : WeightedDesign m k) (hm : 2 ≤ m)
    (dep : Fin m → ℝ) :
    (∑ atomIndex, (1 - D.weight atomIndex) * dependencyReading D dep atomIndex)
      = dualNormSq D dep := by
  rw [dualNormSq]
  exact Finset.sum_congr rfl fun atomIndex _ =>
    (unselected_eq_coWeight_mul_reading D hm dep atomIndex).symm

/-- The weighted total of the readings is the selected side of the criterion, read at
the whole label set. -/
theorem sum_weight_mul_dependencyReading_eq (D : WeightedDesign m k) (hm : 2 ≤ m)
    (dep : Fin m → ℝ) :
    (∑ atomIndex, D.weight atomIndex * dependencyReading D dep atomIndex)
      = ∑ atomIndex, dep atomIndex ^ 2 / (1 - D.weight atomIndex) :=
  (Finset.sum_congr rfl fun atomIndex _ =>
    (selected_eq_weight_mul_reading D hm dep atomIndex)).symm

/-- **THE PLAIN TOTAL.**  The readings total the ambient square norm plus their own
`t`-weighted mean.  One line: `h_c = (1 - t_c) h_c + t_c h_c`. -/
theorem sum_dependencyReading_eq_dualNormSq_add (D : WeightedDesign m k) (hm : 2 ≤ m)
    (dep : Fin m → ℝ) :
    (∑ atomIndex, dependencyReading D dep atomIndex)
      = dualNormSq D dep
        + ∑ atomIndex, D.weight atomIndex * dependencyReading D dep atomIndex := by
  have hsplit : (∑ atomIndex, dependencyReading D dep atomIndex)
      = (∑ atomIndex, (1 - D.weight atomIndex) * dependencyReading D dep atomIndex)
        + ∑ atomIndex, D.weight atomIndex * dependencyReading D dep atomIndex := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun atomIndex _ => by ring
  rw [hsplit, sum_coWeight_mul_dependencyReading D hm dep]

/-- **THE SLACK IN THE READING.**  `Gtz.depSlack_eq_dualNormSq_sub`, renamed onto
`Gtz.dependencyReading`. -/
theorem depSlack_eq_dualNormSq_sub_dependencyReading (D : WeightedDesign m k) (hm : 2 ≤ m)
    (C : Finset (Fin m)) (dep : Fin m → ℝ) :
    depSlack D C dep
      = dualNormSq D dep - ∑ atomIndex ∈ C, dependencyReading D dep atomIndex := by
  rw [depSlack_eq_dualNormSq_sub D hm C dep]
  simp only [dependencyReading]

/-- **THE SLACK IS A STATEMENT ABOUT THE COMPLEMENT.**  Subtracting the plain total from
the ambient norm leaves the complementary readings against the weighted mean, and the
selected labels vanish from the formula. -/
theorem depSlack_eq_sum_compl_sub_weighted (D : WeightedDesign m k) (hm : 2 ≤ m)
    (C : Finset (Fin m)) (dep : Fin m → ℝ) :
    depSlack D C dep
      = (∑ atomIndex ∈ Cᶜ, dependencyReading D dep atomIndex)
        - ∑ atomIndex, D.weight atomIndex * dependencyReading D dep atomIndex := by
  classical
  have hsplit : (∑ atomIndex ∈ C, dependencyReading D dep atomIndex)
      + ∑ atomIndex ∈ Cᶜ, dependencyReading D dep atomIndex
      = ∑ atomIndex, dependencyReading D dep atomIndex :=
    Finset.sum_add_sum_compl C _
  have htotal := sum_dependencyReading_eq_dualNormSq_add D hm dep
  rw [depSlack_eq_dualNormSq_sub_dependencyReading D hm C dep]
  linarith

/-! ## Part 2 — the peak law

`∑_{c ∈ C} t_c ≤ 1 - t_d` whenever `d ∉ C`, because the weights are positive and total
one.  That single fact is the whole content. -/

/-- A subset that misses a label carries at most that label's co-weight. -/
theorem sum_weight_le_one_sub_weight_of_notMem (D : WeightedDesign m k)
    {C : Finset (Fin m)} {peak : Fin m} (hpeak : peak ∉ C) :
    (∑ atomIndex ∈ C, D.weight atomIndex) ≤ 1 - D.weight peak := by
  classical
  have hins : (∑ atomIndex ∈ insert peak C, D.weight atomIndex)
      = D.weight peak + ∑ atomIndex ∈ C, D.weight atomIndex := Finset.sum_insert hpeak
  have hsub : (∑ atomIndex ∈ insert peak C, D.weight atomIndex)
      ≤ ∑ atomIndex, D.weight atomIndex :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun atomIndex _ _ => (D.weight_pos atomIndex).le
  rw [D.weight_sum_one] at hsub
  linarith

/-- **THE PEAK LAW.**  If some label OUTSIDE `C` reads at least as high as every label
inside `C`, then `C` satisfies the domination inequality at that dependency.

No cardinality hypothesis, no rank, no size beyond two atoms.  It is the sharp form of
the campaign's directional theorem: the comparison is between the two MAXIMA and not
between every selected reading and every unselected one. -/
theorem sum_dependencyReading_le_dualNormSq_of_peak_notMem (D : WeightedDesign m k)
    (hm : 2 ≤ m) (dep : Fin m → ℝ) {C : Finset (Fin m)} {peak : Fin m} (hpeak : peak ∉ C)
    (hcap : ∀ atomIndex ∈ C,
      dependencyReading D dep atomIndex ≤ dependencyReading D dep peak) :
    (∑ atomIndex ∈ C, dependencyReading D dep atomIndex) ≤ dualNormSq D dep := by
  classical
  have hpeakNonneg := dependencyReading_nonneg D hm dep peak
  have hinner : (∑ atomIndex ∈ C, D.weight atomIndex * dependencyReading D dep atomIndex)
      ≤ (1 - D.weight peak) * dependencyReading D dep peak := by
    calc (∑ atomIndex ∈ C, D.weight atomIndex * dependencyReading D dep atomIndex)
        ≤ ∑ atomIndex ∈ C, D.weight atomIndex * dependencyReading D dep peak :=
          Finset.sum_le_sum fun atomIndex hmem =>
            mul_le_mul_of_nonneg_left (hcap atomIndex hmem) (D.weight_pos atomIndex).le
      _ = (∑ atomIndex ∈ C, D.weight atomIndex) * dependencyReading D dep peak := by
          rw [Finset.sum_mul]
      _ ≤ (1 - D.weight peak) * dependencyReading D dep peak :=
          mul_le_mul_of_nonneg_right (sum_weight_le_one_sub_weight_of_notMem D hpeak)
            hpeakNonneg
  have houter : (∑ atomIndex ∈ C, (1 - D.weight atomIndex) * dependencyReading D dep atomIndex)
        + (1 - D.weight peak) * dependencyReading D dep peak
      ≤ dualNormSq D dep := by
    have hins : (∑ atomIndex ∈ insert peak C,
          (1 - D.weight atomIndex) * dependencyReading D dep atomIndex)
        = (1 - D.weight peak) * dependencyReading D dep peak
          + ∑ atomIndex ∈ C, (1 - D.weight atomIndex) * dependencyReading D dep atomIndex :=
      Finset.sum_insert hpeak
    have hsub : (∑ atomIndex ∈ insert peak C,
          (1 - D.weight atomIndex) * dependencyReading D dep atomIndex)
        ≤ ∑ atomIndex, (1 - D.weight atomIndex) * dependencyReading D dep atomIndex :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun atomIndex _ _ =>
        mul_nonneg (by linarith [weight_lt_one D hm atomIndex])
          (dependencyReading_nonneg D hm dep atomIndex)
    rw [sum_coWeight_mul_dependencyReading D hm dep] at hsub
    linarith
  have hexpand : (∑ atomIndex ∈ C, dependencyReading D dep atomIndex)
      = (∑ atomIndex ∈ C, (1 - D.weight atomIndex) * dependencyReading D dep atomIndex)
        + ∑ atomIndex ∈ C, D.weight atomIndex * dependencyReading D dep atomIndex := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun atomIndex _ => by ring
  linarith

/-- **THE PEAK LAW SUBSUMES THE DIRECTIONAL THEOREM.**  `Gtz.IsLowerFor` compares every
selected reading with every unselected one; the peak law needs only a single outside
label of maximal reading, which a lower subset supplies as soon as something is outside. -/
theorem sum_dependencyReading_le_dualNormSq_of_isLowerFor (D : WeightedDesign m k)
    (hm : 2 ≤ m) (dep : Fin m → ℝ) {C : Finset (Fin m)} (hne : Cᶜ.Nonempty)
    (hlower : IsLowerFor (dependencyReading D dep) C) :
    (∑ atomIndex ∈ C, dependencyReading D dep atomIndex) ≤ dualNormSq D dep := by
  classical
  obtain ⟨peak, hpeakMem⟩ := hne
  exact sum_dependencyReading_le_dualNormSq_of_peak_notMem D hm dep
    (Finset.mem_compl.mp hpeakMem)
    fun atomIndex hmem => hlower atomIndex hmem peak (Finset.mem_compl.mp hpeakMem)

/-- The peak law as a nonnegative slack. -/
theorem depSlack_nonneg_of_peak_notMem (D : WeightedDesign m k) (hm : 2 ≤ m)
    (dep : Fin m → ℝ) {C : Finset (Fin m)} {peak : Fin m} (hpeak : peak ∉ C)
    (hcap : ∀ atomIndex ∈ C,
      dependencyReading D dep atomIndex ≤ dependencyReading D dep peak) :
    0 ≤ depSlack D C dep := by
  rw [depSlack_eq_dualNormSq_sub_dependencyReading D hm C dep]
  linarith [sum_dependencyReading_le_dualNormSq_of_peak_notMem D hm dep hpeak hcap]

/-- **A UNIFORMLY PEAK-FREE SUBSET DOMINATES.**  If at every dependency some label
outside `C` reads at least as high as every label inside, `C` dominates. -/
theorem dominates_of_forall_peak_notMem (D : WeightedDesign m k) (hm : 2 ≤ m)
    (pick : Fin k → Fin m) (hinj : Function.Injective pick)
    (hpeak : ∀ dep : Fin m → ℝ, (∑ index, dep index • D.atom index) = 0 →
      ∃ peak, peak ∉ Finset.image pick Finset.univ
        ∧ ∀ atomIndex ∈ Finset.image pick Finset.univ,
            dependencyReading D dep atomIndex ≤ dependencyReading D dep peak) :
    Dominates D (Finset.image pick Finset.univ) := by
  classical
  rw [dominates_iff_depSlack_nonneg D hm pick hinj]
  intro dep hdep
  obtain ⟨peak, hout, hcap⟩ := hpeak dep hdep
  exact depSlack_nonneg_of_peak_notMem D hm dep hout hcap

/-- **A FAILING SUBSET CARRIES A PEAK.**  If the readings of `C` overshoot the ambient
square norm at a dependency, then some label of maximal reading lies INSIDE `C`. -/
theorem exists_peak_mem_of_dualNormSq_lt (D : WeightedDesign m k) (hm : 2 ≤ m)
    (dep : Fin m → ℝ) {C : Finset (Fin m)}
    (hfail : dualNormSq D dep < ∑ atomIndex ∈ C, dependencyReading D dep atomIndex) :
    ∃ peak ∈ C, ∀ atomIndex, dependencyReading D dep atomIndex ≤ dependencyReading D dep peak := by
  classical
  have hnonempty : (Finset.univ : Finset (Fin m)).Nonempty := by
    refine ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨peak, -, hmax⟩ :=
    Finset.exists_max_image Finset.univ (dependencyReading D dep) hnonempty
  refine ⟨peak, ?_, fun atomIndex => hmax atomIndex (Finset.mem_univ atomIndex)⟩
  by_contra hout
  exact absurd (sum_dependencyReading_le_dualNormSq_of_peak_notMem D hm dep hout
    fun atomIndex _ => hmax atomIndex (Finset.mem_univ atomIndex)) (not_le.mpr hfail)

/-! ## Part 3 — the complement-sum law

The peak law applied to the whole label set less its own peak says
`∑_{c ≠ d} h_c ≤ dualNormSq`.  Subtracting that from a failure leaves one label of `C`
outweighing the whole complement. -/

/-- **THE CO-PEAK TOTAL.**  Dropping a label of maximal reading leaves a total at most the
ambient square norm.  The peak law at the co-singleton. -/
theorem sum_erase_dependencyReading_le_dualNormSq (D : WeightedDesign m k) (hm : 2 ≤ m)
    (dep : Fin m → ℝ) {peak : Fin m}
    (hmax : ∀ atomIndex, dependencyReading D dep atomIndex ≤ dependencyReading D dep peak) :
    (∑ atomIndex ∈ Finset.univ.erase peak, dependencyReading D dep atomIndex)
      ≤ dualNormSq D dep :=
  sum_dependencyReading_le_dualNormSq_of_peak_notMem D hm dep
    (Finset.notMem_erase peak Finset.univ) fun atomIndex _ => hmax atomIndex

/-- **THE COMPLEMENT-SUM LAW.**  A subset that fails at a dependency carries a label whose
reading exceeds the TOTAL of every reading outside the subset. -/
theorem exists_dependencyReading_gt_sum_compl_of_dualNormSq_lt (D : WeightedDesign m k)
    (hm : 2 ≤ m) (dep : Fin m → ℝ) {C : Finset (Fin m)}
    (hfail : dualNormSq D dep < ∑ atomIndex ∈ C, dependencyReading D dep atomIndex) :
    ∃ peak ∈ C,
      (∑ atomIndex ∈ Cᶜ, dependencyReading D dep atomIndex)
        < dependencyReading D dep peak := by
  classical
  obtain ⟨peak, hmem, hmax⟩ := exists_peak_mem_of_dualNormSq_lt D hm dep hfail
  refine ⟨peak, hmem, ?_⟩
  have hpeel : dependencyReading D dep peak
      + ∑ atomIndex ∈ Finset.univ.erase peak, dependencyReading D dep atomIndex
      = ∑ atomIndex, dependencyReading D dep atomIndex :=
    Finset.add_sum_erase _ (dependencyReading D dep) (Finset.mem_univ peak)
  have hsplit : (∑ atomIndex ∈ C, dependencyReading D dep atomIndex)
      + ∑ atomIndex ∈ Cᶜ, dependencyReading D dep atomIndex
      = ∑ atomIndex, dependencyReading D dep atomIndex :=
    Finset.sum_add_sum_compl C _
  have herase := sum_erase_dependencyReading_le_dualNormSq D hm dep hmax
  linarith

/-- **THE COMPLEMENT-SUM CRITERION.**  If every selected label's reading is capped by the
total of the unselected readings at every dependency, `C` DOMINATES.

`|C|` scalar conditions on the dependency space, with no determinant, no bracket and no
chart.  At `(6,3)` it is three conditions per triple. -/
theorem dominates_of_forall_dependencyReading_le_sum_compl (D : WeightedDesign m k)
    (hm : 2 ≤ m) (pick : Fin k → Fin m) (hinj : Function.Injective pick)
    (hcap : ∀ dep : Fin m → ℝ, (∑ index, dep index • D.atom index) = 0 →
      ∀ atomIndex ∈ Finset.image pick Finset.univ,
        dependencyReading D dep atomIndex
          ≤ ∑ other ∈ (Finset.image pick Finset.univ)ᶜ, dependencyReading D dep other) :
    Dominates D (Finset.image pick Finset.univ) := by
  classical
  rw [dominates_iff_depSlack_nonneg D hm pick hinj]
  intro dep hdep
  rw [depSlack_eq_dualNormSq_sub_dependencyReading D hm _ dep, sub_nonneg]
  by_contra hcon
  push Not at hcon
  obtain ⟨peak, hmem, hgt⟩ :=
    exists_dependencyReading_gt_sum_compl_of_dualNormSq_lt D hm dep hcon
  exact absurd (hcap dep hdep peak hmem) (not_le.mpr hgt)

/-! ## Part 4 — the complement criterion and the level law

Moving the selected side across leaves an inequality whose left side does not mention the
selection at all. -/

/-- **DOMINATION IS A FLOOR ON THE COMPLEMENT.**  A `k`-subset dominates exactly when the
readings of its complement always total at least the `t`-weighted MEAN of all `m`
readings. -/
theorem dominates_iff_sum_weight_mul_dependencyReading_le_sum_compl (D : WeightedDesign m k)
    (hm : 2 ≤ m) (pick : Fin k → Fin m) (hinj : Function.Injective pick) :
    Dominates D (Finset.image pick Finset.univ)
      ↔ ∀ dep : Fin m → ℝ, (∑ index, dep index • D.atom index) = 0 →
          (∑ atomIndex, D.weight atomIndex * dependencyReading D dep atomIndex)
            ≤ ∑ atomIndex ∈ (Finset.image pick Finset.univ)ᶜ,
                dependencyReading D dep atomIndex := by
  classical
  rw [dominates_iff_depSlack_nonneg D hm pick hinj]
  refine forall_congr' fun dep => forall_congr' fun _ => ?_
  rw [depSlack_eq_sum_compl_sub_weighted D hm _ dep, sub_nonneg]

/-- **THE LEVEL LAW.**  One number `β` that caps the weighted mean from above and floors
the complementary total from below forces domination.  The two hypotheses never meet the
selected labels. -/
theorem dominates_of_level_cap_of_level_floor (D : WeightedDesign m k) (hm : 2 ≤ m)
    (pick : Fin k → Fin m) (hinj : Function.Injective pick) (level : ℝ)
    (hcap : ∀ dep : Fin m → ℝ, (∑ index, dep index • D.atom index) = 0 →
      (∑ atomIndex, D.weight atomIndex * dependencyReading D dep atomIndex)
        ≤ level * dualNormSq D dep)
    (hfloor : ∀ dep : Fin m → ℝ, (∑ index, dep index • D.atom index) = 0 →
      level * dualNormSq D dep
        ≤ ∑ atomIndex ∈ (Finset.image pick Finset.univ)ᶜ, dependencyReading D dep atomIndex) :
    Dominates D (Finset.image pick Finset.univ) := by
  rw [dominates_iff_sum_weight_mul_dependencyReading_le_sum_compl D hm pick hinj]
  intro dep hdep
  exact le_trans (hcap dep hdep) (hfloor dep hdep)

/-! ### The atom cap supplies the level

`Gtz.sq_le_weight_mul_coShare_mul_dualNormSq` is the landed statement that every
coordinate of a dependency is priced by its own co-share.  Divided by the pair mass it
becomes a cap on the READING, and summing against the weights caps the weighted mean by a
single design invariant. -/

/-- **THE ATOM CAP, IN THE READING.**  Every reading is at most its label's dual ratio
times the ambient square norm. -/
theorem dependencyReading_le_dualRatio_mul_dualNormSq (D : WeightedDesign m k) (hm : 2 ≤ m)
    {dep : Fin m → ℝ} (hdep : (∑ index, dep index • D.atom index) = 0) (atomIndex : Fin m) :
    dependencyReading D dep atomIndex ≤ dualRatio D atomIndex * dualNormSq D dep := by
  have hw := D.weight_pos atomIndex
  have hco : (0 : ℝ) < 1 - D.weight atomIndex := by linarith [weight_lt_one D hm atomIndex]
  have hcap := sq_le_weight_mul_coShare_mul_dualNormSq D atomIndex hdep
  rw [dependencyReading, div_le_iff₀ (by positivity : (0:ℝ) < D.weight atomIndex * (1 - D.weight atomIndex))]
  have hexpand : dualRatio D atomIndex * dualNormSq D dep
        * (D.weight atomIndex * (1 - D.weight atomIndex))
      = D.weight atomIndex * (1 - shareOf D atomIndex) * dualNormSq D dep := by
    rw [dualRatio]
    field_simp
    try ring
  rw [hexpand]
  exact hcap

/-- **THE LEVEL OF A DESIGN**: the `t`-weighted total of the dual ratios.  It is the trace
of the weighted form the criterion compares against, and it is the number the atom cap
delivers. -/
noncomputable def weightedDualRatio (D : WeightedDesign m k) : ℝ :=
  ∑ atomIndex, D.weight atomIndex * dualRatio D atomIndex

/-- **THE CAP AT THE DESIGN'S OWN LEVEL.**  Summing the atom cap against the weights. -/
theorem sum_weight_mul_dependencyReading_le (D : WeightedDesign m k) (hm : 2 ≤ m)
    {dep : Fin m → ℝ} (hdep : (∑ index, dep index • D.atom index) = 0) :
    (∑ atomIndex, D.weight atomIndex * dependencyReading D dep atomIndex)
      ≤ weightedDualRatio D * dualNormSq D dep := by
  rw [weightedDualRatio, Finset.sum_mul]
  refine Finset.sum_le_sum fun atomIndex _ => ?_
  have hstep := dependencyReading_le_dualRatio_mul_dualNormSq D hm hdep atomIndex
  calc D.weight atomIndex * dependencyReading D dep atomIndex
      ≤ D.weight atomIndex * (dualRatio D atomIndex * dualNormSq D dep) :=
        mul_le_mul_of_nonneg_left hstep (D.weight_pos atomIndex).le
    _ = D.weight atomIndex * dualRatio D atomIndex * dualNormSq D dep := by ring

/-- **THE LEVEL IS BELOW ONE AT AN ALL-HEAVY DESIGN.**  Heaviness is exactly
`dualRatio_c < 1`, and the weights total one. -/
theorem weightedDualRatio_lt_one_of_allHeavy (D : WeightedDesign m k) (hm : 2 ≤ m)
    (hheavy : AllHeavy D) : weightedDualRatio D < 1 := by
  classical
  have hnonempty : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hterm : ∀ atomIndex ∈ (Finset.univ : Finset (Fin m)),
      D.weight atomIndex * dualRatio D atomIndex < D.weight atomIndex := by
    intro atomIndex _
    have hratio := (dualRatio_lt_one_iff_one_lt_leverage D hm atomIndex).mpr (hheavy atomIndex)
    nlinarith [D.weight_pos atomIndex, hratio]
  have hstep := Finset.sum_lt_sum_of_nonempty hnonempty hterm
  rw [D.weight_sum_one] at hstep
  exact hstep

theorem weightedDualRatio_nonneg (D : WeightedDesign m k) (hm : 2 ≤ m) :
    0 ≤ weightedDualRatio D :=
  Finset.sum_nonneg fun atomIndex _ =>
    mul_nonneg (D.weight_pos atomIndex).le (dualRatio_nonneg D hm atomIndex)

/-- **THE LEVEL LAW AT THE DESIGN'S OWN LEVEL.**  A `k`-subset whose complementary
readings never fall below `weightedDualRatio D` times the ambient square norm DOMINATES.
The hypothesis mentions only the `m - k` unselected labels. -/
theorem dominates_of_weightedDualRatio_le_sum_compl (D : WeightedDesign m k) (hm : 2 ≤ m)
    (pick : Fin k → Fin m) (hinj : Function.Injective pick)
    (hfloor : ∀ dep : Fin m → ℝ, (∑ index, dep index • D.atom index) = 0 →
      weightedDualRatio D * dualNormSq D dep
        ≤ ∑ atomIndex ∈ (Finset.image pick Finset.univ)ᶜ, dependencyReading D dep atomIndex) :
    Dominates D (Finset.image pick Finset.univ) :=
  dominates_of_level_cap_of_level_floor D hm pick hinj (weightedDualRatio D)
    (fun _ hdep => sum_weight_mul_dependencyReading_le D hm hdep) hfloor

/-! ## Part 5 — the budget of an all-heavy design

`Gtz.depBudget` is the criterion's form with the whole label set on each side.  In the
reading it is the ambient square norm less the weighted mean, so the atom cap prices it
and all-heaviness makes it strictly positive. -/

/-- **THE BUDGET IN THE READING.** -/
theorem depBudget_self_eq_dualNormSq_sub (D : WeightedDesign m k) (hm : 2 ≤ m)
    (dep : Fin m → ℝ) :
    depBudget D dep dep
      = dualNormSq D dep
        - ∑ atomIndex, D.weight atomIndex * dependencyReading D dep atomIndex := by
  have hweighted := sum_weight_mul_dependencyReading_eq D hm dep
  have hleft : (∑ atomIndex, dep atomIndex * dep atomIndex / D.weight atomIndex)
      = dualNormSq D dep := by
    rw [dualNormSq]
    exact Finset.sum_congr rfl fun atomIndex _ => by rw [pow_two]
  have hright : (∑ atomIndex, dep atomIndex * dep atomIndex / (1 - D.weight atomIndex))
      = ∑ atomIndex, dep atomIndex ^ 2 / (1 - D.weight atomIndex) :=
    Finset.sum_congr rfl fun atomIndex _ => by rw [pow_two]
  rw [depBudget, hleft, hright, hweighted]

/-- **THE BUDGET IS FLOORED BY THE LEVEL GAP.**  At every dependency the budget is at
least `(1 - weightedDualRatio D)` times the ambient square norm. -/
theorem depBudget_self_ge_of_dependency (D : WeightedDesign m k) (hm : 2 ≤ m)
    {dep : Fin m → ℝ} (hdep : (∑ index, dep index • D.atom index) = 0) :
    (1 - weightedDualRatio D) * dualNormSq D dep ≤ depBudget D dep dep := by
  have hcap := sum_weight_mul_dependencyReading_le D hm hdep
  rw [depBudget_self_eq_dualNormSq_sub D hm dep]
  nlinarith [hcap]

/-- **AN ALL-HEAVY DESIGN HAS A STRICTLY POSITIVE BUDGET.**  The landed
`Gtz.depBudget_self_nonneg_of_weight_le_half` asks every weight to stay below one half.
All-heaviness replaces that hypothesis, and all-heaviness is free at `(6,3)`. -/
theorem depBudget_self_pos_of_allHeavy (D : WeightedDesign m k) (hm : 2 ≤ m)
    (hheavy : AllHeavy D) {dep : Fin m → ℝ} (hne : dep ≠ 0)
    (hdep : (∑ index, dep index • D.atom index) = 0) :
    0 < depBudget D dep dep := by
  have hgap : 0 < 1 - weightedDualRatio D := by
    linarith [weightedDualRatio_lt_one_of_allHeavy D hm hheavy]
  have hnorm := dualNormSq_pos_of_ne_zero D hne
  have hfloor := depBudget_self_ge_of_dependency D hm hdep
  nlinarith [hfloor, hgap, hnorm]

/-- **A COMPLEMENTARY PAIR IS NEVER REFUSED TWICE.**  At an all-heavy design, a
dependency at which a subset is refused is a dependency at which its complement succeeds
STRICTLY.  At `size = 2·rank` both are selections, so this is a dichotomy between two
genuine `k`-subsets. -/
theorem depSlack_compl_pos_of_depSlack_nonpos_of_allHeavy (D : WeightedDesign m k)
    (hm : 2 ≤ m) (hheavy : AllHeavy D) (C : Finset (Fin m)) {dep : Fin m → ℝ}
    (hne : dep ≠ 0) (hdep : (∑ index, dep index • D.atom index) = 0)
    (hnonpos : depSlack D C dep ≤ 0) : 0 < depSlack D Cᶜ dep := by
  have hbudget := depSlack_add_depSlack_compl D C dep
  have hpos := depBudget_self_pos_of_allHeavy D hm hheavy hne hdep
  linarith

/-- **NO COMPLEMENTARY PAIR OF AN ALL-HEAVY DESIGN IS REFUSED AT ONE DEPENDENCY.** -/
theorem not_depSlack_nonpos_and_compl_of_allHeavy (D : WeightedDesign m k) (hm : 2 ≤ m)
    (hheavy : AllHeavy D) (C : Finset (Fin m)) {dep : Fin m → ℝ} (hne : dep ≠ 0)
    (hdep : (∑ index, dep index • D.atom index) = 0) :
    ¬ (depSlack D C dep ≤ 0 ∧ depSlack D Cᶜ dep ≤ 0) := by
  rintro ⟨hleft, hright⟩
  exact absurd (depSlack_compl_pos_of_depSlack_nonpos_of_allHeavy D hm hheavy C hne hdep hleft)
    (not_lt.mpr hright)

/-! ## Part 6 — two names for one function -/

/-- **`Gtz.coLeverageRatio` AND `Gtz.dualRatio` ARE THE SAME FUNCTION.**  Both are
`(1 - t_c l_c)/(1 - t_c)`, defined twice in two vocabularies: the doubled criterion of
`Gtz/Wave/PrimitiveTiePackage.lean` speaks of the first and the share-and-weight test of
`Gtz/Wave/DependencyAtomCap.lean` of the second. -/
theorem coLeverageRatio_eq_dualRatio (D : WeightedDesign m k) (atomIndex : Fin m) :
    coLeverageRatio D atomIndex = dualRatio D atomIndex := by
  rw [coLeverageRatio, coLeverageScore, dualRatio, shareOf]

/-- The level of a design is the `t`-weighted total of its CO-LEVERAGE ratios as well. -/
theorem weightedDualRatio_eq_sum_weight_mul_coLeverageRatio (D : WeightedDesign m k) :
    weightedDualRatio D = ∑ atomIndex, D.weight atomIndex * coLeverageRatio D atomIndex := by
  rw [weightedDualRatio]
  exact Finset.sum_congr rfl fun atomIndex _ => by rw [coLeverageRatio_eq_dualRatio]

/-! ## Part 7 — the `(6,3)` readings

At the residual cell a subset and its complement are both triples, so every law above
pairs the twenty tests off into ten. -/

/-- The image of a triple's own order embedding is that triple. -/
theorem image_orderEmbOfFin_univ_eq {selected : Finset (Fin m)} (hcard : selected.card = k) :
    Finset.image (selected.orderEmbOfFin hcard) Finset.univ = selected := by
  apply Finset.coe_injective
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, Finset.range_orderEmbOfFin]

/-- **THE COMPLEMENT-SUM CRITERION AT A FINSET.** -/
theorem dominates_of_forall_dependencyReading_le_sum_compl_finset (D : WeightedDesign m k)
    (hm : 2 ≤ m) {C : Finset (Fin m)} (hcard : C.card = k)
    (hcap : ∀ dep : Fin m → ℝ, (∑ index, dep index • D.atom index) = 0 →
      ∀ atomIndex ∈ C,
        dependencyReading D dep atomIndex
          ≤ ∑ other ∈ Cᶜ, dependencyReading D dep other) :
    Dominates D C := by
  have hstep := dominates_of_forall_dependencyReading_le_sum_compl D hm
    (C.orderEmbOfFin hcard) (C.orderEmbOfFin hcard).injective
    (by rw [image_orderEmbOfFin_univ_eq hcard]; exact hcap)
  rwa [image_orderEmbOfFin_univ_eq hcard] at hstep

/-- **THE LEVEL LAW AT A FINSET.** -/
theorem dominates_of_weightedDualRatio_le_sum_compl_finset (D : WeightedDesign m k)
    (hm : 2 ≤ m) {C : Finset (Fin m)} (hcard : C.card = k)
    (hfloor : ∀ dep : Fin m → ℝ, (∑ index, dep index • D.atom index) = 0 →
      weightedDualRatio D * dualNormSq D dep
        ≤ ∑ atomIndex ∈ Cᶜ, dependencyReading D dep atomIndex) :
    Dominates D C := by
  have hstep := dominates_of_weightedDualRatio_le_sum_compl D hm
    (C.orderEmbOfFin hcard) (C.orderEmbOfFin hcard).injective
    (by rw [image_orderEmbOfFin_univ_eq hcard]; exact hfloor)
  rwa [image_orderEmbOfFin_univ_eq hcard] at hstep

/-- **THE PEAK-SUPPORT CRITERION AT A FINSET.**  A subset whose complement always carries
a label of maximal reading dominates. -/
theorem dominates_of_forall_peak_notMem_finset (D : WeightedDesign m k) (hm : 2 ≤ m)
    {C : Finset (Fin m)} (hcard : C.card = k)
    (hpeak : ∀ dep : Fin m → ℝ, (∑ index, dep index • D.atom index) = 0 →
      ∃ peak ∈ Cᶜ, ∀ atomIndex ∈ C,
        dependencyReading D dep atomIndex ≤ dependencyReading D dep peak) :
    Dominates D C := by
  have hstep := dominates_of_forall_peak_notMem D hm
    (C.orderEmbOfFin hcard) (C.orderEmbOfFin hcard).injective ?_
  · rwa [image_orderEmbOfFin_univ_eq hcard] at hstep
  · rw [image_orderEmbOfFin_univ_eq hcard]
    intro dep hdep
    obtain ⟨peak, hmem, hcap⟩ := hpeak dep hdep
    exact ⟨peak, Finset.mem_compl.mp hmem, hcap⟩

/-- **THE PEAK SUPPORT DECIDES `(6,3)` WHEN IT IS SMALL.**  If three labels carry, between
them, a maximal reading at every dependency, then the complementary triple DOMINATES.

Equivalently, a `(6,3)` design with no dominating triple has FOUR labels each of which
alone attains the maximal reading of some dependency: the failing triples at one
dependency all lie in the star of one label, and three stars of `Fin 6` miss exactly the
complementary triple. -/
theorem dominates_compl_of_peak_support_sixThree (D : WeightedDesign 6 3)
    {support : Finset (Fin 6)} (hcard : support.card = 3)
    (hpeak : ∀ dep : Fin 6 → ℝ, (∑ index, dep index • D.atom index) = 0 →
      ∃ peak ∈ support, ∀ atomIndex,
        dependencyReading D dep atomIndex ≤ dependencyReading D dep peak) :
    Dominates D supportᶜ := by
  classical
  have hcompl : supportᶜ.card = 3 := by
    rw [Finset.card_compl, hcard, Fintype.card_fin]
  refine dominates_of_forall_peak_notMem_finset D (by norm_num) hcompl ?_
  intro dep hdep
  obtain ⟨peak, hmem, hmax⟩ := hpeak dep hdep
  exact ⟨peak, by rwa [compl_compl], fun atomIndex _ => hmax atomIndex⟩

/-- **THE `(6,3)` COMPLEMENT-SUM CRITERION.**  A triple each of whose three readings is
capped by the total of the other three at every dependency DOMINATES. -/
theorem dominates_triple_of_forall_dependencyReading_le_sum_compl (D : WeightedDesign 6 3)
    {C : Finset (Fin 6)} (hcard : C.card = 3)
    (hcap : ∀ dep : Fin 6 → ℝ, (∑ index, dep index • D.atom index) = 0 →
      ∀ atomIndex ∈ C,
        dependencyReading D dep atomIndex
          ≤ ∑ other ∈ Cᶜ, dependencyReading D dep other) :
    Dominates D C :=
  dominates_of_forall_dependencyReading_le_sum_compl_finset D (by norm_num) hcard hcap

/-- **THE `(6,3)` LEVEL LAW.**  A triple whose complementary triple's readings never fall
below `weightedDualRatio D · dualNormSq` DOMINATES.  At an all-heavy design the level is
strictly below one. -/
theorem dominates_triple_of_weightedDualRatio_le_sum_compl (D : WeightedDesign 6 3)
    {C : Finset (Fin 6)} (hcard : C.card = 3)
    (hfloor : ∀ dep : Fin 6 → ℝ, (∑ index, dep index • D.atom index) = 0 →
      weightedDualRatio D * dualNormSq D dep
        ≤ ∑ atomIndex ∈ Cᶜ, dependencyReading D dep atomIndex) :
    Dominates D C :=
  dominates_of_weightedDualRatio_le_sum_compl_finset D (by norm_num) hcard hfloor

/-- **THE `(6,3)` LEVEL IS BELOW ONE.**  All-heaviness is not a restriction at the residual
cell, so `weightedDualRatio D < 1` prices every design that a counterexample could be. -/
theorem weightedDualRatio_lt_one_sixThree (D : WeightedDesign 6 3) (hheavy : AllHeavy D) :
    weightedDualRatio D < 1 :=
  weightedDualRatio_lt_one_of_allHeavy D (by norm_num) hheavy

/-- **THE MAIN REDUCTION IN THE COMPLEMENT CURRENCY.**  `Gtz.GtzWeighted 6 3` follows from
producing, at every all-heavy `(6,3)` design, ONE triple whose complementary triple always
carries at least the weighted mean of the six readings. -/
theorem gtzWeighted_sixThree_of_complementFloor
    (hfloor : ∀ D : WeightedDesign 6 3, AllHeavy D →
      ∃ C : Finset (Fin 6), C.card = 3 ∧
        ∀ dep : Fin 6 → ℝ, (∑ index, dep index • D.atom index) = 0 →
          (∑ atomIndex, D.weight atomIndex * dependencyReading D dep atomIndex)
            ≤ ∑ atomIndex ∈ Cᶜ, dependencyReading D dep atomIndex) :
    GtzWeighted 6 3 := by
  refine gtzWeightedHeavy_six_three_iff_gtzWeighted_six_three.mp ?_
  intro D hheavy
  obtain ⟨C, hcard, hbound⟩ := hfloor D hheavy
  refine ⟨C, hcard, ?_⟩
  have hstep := (dominates_iff_sum_weight_mul_dependencyReading_le_sum_compl D (by norm_num)
    (C.orderEmbOfFin hcard) (C.orderEmbOfFin hcard).injective).mpr ?_
  · rwa [image_orderEmbOfFin_univ_eq hcard] at hstep
  · rw [image_orderEmbOfFin_univ_eq hcard]
    exact hbound

/-! ## Part 8 — the sharp maximum law, and the strict peak law

The peak law compares one inside maximum with one outside reading.  The proof spends only
`(max_{c ∈ C} h_c) · ∑_{c ∈ C} t_c ≤ ∑_{c ∉ C} (1 - t_c) h_c`, which is a comparison of the
inside maximum with the CO-WEIGHTED TOTAL of the outside readings.  That is strictly
sharper than the landed `Gtz.dependencyBound_of_ratio`, whose right side is the outside
MINIMUM times a weight factor.

Its margin is `∑_{e ∉ C, e ≠ d} (t_e h_d + (1 - t_e) h_e)`, so a SECOND outside label makes
the pass STRICT, and a strict pass at every nonzero dependency is strict domination.  Hence
no tie carries a peak-free selection, and at `(6,3)` the peak support of a tie has at least
FOUR labels. -/

/-- **THE SHARP MAXIMUM LAW.**  A selection passes at a dependency as soon as its own
largest reading, charged the selected weight total, is at most the CO-WEIGHTED total of the
unselected readings.  Every peak statement below is this one line. -/
theorem sum_dependencyReading_le_dualNormSq_of_max_mul_weight_le (D : WeightedDesign m k)
    (hm : 2 ≤ m) (dep : Fin m → ℝ) {C : Finset (Fin m)} {cap : ℝ}
    (hcap : ∀ atomIndex ∈ C, dependencyReading D dep atomIndex ≤ cap)
    (hbound : cap * (∑ atomIndex ∈ C, D.weight atomIndex)
      ≤ ∑ atomIndex ∈ Cᶜ, (1 - D.weight atomIndex) * dependencyReading D dep atomIndex) :
    (∑ atomIndex ∈ C, dependencyReading D dep atomIndex) ≤ dualNormSq D dep := by
  classical
  have hinner : (∑ atomIndex ∈ C, D.weight atomIndex * dependencyReading D dep atomIndex)
      ≤ cap * ∑ atomIndex ∈ C, D.weight atomIndex := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun atomIndex hmem => by
      have := hcap atomIndex hmem
      nlinarith [D.weight_pos atomIndex]
  have hsplitAll : (∑ atomIndex ∈ C, (1 - D.weight atomIndex) * dependencyReading D dep atomIndex)
      + ∑ atomIndex ∈ Cᶜ, (1 - D.weight atomIndex) * dependencyReading D dep atomIndex
      = dualNormSq D dep := by
    rw [Finset.sum_add_sum_compl C, sum_coWeight_mul_dependencyReading D hm dep]
  have hexpand : (∑ atomIndex ∈ C, dependencyReading D dep atomIndex)
      = (∑ atomIndex ∈ C, (1 - D.weight atomIndex) * dependencyReading D dep atomIndex)
        + ∑ atomIndex ∈ C, D.weight atomIndex * dependencyReading D dep atomIndex := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun atomIndex _ => by ring
  linarith

/-- A selection that misses TWO labels carries at most one minus the two weights. -/
theorem sum_weight_le_one_sub_two_weight_of_notMem (D : WeightedDesign m k)
    {C : Finset (Fin m)} {peak other : Fin m} (hpeak : peak ∉ C) (hother : other ∉ C)
    (hne : other ≠ peak) :
    (∑ atomIndex ∈ C, D.weight atomIndex) ≤ 1 - D.weight peak - D.weight other := by
  classical
  have hnotmem : other ∉ insert peak C := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨hne, hother⟩
  have hins : (∑ atomIndex ∈ insert other (insert peak C), D.weight atomIndex)
      = D.weight other + (D.weight peak + ∑ atomIndex ∈ C, D.weight atomIndex) := by
    rw [Finset.sum_insert hnotmem, Finset.sum_insert hpeak]
  have hsub : (∑ atomIndex ∈ insert other (insert peak C), D.weight atomIndex)
      ≤ ∑ atomIndex, D.weight atomIndex :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun atomIndex _ _ => (D.weight_pos atomIndex).le
  rw [D.weight_sum_one] at hsub
  linarith

/-- **THE STRICT PEAK LAW.**  When TWO labels lie outside the selection and one of them
carries a maximal reading of a NONZERO dependency, the selection beats the criterion
STRICTLY, by at least the other outside label's weight times the peak reading. -/
theorem sum_dependencyReading_lt_dualNormSq_of_peak_notMem (D : WeightedDesign m k)
    (hm : 2 ≤ m) {dep : Fin m → ℝ} (hne : dep ≠ 0) {C : Finset (Fin m)} {peak other : Fin m}
    (hpeak : peak ∉ C) (hother : other ∉ C) (hdistinct : other ≠ peak)
    (hmax : ∀ atomIndex, dependencyReading D dep atomIndex ≤ dependencyReading D dep peak) :
    (∑ atomIndex ∈ C, dependencyReading D dep atomIndex) < dualNormSq D dep := by
  classical
  -- the peak reading is strictly positive, because the dependency is not zero
  obtain ⟨live, hlive⟩ := Function.ne_iff.mp hne
  have hliveNe : dep live ≠ 0 := by simpa using hlive
  have hlivePos : 0 < dependencyReading D dep live := by
    have hco : (0 : ℝ) < 1 - D.weight live := by linarith [weight_lt_one D hm live]
    have hsq : 0 < dep live ^ 2 := by positivity
    rw [dependencyReading]
    exact div_pos hsq (mul_pos (D.weight_pos live) hco)
  have hpeakPos : 0 < dependencyReading D dep peak := lt_of_lt_of_le hlivePos (hmax live)
  -- the inside weights leave room for the other outside label
  have hweights := sum_weight_le_one_sub_two_weight_of_notMem D hpeak hother hdistinct
  have hinner : (∑ atomIndex ∈ C, D.weight atomIndex * dependencyReading D dep atomIndex)
      ≤ (1 - D.weight peak - D.weight other) * dependencyReading D dep peak := by
    calc (∑ atomIndex ∈ C, D.weight atomIndex * dependencyReading D dep atomIndex)
        ≤ ∑ atomIndex ∈ C, D.weight atomIndex * dependencyReading D dep peak :=
          Finset.sum_le_sum fun atomIndex _ =>
            mul_le_mul_of_nonneg_left (hmax atomIndex) (D.weight_pos atomIndex).le
      _ = (∑ atomIndex ∈ C, D.weight atomIndex) * dependencyReading D dep peak := by
          rw [Finset.sum_mul]
      _ ≤ (1 - D.weight peak - D.weight other) * dependencyReading D dep peak :=
          mul_le_mul_of_nonneg_right hweights hpeakPos.le
  have houter : (∑ atomIndex ∈ C, (1 - D.weight atomIndex) * dependencyReading D dep atomIndex)
        + (1 - D.weight peak) * dependencyReading D dep peak
      ≤ dualNormSq D dep := by
    have hins : (∑ atomIndex ∈ insert peak C,
          (1 - D.weight atomIndex) * dependencyReading D dep atomIndex)
        = (1 - D.weight peak) * dependencyReading D dep peak
          + ∑ atomIndex ∈ C, (1 - D.weight atomIndex) * dependencyReading D dep atomIndex :=
      Finset.sum_insert hpeak
    have hsub : (∑ atomIndex ∈ insert peak C,
          (1 - D.weight atomIndex) * dependencyReading D dep atomIndex)
        ≤ ∑ atomIndex, (1 - D.weight atomIndex) * dependencyReading D dep atomIndex :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun atomIndex _ _ =>
        mul_nonneg (by linarith [weight_lt_one D hm atomIndex])
          (dependencyReading_nonneg D hm dep atomIndex)
    rw [sum_coWeight_mul_dependencyReading D hm dep] at hsub
    linarith
  have hexpand : (∑ atomIndex ∈ C, dependencyReading D dep atomIndex)
      = (∑ atomIndex ∈ C, (1 - D.weight atomIndex) * dependencyReading D dep atomIndex)
        + ∑ atomIndex ∈ C, D.weight atomIndex * dependencyReading D dep atomIndex := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun atomIndex _ => by ring
  nlinarith [D.weight_pos other, hpeakPos]

/-- **A UNIFORMLY PEAK-FREE SUBSET DOMINATES STRICTLY** as soon as two labels lie outside
it.  So a design that carries such a subset is NOT a tie. -/
theorem posDef_gap_of_forall_peak_notMem (D : WeightedDesign m k) (hm : 2 ≤ m)
    (pick : Fin k → Fin m) (hinj : Function.Injective pick)
    (hpeak : ∀ dep : Fin m → ℝ, dep ≠ 0 → (∑ index, dep index • D.atom index) = 0 →
      ∃ peak other, peak ∉ Finset.image pick Finset.univ
        ∧ other ∉ Finset.image pick Finset.univ ∧ other ≠ peak
        ∧ ∀ atomIndex, dependencyReading D dep atomIndex ≤ dependencyReading D dep peak) :
    (subsetSum D (Finset.image pick Finset.univ) - 1).PosDef := by
  classical
  rw [posDef_gap_iff_depSlack_pos D hm pick hinj]
  intro dep hne hdep
  obtain ⟨peak, other, hpeakOut, hotherOut, hdistinct, hmax⟩ := hpeak dep hne hdep
  rw [depSlack_eq_dualNormSq_sub_dependencyReading D hm _ dep, sub_pos]
  exact sum_dependencyReading_lt_dualNormSq_of_peak_notMem D hm hne hpeakOut hotherOut
    hdistinct hmax

/-- **THE PEAK SUPPORT OF A `(6,3)` TIE HAS AT LEAST FOUR LABELS.**  If three labels carry
a maximal reading between them at every nonzero dependency, the complementary triple
dominates STRICTLY, which a tie forbids.

This is a clause on a `(6,3)` counterexample whose shape is new: a covering condition on
the dependency space, rather than a scalar, a coplanarity count or a determinant sign. -/
theorem not_isTie_of_peak_support_sixThree (D : WeightedDesign 6 3)
    {support : Finset (Fin 6)} (hcard : support.card = 3)
    (hpeak : ∀ dep : Fin 6 → ℝ, dep ≠ 0 → (∑ index, dep index • D.atom index) = 0 →
      ∃ peak ∈ support, ∀ atomIndex,
        dependencyReading D dep atomIndex ≤ dependencyReading D dep peak) :
    ¬ IsTie D := by
  classical
  intro htie
  have hcompl : supportᶜ.card = 3 := by
    rw [Finset.card_compl, hcard, Fintype.card_fin]
  refine htie.2 supportᶜ hcompl ?_
  have hstep := posDef_gap_of_forall_peak_notMem D (by norm_num)
    (supportᶜ.orderEmbOfFin hcompl) (supportᶜ.orderEmbOfFin hcompl).injective ?_
  · rwa [image_orderEmbOfFin_univ_eq hcompl] at hstep
  · rw [image_orderEmbOfFin_univ_eq hcompl]
    intro dep hne hdep
    obtain ⟨peak, hmem, hmax⟩ := hpeak dep hne hdep
    -- the support has three labels, so a second one is available outside the complement
    obtain ⟨other, hotherMem, hotherNe⟩ :
        ∃ other ∈ support, other ≠ peak := by
      by_contra hcon
      push Not at hcon
      have hsub : support ⊆ {peak} := fun label hlabel =>
        Finset.mem_singleton.mpr (hcon label hlabel)
      have := Finset.card_le_card hsub
      rw [hcard, Finset.card_singleton] at this
      omega
    refine ⟨peak, other, ?_, ?_, hotherNe, hmax⟩
    · simp only [Finset.mem_compl, not_not]; exact hmem
    · simp only [Finset.mem_compl, not_not]; exact hotherMem

/-! ## Part 9 — a second level, from the weights alone

`ν(z) = ∑_c t_c h_c` and `dualNormSq D z = ∑_c (1 - t_c) h_c` are the SAME sum against two
weightings, so any `β` with `t_c ≤ β (1 - t_c)` at every label caps one by the other.  That
level costs no atom cap and no Parseval: it is a statement about the weight simplex. -/

/-- **THE WEIGHT LEVEL.**  If `t_c ≤ β (1 - t_c)` at every label then the weighted mean of
the readings is capped by `β` times the ambient square norm, at EVERY vector — no
dependency hypothesis is used. -/
theorem sum_weight_mul_dependencyReading_le_of_weight_ratio (D : WeightedDesign m k)
    (hm : 2 ≤ m) (dep : Fin m → ℝ) {level : ℝ}
    (hratio : ∀ atomIndex : Fin m, D.weight atomIndex ≤ level * (1 - D.weight atomIndex)) :
    (∑ atomIndex, D.weight atomIndex * dependencyReading D dep atomIndex)
      ≤ level * dualNormSq D dep := by
  rw [← sum_coWeight_mul_dependencyReading D hm dep, Finset.mul_sum]
  refine Finset.sum_le_sum fun atomIndex _ => ?_
  have hread := dependencyReading_nonneg D hm dep atomIndex
  nlinarith [hratio atomIndex, hread]

/-- **A LIGHT DESIGN HAS LEVEL ONE.**  Every weight at most one half gives `t_c ≤ 1 - t_c`,
so the weight level is one and the budget of `Gtz/Wave/DependencyAtomCap.lean` is
recovered. -/
theorem sum_weight_mul_dependencyReading_le_of_weight_le_half (D : WeightedDesign m k)
    (hm : 2 ≤ m) (dep : Fin m → ℝ)
    (hhalf : ∀ atomIndex : Fin m, D.weight atomIndex ≤ 1 / 2) :
    (∑ atomIndex, D.weight atomIndex * dependencyReading D dep atomIndex)
      ≤ dualNormSq D dep := by
  have hstep := sum_weight_mul_dependencyReading_le_of_weight_ratio D hm dep
    (level := 1) fun atomIndex => by linarith [hhalf atomIndex]
  linarith

/-- **THE LEVEL LAW AT THE WEIGHT LEVEL.**  A `k`-subset whose complementary readings never
fall below `β · dualNormSq`, for a `β` that dominates every weight odds `t_c/(1 - t_c)`,
DOMINATES.  The cap side of the level law is then free of the atom cap. -/
theorem dominates_of_weight_ratio_level (D : WeightedDesign m k) (hm : 2 ≤ m)
    (pick : Fin k → Fin m) (hinj : Function.Injective pick) {level : ℝ}
    (hratio : ∀ atomIndex : Fin m, D.weight atomIndex ≤ level * (1 - D.weight atomIndex))
    (hfloor : ∀ dep : Fin m → ℝ, (∑ index, dep index • D.atom index) = 0 →
      level * dualNormSq D dep
        ≤ ∑ atomIndex ∈ (Finset.image pick Finset.univ)ᶜ, dependencyReading D dep atomIndex) :
    Dominates D (Finset.image pick Finset.univ) :=
  dominates_of_level_cap_of_level_floor D hm pick hinj level
    (fun dep _ => sum_weight_mul_dependencyReading_le_of_weight_ratio D hm dep hratio) hfloor

/-- **THE NAMED FORM OF THE UNNAMED STEP.**  `Gtz.sum_coLeverageRatio_lt_of_allHeavy` proves
`∑_c t_c s_c < 1` inside its own proof and throws it away.  It is the LEVEL of the design,
and every statement of parts 4 and 5 consumes it. -/
theorem sum_weight_mul_coLeverageRatio_lt_one_of_allHeavy (D : WeightedDesign m k)
    (hm : 2 ≤ m) (hheavy : AllHeavy D) :
    (∑ atomIndex, D.weight atomIndex * coLeverageRatio D atomIndex) < 1 := by
  rw [← weightedDualRatio_eq_sum_weight_mul_coLeverageRatio]
  exact weightedDualRatio_lt_one_of_allHeavy D hm hheavy

/-! ## Part 10 — the selected-share law

The criterion at `C` is `∑_{c ∈ C} z_c²/(1 - t_c) ≤ ∑_{c ∉ C} z_c²/t_c`.  Cap the LEFT by
the atom cap and FLOOR the right by what the selected labels cannot take from the ambient
square norm.  Writing

    `selectedLevel D C := ∑_{c ∈ C} t_c · dualRatio_c`  (the atom cap's own constant)

and calling `share` any number with `∑_{c ∈ C} z_c²/t_c ≤ share · dualNormSq D z` at every
dependency — the SELECTED SHARE of the ambient square norm — the two bounds meet at

  **`Gtz.dominates_of_selectedShare_add_selectedLevel_le_one`:**
  `share + selectedLevel D C ≤ 1`  forces  `Dominates D C` .

`share = ∑_{c ∈ C} (1 - s_c)` is always admissible, by the atom cap again
(`Gtz.sum_selected_div_weight_le_coShare_mul_dualNormSq`), and with THAT share the law is
exactly the landed `Gtz.dominates_of_sum_dualRatio_le_one`, because
`(1 - s_c) + t_c · dualRatio_c = dualRatio_c`.  The share is a TRACE and the sharp constant
is an OPERATOR NORM — the largest eigenvalue of the selected block of the co-projection —
so the law is the landed criterion with the trace of that block replaced by its top
eigenvalue.

[MEASURED, `scratchpad/selection`, corank chart, `130273` all-heavy designs: with the sharp
share the law fires at `98.877%` of designs against `54.99%` for the landed trace version,
with ZERO soundness violations over all twenty triples of every design.  Replacing the atom
cap's constant by the sharp `λ_max` of the selected weighted block raises the firing rate
to `99.958%`.  It is NOT complete: an adversarial descent is recorded in
`scratchpad/NOTES-selection.txt`.] -/

/-- **THE SELECTED LEVEL** of a subset: the `t`-weighted total of its own dual ratios.  It
is the constant the atom cap delivers on the selected side of the criterion. -/
noncomputable def selectedLevel (D : WeightedDesign m k) (C : Finset (Fin m)) : ℝ :=
  ∑ atomIndex ∈ C, D.weight atomIndex * dualRatio D atomIndex

theorem selectedLevel_le_weightedDualRatio (D : WeightedDesign m k) (hm : 2 ≤ m)
    (C : Finset (Fin m)) : selectedLevel D C ≤ weightedDualRatio D := by
  classical
  rw [selectedLevel, weightedDualRatio]
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun atomIndex _ _ =>
    mul_nonneg (D.weight_pos atomIndex).le (dualRatio_nonneg D hm atomIndex)

/-- **THE SELECTED SIDE, CAPPED.**  The atom cap on each selected label. -/
theorem sum_selected_div_coWeight_le_selectedLevel (D : WeightedDesign m k) (hm : 2 ≤ m)
    (C : Finset (Fin m)) {dep : Fin m → ℝ} (hdep : (∑ index, dep index • D.atom index) = 0) :
    (∑ atomIndex ∈ C, dep atomIndex ^ 2 / (1 - D.weight atomIndex))
      ≤ selectedLevel D C * dualNormSq D dep := by
  rw [selectedLevel, Finset.sum_mul]
  refine Finset.sum_le_sum fun atomIndex _ => ?_
  rw [selected_eq_weight_mul_reading D hm dep atomIndex]
  have hstep := dependencyReading_le_dualRatio_mul_dualNormSq D hm hdep atomIndex
  calc D.weight atomIndex * dependencyReading D dep atomIndex
      ≤ D.weight atomIndex * (dualRatio D atomIndex * dualNormSq D dep) :=
        mul_le_mul_of_nonneg_left hstep (D.weight_pos atomIndex).le
    _ = D.weight atomIndex * dualRatio D atomIndex * dualNormSq D dep := by ring

/-- **AN ADMISSIBLE SHARE, FROM THE ATOM CAP.**  The selected labels carry at most their
own CO-SHARE total of the ambient square norm.  This is the trace of the selected block of
the co-projection, and it is the crudest admissible share. -/
theorem sum_selected_div_weight_le_coShare_mul_dualNormSq (D : WeightedDesign m k)
    (hm : 2 ≤ m) (C : Finset (Fin m)) {dep : Fin m → ℝ}
    (hdep : (∑ index, dep index • D.atom index) = 0) :
    (∑ atomIndex ∈ C, dep atomIndex ^ 2 / D.weight atomIndex)
      ≤ (∑ atomIndex ∈ C, (1 - shareOf D atomIndex)) * dualNormSq D dep := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun atomIndex _ => ?_
  have hco : (0 : ℝ) < 1 - D.weight atomIndex := by linarith [weight_lt_one D hm atomIndex]
  have hstep := unselected_eq_coWeight_mul_reading D hm dep atomIndex
  have hcap := dependencyReading_le_dualRatio_mul_dualNormSq D hm hdep atomIndex
  rw [hstep]
  have hexpand : (1 - D.weight atomIndex) * (dualRatio D atomIndex * dualNormSq D dep)
      = (1 - shareOf D atomIndex) * dualNormSq D dep := by
    rw [dualRatio]
    field_simp
  calc (1 - D.weight atomIndex) * dependencyReading D dep atomIndex
      ≤ (1 - D.weight atomIndex) * (dualRatio D atomIndex * dualNormSq D dep) :=
        mul_le_mul_of_nonneg_left hcap hco.le
    _ = (1 - shareOf D atomIndex) * dualNormSq D dep := hexpand

/-- **THE SELECTED-SHARE LAW.**  If the selected labels never carry more than `share` of
the ambient square norm, and `share + selectedLevel D C ≤ 1`, then `C` DOMINATES.

The sharp `share` is the largest eigenvalue of the selected block of the co-projection; the
crude one is that block's TRACE, and with the trace the law is the landed
`Gtz.dominates_of_sum_dualRatio_le_one`. -/
theorem dominates_of_selectedShare_add_selectedLevel_le_one (D : WeightedDesign m k)
    (hm : 2 ≤ m) (pick : Fin k → Fin m) (hinj : Function.Injective pick) (share : ℝ)
    (hshare : ∀ dep : Fin m → ℝ, (∑ index, dep index • D.atom index) = 0 →
      (∑ atomIndex ∈ Finset.image pick Finset.univ, dep atomIndex ^ 2 / D.weight atomIndex)
        ≤ share * dualNormSq D dep)
    (hbudget : share + selectedLevel D (Finset.image pick Finset.univ) ≤ 1) :
    Dominates D (Finset.image pick Finset.univ) := by
  classical
  rw [dominates_iff_depSlack_nonneg D hm pick hinj]
  intro dep hdep
  set C : Finset (Fin m) := Finset.image pick Finset.univ with hC
  have hsplit : (∑ atomIndex ∈ C, dep atomIndex ^ 2 / D.weight atomIndex)
      + ∑ atomIndex ∈ Cᶜ, dep atomIndex ^ 2 / D.weight atomIndex = dualNormSq D dep := by
    rw [dualNormSq]
    exact Finset.sum_add_sum_compl C _
  have hcap := sum_selected_div_coWeight_le_selectedLevel D hm C hdep
  have hsh := hshare dep hdep
  have hnorm := dualNormSq_nonneg D dep
  rw [depSlack]
  nlinarith [hsplit, hcap, hsh, hnorm, hbudget]

/-- **THE LANDED CRITERION IS THE TRACE CASE.**  With the crude share the budget reads
`∑_{c ∈ C} dualRatio_c ≤ 1`, because `(1 - s_c) + t_c dualRatio_c = dualRatio_c`. -/
theorem selectedShare_trace_budget_eq (D : WeightedDesign m k) (hm : 2 ≤ m)
    (C : Finset (Fin m)) :
    (∑ atomIndex ∈ C, (1 - shareOf D atomIndex)) + selectedLevel D C
      = ∑ atomIndex ∈ C, dualRatio D atomIndex := by
  rw [selectedLevel, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun atomIndex _ => ?_
  have hco : (0 : ℝ) < 1 - D.weight atomIndex := by linarith [weight_lt_one D hm atomIndex]
  rw [dualRatio]
  field_simp
  ring

/-- **THE SELECTED-SHARE LAW AT A FINSET.** -/
theorem dominates_of_selectedShare_add_selectedLevel_le_one_finset (D : WeightedDesign m k)
    (hm : 2 ≤ m) {C : Finset (Fin m)} (hcard : C.card = k) (share : ℝ)
    (hshare : ∀ dep : Fin m → ℝ, (∑ index, dep index • D.atom index) = 0 →
      (∑ atomIndex ∈ C, dep atomIndex ^ 2 / D.weight atomIndex) ≤ share * dualNormSq D dep)
    (hbudget : share + selectedLevel D C ≤ 1) :
    Dominates D C := by
  have hstep := dominates_of_selectedShare_add_selectedLevel_le_one D hm
    (C.orderEmbOfFin hcard) (C.orderEmbOfFin hcard).injective share
    (by rw [image_orderEmbOfFin_univ_eq hcard]; exact hshare)
    (by rw [image_orderEmbOfFin_univ_eq hcard]; exact hbudget)
  rwa [image_orderEmbOfFin_univ_eq hcard] at hstep

/-- **`Gtz.GtzWeighted 6 3` FROM THE SELECTED SHARE.**  It suffices to produce, at every
all-heavy `(6,3)` design, one triple and one admissible share whose sum with the triple's
selected level is at most one. -/
theorem gtzWeighted_sixThree_of_selectedShare
    (hshare : ∀ D : WeightedDesign 6 3, AllHeavy D →
      ∃ (C : Finset (Fin 6)) (share : ℝ), C.card = 3
        ∧ (∀ dep : Fin 6 → ℝ, (∑ index, dep index • D.atom index) = 0 →
            (∑ atomIndex ∈ C, dep atomIndex ^ 2 / D.weight atomIndex)
              ≤ share * dualNormSq D dep)
        ∧ share + selectedLevel D C ≤ 1) :
    GtzWeighted 6 3 := by
  refine gtzWeightedHeavy_six_three_iff_gtzWeighted_six_three.mp ?_
  intro D hheavy
  obtain ⟨C, share, hcard, hbound, hbudget⟩ := hshare D hheavy
  exact ⟨C, hcard, dominates_of_selectedShare_add_selectedLevel_le_one_finset D
    (by norm_num) hcard share hbound hbudget⟩

/-! ## Part 11 — the two-share law

The criterion at `C` compares `∑_{c ∈ C} z_c²/(1 - t_c)` with `∑_{c ∉ C} z_c²/t_c`, and the
second is `dualNormSq D z` less `∑_{c ∈ C} z_c²/t_c`.  So the WHOLE criterion is a
statement about two shares of the ambient square norm that the SELECTED labels carry — one
measured at the weight and one at the co-weight:

  **`Gtz.dominates_of_two_shares`:**  if at every dependency

      `∑_{c ∈ C} z_c²/(1 - t_c) ≤ weightShare · dualNormSq D z` ,
      `∑_{c ∈ C} z_c²/t_c       ≤ coWeightShare · dualNormSq D z` ,

  and `weightShare + coWeightShare ≤ 1`, then `C` DOMINATES.

Three lines, and it is the sharpest statement of the whole family: the sharp constants are
the top eigenvalues of the two weighted blocks of the chart, and the only loss against the
exact criterion is the subadditivity of the top eigenvalue on their sum.  Every earlier law
of this module is a choice of the two shares:

* the atom cap gives `weightShare = selectedLevel D C` and
  `coWeightShare = ∑_{c ∈ C}(1 - s_c)`, and the budget is then `∑_{c ∈ C} dualRatio_c ≤ 1`
  — the landed `Gtz.dominates_of_sum_dualRatio_le_one`;
* keeping the sharp `coWeightShare` and the atom cap's `weightShare` is
  `Gtz.dominates_of_selectedShare_add_selectedLevel_le_one`;
* keeping both sharp is this law.

[MEASURED, `scratchpad/selection`, `976150` all-heavy designs of the corank chart, all
twenty triples each.  Firing rates per design: the landed light triple `14.01%`, the
selected-share law `98.87%`, the two-share law with both constants sharp `99.9594%`, and
the two-invariant law of Part 12 `99.2544%`.  ZERO soundness violations for all four.  The
UNION of the four fires at `99.99703%`, and the `29` designs of `976150` it misses have
`min_C λ_max(S_C)` between `0.797` and `0.973` — they are NOT ties, so the residual of this
family is a subadditivity loss and not the extremal stratum.] -/

/-- **THE TWO-SHARE LAW.**  A selection that carries at most `weightShare` of the ambient
square norm at the weight and at most `coWeightShare` of it at the co-weight, with the two
shares totalling at most one, DOMINATES.

This is the sharpest law of the module.  Its two constants are the top eigenvalues of the
two weighted blocks of the design's chart, and the only slack against the exact criterion
is the subadditivity of the top eigenvalue. -/
theorem dominates_of_two_shares (D : WeightedDesign m k) (hm : 2 ≤ m)
    (pick : Fin k → Fin m) (hinj : Function.Injective pick) (weightShare coWeightShare : ℝ)
    (hweight : ∀ dep : Fin m → ℝ, (∑ index, dep index • D.atom index) = 0 →
      (∑ atomIndex ∈ Finset.image pick Finset.univ,
          dep atomIndex ^ 2 / (1 - D.weight atomIndex))
        ≤ weightShare * dualNormSq D dep)
    (hcoWeight : ∀ dep : Fin m → ℝ, (∑ index, dep index • D.atom index) = 0 →
      (∑ atomIndex ∈ Finset.image pick Finset.univ, dep atomIndex ^ 2 / D.weight atomIndex)
        ≤ coWeightShare * dualNormSq D dep)
    (hbudget : weightShare + coWeightShare ≤ 1) :
    Dominates D (Finset.image pick Finset.univ) := by
  classical
  rw [dominates_iff_depSlack_nonneg D hm pick hinj]
  intro dep hdep
  set C : Finset (Fin m) := Finset.image pick Finset.univ with hC
  have hsplit : (∑ atomIndex ∈ C, dep atomIndex ^ 2 / D.weight atomIndex)
      + ∑ atomIndex ∈ Cᶜ, dep atomIndex ^ 2 / D.weight atomIndex = dualNormSq D dep := by
    rw [dualNormSq]
    exact Finset.sum_add_sum_compl C _
  have hnorm := dualNormSq_nonneg D dep
  have hw := hweight dep hdep
  have hcw := hcoWeight dep hdep
  rw [depSlack]
  nlinarith [hsplit, hw, hcw, hnorm, hbudget]

/-- **THE TWO-SHARE LAW AT A FINSET.** -/
theorem dominates_of_two_shares_finset (D : WeightedDesign m k) (hm : 2 ≤ m)
    {C : Finset (Fin m)} (hcard : C.card = k) (weightShare coWeightShare : ℝ)
    (hweight : ∀ dep : Fin m → ℝ, (∑ index, dep index • D.atom index) = 0 →
      (∑ atomIndex ∈ C, dep atomIndex ^ 2 / (1 - D.weight atomIndex))
        ≤ weightShare * dualNormSq D dep)
    (hcoWeight : ∀ dep : Fin m → ℝ, (∑ index, dep index • D.atom index) = 0 →
      (∑ atomIndex ∈ C, dep atomIndex ^ 2 / D.weight atomIndex)
        ≤ coWeightShare * dualNormSq D dep)
    (hbudget : weightShare + coWeightShare ≤ 1) :
    Dominates D C := by
  have hstep := dominates_of_two_shares D hm (C.orderEmbOfFin hcard)
    (C.orderEmbOfFin hcard).injective weightShare coWeightShare
    (by rw [image_orderEmbOfFin_univ_eq hcard]; exact hweight)
    (by rw [image_orderEmbOfFin_univ_eq hcard]; exact hcoWeight)
    hbudget
  rwa [image_orderEmbOfFin_univ_eq hcard] at hstep

/-- **THE LANDED LIGHT-TRIPLE CRITERION IS THE ATOM CAP ON BOTH SHARES.**  Feeding the atom
cap to each side of the two-share law returns `∑_{c ∈ C} dualRatio_c ≤ 1`, which is
`Gtz.dominates_of_sum_dualRatio_le_one`.  So the whole family above is one law with two
constants, and the landed criterion is its crudest instance. -/
theorem dominates_of_sum_dualRatio_le_one_via_two_shares (D : WeightedDesign m k)
    (hm : 2 ≤ m) (pick : Fin k → Fin m) (hinj : Function.Injective pick)
    (hsum : (∑ atomIndex ∈ Finset.image pick Finset.univ, dualRatio D atomIndex) ≤ 1) :
    Dominates D (Finset.image pick Finset.univ) := by
  classical
  set C : Finset (Fin m) := Finset.image pick Finset.univ with hC
  refine dominates_of_two_shares D hm pick hinj (selectedLevel D C)
    (∑ atomIndex ∈ C, (1 - shareOf D atomIndex))
    (fun dep hdep => sum_selected_div_coWeight_le_selectedLevel D hm C hdep)
    (fun dep hdep => sum_selected_div_weight_le_coShare_mul_dualNormSq D hm C hdep) ?_
  have hbudget := selectedShare_trace_budget_eq D hm C
  linarith

/-- **`Gtz.GtzWeighted 6 3` FROM THE TWO SHARES.**  It suffices to produce, at every
all-heavy `(6,3)` design, one triple and two admissible shares totalling at most one. -/
theorem gtzWeighted_sixThree_of_two_shares
    (hshare : ∀ D : WeightedDesign 6 3, AllHeavy D →
      ∃ (C : Finset (Fin 6)) (weightShare coWeightShare : ℝ), C.card = 3
        ∧ (∀ dep : Fin 6 → ℝ, (∑ index, dep index • D.atom index) = 0 →
            (∑ atomIndex ∈ C, dep atomIndex ^ 2 / (1 - D.weight atomIndex))
              ≤ weightShare * dualNormSq D dep)
        ∧ (∀ dep : Fin 6 → ℝ, (∑ index, dep index • D.atom index) = 0 →
            (∑ atomIndex ∈ C, dep atomIndex ^ 2 / D.weight atomIndex)
              ≤ coWeightShare * dualNormSq D dep)
        ∧ weightShare + coWeightShare ≤ 1) :
    GtzWeighted 6 3 := by
  refine gtzWeightedHeavy_six_three_iff_gtzWeighted_six_three.mp ?_
  intro D hheavy
  obtain ⟨C, wS, cS, hcard, hw, hc, hb⟩ := hshare D hheavy
  exact ⟨C, hcard, dominates_of_two_shares_finset D (by norm_num) hcard wS cS hw hc hb⟩

end Gtz
