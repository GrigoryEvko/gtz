/-
# The complementary sandwich — two floors decide a pair, and one of them is free

At `m = 2k` a subset and its complement are BOTH selections, so the twenty tests of the
residual cell `(6,3)` pair off into ten.  This module turns that pairing into a law.

The landed pair identity `Gtz.depSlack_add_depSlack_compl` reads

  `depSlack D C dep  +  depSlack D Cᶜ dep  =  depBudget D dep dep` ,

with a right side that does not mention `C` at all.  At an all-heavy design the budget is
NONNEGATIVE at every dependency (`Gtz.depBudget_self_ge_of_dependency` against
`Gtz.weightedDualRatio_lt_one_of_allHeavy`).  So the two slacks of a complementary pair
are two functions on the dependency space that always total a nonnegative quantity.

**THE TWO-FLOOR LAW** (`Gtz.dominates_or_dominates_compl_of_floors`).  Suppose two real
numbers `α` and `β` floor the two slacks against the budget,

  `α · depBudget D dep dep ≤ depSlack D C dep`   and
  `β · depBudget D dep dep ≤ depSlack D Cᶜ dep` ,

at every dependency, and suppose `0 ≤ α + β`.  Then `C` dominates or `Cᶜ` does.

The proof is three lines.  From `0 ≤ α + β` at least one of the two numbers is
nonnegative, and a nonnegative floor against a nonnegative budget is a nonnegative slack,
which is exactly domination by `Gtz.dominates_iff_depSlack_nonneg`.  **No eigenvalue, no
matrix, no spectral theorem appears anywhere.**

What the law buys is a change of unknown.  The selection problem asks for a SUBSET that
works at every dependency.  The two-floor law asks instead for a subset together with TWO
REAL NUMBERS whose sum is nonnegative — and the floors themselves are one-sided
inequalities between two quadratic forms, the shape every landed cap already produces.
Neither floor has to be nonnegative on its own: one side may be violated by exactly as
much as the other side has to spare.  That slack between the two sides is the whole
content, and it is what every earlier law threw away by testing the twenty triples one at
a time.

Three consequences are recorded here.

* **The sandwich form** (`Gtz.dominates_or_dominates_compl_of_sandwich`).  A single
  two-sided band on ONE side of the pair, `low · budget ≤ depSlack C ≤ high · budget` with
  `high ≤ low + 1`, already decides the pair: the pair identity converts the upper bound
  on `C` into the lower bound `(1 - high)` on `Cᶜ`.  A band of width one is enough.

* **The half-band form** (`Gtz.dominates_or_dominates_compl_of_half_band`).  If the slack
  of `C` stays within HALF the budget of some fixed multiple `mid` of the budget, the pair
  is decided.  One centred inequality, one free constant.

* **The levels never sum above one** (`Gtz.floorSum_le_one_of_floors`).  Adding the two
  floors and using the pair identity caps `α + β` by one at any nonzero dependency.  So
  the admissible window for `α + β` is exactly `[0, 1]`: the law asks for the left end and
  the truth is bounded by the right end.

Part 5 supplies floors from the landed atom cap and settles what they can do: the atom-cap
floors satisfy the two-floor hypothesis only when one side of the pair already has
co-leverage total at most one (`Gtz.sum_dualRatio_le_one_of_atomCapFloors`), which is the
trace rung.  And at `(6,3)` the trace rung can fire for AT MOST ONE triple of each
complementary pair (`Gtz.not_sum_dualRatio_le_one_both_sixThree`), because the co-leverage
ratios of a pair total at least the corank three, which is more than two.  So the atom cap
is exhausted, and the floors that remain to be found are the ones the cap cannot see.
-/
import Gtz.Wave.PeakSelectionLaw

namespace Gtz

open Finset

variable {m k : ℕ}

/-! ## Part 1 — the pair form

`Gtz.depBudget D dep dep` is the ambient square norm less the weighted mean of the
readings.  In the kernel chart it is the quadratic form of `1 - M`, the one quantity of a
complementary pair that does not mention which side is selected. -/

/-- **THE BUDGET IS NONNEGATIVE AT AN ALL-HEAVY DESIGN.**  The landed
`Gtz.depBudget_self_pos_of_allHeavy` needs a nonzero dependency for strictness.  Dropping
strictness drops that hypothesis, and the nonnegative form is what every floor below is
multiplied by. -/
theorem depBudget_self_nonneg_of_allHeavy (D : WeightedDesign m k) (hm : 2 ≤ m)
    (hheavy : AllHeavy D) {dep : Fin m → ℝ}
    (hdep : (∑ index, dep index • D.atom index) = 0) :
    0 ≤ depBudget D dep dep := by
  have hgap : 0 < 1 - weightedDualRatio D := by
    linarith [weightedDualRatio_lt_one_of_allHeavy D hm hheavy]
  have hfloor := depBudget_self_ge_of_dependency D hm hdep
  have hnorm := dualNormSq_nonneg D dep
  nlinarith

/-- **THE BUDGET NEVER EXCEEDS THE AMBIENT SQUARE NORM.**  It is that norm less a
nonnegative weighted total. -/
theorem depBudget_self_le_dualNormSq (D : WeightedDesign m k) (hm : 2 ≤ m)
    (dep : Fin m → ℝ) : depBudget D dep dep ≤ dualNormSq D dep := by
  rw [depBudget_self_eq_dualNormSq_sub D hm dep]
  have hnonneg : 0 ≤ ∑ atomIndex, D.weight atomIndex * dependencyReading D dep atomIndex :=
    Finset.sum_nonneg fun atomIndex _ =>
      mul_nonneg (D.weight_pos atomIndex).le (dependencyReading_nonneg D hm dep atomIndex)
  linarith

/-! The pair identity solved for the other side is the landed
`Gtz.depSlack_compl_eq_sub`, and it is what turns an upper bound on one side of a
complementary pair into a lower bound on the other. -/

/-- **DOMINATION IN THE SLACK, ON A SUBSET RATHER THAN AN IMAGE.**  The landed criterion
`Gtz.dominates_iff_depSlack_nonneg` is stated for the image of an injection.  Every
`k`-subset is such an image through its own order embedding. -/
theorem dominates_iff_depSlack_nonneg_finset (D : WeightedDesign m k) (hm : 2 ≤ m)
    (C : Finset (Fin m)) (hcard : C.card = k) :
    Dominates D C ↔ ∀ dep : Fin m → ℝ, (∑ index, dep index • D.atom index) = 0 →
      0 ≤ depSlack D C dep := by
  have hstep := dominates_iff_depSlack_nonneg D hm (C.orderEmbOfFin hcard)
    (C.orderEmbOfFin hcard).injective
  rwa [image_orderEmbOfFin_univ_eq hcard] at hstep

/-- **THE STRICT GAP IN THE SLACK, ON A SUBSET.** -/
theorem posDef_gap_iff_depSlack_pos_finset (D : WeightedDesign m k) (hm : 2 ≤ m)
    (C : Finset (Fin m)) (hcard : C.card = k) :
    (subsetSum D C - 1).PosDef ↔ ∀ dep : Fin m → ℝ, dep ≠ 0 →
      (∑ index, dep index • D.atom index) = 0 → 0 < depSlack D C dep := by
  have hstep := posDef_gap_iff_depSlack_pos D hm (C.orderEmbOfFin hcard)
    (C.orderEmbOfFin hcard).injective
  rwa [image_orderEmbOfFin_univ_eq hcard] at hstep

/-! ## Part 2 — the two-floor law -/

/-- **A NONNEGATIVE FLOOR IS DOMINATION.**  One half of the law, isolated: a floor whose
level is nonnegative forces a nonnegative slack, because the budget is nonnegative. -/
theorem dominates_of_nonneg_floor (D : WeightedDesign m k) (hm : 2 ≤ m)
    (hheavy : AllHeavy D) (C : Finset (Fin m)) (hcard : C.card = k) (floorLevel : ℝ)
    (hfloorNonneg : 0 ≤ floorLevel)
    (hfloor : ∀ dep : Fin m → ℝ, (∑ index, dep index • D.atom index) = 0 →
      floorLevel * depBudget D dep dep ≤ depSlack D C dep) :
    Dominates D C := by
  rw [dominates_iff_depSlack_nonneg_finset D hm C hcard]
  intro dep hdep
  have hbudget := depBudget_self_nonneg_of_allHeavy D hm hheavy hdep
  have hstep := hfloor dep hdep
  nlinarith

/-- **THE TWO-FLOOR LAW.**  Two levels that floor the two slacks of a complementary pair
against the common budget, and whose SUM is nonnegative, decide the pair.

Neither level has to be nonnegative on its own.  This is the whole point: the law lets one
side of the pair be violated by exactly as much as the other side has to spare, and that
is the slack every test of a single subset discards. -/
theorem dominates_or_dominates_compl_of_floors (D : WeightedDesign m k) (hm : 2 ≤ m)
    (hheavy : AllHeavy D) (C : Finset (Fin m)) (hcard : C.card = k) (hcardCompl : Cᶜ.card = k)
    (selectedFloor complementFloor : ℝ)
    (hfloorSum : 0 ≤ selectedFloor + complementFloor)
    (hselected : ∀ dep : Fin m → ℝ, (∑ index, dep index • D.atom index) = 0 →
      selectedFloor * depBudget D dep dep ≤ depSlack D C dep)
    (hcomplement : ∀ dep : Fin m → ℝ, (∑ index, dep index • D.atom index) = 0 →
      complementFloor * depBudget D dep dep ≤ depSlack D Cᶜ dep) :
    Dominates D C ∨ Dominates D Cᶜ := by
  rcases le_or_gt 0 selectedFloor with hnonneg | hneg
  · exact Or.inl (dominates_of_nonneg_floor D hm hheavy C hcard selectedFloor hnonneg hselected)
  · refine Or.inr (dominates_of_nonneg_floor D hm hheavy Cᶜ hcardCompl complementFloor
      (by linarith) hcomplement)

/-- **THE SANDWICH FORM.**  A band of width at most one on ONE side of the pair decides
the pair.  The pair identity turns the upper bound on the selected side into a lower bound
on the complementary side, at the shifted level `1 - high`. -/
theorem dominates_or_dominates_compl_of_sandwich (D : WeightedDesign m k) (hm : 2 ≤ m)
    (hheavy : AllHeavy D) (C : Finset (Fin m)) (hcard : C.card = k) (hcardCompl : Cᶜ.card = k)
    (low high : ℝ) (hband : high ≤ low + 1)
    (hlow : ∀ dep : Fin m → ℝ, (∑ index, dep index • D.atom index) = 0 →
      low * depBudget D dep dep ≤ depSlack D C dep)
    (hhigh : ∀ dep : Fin m → ℝ, (∑ index, dep index • D.atom index) = 0 →
      depSlack D C dep ≤ high * depBudget D dep dep) :
    Dominates D C ∨ Dominates D Cᶜ := by
  refine dominates_or_dominates_compl_of_floors D hm hheavy C hcard hcardCompl
    low (1 - high) (by linarith) hlow ?_
  intro dep hdep
  have hid := depSlack_compl_eq_sub D C dep
  have hstep := hhigh dep hdep
  linarith

/-- **THE HALF-BAND FORM.**  If the slack of the selected side stays within HALF the
budget of some fixed multiple of the budget, the pair is decided.  One centred inequality
and one free constant. -/
theorem dominates_or_dominates_compl_of_half_band (D : WeightedDesign m k) (hm : 2 ≤ m)
    (hheavy : AllHeavy D) (C : Finset (Fin m)) (hcard : C.card = k) (hcardCompl : Cᶜ.card = k)
    (mid : ℝ)
    (hband : ∀ dep : Fin m → ℝ, (∑ index, dep index • D.atom index) = 0 →
      |depSlack D C dep - mid * depBudget D dep dep| ≤ depBudget D dep dep / 2) :
    Dominates D C ∨ Dominates D Cᶜ := by
  refine dominates_or_dominates_compl_of_sandwich D hm hheavy C hcard hcardCompl
    (mid - 1 / 2) (mid + 1 / 2) (by linarith) ?_ ?_
  · intro dep hdep
    have hstep := abs_le.mp (hband dep hdep)
    nlinarith [hstep.1]
  · intro dep hdep
    have hstep := abs_le.mp (hband dep hdep)
    nlinarith [hstep.2]

/-- **THE TWO LEVELS NEVER SUM ABOVE ONE.**  Adding the two floors and using the pair
identity caps their sum by one at any nonzero dependency.  So the two-floor law asks for
`0 ≤ α + β` inside a window that the truth already caps at one: the whole question is
where in `[0, 1]` the sharp sum of the pair falls, and the law fires exactly when it is
not negative. -/
theorem floorSum_le_one_of_floors (D : WeightedDesign m k) (hm : 2 ≤ m)
    (hheavy : AllHeavy D) (C : Finset (Fin m))
    (selectedFloor complementFloor : ℝ) {dep : Fin m → ℝ} (hne : dep ≠ 0)
    (hdep : (∑ index, dep index • D.atom index) = 0)
    (hselected : selectedFloor * depBudget D dep dep ≤ depSlack D C dep)
    (hcomplement : complementFloor * depBudget D dep dep ≤ depSlack D Cᶜ dep) :
    selectedFloor + complementFloor ≤ 1 := by
  have hpos := depBudget_self_pos_of_allHeavy D hm hheavy hne hdep
  have hid := depSlack_add_depSlack_compl D C dep
  have hsum : (selectedFloor + complementFloor) * depBudget D dep dep
      ≤ depBudget D dep dep := by nlinarith
  exact le_of_mul_le_mul_right (by linarith) hpos

/-- **A STRICTLY POSITIVE SUM EXCLUDES A TIE ON THE PAIR.**  If the two levels sum
strictly above zero then the winning side of the pair dominates STRICTLY, so its gap
matrix is positive definite and the design is not tied along that pair. -/
theorem posDef_gap_or_compl_of_floorSum_pos (D : WeightedDesign m k) (hm : 2 ≤ m)
    (hheavy : AllHeavy D) (C : Finset (Fin m)) (hcard : C.card = k) (hcardCompl : Cᶜ.card = k)
    (selectedFloor complementFloor : ℝ)
    (hfloorSum : 0 < selectedFloor + complementFloor)
    (hselected : ∀ dep : Fin m → ℝ, (∑ index, dep index • D.atom index) = 0 →
      selectedFloor * depBudget D dep dep ≤ depSlack D C dep)
    (hcomplement : ∀ dep : Fin m → ℝ, (∑ index, dep index • D.atom index) = 0 →
      complementFloor * depBudget D dep dep ≤ depSlack D Cᶜ dep) :
    (subsetSum D C - 1).PosDef ∨ (subsetSum D Cᶜ - 1).PosDef := by
  rcases lt_or_ge 0 selectedFloor with hpos | hnonpos
  · refine Or.inl ((posDef_gap_iff_depSlack_pos_finset D hm C hcard).mpr ?_)
    intro dep hne hdep
    have hbudget := depBudget_self_pos_of_allHeavy D hm hheavy hne hdep
    have hstep := hselected dep hdep
    nlinarith
  · refine Or.inr ((posDef_gap_iff_depSlack_pos_finset D hm Cᶜ hcardCompl).mpr ?_)
    intro dep hne hdep
    have hbudget := depBudget_self_pos_of_allHeavy D hm hheavy hne hdep
    have hstep := hcomplement dep hdep
    have hposc : 0 < complementFloor := by linarith
    nlinarith

/-- **THE PAIR IS NEVER TIED ON BOTH SIDES UNDER A POSITIVE SUM.**  A design whose
complementary pair carries floors of strictly positive total is not a tie. -/
theorem not_isTie_of_floorSum_pos (D : WeightedDesign m k) (hm : 2 ≤ m)
    (hheavy : AllHeavy D) (C : Finset (Fin m)) (hcard : C.card = k) (hcardCompl : Cᶜ.card = k)
    (selectedFloor complementFloor : ℝ)
    (hfloorSum : 0 < selectedFloor + complementFloor)
    (hselected : ∀ dep : Fin m → ℝ, (∑ index, dep index • D.atom index) = 0 →
      selectedFloor * depBudget D dep dep ≤ depSlack D C dep)
    (hcomplement : ∀ dep : Fin m → ℝ, (∑ index, dep index • D.atom index) = 0 →
      complementFloor * depBudget D dep dep ≤ depSlack D Cᶜ dep) :
    ¬ IsTie D := by
  rintro ⟨-, hnostrict⟩
  rcases posDef_gap_or_compl_of_floorSum_pos D hm hheavy C hcard hcardCompl
    selectedFloor complementFloor hfloorSum hselected hcomplement with hstrict | hstrict
  · exact hnostrict C hcard hstrict
  · exact hnostrict Cᶜ hcardCompl hstrict

/-! ## Part 3 — the ratio form of a floor

A floor is a one-sided comparison of two quadratic forms on the dependency space.  Naming
the comparison as a predicate keeps the statements of Part 5 short and lets a supplier be
quoted once and used on either side of a pair. -/

/-- `IsSlackFloor D C level` says `level` floors the slack of `C` against the budget at
every dependency. -/
def IsSlackFloor (D : WeightedDesign m k) (C : Finset (Fin m)) (level : ℝ) : Prop :=
  ∀ dep : Fin m → ℝ, (∑ index, dep index • D.atom index) = 0 →
    level * depBudget D dep dep ≤ depSlack D C dep

/-- Every subset carries a floor: the budget caps the slack from above at level one, and
from below the complementary slack is nonnegative only at level one. -/
theorem isSlackFloor_of_le {D : WeightedDesign m k} {C : Finset (Fin m)} {level level' : ℝ}
    (hm : 2 ≤ m) (hheavy : AllHeavy D) (hfloor : IsSlackFloor D C level)
    (hle : level' ≤ level) : IsSlackFloor D C level' := by
  intro dep hdep
  have hbudget := depBudget_self_nonneg_of_allHeavy D hm hheavy hdep
  have hstep := hfloor dep hdep
  nlinarith

/-- **THE TWO-FLOOR LAW IN THE PREDICATE.** -/
theorem dominates_or_dominates_compl_of_isSlackFloor (D : WeightedDesign m k) (hm : 2 ≤ m)
    (hheavy : AllHeavy D) (C : Finset (Fin m)) (hcard : C.card = k) (hcardCompl : Cᶜ.card = k)
    {selectedFloor complementFloor : ℝ} (hfloorSum : 0 ≤ selectedFloor + complementFloor)
    (hselected : IsSlackFloor D C selectedFloor)
    (hcomplement : IsSlackFloor D Cᶜ complementFloor) :
    Dominates D C ∨ Dominates D Cᶜ :=
  dominates_or_dominates_compl_of_floors D hm hheavy C hcard hcardCompl
    selectedFloor complementFloor hfloorSum hselected hcomplement

/-- A subset whose slack is floored at a nonnegative level dominates. -/
theorem dominates_of_isSlackFloor_nonneg (D : WeightedDesign m k) (hm : 2 ≤ m)
    (hheavy : AllHeavy D) (C : Finset (Fin m)) (hcard : C.card = k) {level : ℝ}
    (hnonneg : 0 ≤ level) (hfloor : IsSlackFloor D C level) : Dominates D C :=
  dominates_of_nonneg_floor D hm hheavy C hcard level hnonneg hfloor

/-! ## Part 4 — the residual cell `(6,3)` -/

/-! The complement of a triple in `Fin 6` is a triple.  That is the landed
`Gtz.card_compl_eq_three_of_card_eq_three` of `Gtz/Design/UThreeSixDisjunction.lean`, and
it is what makes a complementary pair at `(6,3)` a pair of two genuine selections. -/

/-- **`GtzWeighted 6 3` FROM THE TWO-FLOOR LAW.**  A triple together with two real numbers
of nonnegative total, at every all-heavy design, settles the residual cell.  The unknown
is no longer a subset that works at every dependency but a subset and two SCALARS. -/
theorem gtzWeighted_sixThree_of_floors
    (hfloors : ∀ D : WeightedDesign 6 3, AllHeavy D →
      ∃ (C : Finset (Fin 6)) (selectedFloor complementFloor : ℝ), C.card = 3 ∧
        0 ≤ selectedFloor + complementFloor ∧
        (∀ dep : Fin 6 → ℝ, (∑ index, dep index • D.atom index) = 0 →
          selectedFloor * depBudget D dep dep ≤ depSlack D C dep) ∧
        (∀ dep : Fin 6 → ℝ, (∑ index, dep index • D.atom index) = 0 →
          complementFloor * depBudget D dep dep ≤ depSlack D Cᶜ dep)) :
    GtzWeighted 6 3 := by
  refine gtzWeightedHeavy_six_three_iff_gtzWeighted_six_three.mp ?_
  intro D hheavy
  obtain ⟨C, selectedFloor, complementFloor, hcard, hsum, hselected, hcomplement⟩ :=
    hfloors D hheavy
  have hcardCompl := card_compl_eq_three_of_card_eq_three C hcard
  rcases dominates_or_dominates_compl_of_floors D (by norm_num) hheavy C hcard hcardCompl
    selectedFloor complementFloor hsum hselected hcomplement with hdom | hdom
  · exact ⟨C, hcard, hdom⟩
  · exact ⟨Cᶜ, hcardCompl, hdom⟩

/-- **`GtzWeighted 6 3` FROM A BAND OF WIDTH ONE.**  A triple and a two-sided band on its
own slack, of width at most the budget, settles the residual cell. -/
theorem gtzWeighted_sixThree_of_sandwich
    (hsandwich : ∀ D : WeightedDesign 6 3, AllHeavy D →
      ∃ (C : Finset (Fin 6)) (low high : ℝ), C.card = 3 ∧ high ≤ low + 1 ∧
        (∀ dep : Fin 6 → ℝ, (∑ index, dep index • D.atom index) = 0 →
          low * depBudget D dep dep ≤ depSlack D C dep) ∧
        (∀ dep : Fin 6 → ℝ, (∑ index, dep index • D.atom index) = 0 →
          depSlack D C dep ≤ high * depBudget D dep dep)) :
    GtzWeighted 6 3 := by
  refine gtzWeightedHeavy_six_three_iff_gtzWeighted_six_three.mp ?_
  intro D hheavy
  obtain ⟨C, low, high, hcard, hband, hlow, hhigh⟩ := hsandwich D hheavy
  have hcardCompl := card_compl_eq_three_of_card_eq_three C hcard
  rcases dominates_or_dominates_compl_of_sandwich D (by norm_num) hheavy C hcard hcardCompl
    low high hband hlow hhigh with hdom | hdom
  · exact ⟨C, hcard, hdom⟩
  · exact ⟨Cᶜ, hcardCompl, hdom⟩

/-- **`GtzWeighted 6 3` FROM ONE CENTRED INEQUALITY.**  A triple and one constant `mid`
whose half-band contains the slack settles the residual cell. -/
theorem gtzWeighted_sixThree_of_half_band
    (hband : ∀ D : WeightedDesign 6 3, AllHeavy D →
      ∃ (C : Finset (Fin 6)) (mid : ℝ), C.card = 3 ∧
        ∀ dep : Fin 6 → ℝ, (∑ index, dep index • D.atom index) = 0 →
          |depSlack D C dep - mid * depBudget D dep dep| ≤ depBudget D dep dep / 2) :
    GtzWeighted 6 3 := by
  refine gtzWeightedHeavy_six_three_iff_gtzWeighted_six_three.mp ?_
  intro D hheavy
  obtain ⟨C, mid, hcard, hhalf⟩ := hband D hheavy
  have hcardCompl := card_compl_eq_three_of_card_eq_three C hcard
  rcases dominates_or_dominates_compl_of_half_band D (by norm_num) hheavy C hcard hcardCompl
    mid hhalf with hdom | hdom
  · exact ⟨C, hcard, hdom⟩
  · exact ⟨Cᶜ, hcardCompl, hdom⟩

/-! ## Part 5 — what the atom cap can supply, and where it stops

`Gtz.dependencyReading_le_dualRatio_mul_dualNormSq` prices every reading by its own dual
ratio.  Summing it over a subset floors that subset's slack, and the level is one minus
the subset's co-leverage total.  Part 5 records the floor and then settles exactly how far
it goes. -/

/-- **THE ATOM CAP FLOORS THE SLACK AGAINST THE AMBIENT SQUARE NORM.**  The level is one
minus the co-leverage total of the subset. -/
theorem depSlack_ge_one_sub_sum_dualRatio (D : WeightedDesign m k) (hm : 2 ≤ m)
    (C : Finset (Fin m)) {dep : Fin m → ℝ}
    (hdep : (∑ index, dep index • D.atom index) = 0) :
    (1 - ∑ atomIndex ∈ C, dualRatio D atomIndex) * dualNormSq D dep ≤ depSlack D C dep := by
  rw [depSlack_eq_dualNormSq_sub_dependencyReading D hm C dep]
  have hcap : (∑ atomIndex ∈ C, dependencyReading D dep atomIndex)
      ≤ (∑ atomIndex ∈ C, dualRatio D atomIndex) * dualNormSq D dep := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun atomIndex _ =>
      dependencyReading_le_dualRatio_mul_dualNormSq D hm hdep atomIndex
  have hexpand : (1 - ∑ atomIndex ∈ C, dualRatio D atomIndex) * dualNormSq D dep
      = dualNormSq D dep - (∑ atomIndex ∈ C, dualRatio D atomIndex) * dualNormSq D dep := by
    ring
  rw [hexpand]
  linarith

/-- **THE ATOM-CAP FLOOR, AGAINST THE BUDGET, ON THE LIGHT SIDE.**  When the co-leverage
total is at most one the level is nonnegative, and the budget never exceeds the ambient
square norm, so the same level floors the slack against the budget. -/
theorem isSlackFloor_one_sub_sum_dualRatio_of_le_one (D : WeightedDesign m k) (hm : 2 ≤ m)
    (C : Finset (Fin m)) (hlight : ∑ atomIndex ∈ C, dualRatio D atomIndex ≤ 1) :
    IsSlackFloor D C (1 - ∑ atomIndex ∈ C, dualRatio D atomIndex) := by
  intro dep hdep
  have hnorm := depSlack_ge_one_sub_sum_dualRatio D hm C hdep
  have hbudget := depBudget_self_le_dualNormSq D hm dep
  nlinarith

/-- **THE ATOM-CAP FLOOR, AGAINST THE BUDGET, ON THE HEAVY SIDE.**  When the co-leverage
total exceeds one the level is negative, and the budget floors the ambient square norm
from below through the level gap, so the level divides by that gap. -/
theorem isSlackFloor_of_sum_dualRatio_gt_one (D : WeightedDesign m k) (hm : 2 ≤ m)
    (hheavy : AllHeavy D) (C : Finset (Fin m))
    (hheavySide : 1 < ∑ atomIndex ∈ C, dualRatio D atomIndex) :
    IsSlackFloor D C
      ((1 - ∑ atomIndex ∈ C, dualRatio D atomIndex) / (1 - weightedDualRatio D)) := by
  intro dep hdep
  have hgap : 0 < 1 - weightedDualRatio D := by
    linarith [weightedDualRatio_lt_one_of_allHeavy D hm hheavy]
  have hnorm := depSlack_ge_one_sub_sum_dualRatio D hm C hdep
  have hbudget := depBudget_self_ge_of_dependency D hm hdep
  have hneg : (1 - ∑ atomIndex ∈ C, dualRatio D atomIndex) < 0 := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hgap]
  nlinarith

/-- **THE TRACE RUNG, ON A SUBSET RATHER THAN AN IMAGE.**  The landed
`Gtz.dominates_of_sum_dualRatio_le_one` reads on the image of an injection.  Every
`k`-subset is such an image through its own order embedding, and the subset form is what
the pair statements below need. -/
theorem dominates_of_sum_dualRatio_le_one_finset (D : WeightedDesign m k) (hm : 2 ≤ m)
    (C : Finset (Fin m)) (hcard : C.card = k)
    (hlight : ∑ atomIndex ∈ C, dualRatio D atomIndex ≤ 1) : Dominates D C := by
  have hstep := dominates_of_sum_dualRatio_le_one D hm (C.orderEmbOfFin hcard)
    (C.orderEmbOfFin hcard).injective (by rwa [image_orderEmbOfFin_univ_eq hcard])
  rwa [image_orderEmbOfFin_univ_eq hcard] at hstep

/-- **THE ATOM-CAP FLOORS SATISFY THE TWO-FLOOR LAW ONLY ON THE TRACE RUNG.**  If both
levels supplied by the atom cap on the two sides of a pair have nonnegative total, then
one side already has co-leverage total at most one — which is the trace rung, and which
dominates outright.  So the atom cap adds nothing beyond the rung it already gives. -/
theorem sum_dualRatio_le_one_of_atomCapFloors (D : WeightedDesign m k)
    (C : Finset (Fin m)) (selectedFloor complementFloor : ℝ)
    (hselectedLevel : selectedFloor ≤ 1 - ∑ atomIndex ∈ C, dualRatio D atomIndex)
    (hcomplementLevel : complementFloor ≤ 1 - ∑ atomIndex ∈ Cᶜ, dualRatio D atomIndex)
    (hfloorSum : 0 ≤ selectedFloor + complementFloor) :
    (∑ atomIndex ∈ C, dualRatio D atomIndex) ≤ 1
      ∨ (∑ atomIndex ∈ Cᶜ, dualRatio D atomIndex) ≤ 1 := by
  by_contra hboth
  push Not at hboth
  obtain ⟨hleft, hright⟩ := hboth
  linarith

/-- **THE CO-LEVERAGE RATIOS OF A COMPLEMENTARY PAIR TOTAL AT LEAST THE CORANK.**  Each
co-weight is at most one, so dropping the co-weights from the landed ratio budget
`Gtz.sum_one_sub_weight_mul_coLeverageRatio` can only increase the total. -/
theorem corank_le_sum_dualRatio (D : WeightedDesign m k) (hm : 2 ≤ m) :
    ((m : ℝ) - (k : ℝ)) ≤ ∑ atomIndex, dualRatio D atomIndex := by
  rw [← sum_one_sub_weight_mul_coLeverageRatio D hm]
  refine Finset.sum_le_sum fun atomIndex _ => ?_
  rw [coLeverageRatio_eq_dualRatio]
  have hratio := dualRatio_nonneg D hm atomIndex
  have hweight := D.weight_pos atomIndex
  nlinarith

/-- The co-leverage totals of a subset and of its complement add to the design total. -/
theorem sum_dualRatio_add_compl (D : WeightedDesign m k) (C : Finset (Fin m)) :
    (∑ atomIndex ∈ C, dualRatio D atomIndex)
      + ∑ atomIndex ∈ Cᶜ, dualRatio D atomIndex = ∑ atomIndex, dualRatio D atomIndex :=
  Finset.sum_add_sum_compl C _

/-- **AT `(6,3)` THE TRACE RUNG FIRES FOR AT MOST ONE TRIPLE OF EACH PAIR.**  The two
co-leverage totals of a complementary pair add to at least the corank three, and three is
more than two, so they cannot both be at most one.  The rung therefore never decides a
pair by itself, and the two-floor law is the only way to use both sides at once. -/
theorem not_sum_dualRatio_le_one_both_sixThree (D : WeightedDesign 6 3) (C : Finset (Fin 6)) :
    ¬ ((∑ atomIndex ∈ C, dualRatio D atomIndex) ≤ 1
        ∧ (∑ atomIndex ∈ Cᶜ, dualRatio D atomIndex) ≤ 1) := by
  rintro ⟨hleft, hright⟩
  have hsplit := sum_dualRatio_add_compl D C
  have hcorank := corank_le_sum_dualRatio D (by norm_num)
  norm_num at hcorank
  linarith

/-- **THE ATOM CAP IS EXHAUSTED AT `(6,3)`.**  Combining the last two results: at the
residual cell the atom-cap floors of a complementary pair NEVER have nonnegative total
unless the trace rung already fires on one side.  Any floor that decides a pair which the
rung misses has to come from outside the atom cap. -/
theorem atomCapFloors_decide_only_on_trace_rung_sixThree (D : WeightedDesign 6 3)
    (C : Finset (Fin 6)) (hcard : C.card = 3)
    (selectedFloor complementFloor : ℝ)
    (hselectedLevel : selectedFloor ≤ 1 - ∑ atomIndex ∈ C, dualRatio D atomIndex)
    (hcomplementLevel : complementFloor ≤ 1 - ∑ atomIndex ∈ Cᶜ, dualRatio D atomIndex)
    (hfloorSum : 0 ≤ selectedFloor + complementFloor) :
    Dominates D C ∨ Dominates D Cᶜ := by
  have hcardCompl := card_compl_eq_three_of_card_eq_three C hcard
  rcases sum_dualRatio_le_one_of_atomCapFloors D C selectedFloor complementFloor
    hselectedLevel hcomplementLevel hfloorSum with hlight | hlight
  · exact Or.inl (dominates_of_sum_dualRatio_le_one_finset D (by norm_num) C hcard hlight)
  · exact Or.inr
      (dominates_of_sum_dualRatio_le_one_finset D (by norm_num) Cᶜ hcardCompl hlight)

end Gtz
