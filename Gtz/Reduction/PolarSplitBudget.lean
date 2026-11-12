/-
# The split budget at a pole: the polar budget with unequal shares

An atom of a weighted design of rank three is the POLE of this file.  Let `t` be its weight, `l`
its leverage and `q = l - 1` its excess.  Each other atom `g_k` has the coupling
`κ_k = g_k · g / √l` and the TILT MASS `m_k = t_k κ_k²` (`Gtz.tiltMass`).  The tilt masses of all
the atoms have the sum one (`Gtz.sum_tiltMass`).

## The result

Give each other atom a share `θ_k > 0` of the excess of the pole.  Let each pair of other atoms
have `θ_i + θ_j ≤ 1`, and let `Σ_k m_k / θ_k ≤ t (l - 1)`.  Then the pole is a member of a
dominating triple (`Gtz.exists_dominating_triple_mem_of_splitBudget`).  The proof uses the theorem
`Gtz.gtz_rank_two` one time.

`Gtz.InSplitBudget D x` is the predicate "the atom `x` has a leverage of more than one and a
share vector with these two conditions".

* Equal shares `θ = 1/2` give the polar budget `(2 + t)/3 ≤ t l` of
  `Gtz.exists_dominating_triple_mem_of_polarBudget`: `Gtz.inSplitBudget_of_polarBudget`.
* One atom with the share `a ≥ 1/2` and the share `1 - a` for each other atom:
  `Gtz.inSplitBudget_of_heavy` and `Gtz.exists_dominating_triple_mem_of_splitBudget_heavy`.
* The closed form: with `m₀` the tilt mass of one atom and `rest` the sum of the others, if
  `0 < rest ≤ m₀` and `(√m₀ + √rest)² ≤ t (l - 1)`, the pole is a member of a dominating triple
  (`Gtz.inSplitBudget_of_sqrt`, `Gtz.exists_dominating_triple_mem_of_splitBudget_sqrt`).  The sum
  `rest` is `1 - t l - m₀` (`Gtz.exists_dominating_triple_mem_of_splitBudget_closedForm`).

## The proof

Let `e` be the unit vector along the pole.  The planar parts of the other atoms, with the scales
`r_k = W θ_k q / (θ_k q + κ_k²)` and the weights `t_k (θ_k q + κ_k²) / (W θ_k q)`, are a weighted
design of rank two (`Gtz.splitBudgetDesign`).  The total `W` is `1 - t + (1/q) Σ_k m_k / θ_k`, and
the hypothesis gives `W ≤ 1`.  `Gtz.gtz_rank_two` gives a dominating pair `{i, j}` of this design.
For a probe `s e + w` the form of the triple is `q s² + Σ (s κ_k + b_k)² - |w|²`.  The completed
square `(θ q + κ²)((s κ + b)² + θ q s²) - θ q b² = (κ b + (θ q + κ²) s)²` gives
`r_k b_k² ≤ (s κ_k + b_k)² + θ_k q s²` for each atom of the pair, and `θ_i + θ_j ≤ 1`.

## The Case I pattern

Let the gap of a triple `T` of a `(6,3)` design have a positive determinant, and let `T` and its
complement not dominate.  Then a pair of atoms of `T` does not cover the plane of a pole, and the
condition `θ_i + θ_j ≤ 1` is not necessary for the pairs of `T`.  The atoms of `T` can have one
large share together.  `Gtz.exists_doubleExchange_mem_of_splitBudget`: a double exchange
`c + Tᶜ - d` that contains the pole dominates.  The form with two shares is
`Gtz.exists_doubleExchange_mem_of_splitBudget_joint`, and the closed form with the square roots
is `Gtz.exists_doubleExchange_mem_of_splitBudget_sqrt`.  The scalar step of the two closed forms
is `Gtz.exists_share_of_sqrt_budget`.  `Gtz.InCaseOneSplitBudget D T x` is the predicate of this
budget.

## The smaller window

`Gtz.InDualSplitBudget D x`: the atom `x` is in the split budget of a sharp dual design.  Then
some dominating triple of the design does not contain `x`
(`Gtz.exists_dominating_triple_not_mem_of_inDualSplitBudget`).  `Gtz.InSplitWindow`: the design is
in the open window `Gtz.InWeightedWindow`, and no atom is in the split budget or in the dual split
budget.  A design out of the smaller window has a dominating triple
(`Gtz.hasDominatingSubset_of_not_inSplitWindow`).

`Gtz.LawWSplit` is the window law `Gtz.LawW` with `Gtz.InSplitWindow` in the place of
`Gtz.InWeightedWindow`.  It is WEAKER than `Gtz.LawW` (`Gtz.lawWSplit_of_lawW`), and it is OPEN.
It is the open statement of the chain: `Gtz.weightedCaseOneStrict_of_lawWSplit` and
`Gtz.gtzWeighted_six_three_of_lawWSplit_of_someDeterminantNonneg`.

`Gtz.LawWSplitCaseOne` has one more hypothesis: no atom is in the split budget of the pattern `T`.
It is WEAKER than `Gtz.LawWSplit` (`Gtz.lawWSplitCaseOne_of_lawWSplit`), it is OPEN, and it gives
the same chain: `Gtz.weightedCaseOneStrict_of_lawWSplitCaseOne` and
`Gtz.gtzWeighted_six_three_of_lawWSplitCaseOne_of_someDeterminantNonneg`.

## What stays by hand

* The dual form of the Case I budget.  The sharp dual design has the Case I pattern of the
  complement of `T`, and a double exchange of the dual gives a double exchange of the design that
  does not contain the pole.  The kernel has the transport of domination, but not the transport of
  the sign of the determinant of a gap.
* The closed form of `Gtz.InDualSplitBudget` in the data of the design.
* The converse of the closed form: the least cost of the share vectors is `(√m₀ + √rest)²` at the
  atom with the largest tilt mass, or `2 (1 - t l)`.

## What is prior art

* The planar design at a pole with free weights: `Gtz.boostedPlaneDesign`
  (`Gtz/Reduction/ShareBudgetLifting.lean`).  The polar budget with equal shares:
  `Gtz.exists_dominating_insert_of_share_budget`, `Gtz.exists_dominating_triple_mem_of_polarBudget`
  and its scalar core `Gtz.polarBudget_square_le`.  Section 2 and section 3 of this module have
  the structure of `Gtz/Reduction/UniformPolarCover.lean`, with one share for each atom.
* The template with free scales: `Gtz.exists_dominating_triple_of_polePlane`
  (`Gtz/Reduction/LowerCellFan.lean`).
* The window, the window law and the chain: `Gtz.InWeightedWindow`, `Gtz.LawW`,
  `Gtz.weightedCaseOneStrict_of_lawW` (`Gtz/Reduction/WeightedCaseOneLawW.lean`),
  `Gtz.gtzWeighted_six_three_of_weightedCaseOneStrict_of_someDeterminantNonneg`
  (`Gtz/Reduction/WeightedCaseOneLimit.lean`).
* The step "with the Case I pattern a dominating triple is a double exchange":
  `Gtz.exists_doubleExchange_of_hasDominatingSubset`.  `Gtz.eq_doubleExchange_of_dominates` of
  this module is the same proof with the triple in the conclusion.
* The sharp dual transport: `Gtz.dominates_iff_dominates_naimarkSharpDesign_compl_finset`, used as
  in `Gtz.exists_dominating_triple_not_mem_of_totalGapReading_le`.

## Field and weights

Each theorem is at general weights.  The scalar results of section 1 are identities and
inequalities of real numbers.  The design theorems are real-only: their real step is
`Gtz.gtz_rank_two` at the planar design `Gtz.splitBudgetDesign`.  The fork report
`scratchpad/fakecrux/logs/fresh/forks/aj2_report.txt` has the numerical record: no failure at real
designs, and failures at Hermitian designs.

The module makes no change to a declaration of the tree.
-/
import Mathlib
import Gtz.Reduction.UniformPolarCover
import Gtz.Reduction.WeightedCaseOneLimit

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix Finset

variable {n : ℕ}

/-! ## 1. The completed square of a share -/

/-- **THE COMPLETED SQUARE OF THE SPLIT.**  The share `theta` of the excess of the pole completes
the square of one atom. -/
theorem splitBudget_square_identity (excess coupling plane normalCoord theta : ℝ) :
    (theta * excess + coupling ^ 2)
        * ((normalCoord * coupling + plane) ^ 2 + theta * excess * normalCoord ^ 2)
      - theta * excess * plane ^ 2
      = (coupling * plane + (theta * excess + coupling ^ 2) * normalCoord) ^ 2 := by
  ring

/-- **THE SPLIT SQUARE.**  Let `ratio * (theta * excess + coupling ^ 2) <= theta * excess`.  Then
the planar term `ratio * plane ^ 2` is not more than the square of the full reading plus the share
`theta` of the excess of the pole. -/
theorem splitBudget_square_le {excess coupling plane normalCoord ratio theta : ℝ}
    (hexcess : 0 < excess) (htheta : 0 < theta)
    (hratio : ratio * (theta * excess + coupling ^ 2) ≤ theta * excess) :
    ratio * plane ^ 2
      ≤ (normalCoord * coupling + plane) ^ 2 + theta * excess * normalCoord ^ 2 := by
  have hden : 0 < theta * excess + coupling ^ 2 :=
    add_pos_of_pos_of_nonneg (mul_pos htheta hexcess) (sq_nonneg coupling)
  have hkey := splitBudget_square_identity excess coupling plane normalCoord theta
  have hsquare : 0 ≤ (coupling * plane + (theta * excess + coupling ^ 2) * normalCoord) ^ 2 :=
    sq_nonneg _
  have hfull : theta * excess * plane ^ 2
      ≤ (theta * excess + coupling ^ 2)
        * ((normalCoord * coupling + plane) ^ 2 + theta * excess * normalCoord ^ 2) := by
    linarith
  have hscaled : ratio * (theta * excess + coupling ^ 2) * plane ^ 2
      ≤ theta * excess * plane ^ 2 :=
    mul_le_mul_of_nonneg_right hratio (sq_nonneg plane)
  have hprod : (theta * excess + coupling ^ 2) * (ratio * plane ^ 2)
      ≤ (theta * excess + coupling ^ 2)
        * ((normalCoord * coupling + plane) ^ 2 + theta * excess * normalCoord ^ 2) := by
    calc (theta * excess + coupling ^ 2) * (ratio * plane ^ 2)
        = ratio * (theta * excess + coupling ^ 2) * plane ^ 2 := by ring
      _ ≤ theta * excess * plane ^ 2 := hscaled
      _ ≤ _ := hfull
  exact le_of_mul_le_mul_left hprod hden

/-- **THE SPLIT FOR A PAIR.**  Two atoms with the shares `thetaFirst + thetaSecond <= 1` of the
excess of the pole: the two scaled planar terms are not more than the form of the triple at the
probe, before the subtraction of the planar length. -/
theorem splitBudget_pair_le
    {excess couplingFirst couplingSecond planeFirst planeSecond normalCoord
      ratioFirst ratioSecond thetaFirst thetaSecond : ℝ}
    (hexcess : 0 < excess) (hthetaFirst : 0 < thetaFirst) (hthetaSecond : 0 < thetaSecond)
    (hsum : thetaFirst + thetaSecond ≤ 1)
    (hratioFirst : ratioFirst * (thetaFirst * excess + couplingFirst ^ 2) ≤ thetaFirst * excess)
    (hratioSecond :
      ratioSecond * (thetaSecond * excess + couplingSecond ^ 2) ≤ thetaSecond * excess) :
    ratioFirst * planeFirst ^ 2 + ratioSecond * planeSecond ^ 2
      ≤ excess * normalCoord ^ 2 + (normalCoord * couplingFirst + planeFirst) ^ 2
        + (normalCoord * couplingSecond + planeSecond) ^ 2 := by
  have hfirst := splitBudget_square_le (plane := planeFirst) (normalCoord := normalCoord)
    hexcess hthetaFirst hratioFirst
  have hsecond := splitBudget_square_le (plane := planeSecond) (normalCoord := normalCoord)
    hexcess hthetaSecond hratioSecond
  have hpole : 0 ≤ excess * normalCoord ^ 2 := mul_nonneg hexcess.le (sq_nonneg normalCoord)
  have hshare : (thetaFirst + thetaSecond) * (excess * normalCoord ^ 2)
      ≤ 1 * (excess * normalCoord ^ 2) :=
    mul_le_mul_of_nonneg_right hsum hpole
  linarith

/-- **THE BEST TWO SHARES.**  Let `0 < restMass ≤ heavyMass`.  The share
`a = √heavyMass / (√heavyMass + √restMass)` has `1/2 ≤ a < 1`, and its cost
`heavyMass / a + restMass / (1 - a)` is `(√heavyMass + √restMass)²`. -/
theorem exists_share_of_sqrt_budget {heavyMass restMass bound : ℝ} (hrestPos : 0 < restMass)
    (hrestLe : restMass ≤ heavyMass)
    (hbudget : (Real.sqrt heavyMass + Real.sqrt restMass) ^ 2 ≤ bound) :
    ∃ heavyShare : ℝ, 1 / 2 ≤ heavyShare ∧ heavyShare < 1
      ∧ heavyMass / heavyShare + restMass / (1 - heavyShare) ≤ bound := by
  obtain ⟨heavyRoot, hheavyRoot⟩ : ∃ p : ℝ, p = Real.sqrt heavyMass := ⟨_, rfl⟩
  obtain ⟨restRoot, hrestRoot⟩ : ∃ r : ℝ, r = Real.sqrt restMass := ⟨_, rfl⟩
  rw [← hheavyRoot, ← hrestRoot] at hbudget
  have hrestRootPos : 0 < restRoot := by rw [hrestRoot]; exact Real.sqrt_pos.mpr hrestPos
  have hrootLe : restRoot ≤ heavyRoot := by
    rw [hrestRoot, hheavyRoot]
    exact Real.sqrt_le_sqrt hrestLe
  have hheavySq : heavyRoot ^ 2 = heavyMass := by
    rw [hheavyRoot]
    exact Real.sq_sqrt (le_trans hrestPos.le hrestLe)
  have hrestSq : restRoot ^ 2 = restMass := by
    rw [hrestRoot]
    exact Real.sq_sqrt hrestPos.le
  have hsumPos : 0 < heavyRoot + restRoot := by linarith
  have hheavyRootPos : 0 < heavyRoot := by linarith
  refine ⟨heavyRoot / (heavyRoot + restRoot), ?_, ?_, ?_⟩
  · rw [div_le_div_iff₀ (by norm_num) hsumPos]
    linarith
  · rw [div_lt_one hsumPos]
    linarith
  · have hcomplement : 1 - heavyRoot / (heavyRoot + restRoot)
        = restRoot / (heavyRoot + restRoot) := by
      rw [eq_div_iff hsumPos.ne', sub_mul, one_mul, div_mul_cancel₀ _ hsumPos.ne']
      ring
    have hfirst : heavyRoot ^ 2 / (heavyRoot / (heavyRoot + restRoot))
        = heavyRoot * (heavyRoot + restRoot) := by
      rw [div_div_eq_mul_div, div_eq_iff hheavyRootPos.ne']
      ring
    have hsecond : restRoot ^ 2 / (restRoot / (heavyRoot + restRoot))
        = restRoot * (heavyRoot + restRoot) := by
      rw [div_div_eq_mul_div, div_eq_iff hrestRootPos.ne']
      ring
    have hcost : heavyRoot * (heavyRoot + restRoot) + restRoot * (heavyRoot + restRoot)
        = (heavyRoot + restRoot) ^ 2 := by ring
    rw [hcomplement, ← hheavySq, ← hrestSq, hfirst, hsecond, hcost]
    exact hbudget

/-! ## 2. The planar design of the split -/

/-- The weight of a label of the planar design, before the division by the total.  The label
`i` is the label `pole.succAbove i` of the design, and `share i` is its share of the excess. -/
noncomputable def splitBudgetWeight (D : WeightedDesign (n + 1) 3) (pole : Fin (n + 1))
    (normal : Fin 3 → ℝ) (excess : ℝ) (share : Fin n → ℝ) (i : Fin n) : ℝ :=
  D.weight (pole.succAbove i)
    * ((share i * excess + (D.atom (pole.succAbove i) ⬝ᵥ normal) ^ 2) / (share i * excess))

/-- Each weight of the planar design is positive. -/
theorem splitBudgetWeight_pos (D : WeightedDesign (n + 1) 3) (pole : Fin (n + 1))
    (normal : Fin 3 → ℝ) {excess : ℝ} {share : Fin n → ℝ} (hexcess : 0 < excess)
    (hshare : ∀ i, 0 < share i) (i : Fin n) :
    0 < splitBudgetWeight D pole normal excess share i := by
  have hden : 0 < share i * excess := mul_pos (hshare i) hexcess
  rw [splitBudgetWeight]
  exact mul_pos (D.weight_pos _) (div_pos (add_pos_of_pos_of_nonneg hden (sq_nonneg _)) hden)

/-- The total of the weights of the planar design, before the division. -/
noncomputable def splitBudgetTotal (D : WeightedDesign (n + 1) 3) (pole : Fin (n + 1))
    (normal : Fin 3 → ℝ) (excess : ℝ) (share : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, splitBudgetWeight D pole normal excess share i

/-- The total is positive when the design has a label other than the pole. -/
theorem splitBudgetTotal_pos (D : WeightedDesign (n + 1) 3) (pole : Fin (n + 1))
    (normal : Fin 3 → ℝ) {excess : ℝ} {share : Fin n → ℝ} (hn : 0 < n) (hexcess : 0 < excess)
    (hshare : ∀ i, 0 < share i) :
    0 < splitBudgetTotal D pole normal excess share := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  exact Finset.sum_pos (fun i _ => splitBudgetWeight_pos D pole normal hexcess hshare i)
    Finset.univ_nonempty

/-- **THE TOTAL OF THE SPLIT.**  The total is the weight of the other atoms plus the cost of the
shares, divided by the excess. -/
theorem splitBudgetTotal_eq (D : WeightedDesign (n + 1) 3) (pole : Fin (n + 1))
    (normal : Fin 3 → ℝ) {excess : ℝ} {share : Fin n → ℝ} (hexcess : 0 < excess)
    (hshare : ∀ i, 0 < share i) :
    splitBudgetTotal D pole normal excess share
      = (1 - D.weight pole)
        + 1 / excess * ∑ i : Fin n, D.weight (pole.succAbove i)
            * (D.atom (pole.succAbove i) ⬝ᵥ normal) ^ 2 / share i := by
  have hmass := Fin.sum_univ_succAbove D.weight pole
  rw [D.weight_sum_one] at hmass
  have hfirst : ∑ i : Fin n, D.weight (pole.succAbove i) = 1 - D.weight pole := by linarith
  rw [splitBudgetTotal, ← hfirst, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hshareNe : share i ≠ 0 := (hshare i).ne'
  have hexcessNe : excess ≠ 0 := hexcess.ne'
  rw [splitBudgetWeight]
  field_simp

/-- The squared scale of the atom of a label of the planar design. -/
noncomputable def splitBudgetRatio (D : WeightedDesign (n + 1) 3) (pole : Fin (n + 1))
    (normal : Fin 3 → ℝ) (excess : ℝ) (share : Fin n → ℝ) (i : Fin n) : ℝ :=
  splitBudgetTotal D pole normal excess share * (share i * excess)
    / (share i * excess + (D.atom (pole.succAbove i) ⬝ᵥ normal) ^ 2)

/-- The squared scale is not negative. -/
theorem splitBudgetRatio_nonneg (D : WeightedDesign (n + 1) 3) (pole : Fin (n + 1))
    (normal : Fin 3 → ℝ) {excess : ℝ} {share : Fin n → ℝ} (hn : 0 < n) (hexcess : 0 < excess)
    (hshare : ∀ i, 0 < share i) (i : Fin n) :
    0 ≤ splitBudgetRatio D pole normal excess share i := by
  have hden : 0 < share i * excess := mul_pos (hshare i) hexcess
  rw [splitBudgetRatio]
  exact div_nonneg
    (mul_nonneg (splitBudgetTotal_pos D pole normal hn hexcess hshare).le hden.le)
    (add_nonneg hden.le (sq_nonneg _))

/-- The squared scale times its denominator is the total times the share of the excess. -/
theorem splitBudgetRatio_mul (D : WeightedDesign (n + 1) 3) (pole : Fin (n + 1))
    (normal : Fin 3 → ℝ) {excess : ℝ} {share : Fin n → ℝ} (hexcess : 0 < excess)
    (hshare : ∀ i, 0 < share i) (i : Fin n) :
    splitBudgetRatio D pole normal excess share i
        * (share i * excess + (D.atom (pole.succAbove i) ⬝ᵥ normal) ^ 2)
      = splitBudgetTotal D pole normal excess share * (share i * excess) := by
  have hden : share i * excess + (D.atom (pole.succAbove i) ⬝ᵥ normal) ^ 2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg (mul_pos (hshare i) hexcess) (sq_nonneg _)).ne'
  rw [splitBudgetRatio]
  exact div_mul_cancel₀ _ hden

/-- The weight of the planar design times the squared scale is the weight of the design. -/
theorem splitBudgetWeight_div_mul_ratio (D : WeightedDesign (n + 1) 3) (pole : Fin (n + 1))
    (normal : Fin 3 → ℝ) {excess : ℝ} {share : Fin n → ℝ} (hn : 0 < n) (hexcess : 0 < excess)
    (hshare : ∀ i, 0 < share i) (i : Fin n) :
    splitBudgetWeight D pole normal excess share i / splitBudgetTotal D pole normal excess share
        * splitBudgetRatio D pole normal excess share i
      = D.weight (pole.succAbove i) := by
  have htotal : splitBudgetTotal D pole normal excess share ≠ 0 :=
    (splitBudgetTotal_pos D pole normal hn hexcess hshare).ne'
  have hpart : share i * excess ≠ 0 := (mul_pos (hshare i) hexcess).ne'
  have hden : share i * excess + (D.atom (pole.succAbove i) ⬝ᵥ normal) ^ 2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg (mul_pos (hshare i) hexcess) (sq_nonneg _)).ne'
  rw [splitBudgetWeight, splitBudgetRatio]
  calc D.weight (pole.succAbove i)
          * ((share i * excess + (D.atom (pole.succAbove i) ⬝ᵥ normal) ^ 2)
            / (share i * excess))
          / splitBudgetTotal D pole normal excess share
          * (splitBudgetTotal D pole normal excess share * (share i * excess)
            / (share i * excess + (D.atom (pole.succAbove i) ⬝ᵥ normal) ^ 2))
      = D.weight (pole.succAbove i)
          * ((share i * excess + (D.atom (pole.succAbove i) ⬝ᵥ normal) ^ 2)
            / (share i * excess + (D.atom (pole.succAbove i) ⬝ᵥ normal) ^ 2))
          * (share i * excess / (share i * excess))
          * (splitBudgetTotal D pole normal excess share
            / splitBudgetTotal D pole normal excess share) := by ring
    _ = D.weight (pole.succAbove i) := by
        rw [div_self hden, div_self hpart, div_self htotal, mul_one, mul_one, mul_one]

/-- **THE PLANAR DESIGN OF THE SPLIT.**  The labels are the labels of the design other than the
pole.  The atom of a label is its planar part along an orthonormal frame of the plane orthogonal
to the pole, times the square root of `Gtz.splitBudgetRatio`.  The weights are
`Gtz.splitBudgetWeight` divided by `Gtz.splitBudgetTotal`.  It is a weighted design of rank
two. -/
noncomputable def splitBudgetDesign (D : WeightedDesign (n + 1) 3) (pole : Fin (n + 1))
    (frame : Fin 2 → Fin 3 → ℝ) (normal : Fin 3 → ℝ) (excess : ℝ) (share : Fin n → ℝ)
    (hn : 0 < n) (hexcess : 0 < excess) (hshare : ∀ i, 0 < share i)
    (horthonormal : ∀ μ ν : Fin 2, frame μ ⬝ᵥ frame ν = if μ = ν then 1 else 0)
    (hpoleFlat : ∀ μ : Fin 2, D.atom pole ⬝ᵥ frame μ = 0) : WeightedDesign n 2 where
  atom := fun i μ => Real.sqrt (splitBudgetRatio D pole normal excess share i)
    * (D.atom (pole.succAbove i) ⬝ᵥ frame μ)
  weight := fun i =>
    splitBudgetWeight D pole normal excess share i / splitBudgetTotal D pole normal excess share
  weight_pos := fun i => div_pos (splitBudgetWeight_pos D pole normal hexcess hshare i)
    (splitBudgetTotal_pos D pole normal hn hexcess hshare)
  weight_sum_one := by
    rw [← Finset.sum_div]
    exact div_self (splitBudgetTotal_pos D pole normal hn hexcess hshare).ne'
  isParseval := by
    ext μ ν
    rw [Matrix.sum_apply, Matrix.one_apply, ← horthonormal μ ν,
      dotProduct_eq_sum_weight_mul_pair D (frame μ) (frame ν), Fin.sum_univ_succAbove _ pole,
      hpoleFlat μ, zero_mul, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.smul_apply, atomMatrix, Matrix.vecMulVec_apply, smul_eq_mul]
    have hsq : Real.sqrt (splitBudgetRatio D pole normal excess share i) ^ 2
        = splitBudgetRatio D pole normal excess share i :=
      Real.sq_sqrt (splitBudgetRatio_nonneg D pole normal hn hexcess hshare i)
    have hmul := splitBudgetWeight_div_mul_ratio D pole normal hn hexcess hshare i
    calc splitBudgetWeight D pole normal excess share i
            / splitBudgetTotal D pole normal excess share
          * (Real.sqrt (splitBudgetRatio D pole normal excess share i)
              * (D.atom (pole.succAbove i) ⬝ᵥ frame μ)
            * (Real.sqrt (splitBudgetRatio D pole normal excess share i)
              * (D.atom (pole.succAbove i) ⬝ᵥ frame ν)))
        = splitBudgetWeight D pole normal excess share i
              / splitBudgetTotal D pole normal excess share
            * Real.sqrt (splitBudgetRatio D pole normal excess share i) ^ 2
            * ((D.atom (pole.succAbove i) ⬝ᵥ frame μ)
              * (D.atom (pole.succAbove i) ⬝ᵥ frame ν)) := by ring
      _ = D.weight (pole.succAbove i)
            * ((D.atom (pole.succAbove i) ⬝ᵥ frame μ)
              * (D.atom (pole.succAbove i) ⬝ᵥ frame ν)) := by rw [hsq, hmul]

/-! ## 3. The cover at an orthonormal frame of the plane -/

/-- **THE SPLIT BUDGET COVER AT A FRAME.**  Let the pole be `root` times the unit vector `normal`
with `1 < root ^ 2`, and let `frame` be an orthonormal basis of the plane orthogonal to `normal`.
Let each other label have a positive share.  Let each pair of labels that covers the plane at the
scale one have a sum of shares of not more than one.  If the cost of the shares is not more than
the excess times the weight of the pole, some triple that contains the pole dominates. -/
theorem exists_dominating_triple_of_splitFrame (D : WeightedDesign (n + 1) 3)
    (pole : Fin (n + 1)) {normal : Fin 3 → ℝ} {root : ℝ} (frame : Fin 2 → Fin 3 → ℝ)
    (hunit : normal ⬝ᵥ normal = 1)
    (hpoleEq : D.atom pole = root • normal)
    (horthonormal : ∀ μ ν : Fin 2, frame μ ⬝ᵥ frame ν = if μ = ν then 1 else 0)
    (hframeNormal : ∀ μ : Fin 2, frame μ ⬝ᵥ normal = 0)
    (hspans : ∀ w : Fin 3 → ℝ, w ⬝ᵥ normal = 0 → w = ∑ μ : Fin 2, (w ⬝ᵥ frame μ) • frame μ)
    (hlong : 1 < root ^ 2)
    (share : Fin n → ℝ) (hshare : ∀ i, 0 < share i)
    (hpair : ∀ i j : Fin n, i ≠ j →
      (∀ w : Fin 3 → ℝ, w ⬝ᵥ normal = 0 →
        w ⬝ᵥ w ≤ (D.atom (pole.succAbove i) ⬝ᵥ w) ^ 2
          + (D.atom (pole.succAbove j) ⬝ᵥ w) ^ 2) →
      share i + share j ≤ 1)
    (hbudget : ∑ i : Fin n, D.weight (pole.succAbove i)
        * (D.atom (pole.succAbove i) ⬝ᵥ normal) ^ 2 / share i
      ≤ (root ^ 2 - 1) * D.weight pole) :
    ∃ C : Finset (Fin (n + 1)), C.card = 3 ∧ pole ∈ C ∧ Dominates D C := by
  classical
  have hsize : 3 ≤ n + 1 := rank_le_of_design D
  have hn : 0 < n := by omega
  obtain ⟨excess, hexcessDef⟩ : ∃ q : ℝ, q = root ^ 2 - 1 := ⟨_, rfl⟩
  have hexcess : 0 < excess := by rw [hexcessDef]; linarith
  -- the readings of the pole
  have hpoleNormal : D.atom pole ⬝ᵥ normal = root := by
    rw [hpoleEq, smul_dotProduct, smul_eq_mul, hunit, mul_one]
  have hpoleFlat : ∀ μ : Fin 2, D.atom pole ⬝ᵥ frame μ = 0 := by
    intro μ
    rw [hpoleEq, smul_dotProduct, smul_eq_mul, dotProduct_comm, hframeNormal μ, mul_zero]
  -- the planar design and its dominating pair
  obtain ⟨planar, hplanar⟩ : ∃ E : WeightedDesign n 2,
      E = splitBudgetDesign D pole frame normal excess share hn hexcess hshare horthonormal
        hpoleFlat :=
    ⟨_, rfl⟩
  obtain ⟨planarPair, hpairCard, hpairDom⟩ := gtz_rank_two n planar
  -- the total of the split is not more than one
  have htotalLe : splitBudgetTotal D pole normal excess share ≤ 1 := by
    rw [splitBudgetTotal_eq D pole normal hexcess hshare]
    have hstep : 1 / excess * ∑ i : Fin n, D.weight (pole.succAbove i)
        * (D.atom (pole.succAbove i) ⬝ᵥ normal) ^ 2 / share i ≤ D.weight pole := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hexcess, hexcessDef]
      linarith
    linarith
  -- each squared scale is not more than one
  have hratioLe : ∀ i : Fin n, splitBudgetRatio D pole normal excess share i ≤ 1 := by
    intro i
    have hpart : 0 < share i * excess := mul_pos (hshare i) hexcess
    have hden : 0 < share i * excess + (D.atom (pole.succAbove i) ⬝ᵥ normal) ^ 2 :=
      add_pos_of_pos_of_nonneg hpart (sq_nonneg _)
    rw [splitBudgetRatio, div_le_one hden]
    have hmul := mul_le_mul_of_nonneg_right htotalLe hpart.le
    have hsq := sq_nonneg (D.atom (pole.succAbove i) ⬝ᵥ normal)
    linarith
  -- the planar pair covers each vector of the plane with the squared scales
  have hplanarCover : ∀ w : Fin 3 → ℝ, w ⬝ᵥ normal = 0 →
      w ⬝ᵥ w ≤ ∑ i ∈ planarPair, splitBudgetRatio D pole normal excess share i
        * (D.atom (pole.succAbove i) ⬝ᵥ w) ^ 2 := by
    intro w hw
    have hexpansion := hspans w hw
    obtain ⟨coeff, hcoeff⟩ : ∃ u : Fin 2 → ℝ, ∀ μ, u μ = w ⬝ᵥ frame μ :=
      ⟨fun μ => w ⬝ᵥ frame μ, fun _ => rfl⟩
    have hplaneRead : ∀ c : Fin (n + 1), D.atom c ⬝ᵥ w
        = ∑ μ : Fin 2, coeff μ * (D.atom c ⬝ᵥ frame μ) := by
      intro c
      conv_lhs => rw [hexpansion]
      rw [dotProduct_sum]
      exact Finset.sum_congr rfl fun μ _ => by rw [dotProduct_smul, smul_eq_mul, hcoeff μ]
    have hplaneSq : coeff ⬝ᵥ coeff = w ⬝ᵥ w := by
      have hstep : w ⬝ᵥ w = ∑ μ : Fin 2, coeff μ * (frame μ ⬝ᵥ w) := by
        nth_rewrite 1 [hexpansion]
        rw [sum_dotProduct]
        exact Finset.sum_congr rfl fun μ _ => by rw [smul_dotProduct, smul_eq_mul, hcoeff μ]
      rw [hstep, dotProduct]
      exact Finset.sum_congr rfl fun μ _ => by
        rw [dotProduct_comm (frame μ) w, hcoeff μ]
    have hplanarProbe := (dominates_iff_forall_probe planar planarPair).mp hpairDom coeff
    have hatomRead : ∀ i : Fin n, (planar.atom i ⬝ᵥ coeff) ^ 2
        = splitBudgetRatio D pole normal excess share i
          * (D.atom (pole.succAbove i) ⬝ᵥ w) ^ 2 := by
      intro i
      have hlin : planar.atom i ⬝ᵥ coeff
          = Real.sqrt (splitBudgetRatio D pole normal excess share i)
            * (D.atom (pole.succAbove i) ⬝ᵥ w) := by
        rw [hplaneRead (pole.succAbove i), Finset.mul_sum, hplanar]
        show ∑ μ : Fin 2, Real.sqrt (splitBudgetRatio D pole normal excess share i)
              * (D.atom (pole.succAbove i) ⬝ᵥ frame μ) * coeff μ
            = ∑ μ : Fin 2, Real.sqrt (splitBudgetRatio D pole normal excess share i)
              * (coeff μ * (D.atom (pole.succAbove i) ⬝ᵥ frame μ))
        exact Finset.sum_congr rfl fun μ _ => by ring
      rw [hlin, mul_pow,
        Real.sq_sqrt (splitBudgetRatio_nonneg D pole normal hn hexcess hshare i)]
    rw [Finset.sum_congr rfl fun i _ => hatomRead i, hplaneSq] at hplanarProbe
    exact hplanarProbe
  -- the two labels of the pair, and their shares
  obtain ⟨first, second, hne, hpairEq⟩ := Finset.card_eq_two.mp hpairCard
  have hshareSum : share first + share second ≤ 1 := by
    refine hpair first second hne fun w hw => ?_
    have hcover := hplanarCover w hw
    rw [hpairEq, Finset.sum_pair hne] at hcover
    have hfirst := mul_le_mul_of_nonneg_right (hratioLe first)
      (sq_nonneg (D.atom (pole.succAbove first) ⬝ᵥ w))
    have hsecond := mul_le_mul_of_nonneg_right (hratioLe second)
      (sq_nonneg (D.atom (pole.succAbove second) ⬝ᵥ w))
    linarith
  -- the triple
  have hinj : Function.Injective pole.succAbove := Fin.succAbove_right_injective
  have hnotMem : pole ∉ planarPair.image pole.succAbove := by
    intro hmem
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hmem
    exact Fin.succAbove_ne pole i hi
  refine ⟨insert pole (planarPair.image pole.succAbove), ?_, Finset.mem_insert_self _ _, ?_⟩
  · rw [Finset.card_insert_of_notMem hnotMem, Finset.card_image_of_injective _ hinj, hpairCard]
  · rw [dominates_iff_forall_probe]
    intro probe
    rw [Finset.sum_insert hnotMem, Finset.sum_image (fun i _ j _ hij => hinj hij), hpairEq,
      Finset.sum_pair hne]
    -- the probe has a part along the pole and a part in the plane
    obtain ⟨normalCoord, hnormalCoord⟩ : ∃ s : ℝ, s = probe ⬝ᵥ normal := ⟨_, rfl⟩
    obtain ⟨planePart, hplanePart⟩ : ∃ w : Fin 3 → ℝ, w = probe - normalCoord • normal :=
      ⟨_, rfl⟩
    have hplanePerp : planePart ⬝ᵥ normal = 0 := by
      rw [hplanePart, sub_dotProduct, smul_dotProduct, smul_eq_mul, hunit, mul_one,
        hnormalCoord, sub_self]
    have hprobeEq : probe = planePart + normalCoord • normal := by
      rw [hplanePart, sub_add_cancel]
    have hread : ∀ c : Fin (n + 1), D.atom c ⬝ᵥ probe
        = normalCoord * (D.atom c ⬝ᵥ normal) + D.atom c ⬝ᵥ planePart := by
      intro c
      rw [hprobeEq, dotProduct_add, dotProduct_smul, smul_eq_mul]
      ring
    have hprobeSq : probe ⬝ᵥ probe = normalCoord ^ 2 + planePart ⬝ᵥ planePart := by
      rw [hprobeEq]
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        hplanePerp, hunit, dotProduct_comm normal planePart]
      ring
    have hpoleRead : (D.atom pole ⬝ᵥ probe) ^ 2 = root ^ 2 * normalCoord ^ 2 := by
      have hflat : D.atom pole ⬝ᵥ planePart = 0 := by
        rw [hpoleEq, smul_dotProduct, smul_eq_mul, dotProduct_comm, hplanePerp, mul_zero]
      rw [hread pole, hpoleNormal, hflat]
      ring
    -- the planar pair at the planar part of the probe
    have hcover := hplanarCover planePart hplanePerp
    rw [hpairEq, Finset.sum_pair hne] at hcover
    -- the completed square at each atom of the pair
    have hbound : ∀ i : Fin n,
        splitBudgetRatio D pole normal excess share i
            * (D.atom (pole.succAbove i) ⬝ᵥ planePart) ^ 2
          ≤ (D.atom (pole.succAbove i) ⬝ᵥ probe) ^ 2 + share i * excess * normalCoord ^ 2 := by
      intro i
      rw [hread (pole.succAbove i)]
      refine splitBudget_square_le hexcess (hshare i) ?_
      rw [splitBudgetRatio_mul D pole normal hexcess hshare i]
      have hpart : 0 < share i * excess := mul_pos (hshare i) hexcess
      have hmul := mul_le_mul_of_nonneg_right htotalLe hpart.le
      linarith
    have hboundFirst := hbound first
    have hboundSecond := hbound second
    have hshareMul : (share first + share second) * (excess * normalCoord ^ 2)
        ≤ 1 * (excess * normalCoord ^ 2) :=
      mul_le_mul_of_nonneg_right hshareSum (mul_nonneg hexcess.le (sq_nonneg normalCoord))
    have hexcessMul : excess * normalCoord ^ 2
        = root ^ 2 * normalCoord ^ 2 - normalCoord ^ 2 := by
      rw [hexcessDef]
      ring
    rw [hprobeSq, hpoleRead]
    linarith

/-! ## 4. The split budget at each design -/

/-- **THE TILT MASS.**  The weight of the atom `label` times its squared coupling with the unit
vector along the pole. -/
noncomputable def tiltMass {m : ℕ} (D : WeightedDesign m 3) (pole label : Fin m) : ℝ :=
  D.weight label * (D.atom label ⬝ᵥ D.atom pole) ^ 2 / leverageOf (D.atom pole)

/-- A tilt mass is not negative. -/
theorem tiltMass_nonneg {m : ℕ} (D : WeightedDesign m 3) (pole label : Fin m) :
    0 ≤ tiltMass D pole label := by
  rw [tiltMass, leverageOf_eq_dotProduct]
  exact div_nonneg (mul_nonneg (D.weight_pos label).le (sq_nonneg _))
    (dotProduct_self_star_nonneg (D.atom pole))

/-- **THE TILT MASSES HAVE THE SUM ONE.**  This is the Parseval identity along the pole. -/
theorem sum_tiltMass {m : ℕ} (D : WeightedDesign m 3) (pole : Fin m)
    (hpole : 0 < leverageOf (D.atom pole)) : ∑ label, tiltMass D pole label = 1 := by
  have hparseval := parseval_weighted_sum_sq D (D.atom pole)
  rw [leverageOf_eq_dotProduct] at hpole
  show ∑ label, D.weight label * (D.atom label ⬝ᵥ D.atom pole) ^ 2 / leverageOf (D.atom pole)
    = 1
  rw [← Finset.sum_div, hparseval, leverageOf_eq_dotProduct, div_self hpole.ne']

/-- **THE SPLIT BUDGET COVER, THE FORM WITH THE COVER CONDITION.**  In a weighted design of rank
three, let the pole have a leverage of more than one.  Give each other atom a positive share.
Let each pair of other atoms that covers the plane of the pole at the scale one have a sum of
shares of not more than one.  If `Σ_k m_k / θ_k ≤ t (l - 1)`, the pole is a member of a
dominating triple. -/
theorem exists_dominating_triple_mem_of_splitBudget_of_cover {m : ℕ} (D : WeightedDesign m 3)
    (pole : Fin m) (hlong : 1 < leverageOf (D.atom pole))
    (share : Fin m → ℝ) (hshare : ∀ c, c ≠ pole → 0 < share c)
    (hpair : ∀ c d : Fin m, c ≠ pole → d ≠ pole → c ≠ d →
      (∀ w : Fin 3 → ℝ, w ⬝ᵥ D.atom pole = 0 →
        w ⬝ᵥ w ≤ (D.atom c ⬝ᵥ w) ^ 2 + (D.atom d ⬝ᵥ w) ^ 2) →
      share c + share d ≤ 1)
    (hbudget : ∑ c ∈ Finset.univ.erase pole, tiltMass D pole c / share c
      ≤ D.weight pole * (leverageOf (D.atom pole) - 1)) :
    ∃ C : Finset (Fin m), C.card = 3 ∧ pole ∈ C ∧ Dominates D C := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 :=
    ⟨m - 1, by have hsize := rank_le_of_design D; omega⟩
  have hlevPos : 0 < D.atom pole ⬝ᵥ D.atom pole := by
    rw [← leverageOf_eq_dotProduct]
    linarith
  obtain ⟨root, hrootDef⟩ : ∃ r : ℝ, r = Real.sqrt (D.atom pole ⬝ᵥ D.atom pole) := ⟨_, rfl⟩
  have hrootPos : 0 < root := by rw [hrootDef]; exact Real.sqrt_pos.mpr hlevPos
  have hrootSq : root ^ 2 = D.atom pole ⬝ᵥ D.atom pole := by
    rw [hrootDef]; exact Real.sq_sqrt hlevPos.le
  have hlevEq : leverageOf (D.atom pole) = root ^ 2 := by
    rw [leverageOf_eq_dotProduct, hrootSq]
  obtain ⟨normal, hnormalDef⟩ : ∃ e : Fin 3 → ℝ, e = root⁻¹ • D.atom pole := ⟨_, rfl⟩
  have hunit : normal ⬝ᵥ normal = 1 := by
    rw [hnormalDef, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← hrootSq]
    field_simp
  have hpoleEq : D.atom pole = root • normal := by
    rw [hnormalDef, smul_smul, mul_inv_cancel₀ hrootPos.ne', one_smul]
  have hpos : 0 < 3 := by norm_num
  -- the reading of an atom at the unit vector, and the cost of one label
  have hterm : ∀ c : Fin (n + 1), D.weight c * (D.atom c ⬝ᵥ normal) ^ 2 / share c
      = tiltMass D pole c / share c := by
    intro c
    have hread : D.atom c ⬝ᵥ normal = root⁻¹ * (D.atom c ⬝ᵥ D.atom pole) := by
      rw [hnormalDef, dotProduct_smul, smul_eq_mul]
    rw [tiltMass, hlevEq, hread, mul_pow, inv_pow]
    congr 1
    rw [div_eq_mul_inv]
    ring
  refine exists_dominating_triple_of_splitFrame D pole (householderFrame hpos normal) hunit
    hpoleEq (householderFrame_orthonormal hpos normal)
    (householderFrame_dotProduct_normal hpos hunit)
    (fun w hw => householderFrame_spans hpos hunit hw)
    (by rw [← hlevEq]; exact hlong)
    (fun i => share (pole.succAbove i))
    (fun i => hshare _ (Fin.succAbove_ne pole i)) ?_ ?_
  · intro i j hij hcover
    refine hpair _ _ (Fin.succAbove_ne pole i) (Fin.succAbove_ne pole j)
      (fun h => hij (Fin.succAbove_right_injective h)) fun w hw => ?_
    refine hcover w ?_
    rw [hnormalDef, dotProduct_smul, hw, smul_zero]
  · calc ∑ i : Fin n, D.weight (pole.succAbove i)
            * (D.atom (pole.succAbove i) ⬝ᵥ normal) ^ 2 / share (pole.succAbove i)
        = ∑ c ∈ Finset.univ.erase pole, D.weight c * (D.atom c ⬝ᵥ normal) ^ 2 / share c := by
          rw [Finset.sum_erase_eq_sub (Finset.mem_univ pole), Fin.sum_univ_succAbove _ pole]
          exact (add_sub_cancel_left _ _).symm
      _ = ∑ c ∈ Finset.univ.erase pole, tiltMass D pole c / share c :=
          Finset.sum_congr rfl fun c _ => hterm c
      _ ≤ D.weight pole * (leverageOf (D.atom pole) - 1) := hbudget
      _ = (root ^ 2 - 1) * D.weight pole := by rw [hlevEq]; ring

/-- **THE SPLIT BUDGET COVER (lemma B-GEN).**  In a weighted design of rank three, let the pole
have the weight `t` and a leverage `l` of more than one.  Give each other atom a positive share
`θ_k`, with `θ_i + θ_j ≤ 1` for each pair.  If `Σ_k m_k / θ_k ≤ t (l - 1)` for the tilt masses
`m_k`, the pole is a member of a dominating triple.  Equal shares `1/2` give the polar budget of
`Gtz.exists_dominating_triple_mem_of_polarBudget`. -/
theorem exists_dominating_triple_mem_of_splitBudget {m : ℕ} (D : WeightedDesign m 3)
    (pole : Fin m) (hlong : 1 < leverageOf (D.atom pole))
    (share : Fin m → ℝ) (hshare : ∀ c, c ≠ pole → 0 < share c)
    (hpair : ∀ c d : Fin m, c ≠ pole → d ≠ pole → c ≠ d → share c + share d ≤ 1)
    (hbudget : ∑ c ∈ Finset.univ.erase pole, tiltMass D pole c / share c
      ≤ D.weight pole * (leverageOf (D.atom pole) - 1)) :
    ∃ C : Finset (Fin m), C.card = 3 ∧ pole ∈ C ∧ Dominates D C :=
  exists_dominating_triple_mem_of_splitBudget_of_cover D pole hlong share hshare
    (fun c d hc hd hcd _ => hpair c d hc hd hcd) hbudget

/-- **AN ATOM IN THE SPLIT BUDGET.**  The atom has a leverage of more than one, and there is a share
vector with `θ_i + θ_j ≤ 1` for each pair of other atoms and `Σ_k m_k / θ_k ≤ t (l - 1)`. -/
def InSplitBudget {m : ℕ} (D : WeightedDesign m 3) (pole : Fin m) : Prop :=
  1 < leverageOf (D.atom pole) ∧ ∃ share : Fin m → ℝ,
    (∀ c, c ≠ pole → 0 < share c)
      ∧ (∀ c d : Fin m, c ≠ pole → d ≠ pole → c ≠ d → share c + share d ≤ 1)
      ∧ ∑ c ∈ Finset.univ.erase pole, tiltMass D pole c / share c
          ≤ D.weight pole * (leverageOf (D.atom pole) - 1)

/-- An atom in the split budget is a member of a dominating triple. -/
theorem exists_dominating_triple_mem_of_inSplitBudget {m : ℕ} (D : WeightedDesign m 3)
    (pole : Fin m) (hin : InSplitBudget D pole) :
    ∃ C : Finset (Fin m), C.card = 3 ∧ pole ∈ C ∧ Dominates D C := by
  obtain ⟨hlong, share, hshare, hpair, hbudget⟩ := hin
  exact exists_dominating_triple_mem_of_splitBudget D pole hlong share hshare hpair hbudget

/-- The tilt mass of the pole at the pole is its share `t l`. -/
theorem tiltMass_self {m : ℕ} (D : WeightedDesign m 3) (pole : Fin m)
    (hpole : 0 < leverageOf (D.atom pole)) :
    tiltMass D pole pole = D.weight pole * leverageOf (D.atom pole) := by
  rw [tiltMass, ← leverageOf_eq_dotProduct, div_eq_iff hpole.ne']
  ring

/-- The tilt masses of the atoms other than the pole have the sum `1 - t l`. -/
theorem sum_erase_tiltMass {m : ℕ} (D : WeightedDesign m 3) (pole : Fin m)
    (hpole : 0 < leverageOf (D.atom pole)) :
    ∑ c ∈ Finset.univ.erase pole, tiltMass D pole c
      = 1 - D.weight pole * leverageOf (D.atom pole) := by
  have hsplit := Finset.add_sum_erase Finset.univ (tiltMass D pole) (Finset.mem_univ pole)
  rw [sum_tiltMass D pole hpole, tiltMass_self D pole hpole] at hsplit
  linarith

/-- The tilt masses of the atoms other than the pole and the atom `heavy` have the sum
`1 - t l - m_heavy`. -/
theorem sum_erase_erase_tiltMass {m : ℕ} (D : WeightedDesign m 3) (pole heavy : Fin m)
    (hheavy : heavy ≠ pole) (hpole : 0 < leverageOf (D.atom pole)) :
    ∑ c ∈ (Finset.univ.erase pole).erase heavy, tiltMass D pole c
      = 1 - D.weight pole * leverageOf (D.atom pole) - tiltMass D pole heavy := by
  have hmem : heavy ∈ Finset.univ.erase pole :=
    Finset.mem_erase.mpr ⟨hheavy, Finset.mem_univ heavy⟩
  have hsplit := Finset.add_sum_erase (Finset.univ.erase pole) (tiltMass D pole) hmem
  rw [sum_erase_tiltMass D pole hpole] at hsplit
  linarith

/-- **THE POLAR BUDGET IS A PART OF THE SPLIT BUDGET.**  An atom with `(2 + t)/3 ≤ t l` is in the
split budget with the share `1/2` for each other atom.  The cost of these shares is
`2 (1 - t l)`. -/
theorem inSplitBudget_of_polarBudget {m : ℕ} (D : WeightedDesign m 3) (pole : Fin m)
    (hbudget : (2 + D.weight pole) / 3 ≤ D.weight pole * leverageOf (D.atom pole)) :
    InSplitBudget D pole := by
  have hpos := D.weight_pos pole
  have hweight : D.weight pole < 1 :=
    weight_lt_one D (by have hsize := rank_le_of_design D; omega) pole
  have hlong : 1 < leverageOf (D.atom pole) := by
    by_contra hnot
    have hle := mul_le_mul_of_nonneg_left (not_lt.mp hnot) hpos.le
    linarith
  refine ⟨hlong, fun _ => 1 / 2, fun _ _ => by norm_num, fun _ _ _ _ _ => by norm_num, ?_⟩
  show ∑ c ∈ Finset.univ.erase pole, tiltMass D pole c / (1 / 2)
    ≤ D.weight pole * (leverageOf (D.atom pole) - 1)
  have hcost : ∑ c ∈ Finset.univ.erase pole, tiltMass D pole c / (1 / 2)
      = 2 * ∑ c ∈ Finset.univ.erase pole, tiltMass D pole c := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by rw [div_div_eq_mul_div, div_one, mul_comm]
  rw [hcost, sum_erase_tiltMass D pole (by linarith)]
  linarith

/-- **THE SPLIT BUDGET WITH ONE LARGE SHARE.**  One atom `heavy` has the share `a` with
`1/2 ≤ a < 1`, and each other atom has the share `1 - a`.  If
`m_heavy / a + rest / (1 - a) ≤ t (l - 1)`, with `rest` the sum of the tilt masses of the other
atoms, the pole is in the split budget. -/
theorem inSplitBudget_of_heavy {m : ℕ} (D : WeightedDesign m 3)
    (pole heavy : Fin m) (hheavy : heavy ≠ pole) (hlong : 1 < leverageOf (D.atom pole))
    {heavyShare : ℝ} (hhalf : 1 / 2 ≤ heavyShare) (hlt : heavyShare < 1)
    (hbudget : tiltMass D pole heavy / heavyShare
        + (∑ c ∈ (Finset.univ.erase pole).erase heavy, tiltMass D pole c) / (1 - heavyShare)
      ≤ D.weight pole * (leverageOf (D.atom pole) - 1)) :
    InSplitBudget D pole := by
  classical
  refine ⟨hlong, fun c => if c = heavy then heavyShare else 1 - heavyShare, ?_, ?_, ?_⟩
  · intro c _
    show 0 < (if c = heavy then heavyShare else 1 - heavyShare)
    by_cases hc : c = heavy
    · rw [ite_eq_left hc]; linarith
    · rw [ite_eq_right hc]; linarith
  · intro c d _ _ hcd
    show (if c = heavy then heavyShare else 1 - heavyShare)
      + (if d = heavy then heavyShare else 1 - heavyShare) ≤ 1
    by_cases hc : c = heavy
    · have hd : d ≠ heavy := fun h => hcd (hc.trans h.symm)
      rw [ite_eq_left hc, ite_eq_right hd]
      linarith
    · by_cases hd : d = heavy
      · rw [ite_eq_right hc, ite_eq_left hd]
        linarith
      · rw [ite_eq_right hc, ite_eq_right hd]
        linarith
  · show ∑ c ∈ Finset.univ.erase pole,
        tiltMass D pole c / (if c = heavy then heavyShare else 1 - heavyShare)
      ≤ D.weight pole * (leverageOf (D.atom pole) - 1)
    have hmem : heavy ∈ Finset.univ.erase pole :=
      Finset.mem_erase.mpr ⟨hheavy, Finset.mem_univ heavy⟩
    rw [← Finset.add_sum_erase _ _ hmem, ite_eq_left rfl]
    have hrest : ∑ c ∈ (Finset.univ.erase pole).erase heavy,
          tiltMass D pole c / (if c = heavy then heavyShare else 1 - heavyShare)
        = (∑ c ∈ (Finset.univ.erase pole).erase heavy, tiltMass D pole c)
          / (1 - heavyShare) := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun c hc => by rw [ite_eq_right (Finset.ne_of_mem_erase hc)]
    rw [hrest]
    exact hbudget

/-- **THE SPLIT BUDGET COVER WITH ONE LARGE SHARE.**  With the hypotheses of
`Gtz.inSplitBudget_of_heavy`, the pole is a member of a dominating triple. -/
theorem exists_dominating_triple_mem_of_splitBudget_heavy {m : ℕ} (D : WeightedDesign m 3)
    (pole heavy : Fin m) (hheavy : heavy ≠ pole) (hlong : 1 < leverageOf (D.atom pole))
    {heavyShare : ℝ} (hhalf : 1 / 2 ≤ heavyShare) (hlt : heavyShare < 1)
    (hbudget : tiltMass D pole heavy / heavyShare
        + (∑ c ∈ (Finset.univ.erase pole).erase heavy, tiltMass D pole c) / (1 - heavyShare)
      ≤ D.weight pole * (leverageOf (D.atom pole) - 1)) :
    ∃ C : Finset (Fin m), C.card = 3 ∧ pole ∈ C ∧ Dominates D C :=
  exists_dominating_triple_mem_of_inSplitBudget D pole
    (inSplitBudget_of_heavy D pole heavy hheavy hlong hhalf hlt hbudget)

/-- **THE CLOSED FORM OF THE SPLIT BUDGET, THE MEMBERSHIP.**  Let `m₀` be the tilt mass of the atom
`heavy` and `rest` the sum of the tilt masses of the other atoms, with `0 < rest ≤ m₀`.  If
`(√m₀ + √rest)² ≤ t (l - 1)`, the pole is in the split budget.  The share of `heavy` is
`√m₀ / (√m₀ + √rest)`. -/
theorem inSplitBudget_of_sqrt {m : ℕ} (D : WeightedDesign m 3)
    (pole heavy : Fin m) (hheavy : heavy ≠ pole) (hlong : 1 < leverageOf (D.atom pole))
    (hrestPos : 0 < ∑ c ∈ (Finset.univ.erase pole).erase heavy, tiltMass D pole c)
    (hrestLe : ∑ c ∈ (Finset.univ.erase pole).erase heavy, tiltMass D pole c
      ≤ tiltMass D pole heavy)
    (hbudget : (Real.sqrt (tiltMass D pole heavy)
        + Real.sqrt (∑ c ∈ (Finset.univ.erase pole).erase heavy, tiltMass D pole c)) ^ 2
      ≤ D.weight pole * (leverageOf (D.atom pole) - 1)) :
    InSplitBudget D pole := by
  obtain ⟨heavyShare, hhalf, hlt, hcost⟩ := exists_share_of_sqrt_budget hrestPos hrestLe hbudget
  exact inSplitBudget_of_heavy D pole heavy hheavy hlong hhalf hlt hcost

/-- **THE CLOSED FORM OF THE SPLIT BUDGET.**  Let `m₀` be the tilt mass of the atom `heavy` and
`rest` the sum of the tilt masses of the other atoms, with `0 < rest ≤ m₀`.  If
`(√m₀ + √rest)² ≤ t (l - 1)`, the pole is a member of a dominating triple. -/
theorem exists_dominating_triple_mem_of_splitBudget_sqrt {m : ℕ} (D : WeightedDesign m 3)
    (pole heavy : Fin m) (hheavy : heavy ≠ pole) (hlong : 1 < leverageOf (D.atom pole))
    (hrestPos : 0 < ∑ c ∈ (Finset.univ.erase pole).erase heavy, tiltMass D pole c)
    (hrestLe : ∑ c ∈ (Finset.univ.erase pole).erase heavy, tiltMass D pole c
      ≤ tiltMass D pole heavy)
    (hbudget : (Real.sqrt (tiltMass D pole heavy)
        + Real.sqrt (∑ c ∈ (Finset.univ.erase pole).erase heavy, tiltMass D pole c)) ^ 2
      ≤ D.weight pole * (leverageOf (D.atom pole) - 1)) :
    ∃ C : Finset (Fin m), C.card = 3 ∧ pole ∈ C ∧ Dominates D C :=
  exists_dominating_triple_mem_of_inSplitBudget D pole
    (inSplitBudget_of_sqrt D pole heavy hheavy hlong hrestPos hrestLe hbudget)

/-- **THE CLOSED FORM WITH THE SHARE OF THE POLE.**  The sum `rest` of
`Gtz.exists_dominating_triple_mem_of_splitBudget_sqrt` is `1 - t l - m₀`, because the tilt masses
have the sum one.  Let `0 < 1 - t l - m₀ ≤ m₀`.  If `(√m₀ + √(1 - t l - m₀))² ≤ t (l - 1)`, the
pole is a member of a dominating triple. -/
theorem exists_dominating_triple_mem_of_splitBudget_closedForm {m : ℕ} (D : WeightedDesign m 3)
    (pole heavy : Fin m) (hheavy : heavy ≠ pole) (hlong : 1 < leverageOf (D.atom pole))
    (hrestPos : 0 < 1 - D.weight pole * leverageOf (D.atom pole) - tiltMass D pole heavy)
    (hrestLe : 1 - D.weight pole * leverageOf (D.atom pole) - tiltMass D pole heavy
      ≤ tiltMass D pole heavy)
    (hbudget : (Real.sqrt (tiltMass D pole heavy)
        + Real.sqrt (1 - D.weight pole * leverageOf (D.atom pole) - tiltMass D pole heavy)) ^ 2
      ≤ D.weight pole * (leverageOf (D.atom pole) - 1)) :
    ∃ C : Finset (Fin m), C.card = 3 ∧ pole ∈ C ∧ Dominates D C := by
  have hrest := sum_erase_erase_tiltMass D pole heavy hheavy (by linarith)
  refine exists_dominating_triple_mem_of_splitBudget_sqrt D pole heavy hheavy hlong ?_ ?_ ?_
  · rw [hrest]; exact hrestPos
  · rw [hrest]; exact hrestLe
  · rw [hrest]; exact hbudget

/-! ## 5. The Case I pattern -/

/-- **A DOMINATING TRIPLE OF THE CASE I PATTERN IS A DOUBLE EXCHANGE.**  At a `(6,3)` design, let
the gap of the triple `T` have a positive determinant, and let `T` and its complement not
dominate.  Then each dominating triple is a double exchange `c + Tᶜ - d`.  This is the proof of
`Gtz.exists_doubleExchange_of_hasDominatingSubset` with the triple in the conclusion. -/
theorem eq_doubleExchange_of_dominates (D : WeightedDesign 6 3) {T Q : Finset (Fin 6)}
    (hT : T.card = 3) (hdom : ¬ Dominates D T) (hdomCompl : ¬ Dominates D Tᶜ)
    (hdet : 0 < (subsetSum D T - 1).det) (hQ : Q.card = 3) (hQdom : Dominates D Q) :
    ∃ c ∈ T, ∃ d ∈ Tᶜ, Q = insert c (Tᶜ.erase d) := by
  have hTc : Tᶜ.card = 3 := card_compl_three hT
  have hsplit : (Q ∩ T).card + (Q ∩ Tᶜ).card = 3 := by
    rw [← hQ, ← Finset.sdiff_eq_inter_compl, add_comm]
    exact Finset.card_sdiff_add_card_inter Q T
  have hcases : (Q ∩ T).card = 0 ∨ (Q ∩ T).card = 1 ∨ (Q ∩ T).card = 2 ∨ (Q ∩ T).card = 3 := by
    omega
  rcases hcases with h0 | h1 | h2 | h3
  · -- `Q` is the complement.
    have hsub : Q ⊆ Tᶜ := by
      intro y hy
      rw [Finset.mem_compl]
      intro hyT
      have hmem : y ∈ Q ∩ T := Finset.mem_inter.mpr ⟨hy, hyT⟩
      rw [Finset.card_eq_zero.mp h0] at hmem
      exact absurd hmem (Finset.notMem_empty y)
    have heq : Q = Tᶜ := Finset.eq_of_subset_of_card_le hsub (by rw [hTc, hQ])
    exact absurd (heq ▸ hQdom) hdomCompl
  · -- `Q` is a double exchange.
    have hinter : (Tᶜ ∩ Q).card = 2 := by
      rw [Finset.inter_comm]
      omega
    obtain ⟨d, hd, c, hc, hQeq⟩ := exists_exchange_of_inter_card_two hTc hQ hinter
    have hcT : c ∈ T := by
      by_contra hnotT
      exact hc (Finset.mem_compl.mpr hnotT)
    exact ⟨c, hcT, d, hd, hQeq⟩
  · -- `Q` is a single exchange.
    have hinter : (T ∩ Q).card = 2 := by
      rw [Finset.inter_comm]
      exact h2
    obtain ⟨c, hc, d, hd, hQeq⟩ := exists_exchange_of_inter_card_two hT hQ hinter
    exact absurd (hQeq ▸ hQdom) (not_dominates_singleExchange_of_twoLow D hc hd hdet hdom)
  · -- `Q` is `T`.
    have hsub : Q ⊆ T := by
      intro y hy
      have heq : Q ∩ T = Q :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [h3, hQ])
      rw [← heq] at hy
      exact (Finset.mem_inter.mp hy).2
    have heq : Q = T := Finset.eq_of_subset_of_card_le hsub (by rw [hT, hQ])
    exact absurd (heq ▸ hQdom) hdom

/-- **THE SPLIT BUDGET WITH THE CASE I PATTERN (lemma B-CI).**  At a `(6,3)` design, let the gap
of the triple `T` have a positive determinant, and let `T` and its complement not dominate.  Let
the pole have a leverage of more than one.  Give each other atom a positive share, with a sum of
not more than one for each pair that is not a pair of `T`.  If `Σ_k m_k / θ_k ≤ t (l - 1)`, a
double exchange `c + Tᶜ - d` that contains the pole dominates.  A pair of `T` does not cover the
plane of the pole: if it does, `T` dominates. -/
theorem exists_doubleExchange_mem_of_splitBudget (D : WeightedDesign 6 3) {T : Finset (Fin 6)}
    (hT : T.card = 3) (hdom : ¬ Dominates D T) (hdomCompl : ¬ Dominates D Tᶜ)
    (hdet : 0 < (subsetSum D T - 1).det)
    (pole : Fin 6) (hlong : 1 < leverageOf (D.atom pole))
    (share : Fin 6 → ℝ) (hshare : ∀ c, c ≠ pole → 0 < share c)
    (hpair : ∀ c d : Fin 6, c ≠ pole → d ≠ pole → c ≠ d → ¬ (c ∈ T ∧ d ∈ T) →
      share c + share d ≤ 1)
    (hbudget : ∑ c ∈ Finset.univ.erase pole, tiltMass D pole c / share c
      ≤ D.weight pole * (leverageOf (D.atom pole) - 1)) :
    ∃ c ∈ T, ∃ d ∈ Tᶜ, pole ∈ insert c (Tᶜ.erase d)
      ∧ Dominates D (insert c (Tᶜ.erase d)) := by
  obtain ⟨Q, hQ, hmem, hQdom⟩ := exists_dominating_triple_mem_of_splitBudget_of_cover D pole
    hlong share hshare (fun c d hc hd hcd hcover => by
      by_cases hboth : c ∈ T ∧ d ∈ T
      · exfalso
        refine hdom (posSemidef_of_det_pos_of_nonneg_on_plane
          (subsetSum_sub_one_isHermitian D T) hdet (D.atom pole) fun z hz => ?_)
        have hsubset : ({c, d} : Finset (Fin 6)) ⊆ T := by
          intro y hy
          rcases Finset.mem_insert.mp hy with hyc | hyd
          · rw [hyc]; exact hboth.1
          · rw [Finset.mem_singleton.mp hyd]; exact hboth.2
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsubset
          (f := fun y => (D.atom y ⬝ᵥ z) ^ 2) (fun y _ _ => sq_nonneg _)
        rw [Finset.sum_pair hcd] at hle
        have hcoverAt := hcover z hz
        rw [dominationGap_form]
        linarith
      · exact hpair c d hc hd hcd hboth) hbudget
  obtain ⟨c, hc, d, hd, hQeq⟩ := eq_doubleExchange_of_dominates D hT hdom hdomCompl hdet hQ hQdom
  exact ⟨c, hc, d, hd, hQeq ▸ hmem, hQeq ▸ hQdom⟩

/-- **AN ATOM IN THE SPLIT BUDGET OF THE CASE I PATTERN.**  The definition is
`Gtz.InSplitBudget` without the share condition for the pairs of atoms of `T`. -/
def InCaseOneSplitBudget (D : WeightedDesign 6 3) (T : Finset (Fin 6)) (pole : Fin 6) : Prop :=
  1 < leverageOf (D.atom pole) ∧ ∃ share : Fin 6 → ℝ,
    (∀ c, c ≠ pole → 0 < share c)
      ∧ (∀ c d : Fin 6, c ≠ pole → d ≠ pole → c ≠ d → ¬ (c ∈ T ∧ d ∈ T) →
          share c + share d ≤ 1)
      ∧ ∑ c ∈ Finset.univ.erase pole, tiltMass D pole c / share c
          ≤ D.weight pole * (leverageOf (D.atom pole) - 1)

/-- An atom in the split budget is in the split budget of each Case I pattern. -/
theorem inCaseOneSplitBudget_of_inSplitBudget {D : WeightedDesign 6 3} {pole : Fin 6}
    (T : Finset (Fin 6)) (hin : InSplitBudget D pole) : InCaseOneSplitBudget D T pole := by
  obtain ⟨hlong, share, hshare, hpair, hbudget⟩ := hin
  exact ⟨hlong, share, hshare, fun c d hc hd hcd _ => hpair c d hc hd hcd, hbudget⟩

/-- With the Case I pattern of `T`, an atom in the split budget of the pattern is a member of a
double exchange that dominates. -/
theorem exists_doubleExchange_mem_of_inCaseOneSplitBudget (D : WeightedDesign 6 3)
    {T : Finset (Fin 6)} (hT : T.card = 3) (hdom : ¬ Dominates D T)
    (hdomCompl : ¬ Dominates D Tᶜ) (hdet : 0 < (subsetSum D T - 1).det)
    (pole : Fin 6) (hin : InCaseOneSplitBudget D T pole) :
    ∃ c ∈ T, ∃ d ∈ Tᶜ, pole ∈ insert c (Tᶜ.erase d)
      ∧ Dominates D (insert c (Tᶜ.erase d)) := by
  obtain ⟨hlong, share, hshare, hpair, hbudget⟩ := hin
  exact exists_doubleExchange_mem_of_splitBudget D hT hdom hdomCompl hdet pole hlong share hshare
    hpair hbudget

/-- **THE SPLIT BUDGET OF THE CASE I PATTERN WITH TWO SHARES, THE MEMBERSHIP.**  Each atom of `T`
has the share `a` with `1/2 ≤ a < 1`, and each atom of the complement has the share `1 - a`.  Let
`A` be the sum of the tilt masses of the atoms of `T` other than the pole, and `B` the sum for the
complement.  If `A / a + B / (1 - a) ≤ t (l - 1)`, the pole is in the split budget of the
pattern. -/
theorem inCaseOneSplitBudget_of_joint (D : WeightedDesign 6 3) (T : Finset (Fin 6))
    (pole : Fin 6) (hlong : 1 < leverageOf (D.atom pole))
    {jointShare : ℝ} (hhalf : 1 / 2 ≤ jointShare) (hlt : jointShare < 1)
    (hbudget : (∑ c ∈ T.erase pole, tiltMass D pole c) / jointShare
        + (∑ c ∈ Tᶜ.erase pole, tiltMass D pole c) / (1 - jointShare)
      ≤ D.weight pole * (leverageOf (D.atom pole) - 1)) :
    InCaseOneSplitBudget D T pole := by
  classical
  refine ⟨hlong, fun c => if c ∈ T then jointShare else 1 - jointShare, ?_, ?_, ?_⟩
  · intro c _
    show 0 < (if c ∈ T then jointShare else 1 - jointShare)
    by_cases hc : c ∈ T
    · rw [ite_eq_left hc]; linarith
    · rw [ite_eq_right hc]; linarith
  · intro c d _ _ _ hboth
    show (if c ∈ T then jointShare else 1 - jointShare)
      + (if d ∈ T then jointShare else 1 - jointShare) ≤ 1
    by_cases hc : c ∈ T
    · have hd : d ∉ T := fun h => hboth ⟨hc, h⟩
      rw [ite_eq_left hc, ite_eq_right hd]
      linarith
    · by_cases hd : d ∈ T
      · rw [ite_eq_right hc, ite_eq_left hd]
        linarith
      · rw [ite_eq_right hc, ite_eq_right hd]
        linarith
  · show ∑ c ∈ Finset.univ.erase pole,
        tiltMass D pole c / (if c ∈ T then jointShare else 1 - jointShare)
      ≤ D.weight pole * (leverageOf (D.atom pole) - 1)
    have hsetIn : (Finset.univ.erase pole).filter (fun c => c ∈ T) = T.erase pole := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
    have hsetOut : (Finset.univ.erase pole).filter (fun c => ¬ c ∈ T) = Tᶜ.erase pole := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
        Finset.mem_compl]
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ.erase pole)
      (fun c => c ∈ T)
      (fun c => tiltMass D pole c / (if c ∈ T then jointShare else 1 - jointShare))
    rw [hsetIn, hsetOut] at hsplit
    have hin : ∑ c ∈ T.erase pole,
          tiltMass D pole c / (if c ∈ T then jointShare else 1 - jointShare)
        = (∑ c ∈ T.erase pole, tiltMass D pole c) / jointShare := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun c hc => by rw [ite_eq_left (Finset.mem_of_mem_erase hc)]
    have hout : ∑ c ∈ Tᶜ.erase pole,
          tiltMass D pole c / (if c ∈ T then jointShare else 1 - jointShare)
        = (∑ c ∈ Tᶜ.erase pole, tiltMass D pole c) / (1 - jointShare) := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun c hc => by
        rw [ite_eq_right (Finset.mem_compl.mp (Finset.mem_of_mem_erase hc))]
    rw [← hsplit, hin, hout]
    exact hbudget

/-- **THE SPLIT BUDGET WITH THE CASE I PATTERN AND TWO SHARES.**  With the hypotheses of
`Gtz.inCaseOneSplitBudget_of_joint`, a double exchange that contains the pole dominates. -/
theorem exists_doubleExchange_mem_of_splitBudget_joint (D : WeightedDesign 6 3)
    {T : Finset (Fin 6)} (hT : T.card = 3) (hdom : ¬ Dominates D T)
    (hdomCompl : ¬ Dominates D Tᶜ) (hdet : 0 < (subsetSum D T - 1).det)
    (pole : Fin 6) (hlong : 1 < leverageOf (D.atom pole))
    {jointShare : ℝ} (hhalf : 1 / 2 ≤ jointShare) (hlt : jointShare < 1)
    (hbudget : (∑ c ∈ T.erase pole, tiltMass D pole c) / jointShare
        + (∑ c ∈ Tᶜ.erase pole, tiltMass D pole c) / (1 - jointShare)
      ≤ D.weight pole * (leverageOf (D.atom pole) - 1)) :
    ∃ c ∈ T, ∃ d ∈ Tᶜ, pole ∈ insert c (Tᶜ.erase d)
      ∧ Dominates D (insert c (Tᶜ.erase d)) :=
  exists_doubleExchange_mem_of_inCaseOneSplitBudget D hT hdom hdomCompl hdet pole
    (inCaseOneSplitBudget_of_joint D T pole hlong hhalf hlt hbudget)

/-- **THE CLOSED FORM OF THE SPLIT BUDGET OF THE CASE I PATTERN, THE MEMBERSHIP.**  Let `A` be the
sum of the tilt masses of the atoms of `T` other than the pole, and `B` the sum for the
complement, with `0 < B ≤ A`.  If `(√A + √B)² ≤ t (l - 1)`, the pole is in the split budget of the
pattern. -/
theorem inCaseOneSplitBudget_of_sqrt (D : WeightedDesign 6 3) (T : Finset (Fin 6))
    (pole : Fin 6) (hlong : 1 < leverageOf (D.atom pole))
    (hrestPos : 0 < ∑ c ∈ Tᶜ.erase pole, tiltMass D pole c)
    (hrestLe : ∑ c ∈ Tᶜ.erase pole, tiltMass D pole c ≤ ∑ c ∈ T.erase pole, tiltMass D pole c)
    (hbudget : (Real.sqrt (∑ c ∈ T.erase pole, tiltMass D pole c)
        + Real.sqrt (∑ c ∈ Tᶜ.erase pole, tiltMass D pole c)) ^ 2
      ≤ D.weight pole * (leverageOf (D.atom pole) - 1)) :
    InCaseOneSplitBudget D T pole := by
  obtain ⟨jointShare, hhalf, hlt, hcost⟩ := exists_share_of_sqrt_budget hrestPos hrestLe hbudget
  exact inCaseOneSplitBudget_of_joint D T pole hlong hhalf hlt hcost

/-- **THE CLOSED FORM OF THE SPLIT BUDGET WITH THE CASE I PATTERN.**  Let `A` be the sum of the
tilt masses of the atoms of `T` other than the pole, and `B` the sum for the complement, with
`0 < B ≤ A`.  If `(√A + √B)² ≤ t (l - 1)`, a double exchange that contains the pole dominates. -/
theorem exists_doubleExchange_mem_of_splitBudget_sqrt (D : WeightedDesign 6 3)
    {T : Finset (Fin 6)} (hT : T.card = 3) (hdom : ¬ Dominates D T)
    (hdomCompl : ¬ Dominates D Tᶜ) (hdet : 0 < (subsetSum D T - 1).det)
    (pole : Fin 6) (hlong : 1 < leverageOf (D.atom pole))
    (hrestPos : 0 < ∑ c ∈ Tᶜ.erase pole, tiltMass D pole c)
    (hrestLe : ∑ c ∈ Tᶜ.erase pole, tiltMass D pole c ≤ ∑ c ∈ T.erase pole, tiltMass D pole c)
    (hbudget : (Real.sqrt (∑ c ∈ T.erase pole, tiltMass D pole c)
        + Real.sqrt (∑ c ∈ Tᶜ.erase pole, tiltMass D pole c)) ^ 2
      ≤ D.weight pole * (leverageOf (D.atom pole) - 1)) :
    ∃ c ∈ T, ∃ d ∈ Tᶜ, pole ∈ insert c (Tᶜ.erase d)
      ∧ Dominates D (insert c (Tᶜ.erase d)) :=
  exists_doubleExchange_mem_of_inCaseOneSplitBudget D hT hdom hdomCompl hdet pole
    (inCaseOneSplitBudget_of_sqrt D T pole hlong hrestPos hrestLe hbudget)

/-! ## 6. The smaller window and the chain -/

/-- **AN ATOM IN THE DUAL SPLIT BUDGET.**  The atom is in the split budget of a sharp dual
design. -/
def InDualSplitBudget (D : WeightedDesign 6 3) (pole : Fin 6) : Prop :=
  ∃ (N : NaimarkDual D 3) (F : SharpFrame N),
    InSplitBudget (naimarkSharpDesign F (by norm_num : 2 ≤ 6)) pole

/-- **THE DUAL SPLIT BUDGET COVER.**  If an atom is in the split budget of a sharp dual design,
some dominating triple of the design does not contain the atom.  The complement of a dominating
triple of the sharp dual dominates the design. -/
theorem exists_dominating_triple_not_mem_of_inDualSplitBudget (D : WeightedDesign 6 3)
    (pole : Fin 6) (hin : InDualSplitBudget D pole) :
    ∃ C : Finset (Fin 6), C.card = 3 ∧ pole ∉ C ∧ Dominates D C := by
  have hm : 2 ≤ 6 := by norm_num
  obtain ⟨N, F, hbudget⟩ := hin
  obtain ⟨S, hS, hmem, hSdom⟩ :=
    exists_dominating_triple_mem_of_inSplitBudget (naimarkSharpDesign F hm) pole hbudget
  have hcard : Sᶜ.card = 3 := card_compl_of_naimark' (N := N) hS
  refine ⟨Sᶜ, hcard, fun hinCompl => (Finset.mem_compl.mp hinCompl) hmem, ?_⟩
  exact (dominates_iff_dominates_naimarkSharpDesign_compl_finset F hm Sᶜ hcard).mpr
    (by rwa [compl_compl])

/-- **THE SMALLER WINDOW.**  A `(6,3)` design is in the split window if it is in the open window
`Gtz.InWeightedWindow`, and no atom is in the split budget or in the dual split budget. -/
def InSplitWindow (D : WeightedDesign 6 3) : Prop :=
  InWeightedWindow D ∧ ∀ pole : Fin 6, ¬ InSplitBudget D pole ∧ ¬ InDualSplitBudget D pole

/-- The split window is a part of the open window. -/
theorem inWeightedWindow_of_inSplitWindow {D : WeightedDesign 6 3} (hwin : InSplitWindow D) :
    InWeightedWindow D :=
  hwin.1

/-- **THE CELL OUT OF THE SMALLER WINDOW.**  A `(6,3)` design that is not in the split window has
a dominating triple. -/
theorem hasDominatingSubset_of_not_inSplitWindow (D : WeightedDesign 6 3)
    (hwin : ¬ InSplitWindow D) : HasDominatingSubset D := by
  by_cases hopen : InWeightedWindow D
  · have hsome : ∃ pole : Fin 6, InSplitBudget D pole ∨ InDualSplitBudget D pole := by
      by_contra hnone
      refine hwin ⟨hopen, fun pole => ⟨fun hin => hnone ⟨pole, Or.inl hin⟩,
        fun hin => hnone ⟨pole, Or.inr hin⟩⟩⟩
    obtain ⟨pole, hin | hin⟩ := hsome
    · obtain ⟨C, hC, -, hCdom⟩ := exists_dominating_triple_mem_of_inSplitBudget D pole hin
      exact ⟨C, hC, hCdom⟩
    · obtain ⟨C, hC, -, hCdom⟩ := exists_dominating_triple_not_mem_of_inDualSplitBudget D pole hin
      exact ⟨C, hC, hCdom⟩
  · exact hasDominatingSubset_of_not_inWeightedWindow D hopen

/-- **THE WINDOW LAW ON THE SMALLER WINDOW.**  The statement of `Gtz.LawW` with the split window
in the place of the open window.  It is weaker than `Gtz.LawW`.  OPEN. -/
def LawWSplit : Prop :=
  ∀ D : WeightedDesign 6 3, ∀ T : Finset (Fin 6), T.card = 3 → ¬ Dominates D T →
    ¬ Dominates D Tᶜ → 0 < (subsetSum D T - 1).det → InSplitWindow D →
      0 ≤ lawWPhiA D T ∨ 0 ≤ lawWPsiA D T ∨ 0 ≤ lawWPhiOne D T ∨ 0 ≤ lawWPsiOne D T

/-- The window law gives the window law on the smaller window. -/
theorem lawWSplit_of_lawW (hlaw : LawW) : LawWSplit :=
  fun D T hT hdom hdomCompl hdet hwin => hlaw D T hT hdom hdomCompl hdet hwin.1

/-- **THE LAW ON THE SMALLER WINDOW GIVES THE STRICT FORM OF WEIGHTED CASE I.**  In the split
window the law gives a nonnegative certificate value, and the soundness theorem of that value
gives a double exchange that dominates.  Out of the split window the design has a dominating
triple, and `Gtz.exists_doubleExchange_of_hasDominatingSubset` gives the double exchange. -/
theorem weightedCaseOneStrict_of_lawWSplit (hlaw : LawWSplit) : WeightedCaseOneStrict := by
  intro D T hT hdom hdomCompl hdet
  by_cases hwin : InSplitWindow D
  · rcases hlaw D T hT hdom hdomCompl hdet hwin with hval | hval | hval | hval
    · exact exists_doubleExchange_of_lawWPhiA_nonneg D hT hdet.le hdom hval
    · exact exists_doubleExchange_of_lawWPsiA_nonneg D hT hdet.le hdom hval
    · exact exists_doubleExchange_of_lawWPhiOne_nonneg D hT hdet.le hdom hval
    · exact exists_doubleExchange_of_lawWPsiOne_nonneg D hT hdet.le hdom hval
  · exact exists_doubleExchange_of_hasDominatingSubset D hT hdom hdomCompl hdet
      (hasDominatingSubset_of_not_inSplitWindow D hwin)

/-- **THE CHAIN FROM THE LAW ON THE SMALLER WINDOW WITH TWO OPEN STATEMENTS.**  The law
`Gtz.LawWSplit` and the weighted determinant statement give `Gtz.GtzWeighted 6 3`. -/
theorem gtzWeighted_six_three_of_lawWSplit_of_someDeterminantNonneg (hlaw : LawWSplit)
    (hW : WeightedSomeDeterminantNonneg) : GtzWeighted 6 3 :=
  gtzWeighted_six_three_of_weightedCaseOneStrict_of_someDeterminantNonneg
    (weightedCaseOneStrict_of_lawWSplit hlaw) hW

/-- **THE WINDOW LAW ON THE SMALLER WINDOW WITHOUT THE CASE I BUDGET.**  The statement of
`Gtz.LawWSplit` with one more hypothesis: no atom is in the split budget of the pattern `T`
(`Gtz.InCaseOneSplitBudget`).  It is weaker than `Gtz.LawWSplit`.  OPEN. -/
def LawWSplitCaseOne : Prop :=
  ∀ D : WeightedDesign 6 3, ∀ T : Finset (Fin 6), T.card = 3 → ¬ Dominates D T →
    ¬ Dominates D Tᶜ → 0 < (subsetSum D T - 1).det → InSplitWindow D →
    (∀ pole : Fin 6, ¬ InCaseOneSplitBudget D T pole) →
      0 ≤ lawWPhiA D T ∨ 0 ≤ lawWPsiA D T ∨ 0 ≤ lawWPhiOne D T ∨ 0 ≤ lawWPsiOne D T

/-- The law on the smaller window gives the law without the Case I budget. -/
theorem lawWSplitCaseOne_of_lawWSplit (hlaw : LawWSplit) : LawWSplitCaseOne :=
  fun D T hT hdom hdomCompl hdet hwin _ => hlaw D T hT hdom hdomCompl hdet hwin

/-- **THE LAW WITHOUT THE CASE I BUDGET GIVES THE STRICT FORM OF WEIGHTED CASE I.**  If an atom is
in the split budget of the pattern, lemma B-CI gives the double exchange.  If no atom is in that
budget, the proof is the proof of `Gtz.weightedCaseOneStrict_of_lawWSplit`. -/
theorem weightedCaseOneStrict_of_lawWSplitCaseOne (hlaw : LawWSplitCaseOne) :
    WeightedCaseOneStrict := by
  intro D T hT hdom hdomCompl hdet
  by_cases hwin : InSplitWindow D
  · by_cases hsome : ∃ pole : Fin 6, InCaseOneSplitBudget D T pole
    · obtain ⟨pole, hin⟩ := hsome
      obtain ⟨c, hc, d, hd, -, hCdom⟩ :=
        exists_doubleExchange_mem_of_inCaseOneSplitBudget D hT hdom hdomCompl hdet pole hin
      exact ⟨c, hc, d, hd, hCdom⟩
    · rcases hlaw D T hT hdom hdomCompl hdet hwin (fun pole hin => hsome ⟨pole, hin⟩) with
        hval | hval | hval | hval
      · exact exists_doubleExchange_of_lawWPhiA_nonneg D hT hdet.le hdom hval
      · exact exists_doubleExchange_of_lawWPsiA_nonneg D hT hdet.le hdom hval
      · exact exists_doubleExchange_of_lawWPhiOne_nonneg D hT hdet.le hdom hval
      · exact exists_doubleExchange_of_lawWPsiOne_nonneg D hT hdet.le hdom hval
  · exact exists_doubleExchange_of_hasDominatingSubset D hT hdom hdomCompl hdet
      (hasDominatingSubset_of_not_inSplitWindow D hwin)

/-- **THE CHAIN FROM THE LAW WITHOUT THE CASE I BUDGET.**  The law `Gtz.LawWSplitCaseOne` and the
weighted determinant statement give `Gtz.GtzWeighted 6 3`. -/
theorem gtzWeighted_six_three_of_lawWSplitCaseOne_of_someDeterminantNonneg
    (hlaw : LawWSplitCaseOne) (hW : WeightedSomeDeterminantNonneg) : GtzWeighted 6 3 :=
  gtzWeighted_six_three_of_weightedCaseOneStrict_of_someDeterminantNonneg
    (weightedCaseOneStrict_of_lawWSplitCaseOne hlaw) hW

end Gtz
