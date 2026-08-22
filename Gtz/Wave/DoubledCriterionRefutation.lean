/-
# A kernel witness: the criterion form of the doubled co-leverage criterion is unusable

`Gtz/Wave/PrimitiveTiePackage.lean` proves two things about the residual cell, and they are
not the same strength.

* `Gtz.exists_triple_dominates_iff_tripleChartGapDet_nonneg` — every all-heavy `(6,3)`
  design carries ONE triple of co-leverage total below two at which domination is exactly
  the sign of the chart gap determinant.  That is an existential over one complementary
  pair, and it stays TRUE.

* `Gtz.gtzWeightedHeavy_six_three_of_tripleChartGapDet_nonneg` — the CRITERION form.  It
  says `Gtz.GtzWeightedHeavy 6 3` follows if, at every all-heavy `(6,3)` design, EVERY
  triple of co-leverage total below two has a nonnegative chart gap determinant.

**This module refutes the hypothesis of the second.**
`Gtz.not_forall_tripleChartGapDet_nonneg` exhibits an all-heavy `(6,3)` design and a triple
of co-leverage total below two whose chart gap determinant is STRICTLY NEGATIVE.  In fact
all TEN triples of co-leverage total below two are refused
(`Gtz.refutingDesign_low_triples_all_refused`), which is the fewest a `(6,3)` design can
have, since the totals of a complementary pair sum below four.  So the trace split leaves
NO dominator on its low side at this design, and the criterion can never be discharged.

`Gtz.GtzWeighted 6 3` itself is untouched: the witness carries four dominating triples, all
of co-leverage total ABOVE two.  What dies is the ROUTE that looks for the dominator among
the triples the trace split leaves below two.

## The construction

Rational Parseval frames give exact designs.  Let `Gtz.refutingNum` be the `6 x 3` integer
matrix of the module and `Gtz.refutingScale` the integer `6014235281649273`.  Then

  **`Gtz.refutingNum_col_dot`:**  `∑_c Num c i · Num c j = Scale² · [i = j]` ,

six integer identities: the three columns are pairwise orthogonal of common square norm.
Put `t = (1/120, 1/120, 1/8, 11/60, 1/3, 41/120)` and

    `g_c := Num_c / (Scale · √t_c)` .

Then `t_c · g_c g_cᵀ = Num_c Num_cᵀ / Scale²`, so Parseval is EXACTLY that integer identity
(`Gtz.refutingParseval`), and the square root cancels out of every scalar the campaign
reads: the leverage is `|Num_c|²/(Scale² t_c)` (`Gtz.leverageOf_refutingAtom`), the share is
`|Num_c|²/Scale²` (`Gtz.weight_mul_leverageOf_refutingAtom`), and the co-leverage ratio is
`(1 - |Num_c|²/Scale²)/(1 - t_c)` (`Gtz.coLeverageRatio_refutingDesign`).  The six leverages
are `27.31, 74.06, 4.644, 3.724, 1.3258, 1.3176`, so the design is ALL-HEAVY
(`Gtz.allHeavy_refutingDesign`), and the six co-leverage ratios are
`0.7789, 0.3861, 0.4794, 0.3886, 0.8371, 0.8352`.

## The ten refusals

`Gtz.quadForm_subsetSum_sub_one` reads the gap of a subset at a probe as the total of the
selected squared pairings less the probe's own square norm, so an integer probe at which
the total falls short refuses the subset (`Gtz.not_dominates_refuting_of_probe`).  The ten
probes are

    `{0,1,2} ↦ (2,-5,0)` , `{0,1,3} ↦ (1,-2,0)` , `{0,2,3} ↦ (1,-1,0)` ,
    `{1,2,3} ↦ (2,-6,-1)` , `{1,2,4} ↦ (0,-3,-2)` , `{1,2,5} ↦ (0,-3,-2)` ,
    `{1,3,4} ↦ (6,-7,5)` , `{1,3,5} ↦ (6,-7,5)` , `{2,3,4} ↦ (5,-2,-3)` ,
    `{2,3,5} ↦ (3,-1,-2)` .

Each refusal is one rational inequality in the integer frame, and each co-leverage total is
another (`Gtz.coLeverageRatio_sum_refuting_012` and its nine siblings).

## How it was found, and the lesson

Plain random sampling of `1300609` all-heavy designs found ZERO designs whose low-trace
triples all fail — the statement looked like a theorem.  An adversarial descent on the
fourteen chart parameters of the corank chart, maximising
`min over the triples of co-leverage total at most two of λ_max(S_C)`, broke it at the first
serious budget and reached `1.0080` at `400000` restarts.  The numeric point was confirmed
at `256` bits (Parseval residual `4.5e-77`, refusal margin `0.0201` in `λ_min`) and then
rationalised EXACTLY through the Cayley transform of a rational skew generator, which is the
well-conditioned coordinate; rationalising the atom directions instead is ill-conditioned
and destroys the property.

This is the campaign's own rule about sampling, applied to the campaign's own criterion.

## Scope

Nothing here bears on `Gtz.GtzWeighted 6 3`, which stays open, and nothing here weakens
`Gtz.gtzWeightedHeavy_six_three_of_tripleChartGapDet_nonneg`, which stays a theorem.  What
is closed is its use: the hypothesis is false, so the implication is vacuous as a route.
Every statement is over `ℝ` and every proof is a rational identity, so the module is
FIELD-BLIND and says nothing about the hinge.
-/
import Gtz.Wave.FourSetCoweightCap
import Gtz.Wave.PrimitiveTiePackage

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4000000

namespace Gtz

open Matrix Finset

/-- The integer frame of the witness. -/
def refutingNum : Fin 6 → Fin 3 → ℤ :=
  ![![2842242802055, 4155839316032, -2869135385587328],
    ![3796630293393344, 1568493063694727, -2334156735012224],
    ![-1047745547235712, 1747352252865920, -4104436855344761],
    ![-3481344410229376, -2816621523326656, -2153894880564608],
    ![2064557048497088, -3353446082199616, -690574522112000],
    ![-2068016179601152, 3388014305414528, 726802773782272]]

/-- The common denominator of the witness frame. -/
def refutingScale : ℤ := 6014235281649273

/-- The rational weights of the witness. -/
noncomputable def refutingWeight : Fin 6 → ℝ :=
  ![1/120, 1/120, 1/8, 11/60, 1/3, 41/120]

/-! ### Entry lemmas, so the frame reduces without unfolding the vector literals -/

@[simp] theorem refutingNum_0_0 : refutingNum 0 0 = 2842242802055 := rfl
@[simp] theorem refutingNum_0_1 : refutingNum 0 1 = 4155839316032 := rfl
@[simp] theorem refutingNum_0_2 : refutingNum 0 2 = -2869135385587328 := rfl
@[simp] theorem refutingNum_1_0 : refutingNum 1 0 = 3796630293393344 := rfl
@[simp] theorem refutingNum_1_1 : refutingNum 1 1 = 1568493063694727 := rfl
@[simp] theorem refutingNum_1_2 : refutingNum 1 2 = -2334156735012224 := rfl
@[simp] theorem refutingNum_2_0 : refutingNum 2 0 = -1047745547235712 := rfl
@[simp] theorem refutingNum_2_1 : refutingNum 2 1 = 1747352252865920 := rfl
@[simp] theorem refutingNum_2_2 : refutingNum 2 2 = -4104436855344761 := rfl
@[simp] theorem refutingNum_3_0 : refutingNum 3 0 = -3481344410229376 := rfl
@[simp] theorem refutingNum_3_1 : refutingNum 3 1 = -2816621523326656 := rfl
@[simp] theorem refutingNum_3_2 : refutingNum 3 2 = -2153894880564608 := rfl
@[simp] theorem refutingNum_4_0 : refutingNum 4 0 = 2064557048497088 := rfl
@[simp] theorem refutingNum_4_1 : refutingNum 4 1 = -3353446082199616 := rfl
@[simp] theorem refutingNum_4_2 : refutingNum 4 2 = -690574522112000 := rfl
@[simp] theorem refutingNum_5_0 : refutingNum 5 0 = -2068016179601152 := rfl
@[simp] theorem refutingNum_5_1 : refutingNum 5 1 = 3388014305414528 := rfl
@[simp] theorem refutingNum_5_2 : refutingNum 5 2 = 726802773782272 := rfl
@[simp] theorem refutingWeight_0 : refutingWeight 0 = 1/120 := rfl
@[simp] theorem refutingWeight_1 : refutingWeight 1 = 1/120 := rfl
@[simp] theorem refutingWeight_2 : refutingWeight 2 = 1/8 := rfl
@[simp] theorem refutingWeight_3 : refutingWeight 3 = 11/60 := rfl
@[simp] theorem refutingWeight_4 : refutingWeight 4 = 1/3 := rfl
@[simp] theorem refutingWeight_5 : refutingWeight 5 = 41/120 := rfl

theorem refutingWeight_pos (label : Fin 6) : 0 < refutingWeight label := by
  fin_cases label <;> simp [refutingWeight] <;> norm_num

theorem refutingWeight_sum : ∑ label, refutingWeight label = 1 := by
  simp [Fin.sum_univ_six, refutingWeight]
  norm_num

theorem refutingNum_col_dot (i j : Fin 3) :
    (∑ label, refutingNum label i * refutingNum label j)
      = if i = j then refutingScale ^ 2 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_six, refutingNum, refutingScale]

/-- The atoms of the witness: the integer rows, scaled by the frame denominator and by the
square root of the weight. -/
noncomputable def refutingAtom (label : Fin 6) : Fin 3 → ℝ :=
  fun coord => (refutingNum label coord : ℝ)
    / ((refutingScale : ℝ) * Real.sqrt (refutingWeight label))

/-- **THE RANK-ONE ATOM IS RATIONAL.**  The square root cancels against itself. -/
theorem atomMatrix_refutingAtom (label : Fin 6) (rowCoord colCoord : Fin 3) :
    atomMatrix (refutingAtom label) rowCoord colCoord
      = (refutingNum label rowCoord : ℝ) * (refutingNum label colCoord : ℝ)
        / ((refutingScale : ℝ) ^ 2 * refutingWeight label) := by
  have hw := refutingWeight_pos label
  have hsq : Real.sqrt (refutingWeight label) ^ 2 = refutingWeight label :=
    Real.sq_sqrt hw.le
  have hentry : atomMatrix (refutingAtom label) rowCoord colCoord
      = refutingAtom label rowCoord * refutingAtom label colCoord := rfl
  rw [hentry, refutingAtom, refutingAtom, div_mul_div_comm,
    show ((refutingScale : ℝ) * Real.sqrt (refutingWeight label))
        * ((refutingScale : ℝ) * Real.sqrt (refutingWeight label))
      = (refutingScale : ℝ) ^ 2 * Real.sqrt (refutingWeight label) ^ 2 by ring, hsq]

/-- **PARSEVAL.**  The weight cancels against its own reciprocal and the integer identity
closes the sum. -/
theorem refutingParseval :
    (∑ label, refutingWeight label • atomMatrix (refutingAtom label))
      = (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext rowCoord colCoord
  have hscale : ((refutingScale : ℝ)) ^ 2 ≠ 0 := by
    simp [refutingScale]
  have hterm : ∀ label : Fin 6,
      (refutingWeight label • atomMatrix (refutingAtom label)) rowCoord colCoord
        = (refutingNum label rowCoord : ℝ) * (refutingNum label colCoord : ℝ)
            / (refutingScale : ℝ) ^ 2 := by
    intro label
    have hw := refutingWeight_pos label
    rw [Matrix.smul_apply, atomMatrix_refutingAtom, smul_eq_mul]
    field_simp
  rw [Matrix.sum_apply]
  rw [Finset.sum_congr rfl fun label (_ : label ∈ Finset.univ) => hterm label, ← Finset.sum_div]
  have hcast : (∑ label, (refutingNum label rowCoord : ℝ) * (refutingNum label colCoord : ℝ))
      = ((∑ label, refutingNum label rowCoord * refutingNum label colCoord : ℤ) : ℝ) := by
    push_cast
    rfl
  rw [hcast, refutingNum_col_dot]
  by_cases hcoord : rowCoord = colCoord
  · have hne : ((refutingScale : ℝ)) ≠ 0 := by simp [refutingScale]
    rw [if_pos hcoord, hcoord, Matrix.one_apply_eq]
    push_cast
    field_simp
  · rw [if_neg hcoord, Matrix.one_apply_ne hcoord]
    push_cast
    simp

/-- **THE WITNESS DESIGN.** -/
noncomputable def refutingDesign : WeightedDesign 6 3 where
  atom := refutingAtom
  weight := refutingWeight
  weight_pos := refutingWeight_pos
  weight_sum_one := refutingWeight_sum
  isParseval := refutingParseval

@[simp] theorem refutingDesign_atom (label : Fin 6) :
    refutingDesign.atom label = refutingAtom label := rfl

@[simp] theorem refutingDesign_weight (label : Fin 6) :
    refutingDesign.weight label = refutingWeight label := rfl

/-! ## Part 2 — the leverages, the co-leverage data, and all-heaviness

Every scalar of the design is rational: the square root cancels in the leverage exactly as
it does in the rank-one atom. -/

/-- **THE LEVERAGE IS RATIONAL.** -/
theorem leverageOf_refutingAtom (label : Fin 6) :
    leverageOf (refutingAtom label)
      = (∑ coord, ((refutingNum label coord : ℝ)) ^ 2)
        / ((refutingScale : ℝ) ^ 2 * refutingWeight label) := by
  have hw := refutingWeight_pos label
  have hsq : Real.sqrt (refutingWeight label) ^ 2 = refutingWeight label :=
    Real.sq_sqrt hw.le
  rw [leverageOf, Finset.sum_div]
  refine Finset.sum_congr rfl fun coord _ => ?_
  rw [refutingAtom, div_pow, mul_pow, hsq]

/-- **THE SHARE IS WEIGHT-FREE.**  `t_c · l_c = |Num_c|² / Scale²`. -/
theorem weight_mul_leverageOf_refutingAtom (label : Fin 6) :
    refutingWeight label * leverageOf (refutingAtom label)
      = (∑ coord, ((refutingNum label coord : ℝ)) ^ 2) / (refutingScale : ℝ) ^ 2 := by
  have hw := refutingWeight_pos label
  have hscale : ((refutingScale : ℝ)) ^ 2 ≠ 0 := by simp [refutingScale]
  rw [leverageOf_refutingAtom]
  field_simp

/-- **THE WITNESS IS ALL-HEAVY.**  Six rational inequalities in the integer frame. -/
theorem allHeavy_refutingDesign : AllHeavy refutingDesign := by
  intro label
  have hw := refutingWeight_pos label
  have hlev := leverageOf_refutingAtom label
  have hden : (0:ℝ) < (refutingScale : ℝ) ^ 2 * refutingWeight label := by
    have : (0:ℝ) < (refutingScale : ℝ) ^ 2 := by simp [refutingScale]
    exact mul_pos this hw
  have hgoal : 1 < leverageOf (refutingAtom label) := by
    rw [hlev, lt_div_iff₀ hden]
    fin_cases label <;>
      simp [Fin.sum_univ_three, refutingNum, refutingScale, refutingWeight] <;> norm_num
  exact hgoal

/-! ## Part 3 — the ten refusals

`Gtz.quadForm_subsetSum_sub_one` reads the gap of a subset at a probe as the total of the
selected squared pairings less the probe's own square norm, so an integer probe at which
the total falls short refuses the subset outright. -/

/-- **THE SQUARED READING AT A PROBE IS RATIONAL.** -/
theorem sq_refutingAtom_dotProduct (label : Fin 6) (probe : Fin 3 → ℝ) :
    (refutingAtom label ⬝ᵥ probe) ^ 2
      = (∑ coord, (refutingNum label coord : ℝ) * probe coord) ^ 2
        / ((refutingScale : ℝ) ^ 2 * refutingWeight label) := by
  have hw := refutingWeight_pos label
  have hsq : Real.sqrt (refutingWeight label) ^ 2 = refutingWeight label := Real.sq_sqrt hw.le
  have hdot : refutingAtom label ⬝ᵥ probe
      = (∑ coord, (refutingNum label coord : ℝ) * probe coord)
        / ((refutingScale : ℝ) * Real.sqrt (refutingWeight label)) := by
    rw [dotProduct, Finset.sum_div]
    exact Finset.sum_congr rfl fun coord _ => by rw [refutingAtom]; ring
  rw [hdot, div_pow, mul_pow, hsq]

/-- **A SHORT PROBE REFUSES A SUBSET OF THE WITNESS.** -/
theorem not_dominates_refuting_of_probe (C : Finset (Fin 6)) (probe : Fin 3 → ℝ)
    (hshort : (∑ index ∈ C, (refutingAtom index ⬝ᵥ probe) ^ 2) < probe ⬝ᵥ probe) :
    ¬ Dominates refutingDesign C := by
  intro hdom
  have hquad := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hdom).2 probe
  rw [star_trivial, quadForm_subsetSum_sub_one refutingDesign C probe] at hquad
  simp only [refutingDesign_atom] at hquad
  linarith

/-- The triple `{0,1,3}` of the witness is refused by the probe `(1,-2,0)`. -/
theorem not_dominates_refuting_013 :
    ¬ Dominates refutingDesign ({0, 1, 3} : Finset (Fin 6)) := by
  refine not_dominates_refuting_of_probe _ ![1, -2, 0] ?_
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    sq_refutingAtom_dotProduct, sq_refutingAtom_dotProduct, sq_refutingAtom_dotProduct]
  simp only [dotProduct, Fin.sum_univ_three, refutingScale, refutingNum_0_0, refutingNum_0_1,
    refutingNum_0_2, refutingNum_1_0, refutingNum_1_1, refutingNum_1_2, refutingNum_2_0,
    refutingNum_2_1, refutingNum_2_2, refutingNum_3_0, refutingNum_3_1, refutingNum_3_2,
    refutingNum_4_0, refutingNum_4_1, refutingNum_4_2, refutingNum_5_0, refutingNum_5_1,
    refutingNum_5_2, refutingWeight_0, refutingWeight_1, refutingWeight_2, refutingWeight_3,
    refutingWeight_4, refutingWeight_5, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  norm_num


/-! ## Part 4 — the co-leverage data of the witness -/

/-- **THE CO-LEVERAGE SCORE OF THE WITNESS IS WEIGHT-FREE.** -/
theorem coLeverageScore_refutingDesign (label : Fin 6) :
    coLeverageScore refutingDesign label
      = 1 - (∑ coord, ((refutingNum label coord : ℝ)) ^ 2) / (refutingScale : ℝ) ^ 2 := by
  rw [coLeverageScore, refutingDesign_weight, refutingDesign_atom,
    weight_mul_leverageOf_refutingAtom]

/-- **THE CO-LEVERAGE RATIO OF THE WITNESS.** -/
theorem coLeverageRatio_refutingDesign (label : Fin 6) :
    coLeverageRatio refutingDesign label
      = (1 - (∑ coord, ((refutingNum label coord : ℝ)) ^ 2) / (refutingScale : ℝ) ^ 2)
        / (1 - refutingWeight label) := by
  rw [coLeverageRatio, coLeverageScore_refutingDesign, refutingDesign_weight]

/-- The co-leverage total of `{0,1,2}` is below two. -/
theorem coLeverageRatio_sum_refuting_012 :
    (∑ index ∈ ({0, 1, 2} : Finset (Fin 6)),
      coLeverageRatio refutingDesign index) < 2 := by
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    coLeverageRatio_refutingDesign, coLeverageRatio_refutingDesign,
    coLeverageRatio_refutingDesign]
  simp only [Fin.sum_univ_three, refutingScale, refutingNum_0_0, refutingNum_0_1,
    refutingNum_0_2, refutingNum_1_0, refutingNum_1_1, refutingNum_1_2, refutingNum_2_0,
    refutingNum_2_1, refutingNum_2_2, refutingNum_3_0, refutingNum_3_1, refutingNum_3_2,
    refutingNum_4_0, refutingNum_4_1, refutingNum_4_2, refutingNum_5_0, refutingNum_5_1,
    refutingNum_5_2, refutingWeight_0, refutingWeight_1, refutingWeight_2, refutingWeight_3,
    refutingWeight_4, refutingWeight_5]
  norm_num
/-- The co-leverage total of `{0,1,3}` is below two. -/
theorem coLeverageRatio_sum_refuting_013 :
    (∑ index ∈ ({0, 1, 3} : Finset (Fin 6)),
      coLeverageRatio refutingDesign index) < 2 := by
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    coLeverageRatio_refutingDesign, coLeverageRatio_refutingDesign,
    coLeverageRatio_refutingDesign]
  simp only [Fin.sum_univ_three, refutingScale, refutingNum_0_0, refutingNum_0_1,
    refutingNum_0_2, refutingNum_1_0, refutingNum_1_1, refutingNum_1_2, refutingNum_2_0,
    refutingNum_2_1, refutingNum_2_2, refutingNum_3_0, refutingNum_3_1, refutingNum_3_2,
    refutingNum_4_0, refutingNum_4_1, refutingNum_4_2, refutingNum_5_0, refutingNum_5_1,
    refutingNum_5_2, refutingWeight_0, refutingWeight_1, refutingWeight_2, refutingWeight_3,
    refutingWeight_4, refutingWeight_5]
  norm_num
/-- The co-leverage total of `{0,2,3}` is below two. -/
theorem coLeverageRatio_sum_refuting_023 :
    (∑ index ∈ ({0, 2, 3} : Finset (Fin 6)),
      coLeverageRatio refutingDesign index) < 2 := by
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    coLeverageRatio_refutingDesign, coLeverageRatio_refutingDesign,
    coLeverageRatio_refutingDesign]
  simp only [Fin.sum_univ_three, refutingScale, refutingNum_0_0, refutingNum_0_1,
    refutingNum_0_2, refutingNum_1_0, refutingNum_1_1, refutingNum_1_2, refutingNum_2_0,
    refutingNum_2_1, refutingNum_2_2, refutingNum_3_0, refutingNum_3_1, refutingNum_3_2,
    refutingNum_4_0, refutingNum_4_1, refutingNum_4_2, refutingNum_5_0, refutingNum_5_1,
    refutingNum_5_2, refutingWeight_0, refutingWeight_1, refutingWeight_2, refutingWeight_3,
    refutingWeight_4, refutingWeight_5]
  norm_num
/-- The co-leverage total of `{1,2,3}` is below two. -/
theorem coLeverageRatio_sum_refuting_123 :
    (∑ index ∈ ({1, 2, 3} : Finset (Fin 6)),
      coLeverageRatio refutingDesign index) < 2 := by
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    coLeverageRatio_refutingDesign, coLeverageRatio_refutingDesign,
    coLeverageRatio_refutingDesign]
  simp only [Fin.sum_univ_three, refutingScale, refutingNum_0_0, refutingNum_0_1,
    refutingNum_0_2, refutingNum_1_0, refutingNum_1_1, refutingNum_1_2, refutingNum_2_0,
    refutingNum_2_1, refutingNum_2_2, refutingNum_3_0, refutingNum_3_1, refutingNum_3_2,
    refutingNum_4_0, refutingNum_4_1, refutingNum_4_2, refutingNum_5_0, refutingNum_5_1,
    refutingNum_5_2, refutingWeight_0, refutingWeight_1, refutingWeight_2, refutingWeight_3,
    refutingWeight_4, refutingWeight_5]
  norm_num
/-- The co-leverage total of `{1,2,4}` is below two. -/
theorem coLeverageRatio_sum_refuting_124 :
    (∑ index ∈ ({1, 2, 4} : Finset (Fin 6)),
      coLeverageRatio refutingDesign index) < 2 := by
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    coLeverageRatio_refutingDesign, coLeverageRatio_refutingDesign,
    coLeverageRatio_refutingDesign]
  simp only [Fin.sum_univ_three, refutingScale, refutingNum_0_0, refutingNum_0_1,
    refutingNum_0_2, refutingNum_1_0, refutingNum_1_1, refutingNum_1_2, refutingNum_2_0,
    refutingNum_2_1, refutingNum_2_2, refutingNum_3_0, refutingNum_3_1, refutingNum_3_2,
    refutingNum_4_0, refutingNum_4_1, refutingNum_4_2, refutingNum_5_0, refutingNum_5_1,
    refutingNum_5_2, refutingWeight_0, refutingWeight_1, refutingWeight_2, refutingWeight_3,
    refutingWeight_4, refutingWeight_5]
  norm_num
/-- The co-leverage total of `{1,2,5}` is below two. -/
theorem coLeverageRatio_sum_refuting_125 :
    (∑ index ∈ ({1, 2, 5} : Finset (Fin 6)),
      coLeverageRatio refutingDesign index) < 2 := by
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    coLeverageRatio_refutingDesign, coLeverageRatio_refutingDesign,
    coLeverageRatio_refutingDesign]
  simp only [Fin.sum_univ_three, refutingScale, refutingNum_0_0, refutingNum_0_1,
    refutingNum_0_2, refutingNum_1_0, refutingNum_1_1, refutingNum_1_2, refutingNum_2_0,
    refutingNum_2_1, refutingNum_2_2, refutingNum_3_0, refutingNum_3_1, refutingNum_3_2,
    refutingNum_4_0, refutingNum_4_1, refutingNum_4_2, refutingNum_5_0, refutingNum_5_1,
    refutingNum_5_2, refutingWeight_0, refutingWeight_1, refutingWeight_2, refutingWeight_3,
    refutingWeight_4, refutingWeight_5]
  norm_num
/-- The co-leverage total of `{1,3,4}` is below two. -/
theorem coLeverageRatio_sum_refuting_134 :
    (∑ index ∈ ({1, 3, 4} : Finset (Fin 6)),
      coLeverageRatio refutingDesign index) < 2 := by
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    coLeverageRatio_refutingDesign, coLeverageRatio_refutingDesign,
    coLeverageRatio_refutingDesign]
  simp only [Fin.sum_univ_three, refutingScale, refutingNum_0_0, refutingNum_0_1,
    refutingNum_0_2, refutingNum_1_0, refutingNum_1_1, refutingNum_1_2, refutingNum_2_0,
    refutingNum_2_1, refutingNum_2_2, refutingNum_3_0, refutingNum_3_1, refutingNum_3_2,
    refutingNum_4_0, refutingNum_4_1, refutingNum_4_2, refutingNum_5_0, refutingNum_5_1,
    refutingNum_5_2, refutingWeight_0, refutingWeight_1, refutingWeight_2, refutingWeight_3,
    refutingWeight_4, refutingWeight_5]
  norm_num
/-- The co-leverage total of `{1,3,5}` is below two. -/
theorem coLeverageRatio_sum_refuting_135 :
    (∑ index ∈ ({1, 3, 5} : Finset (Fin 6)),
      coLeverageRatio refutingDesign index) < 2 := by
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    coLeverageRatio_refutingDesign, coLeverageRatio_refutingDesign,
    coLeverageRatio_refutingDesign]
  simp only [Fin.sum_univ_three, refutingScale, refutingNum_0_0, refutingNum_0_1,
    refutingNum_0_2, refutingNum_1_0, refutingNum_1_1, refutingNum_1_2, refutingNum_2_0,
    refutingNum_2_1, refutingNum_2_2, refutingNum_3_0, refutingNum_3_1, refutingNum_3_2,
    refutingNum_4_0, refutingNum_4_1, refutingNum_4_2, refutingNum_5_0, refutingNum_5_1,
    refutingNum_5_2, refutingWeight_0, refutingWeight_1, refutingWeight_2, refutingWeight_3,
    refutingWeight_4, refutingWeight_5]
  norm_num
/-- The co-leverage total of `{2,3,4}` is below two. -/
theorem coLeverageRatio_sum_refuting_234 :
    (∑ index ∈ ({2, 3, 4} : Finset (Fin 6)),
      coLeverageRatio refutingDesign index) < 2 := by
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    coLeverageRatio_refutingDesign, coLeverageRatio_refutingDesign,
    coLeverageRatio_refutingDesign]
  simp only [Fin.sum_univ_three, refutingScale, refutingNum_0_0, refutingNum_0_1,
    refutingNum_0_2, refutingNum_1_0, refutingNum_1_1, refutingNum_1_2, refutingNum_2_0,
    refutingNum_2_1, refutingNum_2_2, refutingNum_3_0, refutingNum_3_1, refutingNum_3_2,
    refutingNum_4_0, refutingNum_4_1, refutingNum_4_2, refutingNum_5_0, refutingNum_5_1,
    refutingNum_5_2, refutingWeight_0, refutingWeight_1, refutingWeight_2, refutingWeight_3,
    refutingWeight_4, refutingWeight_5]
  norm_num
/-- The co-leverage total of `{2,3,5}` is below two. -/
theorem coLeverageRatio_sum_refuting_235 :
    (∑ index ∈ ({2, 3, 5} : Finset (Fin 6)),
      coLeverageRatio refutingDesign index) < 2 := by
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    coLeverageRatio_refutingDesign, coLeverageRatio_refutingDesign,
    coLeverageRatio_refutingDesign]
  simp only [Fin.sum_univ_three, refutingScale, refutingNum_0_0, refutingNum_0_1,
    refutingNum_0_2, refutingNum_1_0, refutingNum_1_1, refutingNum_1_2, refutingNum_2_0,
    refutingNum_2_1, refutingNum_2_2, refutingNum_3_0, refutingNum_3_1, refutingNum_3_2,
    refutingNum_4_0, refutingNum_4_1, refutingNum_4_2, refutingNum_5_0, refutingNum_5_1,
    refutingNum_5_2, refutingWeight_0, refutingWeight_1, refutingWeight_2, refutingWeight_3,
    refutingWeight_4, refutingWeight_5]
  norm_num
/-- The triple `{0,1,2}` of the witness is refused by the probe `(2,-5,0)`. -/
theorem not_dominates_refuting_012 :
    ¬ Dominates refutingDesign ({0, 1, 2} : Finset (Fin 6)) := by
  refine not_dominates_refuting_of_probe _ ![2, -5, 0] ?_
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    sq_refutingAtom_dotProduct, sq_refutingAtom_dotProduct, sq_refutingAtom_dotProduct]
  simp only [dotProduct, Fin.sum_univ_three, refutingScale, refutingNum_0_0, refutingNum_0_1,
    refutingNum_0_2, refutingNum_1_0, refutingNum_1_1, refutingNum_1_2, refutingNum_2_0,
    refutingNum_2_1, refutingNum_2_2, refutingNum_3_0, refutingNum_3_1, refutingNum_3_2,
    refutingNum_4_0, refutingNum_4_1, refutingNum_4_2, refutingNum_5_0, refutingNum_5_1,
    refutingNum_5_2, refutingWeight_0, refutingWeight_1, refutingWeight_2, refutingWeight_3,
    refutingWeight_4, refutingWeight_5, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  norm_num
/-- The triple `{0,2,3}` of the witness is refused by the probe `(1,-1,0)`. -/
theorem not_dominates_refuting_023 :
    ¬ Dominates refutingDesign ({0, 2, 3} : Finset (Fin 6)) := by
  refine not_dominates_refuting_of_probe _ ![1, -1, 0] ?_
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    sq_refutingAtom_dotProduct, sq_refutingAtom_dotProduct, sq_refutingAtom_dotProduct]
  simp only [dotProduct, Fin.sum_univ_three, refutingScale, refutingNum_0_0, refutingNum_0_1,
    refutingNum_0_2, refutingNum_1_0, refutingNum_1_1, refutingNum_1_2, refutingNum_2_0,
    refutingNum_2_1, refutingNum_2_2, refutingNum_3_0, refutingNum_3_1, refutingNum_3_2,
    refutingNum_4_0, refutingNum_4_1, refutingNum_4_2, refutingNum_5_0, refutingNum_5_1,
    refutingNum_5_2, refutingWeight_0, refutingWeight_1, refutingWeight_2, refutingWeight_3,
    refutingWeight_4, refutingWeight_5, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  norm_num
/-- The triple `{1,2,3}` of the witness is refused by the probe `(2,-6,-1)`. -/
theorem not_dominates_refuting_123 :
    ¬ Dominates refutingDesign ({1, 2, 3} : Finset (Fin 6)) := by
  refine not_dominates_refuting_of_probe _ ![2, -6, -1] ?_
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    sq_refutingAtom_dotProduct, sq_refutingAtom_dotProduct, sq_refutingAtom_dotProduct]
  simp only [dotProduct, Fin.sum_univ_three, refutingScale, refutingNum_0_0, refutingNum_0_1,
    refutingNum_0_2, refutingNum_1_0, refutingNum_1_1, refutingNum_1_2, refutingNum_2_0,
    refutingNum_2_1, refutingNum_2_2, refutingNum_3_0, refutingNum_3_1, refutingNum_3_2,
    refutingNum_4_0, refutingNum_4_1, refutingNum_4_2, refutingNum_5_0, refutingNum_5_1,
    refutingNum_5_2, refutingWeight_0, refutingWeight_1, refutingWeight_2, refutingWeight_3,
    refutingWeight_4, refutingWeight_5, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  norm_num
/-- The triple `{1,2,4}` of the witness is refused by the probe `(0,-3,-2)`. -/
theorem not_dominates_refuting_124 :
    ¬ Dominates refutingDesign ({1, 2, 4} : Finset (Fin 6)) := by
  refine not_dominates_refuting_of_probe _ ![0, -3, -2] ?_
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    sq_refutingAtom_dotProduct, sq_refutingAtom_dotProduct, sq_refutingAtom_dotProduct]
  simp only [dotProduct, Fin.sum_univ_three, refutingScale, refutingNum_0_0, refutingNum_0_1,
    refutingNum_0_2, refutingNum_1_0, refutingNum_1_1, refutingNum_1_2, refutingNum_2_0,
    refutingNum_2_1, refutingNum_2_2, refutingNum_3_0, refutingNum_3_1, refutingNum_3_2,
    refutingNum_4_0, refutingNum_4_1, refutingNum_4_2, refutingNum_5_0, refutingNum_5_1,
    refutingNum_5_2, refutingWeight_0, refutingWeight_1, refutingWeight_2, refutingWeight_3,
    refutingWeight_4, refutingWeight_5, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  norm_num
/-- The triple `{1,2,5}` of the witness is refused by the probe `(0,-3,-2)`. -/
theorem not_dominates_refuting_125 :
    ¬ Dominates refutingDesign ({1, 2, 5} : Finset (Fin 6)) := by
  refine not_dominates_refuting_of_probe _ ![0, -3, -2] ?_
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    sq_refutingAtom_dotProduct, sq_refutingAtom_dotProduct, sq_refutingAtom_dotProduct]
  simp only [dotProduct, Fin.sum_univ_three, refutingScale, refutingNum_0_0, refutingNum_0_1,
    refutingNum_0_2, refutingNum_1_0, refutingNum_1_1, refutingNum_1_2, refutingNum_2_0,
    refutingNum_2_1, refutingNum_2_2, refutingNum_3_0, refutingNum_3_1, refutingNum_3_2,
    refutingNum_4_0, refutingNum_4_1, refutingNum_4_2, refutingNum_5_0, refutingNum_5_1,
    refutingNum_5_2, refutingWeight_0, refutingWeight_1, refutingWeight_2, refutingWeight_3,
    refutingWeight_4, refutingWeight_5, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  norm_num
/-- The triple `{1,3,4}` of the witness is refused by the probe `(6,-7,5)`. -/
theorem not_dominates_refuting_134 :
    ¬ Dominates refutingDesign ({1, 3, 4} : Finset (Fin 6)) := by
  refine not_dominates_refuting_of_probe _ ![6, -7, 5] ?_
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    sq_refutingAtom_dotProduct, sq_refutingAtom_dotProduct, sq_refutingAtom_dotProduct]
  simp only [dotProduct, Fin.sum_univ_three, refutingScale, refutingNum_0_0, refutingNum_0_1,
    refutingNum_0_2, refutingNum_1_0, refutingNum_1_1, refutingNum_1_2, refutingNum_2_0,
    refutingNum_2_1, refutingNum_2_2, refutingNum_3_0, refutingNum_3_1, refutingNum_3_2,
    refutingNum_4_0, refutingNum_4_1, refutingNum_4_2, refutingNum_5_0, refutingNum_5_1,
    refutingNum_5_2, refutingWeight_0, refutingWeight_1, refutingWeight_2, refutingWeight_3,
    refutingWeight_4, refutingWeight_5, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  norm_num
/-- The triple `{1,3,5}` of the witness is refused by the probe `(6,-7,5)`. -/
theorem not_dominates_refuting_135 :
    ¬ Dominates refutingDesign ({1, 3, 5} : Finset (Fin 6)) := by
  refine not_dominates_refuting_of_probe _ ![6, -7, 5] ?_
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    sq_refutingAtom_dotProduct, sq_refutingAtom_dotProduct, sq_refutingAtom_dotProduct]
  simp only [dotProduct, Fin.sum_univ_three, refutingScale, refutingNum_0_0, refutingNum_0_1,
    refutingNum_0_2, refutingNum_1_0, refutingNum_1_1, refutingNum_1_2, refutingNum_2_0,
    refutingNum_2_1, refutingNum_2_2, refutingNum_3_0, refutingNum_3_1, refutingNum_3_2,
    refutingNum_4_0, refutingNum_4_1, refutingNum_4_2, refutingNum_5_0, refutingNum_5_1,
    refutingNum_5_2, refutingWeight_0, refutingWeight_1, refutingWeight_2, refutingWeight_3,
    refutingWeight_4, refutingWeight_5, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  norm_num
/-- The triple `{2,3,4}` of the witness is refused by the probe `(5,-2,-3)`. -/
theorem not_dominates_refuting_234 :
    ¬ Dominates refutingDesign ({2, 3, 4} : Finset (Fin 6)) := by
  refine not_dominates_refuting_of_probe _ ![5, -2, -3] ?_
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    sq_refutingAtom_dotProduct, sq_refutingAtom_dotProduct, sq_refutingAtom_dotProduct]
  simp only [dotProduct, Fin.sum_univ_three, refutingScale, refutingNum_0_0, refutingNum_0_1,
    refutingNum_0_2, refutingNum_1_0, refutingNum_1_1, refutingNum_1_2, refutingNum_2_0,
    refutingNum_2_1, refutingNum_2_2, refutingNum_3_0, refutingNum_3_1, refutingNum_3_2,
    refutingNum_4_0, refutingNum_4_1, refutingNum_4_2, refutingNum_5_0, refutingNum_5_1,
    refutingNum_5_2, refutingWeight_0, refutingWeight_1, refutingWeight_2, refutingWeight_3,
    refutingWeight_4, refutingWeight_5, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  norm_num
/-- The triple `{2,3,5}` of the witness is refused by the probe `(3,-1,-2)`. -/
theorem not_dominates_refuting_235 :
    ¬ Dominates refutingDesign ({2, 3, 5} : Finset (Fin 6)) := by
  refine not_dominates_refuting_of_probe _ ![3, -1, -2] ?_
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    sq_refutingAtom_dotProduct, sq_refutingAtom_dotProduct, sq_refutingAtom_dotProduct]
  simp only [dotProduct, Fin.sum_univ_three, refutingScale, refutingNum_0_0, refutingNum_0_1,
    refutingNum_0_2, refutingNum_1_0, refutingNum_1_1, refutingNum_1_2, refutingNum_2_0,
    refutingNum_2_1, refutingNum_2_2, refutingNum_3_0, refutingNum_3_1, refutingNum_3_2,
    refutingNum_4_0, refutingNum_4_1, refutingNum_4_2, refutingNum_5_0, refutingNum_5_1,
    refutingNum_5_2, refutingWeight_0, refutingWeight_1, refutingWeight_2, refutingWeight_3,
    refutingWeight_4, refutingWeight_5, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  norm_num
/-! ## Part 5 — the criterion form of the doubled co-leverage criterion is unusable

`Gtz.dominates_iff_det_nonneg_of_sum_coLeverageRatio_le_two` turns each of the ten refusals
into a strictly negative chart gap determinant, so the hypothesis of
`Gtz.gtzWeightedHeavy_six_three_of_tripleChartGapDet_nonneg` is FALSE. -/

/-- **THE CHART GAP DETERMINANT OF `{0,1,3}` IS STRICTLY NEGATIVE.** -/
theorem tripleChartGapDet_neg_refuting_013 :
    (tripleChartGap refutingDesign ({0, 1, 3} : Finset (Fin 6)) (by decide)).det < 0 := by
  by_contra hnonneg
  push Not at hnonneg
  exact not_dominates_refuting_013
    ((dominates_iff_det_nonneg_of_sum_coLeverageRatio_le_two refutingDesign (by norm_num)
      ({0, 1, 3} : Finset (Fin 6)) (by decide)
      (le_of_lt coLeverageRatio_sum_refuting_013)).mpr hnonneg)

/-- **THE HYPOTHESIS OF THE CRITERION FORM IS FALSE.**  There is an all-heavy `(6,3)`
design and a triple of co-leverage total below two whose chart gap determinant is strictly
negative.  So `Gtz.gtzWeightedHeavy_six_three_of_tripleChartGapDet_nonneg` — a true
implication — can never be discharged, and no successor should try. -/
theorem not_forall_tripleChartGapDet_nonneg :
    ¬ (∀ D : WeightedDesign 6 3, AllHeavy D →
        ∀ (selected : Finset (Fin 6)) (hcard : selected.card = 3),
          (∑ atomIndex ∈ selected, coLeverageRatio D atomIndex) < 2 →
          0 ≤ (tripleChartGap D selected hcard).det) := by
  intro hall
  have hstep := hall refutingDesign allHeavy_refutingDesign ({0, 1, 3} : Finset (Fin 6))
    (by decide) coLeverageRatio_sum_refuting_013
  exact absurd hstep (not_le.mpr tripleChartGapDet_neg_refuting_013)

/-- **THE TEN REFUSALS, PACKAGED.**  Every triple of the witness whose co-leverage total is
below two fails to dominate.  Ten of the twenty triples qualify — the least a `(6,3)` design
can have, since the totals of a complementary pair sum below four — so the trace split
leaves NO dominator on its low side. -/
theorem refutingDesign_low_triples_all_refused :
    AllHeavy refutingDesign
      ∧ ¬ Dominates refutingDesign ({0, 1, 2} : Finset (Fin 6))
      ∧ ¬ Dominates refutingDesign ({0, 1, 3} : Finset (Fin 6))
      ∧ ¬ Dominates refutingDesign ({0, 2, 3} : Finset (Fin 6))
      ∧ ¬ Dominates refutingDesign ({1, 2, 3} : Finset (Fin 6))
      ∧ ¬ Dominates refutingDesign ({1, 2, 4} : Finset (Fin 6))
      ∧ ¬ Dominates refutingDesign ({1, 2, 5} : Finset (Fin 6))
      ∧ ¬ Dominates refutingDesign ({1, 3, 4} : Finset (Fin 6))
      ∧ ¬ Dominates refutingDesign ({1, 3, 5} : Finset (Fin 6))
      ∧ ¬ Dominates refutingDesign ({2, 3, 4} : Finset (Fin 6))
      ∧ ¬ Dominates refutingDesign ({2, 3, 5} : Finset (Fin 6)) :=
  ⟨allHeavy_refutingDesign, not_dominates_refuting_012, not_dominates_refuting_013,
    not_dominates_refuting_023, not_dominates_refuting_123, not_dominates_refuting_124,
    not_dominates_refuting_125, not_dominates_refuting_134, not_dominates_refuting_135,
    not_dominates_refuting_234, not_dominates_refuting_235⟩

end Gtz
