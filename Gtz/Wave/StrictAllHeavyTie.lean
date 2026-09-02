/-
# Every stress-free `(6,3)` tie is strictly all-heavy

## The statement

At a stress-free `(6,3)` tie every atom has leverage strictly more than one. The landed
floor `one_le_leverage_of_isTie_conic` stops at `1 ≤ |g|²`. This module removes the
equality case, and with it the named residue `StratumIsTieFreeAtUnitLeverage` on every
pattern that forbids a parallel pair.

## The proof

Suppose an atom `d` of a stress-free tie has leverage exactly one. The summed conic is
then the rank-one conic of `d`, by `summedConic_eq_atomMatrix_of_leverage_eq_one`, and
every atom reads `±1` against `d`, by `sq_inner_eq_one_of_leverage_eq_one`. Deflation at
`d` through `exists_deflatedGapBound` and the landed `GtzWeighted 5 3` gives a triple `C`
without `d` and the Loewner bound

  `(1 - t_d) (S_C - 1) - t_d (1 - g_d g_dᵀ) ⪰ 0`.

The second term is positive semidefinite with kernel the line of `g_d`. On that line the
gap reads `g_dᵀ (S_C - 1) g_d = 3 - 1 = 2`, because the three atoms of `C` read `±1`
against `g_d` and `g_d` is a unit vector. One elementary lemma closes the argument: a
symmetric form that dominates `α (1 - u uᵀ)` for a unit `u` and `α > 0`, and that is
positive at `u`, is positive definite. So `C` dominates strictly, against the tie.

## Consequences

* `allHeavy_of_isTie_stressFree`: the dichotomy
  `allHeavy_or_exists_leverage_eq_one_of_isTie_sixThree` collapses to its all-heavy
  half at every stress-free tie.
* `allHeavy_of_isTie_of_not_hasParallelPair`: the same at every primitive tie, because a
  primitive tie is stress-free by `isStressFreeDesign_of_isPrimitiveDesign_of_isTie`.
* `stratumIsTieFreeAtUnitLeverage_of_patternForbidsParallelPair`: the residue
  `StratumIsTieFreeAtUnitLeverage pattern` holds at every pattern that forbids a
  parallel pair, hence at every entry of `lineFamiliesSix`.
* `hingeHoldsAtSize_of_allHeavyLedger_sixThree`: the six-point residual ledger of
  `hingeHoldsAtSize_of_allHeavyResidualLedger_sixThree` asks only for the all-heavy
  half when its patterns forbid a parallel pair.

The hypothesis on the pattern is necessary for the residue as stated. A pattern that
allows a parallel pair carries designs that are not primitive, and the conic argument
needs the stress-free hypothesis.
-/

import Gtz.Wave.ConicLeverageFloor
import Gtz.Wave.TieStratumClassification
import Gtz.Reduction.TrichotomyLedger
import Gtz.Design.StratumEmptinessLedger

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

/-! ### The strictness lemma -/

/-- **THE STRICTNESS LEMMA.** A symmetric form that dominates `α (1 - u uᵀ)` for a unit
vector `u` and `α > 0`, after a positive rescale, and that reads positive at `u`, is
positive definite. A probe with zero reading is a multiple of `u`, and the multiple is
zero. -/
theorem posDef_of_posSemidef_sub_smul_one_sub_atomMatrix {rank : ℕ}
    (form : Matrix (Fin rank) (Fin rank) ℝ) (hsymm : formᵀ = form)
    (axis : Fin rank → ℝ) (hunit : axis ⬝ᵥ axis = 1)
    {scale alpha : ℝ} (hscale : 0 < scale) (halpha : 0 < alpha)
    (hpsd : (scale • form - alpha • (1 - atomMatrix axis)).PosSemidef)
    (hpos : 0 < axis ⬝ᵥ (form *ᵥ axis)) : form.PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨isHermitian_of_transpose_eq hsymm, ?_⟩
  intro probe hne
  rw [star_trivial]
  have hread := quadForm_nonneg_of_posSemidef hpsd probe
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
    Matrix.smul_mulVec, dotProduct_smul, Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec,
    dotProduct_atomMatrix_mulVec_probe, smul_eq_mul, smul_eq_mul] at hread
  have hcs := dotProduct_sq_le_mul axis probe
  rw [hunit, one_mul] at hcs
  have hscaled : 0 ≤ scale * (probe ⬝ᵥ (form *ᵥ probe)) := by nlinarith [hread, hcs, halpha]
  have hnonneg : 0 ≤ probe ⬝ᵥ (form *ᵥ probe) := (mul_nonneg_iff_of_pos_left hscale).mp hscaled
  rcases hnonneg.lt_or_eq with hlt | heq
  · exact hlt
  · exfalso
    have hgap : probe ⬝ᵥ probe = (axis ⬝ᵥ probe) ^ 2 := by
      have hupper : alpha * (probe ⬝ᵥ probe - (axis ⬝ᵥ probe) ^ 2) ≤ 0 := by
        rw [← heq] at hread
        linarith
      have hle : probe ⬝ᵥ probe - (axis ⬝ᵥ probe) ^ 2 ≤ 0 :=
        (mul_nonpos_iff_pos_imp_nonpos.mp hupper).1 halpha
      linarith
    have hcollinear : probe = (axis ⬝ᵥ probe) • axis := by
      have hself : (probe - (axis ⬝ᵥ probe) • axis) ⬝ᵥ (probe - (axis ⬝ᵥ probe) • axis) = 0 := by
        have hcomm : probe ⬝ᵥ axis = axis ⬝ᵥ probe := dotProduct_comm _ _
        rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_smul, smul_dotProduct,
          dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, smul_eq_mul, hunit]
        linear_combination hgap - (axis ⬝ᵥ probe) * hcomm
      exact sub_eq_zero.mp (eq_zero_of_dotProduct_self_eq_zero hself)
    have hreading : probe ⬝ᵥ (form *ᵥ probe)
        = (axis ⬝ᵥ probe) ^ 2 * (axis ⬝ᵥ (form *ᵥ axis)) := by
      conv_lhs => rw [hcollinear]
      rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
      ring
    have hzero : axis ⬝ᵥ probe = 0 := by
      have hprod : (axis ⬝ᵥ probe) ^ 2 * (axis ⬝ᵥ (form *ᵥ axis)) = 0 := by
        rw [← hreading, ← heq]
      rcases mul_eq_zero.mp hprod with hsq | hform
      · exact (pow_eq_zero_iff two_ne_zero).mp hsq
      · exact absurd hform hpos.ne'
    apply hne
    rw [hcollinear, hzero, zero_smul]

/-! ### The strict floor at a stress-free tie -/

/-- **THE STRICT LEVERAGE FLOOR AT A STRESS-FREE TIE.** Every atom of a stress-free `(6,3)`
tie has leverage strictly more than one. At leverage exactly one the summed conic is the
rank-one conic of the atom, every atom reads `±1` against it, and the deflated triple
dominates strictly. -/
theorem one_lt_leverage_of_isTie_stressFree (design : WeightedDesign 6 3)
    (hstressFree : IsStressFreeDesign design) (htie : IsTie design) (label : Fin 6) :
    1 < leverageOf (design.atom label) := by
  obtain ⟨conic, hconic, hpsd, -⟩ := exists_posSemidef_summedConic_of_tie design hstressFree htie
  have hfloor := one_le_leverage_of_summedConic_posSemidef design conic hconic hpsd label
  rcases lt_or_eq_of_le hfloor with hstrict | hequal
  · exact hstrict
  · exfalso
    have hunit : leverageOf (design.atom label) = 1 := hequal.symm
    have hsq := sq_inner_eq_one_of_leverage_eq_one design conic hconic hpsd label hunit
    have hweightLtOne : design.weight label < 1 := weight_lt_one design (by norm_num) label
    have hshare : design.weight label * leverageOf (design.atom label) < 1 := by
      rw [hunit, mul_one]; exact hweightLtOne
    obtain ⟨selected, hcard, -, hdeflated⟩ :=
      exists_deflatedGapBound (m := 5) (k := 3) design (by norm_num)
        (gtzWeighted_of_le_five 5 3 (by norm_num) (by norm_num)) label hshare
    have hdot : design.atom label ⬝ᵥ design.atom label = 1 := by
      rw [dotProduct_self_eq_sum_sq]; exact hunit
    have hread : design.atom label ⬝ᵥ ((subsetSum design selected - 1) *ᵥ design.atom label)
        = 2 := by
      have hterm : ∀ other ∈ selected,
          design.atom label ⬝ᵥ (atomMatrix (design.atom other) *ᵥ design.atom label) = 1 := by
        intro other _
        rw [dotProduct_atomMatrix_mulVec_probe, dotProduct_comm]
        exact hsq other
      rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec, hdot, subsetSum,
        Matrix.sum_mulVec, dotProduct_sum, Finset.sum_congr rfl hterm, Finset.sum_const, hcard]
      norm_num
    have hsymm : (subsetSum design selected - 1)ᵀ = subsetSum design selected - 1 := by
      rw [Matrix.transpose_sub, subsetSum_transpose, Matrix.transpose_one]
    have hscale : (0 : ℝ) < 1 - design.weight label := by linarith
    have hpd : (subsetSum design selected - 1).PosDef :=
      posDef_of_posSemidef_sub_smul_one_sub_atomMatrix (subsetSum design selected - 1) hsymm
        (design.atom label) hdot hscale (design.weight_pos label) hdeflated
        (by rw [hread]; norm_num)
    exact htie.2 selected hcard hpd

/-- **THE DICHOTOMY COLLAPSES.** A stress-free `(6,3)` tie is all-heavy in the strict sense
of `AllHeavy`. -/
theorem allHeavy_of_isTie_stressFree (design : WeightedDesign 6 3)
    (hstressFree : IsStressFreeDesign design) (htie : IsTie design) : AllHeavy design :=
  fun label => one_lt_leverage_of_isTie_stressFree design hstressFree htie label

/-- **NO UNIT-LEVERAGE ATOM.** The second branch of
`allHeavy_or_exists_leverage_eq_one_of_isTie_sixThree` is empty at a stress-free tie. -/
theorem not_exists_leverage_eq_one_of_isTie_stressFree (design : WeightedDesign 6 3)
    (hstressFree : IsStressFreeDesign design) (htie : IsTie design) :
    ¬ ∃ label : Fin 6, leverageOf (design.atom label) = 1 :=
  fun ⟨label, hunit⟩ => (one_lt_leverage_of_isTie_stressFree design hstressFree htie label).ne' hunit

/-! ### The primitive tie -/

/-- **EVERY PRIMITIVE `(6,3)` TIE IS STRICTLY ALL-HEAVY.** A primitive tie is stress-free by
`isStressFreeDesign_of_isPrimitiveDesign_of_isTie`. -/
theorem allHeavy_of_isTie_of_isPrimitiveDesign (design : WeightedDesign 6 3)
    (hprimitive : IsPrimitiveDesign design) (htie : IsTie design) : AllHeavy design :=
  allHeavy_of_isTie_stressFree design
    (isStressFreeDesign_of_isPrimitiveDesign_of_isTie design hprimitive htie) htie

/-- The same, in the vocabulary of `HasParallelPair`. This sharpens
`allHeavy_or_existsUnique_leverage_eq_one_of_isTie_of_not_hasParallelPair`: the unique
unit-leverage atom of that dichotomy does not exist. -/
theorem allHeavy_of_isTie_of_not_hasParallelPair (design : WeightedDesign 6 3)
    (htie : IsTie design) (hsimple : ¬ HasParallelPair design) : AllHeavy design :=
  allHeavy_of_isTie_of_isPrimitiveDesign design
    ((isPrimitiveDesign_iff_not_hasParallelPair design).mpr hsimple) htie

/-! ### The residue -/

/-- **THE UNIT-LEVERAGE RESIDUE IS DISCHARGED** at every pattern that forbids a parallel
pair. A design on such a stratum is primitive, a primitive tie is stress-free, and a
stress-free tie has no atom of leverage one. -/
theorem stratumIsTieFreeAtUnitLeverage_of_patternForbidsParallelPair
    {pattern : LinePattern 6} (hforbids : PatternForbidsParallelPair pattern) :
    StratumIsTieFreeAtUnitLeverage pattern := by
  intro design hpattern hunit htie
  have hprimitive := isPrimitiveDesign_of_hasLinePattern hforbids design hpattern
  exact not_exists_leverage_eq_one_of_isTie_stressFree design
    (isStressFreeDesign_of_isPrimitiveDesign_of_isTie design hprimitive htie) htie hunit

/-- The residue at every entry of the six-point catalogue. -/
theorem stratumIsTieFreeAtUnitLeverage_lineFamiliesSix (lines : List (List (Fin 6)))
    (hlines : lines ∈ lineFamiliesSix) :
    StratumIsTieFreeAtUnitLeverage (lineFamilyPattern lines) :=
  stratumIsTieFreeAtUnitLeverage_of_patternForbidsParallelPair
    (forall_patternForbidsParallelPair_lineFamiliesSix lines hlines)

/-- **THE SIX-POINT LEDGER ASKS ONLY FOR THE ALL-HEAVY HALF.** The residual ledger of
`hingeHoldsAtSize_of_allHeavyResidualLedger_sixThree` loses its unit-leverage clause when
every pattern of the list forbids a parallel pair. -/
theorem hingeHoldsAtSize_of_allHeavyLedger_sixThree (patterns : List (LinePattern 6))
    (hcomplete : PatternListIsCompleteUpToRelabel 6 patterns)
    (hforbids : ∀ pattern ∈ patterns, PatternForbidsParallelPair pattern)
    (hallHeavy : ∀ pattern ∈ patterns, ¬ IsNearPencilClass pattern →
      StratumIsTieFreeAmongAllHeavy pattern) :
    HingeHoldsAtSize 6 3 :=
  hingeHoldsAtSize_of_allHeavyResidualLedger_sixThree patterns hcomplete hallHeavy
    fun pattern hmem _ =>
      stratumIsTieFreeAtUnitLeverage_of_patternForbidsParallelPair (hforbids pattern hmem)

end Gtz
