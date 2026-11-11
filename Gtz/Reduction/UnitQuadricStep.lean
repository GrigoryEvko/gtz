/-
# The unit-quadric step of the `(6,3)` cell in certificate form

A UNIT QUADRIC of a `(6,3)` design is a symmetric matrix that reads one at each atom. The
tree name is `Gtz.IsSummedConic`. Two kernel theorems give the per-design step:

* `Gtz.exists_dominating_sixThree_of_stress` (`Gtz/Reduction/StressConditionalWalk.lean`).
  A nonzero relation among the six atom matrices gives a dominating triple.
* `Gtz.exists_dominating_sixThree_of_not_posDef_summedConic`
  (`Gtz/Wave/IsotropicUnitQuadric.lean`). A unit quadric that is not positive definite gives
  a dominating triple.

This module does not prove these two theorems again. It adds the statements that follow.

1. `Gtz.HasPosDefUnitQuadric`. The name of the stratum that the two theorems do not close:
   a stress-free design with a positive definite unit quadric.
2. `Gtz.exists_dominating_sixThree_of_posSemidef_combination`. THE CERTIFICATE FORM. A nonzero
   coefficient vector `m` with `∑ m ≤ 0` and a positive semidefinite `∑ m_c • A_c` gives a
   dominating triple.
3. `Gtz.not_hasPosDefUnitQuadric_iff_exists_posSemidef_combination`. The certificate exists
   if and only if the design is not in the stratum. The certificate form has the same
   content as the two kernel theorems together.
4. `Gtz.hasPosDefUnitQuadric_of_forall_not_dominates` and
   `Gtz.exists_naimarkDual_hasPosDefUnitQuadric_of_forall_not_dominates`. A design with no
   dominating triple is in the stratum, and a Naimark dual of it is in the stratum also.
5. `Gtz.uniform_counterexample_shape` and
   `Gtz.gtzOriginal_six_three_iff_no_posDefUnitQuadric_counterexample`. The necessary
   properties of a uniform design with no dominating triple, and `Gtz.GtzOriginal 6 3` as the
   statement that no such design exists.

FIELD. Each step uses a real fact. The six atom matrices of a stress-free design are a basis
of the symmetric `3 × 3` matrices, because that space has dimension six. The dominating
triple comes from the real `(5,3)` theorem `Gtz.gtzWeighted_of_le_five`. Six Hermitian dyads
do not span the Hermitian `3 × 3` matrices, which have dimension nine.

Each statement of this module is unconditional.
-/
import Mathlib
import Gtz.Wave.IsotropicUnitQuadric
import Gtz.Wave.UnitQuadricRankLadder
import Gtz.Wave.CruxUnitNormalForm
import Gtz.Reduction.NaimarkLeverage
import Gtz.Reduction.UniformCaseOneWeak
import Gtz.Reduction.UniformPolarCover

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

/-! ## 1. The trace pairing -/

/-- **THE TRACE PAIRING.** The trace of a unit quadric times a combination of the atom
matrices is the sum of the coefficients. The unit quadric reads one at each atom. -/
theorem trace_summedConic_mul_combination (design : WeightedDesign 6 3)
    {conic : Matrix (Fin 3) (Fin 3) ℝ} (hconic : IsSummedConic design conic)
    (coeff : Fin 6 → ℝ) :
    Matrix.trace (conic * ∑ c, coeff c • atomMatrix (design.atom c)) = ∑ c, coeff c := by
  rw [Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, trace_mul_atomMatrix, hconic.2 c, smul_eq_mul,
    mul_one]

/-- **A POSITIVE DEFINITE MATRIX SEPARATES THE SEMIDEFINITE CONE.** If `conic` is positive
definite, `form` is positive semidefinite, and the trace of `conic * form` is not positive,
then `form` is zero. The proof moves `form` by a root of `conic` and reads the trace. -/
theorem eq_zero_of_posDef_of_posSemidef_of_trace_mul_nonpos
    {conic form : Matrix (Fin 3) (Fin 3) ℝ} (hconic : conic.PosDef) (hform : form.PosSemidef)
    (htrace : Matrix.trace (conic * form) ≤ 0) : form = 0 := by
  obtain ⟨root, hunit, hroot⟩ := exists_root_of_posDef hconic
  have hmoved : (root * form * rootᵀ).PosSemidef := by
    have hsame := hform.mul_mul_conjTranspose_same root
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at hsame
  have htraceEq : Matrix.trace (root * form * rootᵀ) = Matrix.trace (conic * form) := by
    rw [← hroot, Matrix.trace_mul_comm, Matrix.mul_assoc]
  have hzeroTrace : Matrix.trace (root * form * rootᵀ) = 0 := by
    refine le_antisymm ?_ hmoved.trace_nonneg
    rw [htraceEq]
    exact htrace
  have hzero : root * form * rootᵀ = 0 := hmoved.trace_eq_zero_iff.mp hzeroTrace
  have hinvLeft : root⁻¹ * root = 1 := Matrix.nonsing_inv_mul root hunit
  have hinvRight : rootᵀ * (rootᵀ)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv rootᵀ (by rwa [Matrix.det_transpose])
  calc form = (root⁻¹ * root) * form * (rootᵀ * (rootᵀ)⁻¹) := by
        rw [hinvLeft, hinvRight, Matrix.one_mul, Matrix.mul_one]
    _ = root⁻¹ * (root * form * rootᵀ) * (rootᵀ)⁻¹ := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hzero, Matrix.mul_zero, Matrix.zero_mul]

/-! ## 2. The open stratum -/

/-- **THE POSITIVE DEFINITE UNIT QUADRIC STRATUM.** The design is stress-free, and it has a
unit quadric that is positive definite. The two kernel theorems of the per-design step close
each `(6,3)` design that is not in this stratum. -/
def HasPosDefUnitQuadric (design : WeightedDesign 6 3) : Prop :=
  IsStressFreeDesign design
    ∧ ∃ conic : Matrix (Fin 3) (Fin 3) ℝ, IsSummedConic design conic ∧ conic.PosDef

/-- In the stratum, each unit quadric is positive definite. A stress-free design has only
one unit quadric. -/
theorem posDef_of_hasPosDefUnitQuadric {design : WeightedDesign 6 3}
    (hstratum : HasPosDefUnitQuadric design) {conic : Matrix (Fin 3) (Fin 3) ℝ}
    (hconic : IsSummedConic design conic) : conic.PosDef := by
  obtain ⟨hstressFree, other, hother, hpd⟩ := hstratum
  rwa [summedConic_unique_of_stressFree design hstressFree hconic hother]

/-- **THE PER-DESIGN STEP IN ONE STATEMENT.** A `(6,3)` design that is not in the positive
definite unit quadric stratum has a dominating triple. A design with a stress goes to
`Gtz.exists_dominating_sixThree_of_stress`. A stress-free design goes to
`Gtz.exists_dominating_sixThree_of_not_posDef_summedConic`. -/
theorem exists_dominating_sixThree_of_not_hasPosDefUnitQuadric (design : WeightedDesign 6 3)
    (hnot : ¬ HasPosDefUnitQuadric design) :
    ∃ selected : Finset (Fin 6), selected.card = 3 ∧ Dominates design selected := by
  by_cases hstressFree : IsStressFreeDesign design
  · obtain ⟨conic, hconic⟩ := exists_summedConic_of_stressFree design hstressFree
    exact exists_dominating_sixThree_of_not_posDef_summedConic design conic hconic
      fun hpd => hnot ⟨hstressFree, conic, hconic, hpd⟩
  · unfold IsStressFreeDesign at hstressFree
    push Not at hstressFree
    obtain ⟨stress, hstress, hne⟩ := hstressFree
    exact exists_dominating_sixThree_of_stress design hne hstress

/-- **A DESIGN WITH NO DOMINATING TRIPLE IS IN THE STRATUM.** This is the contrapositive of
`Gtz.exists_dominating_sixThree_of_not_hasPosDefUnitQuadric`. -/
theorem hasPosDefUnitQuadric_of_forall_not_dominates (design : WeightedDesign 6 3)
    (hnone : ∀ selected : Finset (Fin 6), selected.card = 3 → ¬ Dominates design selected) :
    HasPosDefUnitQuadric design := by
  by_contra hnot
  obtain ⟨selected, hcard, hdom⟩ :=
    exists_dominating_sixThree_of_not_hasPosDefUnitQuadric design hnot
  exact hnone selected hcard hdom

/-! ## 3. The certificate form -/

/-- **THE CERTIFICATE EXCLUDES THE STRATUM.** Let `coeff` be a nonzero coefficient vector
with a sum that is not positive and a positive semidefinite combination of the atom
matrices. Then the design is not in the positive definite unit quadric stratum. A positive
definite unit quadric makes the combination zero, and a stress-free design has no nonzero
relation. -/
theorem not_hasPosDefUnitQuadric_of_posSemidef_combination (design : WeightedDesign 6 3)
    {coeff : Fin 6 → ℝ} (hnonzero : coeff ≠ 0) (hsum : ∑ c, coeff c ≤ 0)
    (hpsd : (∑ c, coeff c • atomMatrix (design.atom c)).PosSemidef) :
    ¬ HasPosDefUnitQuadric design := by
  rintro ⟨hstressFree, conic, hconic, hpd⟩
  have hzero : (∑ c, coeff c • atomMatrix (design.atom c)) = 0 :=
    eq_zero_of_posDef_of_posSemidef_of_trace_mul_nonpos hpd hpsd (by
      rw [trace_summedConic_mul_combination design hconic coeff]
      exact hsum)
  exact hnonzero (hstressFree coeff hzero)

/-- **THE CERTIFICATE FORM OF THE PER-DESIGN STEP.** Let `coeff` be a nonzero coefficient
vector with `∑ c, coeff c ≤ 0`. If the combination `∑ c, coeff c • atomMatrix (atom c)` is
positive semidefinite, then some triple dominates. The statement has no stress-free
hypothesis and no minimality hypothesis. -/
theorem exists_dominating_sixThree_of_posSemidef_combination (design : WeightedDesign 6 3)
    {coeff : Fin 6 → ℝ} (hnonzero : coeff ≠ 0) (hsum : ∑ c, coeff c ≤ 0)
    (hpsd : (∑ c, coeff c • atomMatrix (design.atom c)).PosSemidef) :
    ∃ selected : Finset (Fin 6), selected.card = 3 ∧ Dominates design selected :=
  exists_dominating_sixThree_of_not_hasPosDefUnitQuadric design
    (not_hasPosDefUnitQuadric_of_posSemidef_combination design hnonzero hsum hpsd)

/-- **EACH DESIGN OUT OF THE STRATUM HAS A CERTIFICATE.** A design with a stress uses the
stress or its negative. A stress-free design has a unit quadric that is not positive
definite. A vector `probe` with a quadric value that is not positive gives the dyad of
`probe`, and the expansion of this dyad in the six atom matrices is the certificate. -/
theorem exists_posSemidef_combination_of_not_hasPosDefUnitQuadric
    (design : WeightedDesign 6 3) (hnot : ¬ HasPosDefUnitQuadric design) :
    ∃ coeff : Fin 6 → ℝ, coeff ≠ 0 ∧ ∑ c, coeff c ≤ 0
      ∧ (∑ c, coeff c • atomMatrix (design.atom c)).PosSemidef := by
  by_cases hstressFree : IsStressFreeDesign design
  · obtain ⟨conic, hconic⟩ := exists_summedConic_of_stressFree design hstressFree
    have hnotPd : ¬ conic.PosDef := fun hpd => hnot ⟨hstressFree, conic, hconic, hpd⟩
    obtain ⟨probe, hprobeNe, hprobeVal⟩ :
        ∃ probe : Fin 3 → ℝ, probe ≠ 0 ∧ probe ⬝ᵥ (conic *ᵥ probe) ≤ 0 := by
      by_contra hall
      push Not at hall
      refine hnotPd (Matrix.posDef_iff_dotProduct_mulVec.mpr
        ⟨isHermitian_of_transpose_eq hconic.1, fun probe hprobe => ?_⟩)
      rw [star_trivial]
      exact hall probe hprobe
    obtain ⟨coeff, hcoeff⟩ := exists_expansion_of_stressFree design hstressFree
      (atomMatrix probe) (atomMatrix_transpose_eq probe)
    refine ⟨coeff, ?_, ?_, ?_⟩
    · intro hzeroCoeff
      apply hprobeNe
      have hmatrix : atomMatrix probe = 0 := by
        rw [← hcoeff, hzeroCoeff]
        simp
      funext coordinate
      have hentry := congrFun (congrFun hmatrix coordinate) coordinate
      simp only [atomMatrix, Matrix.vecMulVec_apply, Matrix.zero_apply] at hentry
      exact mul_self_eq_zero.mp hentry
    · rw [← trace_summedConic_mul_combination design hconic coeff, hcoeff,
        trace_mul_atomMatrix]
      exact hprobeVal
    · rw [hcoeff]
      exact posSemidef_atomMatrix probe
  · unfold IsStressFreeDesign at hstressFree
    push Not at hstressFree
    obtain ⟨stress, hstress, hne⟩ := hstressFree
    rcases le_total (∑ c, stress c) 0 with hle | hge
    · refine ⟨stress, hne, hle, ?_⟩
      rw [hstress]
      exact Matrix.PosSemidef.zero
    · have hneg : (∑ c, (-stress) c • atomMatrix (design.atom c)) = 0 := by
        simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, hstress, neg_zero]
      refine ⟨-stress, neg_ne_zero.mpr hne, ?_, ?_⟩
      · simp only [Pi.neg_apply, Finset.sum_neg_distrib]
        linarith
      · rw [hneg]
        exact Matrix.PosSemidef.zero

/-- **THE CERTIFICATE AND THE STRATUM ARE COMPLEMENTS.** A `(6,3)` design is out of the
positive definite unit quadric stratum if and only if it has a certificate: a nonzero
coefficient vector with a sum that is not positive and a positive semidefinite combination.
The certificate form has the same content as the stress theorem and the conic theorem
together. -/
theorem not_hasPosDefUnitQuadric_iff_exists_posSemidef_combination
    (design : WeightedDesign 6 3) :
    ¬ HasPosDefUnitQuadric design ↔
      ∃ coeff : Fin 6 → ℝ, coeff ≠ 0 ∧ ∑ c, coeff c ≤ 0
        ∧ (∑ c, coeff c • atomMatrix (design.atom c)).PosSemidef :=
  ⟨exists_posSemidef_combination_of_not_hasPosDefUnitQuadric design,
    fun ⟨_, hnonzero, hsum, hpsd⟩ =>
      not_hasPosDefUnitQuadric_of_posSemidef_combination design hnonzero hsum hpsd⟩

/-! ## 4. The uniform reading and the Naimark dual -/

/-- **THE CERTIFICATE FORM WITH THE TWENTY TRIPLES.** The dominating triple of
`Gtz.exists_dominating_sixThree_of_posSemidef_combination` is a member of
`Gtz.uniformTriples`. The weights are free. -/
theorem exists_uniformTriple_dominating_of_posSemidef_combination (D : WeightedDesign 6 3)
    {coeff : Fin 6 → ℝ} (hnonzero : coeff ≠ 0) (hsum : ∑ c, coeff c ≤ 0)
    (hpsd : (∑ c, coeff c • atomMatrix (D.atom c)).PosSemidef) :
    ∃ T ∈ uniformTriples, Dominates D T := by
  obtain ⟨selected, hcard, hdom⟩ :=
    exists_dominating_sixThree_of_posSemidef_combination D hnonzero hsum hpsd
  exact ⟨selected, mem_uniformTriples.mpr hcard, hdom⟩

/-- **THE DUAL STEP AT THE UNIFORM WEIGHT.** Let `N` be a Naimark dual of a uniform `(6,3)`
design `D`. If the dual design is out of the positive definite unit quadric stratum, then
some triple dominates `D`. A triple that dominates the dual design has a complement that
dominates `D`. -/
theorem exists_uniformTriple_dominating_of_dual_not_hasPosDefUnitQuadric
    (D : WeightedDesign 6 3) (huniform : ∀ c, D.weight c = 1 / 6) (N : NaimarkDual D 3)
    (hnot : ¬ HasPosDefUnitQuadric N.dual) :
    ∃ T ∈ uniformTriples, Dominates D T := by
  obtain ⟨selected, hcard, hdom⟩ :=
    exists_dominating_sixThree_of_not_hasPosDefUnitQuadric N.dual hnot
  refine ⟨selectedᶜ, mem_uniformTriples.mpr ?_, ?_⟩
  · rw [Finset.card_compl, Fintype.card_fin, hcard]
  · exact (dominates_naimarkDual_iff_dominates_compl_of_uniform D huniform N hcard).mp hdom

/-- **THE DUAL CERTIFICATE AT THE UNIFORM WEIGHT.** Let `N` be a Naimark dual of a uniform
`(6,3)` design `D`. A certificate on the dual atoms gives a triple that dominates `D`. -/
theorem exists_uniformTriple_dominating_of_dual_posSemidef_combination
    (D : WeightedDesign 6 3) (huniform : ∀ c, D.weight c = 1 / 6) (N : NaimarkDual D 3)
    {coeff : Fin 6 → ℝ} (hnonzero : coeff ≠ 0) (hsum : ∑ c, coeff c ≤ 0)
    (hpsd : (∑ c, coeff c • atomMatrix (N.dual.atom c)).PosSemidef) :
    ∃ T ∈ uniformTriples, Dominates D T :=
  exists_uniformTriple_dominating_of_dual_not_hasPosDefUnitQuadric D huniform N
    (not_hasPosDefUnitQuadric_of_posSemidef_combination N.dual hnonzero hsum hpsd)

/-- **THE DUAL STEP AT EACH WEIGHT.** A `(6,3)` design with no dominating triple has a dual
design with the same weights and the complement law of domination. This dual design has no
dominating triple, and it is in the positive definite unit quadric stratum. -/
theorem exists_naimarkDual_hasPosDefUnitQuadric_of_forall_not_dominates
    (design : WeightedDesign 6 3)
    (hnone : ∀ selected : Finset (Fin 6), selected.card = 3 → ¬ Dominates design selected) :
    ∃ dual : WeightedDesign 6 3,
      (∀ c, dual.weight c = design.weight c)
        ∧ (∀ selected : Finset (Fin 6), selected.card = 3 →
            (Dominates design selected ↔ Dominates dual selectedᶜ))
        ∧ (∀ selected : Finset (Fin 6), selected.card = 3 → ¬ Dominates dual selected)
        ∧ HasPosDefUnitQuadric dual := by
  obtain ⟨dual, hweights, -, hflip⟩ :=
    exists_naimarkDual_allHeavy_iff (m := 6) (k := 3) (by norm_num) (by norm_num) design
  have hcompl : ∀ selected : Finset (Fin 6), selected.card = 3 → selectedᶜ.card = 3 :=
    fun selected hcard => by rw [Finset.card_compl, Fintype.card_fin, hcard]
  have hnoneDual : ∀ selected : Finset (Fin 6), selected.card = 3 →
      ¬ Dominates dual selected := by
    intro selected hcard hdom
    have hcardCompl := hcompl selected hcard
    refine hnone selectedᶜ hcardCompl ((hflip selectedᶜ hcardCompl).mpr ?_)
    rwa [compl_compl]
  exact ⟨dual, hweights, hflip, hnoneDual,
    hasPosDefUnitQuadric_of_forall_not_dominates dual hnoneDual⟩

/-! ## 5. The shape of a uniform design with no dominating triple -/

/-- **THE SHAPE OF A UNIFORM COUNTEREXAMPLE.** Let `D` be a uniform `(6,3)` design with no
dominating triple. Then four properties hold. The design is in the positive definite unit
quadric stratum. Each Naimark dual of the design is in the stratum. Each diagonal entry of
the projection is between `5 / 18` and `13 / 18`. Each of the twenty triple determinants is
negative. -/
theorem uniform_counterexample_shape (D : WeightedDesign 6 3)
    (huniform : ∀ c, D.weight c = 1 / 6) (hnone : ∀ T ∈ uniformTriples, ¬ Dominates D T) :
    HasPosDefUnitQuadric D
      ∧ (∀ N : NaimarkDual D 3, HasPosDefUnitQuadric N.dual)
      ∧ (∀ c : Fin 6, 5 / 18 < projectionOfDesign D c c ∧ projectionOfDesign D c c < 13 / 18)
      ∧ ∀ T ∈ uniformTriples, uniformTripleDet D T < 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hasPosDefUnitQuadric_of_forall_not_dominates D fun selected hcard =>
      hnone selected (mem_uniformTriples.mpr hcard)
  · intro N
    by_contra hnot
    obtain ⟨T, hT, hdom⟩ :=
      exists_uniformTriple_dominating_of_dual_not_hasPosDefUnitQuadric D huniform N hnot
    exact hnone T hT hdom
  · intro c
    by_contra hout
    have houtside : 13 / 18 ≤ projectionOfDesign D c c
        ∨ projectionOfDesign D c c ≤ 5 / 18 := by
      by_contra hinside
      push Not at hinside
      exact hout ⟨hinside.2, hinside.1⟩
    obtain ⟨T, hT, hdom⟩ :=
      exists_dominating_triple_of_uniform_diagonal_outside D huniform ⟨c, houtside⟩
    exact hnone T hT hdom
  · intro T hT
    by_contra hnotNeg
    have hcompl : Tᶜ ∈ uniformTriples := mem_uniformTriples.mpr (by
      rw [Finset.card_compl, Fintype.card_fin, mem_uniformTriples.mp hT])
    obtain ⟨S, hS, hdom⟩ := uniformCaseOne_weak D huniform hT (hnone T hT)
      (hnone Tᶜ hcompl) (not_lt.mp hnotNeg)
    exact hnone S hS hdom

/-- **THE 1997 STATEMENT AT `(6,3)` WITH THE UNIT QUADRIC FILTER.** `Gtz.GtzOriginal 6 3`
holds if and only if no uniform `(6,3)` design has all these properties: twenty negative
triple determinants, a positive definite unit quadric on a stress-free atom family, the
same for each Naimark dual, and each diagonal entry of the projection between `5 / 18` and
`13 / 18`. -/
theorem gtzOriginal_six_three_iff_no_posDefUnitQuadric_counterexample :
    GtzOriginal 6 3 ↔ ¬ ∃ D : WeightedDesign 6 3, (∀ c, D.weight c = 1 / 6)
      ∧ (∀ T ∈ uniformTriples, uniformTripleDet D T < 0)
      ∧ HasPosDefUnitQuadric D
      ∧ (∀ N : NaimarkDual D 3, HasPosDefUnitQuadric N.dual)
      ∧ ∀ c : Fin 6, 5 / 18 < projectionOfDesign D c c ∧ projectionOfDesign D c c < 13 / 18 := by
  rw [gtzOriginal_six_three_iff_not_exists_all_neg]
  constructor
  · rintro hnone ⟨D, huniform, hall, -⟩
    exact hnone ⟨D, huniform, hall⟩
  · rintro hnone ⟨D, huniform, hall⟩
    have hnoDom : ∀ T ∈ uniformTriples, ¬ Dominates D T := fun T hT hdom =>
      absurd (uniformTripleDet_nonneg_of_dominates D huniform (mem_uniformTriples.mp hT) hdom)
        (not_le.mpr (hall T hT))
    obtain ⟨hquadric, hdual, hwindow, -⟩ := uniform_counterexample_shape D huniform hnoDom
    exact hnone ⟨D, huniform, hall, hquadric, hdual, hwindow⟩

end Gtz
