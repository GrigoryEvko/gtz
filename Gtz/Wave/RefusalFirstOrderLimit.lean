/-
# First-order limits of refused positive-semidefinite blocks

Let `base` be positive semidefinite and let

```
  base + scale n • direction n
```

be a sequence of symmetric matrices that never becomes positive definite.
If the positive scales tend to zero and the direction matrices converge to
`limitDirection`, then some unit vector in the kernel of `base` has
nonpositive `limitDirection`-quadratic form.

The proof does not differentiate an eigenvalue.  A refused block supplies a
unit refusal probe.  Compactness gives a limiting probe.  Positivity of the
base first forces that probe into the kernel, and then lets us divide the
finite refusal inequality by the positive scale before taking the limit.

When the kernel is a line, the limiting probe is immaterial: every unit
kernel probe has the same quadratic reading.  This is the analytic bridge
needed by the finite split obstruction at a primitive `(5,3)` tie.
-/
import Gtz.Wave.SpikeFaceTripleRefusal
import Gtz.Wave.CorankOneAdjugateGeneralRank
import Gtz.Wave.FiveThreeSharpBracketPattern
import Gtz.Wave.CoexistenceSharedPair
import Gtz.Quantitative.ChartSecondOrder

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix Filter Topology

/-- **ONE STRICT RANK-ONE LIFT MAKES THE OLD KERNEL A LINE.**  If `base`
kills a unit vector `nullProbe` and adjoining one atom makes it positive
definite, then every vector in the old kernel is a multiple of `nullProbe`.
No sign assumption on `base` is needed.

The proof subtracts the unique multiple that is blind to the lifting atom.
That residual stays in the old kernel and is also killed by the lifted
matrix, hence positive definiteness forces it to vanish. -/
theorem kernelIsLine_of_posDef_add_atomMatrix
    {dim : ℕ} {base : Matrix (Fin dim) (Fin dim) ℝ}
    {nullProbe addedAtom : Fin dim → ℝ}
    (hnull : base *ᵥ nullProbe = 0)
    (hnullUnit : nullProbe ⬝ᵥ nullProbe = 1)
    (hlift : (base + atomMatrix addedAtom).PosDef) :
    KernelIsLine base nullProbe := by
  have hnullNe : nullProbe ≠ 0 := ne_zero_of_dotProduct_self_eq_one hnullUnit
  have haddedRead : addedAtom ⬝ᵥ nullProbe ≠ 0 := by
    intro hblind
    have hliftNull : (base + atomMatrix addedAtom) *ᵥ nullProbe = 0 :=
      add_atomMatrix_mulVec_eq_zero_of_blind hnull hblind
    have hpositive := (Matrix.posDef_iff_dotProduct_mulVec.mp hlift).2 hnullNe
    rw [hliftNull, dotProduct_zero] at hpositive
    exact lt_irrefl 0 hpositive
  intro probe hprobe
  let coefficient : ℝ := (addedAtom ⬝ᵥ probe) / (addedAtom ⬝ᵥ nullProbe)
  let residual : Fin dim → ℝ := probe - coefficient • nullProbe
  have hresidualBase : base *ᵥ residual = 0 := by
    dsimp only [residual]
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hprobe, hnull,
      smul_zero, sub_zero]
  have hresidualBlind : addedAtom ⬝ᵥ residual = 0 := by
    dsimp only [residual]
    rw [dotProduct_sub, dotProduct_smul]
    simp only [smul_eq_mul, coefficient]
    field_simp [haddedRead]
    ring
  have hresidualLift : (base + atomMatrix addedAtom) *ᵥ residual = 0 :=
    add_atomMatrix_mulVec_eq_zero_of_blind hresidualBase hresidualBlind
  have hresidualZero : residual = 0 := by
    by_contra hresidualNe
    have hpositive :=
      (Matrix.posDef_iff_dotProduct_mulVec.mp hlift).2 hresidualNe
    rw [hresidualLift, dotProduct_zero] at hpositive
    exact lt_irrefl 0 hpositive
  refine ⟨coefficient, ?_⟩
  exact sub_eq_zero.mp hresidualZero

/-- **A REFUSED FIRST-ORDER PERTURBATION HAS A NONPOSITIVE KERNEL SLOPE.**

No rank or simple-eigenvalue hypothesis is used.  The conclusion chooses the
kernel direction selected by the refused matrices themselves. -/
theorem exists_unit_kernel_slope_nonpos_of_refused_firstOrder
    {base limitDirection : Matrix (Fin 3) (Fin 3) ℝ}
    (hbase : base.PosSemidef)
    {scale : ℕ → ℝ} (hscalePos : ∀ n, 0 < scale n)
    (hscale : Tendsto scale atTop (𝓝 0))
    {direction : ℕ → Matrix (Fin 3) (Fin 3) ℝ}
    (hdirection : Tendsto direction atTop (𝓝 limitDirection))
    (hsymm : ∀ n, (base + scale n • direction n).IsHermitian)
    (hrefused : ∀ n, ¬ (base + scale n • direction n).PosDef) :
    ∃ probe : Fin 3 → ℝ, probe ⬝ᵥ probe = 1
      ∧ base *ᵥ probe = 0
      ∧ probe ⬝ᵥ (limitDirection *ᵥ probe) ≤ 0 := by
  have hprobe : ∀ n, ∃ probe : Fin 3 → ℝ,
      probe ⬝ᵥ probe = 1
        ∧ probe ⬝ᵥ ((base + scale n • direction n) *ᵥ probe) ≤ 0 :=
    fun n => exists_unit_form_nonpos_of_not_posDef (hsymm n) (hrefused n)
  choose probe hprobeUnit hprobeRefusal using hprobe
  have hdirectionFormNonpos : ∀ n,
      probe n ⬝ᵥ (direction n *ᵥ probe n) ≤ 0 := by
    intro n
    have hbaseForm : 0 ≤ probe n ⬝ᵥ (base *ᵥ probe n) := by
      have hraw := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hbase).2 (probe n)
      simpa only [star_trivial] using hraw
    have hrefusal := hprobeRefusal n
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul] at hrefusal
    nlinarith [hscalePos n]
  obtain ⟨limitProbe, hlimitUnit, subseq, hsubseq, hprobeLimit⟩ :=
    isCompact_unitDotSphere.tendsto_subseq (x := probe) hprobeUnit
  have hscaleSubseq : Tendsto (scale ∘ subseq) atTop (𝓝 0) :=
    hscale.comp hsubseq.tendsto_atTop
  have hdirectionSubseq : Tendsto (direction ∘ subseq) atTop
      (𝓝 limitDirection) :=
    hdirection.comp hsubseq.tendsto_atTop
  have hperturbationSubseq : Tendsto
      (fun n => (scale ∘ subseq) n • (direction ∘ subseq) n) atTop
      (𝓝 (0 : Matrix (Fin 3) (Fin 3) ℝ)) := by
    simpa only [zero_smul] using hscaleSubseq.smul hdirectionSubseq
  have htotalSubseq : Tendsto
      (fun n => base + (scale ∘ subseq) n • (direction ∘ subseq) n) atTop
      (𝓝 base) := by
    simpa only [add_zero] using tendsto_const_nhds.add hperturbationSubseq
  have hquadraticContinuous : Continuous
      (fun pair : (Fin 3 → ℝ) × Matrix (Fin 3) (Fin 3) ℝ =>
        pair.1 ⬝ᵥ (pair.2 *ᵥ pair.1)) :=
    continuous_fst.dotProduct (continuous_snd.matrix_mulVec continuous_fst)
  have htotalFormLimit : Tendsto
      (fun n => (probe ∘ subseq) n ⬝ᵥ
        ((base + (scale ∘ subseq) n • (direction ∘ subseq) n) *ᵥ
          (probe ∘ subseq) n)) atTop
      (𝓝 (limitProbe ⬝ᵥ (base *ᵥ limitProbe))) :=
    (hquadraticContinuous.tendsto (limitProbe, base)).comp
      (hprobeLimit.prodMk_nhds htotalSubseq)
  have hbaseLimitNonpos : limitProbe ⬝ᵥ (base *ᵥ limitProbe) ≤ 0 :=
    le_of_tendsto' htotalFormLimit fun n => hprobeRefusal (subseq n)
  have hbaseLimitNonneg : 0 ≤ limitProbe ⬝ᵥ (base *ᵥ limitProbe) := by
    have hraw := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hbase).2 limitProbe
    simpa only [star_trivial] using hraw
  have hbaseLimitZero : limitProbe ⬝ᵥ (base *ᵥ limitProbe) = 0 :=
    le_antisymm hbaseLimitNonpos hbaseLimitNonneg
  have hkernel : base *ᵥ limitProbe = 0 :=
    mulVec_eq_zero_of_posSemidef_of_dotProduct_zero hbase hbaseLimitZero
  have hdirectionFormLimit : Tendsto
      (fun n => (probe ∘ subseq) n ⬝ᵥ
        ((direction ∘ subseq) n *ᵥ (probe ∘ subseq) n)) atTop
      (𝓝 (limitProbe ⬝ᵥ (limitDirection *ᵥ limitProbe))) :=
    (hquadraticContinuous.tendsto (limitProbe, limitDirection)).comp
      (hprobeLimit.prodMk_nhds hdirectionSubseq)
  have hslopeNonpos : limitProbe ⬝ᵥ
      (limitDirection *ᵥ limitProbe) ≤ 0 :=
    le_of_tendsto' hdirectionFormLimit fun n =>
      hdirectionFormNonpos (subseq n)
  exact ⟨limitProbe, hlimitUnit, hkernel, hslopeNonpos⟩

/-- **SIMPLE-NULL SPECIALIZATION.**  If the kernel of the base block is the
line through a unit vector `nullProbe`, refusal forces the limiting slope at
that named probe to be nonpositive. -/
theorem nullProbe_slope_nonpos_of_refused_firstOrder
    {base limitDirection : Matrix (Fin 3) (Fin 3) ℝ}
    (hbase : base.PosSemidef)
    {nullProbe : Fin 3 → ℝ} (hnullUnit : nullProbe ⬝ᵥ nullProbe = 1)
    (hkernelLine : KernelIsLine base nullProbe)
    {scale : ℕ → ℝ} (hscalePos : ∀ n, 0 < scale n)
    (hscale : Tendsto scale atTop (𝓝 0))
    {direction : ℕ → Matrix (Fin 3) (Fin 3) ℝ}
    (hdirection : Tendsto direction atTop (𝓝 limitDirection))
    (hsymm : ∀ n, (base + scale n • direction n).IsHermitian)
    (hrefused : ∀ n, ¬ (base + scale n • direction n).PosDef) :
    nullProbe ⬝ᵥ (limitDirection *ᵥ nullProbe) ≤ 0 := by
  obtain ⟨probe, hprobeUnit, hprobeKernel, hprobeSlope⟩ :=
    exists_unit_kernel_slope_nonpos_of_refused_firstOrder hbase hscalePos
      hscale hdirection hsymm hrefused
  obtain ⟨coefficient, rfl⟩ := hkernelLine probe hprobeKernel
  have hcoefficientSq : coefficient ^ 2 = 1 := by
    simpa only [smul_dotProduct, dotProduct_smul, smul_eq_mul, hnullUnit,
      mul_one, ← pow_two] using hprobeUnit
  have hscaledSlope :
      (coefficient • nullProbe) ⬝ᵥ
          (limitDirection *ᵥ (coefficient • nullProbe))
        = coefficient ^ 2 *
            (nullProbe ⬝ᵥ (limitDirection *ᵥ nullProbe)) := by
    rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul]
    simp only [smul_eq_mul]
    ring
  rw [hscaledSlope, hcoefficientSq, one_mul] at hprobeSlope
  exact hprobeSlope

/-- **TWO-SIDED SPLIT REFUSAL KILLS THE TRANSVERSE READING.**  Suppose the
two copies of one atom have opposite first variations `± linePairForm atom
velocity`, and both corresponding blocks remain refused.  At a simple null
which reads the base atom nontrivially, the split velocity must be orthogonal
to that null.

This is the exact analytic consumer of the finite split geometry: the two
one-sided refusal inequalities give opposite signs for the same scalar, so
the scalar vanishes. -/
theorem velocity_dot_null_eq_zero_of_twoSided_refused_firstOrder
    {base : Matrix (Fin 3) (Fin 3) ℝ} (hbase : base.PosSemidef)
    {nullProbe atom velocity : Fin 3 → ℝ}
    (hnullUnit : nullProbe ⬝ᵥ nullProbe = 1)
    (hkernelLine : KernelIsLine base nullProbe)
    (hatomRead : atom ⬝ᵥ nullProbe ≠ 0)
    {scale : ℕ → ℝ} (hscalePos : ∀ n, 0 < scale n)
    (hscale : Tendsto scale atTop (𝓝 0))
    {plusDirection minusDirection : ℕ → Matrix (Fin 3) (Fin 3) ℝ}
    (hplusDirection : Tendsto plusDirection atTop
      (𝓝 (linePairForm atom velocity)))
    (hminusDirection : Tendsto minusDirection atTop
      (𝓝 (-linePairForm atom velocity)))
    (hplusSymm : ∀ n, (base + scale n • plusDirection n).IsHermitian)
    (hminusSymm : ∀ n, (base + scale n • minusDirection n).IsHermitian)
    (hplusRefused : ∀ n, ¬ (base + scale n • plusDirection n).PosDef)
    (hminusRefused : ∀ n, ¬ (base + scale n • minusDirection n).PosDef) :
    velocity ⬝ᵥ nullProbe = 0 := by
  have hplus := nullProbe_slope_nonpos_of_refused_firstOrder hbase hnullUnit
    hkernelLine hscalePos hscale hplusDirection hplusSymm hplusRefused
  have hminus := nullProbe_slope_nonpos_of_refused_firstOrder hbase hnullUnit
    hkernelLine hscalePos hscale hminusDirection hminusSymm hminusRefused
  have hform : nullProbe ⬝ᵥ
      (linePairForm atom velocity *ᵥ nullProbe)
      = 2 * ((atom ⬝ᵥ nullProbe) * (velocity ⬝ᵥ nullProbe)) :=
    quadForm_linePairForm atom velocity nullProbe
  have hnegForm : nullProbe ⬝ᵥ
      ((-linePairForm atom velocity) *ᵥ nullProbe)
      = -(nullProbe ⬝ᵥ (linePairForm atom velocity *ᵥ nullProbe)) := by
    simp only [Matrix.neg_mulVec, dotProduct_neg]
  rw [hform] at hplus
  rw [hnegForm, hform] at hminus
  have hproduct : (atom ⬝ᵥ nullProbe) * (velocity ⬝ᵥ nullProbe) = 0 := by
    linarith
  exact (mul_eq_zero.mp hproduct).resolve_left hatomRead

/-- **THE FULL `(5,3)` OBSTRUCTION WITH UNIT, SIMPLE NULLS.**  At every atom
of every primitive `(5,3)` tie there are two adjacent weak triples whose
named null probes are unit, span their respective kernels, and are transverse
to the chosen atom.

The new content beyond `exists_twoNull_splitObstruction_at_atom_fiveThree`
is that no simple-null hypothesis remains for the analytic limit theorem.
Each triple is one rank-one deletion from a positive-definite four-set, so
`kernelIsLine_of_posDef_add_atomMatrix` makes its kernel a line. -/
theorem exists_twoUnitSimpleNull_splitObstruction_at_atom_fiveThree
    (D : WeightedDesign 5 3) (htie : IsTie D)
    (hprimitive : IsPrimitiveDesign D) (target : Fin 5) :
    ∃ a x y : Fin 5, ∃ u v : Fin 3 → ℝ,
      a ≠ target ∧ a ≠ x ∧ a ≠ y
        ∧ target ≠ x ∧ target ≠ y ∧ x ≠ y
        ∧ Dominates D {a, target, x} ∧ Dominates D {a, target, y}
        ∧ u ⬝ᵥ u = 1 ∧ v ⬝ᵥ v = 1
        ∧ (subsetSum D {a, target, x} - 1) *ᵥ u = 0
        ∧ (subsetSum D {a, target, y} - 1) *ᵥ v = 0
        ∧ KernelIsLine (subsetSum D {a, target, x} - 1) u
        ∧ KernelIsLine (subsetSum D {a, target, y} - 1) v
        ∧ D.atom target ⬝ᵥ u ≠ 0 ∧ D.atom target ⬝ᵥ v ≠ 0
        ∧ tripleBracket (D.atom target) u v ≠ 0 := by
  obtain ⟨a, x, y, rawU, rawV, hdata⟩ :=
    exists_twoNull_splitObstruction_at_atom_fiveThree
      D htie hprimitive target
  rcases hdata with ⟨hat, hax, hay, htx, hty, hxy,
    hdomX, hdomY, hrawU, hrawV, htransverse⟩
  have hrawUNe : rawU ≠ 0 := by
    intro hzero
    subst rawU
    apply htransverse
    simp [tripleBracket_eq]
  have hrawVNe : rawV ≠ 0 := by
    intro hzero
    subst rawV
    apply htransverse
    simp [tripleBracket_eq]
  let u := unitize rawU
  let v := unitize rawV
  have huUnit : u ⬝ᵥ u = 1 := unitize_dotProduct_self hrawUNe
  have hvUnit : v ⬝ᵥ v = 1 := unitize_dotProduct_self hrawVNe
  have huNull : (subsetSum D {a, target, x} - 1) *ᵥ u = 0 := by
    dsimp only [u, unitize]
    rw [Matrix.mulVec_smul, hrawU, smul_zero]
  have hvNull : (subsetSum D {a, target, y} - 1) *ᵥ v = 0 := by
    dsimp only [v, unitize]
    rw [Matrix.mulVec_smul, hrawV, smul_zero]
  have hfourCard : ({a, target, x, y} : Finset (Fin 5)).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hat, hax, hay]),
      Finset.card_insert_of_notMem (by simp [htx, hty]),
      Finset.card_insert_of_notMem (by simp [hxy]), Finset.card_singleton]
  have hfour : (subsetSum D {a, target, x, y} - 1).PosDef :=
    posDef_fourSet_of_isTie_fiveThree D htie {a, target, x, y} hfourCard
  have hyNot : y ∉ ({a, target, x} : Finset (Fin 5)) := by
    simp [Ne.symm hay, Ne.symm hty, Ne.symm hxy]
  have hxNot : x ∉ ({a, target, y} : Finset (Fin 5)) := by
    simp [Ne.symm hax, Ne.symm htx, hxy]
  have hinsertY : insert y ({a, target, x} : Finset (Fin 5))
      = {a, target, x, y} := by
    ext label
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hinsertX : insert x ({a, target, y} : Finset (Fin 5))
      = {a, target, x, y} := by
    ext label
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hliftU : ((subsetSum D {a, target, x} - 1)
      + atomMatrix (D.atom y)).PosDef := by
    rw [← insertGap_eq_gap_add_atomMatrix D hyNot, hinsertY]
    exact hfour
  have hliftV : ((subsetSum D {a, target, y} - 1)
      + atomMatrix (D.atom x)).PosDef := by
    rw [← insertGap_eq_gap_add_atomMatrix D hxNot, hinsertX]
    exact hfour
  have huLine : KernelIsLine (subsetSum D {a, target, x} - 1) u :=
    kernelIsLine_of_posDef_add_atomMatrix huNull huUnit hliftU
  have hvLine : KernelIsLine (subsetSum D {a, target, y} - 1) v :=
    kernelIsLine_of_posDef_add_atomMatrix hvNull hvUnit hliftV
  have hrepU :
      (D.atom a ⬝ᵥ u) • D.atom a
          + (D.atom target ⬝ᵥ u) • D.atom target
          + (D.atom x ⬝ᵥ u) • D.atom x = u := by
    exact nullProbe_reproduction_triple D hat hax htx
      (subsetSum_mulVec_eq_self_of_gap_mulVec_zero D huNull)
  have hrepV :
      (D.atom a ⬝ᵥ v) • D.atom a
          + (D.atom target ⬝ᵥ v) • D.atom target
          + (D.atom y ⬝ᵥ v) • D.atom y = v := by
    exact nullProbe_reproduction_triple D hat hay hty
      (subsetSum_mulVec_eq_self_of_gap_mulVec_zero D hvNull)
  have huReadings := readings_ne_zero_of_nullProbe_of_pairGapMinor_pos D
    (pairGapMinor_pos_of_isTie_fiveThree D htie hprimitive hat)
    (pairGapMinor_pos_of_isTie_fiveThree D htie hprimitive hax)
    (pairGapMinor_pos_of_isTie_fiveThree D htie hprimitive htx)
    (unitize_ne_zero hrawUNe) hrepU
  have hvReadings := readings_ne_zero_of_nullProbe_of_pairGapMinor_pos D
    (pairGapMinor_pos_of_isTie_fiveThree D htie hprimitive hat)
    (pairGapMinor_pos_of_isTie_fiveThree D htie hprimitive hay)
    (pairGapMinor_pos_of_isTie_fiveThree D htie hprimitive hty)
    (unitize_ne_zero hrawVNe) hrepV
  have htargetReadU : D.atom target ⬝ᵥ u ≠ 0 := huReadings.2.1
  have htargetReadV : D.atom target ⬝ᵥ v ≠ 0 := hvReadings.2.1
  have huScaleNe : (Real.sqrt (rawU ⬝ᵥ rawU))⁻¹ ≠ 0 := by
    exact inv_ne_zero (Real.sqrt_pos.mpr (dotProduct_self_pos hrawUNe)).ne'
  have hvScaleNe : (Real.sqrt (rawV ⬝ᵥ rawV))⁻¹ ≠ 0 := by
    exact inv_ne_zero (Real.sqrt_pos.mpr (dotProduct_self_pos hrawVNe)).ne'
  have huvTransverse : tripleBracket (D.atom target) u v ≠ 0 := by
    intro hzero
    have hscaled :
        (1 : ℝ) * (Real.sqrt (rawU ⬝ᵥ rawU))⁻¹
            * (Real.sqrt (rawV ⬝ᵥ rawV))⁻¹
            * tripleBracket (D.atom target) rawU rawV = 0 := by
      rw [← tripleBracket_smul_slots]
      simpa only [one_smul, u, v, unitize] using hzero
    rcases mul_eq_zero.mp hscaled with hscaleZero | hbracketZero
    · rcases mul_eq_zero.mp hscaleZero with hscaleZero | hscaleZero
      · exact huScaleNe (by simpa using hscaleZero)
      · exact hvScaleNe hscaleZero
    · exact htransverse hbracketZero
  exact ⟨a, x, y, u, v, hat, hax, hay, htx, hty, hxy,
    hdomX, hdomY, huUnit, hvUnit, huNull, hvNull, huLine, hvLine,
    htargetReadU, htargetReadV, huvTransverse⟩

end Gtz
