/-
# The kernel side of the leverage count: the assembly of a count-six crux has rank six

`Gtz/Wave/SixPositiveMultipliers.lean` counts the leverages of the range assembly
`Ra = Σ_T μ_T a_T a_Tᵀ`, with `a_T = Vᵀ y_T` the range part of a tight direction.  The exact
sum `Σ_c Θ_c = 9` and the rank bound `rank X_c ≤ min (d_c, 3)`, `X_c = Ra^{-1/2} Ra_c
Ra^{-1/2}`, give the degree law `2 n_1 + n_2 ≤ 3`.  That count reads one half of each tight
direction.  The other half is the kernel part `b_T = Kᵀ y_T`, and this module counts it.

## The rank split

The commutation `P Ξ = Ξ P` of the assembly `Ξ = Σ_T μ_T y_T y_Tᵀ` gives `Vᵀ Ξ K = 0`, so the
assembly splits along the chart:

    rank Ξ = rank Ra + rank Rb,     Ra = Vᵀ Ξ V,   Rb = Kᵀ Ξ K.

The range half `Ra > 0` is the landed `Gtz.positiveSpanSixThree`.  This module proves the
kernel half in the primal frame and lands the full rank:
`Gtz.SixThreeCrux.assembly_mulVec_eq_zero_of_card_eq_six` and
`Gtz.SixThreeCrux.isUnit_det_assembly_of_card_eq_six`.  The Lean proof states the split in
vector form and needs no rank arithmetic: the commutation keeps the chart image of a kernel
vector of `Ξ` inside the range, `Gtz.positiveSpanSixThree` makes that image zero, and the
kernel-side spanning law of section 4 finishes.

## The kill

A nonzero `x` in the kernel of the chart that is orthogonal to every tight direction of positive
multiplier gives a second-order descent.  With a range vector `u = P u` the skew
`K = x uᵀ - u xᵀ` has

    S y = 2 (u ⬝ y) x + 2 (x ⬝ y) u,     y ⬝ S y = 4 (x ⬝ y) (u ⬝ y),
    y ⬝ C y = 4 |u|² (x ⬝ y)² - 4 |x|² (u ⬝ y)².

At a block of positive multiplier the first pairing vanishes.  That block is flat, and its
straight coefficient AT THE TEST VECTOR ZERO is `-4 |x|² (u ⬝ y)² ≤ 0`, strictly negative where
`u ⬝ y ≠ 0`.  At a block of zero multiplier the flatness asks for `u ⬝ y = 0`, and that block
carries no weight in the average.  At most one active triple carries a zero multiplier
(`Gtz.SixThreeCrux.five_le_card_filter_pos_multiplier`), so the rejection formula supplies a
range vector orthogonal to that one triple and not orthogonal to every positive one.

This kill is the mirror of `Gtz.SixThreeCrux.false_of_common_normal_of_card_eq_six`, with the
two frames exchanged, and it is shorter.  The `E_A` side of the block form needs no Löwner test
vector and no pseudo-inverse.

## What this module does not land

`Gtz/Wave/DualLeverageCount.lean` lands the count of positive multipliers by a different route:
the flip carries the kernel half to the range half of the flipped crux, the two leverages of a
block add to one, and a zero multiplier breaks that identity.  Its
`Gtz.SixThreeCrux.card_filter_pos_multiplier_eq_six` is the count, and its
`Gtz.dyadAssembly_dualTightVec_det_isUnit` is the flipped form of the kernel spanning law of
section 4.  The two spanning statements have equal content, because the flip carries
`range Ξ ∩ ker P` onto `range Ξ_E ∩ range P_E` by an invertible map.  What section 4 adds is the
primal frame and a proof by descent alone, with no flip.

## The two rank directions and the weight sum

The complement `1 - X_c` has rank at most `min (e_c, 3)` with `e_c = m₊ - d_c`, so at least
`3 - e_c` eigenvalues of `X_c` equal one, and `Θ_c ≥ w_c + max (0, 3 - e_c)`.  Against
`Σ_c Θ_c = 9` that reads `Σ_c w_c ≤ 9 - Σ_c max (0, 3 - e_c)`, the only exact upper bound on the
weight sum `W = Σ_c w_c` that the leverage count gives.  It is VACUOUS.  The landed dual degree
law (`Gtz/Wave/FamilyPatternPrune.lean`) already caps `2 #{c : e_c = 1} + #{c : e_c = 2}` by
three, so the bound never falls below `W ≤ 6`, against `W < 1` from the negative level.  The
same count on the kernel side, where the eigenvalue of the row law is `1 - w_c`, reproves the
dual degree law without the flip and caps `W` by `Σ_c min (d_c, 3) - 9 ≥ 6`.  A crux needs
`W > 0.7791` and the census stops at `0.7639`, so a proof of the count-six rung through `W` must
be sharp to one part in seventy.  Rank counting is not that instrument.

Measured (`scratchpad/fakecrux/qlrc_kernelspan.jl`, 88 stationary data of counts five to nine,
256 bits).  `Vᵀ Ξ K` vanishes to `1.6e-71`.  The rank split `rank Ξ = rank Ra + rank Rb ≤ m₊`
holds at 88 of 88 data.  The slope identity, the flat identity and the curvature identity of the
skew hold to `1.2e-74`.  Both leverage sums equal nine to `5.4e-71`, and the kernel-side row law
`Rb_c q_c = (1 - w_c) Rb q_c` holds to `1.2e-71`.  `Ra` or `Rb` is singular at one datum, the
orbit at `(2 - √5)/6` with `m₊ = 4`, where both ranks are two.  The eigenvalue `w_c` is the
smallest one of `X_c` at 444 of 522 atoms and the middle one at the other 78.  The upper rank
bound has least slack `1.8e-7` and the lower rank bound has least slack `0.033`.
-/
import Gtz.Wave.SixPositiveMultipliers

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

/-! ## 1. The skew of a kernel vector and a range vector -/

section Skew

variable {projection : Matrix (Fin 6) (Fin 6) ℝ} {kernelVec rangeVec : Fin 6 → ℝ}

/-- The two frames of a skew are orthogonal. -/
theorem dotProduct_eq_zero_of_kernel_of_range (hsymm : projectionᵀ = projection)
    (hker : projection *ᵥ kernelVec = 0) (hrange : projection *ᵥ rangeVec = rangeVec) :
    rangeVec ⬝ᵥ kernelVec = 0 := by
  have hpair : rangeVec ⬝ᵥ (projection *ᵥ kernelVec) = (projection *ᵥ rangeVec) ⬝ᵥ kernelVec := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm]
  rw [hker, dotProduct_zero, hrange] at hpair
  exact hpair.symm

/-- The skew image of a probe. -/
theorem normalSkew_kernel_range_mulVec (probe : Fin 6 → ℝ) :
    normalSkew kernelVec rangeVec *ᵥ probe
      = (rangeVec ⬝ᵥ probe) • kernelVec - (kernelVec ⬝ᵥ probe) • rangeVec :=
  normalSkew_mulVec kernelVec rangeVec probe

/-- The skew image of a chart image. -/
theorem normalSkew_mulVec_chart (hsymm : projectionᵀ = projection)
    (hker : projection *ᵥ kernelVec = 0) (hrange : projection *ᵥ rangeVec = rangeVec)
    (probe : Fin 6 → ℝ) :
    normalSkew kernelVec rangeVec *ᵥ (projection *ᵥ probe)
      = (rangeVec ⬝ᵥ probe) • kernelVec := by
  have hpair : ∀ a b : Fin 6 → ℝ, a ⬝ᵥ (projection *ᵥ b) = (projection *ᵥ a) ⬝ᵥ b :=
    fun a b => by rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm]
  rw [normalSkew_kernel_range_mulVec, hpair rangeVec probe, hpair kernelVec probe, hrange, hker,
    zero_dotProduct, zero_smul, sub_zero]

/-- The chart image of a skew image. -/
theorem chart_mulVec_normalSkew_mulVec (hker : projection *ᵥ kernelVec = 0)
    (hrange : projection *ᵥ rangeVec = rangeVec) (probe : Fin 6 → ℝ) :
    projection *ᵥ (normalSkew kernelVec rangeVec *ᵥ probe)
      = -((kernelVec ⬝ᵥ probe) • rangeVec) := by
  rw [normalSkew_kernel_range_mulVec, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul,
    hker, hrange, smul_zero, zero_sub]

/-- **THE SLOPE OF THE SKEW.**  At weight direction zero the slope image of a probe is a
combination of the two frames. -/
theorem chartSlopeMatrix_kernel_range_mulVec (hsymm : projectionᵀ = projection)
    (hker : projection *ᵥ kernelVec = 0) (hrange : projection *ᵥ rangeVec = rangeVec)
    (probe : Fin 6 → ℝ) :
    chartSlopeMatrix projection (normalSkew kernelVec rangeVec) 0 *ᵥ probe
      = (2 : ℝ) • ((rangeVec ⬝ᵥ probe) • kernelVec + (kernelVec ⬝ᵥ probe) • rangeVec) := by
  have hdiagZero : Matrix.diagonal (0 : Fin 6 → ℝ) = 0 := Matrix.diagonal_zero
  rw [chartSlopeMatrix, hdiagZero, sub_zero, Matrix.smul_mulVec, Matrix.sub_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    normalSkew_mulVec_chart hsymm hker hrange probe,
    chart_mulVec_normalSkew_mulVec hker hrange probe, sub_neg_eq_add]

/-- **THE FLAT FUNCTIONAL OF THE SKEW** is the product of the two pairings. -/
theorem chartFlatFunctional_kernel_range (hsymm : projectionᵀ = projection)
    (hker : projection *ᵥ kernelVec = 0) (hrange : projection *ᵥ rangeVec = rangeVec)
    (probe : Fin 6 → ℝ) :
    chartFlatFunctional projection (normalSkew kernelVec rangeVec) 0 probe
      = 4 * (kernelVec ⬝ᵥ probe) * (rangeVec ⬝ᵥ probe) := by
  rw [chartFlatFunctional, chartSlopeMatrix_kernel_range_mulVec hsymm hker hrange probe,
    dotProduct_smul, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, dotProduct_comm probe kernelVec, dotProduct_comm probe rangeVec]
  ring

/-- **THE STRAIGHT CURVATURE OF THE SKEW** at a probe. -/
theorem chartStraightCurvature_kernel_range (hsymm : projectionᵀ = projection)
    (hker : projection *ᵥ kernelVec = 0) (hrange : projection *ᵥ rangeVec = rangeVec)
    (probe : Fin 6 → ℝ) :
    probe ⬝ᵥ (chartStraightCurvatureMatrix projection (normalSkew kernelVec rangeVec) *ᵥ probe)
      = 4 * (rangeVec ⬝ᵥ rangeVec) * (kernelVec ⬝ᵥ probe) ^ 2
        - 4 * (kernelVec ⬝ᵥ kernelVec) * (rangeVec ⬝ᵥ probe) ^ 2 := by
  set skew := normalSkew kernelVec rangeVec with hskewdef
  have hmk : rangeVec ⬝ᵥ kernelVec = 0 :=
    dotProduct_eq_zero_of_kernel_of_range hsymm hker hrange
  have hkm : kernelVec ⬝ᵥ rangeVec = 0 := by rw [dotProduct_comm]; exact hmk
  have hKker : skew *ᵥ kernelVec = -((kernelVec ⬝ᵥ kernelVec) • rangeVec) := by
    rw [hskewdef, normalSkew_kernel_range_mulVec, hmk, zero_smul, zero_sub]
  have hKrange : skew *ᵥ rangeVec = (rangeVec ⬝ᵥ rangeVec) • kernelVec := by
    rw [hskewdef, normalSkew_kernel_range_mulVec, hkm, zero_smul, sub_zero]
  have hKprobe : skew *ᵥ probe
      = (rangeVec ⬝ᵥ probe) • kernelVec - (kernelVec ⬝ᵥ probe) • rangeVec :=
    normalSkew_kernel_range_mulVec probe
  have hKKprobe : skew *ᵥ (skew *ᵥ probe)
      = ((rangeVec ⬝ᵥ probe) * (kernelVec ⬝ᵥ kernelVec)) • (-rangeVec)
        + ((kernelVec ⬝ᵥ probe) * (rangeVec ⬝ᵥ rangeVec)) • (-kernelVec) := by
    rw [hKprobe, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hKker, hKrange]
    funext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    ring
  have hfirst : (projection * skew * skew) *ᵥ probe
      = ((rangeVec ⬝ᵥ probe) * (kernelVec ⬝ᵥ kernelVec)) • (-rangeVec) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hKKprobe, Matrix.mulVec_add,
      Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_neg, Matrix.mulVec_neg, hker, hrange,
      neg_zero, smul_zero, add_zero]
  have hPKprobe : projection *ᵥ (skew *ᵥ probe) = (kernelVec ⬝ᵥ probe) • (-rangeVec) := by
    rw [hKprobe, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hker, hrange,
      smul_zero, zero_sub, ← smul_neg]
  have hsecond : (skew * projection * skew) *ᵥ probe
      = ((kernelVec ⬝ᵥ probe) * (rangeVec ⬝ᵥ rangeVec)) • (-kernelVec) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hPKprobe, Matrix.mulVec_smul,
      Matrix.mulVec_neg, hKrange]
    funext i
    simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    ring
  rw [chartStraightCurvatureMatrix, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    hfirst, hsecond]
  simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_neg]
  rw [dotProduct_comm probe kernelVec, dotProduct_comm probe rangeVec]
  ring

end Skew

/-! ## 2. The kill -/

/-- **A KERNEL NORMAL OF THE POSITIVE TIGHT DIRECTIONS KILLS A CRUX WITH SIX ACTIVE
TRIPLES.**  Take a nonzero `x` in the kernel of the chart, orthogonal to the tight direction
of every active triple of positive multiplier, and a range vector `u` orthogonal to the tight
direction of every active triple of zero multiplier, with `u ⬝ y ≠ 0` at one triple of
positive multiplier.  The skew `x uᵀ - u xᵀ` is flat at every active block, its straight
coefficients at the test vector zero are `-4 |x|² (u ⬝ y_T)² ≤ 0` on the support of the
multiplier, and the average is negative. -/
theorem SixThreeCrux.false_of_kernel_normal_of_card_eq_six (crux : SixThreeCrux)
    (hsix : (chartArgmaxFamily (chartPointOfDesign crux.design)).card = 6)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)} {multiplier : Finset (Fin 6) → ℝ}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hannihilator : ∀ direction : Fin 6 → ℝ, (∑ atomIndex : Fin 6, direction atomIndex = 0) →
      (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        ∑ atomIndex : Fin 6, direction atomIndex * tightDir triple atomIndex ^ 2 = 0) →
      direction = 0)
    (hnonneg : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      0 ≤ multiplier triple)
    (hmulSum : ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      multiplier triple = 1)
    {kernelVec rangeVec : Fin 6 → ℝ}
    (hker : (chartPointOfDesign crux.design).chart *ᵥ kernelVec = 0) (hkerNe : kernelVec ≠ 0)
    (hrange : (chartPointOfDesign crux.design).chart *ᵥ rangeVec = rangeVec)
    (hkerPerp : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      0 < multiplier triple → kernelVec ⬝ᵥ tightDir triple = 0)
    (hrangePerp : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      multiplier triple = 0 → rangeVec ⬝ᵥ tightDir triple = 0)
    (hhit : ∃ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      0 < multiplier triple ∧ rangeVec ⬝ᵥ tightDir triple ≠ 0) : False := by
  classical
  set point := chartPointOfDesign crux.design with hpoint
  set family := chartArgmaxFamily point with hfamily
  set skew := normalSkew kernelVec rangeVec with hskewdef
  have hsymm : point.chartᵀ = point.chart := point.isSymmetric
  have hskew : skewᵀ = -skew := normalSkew_transpose kernelVec rangeVec
  -- every triple is on the support of the multiplier or carries a zero multiplier
  have hsplit : ∀ triple ∈ family, 0 < multiplier triple ∨ multiplier triple = 0 := by
    intro triple hmem
    rcases lt_or_eq_of_le (hnonneg triple hmem) with hpos | hzero
    · exact Or.inl hpos
    · exact Or.inr hzero.symm
  -- the flatness at every active block
  have hflat : ∀ triple ∈ family,
      chartFlatFunctional point.chart skew 0 (tightDir triple) = 0 := by
    intro triple hmem
    rw [hskewdef, chartFlatFunctional_kernel_range hsymm hker hrange]
    rcases hsplit triple hmem with hpos | hzero
    · rw [hkerPerp triple hmem hpos]; ring
    · rw [hrangePerp triple hmem hzero]; ring
  -- the straight coefficient at the test vector zero
  have hcoef : ∀ probe : Fin 6 → ℝ, straightSecondCoefficient point skew 0 probe 0
      = 4 * (rangeVec ⬝ᵥ rangeVec) * (kernelVec ⬝ᵥ probe) ^ 2
        - 4 * (kernelVec ⬝ᵥ kernelVec) * (rangeVec ⬝ᵥ probe) ^ 2 := by
    intro probe
    rw [straightSecondCoefficient, rayleighCoefficientTwo]
    simp only [Matrix.mulVec_zero, dotProduct_zero, zero_dotProduct, zero_add, add_zero]
    rw [hskewdef, chartStraightCurvature_kernel_range hsymm hker hrange probe]
  -- the coefficient on the support of the multiplier
  have hsupportCoef : ∀ triple ∈ family, 0 < multiplier triple →
      straightSecondCoefficient point skew 0 (tightDir triple) 0
        = -(4 * (kernelVec ⬝ᵥ kernelVec) * (rangeVec ⬝ᵥ tightDir triple) ^ 2) := by
    intro triple hmem hpos
    rw [hcoef, hkerPerp triple hmem hpos]
    ring
  have hkerPos : 0 < kernelVec ⬝ᵥ kernelVec := dotProduct_self_pos_of_ne_zero hkerNe
  -- the average is negative
  obtain ⟨base, hbase, hbasePos, hbaseHit⟩ := hhit
  have hterm : ∀ triple ∈ family,
      multiplier triple * straightSecondCoefficient point skew 0 (tightDir triple) 0 ≤ 0 := by
    intro triple hmem
    rcases hsplit triple hmem with hpos | hzero
    · rw [hsupportCoef triple hmem hpos, mul_neg, neg_nonpos]
      exact mul_nonneg hpos.le
        (mul_nonneg (mul_nonneg (by norm_num) hkerPos.le) (sq_nonneg _))
    · rw [hzero, zero_mul]
  have hbaseTerm : multiplier base
      * straightSecondCoefficient point skew 0 (tightDir base) 0 < 0 := by
    rw [hsupportCoef base hbase hbasePos, mul_neg, neg_lt_zero]
    have hsq : 0 < (rangeVec ⬝ᵥ tightDir base) ^ 2 := by positivity
    exact mul_pos hbasePos (mul_pos (mul_pos (by norm_num) hkerPos) hsq)
  have hneg : ∑ triple ∈ family,
      multiplier triple * straightSecondCoefficient point skew 0 (tightDir triple) 0 < 0 := by
    calc ∑ triple ∈ family,
          multiplier triple * straightSecondCoefficient point skew 0 (tightDir triple) 0
        < ∑ triple ∈ family, (0 : ℝ) := Finset.sum_lt_sum hterm ⟨base, hbase, hbaseTerm⟩
      _ = 0 := Finset.sum_const_zero
  -- the certificate
  have hdirSum : ∑ atomIndex : Fin 6, (0 : Fin 6 → ℝ) atomIndex = 0 := by simp
  have hsupport : ∀ triple ∈ family, ∀ atomIndex : Fin 6, atomIndex ∉ triple →
      (0 : Fin 6 → ℝ) atomIndex = 0 := fun _ _ _ _ => rfl
  exact (nonempty_secondOrderDescentCertificate_of_neg_average crux hskew hdirSum htight
    (testVec := fun _ => 0) hsupport hflat hmulSum
    (fun target hperpTarget => exists_correction_of_card_eq_six hsix hassembly hannihilator
      point.chart target hperpTarget) hneg).elim crux.false_of_secondOrderDescentCertificate

/-! ## 3. A range direction that misses one vector and meets a spanning family -/

/-- **THE RANGE DIRECTION OF THE KILL.**  Take a family of vectors of `ℝ³` with no common
normal and one more vector.  Some direction is orthogonal to that one vector and is not
orthogonal to every member of the family. -/
theorem exists_dotProduct_eq_zero_and_ne_zero {index : Type*} [DecidableEq index]
    (support : Finset index) (vecOf : index → (Fin 3 → ℝ)) (missVec : Fin 3 → ℝ)
    (hspan : ∀ normal : Fin 3 → ℝ, (∀ label ∈ support, normal ⬝ᵥ vecOf label = 0) → normal = 0) :
    ∃ dir : Fin 3 → ℝ, dir ⬝ᵥ missVec = 0 ∧ ∃ label ∈ support, dir ⬝ᵥ vecOf label ≠ 0 := by
  classical
  by_cases hmiss : missVec = 0
  · obtain ⟨label, hlabel, hne⟩ : ∃ label ∈ support, vecOf label ≠ 0 := by
      by_contra hall
      simp only [not_exists, not_and, not_not] at hall
      have := hspan ![1, 0, 0] fun label hlabel => by rw [hall label hlabel, dotProduct_zero]
      have hone := congrFun this 0
      norm_num at hone
    exact ⟨vecOf label, by rw [hmiss, dotProduct_zero], label, hlabel,
      (dotProduct_self_pos_of_ne_zero hne).ne'⟩
  · have hmisspos : 0 < missVec ⬝ᵥ missVec := dotProduct_self_pos_of_ne_zero hmiss
    by_cases hgap : ∃ label ∈ support,
        (missVec ⬝ᵥ missVec) * (vecOf label ⬝ᵥ vecOf label) - (vecOf label ⬝ᵥ missVec) ^ 2 ≠ 0
    · obtain ⟨label, hlabel, hne⟩ := hgap
      refine ⟨(missVec ⬝ᵥ missVec) • vecOf label - (vecOf label ⬝ᵥ missVec) • missVec, ?_,
        label, hlabel, ?_⟩
      · rw [sub_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
        ring
      · rw [sub_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
          dotProduct_comm missVec (vecOf label)]
        intro hzero
        exact hne (by linear_combination hzero)
    · exfalso
      simp only [not_exists, not_and, not_not] at hgap
      -- every direction orthogonal to the one vector meets the whole family orthogonally
      have hperpzero : ∀ normal : Fin 3 → ℝ, normal ⬝ᵥ missVec = 0 → normal = 0 := by
        intro normal hnormalPerp
        refine hspan normal fun label hlabel => ?_
        set rej : Fin 3 → ℝ :=
          (missVec ⬝ᵥ missVec) • vecOf label - (vecOf label ⬝ᵥ missVec) • missVec with hrej
        have hrejzero : rej = 0 := by
          by_contra hrejne
          have hpos := dotProduct_self_pos_of_ne_zero hrejne
          have hcomm : vecOf label ⬝ᵥ missVec = missVec ⬝ᵥ vecOf label := dotProduct_comm _ _
          have hval : rej ⬝ᵥ rej = (missVec ⬝ᵥ missVec)
              * ((missVec ⬝ᵥ missVec) * (vecOf label ⬝ᵥ vecOf label)
                - (vecOf label ⬝ᵥ missVec) ^ 2) := by
            simp only [hrej, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
              smul_eq_mul, hcomm]
            ring
          rw [hgap label hlabel, mul_zero] at hval
          exact absurd hval hpos.ne'
        have hpair : normal ⬝ᵥ rej = 0 := by rw [hrejzero, dotProduct_zero]
        rw [hrej, dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
          hnormalPerp, mul_zero, sub_zero] at hpair
        exact (mul_eq_zero.mp hpair).resolve_left hmisspos.ne'
      -- two candidate directions read the three coordinates of the one vector
      have hone : (![-missVec 1, missVec 0, 0] : Fin 3 → ℝ) = 0 := by
        refine hperpzero _ ?_
        simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one]
        show -missVec 1 * missVec 0 + missVec 0 * missVec 1 + 0 * missVec 2 = 0
        ring
      have htwo : (![missVec 2, 0, -missVec 0] : Fin 3 → ℝ) = 0 := by
        refine hperpzero _ ?_
        simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one]
        show missVec 2 * missVec 0 + 0 * missVec 1 + -missVec 0 * missVec 2 = 0
        ring
      refine hmiss (funext fun coord => ?_)
      fin_cases coord
      · simpa using congrFun hone 1
      · exact neg_eq_zero.mp (by simpa using congrFun hone 0)
      · simpa using congrFun htwo 0

/-! ## 4. The kernel parts of the positive tight directions span -/

/-- **THE KERNEL-SIDE SPANNING LAW AT A COUNT-SIX CRUX.**  A vector in the kernel of the
chart that is orthogonal to the tight direction of every active triple of positive multiplier
is zero.  The range half of this law is `Gtz.positiveSpanSixThree`. -/
theorem SixThreeCrux.kernelNormal_eq_zero_of_card_eq_six (crux : SixThreeCrux)
    (hsix : (chartArgmaxFamily (chartPointOfDesign crux.design)).card = 6)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)} {multiplier : Finset (Fin 6) → ℝ}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hannihilator : ∀ direction : Fin 6 → ℝ, (∑ atomIndex : Fin 6, direction atomIndex = 0) →
      (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        ∑ atomIndex : Fin 6, direction atomIndex * tightDir triple atomIndex ^ 2 = 0) →
      direction = 0)
    (hnonneg : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      0 ≤ multiplier triple)
    (hmulSum : ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      multiplier triple = 1)
    (hweightSum : ∑ atomIndex : Fin 6, (chartPointOfDesign crux.design).weight atomIndex = 1)
    (hcommute : (chartPointOfDesign crux.design).chart
        * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir
      = chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir * (chartPointOfDesign crux.design).chart)
    (kernelVec : Fin 6 → ℝ)
    (hker : (chartPointOfDesign crux.design).chart *ᵥ kernelVec = 0)
    (hperp : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      0 < multiplier triple → kernelVec ⬝ᵥ tightDir triple = 0) : kernelVec = 0 := by
  classical
  by_contra hkerNe
  set point := chartPointOfDesign crux.design with hpoint
  set family := chartArgmaxFamily point with hfamily
  set frame := scaledAtomRows crux.design with hframe
  have hparseval : frameᵀ * frame = 1 := transpose_mul_scaledAtomRows crux.design
  have hchart : point.chart = frame * frameᵀ := rfl
  set tightVec : Finset (Fin 6) → (Fin 3 → ℝ) := fun triple => frameᵀ *ᵥ tightDir triple
    with htightVec
  set pos := family.filter fun triple => 0 < multiplier triple with hpos
  set zero := family.filter fun triple => multiplier triple = 0 with hzero
  -- at most one active triple carries a zero multiplier
  have hfive := crux.five_le_card_filter_pos_multiplier hsix htight hassembly hannihilator
    hnonneg hmulSum hweightSum hcommute
  have hfivepos : 5 ≤ pos.card := by rw [hpos, hfamily, hpoint]; exact hfive
  have hsplitcard : pos.card + zero.card = 6 := by
    have hcongr : (family.filter fun triple => ¬ 0 < multiplier triple) = zero := by
      rw [hzero]
      refine Finset.filter_congr fun triple hmem => ?_
      simp only [not_lt]
      exact ⟨fun hle => le_antisymm hle (hnonneg triple hmem), fun heq => heq.le⟩
    rw [hpos, ← hcongr, Finset.card_filter_add_card_filter_not, hsix]
  have hzerocard : zero.card ≤ 1 := by omega
  -- the range direction
  have hspan : ∀ normal : Fin 3 → ℝ, (∀ triple ∈ pos, normal ⬝ᵥ tightVec triple = 0) →
      normal = 0 := by
    intro normal hnormal
    refine positiveSpanSixThree crux tightDir multiplier htight hassembly hannihilator hnonneg
      hmulSum hweightSum hcommute hsix normal fun triple hmem hmul => ?_
    exact hnormal triple (by rw [hpos, Finset.mem_filter]; exact ⟨hmem, hmul⟩)
  obtain ⟨dir, hdirMiss, label, hlabel, hdirHit⟩ :=
    exists_dotProduct_eq_zero_and_ne_zero pos tightVec (∑ triple ∈ zero, tightVec triple) hspan
  set rangeVec : Fin 6 → ℝ := frame *ᵥ dir with hrangeVec
  have hpairing : ∀ triple : Finset (Fin 6), rangeVec ⬝ᵥ tightDir triple = dir ⬝ᵥ tightVec triple := by
    intro triple
    rw [hrangeVec, htightVec, dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      dotProduct_comm]
  have hrange : point.chart *ᵥ rangeVec = rangeVec := by
    rw [hrangeVec, hchart, Matrix.mulVec_mulVec, Matrix.mul_assoc, hparseval, Matrix.mul_one]
  -- the kill
  rw [hpos, Finset.mem_filter] at hlabel
  refine crux.false_of_kernel_normal_of_card_eq_six hsix htight hassembly hannihilator hnonneg
    hmulSum hker hkerNe hrange hperp ?_
    ⟨label, hlabel.1, hlabel.2, by rw [hpairing]; exact hdirHit⟩
  intro triple hmem hmulzero
  have hmemzero : triple ∈ zero := by rw [hzero, Finset.mem_filter]; exact ⟨hmem, hmulzero⟩
  have hsingle : zero = {triple} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨hmemzero, fun other hother =>
      Finset.card_le_one.mp hzerocard other hother triple hmemzero⟩
  rw [hpairing]
  rw [hsingle, Finset.sum_singleton] at hdirMiss
  exact hdirMiss

/-! ## 5. The assembly of a count-six crux is nonsingular -/

/-- **THE ASSEMBLY OF A COUNT-SIX CRUX IS INJECTIVE.**  The commutation splits the kernel of
the assembly along the chart.  The range half is empty by `Gtz.positiveSpanSixThree` and the
kernel half is empty by `Gtz.SixThreeCrux.kernelNormal_eq_zero_of_card_eq_six`, so the assembly
`Ξ = Σ_T μ_T y_T y_Tᵀ` has rank six. -/
theorem SixThreeCrux.assembly_mulVec_eq_zero_of_card_eq_six (crux : SixThreeCrux)
    (hsix : (chartArgmaxFamily (chartPointOfDesign crux.design)).card = 6)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)} {multiplier : Finset (Fin 6) → ℝ}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hannihilator : ∀ direction : Fin 6 → ℝ, (∑ atomIndex : Fin 6, direction atomIndex = 0) →
      (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        ∑ atomIndex : Fin 6, direction atomIndex * tightDir triple atomIndex ^ 2 = 0) →
      direction = 0)
    (hnonneg : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      0 ≤ multiplier triple)
    (hmulSum : ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      multiplier triple = 1)
    (hweightSum : ∑ atomIndex : Fin 6, (chartPointOfDesign crux.design).weight atomIndex = 1)
    (hcommute : (chartPointOfDesign crux.design).chart
        * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir
      = chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir * (chartPointOfDesign crux.design).chart)
    (probe : Fin 6 → ℝ)
    (hprobe : chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design))
      multiplier tightDir *ᵥ probe = 0) : probe = 0 := by
  classical
  set point := chartPointOfDesign crux.design with hpoint
  set family := chartArgmaxFamily point with hfamily
  set frame := scaledAtomRows crux.design with hframe
  have hchart : point.chart = frame * frameᵀ := rfl
  set assembly := chartMultiplierAssembly family multiplier tightDir with hassemblyDef
  -- the tight directions of positive multiplier are orthogonal to every vector of the kernel
  have hkernelPerp : ∀ vecArg : Fin 6 → ℝ, assembly *ᵥ vecArg = 0 →
      ∀ triple ∈ family, 0 < multiplier triple → tightDir triple ⬝ᵥ vecArg = 0 := by
    intro vecArg hvec triple hmem hposmul
    have hquad : vecArg ⬝ᵥ (assembly *ᵥ vecArg)
        = ∑ other ∈ family, multiplier other * (tightDir other ⬝ᵥ vecArg) ^ 2 :=
      dotProduct_mulVec_chartMultiplierAssembly family multiplier tightDir vecArg
    rw [hvec, dotProduct_zero] at hquad
    have hterms : ∀ other ∈ family, multiplier other * (tightDir other ⬝ᵥ vecArg) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun other hother =>
        mul_nonneg (hnonneg other hother) (sq_nonneg _)).mp hquad.symm
    rcases mul_eq_zero.mp (hterms triple hmem) with hmul | hsq
    · exact absurd hmul hposmul.ne'
    · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hsq
  -- the chart image of the probe lies in the kernel of the assembly, and in the range
  have hchartProbe : assembly *ᵥ (point.chart *ᵥ probe) = 0 := by
    rw [Matrix.mulVec_mulVec, ← hcommute, ← Matrix.mulVec_mulVec, hprobe, Matrix.mulVec_zero]
  set image := point.chart *ᵥ probe with himage
  have himageFix : point.chart *ᵥ image = image := by
    rw [himage, Matrix.mulVec_mulVec, point.isIdempotent]
  have hframepair : ∀ vecOne vecTwo : Fin 6 → ℝ,
      (frameᵀ *ᵥ vecOne) ⬝ᵥ (frameᵀ *ᵥ vecTwo) = (point.chart *ᵥ vecOne) ⬝ᵥ vecTwo := by
    intro vecOne vecTwo
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
      Matrix.mulVec_mulVec, ← hchart]
  have himageZero : image = 0 := by
    have hnormal : frameᵀ *ᵥ image = 0 := by
      refine positiveSpanSixThree crux tightDir multiplier htight hassembly hannihilator hnonneg
        hmulSum hweightSum hcommute hsix (frameᵀ *ᵥ image) fun triple hmem hposmul => ?_
      rw [hframepair, himageFix, dotProduct_comm]
      exact hkernelPerp image hchartProbe triple hmem hposmul
    have hfix : frame *ᵥ (frameᵀ *ᵥ image) = image := by
      rw [Matrix.mulVec_mulVec, ← hchart, himageFix]
    have hzeroimage : frame *ᵥ (frameᵀ *ᵥ image) = 0 := by
      rw [hnormal, Matrix.mulVec_zero]
    exact hfix.symm.trans hzeroimage
  -- the probe is in the kernel of the chart, and the kernel-side spanning law finishes
  exact crux.kernelNormal_eq_zero_of_card_eq_six hsix htight hassembly hannihilator hnonneg
    hmulSum hweightSum hcommute probe himageZero
    fun triple hmem hposmul => by
      rw [dotProduct_comm]; exact hkernelPerp probe hprobe triple hmem hposmul

/-- **THE ASSEMBLY OF A COUNT-SIX CRUX IS A UNIT.**  The determinant form of the rank split:
`rank Ra = 3` and `rank Rb = 3` add to the full rank six. -/
theorem SixThreeCrux.isUnit_det_assembly_of_card_eq_six (crux : SixThreeCrux)
    (hsix : (chartArgmaxFamily (chartPointOfDesign crux.design)).card = 6)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)} {multiplier : Finset (Fin 6) → ℝ}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hannihilator : ∀ direction : Fin 6 → ℝ, (∑ atomIndex : Fin 6, direction atomIndex = 0) →
      (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        ∑ atomIndex : Fin 6, direction atomIndex * tightDir triple atomIndex ^ 2 = 0) →
      direction = 0)
    (hnonneg : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      0 ≤ multiplier triple)
    (hmulSum : ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      multiplier triple = 1)
    (hweightSum : ∑ atomIndex : Fin 6, (chartPointOfDesign crux.design).weight atomIndex = 1)
    (hcommute : (chartPointOfDesign crux.design).chart
        * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir
      = chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir * (chartPointOfDesign crux.design).chart) :
    IsUnit (chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design))
      multiplier tightDir).det := by
  refine isUnit_iff_ne_zero.mpr fun hdet => ?_
  obtain ⟨probe, hprobeNe, hprobeKer⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  exact hprobeNe (crux.assembly_mulVec_eq_zero_of_card_eq_six hsix htight hassembly hannihilator
    hnonneg hmulSum hweightSum hcommute probe hprobeKer)

end Gtz
