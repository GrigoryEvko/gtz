/-
# The whitened configuration of a crux: six atoms on one sphere, and the weight total

## What this module does

Whiten a crux by its own assembly.  The range block of the assembly is
`Ra = Σ_T μ_T a_T a_Tᵀ` with `a_T = Vᵀ y_T` the tight direction of the active triple `T` in
the range frame `V = scaledAtomRows`.  Shift the design by the level: the SHIFTED ATOM is
`ã_c = w_c^{-1/2} V_c` with `w_c = t_c + v` the level weight and `V_c` the row of the scaled
frame.  Five exact facts hold at once.

* `Gtz.sum_smul_atomMatrix_shiftedAtom`: `Σ_c w_c ã_c ã_cᵀ = 1`.  The shifted atoms carry a
  Parseval frame with the LEVEL weights.
* `Gtz.dotProduct_shiftedAtom_dyadAssembly`: `ã_cᵀ Ra ã_c = 1/6` at EVERY atom.  The six
  shifted atoms sit on ONE sphere of the assembly metric.
* `Gtz.six_mul_trace_dyadAssembly_eq_sum_levelWeight`: `6 tr Ra = Σ_c w_c`.  The level total
  is the trace of the assembly.
* `Gtz.sum_levelWeight_eq_six_mul_sum_multiplier_normSq`: `Σ_c w_c = 6 Σ_T μ_T |a_T|²`.  The
  level total is six times the multiplier average of the range fraction `s_T = y_Tᵀ P y_T`.
* `Gtz.shiftedBlockSum_mulVec_rangeTight`: the shifted block of an active triple fixes its own
  tight vector, `(Σ_{c∈T} ã_c ã_cᵀ) a_T = a_T`.

The whitened picture is the congruence by a root of `6 Ra`, which a count-six crux carries
because its assembly is positive definite (`Gtz.SixThreeCrux.posDef_dyadAssembly`).  The
shifted atoms become UNIT vectors `z_c`, the frame operator becomes `U = Σ_c w_c z_c z_cᵀ` of
trace `Σ_c w_c`, the tight vectors become a MULTIPLIER-TIGHT frame `Σ_T μ_T u_T u_Tᵀ = 1`,
every active block kills its own tight vector, `(Σ_{c∈T} z_c z_cᵀ - U) u_T = 0`, and the row law
reads `Σ_{T ∋ c} μ_T (z_c · u_T) u_T = w_c z_c`.
`Gtz.SixThreeCrux.exists_whitenedConfiguration` states the package.

The semidefinite half of the block dictionary, `Σ_{c∈T} z_c z_cᵀ ⪰ U` at an active triple, is NOT
in this module.  Through the congruence it is the domination `Σ_{c∈T} ã_c ã_cᵀ ⪰ 1`, which is the
positive semidefinite level block `P[T] ⪰ diag(w_T)` read through the inverse monotonicity of the
Loewner order.  The module takes a domination of that shape as a HYPOTHESIS, at a probe weight
vector, and never as a property of the datum.

## What the module proves about the weight total

`Gtz.sum_le_sum_levelWeight_of_shiftedDomination`.  THE WEIGHT TOTAL IS MAXIMAL: no
nonnegative weight vector for which every active triple still dominates the shifted design has
a larger total.  The proof is four lines and needs no inverse.  Contract the domination at the
tight vector `a_T`, use the kernel identity, weight by the multiplier and sum: the sphere
reading turns the left side into `(Σ_c w'_c)/6` and the trace law turns the right side into
`(Σ_c w_c)/6`.  The multipliers are the certificate, so the level is the value of a convex
program in the weights alone, with the atoms held fixed.

`Gtz.sum_levelWeight_le_sum_trace_of_dualFamily`.  THE DUAL BOUND: for every
family of positive semidefinite forms `Λ_T` whose readings at an atom sum to at least one,
`Σ_c w_c ≤ Σ_T tr Λ_T`.  This is the shape of a certificate for a ceiling on the level.

## The ceiling, and what is open

The corner law gives `v > -37/1000` at a crux (`Gtz.SixThreeCrux.neg_thirty_seven_thousandths_lt_value`),
that is `Σ_c w_c > 389/500`.  `Gtz.WhitenedLevelCeilingSixThree` is the opposite bound at a
count-six crux, and `Gtz.isSixThreeActiveCountExcluded_six_of_whitenedLevelCeiling` closes
count six from it.  The census measures `Σ_c w_c ≤ 0.659` at every genuine count-six datum, so
the Prop has a margin of `0.12` in the population and no proof.

Two facts fix the shape of a proof.  The dual bound is ATTAINED at `Λ_T = Ra` for each of the six
triples, because the assembly reads `1/6` at every shifted atom and the family has six members:
the bound is an exact reformulation of the ceiling and not a weakening, so a certificate is a
family of six forms whose traces total less than `389/500`.  And the clauses of the configuration
do not bound the total on their own: three DOUBLED orthonormal atoms with `w_c = 1/2` give
`U = 1`, put every transversal triple exactly at the level, and have weight total three.  Their
blocks are degenerate, because `G_T - U` is zero and the kernel is the whole space.  Measured
(`scratchpad/fakecrux/qwhiten_relax.jl`, `logs/qwhiten_relax.log`): at every one of the 28
covering six-families of transversal triples the row law and the multiplier-tight frame are
satisfiable there, with squared residual `8e-24`.  A proof of the ceiling must consume the
NONDEGENERACY of the blocks, or the negative level, and not the configuration alone.

Measured (`scratchpad/fakecrux/qwhiten.jl`, `logs/qwhiten.log`, 88 stationary data of counts
five to nine, 256 bits): every identity of this module holds with worst residual `1.2e-68`, at
the 87 data whose assembly is nonsingular.  The one datum with a singular assembly is the
count-five orbit at `(2 - √5)/6`.  The two-sided reading
`λ_min(U) ≤ λ_min(G_T) ≤ λ_max(U)` holds at every active triple of every datum.
-/
import Gtz.Wave.SixPositiveMultipliers
import Gtz.Wave.LevelConicPencil
import Gtz.Wave.CornerThresholdLaw

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

/-! ## 1. The level-shifted atoms -/

/-- The two square-root factors of a shifted atom multiply to the inverse level weight. -/
theorem inv_sqrt_mul_inv_sqrt {value : ℝ} (hvalue : 0 < value) :
    (Real.sqrt value)⁻¹ * (Real.sqrt value)⁻¹ = value⁻¹ := by
  rw [← mul_inv, Real.mul_self_sqrt hvalue.le]

/-- **The shifted atom** `ã_c = w_c^{-1/2} √t_c g_c`, with `w_c = t_c + v` the level weight of
the design's own chart point.  The shifted atoms carry a Parseval frame with the level
weights, which the raw atoms carry with the raw weights. -/
noncomputable def shiftedAtom (design : WeightedDesign 6 3) (atomIndex : Fin 6) : Fin 3 → ℝ :=
  (Real.sqrt ((chartPointOfDesign design).weight atomIndex
      + chartObjective (chartPointOfDesign design)))⁻¹ • scaledAtomRows design atomIndex

variable {design : WeightedDesign 6 3}

/-- The inner product of a shifted atom is the inner product of the frame row, scaled. -/
theorem dotProduct_shiftedAtom (atomIndex : Fin 6) (probe : Fin 3 → ℝ) :
    shiftedAtom design atomIndex ⬝ᵥ probe
      = (Real.sqrt ((chartPointOfDesign design).weight atomIndex
          + chartObjective (chartPointOfDesign design)))⁻¹
        * (scaledAtomRows design atomIndex ⬝ᵥ probe) := by
  rw [shiftedAtom, smul_dotProduct, smul_eq_mul]

/-- **The level weight rescales the shifted atom to the frame row.** -/
theorem smul_atomMatrix_shiftedAtom {atomIndex : Fin 6}
    (hpos : 0 < (chartPointOfDesign design).weight atomIndex
      + chartObjective (chartPointOfDesign design)) :
    ((chartPointOfDesign design).weight atomIndex
        + chartObjective (chartPointOfDesign design)) • atomMatrix (shiftedAtom design atomIndex)
      = atomMatrix (scaledAtomRows design atomIndex) := by
  rw [shiftedAtom, atomMatrix_smul, smul_smul, inv_pow, Real.sq_sqrt hpos.le,
    mul_inv_cancel₀ hpos.ne', one_smul]

/-- **THE LEVEL PARSEVAL.**  The shifted atoms resolve the identity with the level weights. -/
theorem sum_smul_atomMatrix_shiftedAtom
    (hpos : ∀ atomIndex : Fin 6, 0 < (chartPointOfDesign design).weight atomIndex
      + chartObjective (chartPointOfDesign design)) :
    ∑ atomIndex : Fin 6, ((chartPointOfDesign design).weight atomIndex
        + chartObjective (chartPointOfDesign design))
          • atomMatrix (shiftedAtom design atomIndex) = 1 := by
  rw [Finset.sum_congr rfl fun atomIndex _ => smul_atomMatrix_shiftedAtom (hpos atomIndex)]
  rw [← design.isParseval]
  refine Finset.sum_congr rfl fun atomIndex _ => ?_
  rw [scaledAtomRows_row, atomMatrix_smul, Real.sq_sqrt (design.weight_pos atomIndex).le]

/-! ## 2. The assembly in the range frame -/

variable {family : Finset (Finset (Fin 6))} {multiplier : Finset (Fin 6) → ℝ}
  {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}

/-- The frame row pairs with a range tight vector through the chart image. -/
theorem dotProduct_scaledAtomRows_rangeTight (triple : Finset (Fin 6)) (atomIndex : Fin 6) :
    scaledAtomRows design atomIndex ⬝ᵥ ((scaledAtomRows design)ᵀ *ᵥ tightDir triple)
      = ((chartPointOfDesign design).chart *ᵥ tightDir triple) atomIndex :=
  (chart_mulVec_eq_row_dotProduct design (tightDir triple) atomIndex).symm

/-- **THE LEVEL CONIC, INVERSE FREE.**  The assembly reads `w_c / 6` at the frame row of every
atom.  This is the diagonal law of the stationary datum, transported to the range frame. -/
theorem dotProduct_scaledAtomRows_dyadAssembly
    (htight : ∀ triple ∈ family,
      IsChartTightDirection (chartPointOfDesign design).chart (chartPointOfDesign design).weight
        (chartObjective (chartPointOfDesign design)) triple (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ family, multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hcommute : (chartPointOfDesign design).chart
        * chartAssemblyMatrix family multiplier tightDir
      = chartAssemblyMatrix family multiplier tightDir * (chartPointOfDesign design).chart)
    (atomIndex : Fin 6) :
    scaledAtomRows design atomIndex
        ⬝ᵥ (dyadAssembly family multiplier (fun triple => (scaledAtomRows design)ᵀ
          *ᵥ tightDir triple) *ᵥ scaledAtomRows design atomIndex)
      = ((chartPointOfDesign design).weight atomIndex
          + chartObjective (chartPointOfDesign design)) * (6 : ℝ)⁻¹ := by
  rw [dotProduct_dyadAssembly_mulVec]
  rw [Finset.sum_congr rfl fun triple _ => by
    rw [dotProduct_comm, dotProduct_scaledAtomRows_rangeTight triple atomIndex]]
  exact sum_mul_chart_mulVec_sq_eq (chartPointOfDesign design) htight hassembly hcommute atomIndex

/-- **THE SPHERE.**  Every shifted atom has assembly reading `1/6`: the six shifted atoms of a
stationary datum sit on ONE sphere of the assembly metric. -/
theorem dotProduct_shiftedAtom_dyadAssembly
    (htight : ∀ triple ∈ family,
      IsChartTightDirection (chartPointOfDesign design).chart (chartPointOfDesign design).weight
        (chartObjective (chartPointOfDesign design)) triple (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ family, multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hcommute : (chartPointOfDesign design).chart
        * chartAssemblyMatrix family multiplier tightDir
      = chartAssemblyMatrix family multiplier tightDir * (chartPointOfDesign design).chart)
    {atomIndex : Fin 6}
    (hpos : 0 < (chartPointOfDesign design).weight atomIndex
      + chartObjective (chartPointOfDesign design)) :
    shiftedAtom design atomIndex
        ⬝ᵥ (dyadAssembly family multiplier (fun triple => (scaledAtomRows design)ᵀ
          *ᵥ tightDir triple) *ᵥ shiftedAtom design atomIndex) = (6 : ℝ)⁻¹ := by
  have hcancel := inv_sqrt_mul_inv_sqrt hpos
  rw [shiftedAtom, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    smul_eq_mul, ← mul_assoc,
    dotProduct_scaledAtomRows_dyadAssembly htight hassembly hcommute atomIndex, hcancel,
    ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]

/-! ## 3. The trace law and the range fraction -/

/-- The trace of a dyad assembly is the multiplier sum of the squared lengths. -/
theorem trace_dyadAssembly (vec : Finset (Fin 6) → (Fin 3 → ℝ)) :
    Matrix.trace (dyadAssembly family multiplier vec)
      = ∑ triple ∈ family, multiplier triple * (vec triple ⬝ᵥ vec triple) := by
  rw [dyadAssembly, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun triple _ => ?_
  rw [Matrix.trace_smul, smul_eq_mul]
  have hone := trace_mul_atomMatrix (1 : Matrix (Fin 3) (Fin 3) ℝ) (vec triple)
  rw [Matrix.one_mul, Matrix.one_mulVec] at hone
  rw [show Matrix.vecMulVec (vec triple) (vec triple) = atomMatrix (vec triple) from rfl, hone]

/-- **THE TRACE LAW.**  Six times the trace of the assembly is the level weight total. -/
theorem six_mul_trace_dyadAssembly_eq_sum_levelWeight
    (htight : ∀ triple ∈ family,
      IsChartTightDirection (chartPointOfDesign design).chart (chartPointOfDesign design).weight
        (chartObjective (chartPointOfDesign design)) triple (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ family, multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hcommute : (chartPointOfDesign design).chart
        * chartAssemblyMatrix family multiplier tightDir
      = chartAssemblyMatrix family multiplier tightDir * (chartPointOfDesign design).chart)
    (hpos : ∀ atomIndex : Fin 6, 0 < (chartPointOfDesign design).weight atomIndex
      + chartObjective (chartPointOfDesign design)) :
    6 * Matrix.trace (dyadAssembly family multiplier (fun triple => (scaledAtomRows design)ᵀ
        *ᵥ tightDir triple))
      = ∑ atomIndex : Fin 6, ((chartPointOfDesign design).weight atomIndex
          + chartObjective (chartPointOfDesign design)) := by
  set assembly := dyadAssembly family multiplier (fun triple => (scaledAtomRows design)ᵀ
    *ᵥ tightDir triple) with hassemblyDef
  have hpair : Matrix.trace assembly
      = ∑ atomIndex : Fin 6, ((chartPointOfDesign design).weight atomIndex
          + chartObjective (chartPointOfDesign design)) * (6 : ℝ)⁻¹ := by
    calc Matrix.trace assembly
        = Matrix.trace (assembly * ∑ atomIndex : Fin 6,
            ((chartPointOfDesign design).weight atomIndex
              + chartObjective (chartPointOfDesign design))
                • atomMatrix (shiftedAtom design atomIndex)) := by
          rw [sum_smul_atomMatrix_shiftedAtom hpos, Matrix.mul_one]
      _ = ∑ atomIndex : Fin 6, ((chartPointOfDesign design).weight atomIndex
            + chartObjective (chartPointOfDesign design))
              * (shiftedAtom design atomIndex
                ⬝ᵥ (assembly *ᵥ shiftedAtom design atomIndex)) := by
          rw [Matrix.mul_sum, Matrix.trace_sum]
          refine Finset.sum_congr rfl fun atomIndex _ => ?_
          rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_mul_atomMatrix]
      _ = ∑ atomIndex : Fin 6, ((chartPointOfDesign design).weight atomIndex
            + chartObjective (chartPointOfDesign design)) * (6 : ℝ)⁻¹ :=
          Finset.sum_congr rfl fun atomIndex _ => by
            rw [dotProduct_shiftedAtom_dyadAssembly htight hassembly hcommute (hpos atomIndex)]
  rw [hpair, ← Finset.sum_mul]
  ring

/-- **THE RANGE-FRACTION LAW.**  The level weight total is six times the multiplier average of
the range fraction `s_T = |a_T|² = y_Tᵀ P y_T` of the tight directions. -/
theorem sum_levelWeight_eq_six_mul_sum_multiplier_normSq
    (htight : ∀ triple ∈ family,
      IsChartTightDirection (chartPointOfDesign design).chart (chartPointOfDesign design).weight
        (chartObjective (chartPointOfDesign design)) triple (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ family, multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hcommute : (chartPointOfDesign design).chart
        * chartAssemblyMatrix family multiplier tightDir
      = chartAssemblyMatrix family multiplier tightDir * (chartPointOfDesign design).chart)
    (hpos : ∀ atomIndex : Fin 6, 0 < (chartPointOfDesign design).weight atomIndex
      + chartObjective (chartPointOfDesign design)) :
    ∑ atomIndex : Fin 6, ((chartPointOfDesign design).weight atomIndex
        + chartObjective (chartPointOfDesign design))
      = 6 * ∑ triple ∈ family, multiplier triple
        * (((scaledAtomRows design)ᵀ *ᵥ tightDir triple)
          ⬝ᵥ ((scaledAtomRows design)ᵀ *ᵥ tightDir triple)) := by
  rw [← trace_dyadAssembly (family := family) (multiplier := multiplier)
    (fun triple => (scaledAtomRows design)ᵀ *ᵥ tightDir triple)]
  exact (six_mul_trace_dyadAssembly_eq_sum_levelWeight htight hassembly hcommute hpos).symm

/-! ## 4. The shifted block of an active triple -/

/-- The shifted block `Σ_{c ∈ T} ã_c ã_cᵀ` of a triple. -/
noncomputable def shiftedBlockSum (design : WeightedDesign 6 3) (triple : Finset (Fin 6)) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  ∑ atomIndex ∈ triple, atomMatrix (shiftedAtom design atomIndex)

/-- The transpose of the scaled frame reads a vector as the combination of the frame rows. -/
theorem transpose_scaledAtomRows_mulVec (vec : Fin 6 → ℝ) :
    (scaledAtomRows design)ᵀ *ᵥ vec
      = ∑ atomIndex : Fin 6, vec atomIndex • scaledAtomRows design atomIndex := by
  funext coord
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun atomIndex _ => by ring

/-- **THE KERNEL IDENTITY.**  The shifted block of an active triple fixes the tight vector of
that triple: `(Σ_{c ∈ T} ã_c ã_cᵀ) a_T = a_T`.  Tightness gives `(P y_T)_c = w_c y_{T,c}` on
the block, and the support of the tight direction gives the sum over all six atoms. -/
theorem shiftedBlockSum_mulVec_rangeTight
    (htight : ∀ triple ∈ family,
      IsChartTightDirection (chartPointOfDesign design).chart (chartPointOfDesign design).weight
        (chartObjective (chartPointOfDesign design)) triple (tightDir triple))
    (hpos : ∀ atomIndex : Fin 6, 0 < (chartPointOfDesign design).weight atomIndex
      + chartObjective (chartPointOfDesign design))
    {triple : Finset (Fin 6)} (hmem : triple ∈ family) :
    shiftedBlockSum design triple *ᵥ ((scaledAtomRows design)ᵀ *ᵥ tightDir triple)
      = (scaledAtomRows design)ᵀ *ᵥ tightDir triple := by
  classical
  set target : Fin 3 → ℝ := (scaledAtomRows design)ᵀ *ᵥ tightDir triple with htarget
  have hstep : ∀ atomIndex ∈ triple,
      atomMatrix (shiftedAtom design atomIndex) *ᵥ target
        = tightDir triple atomIndex • scaledAtomRows design atomIndex := by
    intro atomIndex hin
    have hposc := hpos atomIndex
    have hcancel := inv_sqrt_mul_inv_sqrt hposc
    have hrow : scaledAtomRows design atomIndex ⬝ᵥ target
        = ((chartPointOfDesign design).weight atomIndex
            + chartObjective (chartPointOfDesign design)) * tightDir triple atomIndex := by
      rw [htarget, dotProduct_scaledAtomRows_rangeTight triple atomIndex]
      exact chart_mulVec_tightDir_apply_of_mem (chartPointOfDesign design) htight hmem hin
    have hscalar : (Real.sqrt ((chartPointOfDesign design).weight atomIndex
          + chartObjective (chartPointOfDesign design)))⁻¹
        * (((chartPointOfDesign design).weight atomIndex
          + chartObjective (chartPointOfDesign design)) * tightDir triple atomIndex)
        * (Real.sqrt ((chartPointOfDesign design).weight atomIndex
          + chartObjective (chartPointOfDesign design)))⁻¹
        = tightDir triple atomIndex := by
      rw [mul_right_comm, hcancel, ← mul_assoc, inv_mul_cancel₀ hposc.ne', one_mul]
    rw [atomMatrix, vecMulVec_self_mulVec, shiftedAtom, smul_dotProduct, smul_eq_mul, hrow,
      smul_smul, hscalar]
  calc shiftedBlockSum design triple *ᵥ target
      = ∑ atomIndex ∈ triple, tightDir triple atomIndex • scaledAtomRows design atomIndex := by
        rw [shiftedBlockSum, Matrix.sum_mulVec]
        exact Finset.sum_congr rfl hstep
    _ = ∑ atomIndex : Fin 6, tightDir triple atomIndex • scaledAtomRows design atomIndex :=
        Finset.sum_subset (Finset.subset_univ triple) fun atomIndex _ hnot => by
          rw [(htight triple hmem).hasSupport atomIndex hnot, zero_smul]
    _ = target := (transpose_scaledAtomRows_mulVec (tightDir triple)).symm

/-! ## 5. The weight total is maximal -/

/-- **THE WEIGHT TOTAL IS MAXIMAL.**  Let every active triple dominate the shifted design at a
nonnegative weight vector `w'`, that is `Σ_{c ∈ T} ã_c ã_cᵀ ⪰ Σ_c w'_c ã_c ã_cᵀ`.  Then the
total of `w'` is at most the level weight total of the datum itself.

The proof consumes the domination once at each tight vector, weights the six readings by the
multipliers, and closes with the sphere reading and the trace law.  There is no inverse and no
square root of a matrix in it, and it holds at every count. -/
theorem sum_le_sum_levelWeight_of_shiftedDomination
    (htight : ∀ triple ∈ family,
      IsChartTightDirection (chartPointOfDesign design).chart (chartPointOfDesign design).weight
        (chartObjective (chartPointOfDesign design)) triple (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ family, multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hcommute : (chartPointOfDesign design).chart
        * chartAssemblyMatrix family multiplier tightDir
      = chartAssemblyMatrix family multiplier tightDir * (chartPointOfDesign design).chart)
    (hnonneg : ∀ triple ∈ family, 0 ≤ multiplier triple)
    (hpos : ∀ atomIndex : Fin 6, 0 < (chartPointOfDesign design).weight atomIndex
      + chartObjective (chartPointOfDesign design))
    (probeWeight : Fin 6 → ℝ)
    (hdominates : ∀ triple ∈ family,
      (shiftedBlockSum design triple
        - ∑ atomIndex : Fin 6, probeWeight atomIndex
          • atomMatrix (shiftedAtom design atomIndex)).PosSemidef) :
    ∑ atomIndex : Fin 6, probeWeight atomIndex
      ≤ ∑ atomIndex : Fin 6, ((chartPointOfDesign design).weight atomIndex
          + chartObjective (chartPointOfDesign design)) := by
  classical
  set assembly := dyadAssembly family multiplier (fun triple => (scaledAtomRows design)ᵀ
    *ᵥ tightDir triple) with hassemblyDef
  -- one reading of the domination at the tight vector of each active triple
  have hblock : ∀ triple ∈ family,
      ∑ atomIndex : Fin 6, probeWeight atomIndex
          * (shiftedAtom design atomIndex ⬝ᵥ ((scaledAtomRows design)ᵀ *ᵥ tightDir triple)) ^ 2
        ≤ ((scaledAtomRows design)ᵀ *ᵥ tightDir triple)
          ⬝ᵥ ((scaledAtomRows design)ᵀ *ᵥ tightDir triple) := by
    intro triple hmem
    have hquad := quadForm_nonneg_of_posSemidef (hdominates triple hmem)
      ((scaledAtomRows design)ᵀ *ᵥ tightDir triple)
    rw [Matrix.sub_mulVec, dotProduct_sub,
      shiftedBlockSum_mulVec_rangeTight htight hpos hmem] at hquad
    have hprobe : ((scaledAtomRows design)ᵀ *ᵥ tightDir triple)
        ⬝ᵥ ((∑ atomIndex : Fin 6, probeWeight atomIndex
          • atomMatrix (shiftedAtom design atomIndex))
            *ᵥ ((scaledAtomRows design)ᵀ *ᵥ tightDir triple))
        = ∑ atomIndex : Fin 6, probeWeight atomIndex
          * (shiftedAtom design atomIndex
            ⬝ᵥ ((scaledAtomRows design)ᵀ *ᵥ tightDir triple)) ^ 2 := by
      rw [Matrix.sum_mulVec, dotProduct_sum]
      refine Finset.sum_congr rfl fun atomIndex _ => ?_
      rw [Matrix.smul_mulVec, atomMatrix, vecMulVec_self_mulVec, dotProduct_smul,
        dotProduct_smul, smul_eq_mul, smul_eq_mul, dotProduct_comm]
      ring
    rw [hprobe] at hquad
    linarith
  -- the multiplier average of the six readings
  have haverage : ∑ triple ∈ family, multiplier triple
        * ∑ atomIndex : Fin 6, probeWeight atomIndex
          * (shiftedAtom design atomIndex ⬝ᵥ ((scaledAtomRows design)ᵀ *ᵥ tightDir triple)) ^ 2
      ≤ ∑ triple ∈ family, multiplier triple
        * (((scaledAtomRows design)ᵀ *ᵥ tightDir triple)
          ⬝ᵥ ((scaledAtomRows design)ᵀ *ᵥ tightDir triple)) :=
    Finset.sum_le_sum fun triple hmem =>
      mul_le_mul_of_nonneg_left (hblock triple hmem) (hnonneg triple hmem)
  -- the left side is the sphere reading, the right side is the trace law
  have hleft : ∑ triple ∈ family, multiplier triple
        * ∑ atomIndex : Fin 6, probeWeight atomIndex
          * (shiftedAtom design atomIndex ⬝ᵥ ((scaledAtomRows design)ᵀ *ᵥ tightDir triple)) ^ 2
      = (∑ atomIndex : Fin 6, probeWeight atomIndex) * (6 : ℝ)⁻¹ := by
    rw [Finset.sum_congr rfl fun triple _ => Finset.mul_sum _ _ _, Finset.sum_comm,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun atomIndex _ => ?_
    have hsphere := dotProduct_shiftedAtom_dyadAssembly htight hassembly hcommute
      (hpos atomIndex)
    rw [← hassemblyDef, dotProduct_dyadAssembly_mulVec] at hsphere
    calc ∑ triple ∈ family, multiplier triple * (probeWeight atomIndex
          * (shiftedAtom design atomIndex ⬝ᵥ ((scaledAtomRows design)ᵀ *ᵥ tightDir triple)) ^ 2)
        = probeWeight atomIndex * ∑ triple ∈ family, multiplier triple
            * (((scaledAtomRows design)ᵀ *ᵥ tightDir triple)
              ⬝ᵥ shiftedAtom design atomIndex) ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun triple _ => by rw [dotProduct_comm]; ring
      _ = probeWeight atomIndex * (6 : ℝ)⁻¹ := by rw [hsphere]
  have hright : ∑ triple ∈ family, multiplier triple
        * (((scaledAtomRows design)ᵀ *ᵥ tightDir triple)
          ⬝ᵥ ((scaledAtomRows design)ᵀ *ᵥ tightDir triple))
      = (∑ atomIndex : Fin 6, ((chartPointOfDesign design).weight atomIndex
          + chartObjective (chartPointOfDesign design))) * (6 : ℝ)⁻¹ := by
    rw [sum_levelWeight_eq_six_mul_sum_multiplier_normSq htight hassembly hcommute hpos]
    ring
  rw [hleft, hright] at haverage
  linarith

/-- **THE DUAL BOUND.**  A family of positive semidefinite forms whose readings at every atom
sum to at least one bounds the level weight total by the total of their traces.  This is the
shape of a certificate for a ceiling on the level: the Parseval frame of the shifted atoms
turns the readings into traces. -/
theorem sum_levelWeight_le_sum_trace_of_dualFamily
    (hpos : ∀ atomIndex : Fin 6, 0 < (chartPointOfDesign design).weight atomIndex
      + chartObjective (chartPointOfDesign design))
    (dual : Finset (Fin 6) → Matrix (Fin 3) (Fin 3) ℝ)
    (hcover : ∀ atomIndex : Fin 6, 1 ≤ ∑ triple ∈ family,
      shiftedAtom design atomIndex ⬝ᵥ (dual triple *ᵥ shiftedAtom design atomIndex)) :
    ∑ atomIndex : Fin 6, ((chartPointOfDesign design).weight atomIndex
        + chartObjective (chartPointOfDesign design))
      ≤ ∑ triple ∈ family, Matrix.trace (dual triple) := by
  have hstep : ∑ atomIndex : Fin 6, ((chartPointOfDesign design).weight atomIndex
        + chartObjective (chartPointOfDesign design))
      ≤ ∑ atomIndex : Fin 6, ((chartPointOfDesign design).weight atomIndex
          + chartObjective (chartPointOfDesign design))
        * ∑ triple ∈ family,
          shiftedAtom design atomIndex ⬝ᵥ (dual triple *ᵥ shiftedAtom design atomIndex) := by
    refine Finset.sum_le_sum fun atomIndex _ => ?_
    calc (chartPointOfDesign design).weight atomIndex
          + chartObjective (chartPointOfDesign design)
        = ((chartPointOfDesign design).weight atomIndex
            + chartObjective (chartPointOfDesign design)) * 1 := (mul_one _).symm
      _ ≤ ((chartPointOfDesign design).weight atomIndex
            + chartObjective (chartPointOfDesign design))
          * ∑ triple ∈ family,
            shiftedAtom design atomIndex ⬝ᵥ (dual triple *ᵥ shiftedAtom design atomIndex) :=
          mul_le_mul_of_nonneg_left (hcover atomIndex) (hpos atomIndex).le
  have hswap : ∑ atomIndex : Fin 6, ((chartPointOfDesign design).weight atomIndex
        + chartObjective (chartPointOfDesign design))
      * ∑ triple ∈ family,
        shiftedAtom design atomIndex ⬝ᵥ (dual triple *ᵥ shiftedAtom design atomIndex)
      = ∑ triple ∈ family, Matrix.trace (dual triple) := by
    rw [Finset.sum_congr rfl fun atomIndex _ => Finset.mul_sum _ _ _, Finset.sum_comm]
    refine Finset.sum_congr rfl fun triple _ => ?_
    calc ∑ atomIndex : Fin 6, ((chartPointOfDesign design).weight atomIndex
          + chartObjective (chartPointOfDesign design))
            * (shiftedAtom design atomIndex ⬝ᵥ (dual triple *ᵥ shiftedAtom design atomIndex))
        = Matrix.trace (dual triple * ∑ atomIndex : Fin 6,
            ((chartPointOfDesign design).weight atomIndex
              + chartObjective (chartPointOfDesign design))
                • atomMatrix (shiftedAtom design atomIndex)) := by
          rw [Matrix.mul_sum, Matrix.trace_sum]
          exact (Finset.sum_congr rfl fun atomIndex _ => by
            rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_mul_atomMatrix]).symm
      _ = Matrix.trace (dual triple) := by
          rw [sum_smul_atomMatrix_shiftedAtom hpos, Matrix.mul_one]
  linarith [hstep, hswap.le, hswap.ge]

/-! ## 6. The row law in the range frame -/

/-- **THE ROW LAW.**  At every atom the tight vectors of the blocks THROUGH that atom rebuild
the level weight times the assembly image of the frame row.  The atom is an eigenvector of its
own partial assembly, in the pencil of the full one. -/
theorem sum_ite_smul_rangeTight_eq_smul_dyadAssembly_mulVec
    (htight : ∀ triple ∈ family,
      IsChartTightDirection (chartPointOfDesign design).chart (chartPointOfDesign design).weight
        (chartObjective (chartPointOfDesign design)) triple (tightDir triple))
    (hcommute : (chartPointOfDesign design).chart
        * chartAssemblyMatrix family multiplier tightDir
      = chartAssemblyMatrix family multiplier tightDir * (chartPointOfDesign design).chart)
    (atomIndex : Fin 6) :
    ∑ triple ∈ family, (if atomIndex ∈ triple then
          multiplier triple * (((scaledAtomRows design)ᵀ *ᵥ tightDir triple)
            ⬝ᵥ scaledAtomRows design atomIndex) else 0)
        • ((scaledAtomRows design)ᵀ *ᵥ tightDir triple)
      = ((chartPointOfDesign design).weight atomIndex
          + chartObjective (chartPointOfDesign design))
        • (dyadAssembly family multiplier
            (fun triple => (scaledAtomRows design)ᵀ *ᵥ tightDir triple)
          *ᵥ scaledAtomRows design atomIndex) := by
  classical
  funext coord
  have hrow : ∀ triple : Finset (Fin 6),
      ((scaledAtomRows design)ᵀ *ᵥ tightDir triple) ⬝ᵥ scaledAtomRows design atomIndex
        = ((chartPointOfDesign design).chart *ᵥ tightDir triple) atomIndex := fun triple => by
    rw [dotProduct_comm, dotProduct_scaledAtomRows_rangeTight]
  have hlaw := sum_ite_mem_mul_frame_eq_weight_mul_sum design htight hcommute atomIndex coord
  calc (∑ triple ∈ family, (if atomIndex ∈ triple then
          multiplier triple * (((scaledAtomRows design)ᵀ *ᵥ tightDir triple)
            ⬝ᵥ scaledAtomRows design atomIndex) else 0)
        • ((scaledAtomRows design)ᵀ *ᵥ tightDir triple)) coord
      = ∑ triple ∈ family, multiplier triple
          * (if atomIndex ∈ triple then
              ((chartPointOfDesign design).chart *ᵥ tightDir triple) atomIndex
                * ((scaledAtomRows design)ᵀ *ᵥ tightDir triple) coord
            else 0) := by
        rw [Finset.sum_apply]
        refine Finset.sum_congr rfl fun triple _ => ?_
        by_cases hin : atomIndex ∈ triple
        · simp only [hin, ↓reduceIte, Pi.smul_apply, smul_eq_mul, hrow triple]
          ring
        · simp only [hin, ↓reduceIte, Pi.smul_apply, smul_eq_mul, zero_mul, mul_zero]
    _ = ((chartPointOfDesign design).weight atomIndex
          + chartObjective (chartPointOfDesign design))
        * ∑ triple ∈ family, multiplier triple
          * (((chartPointOfDesign design).chart *ᵥ tightDir triple) atomIndex
            * ((scaledAtomRows design)ᵀ *ᵥ tightDir triple) coord) := hlaw
    _ = (((chartPointOfDesign design).weight atomIndex
          + chartObjective (chartPointOfDesign design))
        • (dyadAssembly family multiplier
            (fun triple => (scaledAtomRows design)ᵀ *ᵥ tightDir triple)
          *ᵥ scaledAtomRows design atomIndex)) coord := by
        have hexp : (dyadAssembly family multiplier
              (fun triple => (scaledAtomRows design)ᵀ *ᵥ tightDir triple)
            *ᵥ scaledAtomRows design atomIndex) coord
            = ∑ triple ∈ family, multiplier triple
              * (((chartPointOfDesign design).chart *ᵥ tightDir triple) atomIndex
                * ((scaledAtomRows design)ᵀ *ᵥ tightDir triple) coord) := by
          rw [dyadAssembly_mulVec, Finset.sum_apply]
          refine Finset.sum_congr rfl fun triple _ => ?_
          rw [Pi.smul_apply, smul_eq_mul, hrow triple]
          ring
        rw [Pi.smul_apply, smul_eq_mul, hexp]

/-- **THE ROW LAW AT THE SHIFTED ATOM.**  The same law, read at the shifted atom. -/
theorem sum_ite_smul_rangeTight_eq_smul_dyadAssembly_mulVec_shiftedAtom
    (htight : ∀ triple ∈ family,
      IsChartTightDirection (chartPointOfDesign design).chart (chartPointOfDesign design).weight
        (chartObjective (chartPointOfDesign design)) triple (tightDir triple))
    (hcommute : (chartPointOfDesign design).chart
        * chartAssemblyMatrix family multiplier tightDir
      = chartAssemblyMatrix family multiplier tightDir * (chartPointOfDesign design).chart)
    (atomIndex : Fin 6) :
    ∑ triple ∈ family, (if atomIndex ∈ triple then
          multiplier triple * (((scaledAtomRows design)ᵀ *ᵥ tightDir triple)
            ⬝ᵥ shiftedAtom design atomIndex) else 0)
        • ((scaledAtomRows design)ᵀ *ᵥ tightDir triple)
      = ((chartPointOfDesign design).weight atomIndex
          + chartObjective (chartPointOfDesign design))
        • (dyadAssembly family multiplier
            (fun triple => (scaledAtomRows design)ᵀ *ᵥ tightDir triple)
          *ᵥ shiftedAtom design atomIndex) := by
  classical
  set scale := (Real.sqrt ((chartPointOfDesign design).weight atomIndex
    + chartObjective (chartPointOfDesign design)))⁻¹ with hscale
  have hleft : ∀ triple : Finset (Fin 6),
      (if atomIndex ∈ triple then
          multiplier triple * (((scaledAtomRows design)ᵀ *ᵥ tightDir triple)
            ⬝ᵥ shiftedAtom design atomIndex) else 0)
        = scale * (if atomIndex ∈ triple then
          multiplier triple * (((scaledAtomRows design)ᵀ *ᵥ tightDir triple)
            ⬝ᵥ scaledAtomRows design atomIndex) else 0) := by
    intro triple
    by_cases hin : atomIndex ∈ triple
    · simp only [hin, ↓reduceIte, shiftedAtom, dotProduct_smul, smul_eq_mul, ← hscale]
      ring
    · simp only [hin, ↓reduceIte, mul_zero]
  calc ∑ triple ∈ family, (if atomIndex ∈ triple then
          multiplier triple * (((scaledAtomRows design)ᵀ *ᵥ tightDir triple)
            ⬝ᵥ shiftedAtom design atomIndex) else 0)
        • ((scaledAtomRows design)ᵀ *ᵥ tightDir triple)
      = scale • ∑ triple ∈ family, (if atomIndex ∈ triple then
            multiplier triple * (((scaledAtomRows design)ᵀ *ᵥ tightDir triple)
              ⬝ᵥ scaledAtomRows design atomIndex) else 0)
          • ((scaledAtomRows design)ᵀ *ᵥ tightDir triple) := by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun triple _ => by rw [hleft triple, ← smul_smul]
    _ = scale • (((chartPointOfDesign design).weight atomIndex
            + chartObjective (chartPointOfDesign design))
          • (dyadAssembly family multiplier
              (fun triple => (scaledAtomRows design)ᵀ *ᵥ tightDir triple)
            *ᵥ scaledAtomRows design atomIndex)) := by
        rw [sum_ite_smul_rangeTight_eq_smul_dyadAssembly_mulVec htight hcommute atomIndex]
    _ = ((chartPointOfDesign design).weight atomIndex
          + chartObjective (chartPointOfDesign design))
        • (dyadAssembly family multiplier
            (fun triple => (scaledAtomRows design)ᵀ *ᵥ tightDir triple)
          *ᵥ shiftedAtom design atomIndex) := by
        rw [shiftedAtom, ← hscale, Matrix.mulVec_smul, smul_comm]

/-! ## 7. The whitened configuration at a count-six crux -/

/-- **THE ASSEMBLY OF A COUNT-SIX CRUX IS POSITIVE DEFINITE.**  The tight vectors of the blocks
with a positive multiplier span the range (`Gtz.positiveSpanSixThree`), so no probe kills every
dyad of the assembly. -/
theorem SixThreeCrux.posDef_dyadAssembly (crux : SixThreeCrux)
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
    (dyadAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
      (fun triple => (scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple)).PosDef := by
  classical
  have hpsd := dyadAssembly_posSemidef
    (family := chartArgmaxFamily (chartPointOfDesign crux.design)) (mult := multiplier)
    (vec := fun triple => (scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple) hnonneg
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hpsd.1, fun probe hne => ?_⟩
  rw [star_trivial]
  rcases lt_or_eq_of_le (quadForm_nonneg_of_posSemidef hpsd probe) with hlt | heq
  · exact hlt
  · exfalso
    have hquad : ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design), multiplier triple
        * (((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple) ⬝ᵥ probe) ^ 2 = 0 := by
      rw [← dotProduct_dyadAssembly_mulVec probe, ← heq]
    have hterms := (Finset.sum_eq_zero_iff_of_nonneg fun triple hmem =>
      mul_nonneg (hnonneg triple hmem) (sq_nonneg _)).mp hquad
    refine hne (positiveSpanSixThree crux tightDir multiplier htight hassembly hannihilator
      hnonneg hmulSum hweightSum hcommute hsix probe fun triple hmem hmul => ?_)
    rcases mul_eq_zero.mp (hterms triple hmem) with hzero | hzero
    · exact absurd hzero hmul.ne'
    · rw [dotProduct_comm]
      exact pow_eq_zero_iff two_ne_zero |>.mp hzero

/-- **THE WHITENED CONFIGURATION.**  A count-six crux carries six UNIT vectors, a frame operator
whose trace is the level weight total, a MULTIPLIER-TIGHT frame of tight vectors, the kernel of
every active block, and the row law.  The congruence is a root of six times the assembly, which
is positive definite at a count-six crux. -/
theorem SixThreeCrux.exists_whitenedConfiguration (crux : SixThreeCrux)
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
    ∃ (unitAtom : Fin 6 → (Fin 3 → ℝ)) (tightVec : Finset (Fin 6) → (Fin 3 → ℝ))
      (frame : Matrix (Fin 3) (Fin 3) ℝ),
      (∀ atomIndex : Fin 6, unitAtom atomIndex ⬝ᵥ unitAtom atomIndex = 1)
      ∧ (∑ atomIndex : Fin 6, ((chartPointOfDesign crux.design).weight atomIndex
          + chartObjective (chartPointOfDesign crux.design))
            • atomMatrix (unitAtom atomIndex)) = frame
      ∧ frame.PosDef
      ∧ Matrix.trace frame = ∑ atomIndex : Fin 6,
          ((chartPointOfDesign crux.design).weight atomIndex
            + chartObjective (chartPointOfDesign crux.design))
      ∧ (∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
          multiplier triple • atomMatrix (tightVec triple)) = 1
      ∧ (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
          ((∑ atomIndex ∈ triple, atomMatrix (unitAtom atomIndex)) - frame)
            *ᵥ tightVec triple = 0)
      ∧ (∀ atomIndex : Fin 6,
          ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
            (if atomIndex ∈ triple then
                multiplier triple * (tightVec triple ⬝ᵥ unitAtom atomIndex) else 0)
              • tightVec triple
            = ((chartPointOfDesign crux.design).weight atomIndex
              + chartObjective (chartPointOfDesign crux.design)) • unitAtom atomIndex) := by
  classical
  set family := chartArgmaxFamily (chartPointOfDesign crux.design) with hfamily
  have hfloor := crux.weight_add_value_pos_of_tightDir htight
  have hpd : (dyadAssembly family multiplier (fun triple => (scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple)).PosDef :=
    crux.posDef_dyadAssembly hsix htight hassembly hannihilator hnonneg hmulSum hweightSum
      hcommute
  obtain ⟨root, hunit, hroot⟩ :=
    exists_root_of_posDef (Matrix.PosDef.smul hpd (show (0 : ℝ) < 6 by norm_num))
  have hunitT : IsUnit (rootᵀ).det := by rwa [Matrix.det_transpose]
  have hsix6 : Real.sqrt 6 ^ 2 = (6 : ℝ) := Real.sq_sqrt (by norm_num)
  have hmul6 : Real.sqrt 6 * Real.sqrt 6 = (6 : ℝ) := Real.mul_self_sqrt (by norm_num)
  -- the three families of the configuration
  refine ⟨fun atomIndex => root *ᵥ shiftedAtom crux.design atomIndex,
    fun triple => Real.sqrt 6 • ((rootᵀ)⁻¹ *ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple)), root * rootᵀ, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · -- the atoms are unit vectors: the sphere reading of the assembly
    intro atomIndex
    have hswap := dotProduct_mulVec_transpose rootᵀ (shiftedAtom crux.design atomIndex)
      (root *ᵥ shiftedAtom crux.design atomIndex)
    rw [Matrix.transpose_transpose] at hswap
    rw [hswap, Matrix.mulVec_mulVec, hroot, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      dotProduct_shiftedAtom_dyadAssembly htight hassembly hcommute (hfloor atomIndex)]
    norm_num
  · -- the frame operator is the congruence of the level Parseval
    calc ∑ atomIndex : Fin 6, ((chartPointOfDesign crux.design).weight atomIndex
          + chartObjective (chartPointOfDesign crux.design))
            • atomMatrix (root *ᵥ shiftedAtom crux.design atomIndex)
        = root * (∑ atomIndex : Fin 6, ((chartPointOfDesign crux.design).weight atomIndex
            + chartObjective (chartPointOfDesign crux.design))
              • atomMatrix (shiftedAtom crux.design atomIndex)) * rootᵀ := by
          rw [Matrix.mul_sum, Matrix.sum_mul]
          exact Finset.sum_congr rfl fun atomIndex _ => by
            rw [atomMatrix_conj, Matrix.mul_smul, Matrix.smul_mul]
      _ = root * rootᵀ := by
          rw [sum_smul_atomMatrix_shiftedAtom hfloor, Matrix.mul_one]
  · exact posDef_normalizedFrame hunit
  · -- the trace of the frame operator is the level weight total
    rw [Matrix.trace_mul_comm, hroot, Matrix.trace_smul, smul_eq_mul]
    exact six_mul_trace_dyadAssembly_eq_sum_levelWeight htight hassembly hcommute hfloor
  · -- the tight vectors form a multiplier-tight frame
    calc ∑ triple ∈ family, multiplier triple
          • atomMatrix (Real.sqrt 6 • ((rootᵀ)⁻¹ *ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple)))
        = (rootᵀ)⁻¹ * ((6 : ℝ) • dyadAssembly family multiplier (fun triple => (scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple)) * ((rootᵀ)⁻¹)ᵀ := by
          rw [dyadAssembly, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum,
            Matrix.sum_mul, Finset.smul_sum]
          refine Finset.sum_congr rfl fun triple _ => ?_
          rw [atomMatrix_smul, hsix6, atomMatrix_conj, Matrix.mul_smul, Matrix.smul_mul,
            smul_comm]
          rfl
      _ = 1 := by
          rw [← hroot, Matrix.transpose_nonsing_inv, Matrix.transpose_transpose,
            ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hunitT, Matrix.one_mul,
            Matrix.mul_nonsing_inv _ hunit]
  · -- the tight vector of an active triple is in the kernel of its own whitened block
    intro triple hmem
    have hblock : (∑ atomIndex ∈ triple,
          atomMatrix (root *ᵥ shiftedAtom crux.design atomIndex)) - root * rootᵀ
        = root * (shiftedBlockSum crux.design triple - 1) * rootᵀ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, shiftedBlockSum, Matrix.mul_sum,
        Matrix.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun atomIndex _ => atomMatrix_conj root _
    rw [hblock, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hunitT, Matrix.mul_one, ← Matrix.mulVec_mulVec,
      Matrix.sub_mulVec, Matrix.one_mulVec,
      shiftedBlockSum_mulVec_rangeTight htight hfloor hmem, sub_self, Matrix.mulVec_zero,
      smul_zero]
  · -- the row law in the whitened frame
    intro atomIndex
    have hpair : ∀ triple : Finset (Fin 6),
        (Real.sqrt 6 • ((rootᵀ)⁻¹ *ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple)))
            ⬝ᵥ (root *ᵥ shiftedAtom crux.design atomIndex)
          = Real.sqrt 6 * (((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple) ⬝ᵥ shiftedAtom crux.design atomIndex) := by
      intro triple
      rw [smul_dotProduct, smul_eq_mul]
      congr 1
      rw [← Matrix.transpose_nonsing_inv,
        dotProduct_mulVec_transpose root⁻¹ (((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple))
          (root *ᵥ shiftedAtom crux.design atomIndex),
        Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
    calc ∑ triple ∈ family, (if atomIndex ∈ triple then
            multiplier triple * ((Real.sqrt 6 • ((rootᵀ)⁻¹ *ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple)))
              ⬝ᵥ (root *ᵥ shiftedAtom crux.design atomIndex)) else 0)
          • (Real.sqrt 6 • ((rootᵀ)⁻¹ *ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple)))
        = (6 : ℝ) • ((rootᵀ)⁻¹ *ᵥ (∑ triple ∈ family, (if atomIndex ∈ triple then
            multiplier triple * (((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple) ⬝ᵥ shiftedAtom crux.design atomIndex)
            else 0) • ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple))) := by
          rw [Matrix.mulVec_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun triple _ => ?_
          rw [hpair triple, Matrix.mulVec_smul, smul_smul, smul_smul]
          congr 1
          by_cases hin : atomIndex ∈ triple
          · simp only [hin, ↓reduceIte]
            linear_combination (multiplier triple
              * (((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple)
                ⬝ᵥ shiftedAtom crux.design atomIndex)) * hmul6
          · simp only [hin, ↓reduceIte, zero_mul, mul_zero]
      _ = ((chartPointOfDesign crux.design).weight atomIndex
            + chartObjective (chartPointOfDesign crux.design))
          • (root *ᵥ shiftedAtom crux.design atomIndex) := by
          rw [sum_ite_smul_rangeTight_eq_smul_dyadAssembly_mulVec_shiftedAtom htight hcommute
            atomIndex, Matrix.mulVec_smul, smul_comm]
          congr 1
          rw [← Matrix.mulVec_smul, ← Matrix.smul_mulVec, ← hroot, Matrix.mulVec_mulVec,
            ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hunitT, Matrix.one_mul]

/-! ## 8. The weight total at a crux, and the ceiling -/

/-- **THE WEIGHT TOTAL IS MAXIMAL AT A CRUX.**  The general statement, read at a crux with the
kernel's own tight selection. -/
theorem SixThreeCrux.sum_le_sum_levelWeight_of_shiftedDomination (crux : SixThreeCrux)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)} {multiplier : Finset (Fin 6) → ℝ}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hnonneg : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      0 ≤ multiplier triple)
    (hcommute : (chartPointOfDesign crux.design).chart
        * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir
      = chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir * (chartPointOfDesign crux.design).chart)
    (probeWeight : Fin 6 → ℝ)
    (hdominates : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      (shiftedBlockSum crux.design triple
        - ∑ atomIndex : Fin 6, probeWeight atomIndex
          • atomMatrix (shiftedAtom crux.design atomIndex)).PosSemidef) :
    ∑ atomIndex : Fin 6, probeWeight atomIndex
      ≤ ∑ atomIndex : Fin 6, ((chartPointOfDesign crux.design).weight atomIndex
          + chartObjective (chartPointOfDesign crux.design)) :=
  _root_.Gtz.sum_le_sum_levelWeight_of_shiftedDomination htight hassembly hcommute hnonneg
    (crux.weight_add_value_pos_of_tightDir htight) probeWeight hdominates

/-- **THE WHITENED LEVEL CEILING AT COUNT SIX.**  At every count-six crux, for the kernel's own
tight selection, the level weight total is at most `389/500`.

The corner law puts the level weight total of a crux STRICTLY ABOVE `389/500`, because
`Σ_c w_c = 1 + 6 v` and `v > -37/1000`.  So this Prop excludes count six.  The census measures
`Σ_c w_c ≤ 0.659` at every genuine count-six datum, a margin of `0.12`, and no proof of the
ceiling is known. -/
def WhitenedLevelCeilingSixThree : Prop :=
  ∀ crux : SixThreeCrux,
    ∀ (tightDir : Finset (Fin 6) → (Fin 6 → ℝ)) (multiplier : Finset (Fin 6) → ℝ),
      (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        IsChartTightDirection (chartPointOfDesign crux.design).chart
          (chartPointOfDesign crux.design).weight
          (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple)) →
      (∀ atomIndex : Fin 6,
        ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
          multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹) →
      (∀ direction : Fin 6 → ℝ, (∑ atomIndex : Fin 6, direction atomIndex = 0) →
        (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
          ∑ atomIndex : Fin 6, direction atomIndex * tightDir triple atomIndex ^ 2 = 0) →
        direction = 0) →
      (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design), 0 ≤ multiplier triple) →
      (∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design), multiplier triple = 1) →
      (∑ atomIndex : Fin 6, (chartPointOfDesign crux.design).weight atomIndex = 1) →
      ((chartPointOfDesign crux.design).chart
          * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
            tightDir
        = chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
            tightDir * (chartPointOfDesign crux.design).chart) →
      (chartArgmaxFamily (chartPointOfDesign crux.design)).card = 6 →
      ∑ atomIndex : Fin 6, ((chartPointOfDesign crux.design).weight atomIndex
        + chartObjective (chartPointOfDesign crux.design)) ≤ 389 / 500

/-- The level weight total of a chart point is `1 + 6 v`. -/
theorem sum_levelWeight_eq_one_add_six_mul
    (hweightSum : ∑ atomIndex : Fin 6, (chartPointOfDesign design).weight atomIndex = 1) :
    ∑ atomIndex : Fin 6, ((chartPointOfDesign design).weight atomIndex
        + chartObjective (chartPointOfDesign design))
      = 1 + 6 * chartObjective (chartPointOfDesign design) := by
  rw [Finset.sum_add_distrib, hweightSum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  ring

/-- **THE CEILING EXCLUDES COUNT SIX.**  The corner law gives `v > -37/1000` at a crux, so the
level weight total is above `389/500`, and the ceiling forbids it. -/
theorem isSixThreeActiveCountExcluded_six_of_whitenedLevelCeiling
    (hceiling : WhitenedLevelCeilingSixThree) : IsSixThreeActiveCountExcluded 6 := by
  intro crux hcount
  obtain ⟨tightDir, multiplier, htight, hassembly, hannihilator, hnonneg, hmulSum, hweightSum,
    hcommute⟩ := crux.exists_tightSelection_assembly_annihilator
  have hceil := hceiling crux tightDir multiplier htight hassembly hannihilator hnonneg hmulSum
    hweightSum hcommute hcount
  rw [sum_levelWeight_eq_one_add_six_mul hweightSum] at hceil
  have hcorner := crux.neg_thirty_seven_thousandths_lt_value
  linarith

end Gtz

