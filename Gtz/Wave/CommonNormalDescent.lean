/-
# The common-normal descent: the tight vectors of a count-six crux span

At a crux with six active triples, a nonzero normal `n` orthogonal to every tight vector
`a_T = Vᵀ y_T` gives a second-order descent. With `u = V n` in the range of the chart and
`ζ = (1 - P) y_{T0}` the kernel part of the tight direction of a block `T0` with a positive
multiplier, the skew `K = ζ uᵀ - u ζᵀ` has slope image `S y_T = 2 (ζ ⬝ y_T) u` at every active
block, so it is first-order flat everywhere, and its straight curvature at `y_T` is
`4 (ζ ⬝ y_T)² |n|²`. The Löwner test vector `z_T = -2 (ζ ⬝ y_T) f_T`, with `f_T` the extension
by zero of `(V_Tᵀ)⁻¹ n` and `V_T` the three rows of the frame on `T`, has `f_Tᵀ P f_T = |n|²`
and `f_T ⬝ u = |n|²`, so the straight second coefficient of the block is exactly

    c2_T = -4 (ζ ⬝ y_T)² Σ_c (t_c + v) f_{T,c}² ≤ 0,

strictly negative at `T0` because `ζ ⬝ y_{T0} = |ζ|² > 0`. The multiplier average is negative,
the correction is free at six active blocks, and the certificate contradicts the crux
(`Gtz.nonempty_secondOrderDescentCertificate_of_neg_average`,
`Gtz.exists_correction_of_card_eq_six`, `Gtz.SixThreeCrux.false_of_secondOrderDescentCertificate`).
This is the ambient form of the `E_B` pointwise law of `Gtz/Wave/SingleBlockPointwiseEB.lean`
with an explicit test vector and no pseudo-inverse.

Consequences. The tight vectors of the kernel's own tight selection span `ℝ³` at every
count-six crux. With `Gtz/Wave/ShareFlatCoplanar.lean`, a nonzero share-flat direction would
force them into a plane, so every share-flat direction vanishes: the share matrix of a
count-six crux is nonsingular, and the singular-`R` stratum of the count-six census carries
no crux.

Measured (`scratchpad/fakecrux/qcoord_normaldescent.jl`, 256 bits): at every active block of
every stationary datum, with a random normal orthogonal to that block's tight vector and a
random kernel vector, the flat functional vanishes, the slope and curvature identities hold,
the coefficient at the Löwner test vector equals `-4 (ζ ⬝ y)² Σ w f²`, and the optimal
coefficient from the pseudo-inverse lies below it.
-/
import Gtz.Wave.ShareFlatCoplanar
import Gtz.Wave.CrossSumRowLaw

namespace Gtz

open Matrix

/-! ## The skew of a kernel vector and a range vector -/

/-- `K = ζ uᵀ - u ζᵀ`. -/
def normalSkew (zeta u : Fin 6 → ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.vecMulVec zeta u - Matrix.vecMulVec u zeta

theorem normalSkew_transpose (zeta u : Fin 6 → ℝ) :
    (normalSkew zeta u)ᵀ = -normalSkew zeta u := by
  rw [normalSkew, Matrix.transpose_sub, Matrix.transpose_vecMulVec, Matrix.transpose_vecMulVec,
    neg_sub]

theorem normalSkew_mulVec (zeta u x : Fin 6 → ℝ) :
    normalSkew zeta u *ᵥ x = (u ⬝ᵥ x) • zeta - (zeta ⬝ᵥ x) • u := by
  rw [normalSkew, Matrix.sub_mulVec, vecMulVec_mulVec_eq, vecMulVec_mulVec_eq]

/-! ## The extension by zero of a vector on a triple -/

/-- The extension by zero of a vector on the three atoms of a triple. -/
noncomputable def extendVec {triple : Finset (Fin 6)} (hcard : triple.card = 3)
    (g : Fin 3 → ℝ) : Fin 6 → ℝ :=
  Function.extend (tripleEmbed hcard) g 0

theorem extendVec_apply_embed {triple : Finset (Fin 6)} (hcard : triple.card = 3)
    (g : Fin 3 → ℝ) (i : Fin 3) : extendVec hcard g (tripleEmbed hcard i) = g i :=
  (tripleEmbed_injective hcard).extend_apply g 0 i

theorem extendVec_apply_of_notMem {triple : Finset (Fin 6)} (hcard : triple.card = 3)
    (g : Fin 3 → ℝ) {atomIndex : Fin 6} (hnot : atomIndex ∉ triple) :
    extendVec hcard g atomIndex = 0 := by
  rw [extendVec, Function.extend_apply' g (0 : Fin 6 → ℝ) atomIndex ?_]
  · rfl
  · rintro ⟨i, hi⟩
    exact hnot (hi ▸ tripleEmbed_mem hcard i)

theorem restrictVec_extendVec {triple : Finset (Fin 6)} (hcard : triple.card = 3)
    (g : Fin 3 → ℝ) : restrictVec hcard (extendVec hcard g) = g := by
  funext i
  exact extendVec_apply_embed hcard g i

theorem extendVec_ne_zero {triple : Finset (Fin 6)} (hcard : triple.card = 3)
    {g : Fin 3 → ℝ} (hg : g ≠ 0) : extendVec hcard g ≠ 0 := by
  intro hzero
  apply hg
  rw [← restrictVec_extendVec hcard g, hzero]
  funext i
  rfl

/-! ## The kill -/

/-- **A COMMON NORMAL OF THE TIGHT VECTORS KILLS A CRUX WITH SIX ACTIVE TRIPLES.**  The skew
`ζ uᵀ - u ζᵀ` with `u = V n` and `ζ` the kernel part of a tight direction with positive
multiplier is flat at every active block, and its straight coefficients at the Löwner test
vectors are `-4 (ζ ⬝ y_T)² Σ_c (t_c + v) f_{T,c}²`, with a negative average. -/
theorem SixThreeCrux.false_of_common_normal_of_card_eq_six (crux : SixThreeCrux)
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
    {normal : Fin 3 → ℝ} (hnormal : normal ≠ 0)
    (hperp : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      normal ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple) = 0) : False := by
  classical
  set design := crux.design with hdesign
  set point := chartPointOfDesign design with hpoint
  set v := chartObjective point with hv
  set family := chartArgmaxFamily point with hfamily
  set frame := scaledAtomRows design with hframe
  have hparseval : frameᵀ * frame = 1 := transpose_mul_scaledAtomRows design
  have hchart : point.chart = frame * frameᵀ := rfl
  have hsymm : point.chartᵀ = point.chart := point.isSymmetric
  have hidem : point.chart * point.chart = point.chart := point.isIdempotent
  have hfloor : ∀ atomIndex, 0 < point.weight atomIndex + v :=
    crux.weight_add_value_pos_of_tightDir htight
  have hvneg : v < 0 := crux.hasNegativeChartValue
  have hcardOf : ∀ triple ∈ family, triple.card = 3 := fun triple hmem =>
    ((mem_chartArgmaxFamily_iff point triple).mp hmem).1
  have hactiveValue : ∀ triple ∈ family,
      chartBlockValue 3 ((point.chart, point.weight) :
        (Fin 6 → Fin 6 → ℝ) × (Fin 6 → ℝ)) triple = v := fun triple hmem =>
    le_antisymm (chartBlockValue_le_chartObjective point (hcardOf triple hmem))
      ((mem_chartArgmaxFamily_iff point triple).mp hmem).2
  -- a block with a positive multiplier
  obtain ⟨base, hbase, hbasePos⟩ : ∃ triple ∈ family, 0 < multiplier triple := by
    by_contra hall
    simp only [not_exists, not_and, not_lt] at hall
    have hzero : ∑ triple ∈ family, multiplier triple = 0 :=
      Finset.sum_eq_zero fun triple hmem => le_antisymm (hall triple hmem) (hnonneg triple hmem)
    rw [hmulSum] at hzero
    exact one_ne_zero hzero
  -- the range vector of the normal and the kernel part of the base tight direction
  set u : Fin 6 → ℝ := frame *ᵥ normal with hu
  set zeta : Fin 6 → ℝ := tightDir base - point.chart *ᵥ tightDir base with hzeta
  have hPu : point.chart *ᵥ u = u := by
    rw [hu, hchart, Matrix.mulVec_mulVec, Matrix.mul_assoc, hparseval, Matrix.mul_one]
  have hPzeta : point.chart *ᵥ zeta = 0 := by
    rw [hzeta, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hidem, sub_self]
  have huu : u ⬝ᵥ u = normal ⬝ᵥ normal := ebRow_dotProduct_frame_mulVec_self hparseval normal
  have hPdot : ∀ x y : Fin 6 → ℝ, x ⬝ᵥ (point.chart *ᵥ y) = (point.chart *ᵥ x) ⬝ᵥ y :=
    fun x y => by rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm]
  have hzeta_u : zeta ⬝ᵥ u = 0 := by
    rw [← hPu, hPdot, hPzeta, zero_dotProduct]
  have hu_tight : ∀ triple ∈ family, u ⬝ᵥ tightDir triple = 0 := fun triple hmem => by
    rw [hu, dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
    exact hperp triple hmem
  have hu_Ptight : ∀ triple ∈ family, u ⬝ᵥ (point.chart *ᵥ tightDir triple) = 0 :=
    fun triple hmem => by rw [hPdot, hPu]; exact hu_tight triple hmem
  have hzeta_Ptight : ∀ triple, zeta ⬝ᵥ (point.chart *ᵥ tightDir triple) = 0 :=
    fun triple => by rw [hPdot, hPzeta, zero_dotProduct]
  -- the base kernel part is nonzero, and `ζ ⬝ y_base = |ζ|²`
  have hzeta_base : zeta ⬝ᵥ tightDir base = zeta ⬝ᵥ zeta := by
    calc zeta ⬝ᵥ tightDir base
        = zeta ⬝ᵥ tightDir base - zeta ⬝ᵥ (point.chart *ᵥ tightDir base) := by
          rw [hzeta_Ptight base, sub_zero]
      _ = zeta ⬝ᵥ (tightDir base - point.chart *ᵥ tightDir base) := by rw [dotProduct_sub]
      _ = zeta ⬝ᵥ zeta := by rw [← hzeta]
  have hzeta_ne : zeta ≠ 0 := by
    intro hzero
    have hfix : point.chart *ᵥ tightDir base = tightDir base := by
      have hdiff : tightDir base - point.chart *ᵥ tightDir base = 0 := by rw [← hzeta, hzero]
      exact (sub_eq_zero.mp hdiff).symm
    have hy0 : tightDir base = 0 := by
      funext atomIndex
      by_cases hmem : atomIndex ∈ base
      · have htc := (htight base hbase).isTight atomIndex hmem
        rw [chartStationaryGap, Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec_diagonal, hfix]
          at htc
        have hle : point.weight atomIndex ≤ 1 := by
          have hsum := design.weight_sum_one
          have hsingle : design.weight atomIndex ≤ ∑ other, design.weight other :=
            Finset.single_le_sum (fun other _ => (design.weight_pos other).le)
              (Finset.mem_univ atomIndex)
          rw [hsum] at hsingle
          exact hsingle
        have hfactor : (1 - (point.weight atomIndex + v)) * tightDir base atomIndex = 0 := by
          linear_combination htc
        exact (mul_eq_zero.mp hfactor).resolve_left (by linarith)
      · exact (htight base hbase).hasSupport atomIndex hmem
    have hunit := (htight base hbase).isUnit
    rw [hy0, dotProduct_zero] at hunit
    exact zero_ne_one hunit
  have hzeta_base_pos : 0 < zeta ⬝ᵥ tightDir base := by
    rw [hzeta_base]
    exact dotProduct_self_pos_of_ne_zero hzeta_ne
  -- the skew and its images
  set skew := normalSkew zeta u with hskewdef
  have hskew : skewᵀ = -skew := normalSkew_transpose zeta u
  have hKtight : ∀ triple ∈ family,
      skew *ᵥ tightDir triple = -((zeta ⬝ᵥ tightDir triple) • u) := fun triple hmem => by
    rw [hskewdef, normalSkew_mulVec, hu_tight triple hmem, zero_smul, zero_sub]
  have hKPtight : ∀ triple ∈ family, skew *ᵥ (point.chart *ᵥ tightDir triple) = 0 :=
    fun triple hmem => by
      rw [hskewdef, normalSkew_mulVec, hu_Ptight triple hmem, hzeta_Ptight triple, zero_smul,
        zero_smul, sub_zero]
  have hKu : skew *ᵥ u = (u ⬝ᵥ u) • zeta := by
    rw [hskewdef, normalSkew_mulVec, hzeta_u, zero_smul, sub_zero]
  -- the slope image and the flatness
  have hslope : ∀ triple ∈ family,
      chartSlopeMatrix point.chart skew 0 *ᵥ tightDir triple
        = (2 * (zeta ⬝ᵥ tightDir triple)) • u := by
    intro triple hmem
    have hdiagZero : Matrix.diagonal (0 : Fin 6 → ℝ) = 0 := Matrix.diagonal_zero
    rw [chartSlopeMatrix, hdiagZero, sub_zero, Matrix.smul_mulVec, Matrix.sub_mulVec,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hKPtight triple hmem, hKtight triple hmem,
      Matrix.mulVec_neg, Matrix.mulVec_smul, hPu, zero_sub, neg_neg, smul_smul]
  have hflat : ∀ triple ∈ family, chartFlatFunctional point.chart skew 0 (tightDir triple) = 0 := by
    intro triple hmem
    rw [chartFlatFunctional, hslope triple hmem, dotProduct_smul, dotProduct_comm (tightDir triple) u,
      hu_tight triple hmem, smul_zero]
  -- the straight curvature at a tight direction
  have hcurv : ∀ triple ∈ family,
      tightDir triple ⬝ᵥ (chartStraightCurvatureMatrix point.chart skew *ᵥ tightDir triple)
        = 4 * (zeta ⬝ᵥ tightDir triple) ^ 2 * (normal ⬝ᵥ normal) := by
    intro triple hmem
    have hfirst : (point.chart * skew * skew) *ᵥ tightDir triple = 0 := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hKtight triple hmem, Matrix.mulVec_neg,
        Matrix.mulVec_smul, hKu, Matrix.mulVec_neg, Matrix.mulVec_smul, Matrix.mulVec_smul, hPzeta,
        smul_zero, smul_zero, neg_zero]
    have hsecond : (skew * point.chart * skew) *ᵥ tightDir triple
        = -((zeta ⬝ᵥ tightDir triple) • ((u ⬝ᵥ u) • zeta)) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hKtight triple hmem, Matrix.mulVec_neg,
        Matrix.mulVec_smul, hPu, Matrix.mulVec_neg, Matrix.mulVec_smul, hKu]
    rw [chartStraightCurvatureMatrix, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      hfirst, hsecond]
    simp only [smul_zero, zero_sub, dotProduct_neg, dotProduct_smul, smul_eq_mul, huu]
    rw [dotProduct_comm (tightDir triple) zeta]
    ring
  -- the gap form of a vector
  have hgap : ∀ x : Fin 6 → ℝ, x ⬝ᵥ (chartShiftedGap point.chart point.weight v *ᵥ x)
      = x ⬝ᵥ (point.chart *ᵥ x) - ∑ atomIndex, (point.weight atomIndex + v) * x atomIndex ^ 2 := by
    intro x
    have hdiag : x ⬝ᵥ (Matrix.diagonal point.weight *ᵥ x) + v * (x ⬝ᵥ x)
        = ∑ atomIndex, (point.weight atomIndex + v) * x atomIndex ^ 2 := by
      simp only [dotProduct, Matrix.mulVec_diagonal, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun atomIndex _ => by ring
    rw [chartShiftedGap, chartStationaryGap, Matrix.sub_mulVec, Matrix.sub_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_sub, dotProduct_smul,
      smul_eq_mul]
    linarith
  -- the Löwner lifts and the test vectors
  set lift : Finset (Fin 6) → (Fin 6 → ℝ) := fun triple =>
    if hcard : triple.card = 3 then
      extendVec hcard (((restrictRows hcard frame)ᵀ)⁻¹ *ᵥ normal) else 0 with hliftdef
  set testVec : Finset (Fin 6) → (Fin 6 → ℝ) := fun triple =>
    (-2 * (zeta ⬝ᵥ tightDir triple)) • lift triple with htestdef
  -- the facts of one lift
  have hliftFacts : ∀ triple ∈ family,
      (∀ atomIndex, atomIndex ∉ triple → lift triple atomIndex = 0)
        ∧ lift triple ⬝ᵥ (point.chart *ᵥ lift triple) = normal ⬝ᵥ normal
        ∧ lift triple ⬝ᵥ u = normal ⬝ᵥ normal
        ∧ lift triple ≠ 0 := by
    intro triple hmem
    have hcard := hcardOf triple hmem
    have hlift : lift triple = extendVec hcard (((restrictRows hcard frame)ᵀ)⁻¹ *ᵥ normal) := by
      show (if hc : triple.card = 3 then
        extendVec hc (((restrictRows hc frame)ᵀ)⁻¹ *ᵥ normal) else 0) = _
      split_ifs
      rfl
    have hdetV : (restrictRows hcard frame).det ≠ 0 :=
      det_scaledAtomRows_submatrix_ne_zero design hcard hfloor (hactiveValue triple hmem)
    have hunitT : IsUnit (restrictRows hcard frame)ᵀ.det := by
      rw [Matrix.det_transpose]
      exact isUnit_iff_ne_zero.mpr hdetV
    set g : Fin 3 → ℝ := ((restrictRows hcard frame)ᵀ)⁻¹ *ᵥ normal with hg
    have hVg : (restrictRows hcard frame)ᵀ *ᵥ g = normal := by
      rw [hg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunitT, Matrix.one_mulVec]
    have hgne : g ≠ 0 := fun hzero => hnormal (by rw [← hVg, hzero, Matrix.mulVec_zero])
    have hsupp : ∀ atomIndex, atomIndex ∉ triple → extendVec hcard g atomIndex = 0 :=
      fun atomIndex hnot => extendVec_apply_of_notMem hcard g hnot
    rw [hlift]
    refine ⟨hsupp, ?_, ?_, extendVec_ne_zero hcard hgne⟩
    · rw [dotProduct_eq_restrict_of_support hcard hsupp,
        restrictVec_mulVec_of_support hcard point.chart hsupp, restrictVec_extendVec, hchart,
        restrictMat_frame_mul_transpose, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, hVg]
    · rw [dotProduct_eq_restrict_of_support hcard hsupp, restrictVec_extendVec, hu,
        restrictVec_frame_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hVg]
  -- the test vectors are supported on their triples
  have hsupport : ∀ triple ∈ family, ∀ atomIndex, atomIndex ∉ triple → testVec triple atomIndex = 0 := by
    intro triple hmem atomIndex hnot
    simp only [htestdef, Pi.smul_apply, smul_eq_mul]
    rw [(hliftFacts triple hmem).1 atomIndex hnot, mul_zero]
  -- the straight coefficient at a test vector
  have hcoef : ∀ triple ∈ family,
      straightSecondCoefficient point skew 0 (tightDir triple) (testVec triple)
        = -(4 * (zeta ⬝ᵥ tightDir triple) ^ 2
          * ∑ atomIndex, (point.weight atomIndex + v) * lift triple atomIndex ^ 2) := by
    intro triple hmem
    obtain ⟨-, hfP, hfu, -⟩ := hliftFacts triple hmem
    have hsymS : tightDir triple ⬝ᵥ (chartSlopeMatrix point.chart skew 0 *ᵥ testVec triple)
        = testVec triple ⬝ᵥ (chartSlopeMatrix point.chart skew 0 *ᵥ tightDir triple) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        ebRow_chartSlopeMatrix_zero_transpose point.isSymmetric hskew, dotProduct_comm]
    rw [straightSecondCoefficient, rayleighCoefficientTwo, hsymS, hslope triple hmem,
      hcurv triple hmem]
    simp only [htestdef, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [hgap, hfP, hfu]
    ring
  -- the average is negative
  have hneg : ∑ triple ∈ family, multiplier triple
      * straightSecondCoefficient point skew 0 (tightDir triple) (testVec triple) < 0 := by
    have hterm : ∀ triple ∈ family, multiplier triple
        * straightSecondCoefficient point skew 0 (tightDir triple) (testVec triple) ≤ 0 := by
      intro triple hmem
      rw [hcoef triple hmem]
      have hsum : 0 ≤ ∑ atomIndex, (point.weight atomIndex + v) * lift triple atomIndex ^ 2 :=
        Finset.sum_nonneg fun atomIndex _ => mul_nonneg (hfloor atomIndex).le (sq_nonneg _)
      have hmu := hnonneg triple hmem
      have hsq := sq_nonneg (zeta ⬝ᵥ tightDir triple)
      have hprod : 0 ≤ 4 * (zeta ⬝ᵥ tightDir triple) ^ 2
          * ∑ atomIndex, (point.weight atomIndex + v) * lift triple atomIndex ^ 2 := by
        positivity
      nlinarith
    have hbaseTerm : multiplier base
        * straightSecondCoefficient point skew 0 (tightDir base) (testVec base) < 0 := by
      rw [hcoef base hbase]
      obtain ⟨-, -, -, hne⟩ := hliftFacts base hbase
      obtain ⟨atomIndex, hatom⟩ := Function.ne_iff.mp hne
      have hsum : 0 < ∑ atomIndex, (point.weight atomIndex + v) * lift base atomIndex ^ 2 := by
        refine Finset.sum_pos' (fun other _ => mul_nonneg (hfloor other).le (sq_nonneg _))
          ⟨atomIndex, Finset.mem_univ _, mul_pos (hfloor atomIndex) ?_⟩
        have : lift base atomIndex ≠ 0 := hatom
        positivity
      have hsq : 0 < (zeta ⬝ᵥ tightDir base) ^ 2 := by positivity
      have hprod : 0 < 4 * (zeta ⬝ᵥ tightDir base) ^ 2
          * ∑ atomIndex, (point.weight atomIndex + v) * lift base atomIndex ^ 2 := by
        positivity
      nlinarith
    calc ∑ triple ∈ family, multiplier triple
          * straightSecondCoefficient point skew 0 (tightDir triple) (testVec triple)
        < ∑ triple ∈ family, (0 : ℝ) := Finset.sum_lt_sum hterm ⟨base, hbase, hbaseTerm⟩
      _ = 0 := Finset.sum_const_zero
  -- the certificate
  have hdirSum : ∑ atomIndex : Fin 6, (0 : Fin 6 → ℝ) atomIndex = 0 := by simp
  exact (nonempty_secondOrderDescentCertificate_of_neg_average crux hskew hdirSum htight hsupport
    hflat hmulSum
    (fun target hperpTarget => exists_correction_of_card_eq_six hsix hassembly hannihilator
      point.chart target hperpTarget) hneg).elim crux.false_of_secondOrderDescentCertificate

/-- **THE TIGHT VECTORS OF A COUNT-SIX CRUX SPAN.**  A normal orthogonal to every tight
vector of a tight selection with the annihilator package is zero. -/
theorem SixThreeCrux.normal_eq_zero_of_card_eq_six (crux : SixThreeCrux)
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
    (normal : Fin 3 → ℝ)
    (hperp : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      normal ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple) = 0) : normal = 0 := by
  by_contra hnormal
  exact crux.false_of_common_normal_of_card_eq_six hsix htight hassembly hannihilator hnonneg
    hmulSum hnormal hperp

/-- **NO SHARE-FLAT DIRECTION AT A COUNT-SIX CRUX.**  A nonzero one forces the tight vectors
into a plane (`SixThreeCrux.exists_normal_of_shareFlat_of_card_eq_six`), against the spanning
law. -/
theorem SixThreeCrux.shareFlat_eq_zero_of_card_eq_six (crux : SixThreeCrux)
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
    (dt : Fin 6 → ℝ)
    (hshare : ∀ selected ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      ∑ atomIndex, dt atomIndex
        * ((chartPointOfDesign crux.design).chart *ᵥ tightDir selected) atomIndex ^ 2
        / (crux.design.weight atomIndex + chartObjective (chartPointOfDesign crux.design)) = 0) :
    dt = 0 := by
  by_contra hdt
  obtain ⟨multiplier', hdata⟩ :=
    exists_multiplier_isChartStationaryData_of_isChartStrongStationaryData
      crux.isChartStrongStationaryData tightDir htight
  obtain ⟨normal, hnormal, hperp⟩ :=
    crux.exists_normal_of_shareFlat_of_card_eq_six hdata hsix dt hdt hshare
  exact crux.false_of_common_normal_of_card_eq_six hsix htight hassembly hannihilator hnonneg
    hmulSum hnormal hperp

/-- **THE SHARE MATRIX OF A COUNT-SIX CRUX IS NONSINGULAR**, at the kernel's own tight
selection: the map `dt ↦ (Σ_c dt_c (P y_T)_c² / w_c)_T` on the six active triples is injective,
and the tight vectors span `ℝ³`. -/
theorem SixThreeCrux.exists_tightSelection_shareFlat_eq_zero_of_card_eq_six (crux : SixThreeCrux)
    (hsix : (chartArgmaxFamily (chartPointOfDesign crux.design)).card = 6) :
    ∃ tightDir : Finset (Fin 6) → (Fin 6 → ℝ),
      (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        IsChartTightDirection (chartPointOfDesign crux.design).chart
          (chartPointOfDesign crux.design).weight
          (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
      ∧ (∀ normal : Fin 3 → ℝ,
          (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
            normal ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple) = 0) → normal = 0)
      ∧ ∀ dt : Fin 6 → ℝ,
          (∀ selected ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
            ∑ atomIndex, dt atomIndex
              * ((chartPointOfDesign crux.design).chart *ᵥ tightDir selected) atomIndex ^ 2
              / (crux.design.weight atomIndex
                + chartObjective (chartPointOfDesign crux.design)) = 0) →
          dt = 0 := by
  obtain ⟨tightDir, multiplier, htight, hassembly, hannihilator, hnonneg, hmulSum, -, -⟩ :=
    crux.exists_tightSelection_assembly_annihilator
  exact ⟨tightDir, htight,
    fun normal hperp => crux.normal_eq_zero_of_card_eq_six hsix htight hassembly hannihilator
      hnonneg hmulSum normal hperp,
    fun dt hshare => crux.shareFlat_eq_zero_of_card_eq_six hsix htight hassembly hannihilator
      hnonneg hmulSum dt hshare⟩

/-! ## The leak-kernel kill at six active triples, with an explicit bundle -/

/-- **AN EXACT LEAK KERNEL OF POSITIVE DIAGONAL FORM KILLS A CRUX WITH SIX ACTIVE TRIPLES.**
The diagonal-induced skew of `h` is flat at every active block of the given selection and its
multiplier average is `-4 hᵀ Q h < 0` (`flatCriticalDescent_of_leakKernel`); the correction is
free at six blocks, so the certificate exists. -/
theorem SixThreeCrux.false_of_leakKernel_of_card_eq_six (crux : SixThreeCrux)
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
    (hmulSum : ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      multiplier triple = 1)
    (hcommute : (chartPointOfDesign crux.design).chart
        * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir
      = chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir * (chartPointOfDesign crux.design).chart)
    {diagDir : Fin 6 → ℝ}
    (hflat : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      chartFlatFunctional (chartPointOfDesign crux.design).chart
        (diagonalInducedSkew (chartPointOfDesign crux.design).chart diagDir) 0
        (tightDir triple) = 0)
    (hpos : 0 < diagonalInducedForm (chartPointOfDesign crux.design)
      (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier tightDir diagDir) : False := by
  obtain ⟨skew, testVec, hskew, hsupport, hflat', hneg⟩ :=
    flatCriticalDescent_of_leakKernel crux htight hassembly hcommute hflat hpos
  have hdirSum : ∑ atomIndex : Fin 6, (0 : Fin 6 → ℝ) atomIndex = 0 := by simp
  exact (nonempty_secondOrderDescentCertificate_of_neg_average crux hskew hdirSum htight hsupport
    hflat' hmulSum
    (fun target hperpTarget => exists_correction_of_card_eq_six hsix hassembly hannihilator
      (chartPointOfDesign crux.design).chart target hperpTarget) hneg).elim
    crux.false_of_secondOrderDescentCertificate

/-- **THE KERNEL'S OWN BUNDLE CARRIES THE LEAK-KERNEL KILL.**  At a crux with six active
triples there is a tight selection with a multiplier such that every exact leak kernel of that
selection has a nonpositive diagonal form. -/
theorem SixThreeCrux.exists_tightSelection_leakKernel_form_nonpos_of_card_eq_six
    (crux : SixThreeCrux)
    (hsix : (chartArgmaxFamily (chartPointOfDesign crux.design)).card = 6) :
    ∃ (tightDir : Finset (Fin 6) → (Fin 6 → ℝ)) (multiplier : Finset (Fin 6) → ℝ),
      (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        IsChartTightDirection (chartPointOfDesign crux.design).chart
          (chartPointOfDesign crux.design).weight
          (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
      ∧ (∀ atomIndex : Fin 6,
          ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
            multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
      ∧ (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design), 0 ≤ multiplier triple)
      ∧ (∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design), multiplier triple = 1)
      ∧ ∀ diagDir : Fin 6 → ℝ,
          (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
            chartFlatFunctional (chartPointOfDesign crux.design).chart
              (diagonalInducedSkew (chartPointOfDesign crux.design).chart diagDir) 0
              (tightDir triple) = 0) →
          diagonalInducedForm (chartPointOfDesign crux.design)
            (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier tightDir diagDir ≤ 0 := by
  obtain ⟨tightDir, multiplier, htight, hassembly, hannihilator, hnonneg, hmulSum, -, hcommute⟩ :=
    crux.exists_tightSelection_assembly_annihilator
  refine ⟨tightDir, multiplier, htight, hassembly, hnonneg, hmulSum, fun diagDir hflat => ?_⟩
  by_contra hpos
  exact crux.false_of_leakKernel_of_card_eq_six hsix htight hassembly hannihilator hmulSum hcommute
    hflat (lt_of_not_ge hpos)

end Gtz
