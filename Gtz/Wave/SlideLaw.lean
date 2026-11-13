/-
# The slide law: the tight vectors through each label of a crux span `ℝ³` (agent LA14)

The hand proof is the slide law of the coordinator
(`scratchpad/fakecrux/logs/fresh/forks/slide_law_proof.txt`, ledger section XVI.141).
Report: `scratchpad/fakecrux/logs/fresh/forks/la14_report.txt`.

## The statement

At a crux, for each label `c`, the tight vectors `n_T = Wᵀ y_T` of the argmax triples `T` that
hold `c` span `ℝ³`.  The kernel has this statement at seven argmax triples or less
(`Gtz.SixThreeCrux.normal_eq_zero_of_forall_mem_perp_of_card_le_seven`).  This module has NO
hypothesis on the number of the argmax triples.

## The proof

The data are the data of `Gtz/Wave/CountSixExclusion.lean`: the atoms `a_e = w_e / √s_e`, the level
weights `s_e = t_e + v`, the normals `n_T` and a multiplier `ν` with the assembly package.  Let
`d ≠ 0` be orthogonal to `n_T` for each argmax triple `T` that holds `c`.

1. THE SLIDE.  The motion `(x, σ)` moves the atom `a_c` along `d` (`x_c = d`, `x_e = 0` for
   `e ≠ c`).  The weight direction `σ` is the first-order solution of the weights:
   `Σ_e σ_e a_e a_eᵀ = -s_c (a_c dᵀ + d a_cᵀ)`.  The six dyads `a_e a_eᵀ` are a basis of the
   symmetric matrices (`Gtz.SixThreeCrux.exists_rowDyadCoordinates`), so `σ` exists.
2. EACH ARGMAX TRIPLE IS FLAT.  The frozen gradient is
   `g_T(x, σ) = 2 (ζ_{T,c} + s_c) (a_c ⬝ n_T) (d ⬝ n_T) = 2 [c ∈ T] (a_c ⬝ n_T) (d ⬝ n_T) = 0`.
   A triple without `c` is flat because the weights follow the atom.  A triple with `c` is flat
   because `d ⬝ n_T = 0`.
3. THE SECOND ORDER.  The frozen form is `FROZ(x, σ) = dᵀ (N_c - s_c N) d - 2 σ_c dᵀ N a_c`.
   `dᵀ N_c = 0` because `d` is orthogonal to each normal through `c`.  The stationarity
   `N_c a_c = s_c N a_c` gives `dᵀ N a_c = 0`.  So `FROZ(x, σ) = -s_c dᵀ N d < 0`, because the
   assembly quadric `N` is positive definite (`Gtz.SixThreeCrux.hasPositiveSpan`).
4. The bridge of `Gtz/Wave/CountSixExclusion.lean` and the Gordan descent theorem of the kernel
   (`Gtz.SixThreeCrux.false_of_forall_packageMultiplier_neg_average_of_slope_nonpos`) give the
   contradiction.

The hand proof makes a finite motion of the atom, solves the weights again and compares the
chart objective of the new chart point with the minimum.  This module uses the first-order
direction of the same motion and the second-order descent theorem of the kernel.  The mechanism
is the same: each argmax triple is flat, and the gain is `s_c dᵀ N d`.

## What is here

* `Gtz.SlideLaw.slideMotion`, `Gtz.SlideLaw.frozenGradient_slideMotion_eq_zero`,
  `Gtz.SlideLaw.frozenWeightForm_slideMotion`: the slide in the abstract atom chart.
* `Gtz.SixThreeCrux.exists_slideWeightDirection`: the weight direction of a slide at a crux.
* `Gtz.SixThreeCrux.normal_eq_zero_of_forall_mem_perp`: THE SLIDE LAW.
* `Gtz.SixThreeCrux.three_le_card_filter_mem`, `Gtz.SixThreeCrux.card_filter_mem_add_three_le_card`,
  `Gtz.SixThreeCrux.three_le_card_filter_mem_and_add_three_le_card`: the degree law at each count,
  `3 ≤ d_c` and `d_c + 3 ≤ k`.
* `Gtz.SixThreeCrux.card_filter_mem_of_card_eq_eight_of_slide` and
  `Gtz.SixThreeCrux.card_filter_mem_of_card_eq_nine_of_slide`: the degree law at the counts eight
  and nine.

Each statement is about `Gtz.SixThreeCrux`.  If the cell `(6,3)` holds, no crux exists and each
statement is empty.
-/
import Mathlib
import Gtz.Wave.MixedMajorantDegreeLaw

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

namespace SlideLaw

open CountSix

/-! ## The slide in the abstract atom chart -/

section Abstract

variable (a : Fin 6 → Fin 3 → ℝ) (s : Fin 6 → ℝ) (F : Finset (Finset (Fin 6)))
  (n : Finset (Fin 6) → Fin 3 → ℝ) (nu : Finset (Fin 6) → ℝ)

/-- **THE SLIDE MOTION OF THE ATOMS.**  The atom of one label moves along a vector.  The five
other atoms do not move. -/
def slideMotion (label : Fin 6) (direction : Fin 3 → ℝ) : Fin 6 → Fin 3 → ℝ :=
  fun c => if c = label then direction else 0

/-- The slide motion at its label is the direction. -/
theorem slideMotion_self (label : Fin 6) (direction : Fin 3 → ℝ) :
    slideMotion label direction label = direction :=
  ite_eq_left rfl

/-- The slide motion at a different label is zero. -/
theorem slideMotion_of_ne {label c : Fin 6} (hne : c ≠ label) (direction : Fin 3 → ℝ) :
    slideMotion label direction c = 0 :=
  ite_eq_right hne

/-- **THE FROZEN GRADIENT OF A SLIDE.**  Only the label of the slide gives an atom term:
`g_C(x, σ) = 2 ζ_{C,c} (a_c ⬝ n_C) (d ⬝ n_C) - Σ_e σ_e (a_e ⬝ n_C)²`. -/
theorem frozenGradient_slideMotion (C : Finset (Fin 6)) (label : Fin 6)
    (direction : Fin 3 → ℝ) (σ : Fin 6 → ℝ) :
    frozenGradient a s n C (slideMotion label direction) σ
      = 2 * tightCoeff s C label * (a label ⬝ᵥ n C) * (direction ⬝ᵥ n C)
        - ∑ c, σ c * (a c ⬝ᵥ n C) ^ 2 := by
  rw [frozenGradient, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_eq_single label]
  · rw [slideMotion_self]
  · intro c _ hne
    rw [slideMotion_of_ne hne, zero_dotProduct, mul_zero]
  · intro hnot
    exact absurd (Finset.mem_univ label) hnot

/-- **A SLIDE WITH ITS WEIGHT DIRECTION IS FLAT.**  Let the weight direction `σ` have
`Σ_e σ_e (a_e ⬝ n_C)² = -2 s_c (a_c ⬝ n_C) (d ⬝ n_C)` at the normal of the triple `C`.  This is
the first-order solution of the weights, paired with the normal.  Let `d ⬝ n_C = 0` if the triple
holds the label `c`.  Then the frozen gradient of the triple is zero.  A triple without the
label has `ζ_{C,c} = -s_c`, and the two terms cancel. -/
theorem frozenGradient_slideMotion_eq_zero {label : Fin 6} {direction : Fin 3 → ℝ}
    {σ : Fin 6 → ℝ} {C : Finset (Fin 6)}
    (hσ : ∑ c, σ c * (a c ⬝ᵥ n C) ^ 2
      = -2 * s label * (a label ⬝ᵥ n C) * (direction ⬝ᵥ n C))
    (hperp : label ∈ C → direction ⬝ᵥ n C = 0) :
    frozenGradient a s n C (slideMotion label direction) σ = 0 := by
  rw [frozenGradient_slideMotion, hσ]
  by_cases hmem : label ∈ C
  · rw [hperp hmem]
    ring
  · rw [tightCoeff_of_notMem s hmem]
    ring

/-- **THE FROZEN FORM OF A SLIDE.**  Let the direction `d` of the slide be orthogonal to the normal
of each triple of the family that holds the label `c`.  Then `dᵀ N_c = 0`, the stationarity
`N_c a_c = s_c N a_c` gives `dᵀ N a_c = 0`, and the frozen form is `-s_c dᵀ N d` for EACH weight
direction. -/
theorem frozenWeightForm_slideMotion {label : Fin 6} {direction : Fin 3 → ℝ}
    (hs0 : s label ≠ 0)
    (hstat : ∀ (c : Fin 6) (z : Fin 3 → ℝ),
      z ⬝ᵥ CountSix.atomNormal F n nu c *ᵥ a c = s c * (z ⬝ᵥ normalSum F n nu *ᵥ a c))
    (hperp : ∀ C ∈ F, label ∈ C → direction ⬝ᵥ n C = 0) (σ : Fin 6 → ℝ) :
    frozenWeightForm a s F n nu (slideMotion label direction) σ
      = -(s label * (direction ⬝ᵥ normalSum F n nu *ᵥ direction)) := by
  have hlow : ∀ z : Fin 3 → ℝ, direction ⬝ᵥ CountSix.atomNormal F n nu label *ᵥ z = 0 := by
    intro z
    rw [dotProduct_atomNormal_mulVec]
    refine Finset.sum_eq_zero fun C hC => ?_
    split_ifs with hmem
    · rw [hperp C hC hmem]
      ring
    · rfl
  have hcross : direction ⬝ᵥ normalSum F n nu *ᵥ a label = 0 := by
    have hzero := hstat label direction
    rw [hlow (a label)] at hzero
    exact (mul_eq_zero.mp hzero.symm).resolve_left hs0
  rw [frozenWeightForm, Finset.sum_eq_single label]
  · rw [slideMotion_self, hcross, Matrix.sub_mulVec, dotProduct_sub, hlow direction,
      Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    ring
  · intro c _ hne
    rw [slideMotion_of_ne hne]
    simp only [zero_dotProduct, mul_zero, sub_zero]
  · intro hnot
    exact absurd (Finset.mem_univ label) hnot

end Abstract

end SlideLaw

open CountSix TransverseAtom SlideLaw

/-! ## The slide at a crux -/

/-- **THE WEIGHT DIRECTION OF A SLIDE.**  At a crux with positive level weights, for each label `c`
and each vector `d` there is a weight direction `σ` with
`Σ_e σ_e a_e a_eᵀ = -s_c (a_c dᵀ + d a_cᵀ)`, in the form of the quadratic forms at each vector
`y`.  This is the first-order solution of the weights when the atom `a_c` moves along `d`.  The
six row dyads of a crux are a basis of the symmetric matrices
(`Gtz.SixThreeCrux.exists_rowDyadCoordinates`). -/
theorem SixThreeCrux.exists_slideWeightDirection (crux : SixThreeCrux)
    (hfloor : ∀ c, 0 < chartLevel (chartPointOfDesign crux.design) c) (label : Fin 6)
    (direction : Fin 3 → ℝ) :
    ∃ σ : Fin 6 → ℝ, ∀ y : Fin 3 → ℝ,
      ∑ c, σ c
          * (chartAtom (chartPointOfDesign crux.design) (scaledAtomRows crux.design) c ⬝ᵥ y) ^ 2
        = -2 * chartLevel (chartPointOfDesign crux.design) label
          * (chartAtom (chartPointOfDesign crux.design) (scaledAtomRows crux.design) label ⬝ᵥ y)
          * (direction ⬝ᵥ y) := by
  set point := chartPointOfDesign crux.design with hpoint
  set frame := scaledAtomRows crux.design with hframe
  obtain ⟨root, hrootDef⟩ : ∃ root : ℝ, root = Real.sqrt (chartLevel point label) := ⟨_, rfl⟩
  have hrootPos : 0 < root := by
    rw [hrootDef]
    exact Real.sqrt_pos.mpr (hfloor label)
  have hrootSq : root * root = chartLevel point label := by
    rw [hrootDef]
    exact Real.mul_self_sqrt (hfloor label).le
  obtain ⟨coord, hcoord⟩ := crux.exists_rowDyadCoordinates
    (form := (-root) • (Matrix.vecMulVec (frame label) direction
      + Matrix.vecMulVec direction (frame label)))
    (by
      rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_vecMulVec,
        Matrix.transpose_vecMulVec, add_comm])
  refine ⟨fun c => chartLevel point c * coord c, fun y => ?_⟩
  -- the quadratic form of the row dyads
  have hquad : y ⬝ᵥ ((frameᵀ * Matrix.diagonal coord * frame) *ᵥ y)
      = ∑ c, coord c * (frame c ⬝ᵥ y) ^ 2 := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, dotProduct]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Matrix.mulVec_diagonal]
    show (frame c ⬝ᵥ y) * (coord c * (frame c ⬝ᵥ y)) = coord c * (frame c ⬝ᵥ y) ^ 2
    ring
  -- the quadratic form of the symmetric dyad of the row and the direction
  have hform : y ⬝ᵥ (((-root) • (Matrix.vecMulVec (frame label) direction
        + Matrix.vecMulVec direction (frame label))) *ᵥ y)
      = -root * (2 * (frame label ⬝ᵥ y) * (direction ⬝ᵥ y)) := by
    rw [Matrix.smul_mulVec, Matrix.add_mulVec, vecMulVec_mulVec_eq, vecMulVec_mulVec_eq,
      dotProduct_smul, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, dotProduct_comm y (frame label), dotProduct_comm y direction]
    ring
  -- each term in the atoms is the term in the frame rows
  have hterm : ∀ c, chartLevel point c * coord c * (chartAtom point frame c ⬝ᵥ y) ^ 2
      = coord c * (frame c ⬝ᵥ y) ^ 2 := by
    intro c
    have hlvl : 0 < chartLevel point c := hfloor c
    have hqsq : Real.sqrt (chartLevel point c) ^ 2 = chartLevel point c := Real.sq_sqrt hlvl.le
    have hinv : chartLevel point c * (Real.sqrt (chartLevel point c))⁻¹ ^ 2 = 1 := by
      rw [inv_pow, hqsq]
      exact mul_inv_cancel₀ hlvl.ne'
    rw [chartAtom, smul_dotProduct, smul_eq_mul]
    calc chartLevel point c * coord c
          * ((Real.sqrt (chartLevel point c))⁻¹ * (frame c ⬝ᵥ y)) ^ 2
        = chartLevel point c * (Real.sqrt (chartLevel point c))⁻¹ ^ 2
          * (coord c * (frame c ⬝ᵥ y) ^ 2) := by ring
      _ = coord c * (frame c ⬝ᵥ y) ^ 2 := by rw [hinv, one_mul]
  have hatom : chartAtom point frame label ⬝ᵥ y = root⁻¹ * (frame label ⬝ᵥ y) := by
    rw [chartAtom, smul_dotProduct, smul_eq_mul, hrootDef]
  rw [Finset.sum_congr rfl fun c _ => hterm c, ← hquad, hcoord, hform, hatom, ← hrootSq]
  field_simp

/-- **THE SLIDE LAW.**  At a crux, for each label the tight vectors `Wᵀ y_T` of the argmax triples
that hold the label span `ℝ³`: a vector that is orthogonal to each of them is zero.  The statement
has no hypothesis on the number of the argmax triples.

A vector `d ≠ 0` gives the slide of the atom of the label along `d`, with the first-order
solution of the weights as the weight direction.  The slide is flat on each argmax triple.  Its
frozen form is `-s_c dᵀ N d < 0` for each multiplier with the assembly package, because the
assembly quadric `N` is positive definite (`Gtz.SixThreeCrux.hasPositiveSpan`).  The bridge of
`Gtz/Wave/CountSixExclusion.lean` gives a negative average of the straight second coefficients
for each multiplier, and the Gordan descent theorem of the kernel gives the contradiction. -/
theorem SixThreeCrux.normal_eq_zero_of_forall_mem_perp (crux : SixThreeCrux)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (label : Fin 6) (normal : Fin 3 → ℝ)
    (hperp : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design), label ∈ triple →
      normal ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple) = 0) : normal = 0 := by
  by_contra hne
  have hspan : crux.HasPositiveSpan := crux.hasPositiveSpan
  obtain ⟨multiplier, hassembly, hnonneg, hmulSum, hcommute⟩ :=
    crux.exists_multiplier_package htight
  have hfloorCrux : ∀ c, 0 < chartLevel (chartPointOfDesign crux.design) c :=
    crux.weight_add_value_pos_of_tightDir htight
  obtain ⟨σ, hσ⟩ := crux.exists_slideWeightDirection hfloorCrux label normal
  set design := crux.design with hdesign
  set point := chartPointOfDesign design with hpoint
  set family := chartArgmaxFamily point with hfamily
  set frame := scaledAtomRows design with hframe
  have hparseval : frameᵀ * frame = 1 := transpose_mul_scaledAtomRows design
  have hchart : point.chart = frame * frameᵀ := rfl
  have hcommuteBlock : point.chart * chartAssemblyMatrix family multiplier tightDir
      = chartAssemblyMatrix family multiplier tightDir * point.chart := hcommute
  have hfloor : ∀ c, 0 < chartLevel point c := hfloorCrux
  -- the data of the atom chart
  let n : Finset (Fin 6) → Fin 3 → ℝ := fun T => frameᵀ *ᵥ tightDir T
  have hn : ∀ T, n T = frameᵀ *ᵥ tightDir T := fun _ => rfl
  have hperpN : ∀ C ∈ family, label ∈ C → normal ⬝ᵥ n C = 0 := hperp
  -- the slide is flat on each argmax triple
  have hcritical : ∀ T ∈ family,
      frozenGradient (chartAtom point frame) (chartLevel point) n T (slideMotion label normal) σ
        = 0 :=
    fun T hT => frozenGradient_slideMotion_eq_zero (chartAtom point frame) (chartLevel point) n
      (hσ (n T)) (hperpN T hT)
  set motion : Matrix (Fin 6) (Fin 6) ℝ :=
    motionRows point frame (slideMotion label normal) σ * frameᵀ with hmotion
  have hflat : ∀ T ∈ family,
      chartFlatFunctional point.chart (frameMotionSkew point.chart motion) σ (tightDir T) = 0 :=
    fun T hT => by
      rw [hmotion, chartFlatFunctional_motionRows_eq_frozenGradient point hchart hparseval hfloor
        (htight T hT) (hn T) (slideMotion label normal) σ]
      exact hcritical T hT
  -- the weight direction has the sum zero
  have hsigma : ∑ c, σ c = 0 := by
    have hrelation := sum_multiplier_chartFlatFunctional_eq_zero family multiplier tightDir
      hcommuteBlock (frameMotionSkew point.chart motion)
    have henergy := sum_multiplier_mul_blockEnergy_eq hassembly σ
    have hzero : ∑ T ∈ family, multiplier T
        * chartFlatFunctional point.chart (frameMotionSkew point.chart motion) σ (tightDir T)
        = 0 :=
      Finset.sum_eq_zero fun T hT => by rw [hflat T hT, mul_zero]
    have hsplit : ∑ T ∈ family, multiplier T
          * chartFlatFunctional point.chart (frameMotionSkew point.chart motion) σ (tightDir T)
        = ∑ T ∈ family, multiplier T
            * chartFlatFunctional point.chart (frameMotionSkew point.chart motion) 0 (tightDir T)
          - ∑ T ∈ family, multiplier T * ∑ c, σ c * tightDir T c ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [chartFlatFunctional_eq_zero_weight_sub]
      ring
    rw [hsplit, hrelation, henergy] at hzero
    linarith
  -- the test vectors of the fixed normals
  have hexists : ∀ T ∈ family, ∃ testVec : Fin 6 → ℝ,
      (∀ atomIndex, atomIndex ∉ T → testVec atomIndex = 0)
        ∧ point.chart *ᵥ testVec
          = point.chart *ᵥ (motionImage point.chart motion (tightDir T)
            - motionCoImage point.chart motion (tightDir T)) :=
    fun T hT => crux.exists_testVec_chart_mulVec_eq htight hT _
  choose! testVec htestSupport htestChart using hexists
  -- the Gordan descent theorem: a negative average for EACH multiplier with the package
  refine crux.false_of_forall_packageMultiplier_neg_average_of_slope_nonpos
    (frameMotionSkew_transpose point.isSymmetric motion) hsigma htight htestSupport
    (fun T hT => (hflat T hT).le) fun μ hassemblyμ hnonnegμ hmulSumμ hcommuteμ _ => ?_
  have hcommuteBlockμ : point.chart * chartAssemblyMatrix family μ tightDir
      = chartAssemblyMatrix family μ tightDir * point.chart := hcommuteμ
  have hstatμ : ∀ (c : Fin 6) (z : Fin 3 → ℝ),
      z ⬝ᵥ CountSix.atomNormal family n μ c *ᵥ chartAtom point frame c
        = chartLevel point c * (z ⬝ᵥ CountSix.normalSum family n μ *ᵥ chartAtom point frame c) :=
    fun c z => dotProduct_atomNormal_mulVec_chartAtom point hchart hparseval htight
      hcommuteBlockμ hn c z
  -- the assembly quadric of the multiplier is positive at the direction of the slide
  have hposμ : 0 < normal ⬝ᵥ normalSum family n μ *ᵥ normal :=
    dotProduct_normalSum_mulVec_pos family n μ hnonnegμ
      (fun v hv => hspan tightDir μ htight hassemblyμ hnonnegμ hmulSumμ hcommuteμ v hv) hne
  -- the frozen form of the slide
  have hvalue : frozenWeightForm (chartAtom point frame) (chartLevel point) family n μ
        (slideMotion label normal) σ
      = -(chartLevel point label * (normal ⬝ᵥ normalSum family n μ *ᵥ normal)) :=
    frozenWeightForm_slideMotion (chartAtom point frame) (chartLevel point) family n μ
      (hfloor label).ne' hstatμ hperpN σ
  -- the average is at most the frozen form of the multiplier `μ`
  have hblock : ∀ T ∈ family, μ T
        * straightSecondCoefficient point (frameMotionSkew point.chart motion) σ (tightDir T)
          (testVec T)
      ≤ μ T * ∑ c, (tightCoeff (chartLevel point) T c
            * (slideMotion label normal c ⬝ᵥ n T
              - σ c / (2 * chartLevel point c) * (chartAtom point frame c ⬝ᵥ n T)) ^ 2
          - 2 * σ c * (chartAtom point frame c ⬝ᵥ n T) * (slideMotion label normal c ⬝ᵥ n T))
        + 2 * (μ T * ((point.chart *ᵥ motionImage point.chart motion (tightDir T))
          ⬝ᵥ motionCoImage point.chart motion (tightDir T))) := by
    intro T hT
    have hone := mul_le_mul_of_nonneg_left
      (straightSecondCoefficient_motionRows_le point hchart hparseval hfloor (htight T hT) (hn T)
        (slideMotion label normal) σ (htestSupport T hT)
        (by rw [htestChart T hT, Matrix.mulVec_sub]))
      (hnonnegμ T hT)
    rw [← hmotion] at hone
    linarith
  have hcorrection := sum_multiplier_chart_motionImage_dotProduct_motionCoImage_eq_zero point
    family μ tightDir hcommuteBlockμ motion
  have hfrozen := sum_nu_blockBound_eq_frozenWeightForm (chartAtom point frame) (chartLevel point)
    family n μ hstatμ (slideMotion label normal) σ
  have hprod : 0 < chartLevel point label * (normal ⬝ᵥ normalSum family n μ *ᵥ normal) :=
    mul_pos (hfloor label) hposμ
  refine lt_of_le_of_lt (Finset.sum_le_sum hblock) ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hcorrection, hfrozen, hvalue]
  linarith

/-! ## The degree law at each count -/

/-- **EACH LABEL OF A CRUX IS IN THREE ARGMAX TRIPLES OR MORE.**  Two tight vectors or less have a
common orthogonal vector that is not zero, against the slide law.  The statement has no hypothesis
on the number of the argmax triples. -/
theorem SixThreeCrux.three_le_card_filter_mem (crux : SixThreeCrux) (label : Fin 6) :
    3 ≤ ((chartArgmaxFamily (chartPointOfDesign crux.design)).filter
      fun triple => label ∈ triple).card := by
  obtain ⟨tightDir, -, htight, -⟩ := crux.exists_tightSelection_assembly_annihilator
  by_contra hlt
  let system : Matrix {T // T ∈ (chartArgmaxFamily (chartPointOfDesign crux.design)).filter
      fun triple => label ∈ triple} (Fin 3) ℝ :=
    Matrix.of fun T column => ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir T.1) column
  have hker : LinearMap.ker system.mulVecLin ≠ ⊥ := by
    refine LinearMap.ker_ne_bot_of_finrank_lt ?_
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe, Fintype.card_fin]
    omega
  obtain ⟨normal, hmem, hnormal⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hzero : system *ᵥ normal = 0 := LinearMap.mem_ker.mp hmem
  refine hnormal (crux.normal_eq_zero_of_forall_mem_perp htight label normal
    fun triple hT hmemT => ?_)
  have hentry : (system *ᵥ normal) ⟨triple, Finset.mem_filter.mpr ⟨hT, hmemT⟩⟩ = 0 := by
    rw [hzero]
    rfl
  rw [dotProduct_comm]
  exact hentry

/-- **EACH LABEL OF A CRUX IS OUT OF THREE ARGMAX TRIPLES OR MORE.**  With `d_c` the number of the
argmax triples that hold the label and `k` the number of the argmax triples: `d_c + 3 ≤ k`.  The
level flip of a crux is a crux with the complement family (`Gtz.levelFlipCrux`), and the label is
in the complement of a triple exactly when it is not in the triple. -/
theorem SixThreeCrux.card_filter_mem_add_three_le_card (crux : SixThreeCrux) (label : Fin 6) :
    ((chartArgmaxFamily (chartPointOfDesign crux.design)).filter
        fun triple => label ∈ triple).card + 3
      ≤ (chartArgmaxFamily (chartPointOfDesign crux.design)).card := by
  have hflip := (levelFlipCrux crux).three_le_card_filter_mem label
  rw [crux.card_filter_mem_chartArgmaxFamily_levelFlipCrux label] at hflip
  omega

/-- **THE DEGREE LAW AT EACH COUNT.**  With `d_c` the number of the argmax triples that hold the
label `c` and `k` the number of the argmax triples of a crux: `3 ≤ d_c` and `d_c + 3 ≤ k`. -/
theorem SixThreeCrux.three_le_card_filter_mem_and_add_three_le_card (crux : SixThreeCrux)
    (label : Fin 6) :
    3 ≤ ((chartArgmaxFamily (chartPointOfDesign crux.design)).filter
        fun triple => label ∈ triple).card
      ∧ ((chartArgmaxFamily (chartPointOfDesign crux.design)).filter
          fun triple => label ∈ triple).card + 3
        ≤ (chartArgmaxFamily (chartPointOfDesign crux.design)).card :=
  ⟨crux.three_le_card_filter_mem label, crux.card_filter_mem_add_three_le_card label⟩

/-- **THE DEGREES OF A COUNT-EIGHT CRUX, FROM THE SLIDE LAW.**  Each label of a crux with eight
argmax triples is in three to five argmax triples.  The kernel theorem
`Gtz.SixThreeCrux.card_filter_mem_of_card_eq_eight` has the range two to six. -/
theorem SixThreeCrux.card_filter_mem_of_card_eq_eight_of_slide (crux : SixThreeCrux)
    (height : (chartArgmaxFamily (chartPointOfDesign crux.design)).card = 8) (label : Fin 6) :
    3 ≤ ((chartArgmaxFamily (chartPointOfDesign crux.design)).filter
        fun triple => label ∈ triple).card
      ∧ ((chartArgmaxFamily (chartPointOfDesign crux.design)).filter
        fun triple => label ∈ triple).card ≤ 5 := by
  have hupper := crux.card_filter_mem_add_three_le_card label
  exact ⟨crux.three_le_card_filter_mem label, by omega⟩

/-- **THE DEGREES OF A COUNT-NINE CRUX, FROM THE SLIDE LAW.**  Each label of a crux with nine argmax
triples is in three to six argmax triples. -/
theorem SixThreeCrux.card_filter_mem_of_card_eq_nine_of_slide (crux : SixThreeCrux)
    (hnine : (chartArgmaxFamily (chartPointOfDesign crux.design)).card = 9) (label : Fin 6) :
    3 ≤ ((chartArgmaxFamily (chartPointOfDesign crux.design)).filter
        fun triple => label ∈ triple).card
      ∧ ((chartArgmaxFamily (chartPointOfDesign crux.design)).filter
        fun triple => label ∈ triple).card ≤ 6 := by
  have hupper := crux.card_filter_mem_add_three_le_card label
  exact ⟨crux.three_le_card_filter_mem label, by omega⟩

end Gtz
