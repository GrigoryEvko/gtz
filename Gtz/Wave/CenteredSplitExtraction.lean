/-
# Extracting a nonzero centered split direction

For two atoms approaching one merged atom, radial relative motion belongs to
the common base motion.  The genuine split coordinate is the component of
their difference orthogonal to the moving center.  If that component is
nonzero at every finite stage and tends to zero, normalize it and pass to a
subsequence on the compact unit sphere.  The limit is a nonzero unit velocity
orthogonal to the limiting merged atom.
-/
import Gtz.Wave.ChartSecantTangent
import Gtz.Wave.WeightedSplitCentering

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix Filter Topology

/-- The component of `difference` orthogonal to `center`. -/
noncomputable def centeredSplitVector
    (center difference : Fin 3 → ℝ) : Fin 3 → ℝ :=
  difference - ((center ⬝ᵥ difference) / (center ⬝ᵥ center)) • center

/-- The Euclidean size of the centered split component. -/
noncomputable def centeredSplitScale
    (center difference : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (centeredSplitVector center difference ⬝ᵥ
    centeredSplitVector center difference)

/-- Its normalized direction. -/
noncomputable def centeredSplitDirection
    (center difference : Fin 3 → ℝ) : Fin 3 → ℝ :=
  unitize (centeredSplitVector center difference)

/-- The centered split component is orthogonal to the center. -/
theorem dot_centeredSplitVector_eq_zero
    {center difference : Fin 3 → ℝ} (hcenter : center ≠ 0) :
    center ⬝ᵥ centeredSplitVector center difference = 0 := by
  have hnorm : center ⬝ᵥ center ≠ 0 :=
    ne_of_gt (dotProduct_self_pos hcenter)
  rw [centeredSplitVector, dotProduct_sub, dotProduct_smul]
  simp only [smul_eq_mul]
  field_simp [hnorm]
  ring

/-- A nonzero centered component has positive scale. -/
theorem centeredSplitScale_pos
    {center difference : Fin 3 → ℝ}
    (hnonzero : centeredSplitVector center difference ≠ 0) :
    0 < centeredSplitScale center difference := by
  exact Real.sqrt_pos.mpr (dotProduct_self_pos hnonzero)

/-- The centered vector is its scale times its normalized direction. -/
theorem centeredSplitVector_eq_scale_smul_direction
    {center difference : Fin 3 → ℝ}
    (hnonzero : centeredSplitVector center difference ≠ 0) :
    centeredSplitVector center difference
      = centeredSplitScale center difference •
          centeredSplitDirection center difference := by
  have hsqrt : Real.sqrt
      (centeredSplitVector center difference ⬝ᵥ
        centeredSplitVector center difference) ≠ 0 :=
    ne_of_gt (centeredSplitScale_pos hnonzero)
  rw [centeredSplitScale, centeredSplitDirection, unitize, smul_smul,
    mul_inv_cancel₀ hsqrt, one_smul]

/-- **A NONPARALLEL POSITIVE-WEIGHT PAIR HAS NONZERO CENTERED SPLIT.**

The center is the weighted mean.  If the difference had no transverse part,
both atoms would be scalar multiples of that center and hence of each other. -/
theorem centeredSplitVector_mergedAtom_sub_ne_zero
    {leftWeight rightWeight : ℝ} {left right : Fin 3 → ℝ}
    (hleftWeight : 0 < leftWeight) (hrightWeight : 0 < rightWeight)
    (hleftNe : left ≠ 0)
    (hnonparallel : ∀ ratio : ℝ, right ≠ ratio • left) :
    centeredSplitVector
      (mergedAtom leftWeight rightWeight left right) (left - right) ≠ 0 := by
  let center := mergedAtom leftWeight rightWeight left right
  let coefficient : ℝ :=
    (center ⬝ᵥ (left - right)) / (center ⬝ᵥ center)
  intro hzero
  have hdifference : left - right = coefficient • center := by
    change (left - right) - coefficient • center = 0 at hzero
    exact sub_eq_zero.mp hzero
  let leftRatio := rightWeight / (leftWeight + rightWeight)
  let rightRatio := leftWeight / (leftWeight + rightWeight)
  have hleftCentered : left - center = leftRatio • (left - right) := by
    exact sub_mergedAtom_eq_right_ratio_smul_sub
      left right hleftWeight hrightWeight
  have hrightCentered : right - center = -rightRatio • (left - right) := by
    exact sub_mergedAtom_eq_neg_left_ratio_smul_sub
      left right hleftWeight hrightWeight
  have hleftEq : left = (1 + leftRatio * coefficient) • center := by
    calc
      left = center + (left - center) := by abel
      _ = center + leftRatio • (left - right) := by rw [hleftCentered]
      _ = center + leftRatio • (coefficient • center) := by rw [hdifference]
      _ = (1 + leftRatio * coefficient) • center := by
        rw [smul_smul, add_smul, one_smul]
  have hrightEq : right = (1 - rightRatio * coefficient) • center := by
    calc
      right = center + (right - center) := by abel
      _ = center + (-rightRatio) • (left - right) := by rw [hrightCentered]
      _ = center + (-rightRatio) • (coefficient • center) := by rw [hdifference]
      _ = (1 - rightRatio * coefficient) • center := by module
  have hleftCoefficient : 1 + leftRatio * coefficient ≠ 0 := by
    intro hcoefficient
    apply hleftNe
    rw [hleftEq, hcoefficient, zero_smul]
  let ratio := (1 - rightRatio * coefficient) /
    (1 + leftRatio * coefficient)
  apply hnonparallel ratio
  rw [hleftEq, hrightEq, smul_smul]
  congr 1
  dsimp only [ratio]
  have hdenominator : 1 + coefficient * leftRatio ≠ 0 := by
    simpa only [mul_comm coefficient leftRatio] using hleftCoefficient
  field_simp [hdenominator]

/-- Dot products preserve sequential limits in finite dimensions. -/
theorem Tendsto.dotProduct_finThree
    {left right : ℕ → Fin 3 → ℝ} {leftLimit rightLimit : Fin 3 → ℝ}
    (hleft : Tendsto left atTop (nhds leftLimit))
    (hright : Tendsto right atTop (nhds rightLimit)) :
    Tendsto (fun n => left n ⬝ᵥ right n) atTop
      (nhds (leftLimit ⬝ᵥ rightLimit)) := by
  have hcontinuous : Continuous
      (fun pair : (Fin 3 → ℝ) × (Fin 3 → ℝ) => pair.1 ⬝ᵥ pair.2) :=
    continuous_fst.dotProduct continuous_snd
  exact (hcontinuous.tendsto (leftLimit, rightLimit)).comp
    (hleft.prodMk_nhds hright)

/-- If the center converges to a nonzero vector and the raw difference tends
to zero, the centered split component tends to zero. -/
theorem tendsto_centeredSplitVector_zero
    {center difference : ℕ → Fin 3 → ℝ} {centerLimit : Fin 3 → ℝ}
    (hcenter : Tendsto center atTop (nhds centerLimit))
    (hcenterLimit : centerLimit ≠ 0)
    (hdifference : Tendsto difference atTop (nhds 0)) :
    Tendsto (fun n => centeredSplitVector (center n) (difference n)) atTop
      (nhds 0) := by
  have hnumerator : Tendsto (fun n => center n ⬝ᵥ difference n) atTop
      (nhds 0) := by
    simpa only [dotProduct_zero] using
      Gtz.Tendsto.dotProduct_finThree hcenter hdifference
  have hdenominator : Tendsto (fun n => center n ⬝ᵥ center n) atTop
      (nhds (centerLimit ⬝ᵥ centerLimit)) :=
    Gtz.Tendsto.dotProduct_finThree hcenter hcenter
  have hdenominatorNe : centerLimit ⬝ᵥ centerLimit ≠ 0 :=
    ne_of_gt (dotProduct_self_pos hcenterLimit)
  have hratio : Tendsto
      (fun n => (center n ⬝ᵥ difference n) / (center n ⬝ᵥ center n))
      atTop (nhds 0) := by
    change Tendsto
      ((fun n => center n ⬝ᵥ difference n) /
        (fun n => center n ⬝ᵥ center n)) atTop (nhds 0)
    simpa only [zero_div] using hnumerator.div hdenominator hdenominatorNe
  have hradial : Tendsto
      (fun n => ((center n ⬝ᵥ difference n) / (center n ⬝ᵥ center n))
        • center n) atTop (nhds 0) := by
    simpa only [zero_smul] using hratio.smul hcenter
  simpa only [centeredSplitVector, sub_zero] using hdifference.sub hradial

/-- **A COLLAPSING NONRADIAL PAIR HAS A LIVE CENTERED SUBSEQUENTIAL GERM.** -/
theorem exists_centeredSplitDirection_subseq
    {center difference : ℕ → Fin 3 → ℝ} {centerLimit : Fin 3 → ℝ}
    (hcenter : Tendsto center atTop (nhds centerLimit))
    (hcenterNe : ∀ n, center n ≠ 0)
    (hcenterLimit : centerLimit ≠ 0)
    (hdifference : Tendsto difference atTop (nhds 0))
    (hsplitNonzero : ∀ n, centeredSplitVector (center n) (difference n) ≠ 0) :
    ∃ (subseq : ℕ → ℕ) (velocity : Fin 3 → ℝ),
      StrictMono subseq
        ∧ Tendsto (fun n => centeredSplitDirection
            (center (subseq n)) (difference (subseq n))) atTop (nhds velocity)
        ∧ velocity ⬝ᵥ velocity = 1
        ∧ centerLimit ⬝ᵥ velocity = 0
        ∧ (∀ n, 0 < centeredSplitScale
            (center (subseq n)) (difference (subseq n)))
        ∧ Tendsto (fun n => centeredSplitScale
            (center (subseq n)) (difference (subseq n))) atTop (nhds 0)
        ∧ (∀ n, centeredSplitVector
            (center (subseq n)) (difference (subseq n))
              = centeredSplitScale (center (subseq n)) (difference (subseq n)) •
                  centeredSplitDirection (center (subseq n)) (difference (subseq n))) := by
  let splitVector : ℕ → Fin 3 → ℝ := fun n =>
    centeredSplitVector (center n) (difference n)
  let splitDirection : ℕ → Fin 3 → ℝ := fun n =>
    centeredSplitDirection (center n) (difference n)
  have hsplitUnit : ∀ n, splitDirection n ⬝ᵥ splitDirection n = 1 := by
    intro n
    exact unitize_dotProduct_self (hsplitNonzero n)
  obtain ⟨velocity, hvelocityUnit, subseq, hsubseq, hdirection⟩ :=
    isCompact_unitDotSphere.tendsto_subseq (x := splitDirection) hsplitUnit
  have hcenterSubseq : Tendsto (center ∘ subseq) atTop (nhds centerLimit) :=
    hcenter.comp hsubseq.tendsto_atTop
  have hsplitVectorZero : Tendsto splitVector atTop (nhds 0) :=
    tendsto_centeredSplitVector_zero hcenter hcenterLimit hdifference
  have hsplitVectorSubseq : Tendsto (splitVector ∘ subseq) atTop (nhds 0) :=
    hsplitVectorZero.comp hsubseq.tendsto_atTop
  have hscale : Tendsto
      (fun n => centeredSplitScale (center (subseq n)) (difference (subseq n)))
      atTop (nhds 0) := by
    have hnorm : Tendsto
        (fun n => splitVector (subseq n) ⬝ᵥ splitVector (subseq n)) atTop
        (nhds 0) := by
      simpa only [Function.comp_apply, dotProduct_zero] using
        Gtz.Tendsto.dotProduct_finThree
          hsplitVectorSubseq hsplitVectorSubseq
    simpa only [centeredSplitScale, splitVector, Real.sqrt_zero] using hnorm.sqrt
  have hperpSeq : ∀ n,
      center (subseq n) ⬝ᵥ splitDirection (subseq n) = 0 := by
    intro n
    dsimp only [splitDirection, centeredSplitDirection]
    rw [dotProduct_unitize,
      dot_centeredSplitVector_eq_zero (hcenterNe (subseq n)), mul_zero]
  have hperpLimit : centerLimit ⬝ᵥ velocity = 0 := by
    have hdotLimit := Gtz.Tendsto.dotProduct_finThree
      hcenterSubseq hdirection
    have hzero : Tendsto
        (fun n => center (subseq n) ⬝ᵥ splitDirection (subseq n)) atTop
        (nhds 0) := by
      simpa only [hperpSeq] using tendsto_const_nhds
    exact tendsto_nhds_unique hdotLimit hzero
  refine ⟨subseq, velocity, hsubseq, ?_, hvelocityUnit, hperpLimit,
    fun n => centeredSplitScale_pos (hsplitNonzero (subseq n)), hscale, fun n => ?_⟩
  · simpa [splitDirection, Function.comp_def] using hdirection
  · exact centeredSplitVector_eq_scale_smul_direction
      (hsplitNonzero (subseq n))

end Gtz
