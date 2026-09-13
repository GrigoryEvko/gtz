import Gtz.Wave.SpikedPlaneCertificate
import Gtz.Wave.SignatureMoments
import Gtz.LinAlg.PsdKit
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.BigOperators

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

/-!
# The planar pigeonholes: a balanced set on the circle has a pair at `120` degrees

A finite set of unit vectors of the plane, with positive weights and a zero weighted total,
holds two vectors at an angle of at least `120` degrees.  The equilateral triangle attains the
bound.  This module lands that pigeonhole and its two readings on the deflated plane of a pivot.

**The mechanism.**  Fix one vector of the set as the base and read every other vector by its
angle against the base, in `(-π, π]`.  If some angle is `120` degrees or more in magnitude, the
base and that vector are the pair.  Else every angle lies strictly inside the open arc of
half-width `120` degrees around the base.  The largest angle and the smallest angle then differ
by less than `240` degrees.  If they differ by `120` degrees or more, the two extremal vectors
are the pair.  Else the whole set lies in an arc of width below `120` degrees, so every vector
reads more than one half against the midpoint direction of that arc, and the weighted total
reads positive against that direction.  That contradicts the balance.

**The two readings at a pivot.**  The projected atoms of the other slots of a rank-three frame
at a pivot are a planar Parseval frame, `Gtz.sum_erase_projectedAtom_frame`, and the kernel
spike is a dependency of them, `Gtz.sum_erase_kernelSpike_smul_projectedAtom`.  The doubled
angles of a planar Parseval frame balance with the squared lengths as weights, so some pair of
projected lines meets at an angle of at least `60` degrees: the projected Gram entry squares to
at most a quarter of the product of the two projected lengths squared.  In the pivot gauge,
where every spike is nonnegative, the spike dependency balances with the spikes as weights, so
some pair of the spike support is obtuse at `120` degrees or more.  Both bounds are tight at
three directions at `120` degrees, which is the projected picture of the tie of type C at its
heavy pivot.  At the regular pentagon, the icosahedron at any pivot, the best pair reads
`cos 72 = 0.309` and the worst `cos 144 = -0.809`, strictly inside both bounds.

**The coordinates.**  The tree reads the plane orthogonal to a unit pivot vector through the
plane coordinates `Gtz.planeCoord` of `Gtz.Wave.SignatureMoments`, whose isometry is
`Gtz.planeCoord_dot` and whose lift law is `Gtz.planeLift_dot`.  The tree used them only at an
isolated slot, where the pivot atom is a unit vector.  This module normalizes the pivot atom to
its unit axis and reads the projected atoms of ANY pivot of nonzero Gram diagonal through the
same coordinates.  The result is a `Gtz.PlaneParseval` frame on the slots, with the pivot slot
at the zero row, the projected Gram as its Gram, and the kernel spike as its dependency.  So
every plane theorem of the tree now applies at every pivot.

## What the measurements decided

At the icosahedron with scale `W/6` for every `W` in `[0.78, 1]` the five acute pairs at a
pivot extend and no obtuse pair extends, so an obtuse pair is not by itself a pair that extends
(2026-09-13, 256 bits).  At the exact blocked refuter `Gtz.argmaxRefuterFrame` every pair that
extends is obtuse.  The two pigeonholes supply the two ends of that range, and neither is a
selector.

## PROVED here (no `sorry`, no `axiom`, no `native_decide`)

* `Gtz.half_le_cos_of_abs_le_pi_div_three`, `Gtz.cos_le_neg_half_of_mem_Icc` — the two
  values of the cosine that the argument uses.
* `Gtz.planarReading`, `Gtz.relativeAngle`, `Gtz.cos_relativeAngle`, `Gtz.sin_relativeAngle`,
  `Gtz.planarReading_eq_cos_sub` — the planar reading of two unit complex numbers is the
  cosine of their angle difference.
* `Gtz.exists_pair_planarReading_le_neg_half` — **THE CIRCLE PIGEONHOLE.**
* `Gtz.exists_pair_planarReading_le_neg_half_mul_norm` — the same for nonzero vectors.
* `Gtz.exists_pair_sq_planarReading_le_quarter` — **THE DOUBLED PIGEONHOLE.**
* `Gtz.mercedesDirection` and its three laws — **THE EQUALITY CASE.**
* `Gtz.planeRowToC`, `Gtz.exists_obtuse_pair_of_dependency`,
  `Gtz.exists_pair_dot_sq_le_quarter_of_doubled`,
  `Gtz.PlaneParseval.exists_pair_dot_sq_le_quarter` — the two pigeonholes on plane rows.
* `Gtz.exists_nonzero_dotProduct_eq_zero`, `Gtz.unitAxis` and its laws,
  `Gtz.planeCoord_sum_smul` — the frame of the plane of a pivot.
* `Gtz.exists_pivotPlaneParseval` — **THE PLANE FRAME OF A PIVOT IS A PLANE PARSEVAL.**
* `Gtz.exists_obtuse_projected_pair` — **THE OBTUSE PAIR AT A PIVOT**, in the pivot gauge.
* `Gtz.exists_projected_pair_gram_sq_le_quarter` — **THE MOST ORTHOGONAL PAIR AT A PIVOT.**
-/

namespace Gtz

open Matrix
open scoped Real

/-! ## Layer 0 — two values of the cosine -/

/-- The cosine is at least one half on the closed arc of half-width `π / 3` around zero. -/
theorem half_le_cos_of_abs_le_pi_div_three {x : ℝ} (hx : |x| ≤ π / 3) :
    1 / 2 ≤ Real.cos x := by
  rw [← Real.cos_abs, ← Real.cos_pi_div_three]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg x) (by linarith [Real.pi_pos]) hx

/-- The cosine is at most minus one half on the closed arc from `2 π / 3` to `4 π / 3`. -/
theorem cos_le_neg_half_of_mem_Icc {x : ℝ} (hlow : 2 * π / 3 ≤ x) (hhigh : x ≤ 4 * π / 3) :
    Real.cos x ≤ -1 / 2 := by
  have hshift : Real.cos x = -Real.cos (x - π) := by rw [Real.cos_sub_pi, neg_neg]
  have hhalf : 1 / 2 ≤ Real.cos (x - π) :=
    half_le_cos_of_abs_le_pi_div_three (abs_le.mpr ⟨by linarith, by linarith⟩)
  rw [hshift]
  linarith

/-! ## Layer 1 — the planar reading and the relative angle -/

/-- The PLANAR READING of two complex numbers: the real inner product of the plane. -/
def planarReading (z w : ℂ) : ℝ := z.re * w.re + z.im * w.im

/-- The planar reading is symmetric. -/
theorem planarReading_comm (z w : ℂ) : planarReading z w = planarReading w z := by
  simp only [planarReading]
  ring

/-- The planar reading of a number against itself is its squared norm. -/
theorem planarReading_self (z : ℂ) : planarReading z z = ‖z‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  rfl

/-- **THE DOUBLED READING LAW.**  The planar reading of two squares is twice the square of the
reading minus the product of the squared norms.  This is `Gtz.planeDouble_dot` on complex
numbers. -/
theorem planarReading_sq_sq (z w : ℂ) :
    planarReading (z ^ 2) (w ^ 2) = 2 * planarReading z w ^ 2 - ‖z‖ ^ 2 * ‖w‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [planarReading, sq, Complex.mul_re, Complex.mul_im]
  ring

/-- The RELATIVE ANGLE of a complex number against a base: the argument of the number times the
conjugate of the base, in `(-π, π]`. -/
noncomputable def relativeAngle (base z : ℂ) : ℝ := Complex.arg (z * (starRingEnd ℂ) base)

/-- The relative angle is above `-π`. -/
theorem neg_pi_lt_relativeAngle (base z : ℂ) : -π < relativeAngle base z :=
  Complex.neg_pi_lt_arg _

/-- The relative angle is at most `π`. -/
theorem relativeAngle_le_pi (base z : ℂ) : relativeAngle base z ≤ π :=
  Complex.arg_le_pi _

/-- The norm of a number times a conjugate is the product of the two norms. -/
theorem norm_mul_conj (base z : ℂ) : ‖z * (starRingEnd ℂ) base‖ = ‖z‖ * ‖base‖ := by
  rw [Complex.norm_mul, Complex.norm_conj]

/-- At a unit base and a unit number, the cosine of the relative angle is the planar reading of
the base against the number. -/
theorem cos_relativeAngle {base z : ℂ} (hbase : ‖base‖ = 1) (hz : ‖z‖ = 1) :
    Real.cos (relativeAngle base z) = planarReading base z := by
  have hnorm : ‖z * (starRingEnd ℂ) base‖ = 1 := by rw [norm_mul_conj, hbase, hz, one_mul]
  have hne : z * (starRingEnd ℂ) base ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  unfold relativeAngle
  rw [Complex.cos_arg hne, hnorm, div_one]
  simp only [planarReading, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- At a unit base and a unit number, the sine of the relative angle is the planar reading of
the quarter turn of the base against the number. -/
theorem sin_relativeAngle {base z : ℂ} (hbase : ‖base‖ = 1) (hz : ‖z‖ = 1) :
    Real.sin (relativeAngle base z) = base.re * z.im - base.im * z.re := by
  have hnorm : ‖z * (starRingEnd ℂ) base‖ = 1 := by rw [norm_mul_conj, hbase, hz, one_mul]
  unfold relativeAngle
  rw [Complex.sin_arg, hnorm, div_one]
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- The relative angle of a unit base against itself is zero. -/
theorem relativeAngle_self {base : ℂ} (hbase : ‖base‖ = 1) : relativeAngle base base = 0 := by
  unfold relativeAngle
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hbase, one_pow, Complex.ofReal_one,
    Complex.arg_one]

/-- **THE READING OF A PAIR IS THE COSINE OF THE ANGLE DIFFERENCE**, at a unit base and two
unit numbers. -/
theorem planarReading_eq_cos_sub {base z w : ℂ} (hbase : ‖base‖ = 1) (hz : ‖z‖ = 1)
    (hw : ‖w‖ = 1) :
    planarReading z w = Real.cos (relativeAngle base w - relativeAngle base z) := by
  rw [Real.cos_sub, cos_relativeAngle hbase hw, cos_relativeAngle hbase hz,
    sin_relativeAngle hbase hw, sin_relativeAngle hbase hz]
  have hunit : base.re * base.re + base.im * base.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hbase, one_pow]
  simp only [planarReading]
  linear_combination (-(z.re * w.re + z.im * w.im)) * hunit

/-! ## Layer 2 — the circle pigeonhole -/

/-- **THE CIRCLE PIGEONHOLE.**  Unit complex numbers with positive weights and a zero weighted
total hold a pair whose planar reading is at most `-1/2`: an angle of at least `120` degrees.
The three directions at `120` degrees attain the bound. -/
theorem exists_pair_planarReading_le_neg_half {ι : Type*} {s : Finset ι} {u : ι → ℂ}
    {w : ι → ℝ} (hs : s.Nonempty) (hu : ∀ i ∈ s, ‖u i‖ = 1) (hw : ∀ i ∈ s, 0 < w i)
    (hbal : ∑ i ∈ s, (w i : ℂ) * u i = 0) :
    ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ planarReading (u i) (u j) ≤ -1 / 2 := by
  classical
  obtain ⟨base, hbase⟩ := hs
  have hbaseUnit := hu base hbase
  have hread : ∀ i ∈ s, ∀ j ∈ s, planarReading (u i) (u j)
      = Real.cos (relativeAngle (u base) (u j) - relativeAngle (u base) (u i)) :=
    fun i hi j hj => planarReading_eq_cos_sub hbaseUnit (hu i hi) (hu j hj)
  have hangleBase : relativeAngle (u base) (u base) = 0 := relativeAngle_self hbaseUnit
  -- the balance in the two real coordinates of the relative frame
  have hbalRel : ∑ j ∈ s, (w j : ℂ) * (u j * (starRingEnd ℂ) (u base)) = 0 := by
    have hfactor : ∑ j ∈ s, (w j : ℂ) * (u j * (starRingEnd ℂ) (u base))
        = (∑ j ∈ s, (w j : ℂ) * u j) * (starRingEnd ℂ) (u base) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hfactor, hbal, zero_mul]
  have hre : ∑ j ∈ s, w j * Real.cos (relativeAngle (u base) (u j)) = 0 := by
    have h := congrArg Complex.re hbalRel
    rw [Complex.re_sum, Complex.zero_re] at h
    rw [← h]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [cos_relativeAngle hbaseUnit (hu j hj), Complex.re_ofReal_mul]
    simp only [planarReading, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have him : ∑ j ∈ s, w j * Real.sin (relativeAngle (u base) (u j)) = 0 := by
    have h := congrArg Complex.im hbalRel
    rw [Complex.im_sum, Complex.zero_im] at h
    rw [← h]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [sin_relativeAngle hbaseUnit (hu j hj), Complex.im_ofReal_mul]
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  by_cases hfar : ∃ j ∈ s, Real.cos (relativeAngle (u base) (u j)) ≤ -1 / 2
  · obtain ⟨j, hj, hcj⟩ := hfar
    refine ⟨base, hbase, j, hj, ?_, ?_⟩
    · rintro rfl
      rw [hangleBase, Real.cos_zero] at hcj
      norm_num at hcj
    · rw [hread base hbase j hj, hangleBase, sub_zero]
      exact hcj
  · push Not at hfar
    have hbound : ∀ j ∈ s, -(2 * π / 3) < relativeAngle (u base) (u j)
        ∧ relativeAngle (u base) (u j) < 2 * π / 3 := by
      intro j hj
      have hgt := neg_pi_lt_relativeAngle (u base) (u j)
      have hle := relativeAngle_le_pi (u base) (u j)
      have hpi := Real.pi_pos
      constructor
      · by_contra hlow
        push Not at hlow
        have hcos : Real.cos (relativeAngle (u base) (u j)) ≤ -1 / 2 := by
          rw [← Real.cos_neg]
          exact cos_le_neg_half_of_mem_Icc (by linarith) (by linarith)
        linarith [hfar j hj]
      · by_contra hhigh
        push Not at hhigh
        have hcos : Real.cos (relativeAngle (u base) (u j)) ≤ -1 / 2 :=
          cos_le_neg_half_of_mem_Icc hhigh (by linarith)
        linarith [hfar j hj]
    obtain ⟨top, htop, hmax⟩ :=
      Finset.exists_max_image s (fun j => relativeAngle (u base) (u j)) ⟨base, hbase⟩
    obtain ⟨bottom, hbottom, hmin⟩ :=
      Finset.exists_min_image s (fun j => relativeAngle (u base) (u j)) ⟨base, hbase⟩
    have hmax' : ∀ j ∈ s, relativeAngle (u base) (u j) ≤ relativeAngle (u base) (u top) := hmax
    have hmin' : ∀ j ∈ s, relativeAngle (u base) (u bottom) ≤ relativeAngle (u base) (u j) :=
      hmin
    by_cases hwide :
        2 * π / 3 ≤ relativeAngle (u base) (u top) - relativeAngle (u base) (u bottom)
    · refine ⟨bottom, hbottom, top, htop, ?_, ?_⟩
      · rintro rfl
        linarith [Real.pi_pos]
      · rw [hread bottom hbottom top htop]
        exact cos_le_neg_half_of_mem_Icc hwide
          (by linarith [(hbound top htop).2, (hbound bottom hbottom).1])
    · push Not at hwide
      exfalso
      set mid := (relativeAngle (u base) (u top) + relativeAngle (u base) (u bottom)) / 2
        with hmid
      have hcenter : ∀ j ∈ s, 1 / 2 ≤ Real.cos (relativeAngle (u base) (u j) - mid) := by
        intro j hj
        apply half_le_cos_of_abs_le_pi_div_three
        rw [abs_le]
        constructor
        · linarith [hmin' j hj]
        · linarith [hmax' j hj]
      have hsplit : ∀ j ∈ s, w j * Real.cos (relativeAngle (u base) (u j) - mid)
          = Real.cos mid * (w j * Real.cos (relativeAngle (u base) (u j)))
            + Real.sin mid * (w j * Real.sin (relativeAngle (u base) (u j))) := by
        intro j _
        rw [Real.cos_sub]
        ring
      have hzero : ∑ j ∈ s, w j * Real.cos (relativeAngle (u base) (u j) - mid) = 0 := by
        rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum, hre, him]
        ring
      have hpos : 0 < ∑ j ∈ s, w j * Real.cos (relativeAngle (u base) (u j) - mid) :=
        Finset.sum_pos (fun j hj => mul_pos (hw j hj) (by linarith [hcenter j hj]))
          ⟨base, hbase⟩
      linarith

/-- **THE OBTUSE PAIR OF A BALANCED SET.**  Nonzero complex numbers with positive weights and a
zero weighted total hold a pair whose planar reading is at most minus half the product of the
two norms. -/
theorem exists_pair_planarReading_le_neg_half_mul_norm {ι : Type*} {s : Finset ι} {z : ι → ℂ}
    {w : ι → ℝ} (hs : s.Nonempty) (hz : ∀ i ∈ s, z i ≠ 0) (hw : ∀ i ∈ s, 0 < w i)
    (hbal : ∑ i ∈ s, (w i : ℂ) * z i = 0) :
    ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ planarReading (z i) (z j) ≤ -1 / 2 * (‖z i‖ * ‖z j‖) := by
  have hnormPos : ∀ i ∈ s, 0 < ‖z i‖ := fun i hi => norm_pos_iff.mpr (hz i hi)
  have hunit : ∀ i ∈ s, ‖z i / (‖z i‖ : ℂ)‖ = 1 := by
    intro i hi
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hnormPos i hi),
      div_self (ne_of_gt (hnormPos i hi))]
  have hweight : ∀ i ∈ s, 0 < w i * ‖z i‖ := fun i hi => mul_pos (hw i hi) (hnormPos i hi)
  have hbal' : ∑ i ∈ s, ((w i * ‖z i‖ : ℝ) : ℂ) * (z i / (‖z i‖ : ℂ)) = 0 := by
    rw [← hbal]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne : (‖z i‖ : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (hnormPos i hi)
    rw [Complex.ofReal_mul, mul_assoc, ← mul_div_assoc, mul_div_cancel_left₀ _ hne]
  obtain ⟨i, hi, j, hj, hij, hread⟩ :=
    exists_pair_planarReading_le_neg_half hs hunit hweight hbal'
  refine ⟨i, hi, j, hj, hij, ?_⟩
  have hscale : planarReading (z i / (‖z i‖ : ℂ)) (z j / (‖z j‖ : ℂ))
      = planarReading (z i) (z j) / (‖z i‖ * ‖z j‖) := by
    simp only [planarReading, Complex.div_ofReal_re, Complex.div_ofReal_im]
    rw [div_mul_div_comm, div_mul_div_comm, ← add_div]
  rw [hscale, div_le_iff₀ (mul_pos (hnormPos i hi) (hnormPos j hj))] at hread
  linarith

/-- **THE DOUBLED PIGEONHOLE.**  Complex numbers whose squares total zero, with one nonzero
member, hold two nonzero members whose planar reading squares to at most a quarter of the
product of the squared norms: the two lines meet at an angle of at least `60` degrees. -/
theorem exists_pair_sq_planarReading_le_quarter {ι : Type*} {s : Finset ι} {z : ι → ℂ}
    (hsome : ∃ i ∈ s, z i ≠ 0) (hbal : ∑ i ∈ s, z i ^ 2 = 0) :
    ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ z i ≠ 0 ∧ z j ≠ 0
      ∧ 4 * planarReading (z i) (z j) ^ 2 ≤ ‖z i‖ ^ 2 * ‖z j‖ ^ 2 := by
  classical
  obtain ⟨first, hfirst, hzfirst⟩ := hsome
  set t : Finset ι := s.filter (fun i => z i ≠ 0) with ht
  have hts : t ⊆ s := Finset.filter_subset _ _
  have htne : t.Nonempty := ⟨first, Finset.mem_filter.mpr ⟨hfirst, hzfirst⟩⟩
  have hmem : ∀ i ∈ t, z i ≠ 0 := fun i hi => (Finset.mem_filter.mp hi).2
  have hsq : ∀ i ∈ t, z i ^ 2 ≠ 0 := fun i hi => pow_ne_zero 2 (hmem i hi)
  have hbal' : ∑ i ∈ t, ((1 : ℝ) : ℂ) * z i ^ 2 = 0 := by
    rw [← hbal]
    simp only [Complex.ofReal_one, one_mul]
    rw [ht]
    exact Finset.sum_filter_of_ne fun i _ hne h0 => hne (by rw [h0]; norm_num)
  obtain ⟨i, hi, j, hj, hij, hread⟩ :=
    exists_pair_planarReading_le_neg_half_mul_norm (z := fun i => z i ^ 2) (w := fun _ => 1)
      htne hsq (fun _ _ => one_pos) hbal'
  refine ⟨i, hts hi, j, hts hj, hij, hmem i hi, hmem j hj, ?_⟩
  rw [planarReading_sq_sq, Complex.norm_pow, Complex.norm_pow] at hread
  linarith

/-! ## Layer 3 — the equality case -/

/-- The three MERCEDES DIRECTIONS: the cube roots of unity, three unit vectors at `120`
degrees. -/
noncomputable def mercedesDirection : Fin 3 → ℂ :=
  ![1, ⟨-1 / 2, Real.sqrt 3 / 2⟩, ⟨-1 / 2, -(Real.sqrt 3 / 2)⟩]

/-- Each Mercedes direction is a unit vector.  The square root of three squares to three by the
tree's `Gtz.sqrt_three_sq`. -/
theorem norm_mercedesDirection (k : Fin 3) : ‖mercedesDirection k‖ = 1 := by
  have hsq : ‖mercedesDirection k‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    fin_cases k <;>
      first
        | (simp [mercedesDirection]; done)
        | (simp [mercedesDirection]; nlinarith [sqrt_three_sq])
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [hsq, one_pow])

/-- The Mercedes directions balance with equal weights. -/
theorem sum_mercedesDirection : ∑ k, ((1 : ℝ) : ℂ) * mercedesDirection k = 0 := by
  apply Complex.ext <;>
    first
      | (simp [mercedesDirection, Fin.sum_univ_three]; done)
      | (simp [mercedesDirection, Fin.sum_univ_three]; ring)

/-- **THE EQUALITY CASE OF THE CIRCLE PIGEONHOLE.**  Every pair of distinct Mercedes directions
reads exactly `-1/2`. -/
theorem planarReading_mercedesDirection {k l : Fin 3} (hkl : k ≠ l) :
    planarReading (mercedesDirection k) (mercedesDirection l) = -1 / 2 := by
  fin_cases k <;> fin_cases l <;>
    first
      | exact absurd rfl hkl
      | (simp [planarReading, mercedesDirection]; done)
      | (simp [planarReading, mercedesDirection]; nlinarith [sqrt_three_sq])

/-! ## Layer 4 — the two pigeonholes on plane rows -/

/-- The COMPLEX READING of a plane row: the first entry is the real part, the second entry the
imaginary part. -/
def planeRowToC (row : Fin 2 → ℝ) : ℂ := ⟨row 0, row 1⟩

/-- The real part of the complex reading of a row. -/
@[simp] theorem planeRowToC_re (row : Fin 2 → ℝ) : (planeRowToC row).re = row 0 := rfl

/-- The imaginary part of the complex reading of a row. -/
@[simp] theorem planeRowToC_im (row : Fin 2 → ℝ) : (planeRowToC row).im = row 1 := rfl

/-- The planar reading of two complex readings is the dot of the two rows. -/
theorem planarReading_planeRowToC (rowOne rowTwo : Fin 2 → ℝ) :
    planarReading (planeRowToC rowOne) (planeRowToC rowTwo) = rowOne ⬝ᵥ rowTwo := by
  rw [dot_fin_two]
  rfl

/-- The squared norm of the complex reading is the mass of the row. -/
theorem norm_planeRowToC_sq (row : Fin 2 → ℝ) : ‖planeRowToC row‖ ^ 2 = row ⬝ᵥ row := by
  rw [Complex.sq_norm, Complex.normSq_apply, dot_fin_two]
  rfl

/-- The norm of the complex reading is the length of the row. -/
theorem norm_planeRowToC (row : Fin 2 → ℝ) :
    ‖planeRowToC row‖ = Real.sqrt (row ⬝ᵥ row) := by
  rw [← norm_planeRowToC_sq, Real.sqrt_sq (norm_nonneg _)]

/-- The complex reading vanishes exactly at the zero row. -/
theorem planeRowToC_eq_zero_iff (row : Fin 2 → ℝ) : planeRowToC row = 0 ↔ row = 0 := by
  constructor
  · intro h
    have h0 : row 0 = 0 := by rw [← planeRowToC_re row, h, Complex.zero_re]
    have h1 : row 1 = 0 := by rw [← planeRowToC_im row, h, Complex.zero_im]
    funext index
    fin_cases index
    · exact h0
    · exact h1
  · rintro rfl
    exact Complex.ext (by simp [planeRowToC]) (by simp [planeRowToC])

/-- **THE OBTUSE PAIR OF A NONNEGATIVE DEPENDENCY IN THE PLANE.**  Rows with nonnegative
weights and a zero weighted total hold, on the support of the nonzero terms, a pair at an angle
of at least `120` degrees.  The support must hold one term of positive weight and nonzero row.
Without that term the law is void: a dependency that only zero rows carry has no pair. -/
theorem exists_obtuse_pair_of_dependency {ι : Type*} {s : Finset ι} {row : ι → (Fin 2 → ℝ)}
    {weight : ι → ℝ} (hweight : ∀ i ∈ s, 0 ≤ weight i)
    (hdep : ∑ i ∈ s, weight i • row i = 0) (hsupport : ∃ i ∈ s, 0 < weight i ∧ row i ≠ 0) :
    ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ 0 < weight i ∧ 0 < weight j ∧ row i ≠ 0 ∧ row j ≠ 0
      ∧ row i ⬝ᵥ row j
          ≤ -1 / 2 * (Real.sqrt (row i ⬝ᵥ row i) * Real.sqrt (row j ⬝ᵥ row j)) := by
  classical
  obtain ⟨first, hfirst, hwfirst, hrfirst⟩ := hsupport
  set t : Finset ι := s.filter (fun i => 0 < weight i ∧ row i ≠ 0) with ht
  have hts : t ⊆ s := Finset.filter_subset _ _
  have htne : t.Nonempty := ⟨first, Finset.mem_filter.mpr ⟨hfirst, hwfirst, hrfirst⟩⟩
  have hmem : ∀ i ∈ t, 0 < weight i ∧ row i ≠ 0 := fun i hi => (Finset.mem_filter.mp hi).2
  have hz : ∀ i ∈ t, planeRowToC (row i) ≠ 0 :=
    fun i hi h => (hmem i hi).2 ((planeRowToC_eq_zero_iff _).mp h)
  have hdrop : ∑ i ∈ t, weight i • row i = 0 := by
    rw [ht, Finset.sum_filter_of_ne, hdep]
    intro i hi hne
    constructor
    · exact lt_of_le_of_ne (hweight i hi) fun h0 => hne (by rw [← h0, zero_smul])
    · exact fun h0 => hne (by rw [h0, smul_zero])
  have hentry : ∀ index : Fin 2, ∑ i ∈ t, weight i * row i index = 0 := by
    intro index
    have h := congrFun hdrop index
    rw [Finset.sum_apply, Pi.zero_apply] at h
    simpa only [Pi.smul_apply, smul_eq_mul] using h
  have hbal : ∑ i ∈ t, (weight i : ℂ) * planeRowToC (row i) = 0 := by
    apply Complex.ext
    · rw [Complex.re_sum, Complex.zero_re, ← hentry 0]
      exact Finset.sum_congr rfl fun i _ => by rw [Complex.re_ofReal_mul, planeRowToC_re]
    · rw [Complex.im_sum, Complex.zero_im, ← hentry 1]
      exact Finset.sum_congr rfl fun i _ => by rw [Complex.im_ofReal_mul, planeRowToC_im]
  obtain ⟨i, hi, j, hj, hij, hread⟩ :=
    exists_pair_planarReading_le_neg_half_mul_norm htne hz (fun i hi => (hmem i hi).1) hbal
  refine ⟨i, hts hi, j, hts hj, hij, (hmem i hi).1, (hmem j hj).1, (hmem i hi).2,
    (hmem j hj).2, ?_⟩
  rw [planarReading_planeRowToC, norm_planeRowToC, norm_planeRowToC] at hread
  exact hread

/-- **THE MOST ORTHOGONAL PAIR OF A DOUBLED BALANCE.**  Rows whose doubled readings total zero,
with one nonzero row, hold two nonzero rows whose dot squares to at most a quarter of the
product of the two masses: the two lines meet at an angle of at least `60` degrees. -/
theorem exists_pair_dot_sq_le_quarter_of_doubled {ι : Type*} {s : Finset ι}
    {row : ι → (Fin 2 → ℝ)} (hsome : ∃ i ∈ s, row i ≠ 0)
    (hdiff : ∑ i ∈ s, (row i 0 * row i 0 - row i 1 * row i 1) = 0)
    (hcross : ∑ i ∈ s, row i 0 * row i 1 = 0) :
    ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ row i ≠ 0 ∧ row j ≠ 0
      ∧ 4 * (row i ⬝ᵥ row j) ^ 2 ≤ (row i ⬝ᵥ row i) * (row j ⬝ᵥ row j) := by
  have hsome' : ∃ i ∈ s, planeRowToC (row i) ≠ 0 := by
    obtain ⟨i, hi, hne⟩ := hsome
    exact ⟨i, hi, fun h => hne ((planeRowToC_eq_zero_iff _).mp h)⟩
  have hbal : ∑ i ∈ s, planeRowToC (row i) ^ 2 = 0 := by
    apply Complex.ext
    · rw [Complex.re_sum, Complex.zero_re, ← hdiff]
      exact Finset.sum_congr rfl fun i _ => by
        rw [sq, Complex.mul_re, planeRowToC_re, planeRowToC_im]
    · rw [Complex.im_sum, Complex.zero_im]
      have hdouble : ∑ i ∈ s, 2 * (row i 0 * row i 1) = 0 := by
        rw [← Finset.mul_sum, hcross, mul_zero]
      rw [← hdouble]
      exact Finset.sum_congr rfl fun i _ => by
        rw [sq, Complex.mul_im, planeRowToC_re, planeRowToC_im]
        ring
  obtain ⟨i, hi, j, hj, hij, hzi, hzj, hread⟩ :=
    exists_pair_sq_planarReading_le_quarter hsome' hbal
  rw [planarReading_planeRowToC, norm_planeRowToC_sq, norm_planeRowToC_sq] at hread
  exact ⟨i, hi, j, hj, hij, fun h => hzi ((planeRowToC_eq_zero_iff _).mpr h),
    fun h => hzj ((planeRowToC_eq_zero_iff _).mpr h), hread⟩

/-- **THE MOST ORTHOGONAL PAIR OF A PLANE FRAME.**  A planar Parseval frame holds two nonzero
atoms whose dot squares to at most a quarter of the product of their masses.  The doubled atoms
of the frame wrap around the origin, `Gtz.PlaneParseval.sum_dot_planeDouble`, and the doubled
pigeonhole reads that wrap. -/
theorem PlaneParseval.exists_pair_dot_sq_le_quarter {slotCount : ℕ}
    {atom : Fin slotCount → (Fin 2 → ℝ)} (hframe : PlaneParseval atom) :
    ∃ slotOne slotTwo : Fin slotCount, slotOne ≠ slotTwo ∧ atom slotOne ≠ 0 ∧ atom slotTwo ≠ 0
      ∧ 4 * (atom slotOne ⬝ᵥ atom slotTwo) ^ 2
          ≤ (atom slotOne ⬝ᵥ atom slotOne) * (atom slotTwo ⬝ᵥ atom slotTwo) := by
  have hsome : ∃ slot ∈ (Finset.univ : Finset (Fin slotCount)), atom slot ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have h := hframe.sum_first_sq
    rw [Finset.sum_eq_zero fun slot _ => by rw [hnone slot (Finset.mem_univ _)]; simp] at h
    exact zero_ne_one h
  have hdiff : ∑ slot, (atom slot 0 * atom slot 0 - atom slot 1 * atom slot 1) = 0 := by
    rw [Finset.sum_sub_distrib, hframe.sum_first_sq, hframe.sum_second_sq, sub_self]
  obtain ⟨slotOne, _, slotTwo, _, hne, hone, htwo, hread⟩ :=
    exists_pair_dot_sq_le_quarter_of_doubled hsome hdiff hframe.sum_cross
  exact ⟨slotOne, slotTwo, hne, hone, htwo, hread⟩

/-! ## Layer 5 — the deflated plane of a pivot at rank three -/

/-- A nonzero vector orthogonal to a given vector of `ℝ^3`.  No hypothesis is necessary: if the
first two entries of the axis vanish, the first unit vector serves, else the quarter turn of the
first two entries serves. -/
theorem exists_nonzero_dotProduct_eq_zero (axis : Fin 3 → ℝ) :
    ∃ plane : Fin 3 → ℝ, plane ≠ 0 ∧ plane ⬝ᵥ axis = 0 := by
  by_cases hflat : axis 0 = 0 ∧ axis 1 = 0
  · refine ⟨![1, 0, 0], ?_, ?_⟩
    · intro h
      have := congrFun h 0
      simp at this
    · simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
      rw [hflat.1]
      ring
  · refine ⟨![-axis 1, axis 0, 0], ?_, ?_⟩
    · intro h
      apply hflat
      constructor
      · have := congrFun h 1
        simpa using this
      · have := congrFun h 0
        simpa using this
    · simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
      ring

/-- The UNIT AXIS of a vector: the vector over its length. -/
noncomputable def unitAxis (axis : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (Real.sqrt (axis ⬝ᵥ axis))⁻¹ • axis

/-- The unit axis of a nonzero vector has unit length. -/
theorem unitAxis_dotProduct_self {axis : Fin 3 → ℝ} (haxis : axis ≠ 0) :
    unitAxis axis ⬝ᵥ unitAxis axis = 1 := by
  have hpos : 0 < axis ⬝ᵥ axis := dotProduct_self_pos haxis
  simp only [unitAxis, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ (ne_of_gt hpos)]

/-- The length times the unit axis is the vector. -/
theorem smul_unitAxis {axis : Fin 3 → ℝ} (haxis : axis ≠ 0) :
    Real.sqrt (axis ⬝ᵥ axis) • unitAxis axis = axis := by
  have hpos : 0 < axis ⬝ᵥ axis := dotProduct_self_pos haxis
  have hsqrt : Real.sqrt (axis ⬝ᵥ axis) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  simp only [unitAxis, smul_smul, mul_inv_cancel₀ hsqrt, one_smul]

/-- The unit axis is orthogonal to every vector orthogonal to the axis. -/
theorem unitAxis_dotProduct_eq_zero {axis vec : Fin 3 → ℝ} (h : axis ⬝ᵥ vec = 0) :
    unitAxis axis ⬝ᵥ vec = 0 := by
  simp only [unitAxis, smul_dotProduct, smul_eq_mul, h, mul_zero]

/-- The plane coordinates of the tree are linear: the coordinates of a weighted total of
directions are the weighted total of the coordinates. -/
theorem planeCoord_sum_smul {ι : Type*} (pivotVec baseVec : Fin 3 → ℝ) (s : Finset ι)
    (coeff : ι → ℝ) (direction : ι → (Fin 3 → ℝ)) :
    planeCoord pivotVec baseVec (∑ i ∈ s, coeff i • direction i)
      = ∑ i ∈ s, coeff i • planeCoord pivotVec baseVec (direction i) := by
  have hfirst : (∑ i ∈ s, coeff i • direction i) ⬝ᵥ baseVec
      = ∑ i ∈ s, coeff i * (direction i ⬝ᵥ baseVec) := by
    rw [sum_dotProduct]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_dotProduct, smul_eq_mul]
  have hsecond : (∑ i ∈ s, coeff i • direction i) ⬝ᵥ atomCross pivotVec baseVec
      = ∑ i ∈ s, coeff i * (direction i ⬝ᵥ atomCross pivotVec baseVec) := by
    rw [sum_dotProduct]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_dotProduct, smul_eq_mul]
  funext index
  rw [Finset.sum_apply]
  fin_cases index
  · simp only [planeCoord, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, hfirst,
      Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  · simp only [planeCoord, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
      hsecond, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => by ring

/-- **THE PLANE FRAME OF A PIVOT IS A PLANE PARSEVAL.**  At a pivot of nonzero Gram diagonal of
a rank-three frame, the projected atoms read through the plane coordinates of the tree against
the unit axis of the pivot atom and a nonzero reference vector of the plane.  The rows are a
`Gtz.PlaneParseval` frame on all the slots, the pivot slot is the zero row, the Gram of the
rows is the projected Gram, and the kernel spike is a dependency of the rows.  So every plane law
of the tree applies at every pivot. -/
theorem exists_pivotPlaneParseval {slotCount : ℕ} {atom : Fin slotCount → (Fin 3 → ℝ)}
    (hframe : ∀ probe direction : Fin 3 → ℝ,
      (∑ slot, (atom slot ⬝ᵥ probe) * (atom slot ⬝ᵥ direction)) = probe ⬝ᵥ direction)
    {pivot : Fin slotCount} (hdiag : atomGram atom pivot pivot ≠ 0) :
    ∃ planeAtom : Fin slotCount → (Fin 2 → ℝ), PlaneParseval planeAtom ∧ planeAtom pivot = 0
      ∧ (∀ rowSlot colSlot, planeAtom rowSlot ⬝ᵥ planeAtom colSlot
          = projectedGram atom pivot rowSlot colSlot)
      ∧ (∑ slot, kernelSpike atom pivot slot • planeAtom slot) = 0 := by
  classical
  have haxisne : atom pivot ≠ 0 := by
    intro h0
    apply hdiag
    simp only [atomGram, h0, zero_dotProduct]
  have hproj : ∀ slot, atom pivot ⬝ᵥ projectedAtom atom pivot slot = 0 := fun slot => by
    rw [dotProduct_comm, projectedAtom_eq_planeShadow]
    exact planeShadow_dot_axis _ _ hdiag
  obtain ⟨ref, hrefne, hrefaxis⟩ := exists_nonzero_dotProduct_eq_zero (atom pivot)
  have hrefaxis' : atom pivot ⬝ᵥ ref = 0 := by
    rw [dotProduct_comm]
    exact hrefaxis
  set unit : Fin 3 → ℝ := unitAxis (atom pivot) with hunitDef
  have hunit : unit ⬝ᵥ unit = 1 := unitAxis_dotProduct_self haxisne
  have hsmul : Real.sqrt (atom pivot ⬝ᵥ atom pivot) • unit = atom pivot := smul_unitAxis haxisne
  have horth : unit ⬝ᵥ ref = 0 := unitAxis_dotProduct_eq_zero hrefaxis'
  have hbase : 0 < ref ⬝ᵥ ref := dotProduct_self_pos hrefne
  have hslot : ∀ slot, unit ⬝ᵥ projectedAtom atom pivot slot = 0 :=
    fun slot => unitAxis_dotProduct_eq_zero (hproj slot)
  have hcrossAxis : atom pivot ⬝ᵥ atomCross unit ref = 0 := by
    rw [← hsmul, smul_dotProduct, dotProduct_comm unit (atomCross unit ref), atomCross_dot_left,
      smul_zero]
  have hcoordAxis : planeCoord unit ref (atom pivot) = 0 := by
    funext index
    fin_cases index <;> simp [planeCoord, hrefaxis', hcrossAxis]
  have hlift : ∀ pair : Fin 2 → ℝ, atom pivot ⬝ᵥ planeLift unit ref pair = 0 := by
    intro pair
    rw [← planeCoord_dot_pair, hcoordAxis, zero_dotProduct]
  refine ⟨fun slot => planeCoord unit ref (projectedAtom atom pivot slot), ?_, ?_, ?_, ?_⟩
  · intro probe other
    have hcell : ∀ slot : Fin slotCount,
        (planeCoord unit ref (projectedAtom atom pivot slot) ⬝ᵥ probe)
            * (planeCoord unit ref (projectedAtom atom pivot slot) ⬝ᵥ other)
          = (projectedAtom atom pivot slot ⬝ᵥ planeLift unit ref probe)
            * (projectedAtom atom pivot slot ⬝ᵥ planeLift unit ref other) := by
      intro slot
      rw [planeCoord_dot_pair, planeCoord_dot_pair]
    show ∑ slot, (planeCoord unit ref (projectedAtom atom pivot slot) ⬝ᵥ probe)
        * (planeCoord unit ref (projectedAtom atom pivot slot) ⬝ᵥ other) = probe ⬝ᵥ other
    rw [Finset.sum_congr rfl fun slot _ => hcell slot,
      ← Finset.add_sum_erase _ (fun slot => (projectedAtom atom pivot slot
        ⬝ᵥ planeLift unit ref probe) * (projectedAtom atom pivot slot
        ⬝ᵥ planeLift unit ref other)) (Finset.mem_univ pivot),
      projectedAtom_self_eq_zero hdiag, zero_dotProduct, zero_mul, zero_add,
      sum_erase_projectedAtom_frame hframe hdiag _ _ (hlift probe) (hlift other),
      planeLift_dot unit ref probe other hunit horth hbase]
  · show planeCoord unit ref (projectedAtom atom pivot pivot) = 0
    rw [projectedAtom_self_eq_zero hdiag]
    funext index
    fin_cases index <;> simp [planeCoord]
  · intro rowSlot colSlot
    show planeCoord unit ref (projectedAtom atom pivot rowSlot)
        ⬝ᵥ planeCoord unit ref (projectedAtom atom pivot colSlot) = _
    rw [planeCoord_dot unit ref _ _ hunit horth hbase (hslot rowSlot) (hslot colSlot),
      projectedAtom_dotProduct atom hdiag]
  · show ∑ slot, kernelSpike atom pivot slot • planeCoord unit ref (projectedAtom atom pivot slot)
        = 0
    rw [← planeCoord_sum_smul,
      ← Finset.add_sum_erase _ (fun slot => kernelSpike atom pivot slot
        • projectedAtom atom pivot slot) (Finset.mem_univ pivot),
      projectedAtom_self_eq_zero hdiag, smul_zero, zero_add,
      sum_erase_kernelSpike_smul_projectedAtom hframe hdiag]
    funext index
    fin_cases index <;> simp [planeCoord]

/-- **THE OBTUSE PAIR AT A PIVOT.**  In the pivot gauge, where every spike is nonnegative, the
projected atoms of the other slots carry the kernel spike as a positive dependency.  If some slot
of positive spike has a nonzero projected atom, two such slots form an obtuse pair of the
deflated plane, at an angle of at least `120` degrees: the projected Gram entry is at most
minus half the product of the two projected lengths.  The support hypothesis is necessary.  A
dependency that only slots parallel to the pivot carry has no pair, because their projected
atoms vanish. -/
theorem exists_obtuse_projected_pair {slotCount : ℕ} {atom : Fin slotCount → (Fin 3 → ℝ)}
    (hframe : ∀ probe direction : Fin 3 → ℝ,
      (∑ slot, (atom slot ⬝ᵥ probe) * (atom slot ⬝ᵥ direction)) = probe ⬝ᵥ direction)
    {pivot : Fin slotCount} (hdiag : atomGram atom pivot pivot ≠ 0)
    (hgauge : ∀ slot, 0 ≤ kernelSpike atom pivot slot)
    (hsupport : ∃ slot, 0 < kernelSpike atom pivot slot
      ∧ projectedGram atom pivot slot slot ≠ 0) :
    ∃ slotOne slotTwo : Fin slotCount, slotOne ≠ pivot ∧ slotTwo ≠ pivot ∧ slotOne ≠ slotTwo
      ∧ 0 < kernelSpike atom pivot slotOne ∧ 0 < kernelSpike atom pivot slotTwo
      ∧ 0 < projectedGram atom pivot slotOne slotOne
      ∧ 0 < projectedGram atom pivot slotTwo slotTwo
      ∧ projectedGram atom pivot slotOne slotTwo
          ≤ -1 / 2 * (Real.sqrt (projectedGram atom pivot slotOne slotOne)
              * Real.sqrt (projectedGram atom pivot slotTwo slotTwo)) := by
  obtain ⟨planeAtom, _, hpivotZero, hgram, hdep⟩ := exists_pivotPlaneParseval hframe hdiag
  obtain ⟨first, hspike, hgramFirst⟩ := hsupport
  have hrowne : ∀ slot, projectedGram atom pivot slot slot ≠ 0 → planeAtom slot ≠ 0 := by
    intro slot hne h0
    apply hne
    rw [← hgram, h0, zero_dotProduct]
  obtain ⟨slotOne, _, slotTwo, _, hne, hposOne, hposTwo, hrowOne, hrowTwo, hread⟩ :=
    exists_obtuse_pair_of_dependency (s := Finset.univ) (fun slot _ => hgauge slot) hdep
      ⟨first, Finset.mem_univ _, hspike, hrowne first hgramFirst⟩
  rw [hgram, hgram, hgram] at hread
  have honeNe : slotOne ≠ pivot := fun h => hrowOne (by rw [h]; exact hpivotZero)
  have htwoNe : slotTwo ≠ pivot := fun h => hrowTwo (by rw [h]; exact hpivotZero)
  have hgramOne : 0 < projectedGram atom pivot slotOne slotOne := by
    rw [← hgram]
    exact dotProduct_self_pos hrowOne
  have hgramTwo : 0 < projectedGram atom pivot slotTwo slotTwo := by
    rw [← hgram]
    exact dotProduct_self_pos hrowTwo
  exact ⟨slotOne, slotTwo, honeNe, htwoNe, hne, hposOne, hposTwo, hgramOne, hgramTwo, hread⟩

/-- **THE MOST ORTHOGONAL PAIR AT A PIVOT.**  At every pivot of nonzero Gram diagonal of a
rank-three frame, two projected atoms of the other slots are nonzero and their projected Gram
entry squares to at most a quarter of the product of the two projected masses: the two
projected lines meet at an angle of at least `60` degrees.  The doubled atoms of the plane
frame of the pivot wrap around the origin, and the doubled pigeonhole reads that wrap. -/
theorem exists_projected_pair_gram_sq_le_quarter {slotCount : ℕ}
    {atom : Fin slotCount → (Fin 3 → ℝ)}
    (hframe : ∀ probe direction : Fin 3 → ℝ,
      (∑ slot, (atom slot ⬝ᵥ probe) * (atom slot ⬝ᵥ direction)) = probe ⬝ᵥ direction)
    {pivot : Fin slotCount} (hdiag : atomGram atom pivot pivot ≠ 0) :
    ∃ slotOne slotTwo : Fin slotCount, slotOne ≠ pivot ∧ slotTwo ≠ pivot ∧ slotOne ≠ slotTwo
      ∧ 0 < projectedGram atom pivot slotOne slotOne
      ∧ 0 < projectedGram atom pivot slotTwo slotTwo
      ∧ 4 * projectedGram atom pivot slotOne slotTwo ^ 2
          ≤ projectedGram atom pivot slotOne slotOne * projectedGram atom pivot slotTwo slotTwo := by
  obtain ⟨planeAtom, hplane, hpivotZero, hgram, _⟩ := exists_pivotPlaneParseval hframe hdiag
  obtain ⟨slotOne, slotTwo, hne, hrowOne, hrowTwo, hread⟩ := hplane.exists_pair_dot_sq_le_quarter
  rw [hgram, hgram, hgram] at hread
  have honeNe : slotOne ≠ pivot := fun h => hrowOne (by rw [h]; exact hpivotZero)
  have htwoNe : slotTwo ≠ pivot := fun h => hrowTwo (by rw [h]; exact hpivotZero)
  have hgramOne : 0 < projectedGram atom pivot slotOne slotOne := by
    rw [← hgram]
    exact dotProduct_self_pos hrowOne
  have hgramTwo : 0 < projectedGram atom pivot slotTwo slotTwo := by
    rw [← hgram]
    exact dotProduct_self_pos hrowTwo
  exact ⟨slotOne, slotTwo, honeNe, htwoNe, hne, hgramOne, hgramTwo, hread⟩

end Gtz
