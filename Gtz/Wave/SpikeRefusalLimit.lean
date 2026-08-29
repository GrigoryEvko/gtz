/-
# The limit refusal of a spiked pair

The finite compression bound of a spike-carrying tie is

```
  x^T (S_ij - 1) x <= (x^T S_ij d)^2 / (s_ij + L - 1),
```

for a unit probe `x` orthogonal to the spike direction `d`.  Along a
sequence of ties whose spike leverage `L` grows without bound and whose base
pair sums converge, the right side tends to zero.  The unit sphere is
compact, so the probes have a convergent subsequence.  The limit probe is a
unit vector orthogonal to the limit direction with nonpositive compression.
This is exactly the refusal hypothesis of `isTie_of_perpRefusals`.

The module is the first piece of the finite-weight wedge: it moves the
exact finite bound of `exists_pair_compression_bound_of_spike_isTie` to the
limit object without a limit inside the statement of the bound itself.
-/
import Gtz.Wave.SelectionDefectShadowTie
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.Normed.Group.Constructions

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix Filter Topology

/-- The Euclidean unit sphere of `Fin 3 → ℝ`, as a set of vectors with
self dot product one. -/
def unitDotSphere : Set (Fin 3 → ℝ) := {x | x ⬝ᵥ x = 1}

/-- A unit vector has every coordinate of absolute value at most one. -/
theorem abs_le_one_of_unitDot {x : Fin 3 → ℝ} (hunit : x ⬝ᵥ x = 1)
    (coord : Fin 3) : |x coord| ≤ 1 := by
  have hsq : x coord * x coord ≤ 1 := by
    rw [← hunit, dotProduct]
    exact Finset.single_le_sum (fun j _ => mul_self_nonneg (x j))
      (Finset.mem_univ coord)
  exact abs_le_one_iff_mul_self_le_one.mpr hsq

/-- **THE UNIT SPHERE IS COMPACT.** -/
theorem isCompact_unitDotSphere : IsCompact unitDotSphere := by
  apply Metric.isCompact_of_isClosed_isBounded
  · exact isClosed_eq (continuous_id.dotProduct continuous_id) continuous_const
  · refine (Metric.isBounded_closedBall (x := (0 : Fin 3 → ℝ)) (r := 1)).subset ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro coord
    rw [Real.norm_eq_abs]
    exact abs_le_one_of_unitDot hx coord

/-- **THE LIMIT REFUSAL.**  Unit probes orthogonal to converging directions,
with converging matrices and vanishing compression bounds, have a
subsequential limit that is a unit probe orthogonal to the limit direction
with nonpositive compression. -/
theorem exists_perp_refusal_of_tendsto
    {M : ℕ → Matrix (Fin 3) (Fin 3) ℝ} {Mlim : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : Tendsto M atTop (𝓝 Mlim))
    {d : ℕ → Fin 3 → ℝ} {dlim : Fin 3 → ℝ} (hd : Tendsto d atTop (𝓝 dlim))
    {x : ℕ → Fin 3 → ℝ} (hunit : ∀ n, x n ⬝ᵥ x n = 1)
    (hperp : ∀ n, x n ⬝ᵥ d n = 0)
    {bound : ℕ → ℝ} (hbound : Tendsto bound atTop (𝓝 0))
    (hle : ∀ n, x n ⬝ᵥ (M n *ᵥ x n) ≤ bound n) :
    ∃ xlim : Fin 3 → ℝ, xlim ⬝ᵥ xlim = 1 ∧ xlim ⬝ᵥ dlim = 0
      ∧ xlim ⬝ᵥ (Mlim *ᵥ xlim) ≤ 0 := by
  obtain ⟨xlim, hmem, φ, hφ, hx⟩ :=
    isCompact_unitDotSphere.tendsto_subseq (x := x) (fun n => hunit n)
  refine ⟨xlim, hmem, ?_, ?_⟩
  · have hdφ : Tendsto (d ∘ φ) atTop (𝓝 dlim) := hd.comp hφ.tendsto_atTop
    have hcont : Continuous fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => p.1 ⬝ᵥ p.2 :=
      continuous_fst.dotProduct continuous_snd
    have hlim : Tendsto (fun n => (x ∘ φ) n ⬝ᵥ (d ∘ φ) n) atTop
        (𝓝 (xlim ⬝ᵥ dlim)) :=
      (hcont.tendsto (xlim, dlim)).comp (hx.prodMk_nhds hdφ)
    have hzero : Tendsto (fun n => (x ∘ φ) n ⬝ᵥ (d ∘ φ) n) atTop (𝓝 0) := by
      simp only [Function.comp, hperp]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique hlim hzero
  · have hMφ : Tendsto (M ∘ φ) atTop (𝓝 Mlim) := hM.comp hφ.tendsto_atTop
    have hcont : Continuous
        fun p : (Fin 3 → ℝ) × Matrix (Fin 3) (Fin 3) ℝ =>
          p.1 ⬝ᵥ (p.2 *ᵥ p.1) :=
      continuous_fst.dotProduct (continuous_snd.matrix_mulVec continuous_fst)
    have hlim : Tendsto (fun n => (x ∘ φ) n ⬝ᵥ ((M ∘ φ) n *ᵥ (x ∘ φ) n)) atTop
        (𝓝 (xlim ⬝ᵥ (Mlim *ᵥ xlim))) :=
      (hcont.tendsto (xlim, Mlim)).comp (hx.prodMk_nhds hMφ)
    have hboundφ : Tendsto (bound ∘ φ) atTop (𝓝 0) := hbound.comp hφ.tendsto_atTop
    exact le_of_tendsto_of_tendsto' hlim hboundφ fun n => hle (φ n)

/-- The finite spike bound vanishes when the spike leverage grows without
bound and the pair data converge. -/
theorem tendsto_spikeBound_zero
    {S : ℕ → Matrix (Fin 3) (Fin 3) ℝ} {Slim : Matrix (Fin 3) (Fin 3) ℝ}
    (hS : Tendsto S atTop (𝓝 Slim))
    {d : ℕ → Fin 3 → ℝ} {dlim : Fin 3 → ℝ} (hd : Tendsto d atTop (𝓝 dlim))
    {x : ℕ → Fin 3 → ℝ} {xlim : Fin 3 → ℝ} (hx : Tendsto x atTop (𝓝 xlim))
    {spikeLev : ℕ → ℝ} (hlev : Tendsto spikeLev atTop atTop) :
    Tendsto (fun n => (x n ⬝ᵥ (S n *ᵥ d n)) ^ 2
      / (d n ⬝ᵥ (S n *ᵥ d n) + spikeLev n - 1)) atTop (𝓝 0) := by
  have hcross : Continuous
      fun p : (Fin 3 → ℝ) × Matrix (Fin 3) (Fin 3) ℝ × (Fin 3 → ℝ) =>
        p.1 ⬝ᵥ (p.2.1 *ᵥ p.2.2) :=
    continuous_fst.dotProduct
      ((continuous_fst.comp continuous_snd).matrix_mulVec
        (continuous_snd.comp continuous_snd))
  have hnum : Tendsto (fun n => (x n ⬝ᵥ (S n *ᵥ d n)) ^ 2) atTop
      (𝓝 ((xlim ⬝ᵥ (Slim *ᵥ dlim)) ^ 2)) :=
    ((hcross.tendsto (xlim, Slim, dlim)).comp (hx.prodMk_nhds (hS.prodMk_nhds hd))).pow 2
  have hentry : Tendsto (fun n => d n ⬝ᵥ (S n *ᵥ d n) - 1) atTop
      (𝓝 (dlim ⬝ᵥ (Slim *ᵥ dlim) - 1)) :=
    ((hcross.tendsto (dlim, Slim, dlim)).comp (hd.prodMk_nhds (hS.prodMk_nhds hd))).sub_const 1
  have hden : Tendsto (fun n => d n ⬝ᵥ (S n *ᵥ d n) + spikeLev n - 1) atTop atTop := by
    have := hlev.atTop_add hentry
    refine this.congr fun n => ?_
    ring
  exact hnum.div_atTop hden

/-- **THE SPIKED-PAIR REFUSAL SURVIVES THE LIMIT.**  Along a sequence of
finite refusals with growing spike leverage and converging pair data, some
unit probe orthogonal to the limit direction has nonpositive limit
compression. -/
theorem exists_perp_refusal_of_spikeBounds
    {S : ℕ → Matrix (Fin 3) (Fin 3) ℝ} {Slim : Matrix (Fin 3) (Fin 3) ℝ}
    (hS : Tendsto S atTop (𝓝 Slim))
    {d : ℕ → Fin 3 → ℝ} {dlim : Fin 3 → ℝ} (hd : Tendsto d atTop (𝓝 dlim))
    {spikeLev : ℕ → ℝ} (hlev : Tendsto spikeLev atTop atTop)
    {x : ℕ → Fin 3 → ℝ} (hunit : ∀ n, x n ⬝ᵥ x n = 1)
    (hperp : ∀ n, x n ⬝ᵥ d n = 0)
    (hle : ∀ n, x n ⬝ᵥ ((S n - 1) *ᵥ x n)
      ≤ (x n ⬝ᵥ (S n *ᵥ d n)) ^ 2 / (d n ⬝ᵥ (S n *ᵥ d n) + spikeLev n - 1)) :
    ∃ xlim : Fin 3 → ℝ, xlim ⬝ᵥ xlim = 1 ∧ xlim ⬝ᵥ dlim = 0
      ∧ xlim ⬝ᵥ ((Slim - 1) *ᵥ xlim) ≤ 0 := by
  obtain ⟨xlim, hmem, φ, hφ, hx⟩ :=
    isCompact_unitDotSphere.tendsto_subseq (x := x) (fun n => hunit n)
  have hSφ : Tendsto (S ∘ φ) atTop (𝓝 Slim) := hS.comp hφ.tendsto_atTop
  have hdφ : Tendsto (d ∘ φ) atTop (𝓝 dlim) := hd.comp hφ.tendsto_atTop
  have hlevφ : Tendsto (spikeLev ∘ φ) atTop atTop := hlev.comp hφ.tendsto_atTop
  have hgap : Tendsto (fun n => (S ∘ φ) n - 1) atTop (𝓝 (Slim - 1)) :=
    hSφ.sub_const 1
  have hbound := tendsto_spikeBound_zero hSφ hdφ hx hlevφ
  obtain ⟨y, hy, hyperp, hyform⟩ := exists_perp_refusal_of_tendsto hgap hdφ
    (x := x ∘ φ) (fun n => hunit (φ n)) (fun n => hperp (φ n)) hbound
    (fun n => hle (φ n))
  exact ⟨y, hy, hyperp, hyform⟩

/-- A refusal probe normalizes to a unit probe: the bound is homogeneous of
degree two on both sides. -/
theorem exists_unit_probe_of_refusal_probe
    {S : Matrix (Fin 3) (Fin 3) ℝ} {d x : Fin 3 → ℝ} {den : ℝ}
    (hx : x ≠ 0) (hperp : x ⬝ᵥ d = 0)
    (hle : x ⬝ᵥ ((S - 1) *ᵥ x) ≤ (x ⬝ᵥ (S *ᵥ d)) ^ 2 / den) :
    ∃ y : Fin 3 → ℝ, y ⬝ᵥ y = 1 ∧ y ⬝ᵥ d = 0
      ∧ y ⬝ᵥ ((S - 1) *ᵥ y) ≤ (y ⬝ᵥ (S *ᵥ d)) ^ 2 / den := by
  have hpos : 0 < x ⬝ᵥ x := by
    rcases (dotProduct_self_nonneg x).lt_or_eq with h | h
    · exact h
    · exact absurd (dotProduct_self_eq_zero.mp h.symm) hx
  set c : ℝ := (Real.sqrt (x ⬝ᵥ x))⁻¹ with hc
  have hsqrt : Real.sqrt (x ⬝ᵥ x) ^ 2 = x ⬝ᵥ x := Real.sq_sqrt hpos.le
  have hsqrtPos : 0 < Real.sqrt (x ⬝ᵥ x) := Real.sqrt_pos.mpr hpos
  have hcsq : c ^ 2 * (x ⬝ᵥ x) = 1 := by
    rw [hc, inv_pow, inv_mul_eq_div,
      div_eq_one_iff_eq (ne_of_gt (pow_pos hsqrtPos 2))]
    exact hsqrt.symm
  refine ⟨c • x, ?_, ?_, ?_⟩
  · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      ← pow_two, hcsq]
  · rw [smul_dotProduct, smul_eq_mul, hperp, mul_zero]
  · have hscaled := mul_le_mul_of_nonneg_left hle (sq_nonneg c)
    calc (c • x) ⬝ᵥ ((S - 1) *ᵥ (c • x))
        = c ^ 2 * (x ⬝ᵥ ((S - 1) *ᵥ x)) := by
          rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
            smul_eq_mul]
          ring
      _ ≤ c ^ 2 * ((x ⬝ᵥ (S *ᵥ d)) ^ 2 / den) := hscaled
      _ = ((c • x) ⬝ᵥ (S *ᵥ d)) ^ 2 / den := by
          rw [smul_dotProduct, smul_eq_mul]
          ring

/-- The atom matrix is continuous. -/
theorem continuous_atomMatrix : Continuous fun v : Fin 3 → ℝ => atomMatrix v :=
  continuous_id.matrix_vecMulVec continuous_id

/-- **LIMITS OF SPIKE-CARRYING TIES SATISFY THE LIMIT REFUSALS.**  Along a
sequence of ties whose atom `e` is a spike with leverage tending to infinity,
with converging spike directions and converging base atoms, every base pair
of the limit has a unit probe orthogonal to the limit direction with
nonpositive pair compression.  This is the refusal hypothesis of
`isTie_of_perpRefusals`. -/
theorem exists_perp_refusal_of_spike_isTie_seq
    (D : ℕ → WeightedDesign 6 3) {e : Fin 6}
    {spikeLev : ℕ → ℝ} (hlev : Tendsto spikeLev atTop atTop)
    {d : ℕ → Fin 3 → ℝ} {dlim : Fin 3 → ℝ} (hd : Tendsto d atTop (𝓝 dlim))
    (hunit : ∀ n, d n ⬝ᵥ d n = 1)
    (hatom : ∀ n, (D n).atom e = Real.sqrt (spikeLev n) • d n)
    (htie : ∀ n, IsTie (D n))
    {g : Fin 6 → Fin 3 → ℝ}
    (hg : ∀ i, i ≠ e → Tendsto (fun n => (D n).atom i) atTop (𝓝 (g i)))
    {i j : Fin 6} (hij : i ≠ j) (hie : i ≠ e) (hje : j ≠ e) :
    ∃ xlim : Fin 3 → ℝ, xlim ⬝ᵥ xlim = 1 ∧ xlim ⬝ᵥ dlim = 0
      ∧ xlim ⬝ᵥ ((atomMatrix (g i) + atomMatrix (g j) - 1) *ᵥ xlim) ≤ 0 := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlev.eventually (eventually_gt_atTop 1))
  have hshift : Tendsto (fun n => n + N) atTop atTop := tendsto_add_atTop_nat N
  -- the finite probes, shifted past the threshold
  have hprobe : ∀ n, ∃ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 ∧ x ⬝ᵥ d (n + N) = 0
      ∧ x ⬝ᵥ ((subsetSum (D (n + N)) {i, j} - 1) *ᵥ x)
          ≤ (x ⬝ᵥ (subsetSum (D (n + N)) {i, j} *ᵥ d (n + N))) ^ 2
            / (d (n + N) ⬝ᵥ (subsetSum (D (n + N)) {i, j} *ᵥ d (n + N))
                + spikeLev (n + N) - 1) := by
    intro n
    obtain ⟨x, hx, hperp, hle⟩ := exists_pair_compression_bound_of_spike_isTie
      (D (n + N)) (hN (n + N) (Nat.le_add_left N n)) (hunit (n + N))
      (hatom (n + N)) (htie (n + N)) hij hie hje
    exact exists_unit_probe_of_refusal_probe hx hperp hle
  choose x hxunit hxperp hxle using hprobe
  have hS : Tendsto (fun n => subsetSum (D (n + N)) {i, j}) atTop
      (𝓝 (atomMatrix (g i) + atomMatrix (g j))) := by
    have hi : Tendsto (fun n => atomMatrix ((D (n + N)).atom i)) atTop
        (𝓝 (atomMatrix (g i))) :=
      (continuous_atomMatrix.tendsto (g i)).comp ((hg i hie).comp hshift)
    have hj : Tendsto (fun n => atomMatrix ((D (n + N)).atom j)) atTop
        (𝓝 (atomMatrix (g j))) :=
      (continuous_atomMatrix.tendsto (g j)).comp ((hg j hje).comp hshift)
    refine (hi.add hj).congr fun n => ?_
    rw [subsetSum, Finset.sum_pair hij]
  exact exists_perp_refusal_of_spikeBounds hS (hd.comp hshift) (hlev.comp hshift)
    hxunit hxperp hxle

end Gtz
