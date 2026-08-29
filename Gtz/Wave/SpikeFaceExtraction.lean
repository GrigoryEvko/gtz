/-
# Extraction of the limit object on a floored spike face

A sequence of `(6,3)` designs with one designated spike label `e` and base
weights bounded below has bounded base atoms: the weighted leverage of every
atom is at most one, so a base atom of weight at least `w₀` has leverage at
most `1 / w₀`.  Together with the unit spike directions, the weights, and
the shares, the base data live in a compact set.  A subsequence therefore
converges.

The module lands that extraction and the two closed laws that the limit
inherits: the defect Parseval equation of the base, and the weight floor.
It is the compactness half of the finite-weight wedge on a floored face.
-/
import Gtz.Wave.SpikeRefusalLimit

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix Filter Topology

/-- The base atoms of a design, with the spike label erased to zero. -/
def baseAtom (D : WeightedDesign 6 3) (e : Fin 6) (i : Fin 6) : Fin 3 → ℝ :=
  if i = e then 0 else D.atom i

theorem baseAtom_of_ne (D : WeightedDesign 6 3) {e i : Fin 6} (hie : i ≠ e) :
    baseAtom D e i = D.atom i := by
  simp [baseAtom, hie]

/-- The leverage of an atom is at most the reciprocal of its weight. -/
theorem leverage_le_inv_weight {m k : ℕ} (D : WeightedDesign m k) (i : Fin m) :
    leverageOf (D.atom i) ≤ 1 / D.weight i := by
  rw [le_div_iff₀ (D.weight_pos i), mul_comm]
  exact weighted_leverage_le_one D i

/-- Every coordinate of an atom with weight at least `w₀` is bounded by
`sqrt (1 / w₀)`. -/
theorem abs_atom_coord_le_of_weight_floor {m k : ℕ} (D : WeightedDesign m k)
    {w₀ : ℝ} (hw₀ : 0 < w₀) {i : Fin m} (hfloor : w₀ ≤ D.weight i)
    (coord : Fin k) : |D.atom i coord| ≤ Real.sqrt (1 / w₀) := by
  apply Real.abs_le_sqrt
  have hsq : D.atom i coord ^ 2 ≤ leverageOf (D.atom i) := by
    rw [leverageOf_eq_dotProduct, dotProduct, pow_two]
    exact Finset.single_le_sum (fun j _ => mul_self_nonneg (D.atom i j))
      (Finset.mem_univ coord)
  have hlev := leverage_le_inv_weight D i
  have hinv : 1 / D.weight i ≤ 1 / w₀ :=
    one_div_le_one_div_of_le hw₀ hfloor
  linarith

/-- The type of the extracted base data: base atoms, weights, spike
direction, share. -/
abbrev SpikeFaceData : Type :=
  (Fin 6 → Fin 3 → ℝ) × (Fin 6 → ℝ) × (Fin 3 → ℝ) × ℝ

/-- The compact box that holds the base data of a floored sequence. -/
def spikeFaceBox (R : ℝ) : Set SpikeFaceData :=
  Metric.closedBall (0 : Fin 6 → Fin 3 → ℝ) R ×ˢ
    (Metric.closedBall (0 : Fin 6 → ℝ) 1 ×ˢ
      (unitDotSphere ×ˢ Set.Icc (0 : ℝ) 1))

theorem isCompact_spikeFaceBox (R : ℝ) : IsCompact (spikeFaceBox R) :=
  (isCompact_closedBall _ _).prod
    ((isCompact_closedBall _ _).prod (isCompact_unitDotSphere.prod isCompact_Icc))

/-- The base data of a design on a floored face lie in the box. -/
theorem spikeFaceData_mem_box (D : WeightedDesign 6 3) (e : Fin 6)
    {d : Fin 3 → ℝ} (hunit : d ⬝ᵥ d = 1) {σ : ℝ} (hσ : σ ∈ Set.Icc (0 : ℝ) 1)
    {w₀ : ℝ} (hw₀ : 0 < w₀) (hfloor : ∀ i, i ≠ e → w₀ ≤ D.weight i) :
    ((baseAtom D e, D.weight, d, σ) : SpikeFaceData)
      ∈ spikeFaceBox (Real.sqrt (1 / w₀)) := by
  refine ⟨?_, ?_, hunit, hσ⟩
  · rw [Metric.mem_closedBall, dist_zero_right,
      pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro coord
    rw [Real.norm_eq_abs]
    show |baseAtom D e i coord| ≤ Real.sqrt (1 / w₀)
    by_cases hie : i = e
    · simp [baseAtom, hie]
    · rw [baseAtom_of_ne D hie]
      exact abs_atom_coord_le_of_weight_floor D hw₀ (hfloor i hie) coord
  · rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    show ‖D.weight i‖ ≤ 1
    rw [Real.norm_eq_abs, abs_le]
    have hpos := D.weight_pos i
    have hle : D.weight i ≤ 1 := by
      rw [← D.weight_sum_one]
      exact Finset.single_le_sum (fun j _ => (D.weight_pos j).le) (Finset.mem_univ i)
    constructor <;> linarith

/-- **THE EXTRACTION.**  On a floored spike face a sequence of designs has
a subsequence whose base atoms, weights, spike directions, and shares all
converge.  The limit direction is a unit vector and the limit share lies in
`[0, 1]`. -/
theorem exists_convergent_subseq_of_weight_floor
    (D : ℕ → WeightedDesign 6 3) (e : Fin 6)
    {d : ℕ → Fin 3 → ℝ} (hunit : ∀ n, d n ⬝ᵥ d n = 1)
    {σ : ℕ → ℝ} (hσ : ∀ n, σ n ∈ Set.Icc (0 : ℝ) 1)
    {w₀ : ℝ} (hw₀ : 0 < w₀) (hfloor : ∀ n i, i ≠ e → w₀ ≤ (D n).weight i) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ (g : Fin 6 → Fin 3 → ℝ) (t : Fin 6 → ℝ) (dlim : Fin 3 → ℝ) (σlim : ℝ),
        (∀ i, i ≠ e → Tendsto (fun n => (D (φ n)).atom i) atTop (𝓝 (g i)))
        ∧ (∀ i, Tendsto (fun n => (D (φ n)).weight i) atTop (𝓝 (t i)))
        ∧ Tendsto (d ∘ φ) atTop (𝓝 dlim) ∧ dlim ⬝ᵥ dlim = 1
        ∧ Tendsto (σ ∘ φ) atTop (𝓝 σlim) ∧ σlim ∈ Set.Icc (0 : ℝ) 1 := by
  let tup : ℕ → SpikeFaceData := fun n => (baseAtom (D n) e, (D n).weight, d n, σ n)
  have hmem : ∀ n, tup n ∈ spikeFaceBox (Real.sqrt (1 / w₀)) := fun n =>
    spikeFaceData_mem_box (D n) e (hunit n) (hσ n) hw₀ (hfloor n)
  obtain ⟨⟨g, t, dlim, σlim⟩, hlimMem, φ, hφ, hlim⟩ :=
    (isCompact_spikeFaceBox (Real.sqrt (1 / w₀))).tendsto_subseq hmem
  obtain ⟨-, -, hdlim, hσlim⟩ := hlimMem
  refine ⟨φ, hφ, g, t, dlim, σlim, ?_, ?_, ?_, hdlim, ?_, hσlim⟩
  · intro i hie
    have hatoms : Tendsto (fun n => baseAtom (D (φ n)) e) atTop (𝓝 g) := hlim.fst_nhds
    have hcomp := tendsto_pi_nhds.mp hatoms i
    refine hcomp.congr fun n => ?_
    exact baseAtom_of_ne (D (φ n)) hie
  · intro i
    have hweights : Tendsto (fun n => (D (φ n)).weight) atTop (𝓝 t) :=
      hlim.snd_nhds.fst_nhds
    exact tendsto_pi_nhds.mp hweights i
  · exact hlim.snd_nhds.snd_nhds.fst_nhds
  · exact hlim.snd_nhds.snd_nhds.snd_nhds

/-- The base of a design with a spike atom satisfies the defect Parseval
equation exactly: the spike carries the rank-one defect `σ d d^T` with
`σ = t_e L`. -/
theorem defectParseval_of_spike (D : WeightedDesign 6 3) {e : Fin 6}
    {spikeLev : ℝ} (hlev : 0 ≤ spikeLev) {d : Fin 3 → ℝ}
    (hatom : D.atom e = Real.sqrt spikeLev • d) :
    ∑ i ∈ Finset.univ.erase e, D.weight i • atomMatrix (D.atom i)
      = 1 - (D.weight e * spikeLev) • atomMatrix d := by
  have hparseval := D.isParseval
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e)] at hparseval
  rw [hatom, atomMatrix_smul, Real.sq_sqrt hlev, smul_smul] at hparseval
  rw [eq_sub_iff_add_eq, add_comm]
  exact hparseval

/-- **THE LIMIT INHERITS THE DEFECT PARSEVAL EQUATION.** -/
theorem defectParseval_of_tendsto
    (D : ℕ → WeightedDesign 6 3) (e : Fin 6)
    {spikeLev : ℕ → ℝ} (hlev : ∀ n, 0 ≤ spikeLev n)
    {d : ℕ → Fin 3 → ℝ} (hatom : ∀ n, (D n).atom e = Real.sqrt (spikeLev n) • d n)
    {g : Fin 6 → Fin 3 → ℝ}
    (hg : ∀ i, i ≠ e → Tendsto (fun n => (D n).atom i) atTop (𝓝 (g i)))
    {t : Fin 6 → ℝ} (ht : ∀ i, Tendsto (fun n => (D n).weight i) atTop (𝓝 (t i)))
    {dlim : Fin 3 → ℝ} (hd : Tendsto d atTop (𝓝 dlim))
    {σlim : ℝ} (hσ : Tendsto (fun n => (D n).weight e * spikeLev n) atTop (𝓝 σlim)) :
    ∑ i ∈ Finset.univ.erase e, t i • atomMatrix (g i)
      = 1 - σlim • atomMatrix dlim := by
  have hleft : Tendsto
      (fun n => ∑ i ∈ Finset.univ.erase e, (D n).weight i • atomMatrix ((D n).atom i))
      atTop (𝓝 (∑ i ∈ Finset.univ.erase e, t i • atomMatrix (g i))) := by
    refine tendsto_finsetSum _ fun i hi => ?_
    have hie : i ≠ e := Finset.ne_of_mem_erase hi
    exact (ht i).smul ((continuous_atomMatrix.tendsto (g i)).comp (hg i hie))
  have hright : Tendsto
      (fun n => (1 : Matrix (Fin 3) (Fin 3) ℝ) - ((D n).weight e * spikeLev n) • atomMatrix (d n))
      atTop (𝓝 (1 - σlim • atomMatrix dlim)) :=
    tendsto_const_nhds.sub (hσ.smul ((continuous_atomMatrix.tendsto dlim).comp hd))
  have hcongr : (fun n => ∑ i ∈ Finset.univ.erase e, (D n).weight i • atomMatrix ((D n).atom i))
      = fun n => (1 : Matrix (Fin 3) (Fin 3) ℝ) - ((D n).weight e * spikeLev n) • atomMatrix (d n) := by
    funext n
    exact defectParseval_of_spike (D n) (hlev n) (hatom n)
  rw [hcongr] at hleft
  exact tendsto_nhds_unique hleft hright

/-- **THE LIMIT WEIGHTS.**  The limit weights sum to one, the base weights keep
the floor, and a vanishing spike weight has limit zero. -/
theorem limit_weights_of_tendsto
    (D : ℕ → WeightedDesign 6 3) (e : Fin 6)
    {t : Fin 6 → ℝ} (ht : ∀ i, Tendsto (fun n => (D n).weight i) atTop (𝓝 (t i)))
    {w₀ : ℝ} (hfloor : ∀ n i, i ≠ e → w₀ ≤ (D n).weight i)
    (hlight : Tendsto (fun n => (D n).weight e) atTop (𝓝 0)) :
    (∑ i, t i = 1) ∧ (∀ i, i ≠ e → w₀ ≤ t i) ∧ t e = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · have hsum : Tendsto (fun n => ∑ i, (D n).weight i) atTop (𝓝 (∑ i, t i)) :=
      tendsto_finsetSum _ fun i _ => ht i
    have hone : Tendsto (fun n => ∑ i, (D n).weight i) atTop (𝓝 1) := by
      simp only [WeightedDesign.weight_sum_one]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique hsum hone
  · intro i hie
    exact ge_of_tendsto' (ht i) fun n => hfloor n i hie
  · exact tendsto_nhds_unique (ht e) hlight

end Gtz
