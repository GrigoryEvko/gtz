/-
# The triple refusal of the limit, from the pair family

The refusal of a triple is a closed condition: a triple whose gap is not
positive definite has a unit probe with nonpositive form, and the unit sphere
is compact.  So the refusals of a sequence of ties pass to the limit with no
extra hypothesis.

The determinant sign is a different statement.  The landed pair criterion
reads the strict domination of a triple as three inequalities: the first
excess, the first pair minor, and the triple determinant.  A refused triple
whose first excess and first pair minor are positive therefore has a
nonpositive determinant.

Consequently the distinct-label triple refusal of the limit base follows from
the strict pair family at the limit.  This replaces an opaque hypothesis of
the join by the campaign's named pair residual, read at the limit object.
-/
import Gtz.Wave.SpikeFaceMomentMargin

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix Filter Topology

/-- A refused symmetric matrix has a unit probe with nonpositive form. -/
theorem exists_unit_form_nonpos_of_not_posDef {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hsym : M.IsHermitian) (hnot : ¬ M.PosDef) :
    ∃ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 ∧ x ⬝ᵥ (M *ᵥ x) ≤ 0 := by
  rw [Matrix.posDef_iff_dotProduct_mulVec] at hnot
  push Not at hnot
  obtain ⟨x, hx, hle⟩ := hnot hsym
  rw [star_trivial] at hle
  have hpos : 0 < x ⬝ᵥ x := by
    rcases (dotProduct_self_nonneg x).lt_or_eq with h | h
    · exact h
    · exact absurd (dotProduct_self_eq_zero.mp h.symm) hx
  set c : ℝ := (Real.sqrt (x ⬝ᵥ x))⁻¹ with hc
  have hsqrtPos : 0 < Real.sqrt (x ⬝ᵥ x) := Real.sqrt_pos.mpr hpos
  have hcsq : c ^ 2 * (x ⬝ᵥ x) = 1 := by
    rw [hc, inv_pow, inv_mul_eq_div,
      div_eq_one_iff_eq (ne_of_gt (pow_pos hsqrtPos 2))]
    exact (Real.sq_sqrt hpos.le).symm
  refine ⟨c • x, ?_, ?_⟩
  · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      ← pow_two, hcsq]
  · rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, ← mul_assoc, ← pow_two]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg c) hle

/-- **THE REFUSAL IS CLOSED.**  A limit of refused matrices is refused. -/
theorem not_posDef_of_tendsto_of_not_posDef
    {M : ℕ → Matrix (Fin 3) (Fin 3) ℝ} {Mlim : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : Tendsto M atTop (𝓝 Mlim))
    (hsym : ∀ n, (M n).IsHermitian) (hnot : ∀ n, ¬ (M n).PosDef) :
    ¬ Mlim.PosDef := by
  have hprobe : ∀ n, ∃ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 ∧ x ⬝ᵥ (M n *ᵥ x) ≤ 0 :=
    fun n => exists_unit_form_nonpos_of_not_posDef (hsym n) (hnot n)
  choose x hxunit hxle using hprobe
  obtain ⟨xlim, hmem, φ, hφ, hx⟩ :=
    isCompact_unitDotSphere.tendsto_subseq (x := x) (fun n => hxunit n)
  have hMφ : Tendsto (M ∘ φ) atTop (𝓝 Mlim) := hM.comp hφ.tendsto_atTop
  have hcont : Continuous
      fun p : (Fin 3 → ℝ) × Matrix (Fin 3) (Fin 3) ℝ => p.1 ⬝ᵥ (p.2 *ᵥ p.1) :=
    continuous_fst.dotProduct (continuous_snd.matrix_mulVec continuous_fst)
  have hlim : Tendsto (fun n => (x ∘ φ) n ⬝ᵥ ((M ∘ φ) n *ᵥ (x ∘ φ) n)) atTop
      (𝓝 (xlim ⬝ᵥ (Mlim *ᵥ xlim))) :=
    (hcont.tendsto (xlim, Mlim)).comp (hx.prodMk_nhds hMφ)
  have hform : xlim ⬝ᵥ (Mlim *ᵥ xlim) ≤ 0 :=
    le_of_tendsto' hlim fun n => hxle (φ n)
  intro hposDef
  have hunitLim : xlim ⬝ᵥ xlim = 1 := hmem
  have hxne : xlim ≠ 0 := by
    intro hzero
    rw [hzero, zero_dotProduct] at hunitLim
    exact zero_ne_one hunitLim
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hposDef).2 hxne
  rw [star_trivial] at hpos
  exact absurd hform (not_le.mpr hpos)

/-- The triple Gram of three vectors is continuous. -/
theorem continuous_tripleGram : Continuous
    fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
      tripleGram p.1 p.2.1 p.2.2 := by
  refine continuous_matrix fun row column => ?_
  have hentry : ∀ p : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ),
      tripleGram p.1 p.2.1 p.2.2 row column
        = (![p.1, p.2.1, p.2.2] row) ⬝ᵥ (![p.1, p.2.1, p.2.2] column) :=
    fun p => tripleGram_apply p.1 p.2.1 p.2.2 row column
  simp only [hentry]
  fin_cases row <;> fin_cases column <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons] <;>
    first
      | exact continuous_fst.dotProduct continuous_fst
      | exact continuous_fst.dotProduct (continuous_fst.comp continuous_snd)
      | exact continuous_fst.dotProduct (continuous_snd.comp continuous_snd)
      | exact (continuous_fst.comp continuous_snd).dotProduct continuous_fst
      | exact (continuous_fst.comp continuous_snd).dotProduct
          (continuous_fst.comp continuous_snd)
      | exact (continuous_fst.comp continuous_snd).dotProduct
          (continuous_snd.comp continuous_snd)
      | exact (continuous_snd.comp continuous_snd).dotProduct continuous_fst
      | exact (continuous_snd.comp continuous_snd).dotProduct
          (continuous_fst.comp continuous_snd)
      | exact (continuous_snd.comp continuous_snd).dotProduct
          (continuous_snd.comp continuous_snd)

/-- **THE TRIPLE REFUSAL OF A LIMIT OF TIES.**  A limit of designs whose
triples are all refused has refused limit triples.  No pair hypothesis and no
primitivity occurs. -/
theorem not_posDef_tripleGram_of_tendsto
    (D : ℕ → WeightedDesign 6 3) {i j k : Fin 6}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (htie : ∀ n, IsTie (D n))
    {gi gj gk : Fin 3 → ℝ}
    (hi : Tendsto (fun n => (D n).atom i) atTop (𝓝 gi))
    (hj : Tendsto (fun n => (D n).atom j) atTop (𝓝 gj))
    (hk : Tendsto (fun n => (D n).atom k) atTop (𝓝 gk)) :
    ¬ (tripleGram gi gj gk - 1).PosDef := by
  have hnot : ∀ n, ¬ (tripleGram ((D n).atom i) ((D n).atom j) ((D n).atom k)
      - 1).PosDef := by
    intro n hposDef
    exact (htie n).2 ({i, j, k} : Finset (Fin 6)) (card_triple_eq hij hik hjk)
      ((subsetSum_posDef_iff_tripleGram (D n) i j k hij hik hjk).mpr hposDef)
  have hsym : ∀ n, (tripleGram ((D n).atom i) ((D n).atom j) ((D n).atom k)
      - 1).IsHermitian := fun n =>
    tripleGram_sub_one_symm ((D n).atom i) ((D n).atom j) ((D n).atom k)
  have hlim : Tendsto
      (fun n => tripleGram ((D n).atom i) ((D n).atom j) ((D n).atom k) - 1)
      atTop (𝓝 (tripleGram gi gj gk - 1)) :=
    ((continuous_tripleGram.tendsto (gi, gj, gk)).comp
      (hi.prodMk_nhds (hj.prodMk_nhds hk))).sub_const 1
  exact not_posDef_of_tendsto_of_not_posDef hlim hsym hnot

/-- **THE PAIR FAMILY GIVES THE DISTINCT TRIPLE REFUSAL.**  A refused triple
whose first excess and first pair minor are positive has a nonpositive
determinant. -/
theorem tripleGapDet_nonpos_of_not_posDef_of_pairMinor_pos
    {a b c : Fin 3 → ℝ} (hheavy : 1 < leverageOf a)
    (hminor : 0 < pairGapMinor a b)
    (hnot : ¬ (tripleGram a b c - 1).PosDef) :
    tripleGapDet a b c ≤ 0 := by
  by_contra hpos
  push Not at hpos
  exact hnot ((tripleGram_posDef_iff_pairVocabulary a b c).mpr
    ⟨by linarith, hminor, hpos⟩)

/-- **THE LIMIT REFUSAL FROM THE LIMIT PAIR FAMILY.**  At a limit of ties whose
base atoms are strictly heavy and whose base pair minors are positive, every
distinct base triple has a nonpositive gap determinant.  This is the
`DistinctTripleRefusal` of the join, from the pair family alone. -/
theorem distinctTripleRefusal_of_limit_pairFamily
    (D : ℕ → WeightedDesign 6 3) (e : Fin 6)
    (htie : ∀ n, IsTie (D n))
    {g : Fin 6 → Fin 3 → ℝ}
    (hg : ∀ i, i ≠ e → Tendsto (fun n => (D n).atom i) atTop (𝓝 (g i)))
    (hheavy : ∀ j : Fin 5, 1 < leverageOf (g (e.succAbove j)))
    (hminor : ∀ j k : Fin 5, j ≠ k →
      0 < pairGapMinor (g (e.succAbove j)) (g (e.succAbove k))) :
    DistinctTripleRefusal (fun j => g (e.succAbove j)) := by
  intro first second third hfs hft hst
  have hne : ∀ {u v : Fin 5}, u ≠ v → e.succAbove u ≠ e.succAbove v :=
    fun huv => Fin.succAbove_right_injective.ne huv
  exact tripleGapDet_nonpos_of_not_posDef_of_pairMinor_pos (hheavy first)
    (hminor first second hfs)
    (not_posDef_tripleGram_of_tendsto D (hne hfs) (hne hft) (hne hst) htie
      (hg _ (Fin.succAbove_ne e first)) (hg _ (Fin.succAbove_ne e second))
      (hg _ (Fin.succAbove_ne e third)))

end Gtz
