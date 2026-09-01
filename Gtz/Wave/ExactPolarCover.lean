/-
# The polar cover at the exact margin

The landed polar cover `Gtz.exists_polarCover_margin_of_share` carries a free
parameter `share` in `(0, t_pole)` and covers the orthogonal hyperplane of the
pole with margin `(t_pole - share) / (1 - t_pole)`.  This module removes the
parameter.  `Gtz.exists_exactPolarCover` covers with the exact margin
`t_pole / (1 - t_pole)`, which is the margin of the rank-down design that the
other atoms form in the hyperplane.

## The proof

The coverings are finitely many.  Along the shares `t_pole / (n + 2)` some
covering occurs for infinitely many `n`, and for that covering the margin
inequality holds with a defect `t_pole |p|^2 / ((n + 2)(1 - t_pole))` for
unbounded `n`.  So it holds with no defect.

## What a tie must obey

`Gtz.posDef_insert_of_polarCover` lifts an exact cover to a STRICT dominator
through the pole as soon as its tilt, the total squared pairing of the cover
with the pole, is below the budget `t l (l - 1) / (1 - t)`.  A tie has no
strict dominator, so at a tie every exact polar cover has tilt at least the
full budget (`Gtz.exactPolarCover_tilt_ge_of_isTie`).  Parseval caps the
weighted tilt of the other atoms by `l (1 - t l)`, so the cover holds an atom
of weight at most `(1 - t)(1 - t l) / (t (l - 1))`
(`Gtz.exactPolarCover_light_atom_of_isTie`).  At the symmetric spike corner
this bound is `0.006` against spike weights near `0.004`.
-/
import Gtz.Reduction.PolarTiltLedger
import Gtz.Reduction.PolarCoverDescent
import Gtz.Reduction.Reductions
import Gtz.Wave.LeverageCeiling

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

open Matrix

variable {size rank : ℕ}

/-! ## 1. The exact margin -/

/-- **THE POLAR COVER AT THE EXACT MARGIN.**  A card `rank - 1` set of other
atoms covers the orthogonal hyperplane of a long pole with margin
`t_pole / (1 - t_pole)`, with no share parameter. -/
theorem exists_exactPolarCover (hrank : 2 ≤ rank)
    (hpredecessor : GtzWeightedAll (rank - 1))
    (design : WeightedDesign size rank) {pole : Fin size}
    (hlong : 1 < design.atom pole ⬝ᵥ design.atom pole) :
    ∃ covering : Finset (Fin size), covering.card = rank - 1 ∧ pole ∉ covering
      ∧ ∀ probe : Fin rank → ℝ, probe ⬝ᵥ design.atom pole = 0 →
          (1 + design.weight pole / (1 - design.weight pole)) * (probe ⬝ᵥ probe)
            ≤ ∑ label ∈ covering, (design.atom label ⬝ᵥ probe) ^ 2 := by
  classical
  have hweightPos := design.weight_pos pole
  have hweightLt := weight_lt_one_of_one_lt_selfDotProduct design hlong
  have hden : (0 : ℝ) < 1 - design.weight pole := by linarith
  have hshare : ∀ n : ℕ, 0 < design.weight pole / ((n : ℝ) + 2)
      ∧ design.weight pole / ((n : ℝ) + 2) < design.weight pole := by
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    refine ⟨div_pos hweightPos hn, ?_⟩
    rw [div_lt_iff₀ hn]
    have hcast : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  choose cover hcover using fun n : ℕ =>
    exists_polarCover_margin_of_share hrank hpredecessor design hlong (hshare n).1 (hshare n).2
  obtain ⟨C, hC⟩ := Finite.exists_infinite_fiber cover
  have hinf : (cover ⁻¹' {C}).Infinite := Set.infinite_coe_iff.mp hC
  obtain ⟨n₀, hn₀⟩ := hinf.nonempty
  have hn₀' : cover n₀ = C := hn₀
  refine ⟨C, ?_, ?_, ?_⟩
  · rw [← hn₀']
    exact (hcover n₀).1
  · rw [← hn₀']
    exact (hcover n₀).2.1
  · intro probe hprobe
    by_contra hlt
    push Not at hlt
    set total := ∑ label ∈ C, (design.atom label ⬝ᵥ probe) ^ 2 with htotal
    set excess := design.weight pole / (1 - design.weight pole) * (probe ⬝ᵥ probe)
      with hexcess
    set gap := (1 + design.weight pole / (1 - design.weight pole)) * (probe ⬝ᵥ probe) - total
      with hgap
    have hgapPos : 0 < gap := by rw [hgap]; linarith
    have hexcessNonneg : 0 ≤ excess := by
      rw [hexcess]
      exact mul_nonneg (div_nonneg hweightPos.le hden.le) (dotProduct_self_nonneg probe)
    obtain ⟨n, hnmem, hnbig⟩ := hinf.exists_gt ⌈excess / gap⌉₊
    have hn : cover n = C := hnmem
    have hbound := (hcover n).2.2 probe hprobe
    rw [hn] at hbound
    have hnpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hsplit : (1 + (design.weight pole - design.weight pole / ((n : ℝ) + 2))
          / (1 - design.weight pole)) * (probe ⬝ᵥ probe)
        = (1 + design.weight pole / (1 - design.weight pole)) * (probe ⬝ᵥ probe)
          - excess / ((n : ℝ) + 2) := by
      rw [hexcess]
      field_simp
      ring
    rw [hsplit] at hbound
    have hgapLe : gap * ((n : ℝ) + 2) ≤ excess := by
      have h1 : gap ≤ excess / ((n : ℝ) + 2) := by rw [hgap]; linarith
      rwa [le_div_iff₀ hnpos] at h1
    have hceil : excess / gap ≤ (⌈excess / gap⌉₊ : ℝ) := Nat.le_ceil _
    have hcastLt : ((⌈excess / gap⌉₊ : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast hnbig
    have hlt2 : excess < gap * ((n : ℝ) + 2) := by
      have h2 : excess / gap < (n : ℝ) + 2 := by linarith
      rw [div_lt_iff₀ hgapPos] at h2
      linarith
    linarith

/-! ## 2. The tie laws at an exact cover -/

/-- **A TIE FORCES THE FULL TILT.**  At a rank-three tie, every exact polar
cover at a long pole has tilt at least the full budget `t l (l - 1) / (1 - t)`.
A smaller tilt lifts the cover to a strict dominator through the pole, and a
tie has none. -/
theorem exactPolarCover_tilt_ge_of_isTie (design : WeightedDesign size 3)
    (htie : IsTie design) {pole : Fin size}
    (hlong : 1 < design.atom pole ⬝ᵥ design.atom pole) :
    ∃ covering : Finset (Fin size), covering.card = 2 ∧ pole ∉ covering
      ∧ (∀ probe : Fin 3 → ℝ, probe ⬝ᵥ design.atom pole = 0 →
          (1 + design.weight pole / (1 - design.weight pole)) * (probe ⬝ᵥ probe)
            ≤ ∑ label ∈ covering, (design.atom label ⬝ᵥ probe) ^ 2)
      ∧ design.weight pole / (1 - design.weight pole)
          * (design.atom pole ⬝ᵥ design.atom pole)
          * (design.atom pole ⬝ᵥ design.atom pole - 1)
        ≤ ∑ label ∈ covering, (design.atom label ⬝ᵥ design.atom pole) ^ 2 := by
  classical
  obtain ⟨covering, hcard, hnotMem, hcover⟩ :=
    exists_exactPolarCover (rank := 3) (by norm_num) (by simpa using gtz_rank_two)
      design hlong
  refine ⟨covering, hcard, hnotMem, hcover, ?_⟩
  by_contra hlt
  push Not at hlt
  have hweightPos := design.weight_pos pole
  have hweightLt := weight_lt_one_of_one_lt_selfDotProduct design hlong
  have hmargin : 0 < design.weight pole / (1 - design.weight pole) :=
    div_pos hweightPos (by linarith)
  have hposDef := posDef_insert_of_polarCover design hnotMem hlong hmargin hcover hlt
  refine htie.2 (insert pole covering) ?_ hposDef
  rw [Finset.card_insert_of_notMem hnotMem, hcard]

/-- **THE COVER HOLDS A LIGHT ATOM.**  At a rank-three tie, the exact polar
cover at a long pole contains an atom whose weight is at most
`(1 - t)(1 - t l) / (t (l - 1))`.  Parseval caps the weighted tilt of the other
atoms by `l (1 - t l)`, and the full tilt of the cover is at least
`t l (l - 1) / (1 - t)`. -/
theorem exactPolarCover_light_atom_of_isTie (design : WeightedDesign size 3)
    (htie : IsTie design) {pole : Fin size}
    (hlong : 1 < design.atom pole ⬝ᵥ design.atom pole) :
    ∃ covering : Finset (Fin size), covering.card = 2 ∧ pole ∉ covering
      ∧ ∃ light ∈ covering,
          design.weight light * (design.weight pole * leverageOf (design.atom pole)
              * (leverageOf (design.atom pole) - 1))
            ≤ (1 - design.weight pole) * leverageOf (design.atom pole)
              * (1 - design.weight pole * leverageOf (design.atom pole)) := by
  classical
  obtain ⟨covering, hcard, hnotMem, -, htilt⟩ :=
    exactPolarCover_tilt_ge_of_isTie design htie hlong
  refine ⟨covering, hcard, hnotMem, ?_⟩
  have hweightPos := design.weight_pos pole
  have hweightLt := weight_lt_one_of_one_lt_selfDotProduct design hlong
  have hden : (0 : ℝ) < 1 - design.weight pole := by linarith
  have hlev : design.atom pole ⬝ᵥ design.atom pole = leverageOf (design.atom pole) :=
    dotProduct_self_eq_leverage _
  rw [hlev] at htilt hlong
  -- the weighted tilt over the other atoms
  have hrow := sum_erase_weight_mul_sq_pairing_eq design pole
  have hsub : covering ⊆ Finset.univ.erase pole := fun c hc =>
    Finset.mem_erase.mpr ⟨fun h => hnotMem (h ▸ hc), Finset.mem_univ c⟩
  have hweighted : ∑ label ∈ covering,
      design.weight label * (design.atom pole ⬝ᵥ design.atom label) ^ 2
      ≤ leverageOf (design.atom pole)
        - design.weight pole * leverageOf (design.atom pole) ^ 2 := by
    rw [← hrow]
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun c _ _ => ?_
    exact mul_nonneg (design.weight_pos c).le (sq_nonneg _)
  have hcomm : ∀ c, design.atom c ⬝ᵥ design.atom pole = design.atom pole ⬝ᵥ design.atom c :=
    fun c => dotProduct_comm _ _
  simp only [hcomm] at htilt
  by_contra hnone
  push Not at hnone
  -- every atom of the cover is heavier than the bound, so the weighted tilt is too large
  obtain ⟨a, b, hab, hcov⟩ := Finset.card_eq_two.mp hcard
  subst hcov
  have ha := hnone a (by simp)
  have hb := hnone b (by simp)
  rw [Finset.sum_pair hab] at htilt hweighted
  set l := leverageOf (design.atom pole) with hl
  set t := design.weight pole with ht
  have hbudget : 0 < t / (1 - t) * l * (l - 1) := by
    have := div_pos hweightPos hden
    have hl1 : 0 < l - 1 := by linarith
    positivity
  have hsqa := sq_nonneg (design.atom pole ⬝ᵥ design.atom a)
  have hsqb := sq_nonneg (design.atom pole ⬝ᵥ design.atom b)
  have hbound : (1 - t) * l * (1 - t * l) / (t * l * (l - 1)) < design.weight a := by
    have hpos : 0 < t * l * (l - 1) := by
      have hl1 : 0 < l - 1 := by linarith
      positivity
    rw [div_lt_iff₀ hpos]
    linarith
  have hbound' : (1 - t) * l * (1 - t * l) / (t * l * (l - 1)) < design.weight b := by
    have hpos : 0 < t * l * (l - 1) := by
      have hl1 : 0 < l - 1 := by linarith
      positivity
    rw [div_lt_iff₀ hpos]
    linarith
  set bound := (1 - t) * l * (1 - t * l) / (t * l * (l - 1)) with hbound_def
  have hsumBound : bound * ((design.atom pole ⬝ᵥ design.atom a) ^ 2
        + (design.atom pole ⬝ᵥ design.atom b) ^ 2)
      ≤ design.weight a * (design.atom pole ⬝ᵥ design.atom a) ^ 2
        + design.weight b * (design.atom pole ⬝ᵥ design.atom b) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hbound.le hsqa,
      mul_le_mul_of_nonneg_right hbound'.le hsqb]
  have hchain : bound * (t / (1 - t) * l * (l - 1))
      ≤ l - t * l ^ 2 := by
    calc bound * (t / (1 - t) * l * (l - 1))
        ≤ bound * ((design.atom pole ⬝ᵥ design.atom a) ^ 2
            + (design.atom pole ⬝ᵥ design.atom b) ^ 2) := by
          refine mul_le_mul_of_nonneg_left htilt ?_
          rw [hbound_def]
          have hl1 : 0 < l - 1 := by linarith
          have hshare := weight_mul_leverage_le_one design pole
          rw [← hl, ← ht] at hshare
          exact div_nonneg (mul_nonneg (mul_nonneg hden.le (by linarith)) (by linarith))
            (by positivity)
      _ ≤ _ := hsumBound.trans hweighted
  -- but bound * budget = (1 - t) l (1 - t l) / (t l (l - 1)) * t l (l - 1)/(1 - t) = l (1 - t l)
  have hexact : bound * (t / (1 - t) * l * (l - 1)) = l * (1 - t * l) := by
    rw [hbound_def]
    have hl1 : (l - 1) ≠ 0 := by linarith
    field_simp
  rw [hexact] at hchain
  -- strictness: the two strict bounds give a strict total unless both pairings vanish
  have hstrict : bound * ((design.atom pole ⬝ᵥ design.atom a) ^ 2
        + (design.atom pole ⬝ᵥ design.atom b) ^ 2)
      < design.weight a * (design.atom pole ⬝ᵥ design.atom a) ^ 2
        + design.weight b * (design.atom pole ⬝ᵥ design.atom b) ^ 2 := by
    have hsum : 0 < (design.atom pole ⬝ᵥ design.atom a) ^ 2
        + (design.atom pole ⬝ᵥ design.atom b) ^ 2 := by linarith
    rcases lt_or_eq_of_le hsqa with hapos | hazero
    · nlinarith [mul_lt_mul_of_pos_right hbound hapos,
        mul_le_mul_of_nonneg_right hbound'.le hsqb]
    · have hbpos : 0 < (design.atom pole ⬝ᵥ design.atom b) ^ 2 := by linarith
      nlinarith [mul_lt_mul_of_pos_right hbound' hbpos,
        mul_le_mul_of_nonneg_right hbound.le hsqa]
  have hchain' : l * (1 - t * l) < l - t * l ^ 2 := by
    calc l * (1 - t * l) = bound * (t / (1 - t) * l * (l - 1)) := hexact.symm
      _ ≤ bound * ((design.atom pole ⬝ᵥ design.atom a) ^ 2
            + (design.atom pole ⬝ᵥ design.atom b) ^ 2) := by
          refine mul_le_mul_of_nonneg_left htilt ?_
          rw [hbound_def]
          have hl1 : 0 < l - 1 := by linarith
          have hshare := weight_mul_leverage_le_one design pole
          rw [← hl, ← ht] at hshare
          exact div_nonneg (mul_nonneg (mul_nonneg hden.le (by linarith)) (by linarith))
            (by positivity)
      _ < _ := hstrict
      _ ≤ _ := hweighted
  nlinarith [hchain']

end Gtz
