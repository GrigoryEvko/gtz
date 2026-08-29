/-
# The face shadow is a rank-two tie

The five base atoms of the spike face carry the defect moment
`I - sigma d d^T`.  Their plane shadows are an exact rank-two design.  This
module supplies the two classification hypotheses of the canonical extraction
from the refusals of the ten spiked pairs.

At a finite tie with a spike atom `sqrt(L) d`, no spiked pair dominates
strictly.  The landed spike criterion turns that refusal into a nonzero probe
`x` orthogonal to `d` whose pair compression form is at most the squared
cross reading over the defect entry `s + L - 1`.  The probe lives in the
plane, so it is a nonzero plane vector with the same shadow pair form.

In the limit of infinite spike leverage the bound is zero.  Then no shadow
pair dominates strictly, and `gtz_rank_two` supplies a dominating shadow
pair.  Together these make the shadow design a tie.  A class of three shadow
atoms is a triple of pairwise parallel shadows, so the class cap follows from
the absence of such a triple.
-/
import Gtz.Wave.SelectionDeterminantTransport
import Gtz.Wave.SpikeDominationBridge

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

/-- The plane coordinates of a vector, read against the two plane directions
of the frame. -/
noncomputable def AxisFrame.planeCoords (frame : AxisFrame) (x : Fin 3 → ℝ) :
    Fin 2 → ℝ :=
  ![x ⬝ᵥ frame.pOne, x ⬝ᵥ frame.pTwo]

/-- A shadow reads a probe orthogonal to the axis exactly as the full atom
reads it. -/
theorem selectionRawShadow_dotProduct_planeCoords
    (atom : Fin 5 → (Fin 3 → ℝ)) (frame : AxisFrame) (label : Fin 5)
    {x : Fin 3 → ℝ} (hperp : x ⬝ᵥ frame.axis = 0) :
    selectionRawShadow atom frame label ⬝ᵥ frame.planeCoords x
      = atom label ⬝ᵥ x := by
  rw [frame.dotProduct_split (atom label) x, hperp, mul_zero, add_zero]
  simp [selectionRawShadow, AxisFrame.planeCoords, dotProduct, Fin.sum_univ_two]

/-- The plane coordinates of a probe orthogonal to the axis keep its norm. -/
theorem AxisFrame.planeCoords_dotProduct_self (frame : AxisFrame)
    {x : Fin 3 → ℝ} (hperp : x ⬝ᵥ frame.axis = 0) :
    frame.planeCoords x ⬝ᵥ frame.planeCoords x = x ⬝ᵥ x := by
  rw [frame.dotProduct_split x x, hperp, mul_zero, add_zero]
  simp [AxisFrame.planeCoords, dotProduct, Fin.sum_univ_two]

/-- A nonzero probe orthogonal to the axis has nonzero plane coordinates. -/
theorem AxisFrame.planeCoords_ne_zero (frame : AxisFrame)
    {x : Fin 3 → ℝ} (hperp : x ⬝ᵥ frame.axis = 0) (hx : x ≠ 0) :
    frame.planeCoords x ≠ 0 := by
  intro hzero
  apply hx
  have hnorm := frame.planeCoords_dotProduct_self hperp
  rw [hzero, zero_dotProduct] at hnorm
  exact dotProduct_self_eq_zero.mp hnorm.symm

/-- **THE SHADOW PAIR FORM IS THE PLANE COMPRESSION.**  For a probe
orthogonal to the axis, the gap form of a shadow pair equals the gap form of
the full pair sum at that probe. -/
theorem planeCoords_shadowPair_gap_form
    (atom : Fin 5 → (Fin 3 → ℝ)) (frame : AxisFrame)
    (design : WeightedDesign 5 2)
    (hatoms : ∀ label, design.atom label = selectionRawShadow atom frame label)
    {i j : Fin 5} (hij : i ≠ j) {x : Fin 3 → ℝ} (hperp : x ⬝ᵥ frame.axis = 0) :
    frame.planeCoords x ⬝ᵥ ((subsetSum design {i, j} - 1) *ᵥ frame.planeCoords x)
      = x ⬝ᵥ ((atomMatrix (atom i) + atomMatrix (atom j) - 1) *ᵥ x) := by
  have hread : ∀ label : Fin 5,
      selectionRawShadow atom frame label ⬝ᵥ frame.planeCoords x
        = atom label ⬝ᵥ x :=
    fun label => selectionRawShadow_dotProduct_planeCoords atom frame label hperp
  have hreadComm : ∀ label : Fin 5,
      frame.planeCoords x ⬝ᵥ selectionRawShadow atom frame label
        = x ⬝ᵥ atom label := by
    intro label
    rw [dotProduct_comm, hread label, dotProduct_comm]
  have hnorm := frame.planeCoords_dotProduct_self hperp
  rw [subsetSum, Finset.sum_pair hij, hatoms i, hatoms j]
  simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
    atomMatrix_mulVec, dotProduct_sub, dotProduct_add, dotProduct_smul,
    smul_eq_mul]
  rw [hread i, hread j, hreadComm i, hreadComm j, hnorm]

/-- The defect entry of a subset sum is a sum of squared readings. -/
theorem dotProduct_subsetSum_mulVec_self_nonneg {m k : ℕ}
    (D : WeightedDesign m k) (T : Finset (Fin m)) (d : Fin k → ℝ) :
    0 ≤ d ⬝ᵥ (subsetSum D T *ᵥ d) := by
  rw [subsetSum, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_nonneg fun c _ => ?_
  rw [atomMatrix_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_comm]
  exact mul_self_nonneg _

/-- **THE FINITE SHADOW BOUND AT A SPIKE-CARRYING TIE.**  At a tie whose
atom `e` is the spike `sqrt(L) d` with `L > 1`, every base pair has a
nonzero probe orthogonal to `d` whose pair compression is at most the squared
cross reading over the defect entry.  This is the exact finite form of the
face refusal: the bound tends to zero as the spike leverage grows. -/
theorem exists_pair_compression_bound_of_spike_isTie
    (D : WeightedDesign 6 3) {e : Fin 6} {spikeLev : ℝ} (hlev : 1 < spikeLev)
    {d : Fin 3 → ℝ} (hunit : d ⬝ᵥ d = 1)
    (hatom : D.atom e = Real.sqrt spikeLev • d) (htie : IsTie D)
    {i j : Fin 6} (hij : i ≠ j) (hie : i ≠ e) (hje : j ≠ e) :
    ∃ x : Fin 3 → ℝ, x ≠ 0 ∧ x ⬝ᵥ d = 0
      ∧ x ⬝ᵥ ((subsetSum D {i, j} - 1) *ᵥ x)
          ≤ (x ⬝ᵥ (subsetSum D {i, j} *ᵥ d)) ^ 2
            / (d ⬝ᵥ (subsetSum D {i, j} *ᵥ d) + spikeLev - 1) := by
  have he : e ∉ ({i, j} : Finset (Fin 6)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => hie h.symm, fun h => hje h.symm⟩
  have hentry : 0 < d ⬝ᵥ (subsetSum D {i, j} *ᵥ d) + spikeLev - 1 := by
    have := dotProduct_subsetSum_mulVec_self_nonneg D {i, j} d
    linarith
  have hcard : (insert e ({i, j} : Finset (Fin 6))).card = 3 := by
    rw [Finset.card_insert_of_notMem he, Finset.card_pair hij]
  have hnot : ¬ (subsetSum D (insert e {i, j}) - 1).PosDef :=
    htie.2 (insert e {i, j}) hcard
  exact exists_compression_bound_of_spike_not_posDef D he
    (by linarith : (0:ℝ) ≤ spikeLev) hunit hatom hentry hnot

/-- **NO SHADOW PAIR DOMINATES STRICTLY.**  The limit refusal of every
spiked pair is a nonzero orthogonal probe with nonpositive pair compression.
Its plane coordinates refuse the strict domination of the shadow pair. -/
theorem noStrictPair_of_perpRefusals
    (atom : Fin 5 → (Fin 3 → ℝ)) (frame : AxisFrame)
    (design : WeightedDesign 5 2)
    (hatoms : ∀ label, design.atom label = selectionRawShadow atom frame label)
    (hrefuse : ∀ i j : Fin 5, i ≠ j → ∃ x : Fin 3 → ℝ, x ≠ 0
      ∧ x ⬝ᵥ frame.axis = 0
      ∧ x ⬝ᵥ ((atomMatrix (atom i) + atomMatrix (atom j) - 1) *ᵥ x) ≤ 0) :
    NoStrictPair design := by
  intro i j hij hpd
  obtain ⟨x, hx, hperp, hle⟩ := hrefuse i j hij
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hpd).2
    (frame.planeCoords_ne_zero hperp hx)
  rw [star_trivial,
    planeCoords_shadowPair_gap_form atom frame design hatoms hij hperp] at hpos
  exact absurd hle (not_le.mpr hpos)

/-- **THE FACE SHADOW IS A TIE.**  The rank-two theorem gives a dominating
shadow pair, and the limit refusals forbid a strict one. -/
theorem isTie_of_perpRefusals
    (atom : Fin 5 → (Fin 3 → ℝ)) (frame : AxisFrame)
    (design : WeightedDesign 5 2)
    (hatoms : ∀ label, design.atom label = selectionRawShadow atom frame label)
    (hrefuse : ∀ i j : Fin 5, i ≠ j → ∃ x : Fin 3 → ℝ, x ≠ 0
      ∧ x ⬝ᵥ frame.axis = 0
      ∧ x ⬝ᵥ ((atomMatrix (atom i) + atomMatrix (atom j) - 1) *ᵥ x) ≤ 0) :
    IsTie design := by
  refine ⟨gtz_rank_two 5 design, fun C hcard => ?_⟩
  obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hcard
  exact noStrictPair_of_perpRefusals atom frame design hatoms hrefuse i j hij

/-- **A CLASS OF THREE IS A PARALLEL SHADOW TRIPLE.**  If no three distinct
shadows are pairwise parallel, then every tie class has at most two members.
-/
theorem tieClass_card_le_two_of_no_parallel_triple
    (design : WeightedDesign 5 2) (htie : IsTie design)
    (hnoTriple : ∀ pivot first second : Fin 5,
      pivot ≠ first → pivot ≠ second → first ≠ second →
      ∀ firstSign secondSign : ℝ,
        design.atom first = firstSign • design.atom pivot →
        design.atom second = secondSign • design.atom pivot → False)
    (pivot : Fin 5) :
    (tieClass design pivot).card ≤ 2 := by
  by_contra hlarge
  push Not at hlarge
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ :=
    Finset.two_lt_card.mp hlarge
  obtain ⟨signA, -, hA⟩ := exists_sq_eq_one_smul_of_mem_tieClass design htie ha
  obtain ⟨signB, -, hB⟩ := exists_sq_eq_one_smul_of_mem_tieClass design htie hb
  obtain ⟨signC, -, hC⟩ := exists_sq_eq_one_smul_of_mem_tieClass design htie hc
  by_cases hpa : pivot = a
  · subst hpa
    exact hnoTriple pivot b c hab hac hbc signB signC hB hC
  · by_cases hpb : pivot = b
    · subst hpb
      exact hnoTriple pivot a c (Ne.symm hab) hbc hac signA signC hA hC
    · exact hnoTriple pivot a b hpa hpb hab signA signB hA hB

end Gtz
