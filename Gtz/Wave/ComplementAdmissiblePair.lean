/-
# Every five-atom complement contains an admissible pair

Fix an atom `e` of an arbitrary weighted `(6,3)` design.  Normalize the five
remaining atoms by the factor `sqrt(1-t_e)` and project them to the plane
orthogonal to the direction of `g_e`.  Their normalized plane shadows form an
exact weighted `(5,2)` design.  The rank-two theorem supplies a weakly
dominating shadow pair.

The normalization factor is strictly below one.  Therefore weak domination
of the normalized shadow is strict domination by the corresponding original
pair on the whole orthogonal plane.  A rank-two sum in three dimensions has a
negative direction orthogonal to its two atoms, so this plane strictness makes
the pair-gap determinant negative.  Since that determinant is minus the pair
minor, the original pair is strictly admissible.

The conclusion holds for every chosen `e` and every weighted `(6,3)` design.
There is no tie, primitivity, heaviness, or minor-family hypothesis.
-/
import Gtz.Wave.SpikeFiniteNormalization
import Gtz.Wave.SpikeFaceMomentMargin
import Gtz.Wave.PlaneShadowPairBridge
import Gtz.Wave.InsertionDowndateLedger
import Gtz.Wave.PlaneWitnessLedger

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix Finset

/-- The normalized base pair form, read on a full-space probe. -/
theorem normalizedBase_pair_quadForm
    (D : WeightedDesign 6 3) (e : Fin 6) {first second : Fin 5}
    (_hne : first ≠ second) (probe : Fin 3 → ℝ) :
    probe ⬝ᵥ ((atomMatrix (normalizedBaseAtom D e first)
        + atomMatrix (normalizedBaseAtom D e second) - 1) *ᵥ probe)
      = (1 - D.weight e) *
          ((D.atom (e.succAbove first) ⬝ᵥ probe) ^ 2
            + (D.atom (e.succAbove second) ⬝ᵥ probe) ^ 2)
          - probe ⬝ᵥ probe := by
  have hscale : 0 ≤ 1 - D.weight e :=
    (sub_pos.mpr (spike_weight_lt_one D e)).le
  rw [normalizedBaseAtom, normalizedBaseAtom,
    atomMatrix_smul, atomMatrix_smul, Real.sq_sqrt hscale,
    Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, Matrix.smul_mulVec,
    dotProduct_sub, dotProduct_add, dotProduct_smul, dotProduct_smul,
    dotProduct_atomMatrix_mulVec, dotProduct_atomMatrix_mulVec,
    smul_eq_mul, smul_eq_mul]
  ring

/-- **A RANK-TWO DOMINATOR OF THE NORMALIZED COMPLEMENT IS A PLANE-STRICT
PAIR OF THE ORIGINAL DESIGN.** -/
theorem planeStrictPair_of_normalizedBase_shadow_dominates
    (D : WeightedDesign 6 3) (e : Fin 6) (frame : AxisFrame)
    (shadow : WeightedDesign 5 2)
    (hatoms : ∀ label, shadow.atom label
      = selectionRawShadow (normalizedBaseAtom D e) frame label)
    {first second : Fin 5} (hne : first ≠ second)
    (hdom : (subsetSum shadow {first, second} - 1).PosSemidef) :
    PlaneStrictPair D frame.axis (e.succAbove first) (e.succAbove second) := by
  intro planar hperp hplanarNe
  have hquad := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hdom).2
    (frame.planeCoords planar)
  rw [star_trivial,
    planeCoords_shadowPair_gap_form (normalizedBaseAtom D e) frame shadow
      hatoms hne hperp,
    normalizedBase_pair_quadForm D e hne] at hquad
  let pairEnergy : ℝ :=
    (D.atom (e.succAbove first) ⬝ᵥ planar) ^ 2
      + (D.atom (e.succAbove second) ⬝ᵥ planar) ^ 2
  change 0 ≤ (1 - D.weight e) * pairEnergy - planar ⬝ᵥ planar at hquad
  have hscalePos : 0 < 1 - D.weight e := sub_pos.mpr (spike_weight_lt_one D e)
  have hscaleLt : 1 - D.weight e < 1 := by linarith [D.weight_pos e]
  have hnormPos : 0 < planar ⬝ᵥ planar := dotProduct_self_pos hplanarNe
  have henergyPos : 0 < pairEnergy := by
    by_contra hnot
    have henergyNonpos : pairEnergy ≤ 0 := not_lt.mp hnot
    have hscaledNonpos := mul_nonpos_of_nonneg_of_nonpos hscalePos.le henergyNonpos
    linarith
  have hgain : 0 < (1 - (1 - D.weight e)) * pairEnergy :=
    mul_pos (sub_pos.mpr hscaleLt) henergyPos
  dsimp only [pairEnergy] at hquad hgain
  nlinarith

/-- **THE AXIS-FRAME COMPLEMENT THEOREM.**  Whenever the chosen atom is
written along the axis of a frame, the five complementary labels contain a
strictly admissible original pair. -/
theorem exists_pair_away_pairGapMinor_pos_of_axisFrame
    (D : WeightedDesign 6 3) (e : Fin 6) {spikeLev : ℝ}
    (hlev : 0 ≤ spikeLev) (frame : AxisFrame)
    (hatom : D.atom e = Real.sqrt spikeLev • frame.axis) :
    ∃ first second : Fin 5, first ≠ second ∧
      0 < pairGapMinor (D.atom (e.succAbove first))
        (D.atom (e.succAbove second)) := by
  set shadow : WeightedDesign 5 2 :=
    selectionDefectShadowDesign (normalizedBaseAtom D e) (normalizedBaseWeight D e)
      frame (D.weight e * spikeLev) (normalizedBaseWeight_pos D e)
      (sum_normalizedBaseWeight D e) (normalizedBase_parseval D hlev hatom)
    with hshadow
  obtain ⟨pair, hcard, hdom⟩ := gtz_rank_two 5 shadow
  obtain ⟨first, second, hne, rfl⟩ := Finset.card_eq_two.mp hcard
  have hatoms : ∀ label, shadow.atom label
      = selectionRawShadow (normalizedBaseAtom D e) frame label := by
    intro label
    rfl
  have hstrict : PlaneStrictPair D frame.axis
      (e.succAbove first) (e.succAbove second) :=
    planeStrictPair_of_normalizedBase_shadow_dominates
      D e frame shadow hatoms hne hdom
  have hlabels : e.succAbove first ≠ e.succAbove second :=
    Fin.succAbove_right_injective.ne hne
  have hframeDet := frameDet_pair_neg_of_planeStrictPair
    D frame hlabels hstrict
  have hdet : (subsetSum D {e.succAbove first, e.succAbove second} - 1).det < 0 := by
    rw [det_gap_eq_frameDet]
    exact hframeDet
  rw [subsetSum, Finset.sum_pair hlabels, det_pairGap_eq_neg_pairGapMinor] at hdet
  exact ⟨first, second, hne, by linarith⟩

/-- **EVERY FIVE-ATOM COMPLEMENT CONTAINS AN ADMISSIBLE PAIR.**

For every weighted `(6,3)` design and every prescribed atom `e`, two distinct
labels different from `e` have strictly positive pair minor.  The zero-atom
case uses an arbitrary coordinate axis; otherwise the axis is the atom's unit
direction. -/
theorem exists_pair_away_pairGapMinor_pos
    (D : WeightedDesign 6 3) (e : Fin 6) :
    ∃ first second : Fin 5, first ≠ second ∧
      0 < pairGapMinor (D.atom (e.succAbove first))
        (D.atom (e.succAbove second)) := by
  by_cases hzero : D.atom e = 0
  · let axis : Fin 3 → ℝ := unitVector 0
    have haxisUnit : axis ⬝ᵥ axis = 1 := unitVector_dot_self 0
    obtain ⟨frame, hframeAxis⟩ := exists_axisFrame_of_unit haxisUnit
    have hatom : D.atom e = Real.sqrt 0 • frame.axis := by
      rw [hzero]
      simp
    exact exists_pair_away_pairGapMinor_pos_of_axisFrame
      D e (spikeLev := 0) (by norm_num) frame hatom
  · have hlevPos : 0 < leverageOf (D.atom e) := by
      rw [leverageOf_eq_dotProduct]
      exact dotProduct_self_pos hzero
    have haxisUnit : unitAtom D e ⬝ᵥ unitAtom D e = 1 := by
      rw [← leverageOf_eq_dotProduct, leverageOf_unitAtom D hlevPos]
    obtain ⟨frame, hframeAxis⟩ := exists_axisFrame_of_unit haxisUnit
    have hsqrtPos : 0 < Real.sqrt (leverageOf (D.atom e)) :=
      Real.sqrt_pos.mpr hlevPos
    have hatom : D.atom e
        = Real.sqrt (leverageOf (D.atom e)) • frame.axis := by
      rw [hframeAxis, unitAtom, smul_smul,
        mul_inv_cancel₀ (ne_of_gt hsqrtPos), one_smul]
    exact exists_pair_away_pairGapMinor_pos_of_axisFrame
      D e hlevPos.le frame hatom

/-- The same theorem in the original six-label vocabulary. -/
theorem exists_pairGapMinor_pos_avoiding
    (D : WeightedDesign 6 3) (excluded : Fin 6) :
    ∃ first second : Fin 6, first ≠ second ∧ first ≠ excluded
      ∧ second ≠ excluded ∧ 0 < pairGapMinor (D.atom first) (D.atom second) := by
  obtain ⟨first, second, hne, hpos⟩ :=
    exists_pair_away_pairGapMinor_pos D excluded
  exact ⟨excluded.succAbove first, excluded.succAbove second,
    Fin.succAbove_right_injective.ne hne,
    Fin.succAbove_ne excluded first, Fin.succAbove_ne excluded second, hpos⟩

/-- **THE POSITIVE-MINOR GRAPH IS NEVER COVERED BY ONE VERTEX.** -/
theorem not_exists_pairGapMinorPositive_vertexCover
    (D : WeightedDesign 6 3) :
    ¬ ∃ cover : Fin 6, ∀ first second : Fin 6, first ≠ second →
      0 < pairGapMinor (D.atom first) (D.atom second) →
        first = cover ∨ second = cover := by
  rintro ⟨cover, hcover⟩
  obtain ⟨first, second, hne, hfirst, hsecond, hpos⟩ :=
    exists_pairGapMinor_pos_avoiding D cover
  rcases hcover first second hne hpos with h | h
  · exact hfirst h
  · exact hsecond h

/-! ## The global shape of the positive-minor graph -/

/-- A symmetric edge relation on six vertices with an edge avoiding every
vertex contains either two disjoint edges or a triangle.  This is the exact
graph-theoretic spend of the complement theorem; unlike the usual covering
lemma, it assumes no edge in every quadruple. -/
theorem matching_or_triangle_of_edge_avoiding_every_vertex_six
    (edge : Fin 6 → Fin 6 → Prop)
    (hsymm : ∀ left right, edge left right → edge right left)
    (havoiding : ∀ excluded : Fin 6, ∃ first second : Fin 6,
      first ≠ second ∧ first ≠ excluded ∧ second ≠ excluded ∧ edge first second) :
    (∃ a b c d : Fin 6, a ≠ b ∧ c ≠ d ∧ a ≠ c ∧ a ≠ d
        ∧ b ≠ c ∧ b ≠ d ∧ edge a b ∧ edge c d)
      ∨ (∃ a b c : Fin 6, a ≠ b ∧ a ≠ c ∧ b ≠ c
        ∧ edge a b ∧ edge a c ∧ edge b c) := by
  classical
  obtain ⟨seedFirst, seedSecond, hseedNe, -, -, hseedEdge⟩ := havoiding 0
  by_cases hmatching : ∃ a b c d : Fin 6,
      a ≠ b ∧ c ≠ d ∧ a ≠ c ∧ a ≠ d
        ∧ b ≠ c ∧ b ≠ d ∧ edge a b ∧ edge c d
  · exact Or.inl hmatching
  have hmeets : ∀ first second : Fin 6, first ≠ second → edge first second →
      first = seedFirst ∨ first = seedSecond
        ∨ second = seedFirst ∨ second = seedSecond := by
    intro first second hne hedge
    by_contra hnone
    push Not at hnone
    obtain ⟨hf1, hf2, hs1, hs2⟩ := hnone
    exact hmatching ⟨seedFirst, seedSecond, first, second,
      hseedNe, hne, Ne.symm hf1, Ne.symm hs1,
      Ne.symm hf2, Ne.symm hs2, hseedEdge, hedge⟩
  obtain ⟨avoidFirst, avoidSecond, havoidNe, havoidFirstSeed,
      havoidSecondSeed, havoidEdge⟩ := havoiding seedFirst
  have hthroughSecond : ∃ spoke : Fin 6,
      spoke ≠ seedFirst ∧ spoke ≠ seedSecond ∧ edge spoke seedSecond := by
    rcases hmeets avoidFirst avoidSecond havoidNe havoidEdge with h | h | h | h
    · exact absurd h havoidFirstSeed
    · refine ⟨avoidSecond, havoidSecondSeed, ?_, ?_⟩
      · rw [← h]
        exact Ne.symm havoidNe
      · rw [← h]
        exact hsymm _ _ havoidEdge
    · exact absurd h havoidSecondSeed
    · refine ⟨avoidFirst, havoidFirstSeed, ?_, ?_⟩
      · rw [← h]
        exact havoidNe
      · rwa [← h]
  obtain ⟨avoidFirst', avoidSecond', havoidNe', havoidFirstSecond,
      havoidSecondSecond, havoidEdge'⟩ := havoiding seedSecond
  have hthroughFirst : ∃ spoke : Fin 6,
      spoke ≠ seedFirst ∧ spoke ≠ seedSecond ∧ edge spoke seedFirst := by
    rcases hmeets avoidFirst' avoidSecond' havoidNe' havoidEdge' with h | h | h | h
    · refine ⟨avoidSecond', ?_, havoidSecondSecond, ?_⟩
      · rw [← h]
        exact Ne.symm havoidNe'
      · rw [← h]
        exact hsymm _ _ havoidEdge'
    · exact absurd h havoidFirstSecond
    · refine ⟨avoidFirst', ?_, havoidFirstSecond, ?_⟩
      · rw [← h]
        exact havoidNe'
      · rwa [← h]
    · exact absurd h havoidSecondSecond
  obtain ⟨spokeSecond, hspokeSecondFirst, hspokeSecondSecond,
      hspokeSecondEdge⟩ := hthroughSecond
  obtain ⟨spokeFirst, hspokeFirstFirst, hspokeFirstSecond,
      hspokeFirstEdge⟩ := hthroughFirst
  have hspokes : spokeSecond = spokeFirst := by
    by_contra hne
    exact hmatching ⟨spokeSecond, seedSecond, spokeFirst, seedFirst,
      hspokeSecondSecond, hspokeFirstFirst, hne, hspokeSecondFirst,
      Ne.symm hspokeFirstSecond, Ne.symm hseedNe,
      hspokeSecondEdge, hspokeFirstEdge⟩
  refine Or.inr ⟨seedFirst, seedSecond, spokeSecond,
    hseedNe, Ne.symm hspokeSecondFirst, Ne.symm hspokeSecondSecond,
    hseedEdge, ?_, hsymm _ _ hspokeSecondEdge⟩
  rw [hspokes]
  exact hsymm _ _ hspokeFirstEdge

/-- **THE POSITIVE-MINOR GRAPH OF EVERY `(6,3)` DESIGN CONTAINS A MATCHING
OR A TRIANGLE.** -/
theorem exists_pairGapMinorPositive_matching_or_triangle
    (D : WeightedDesign 6 3) :
    (∃ a b c d : Fin 6, a ≠ b ∧ c ≠ d ∧ a ≠ c ∧ a ≠ d
        ∧ b ≠ c ∧ b ≠ d
        ∧ 0 < pairGapMinor (D.atom a) (D.atom b)
        ∧ 0 < pairGapMinor (D.atom c) (D.atom d))
      ∨ (∃ a b c : Fin 6, a ≠ b ∧ a ≠ c ∧ b ≠ c
        ∧ 0 < pairGapMinor (D.atom a) (D.atom b)
        ∧ 0 < pairGapMinor (D.atom a) (D.atom c)
        ∧ 0 < pairGapMinor (D.atom b) (D.atom c)) := by
  apply matching_or_triangle_of_edge_avoiding_every_vertex_six
    (fun first second => 0 < pairGapMinor (D.atom first) (D.atom second))
  · intro left right hedge
    rwa [pairGapMinor_comm] at hedge
  · exact exists_pairGapMinor_pos_avoiding D

end Gtz
