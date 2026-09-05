/-
# The chord law: a second entry point into the (6,3) target

`Gtz.UnitNormalFormSixThree` is the unit picture of the target: six unit vectors `z_c` in
`R^3`, a probability vector `p` in the open simplex, the frame operator
`U(p) = sum_c p_c z_c z_c^T`, and a triple `T` that DOMINATES `p` when `G_T - U(p)` is
positive semidefinite, with `G_T = sum_{d in T} z_d z_d^T`.  For a fixed design the set
`K_T = {p : G_T - U(p) >= 0}` is a linear matrix inequality in `p`, so it is CONVEX.  That
convexity is the only mathematics in the implication of this module.

`ChordLawSixThree` asks for a CHORD.  For every design and every `p` in the open simplex,
some triple `T` dominates two weight vectors `q` and `q'` of the closed simplex, each with
one vanishing atom and the two atoms different, and `p` lies on the segment between them.
The map `U` is affine in the weights, so `G_T - U(p)` is the same convex combination of
`G_T - U(q)` and `G_T - U(q')`, and `T` dominates `p`.  `unitNormalFormSixThree_of_chordLaw`
carries that step, and `gtzWeighted_six_three_of_chordLaw` chains it into the kernel
reduction to the target.

This Prop is a SUFFICIENT CONDITION and a second entry point.  It is not part of the
second-order chain of `Gtz.Wave.ChartSecondOrderDescent`, and it is not a reduction of that
chain.  Its boundary is the proved (5,3) cell: the boundary of the simplex is covered by
`Gtz.gtzWeighted_five_three`, because a weight vector with one vanishing atom is a
five-atom design.

## The two forms, and the measured record

`VertexChordLawSixThree` is the special case of the chord from the vertex `e_d` through `p`
to the facet projection `q_d = (p - p_d e_d)/(1 - p_d)`.  The vertex is in `K_T` when `d` is
in `T`, and `T` dominates `q_d` exactly when `G_T - U(p) - p_d (G_T - A_d)` is positive
semidefinite, after multiplication by `1 - p_d`.  So the vertex form says that some facet
projection of `p` is dominated by a triple THROUGH the removed atom, and the removed atom
enters as a free bonus.  `chordLawSixThree_of_vertexChordLaw` carries the implication, and
`unitNormalFormSixThree_of_vertexChordLaw` reaches the target directly, because
`G_T - U(p)` is the displayed matrix plus the positive semidefinite `p_d (G_T - A_d)`.

The vertex form holds at 40 of 40 data and at 1000 of 1000 random designs
(`scratchpad/fakecrux/logs/qmain_vchord.log`), at 2000 of 2000 more random designs at six,
seven and eight atoms in rank three (`logs/qmain_badcount.log`), and at 120 of 120 points
near split (5,3) ties (`logs/qmain_splittie.log`).  The number of atoms that serve at a
random interior point is never below three at six atoms.  It FAILS in rank two, at 3 of
2000 designs with four atoms and at 78 of 2000 with three atoms, and that is where interior
ties exist.  The vertex form also FAILS at (4,3) in rank three.  At 5 of 3000 random designs
every atom is bad (`logs/qmain_vc_small.log`), and every one of those designs still has a
dominating triple.  The witness is seed 232, with the unit vectors `[0.467, 0.883, 0.047]`,
`[0.176, 0.900, 0.398]`, `[-0.616, -0.772, -0.157]`, `[0.172, -0.960, -0.219]` and the
weights `[0.200, 0.091, 0.633, 0.075]`.  At (5,3) the vertex form passes 3000 of 3000 random
designs, but it must fail near the theta-family primitive ties, because it needs slack and a
tie has none.  At (6,3) the vertex form is equivalent to the target plus slack.  Only the
general chord law survives ties, and it is the entry point.

The chord form holds at 40 of 40 data (36 window store data and 4 six-block data), at 300 of
300 random points, and at 25 of 25 interior exposed points of caps, with every semidefinite
solution verified by explicit eigenvalues (`logs/qmain_chord.log`, `qmain_hull.log`,
`qmain_hull3.log`), and a six-start adversary found no failure of the hull form
(`logs/qmain_hulladv.log`).  Two facts sharpen it.  A cap `K_T` is NOT in general the convex
hull of its boundary trace: interior exposed points `G_T - 2 y y^T` exist at 99 of 300
designs.  And the fixed facet-projection combination `p = (1/5) sum_c (1 - p_c) q_c` is NOT
enough, because it fails at 4 of 40 data.  So the free choice of the chord is essential.
Seen from `p`, the chord law says that the radial projection of some boundary trace
`K_T ∩ ∂Δ` contains an antipodal pair.  That is a Lusternik-Schnirelmann shape with twenty
sets in place of five, so a proof must use the geometry of the traces.

Both forms are sufficient conditions and a second entry point into the target, strictly
stronger than the target, with the boundary of the simplex covered by the proved (5,3) cell.
-/

import Mathlib
import Gtz.Wave.CruxUnitNormalForm

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

/-- **THE UNIT FRAME OPERATOR** `U(p) = sum_c p_c z_c z_c^T` of a weight vector. -/
noncomputable def unitFrameOperator (unitAtomFamily : Fin 6 → Fin 3 → ℝ)
    (weight : Fin 6 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ∑ atomIndex, weight atomIndex • atomMatrix (unitAtomFamily atomIndex)

/-- **THE UNIT TRIPLE GRAM** `G_T = sum_{d in T} z_d z_d^T`. -/
noncomputable def unitTripleGram (unitAtomFamily : Fin 6 → Fin 3 → ℝ) (selected : Finset (Fin 6)) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  ∑ atomIndex ∈ selected, atomMatrix (unitAtomFamily atomIndex)

/-- **THE FRAME OPERATOR IS AFFINE IN THE WEIGHTS.** -/
theorem unitFrameOperator_add_smul (unitAtomFamily : Fin 6 → Fin 3 → ℝ)
    (firstWeight secondWeight : Fin 6 → ℝ) (mix : ℝ) :
    unitFrameOperator unitAtomFamily (mix • firstWeight + (1 - mix) • secondWeight)
      = mix • unitFrameOperator unitAtomFamily firstWeight
        + (1 - mix) • unitFrameOperator unitAtomFamily secondWeight := by
  rw [unitFrameOperator, unitFrameOperator, unitFrameOperator, Finset.smul_sum, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun atomIndex _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul]

/-- **THE CHORD LAW.**  For every design of six unit vectors and every weight vector of the
open simplex, some triple dominates two weight vectors of the closed simplex, each with one
vanishing atom and the two atoms different, and the weight vector lies on the segment between
them.  This is a sufficient condition for the target and a second entry point, not part of
the second-order chain, and strictly stronger than the target.  The measured record is in the
module header, with the vertex special case and the reason the Prop is not that case. -/
def ChordLawSixThree : Prop :=
  ∀ (unitAtomFamily : Fin 6 → Fin 3 → ℝ) (weight : Fin 6 → ℝ),
    (∀ atomIndex, unitAtomFamily atomIndex ⬝ᵥ unitAtomFamily atomIndex = 1) →
    (∀ atomIndex, 0 < weight atomIndex) →
    (∑ atomIndex, weight atomIndex) = 1 →
    ∃ (selected : Finset (Fin 6)) (firstWeight secondWeight : Fin 6 → ℝ)
      (firstAtom secondAtom : Fin 6) (mix : ℝ),
      selected.card = 3
      ∧ (∀ atomIndex, 0 ≤ firstWeight atomIndex)
      ∧ (∑ atomIndex, firstWeight atomIndex) = 1
      ∧ (∀ atomIndex, 0 ≤ secondWeight atomIndex)
      ∧ (∑ atomIndex, secondWeight atomIndex) = 1
      ∧ firstAtom ≠ secondAtom
      ∧ firstWeight firstAtom = 0
      ∧ secondWeight secondAtom = 0
      ∧ 0 ≤ mix
      ∧ mix ≤ 1
      ∧ weight = mix • firstWeight + (1 - mix) • secondWeight
      ∧ (unitTripleGram unitAtomFamily selected
          - unitFrameOperator unitAtomFamily firstWeight).PosSemidef
      ∧ (unitTripleGram unitAtomFamily selected
          - unitFrameOperator unitAtomFamily secondWeight).PosSemidef

/-- **A DOMINATED CHORD IS DOMINATED AT EVERY POINT.**  The frame operator is affine in the
weights, so the excess at the mixed weight is the same convex combination of the two
excesses, and a convex combination of positive semidefinite matrices is positive
semidefinite. -/
theorem posSemidef_unitTripleGram_sub_unitFrameOperator_of_chord
    (unitAtomFamily : Fin 6 → Fin 3 → ℝ) (selected : Finset (Fin 6))
    {firstWeight secondWeight : Fin 6 → ℝ} {mix : ℝ} (hmixNonneg : 0 ≤ mix) (hmixLe : mix ≤ 1)
    (hfirst : (unitTripleGram unitAtomFamily selected
      - unitFrameOperator unitAtomFamily firstWeight).PosSemidef)
    (hsecond : (unitTripleGram unitAtomFamily selected
      - unitFrameOperator unitAtomFamily secondWeight).PosSemidef) :
    Matrix.PosSemidef (unitTripleGram unitAtomFamily selected
      - unitFrameOperator unitAtomFamily (mix • firstWeight + (1 - mix) • secondWeight)) := by
  have hsplit : unitTripleGram unitAtomFamily selected
      - unitFrameOperator unitAtomFamily (mix • firstWeight + (1 - mix) • secondWeight)
      = mix • (unitTripleGram unitAtomFamily selected
            - unitFrameOperator unitAtomFamily firstWeight)
        + (1 - mix)
          • (unitTripleGram unitAtomFamily selected
            - unitFrameOperator unitAtomFamily secondWeight) := by
    rw [unitFrameOperator_add_smul, smul_sub, smul_sub]
    have hone : mix • unitTripleGram unitAtomFamily selected
        + (1 - mix) • unitTripleGram unitAtomFamily selected
        = unitTripleGram unitAtomFamily selected := by
      rw [← add_smul]
      simp
    calc unitTripleGram unitAtomFamily selected
          - (mix • unitFrameOperator unitAtomFamily firstWeight
            + (1 - mix) • unitFrameOperator unitAtomFamily secondWeight)
        = (mix • unitTripleGram unitAtomFamily selected
            + (1 - mix) • unitTripleGram unitAtomFamily selected)
          - (mix • unitFrameOperator unitAtomFamily firstWeight
            + (1 - mix) • unitFrameOperator unitAtomFamily secondWeight) := by rw [hone]
      _ = mix • unitTripleGram unitAtomFamily selected
            - mix • unitFrameOperator unitAtomFamily firstWeight
          + ((1 - mix) • unitTripleGram unitAtomFamily selected
            - (1 - mix) • unitFrameOperator unitAtomFamily secondWeight) := by abel
  rw [hsplit]
  exact (hfirst.smul hmixNonneg).add (hsecond.smul (by linarith))

/-- **THE CHORD LAW GIVES THE UNIT NORMAL FORM.**  The kernel Prop asks for a dominating
triple at every weight vector of the open simplex, and the chord supplies it. -/
theorem unitNormalFormSixThree_of_chordLaw (hchord : ChordLawSixThree) :
    UnitNormalFormSixThree := by
  intro unitAtomFamily weight frame hunit hpos hsum hparseval _hpd
  obtain ⟨selected, firstWeight, secondWeight, _, _, mix, hcard, -, -, -, -, -, -, -, hmixNonneg,
    hmixLe, hweight, hfirst, hsecond⟩ := hchord unitAtomFamily weight hunit hpos hsum
  refine ⟨selected, hcard, ?_⟩
  have hframe : frame = unitFrameOperator unitAtomFamily weight := by
    rw [← hparseval]; rfl
  rw [hframe, hweight]
  exact posSemidef_unitTripleGram_sub_unitFrameOperator_of_chord unitAtomFamily selected hmixNonneg
    hmixLe hfirst hsecond

/-- **THE CHORD LAW GIVES THE TARGET**, through the kernel reduction
`gtzWeighted_six_three_of_unitNormalForm`. -/
theorem gtzWeighted_six_three_of_chordLaw (hchord : ChordLawSixThree) : GtzWeighted 6 3 :=
  gtzWeighted_six_three_of_unitNormalForm (unitNormalFormSixThree_of_chordLaw hchord)

/-- The frame operator of a scaled weight vector is the scaled frame operator. -/
theorem unitFrameOperator_smul (unitAtomFamily : Fin 6 → Fin 3 → ℝ) (scale : ℝ)
    (weight : Fin 6 → ℝ) :
    unitFrameOperator unitAtomFamily (scale • weight)
      = scale • unitFrameOperator unitAtomFamily weight := by
  rw [unitFrameOperator, unitFrameOperator, Finset.smul_sum]
  refine Finset.sum_congr rfl fun atomIndex _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, mul_smul]

/-- The frame operator of a difference of weight vectors is the difference. -/
theorem unitFrameOperator_sub (unitAtomFamily : Fin 6 → Fin 3 → ℝ)
    (firstWeight secondWeight : Fin 6 → ℝ) :
    unitFrameOperator unitAtomFamily (firstWeight - secondWeight)
      = unitFrameOperator unitAtomFamily firstWeight
        - unitFrameOperator unitAtomFamily secondWeight := by
  rw [unitFrameOperator, unitFrameOperator, unitFrameOperator, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun atomIndex _ => ?_
  rw [Pi.sub_apply, sub_smul]

/-- The frame operator at a vertex of the simplex is the atom matrix of that vertex. -/
theorem unitFrameOperator_single (unitAtomFamily : Fin 6 → Fin 3 → ℝ) (removed : Fin 6) :
    unitFrameOperator unitAtomFamily (Pi.single removed (1 : ℝ))
      = atomMatrix (unitAtomFamily removed) := by
  rw [unitFrameOperator, Finset.sum_eq_single removed]
  · simp
  · intro other _ hne
    simp [Pi.single_eq_of_ne hne]
  · intro hnot
    exact absurd (Finset.mem_univ removed) hnot

/-- **THE TRIPLE GRAM MINUS ONE OF ITS ATOMS IS POSITIVE SEMIDEFINITE**, because it is the
sum of the two other atom matrices. -/
theorem posSemidef_unitTripleGram_sub_atomMatrix (unitAtomFamily : Fin 6 → Fin 3 → ℝ)
    {selected : Finset (Fin 6)} {removed : Fin 6} (hmem : removed ∈ selected) :
    (unitTripleGram unitAtomFamily selected - atomMatrix (unitAtomFamily removed)).PosSemidef := by
  have hsplit : unitTripleGram unitAtomFamily selected - atomMatrix (unitAtomFamily removed)
      = ∑ atomIndex ∈ selected.erase removed, atomMatrix (unitAtomFamily atomIndex) := by
    rw [unitTripleGram, ← Finset.add_sum_erase selected _ hmem, add_sub_cancel_left]
  rw [hsplit]
  exact Matrix.posSemidef_sum _ fun atomIndex _ => posSemidef_atomMatrix _

/-- **THE VERTEX-CHORD LAW.**  For every design of six unit vectors and every weight vector of
the open simplex, some triple and some atom of that triple make
`G_T - U(p) - p_d (G_T - A_d)` positive semidefinite.  This is the chord from the vertex
`e_d` to the facet projection of `p` through the atom `d`, and it says that some facet
projection of `p` is dominated by a triple through the removed atom.  A sufficient condition
for the target and a second entry point, strictly stronger than the target.  The measured
record is in the module header. -/
def VertexChordLawSixThree : Prop :=
  ∀ (unitAtomFamily : Fin 6 → Fin 3 → ℝ) (weight : Fin 6 → ℝ),
    (∀ atomIndex, unitAtomFamily atomIndex ⬝ᵥ unitAtomFamily atomIndex = 1) →
    (∀ atomIndex, 0 < weight atomIndex) →
    (∑ atomIndex, weight atomIndex) = 1 →
    ∃ (selected : Finset (Fin 6)) (removed : Fin 6),
      selected.card = 3
      ∧ removed ∈ selected
      ∧ (unitTripleGram unitAtomFamily selected - unitFrameOperator unitAtomFamily weight
          - weight removed • (unitTripleGram unitAtomFamily selected
            - atomMatrix (unitAtomFamily removed))).PosSemidef

/-- **THE VERTEX-CHORD LAW GIVES THE UNIT NORMAL FORM** in one line: the excess at `p` is the
displayed matrix plus the positive semidefinite `p_d (G_T - A_d)`. -/
theorem unitNormalFormSixThree_of_vertexChordLaw (hvertex : VertexChordLawSixThree) :
    UnitNormalFormSixThree := by
  intro unitAtomFamily weight frame hunit hpos hsum hparseval _hpd
  obtain ⟨selected, removed, hcard, hmem, hpsd⟩ := hvertex unitAtomFamily weight hunit hpos hsum
  refine ⟨selected, hcard, ?_⟩
  have hframe : frame = unitFrameOperator unitAtomFamily weight := by
    rw [← hparseval]; rfl
  have hsplit : unitTripleGram unitAtomFamily selected - unitFrameOperator unitAtomFamily weight
      = (unitTripleGram unitAtomFamily selected - unitFrameOperator unitAtomFamily weight
          - weight removed • (unitTripleGram unitAtomFamily selected
            - atomMatrix (unitAtomFamily removed)))
        + weight removed • (unitTripleGram unitAtomFamily selected
            - atomMatrix (unitAtomFamily removed)) := by
    abel
  show (unitTripleGram unitAtomFamily selected - frame).PosSemidef
  rw [hframe, hsplit]
  exact hpsd.add
    ((posSemidef_unitTripleGram_sub_atomMatrix unitAtomFamily hmem).smul (le_of_lt (hpos removed)))

/-- **THE VERTEX-CHORD LAW GIVES THE TARGET.** -/
theorem gtzWeighted_six_three_of_vertexChordLaw (hvertex : VertexChordLawSixThree) :
    GtzWeighted 6 3 :=
  gtzWeighted_six_three_of_unitNormalForm (unitNormalFormSixThree_of_vertexChordLaw hvertex)

/-- On the open simplex every weight is strictly less than one. -/
theorem weight_lt_one_of_pos_of_sum_one {weight : Fin 6 → ℝ}
    (hpos : ∀ atomIndex, 0 < weight atomIndex) (hsum : (∑ atomIndex, weight atomIndex) = 1)
    (removed : Fin 6) : weight removed < 1 := by
  obtain ⟨other, hne⟩ := exists_ne removed
  have hpair : weight removed + weight other ≤ ∑ atomIndex, weight atomIndex := by
    rw [← Finset.sum_pair (Ne.symm hne)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun atomIndex _ _ => le_of_lt (hpos atomIndex)
  linarith [hpos other]

/-- **THE VERTEX FORM GIVES THE CHORD FORM.**  The chord runs from the vertex `e_d`, which
the triple dominates because `d` is in it, to the facet projection
`q_d = (p - p_d e_d)/(1 - p_d)`, which the triple dominates exactly when the displayed matrix
of the vertex form is positive semidefinite.  On the open simplex `p_d < 1`, so the division
is always defined. -/
theorem chordLawSixThree_of_vertexChordLaw (hvertex : VertexChordLawSixThree) :
    ChordLawSixThree := by
  intro unitAtomFamily weight hunit hpos hsum
  obtain ⟨selected, removed, hcard, hmem, hpsd⟩ := hvertex unitAtomFamily weight hunit hpos hsum
  obtain ⟨other, hne⟩ := exists_ne removed
  have hlt : weight removed < 1 := weight_lt_one_of_pos_of_sum_one hpos hsum removed
  have hgap : 0 < 1 - weight removed := by linarith
  have hgapNe : 1 - weight removed ≠ 0 := ne_of_gt hgap
  set facet : Fin 6 → ℝ :=
    (1 - weight removed)⁻¹ • (weight - weight removed • Pi.single removed (1 : ℝ)) with hfacet
  have hfacetApply : ∀ atomIndex, facet atomIndex
      = (1 - weight removed)⁻¹
        * (weight atomIndex
          - weight removed * (Pi.single removed (1 : ℝ) : Fin 6 → ℝ) atomIndex) := by
    intro atomIndex
    simp [hfacet]
  refine ⟨selected, Pi.single removed (1 : ℝ), facet, other, removed, weight removed, hcard,
    ?_, ?_, ?_, ?_, hne, Pi.single_eq_of_ne hne 1, ?_, le_of_lt (hpos removed), le_of_lt hlt,
    ?_, ?_, ?_⟩
  · intro atomIndex
    by_cases hsame : atomIndex = removed
    · subst hsame; simp
    · simp [Pi.single_eq_of_ne hsame]
  · simp
  · intro atomIndex
    rw [hfacetApply]
    by_cases hsame : atomIndex = removed
    · subst hsame; simp
    · rw [Pi.single_eq_of_ne hsame, mul_zero, sub_zero]
      exact mul_nonneg (le_of_lt (inv_pos.mpr hgap)) (le_of_lt (hpos atomIndex))
  · simp only [hfacetApply]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, hsum, ← Finset.mul_sum]
    simp [inv_mul_cancel₀ hgapNe]
  · rw [hfacetApply, Pi.single_eq_same]; ring
  · rw [hfacet, smul_smul, mul_inv_cancel₀ hgapNe, one_smul]
    abel
  · rw [unitFrameOperator_single]
    exact posSemidef_unitTripleGram_sub_atomMatrix unitAtomFamily hmem
  · have hkey : unitTripleGram unitAtomFamily selected - unitFrameOperator unitAtomFamily facet
        = (1 - weight removed)⁻¹
          • (unitTripleGram unitAtomFamily selected - unitFrameOperator unitAtomFamily weight
            - weight removed • (unitTripleGram unitAtomFamily selected
              - atomMatrix (unitAtomFamily removed))) := by
      rw [hfacet, unitFrameOperator_smul, unitFrameOperator_sub, unitFrameOperator_smul,
        unitFrameOperator_single]
      calc unitTripleGram unitAtomFamily selected
            - (1 - weight removed)⁻¹
              • (unitFrameOperator unitAtomFamily weight
                - weight removed • atomMatrix (unitAtomFamily removed))
          = (1 - weight removed)⁻¹ • ((1 - weight removed) • unitTripleGram unitAtomFamily selected)
            - (1 - weight removed)⁻¹
              • (unitFrameOperator unitAtomFamily weight
                - weight removed • atomMatrix (unitAtomFamily removed)) := by
            rw [smul_smul, inv_mul_cancel₀ hgapNe, one_smul]
        _ = (1 - weight removed)⁻¹
            • ((1 - weight removed) • unitTripleGram unitAtomFamily selected
              - (unitFrameOperator unitAtomFamily weight
                - weight removed • atomMatrix (unitAtomFamily removed))) := by
            rw [← smul_sub]
        _ = (1 - weight removed)⁻¹
            • (unitTripleGram unitAtomFamily selected - unitFrameOperator unitAtomFamily weight
              - weight removed • (unitTripleGram unitAtomFamily selected
                - atomMatrix (unitAtomFamily removed))) := by
            congr 1
            rw [sub_smul, one_smul, smul_sub]
            abel
    rw [hkey]
    exact hpsd.smul (le_of_lt (inv_pos.mpr hgap))

/-- **THE CHORD LAW IS IMPLIED BY THE VERTEX FORM, AND THE TARGET BY BOTH.**  The chain
through the chord form agrees with the direct one-line route. -/
theorem gtzWeighted_six_three_of_vertexChordLaw_via_chord (hvertex : VertexChordLawSixThree) :
    GtzWeighted 6 3 :=
  gtzWeighted_six_three_of_chordLaw (chordLawSixThree_of_vertexChordLaw hvertex)

end Gtz
