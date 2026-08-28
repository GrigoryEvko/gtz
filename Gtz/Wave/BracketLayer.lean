/-
Copyright (c) 2026 Grigory Evko. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
# The bracket layer: the pair-normal budget, the row floors, and the cap forms

Lane E of the wave session.  This module converts the open families into
statements about the twenty triple brackets.  Each target was
conclusion-searched against the tree first.  The verdicts:

* **E1, the pair-normal Parseval budget.**  FOUND LANDED as the general-probe
  law `Gtz.parseval_probe_form` (`Gtz/Wave/KOneAnchor.lean`): the raw form is
  that law at the probe `crossProduct g_a g_b`.  The split form with one
  distinguished label is the landed `Gtz.transverse_parseval_crossNormSq`
  (`Gtz/Wave/NullRowClosed.lean`), and the weighted-prefactor form is the
  landed `Gtz.pair_bracket_mass` (`Gtz/Wave/PairBracketMass.lean`).  This
  module lands only the bracket reading `Gtz.pairNormal_parseval_bracket`:
  the full weighted sum of the squared brackets through a pair is the pair's
  squared area `Gtz.crossNormSq`.  The two degenerate terms vanish by the
  landed `Gtz.tripleBracket_eq_zero_of_repeatMid` and
  `Gtz.tripleBracket_eq_zero_of_repeatRight`
  (`Gtz/Design/NearPencilTransport.lean`), so the sum runs over all labels.

* **E2, the kernel row floor.**  NEW.  At a primitive `(6,3)` tie, for each
  pair and each outside label `f`, the three completions that avoid `f` carry
  UNWEIGHTED squared bracket mass strictly above the pair's squared area.
  The landed five-set clause
  `Gtz.forall_posDef_gap_erase_of_isPrimitiveDesign_of_isTie`
  (`Gtz/Wave/PrimitiveTieSharpTransport.lean`) pays for it at the probe
  `crossProduct g_a g_b`, which the landed `Gtz.captured_normal_ne_zero`
  (`Gtz/Wave/CapturedPlaneFrame.lean`) makes nonzero.

* **E3, the pairwise law of the four-set hypothesis.**  NEW.  If every
  four-set dominates, then for each pair and each two outside labels the two
  squared brackets total at least the pair's squared area
  (`Gtz.crossNormSq_le_completion_brackets_of_fourSetDominance`).  At a
  captured plane one term dies and ONE squared bracket carries the full area
  (`Gtz.crossNormSq_le_completion_bracket_of_fourSetDominance_of_dependent`).

* **E4, the cap form of the triple determinant.**  ASSEMBLY OF CITATIONS.
  The bridge `Gtz.subsetSum_gapDet_eq_tripleGapDet`
  (`Gtz/Wave/TripleGramChart.lean`) and the closed form
  `Gtz.tripleGapDet_eq_thirdInvariant` (`Gtz/Design/TripleGramSylvester.lean`)
  compose to the cross-norm form `Gtz.subsetSum_gapDet_eq_bracket_cap_form`.
  With the landed sign law `Gtz.gapDet_nonpos_of_pairGapMinor_pos` and the
  equality companion `Gtz.gapDet_eq_zero_iff_dominates_of_isTie`
  (`Gtz/Wave/TieSignLaw.lean`) the squared bracket gets a CAP at a no-strict
  design, and the cap is attained exactly at the weak dominators of a tie.

* **E5, the basis resolution.**  FOUND LANDED TWICE, nothing to restate:
  `Gtz.tripleBracket_smul_eq_cramer` (`Gtz/Design/RigidityBridge.lean`) is the
  resolved form, `Gtz.tripleBracket_cramer`
  (`Gtz/Reduction/PolarCrossWitness.lean`) is the alternating form.  The
  shared-slot product law is landed three times:
  `Gtz.tripleBracket_plucker`, `Gtz.tripleBracket_grassmannPluecker`,
  `Gtz.threeTermBracketRelation`.  This module lands only the six-vector
  two-slot exchange `Gtz.tripleBracket_mul_exchange`, the product form of the
  landed probe law `Gtz.tripleBracket_cramer_dot` at a cross-product probe.

* **E6, the weighted covariance identity.**  FOUND LANDED as
  `Gtz.parseval_bilinear` (`Gtz/Wave/PairNormalParseval.lean`), which carries
  the entrywise content at every pair of probes.  This module lands the
  flipped-slot reading `Gtz.parseval_bilinear_flip` and the packaged `3x3`
  matrix form `Gtz.sum_weight_smul_atomMatrix_reading_eq_tripleGram`: the
  weighted reading atoms of three labels resolve their `Gtz.tripleGram`.

## The sign check of the cap form

[MEASURED, exact rational arithmetic, before any Lean statement.  The
six-vector exchange holds on 300 random rational instances.  The cap form
`det(S_T - 1) = [abc]^2 - (w_ab + w_ac + w_bc) + (l_a + l_b + l_c) - 1` holds
on 300 random rational triples: the squared bracket enters with sign PLUS and
the cross-norm sum with sign MINUS.  At a heavy triple of a tie the sign law
gives `d_T <= 0`, so the cap `w-sum - l-sum + 1` sits above a square and is
nonnegative there, in agreement with the `(5,3)` diamond record.]
-/
import Gtz.Wave.PrimitiveTieSharpTransport
import Gtz.Wave.CapturedPlaneFrame
import Gtz.Wave.TieSignLaw
import Gtz.Wave.NullRowClosed
import Gtz.Wave.PairNormalParseval
import Gtz.Wave.KOneAnchor

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

open Matrix Finset

variable {m : ℕ}

/-! ## 1. The reading bridge

One equation carries every conversion of this module: the reading of an atom
against the cross product of a pair is the bracket with the pair in front. -/

/-- **The reading of the pair normal is the bracket.**  This is the landed
`Gtz.cross_dot_erased_eq_bracket` composed with the landed
`Gtz.tripleBracket_cyclic`, with the pair in the first two slots. -/
theorem dotProduct_crossProduct_eq_bracket (a b g : Fin 3 → ℝ) :
    g ⬝ᵥ crossProduct a b = tripleBracket a b g := by
  rw [cross_dot_erased_eq_bracket]
  exact tripleBracket_cyclic a b g

/-! ## 2. E1 -- the pair-normal Parseval budget, bracket form -/

/-- **THE PAIR-NORMAL PARSEVAL BUDGET.**  The weighted squared brackets
through a pair total the pair's squared area:

  `Σ_c t_c·[a b c]² = w_ab` .

The sum runs over ALL labels.  The two degenerate terms vanish by the landed
`Gtz.tripleBracket_eq_zero_of_repeatMid` and
`Gtz.tripleBracket_eq_zero_of_repeatRight`.  The raw form at the cross-product
probe is the landed `Gtz.parseval_probe_form`.  The weighted-prefactor form is
the landed `Gtz.pair_bracket_mass`. -/
theorem pairNormal_parseval_bracket (D : WeightedDesign m 3) (a b : Fin m) :
    ∑ c, D.weight c * tripleBracket (D.atom a) (D.atom b) (D.atom c) ^ 2
      = crossNormSq (D.atom a) (D.atom b) := by
  rw [crossNormSq_eq_crossProduct_dotProduct,
    ← parseval_probe_form D (crossProduct (D.atom a) (D.atom b))]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [dotProduct_crossProduct_eq_bracket]

/-! ## 3. E2 -- the kernel row floor at a primitive tie

The five-set clause of a primitive `(6,3)` tie, read at the pair normal of
`{a, b}` with one more label `f` erased.  The two pair readings vanish, so the
THREE completions that avoid `f` must beat the squared area by themselves. -/

/-- **THE KERNEL ROW FLOOR.**  At a primitive `(6,3)` tie, for every pair
`{a, b}` and every label `f` outside the pair, the three completions that
avoid `f` carry unweighted squared bracket mass strictly above the pair's
squared area:

  `w_ab < Σ_{e ∉ {a,b,f}} [a b e]²` .

The five-set clause
`Gtz.forall_posDef_gap_erase_of_isPrimitiveDesign_of_isTie` pays at the probe
`crossProduct g_a g_b`, which `Gtz.captured_normal_ne_zero` makes nonzero. -/
theorem threeCompletion_bracket_floor_of_isPrimitiveDesign_of_isTie
    (D : WeightedDesign 6 3) (hprim : IsPrimitiveDesign D) (htie : IsTie D)
    {a b f : Fin 6} (hab : a ≠ b) (haf : a ≠ f) (hbf : b ≠ f) :
    crossNormSq (D.atom a) (D.atom b)
      < ∑ e ∈ ({a, b, f} : Finset (Fin 6))ᶜ,
          tripleBracket (D.atom a) (D.atom b) (D.atom e) ^ 2 := by
  have hvne : crossProduct (D.atom a) (D.atom b) ≠ 0 :=
    captured_normal_ne_zero D hprim hab
  have hpd := forall_posDef_gap_erase_of_isPrimitiveDesign_of_isTie D hprim htie f
  have hq := (Matrix.posDef_iff_dotProduct_mulVec.mp hpd).2 hvne
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub,
    dotProduct_subsetSum_mulVec_of_finset, Matrix.one_mulVec] at hq
  have hfive : ∑ c ∈ Finset.univ.erase f,
      (D.atom c ⬝ᵥ crossProduct (D.atom a) (D.atom b)) ^ 2
      = ∑ e ∈ ({a, b, f} : Finset (Fin 6))ᶜ,
          (D.atom e ⬝ᵥ crossProduct (D.atom a) (D.atom b)) ^ 2 := by
    have hins : Finset.univ.erase f
        = insert a (insert b (({a, b, f} : Finset (Fin 6))ᶜ)) := by
      ext c
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert,
        Finset.mem_compl, Finset.mem_singleton, not_or]
      constructor
      · intro hcf
        by_cases hca : c = a
        · exact Or.inl hca
        · by_cases hcb : c = b
          · exact Or.inr (Or.inl hcb)
          · exact Or.inr (Or.inr ⟨hca, hcb, hcf⟩)
      · rintro (rfl | rfl | ⟨-, -, hcf⟩)
        · exact haf
        · exact hbf
        · exact hcf
    rw [hins, Finset.sum_insert (by simp [hab]), Finset.sum_insert (by simp),
      cross_dot_left, cross_dot_right]
    norm_num
  rw [hfive] at hq
  calc crossNormSq (D.atom a) (D.atom b)
      = crossProduct (D.atom a) (D.atom b) ⬝ᵥ crossProduct (D.atom a) (D.atom b) :=
        crossNormSq_eq_crossProduct_dotProduct _ _
    _ < ∑ e ∈ ({a, b, f} : Finset (Fin 6))ᶜ,
          (D.atom e ⬝ᵥ crossProduct (D.atom a) (D.atom b)) ^ 2 := by linarith
    _ = ∑ e ∈ ({a, b, f} : Finset (Fin 6))ᶜ,
          tripleBracket (D.atom a) (D.atom b) (D.atom e) ^ 2 :=
        Finset.sum_congr rfl fun e _ => by rw [dotProduct_crossProduct_eq_bracket]

/-! ## 4. E3 -- the pairwise law of the four-set hypothesis

The hypothesis shape is the exact conclusion of the sibling four-set lane:
every card-four subset dominates.  One probe converts it into a bracket law
for each pair. -/

/-- **THE (W) PAIRWISE LAW.**  If every four-set of a `(6,3)` design
dominates, then for every pair `{a, b}` and every two labels `e ≠ f` outside
the pair, the two squared brackets total at least the pair's squared area:

  `w_ab ≤ [a b e]² + [a b f]²` .

The four-set `{a, b, e, f}` pays at the probe `crossProduct g_a g_b`, and the
two pair readings vanish. -/
theorem crossNormSq_le_completion_brackets_of_fourSetDominance
    (D : WeightedDesign 6 3)
    (hfour : ∀ F : Finset (Fin 6), F.card = 4 → Dominates D F)
    {a b e f : Fin 6} (hab : a ≠ b) (hae : a ≠ e) (haf : a ≠ f)
    (hbe : b ≠ e) (hbf : b ≠ f) (hef : e ≠ f) :
    crossNormSq (D.atom a) (D.atom b)
      ≤ tripleBracket (D.atom a) (D.atom b) (D.atom e) ^ 2
        + tripleBracket (D.atom a) (D.atom b) (D.atom f) ^ 2 := by
  have hanotin : a ∉ ({b, e, f} : Finset (Fin 6)) := by simp [hab, hae, haf]
  have hbnotin : b ∉ ({e, f} : Finset (Fin 6)) := by simp [hbe, hbf]
  have henotin : e ∉ ({f} : Finset (Fin 6)) := by simp [hef]
  have hcard : ({a, b, e, f} : Finset (Fin 6)).card = 4 := by
    rw [Finset.card_insert_of_notMem hanotin, Finset.card_insert_of_notMem hbnotin,
      Finset.card_insert_of_notMem henotin, Finset.card_singleton]
  have hdom := hfour ({a, b, e, f} : Finset (Fin 6)) hcard
  have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hdom).2
    (crossProduct (D.atom a) (D.atom b))
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub,
    dotProduct_subsetSum_mulVec_of_finset, Matrix.one_mulVec] at hq
  have hsum : ∑ c ∈ ({a, b, e, f} : Finset (Fin 6)),
      (D.atom c ⬝ᵥ crossProduct (D.atom a) (D.atom b)) ^ 2
      = tripleBracket (D.atom a) (D.atom b) (D.atom e) ^ 2
        + tripleBracket (D.atom a) (D.atom b) (D.atom f) ^ 2 := by
    rw [Finset.sum_insert hanotin, Finset.sum_insert hbnotin,
      Finset.sum_insert henotin, Finset.sum_singleton, cross_dot_left,
      cross_dot_right, dotProduct_crossProduct_eq_bracket,
      dotProduct_crossProduct_eq_bracket]
    norm_num
  rw [hsum] at hq
  rw [crossNormSq_eq_crossProduct_dotProduct]
  linarith

/-- **THE SINGLETON LAW AT DEPENDENCE.**  Under the four-set hypothesis, if
one completion bracket of the pair vanishes, then EVERY other completion
carries the full squared area by itself:

  `[a b k] = 0  →  w_ab ≤ [a b e]²`  for each `e` outside `{a, b, k}` .

This is the strongest known constraint at a captured plane. -/
theorem crossNormSq_le_completion_bracket_of_fourSetDominance_of_dependent
    (D : WeightedDesign 6 3)
    (hfour : ∀ F : Finset (Fin 6), F.card = 4 → Dominates D F)
    {a b k : Fin 6} (hab : a ≠ b) (hak : a ≠ k) (hbk : b ≠ k)
    (hdep : tripleBracket (D.atom a) (D.atom b) (D.atom k) = 0)
    {e : Fin 6} (hae : a ≠ e) (hbe : b ≠ e) (hek : e ≠ k) :
    crossNormSq (D.atom a) (D.atom b)
      ≤ tripleBracket (D.atom a) (D.atom b) (D.atom e) ^ 2 := by
  have h := crossNormSq_le_completion_brackets_of_fourSetDominance D hfour
    hab hae hak hbe hbk hek
  rw [hdep] at h
  norm_num at h
  exact h

/-! ## 5. E4 -- the cap form of the triple gap determinant

The composition of the landed bridge and the landed closed form, in
cross-norm letters.  Then the sign law caps the squared bracket, and the
equality companion identifies the cap case. -/

/-- **THE CAP FORM.**  At any `(m,3)` design the triple gap determinant reads

  `det(S_T − 1) = [abc]² − (w_ab + w_ac + w_bc) + (ℓ_a + ℓ_b + ℓ_c) − 1` .

Assembly of the landed `Gtz.subsetSum_gapDet_eq_tripleGapDet` and
`Gtz.tripleGapDet_eq_thirdInvariant`. -/
theorem subsetSum_gapDet_eq_bracket_cap_form (D : WeightedDesign m 3)
    {a b c : Fin m} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (subsetSum D ({a, b, c} : Finset (Fin m)) - 1).det
      = tripleBracket (D.atom a) (D.atom b) (D.atom c) ^ 2
        - (crossNormSq (D.atom a) (D.atom b) + crossNormSq (D.atom a) (D.atom c)
            + crossNormSq (D.atom b) (D.atom c))
        + (leverageOf (D.atom a) + leverageOf (D.atom b) + leverageOf (D.atom c))
        - 1 := by
  rw [subsetSum_gapDet_eq_tripleGapDet D a b c hab hac hbc,
    tripleGapDet_eq_thirdInvariant]
  simp only [triplePairAreaSum, tripleLeverageSum]

/-- **THE BRACKET CAP.**  At a design with no strict triple dominator, a
triple through a strictly admissible heavy pair has its squared bracket
capped by the cross-norm total less the leverage total plus one:

  `[abe]² ≤ (w_ab + w_ae + w_be) − (ℓ_a + ℓ_b + ℓ_e) + 1` .

The landed sign law `Gtz.gapDet_nonpos_of_pairGapMinor_pos` read through the
cap form. -/
theorem sq_tripleBracket_le_bracketCap_of_no_strict (D : WeightedDesign m 3)
    (hno : ∀ C : Finset (Fin m), C.card = 3 → ¬ (subsetSum D C - 1).PosDef)
    {a b e : Fin m} (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e)
    (hm : 0 < pairGapMinor (D.atom a) (D.atom b))
    (hxa : 1 < leverageOf (D.atom a)) (hxb : 1 < leverageOf (D.atom b)) :
    tripleBracket (D.atom a) (D.atom b) (D.atom e) ^ 2
      ≤ crossNormSq (D.atom a) (D.atom b) + crossNormSq (D.atom a) (D.atom e)
          + crossNormSq (D.atom b) (D.atom e)
        - (leverageOf (D.atom a) + leverageOf (D.atom b) + leverageOf (D.atom e))
        + 1 := by
  have hd := gapDet_nonpos_of_pairGapMinor_pos D hno hab hae hbe hm hxa hxb
  rw [subsetSum_gapDet_eq_bracket_cap_form D hab hae hbe] at hd
  linarith

/-- **THE CAP IS ATTAINED EXACTLY AT THE WEAK DOMINATORS.**  At a tie, on a
triple through a strictly admissible heavy pair, the squared bracket equals
the cap exactly when the triple dominates weakly.  The landed
`Gtz.gapDet_eq_zero_iff_dominates_of_isTie` read through the cap form. -/
theorem sq_tripleBracket_eq_bracketCap_iff_dominates_of_isTie
    (D : WeightedDesign m 3) (htie : IsTie D)
    {a b e : Fin m} (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e)
    (hm : 0 < pairGapMinor (D.atom a) (D.atom b))
    (hxa : 1 < leverageOf (D.atom a)) :
    (tripleBracket (D.atom a) (D.atom b) (D.atom e) ^ 2
        = crossNormSq (D.atom a) (D.atom b) + crossNormSq (D.atom a) (D.atom e)
            + crossNormSq (D.atom b) (D.atom e)
          - (leverageOf (D.atom a) + leverageOf (D.atom b) + leverageOf (D.atom e))
          + 1)
      ↔ Dominates D ({a, b, e} : Finset (Fin m)) := by
  rw [← gapDet_eq_zero_iff_dominates_of_isTie D htie hab hae hbe hm hxa,
    subsetSum_gapDet_eq_bracket_cap_form D hab hae hbe]
  constructor
  · intro h
    linarith
  · intro h
    linarith

/-! ## 6. E5 -- the two-slot exchange

The basis resolution itself is landed twice:
`Gtz.tripleBracket_smul_eq_cramer` and `Gtz.tripleBracket_cramer`.  The
shared-slot product law is landed three times.  What is new is the SIX-vector
product form: the resolution read against one more pair. -/

/-- **THE TWO-SLOT EXCHANGE.**  For six vectors of `ℝ³`,

  `[uvz]·[wpq] = [wvz]·[upq] + [uwz]·[vpq] + [uvw]·[zpq]` .

This is the landed probe law `Gtz.tripleBracket_cramer_dot` at the probe
`crossProduct p q`, written in brackets on both sides.  With `p, q` in the
frame it collapses to the landed `Gtz.tripleBracket_plucker`. -/
theorem tripleBracket_mul_exchange (u v z w p q : Fin 3 → ℝ) :
    tripleBracket u v z * tripleBracket w p q
      = tripleBracket w v z * tripleBracket u p q
        + tripleBracket u w z * tripleBracket v p q
        + tripleBracket u v w * tripleBracket z p q := by
  simp only [tripleBracket_eq]
  ring

/-! ## 7. E6 -- the weighted covariance identity, packaged

The entrywise content is the landed `Gtz.parseval_bilinear`.  This section
lands the flipped-slot reading and the `3x3` matrix package. -/

/-- **Parseval at two probes, probes in front.**  The landed
`Gtz.parseval_bilinear` with the two dot products flipped. -/
theorem parseval_bilinear_flip (D : WeightedDesign m 3) (u w : Fin 3 → ℝ) :
    ∑ c, D.weight c * ((u ⬝ᵥ D.atom c) * (w ⬝ᵥ D.atom c)) = u ⬝ᵥ w := by
  rw [← parseval_bilinear D u w]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [dotProduct_comm u (D.atom c), dotProduct_comm w (D.atom c)]

/-- **THE READING COVARIANCE PACKAGE.**  For any three labels, the weighted
rank-one atoms of their reading vectors resolve the labels' Gram matrix:

  `Σ_c t_c·r_c r_cᵀ = Γ` ,  with `r_c = (⟨g_x,g_c⟩, ⟨g_y,g_c⟩, ⟨g_z,g_c⟩)` .

Nine instances of the landed `Gtz.parseval_bilinear`, packaged as one matrix
equation in `Gtz.tripleGram` letters. -/
theorem sum_weight_smul_atomMatrix_reading_eq_tripleGram (D : WeightedDesign m 3)
    (x y z : Fin m) :
    ∑ c, D.weight c • atomMatrix
        ![D.atom x ⬝ᵥ D.atom c, D.atom y ⬝ᵥ D.atom c, D.atom z ⬝ᵥ D.atom c]
      = tripleGram (D.atom x) (D.atom y) (D.atom z) := by
  ext i j
  rw [Matrix.sum_apply, tripleGram_apply]
  have hterm : ∀ c : Fin m,
      (D.weight c • atomMatrix ![D.atom x ⬝ᵥ D.atom c, D.atom y ⬝ᵥ D.atom c,
          D.atom z ⬝ᵥ D.atom c]) i j
        = D.weight c * ((![D.atom x, D.atom y, D.atom z] i ⬝ᵥ D.atom c)
            * (![D.atom x, D.atom y, D.atom z] j ⬝ᵥ D.atom c)) := by
    intro c
    fin_cases i <;> fin_cases j <;>
      simp [atomMatrix, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  rw [Finset.sum_congr rfl fun c _ => hterm c]
  exact parseval_bilinear_flip D _ _

end Gtz
