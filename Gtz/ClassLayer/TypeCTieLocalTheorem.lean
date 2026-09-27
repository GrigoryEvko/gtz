/-
# Type-C ties: the local theorem at every weight

A type-C design is a `(6,3)` design with three equal light atoms, `a₃ = a₁` and `a₅ = a₁`. The
heavy atoms are `a₀, a₂, a₄`. The uniform split tie C (`Gtz.splitTieCDesign`) is a type-C tie
after a sign switch of its light atoms, and a sign switch changes no subset sum. The merge of the
three light atoms gives a `(4,3)` design (`Gtz.typeCMergedDesign`) with the atoms `a₁, a₀, a₄, a₂`
and the weights `t₁ + t₃ + t₅, t₀, t₄, t₂`. The merged design of a type-C tie is a `(4,3)` tie.

## The ten tight triples

At a type-C tie the dominating triples are the ten triples with two heavy atoms or more. They are
the list `Gtz.tieCTight` of the uniform split tie C, at each weight. Each one is a copy of a merged
triple, and a `(4,3)` tie is total. Each other triple holds two equal light atoms. Its three atoms
are in one plane.

## The local theorem

The chart of `Gtz.Reduction.TieLocalTheorem` and of the type-D module keeps the frame atoms
`a₀, a₁, a₄` and moves the atoms `a₃, a₂, a₅`. At a type-C tie:

* The squared Plücker coordinates of the ten tight triples are a positive stress of their first
  order forms (`Gtz.typeC_chart_stress`).
* The ten forms have full rank nine (`Gtz.typeC_gapForm_eq_zero_imp`). The three copies of each
  merged triple through the light atom separate the three moved rows, and the null vectors of
  the three merged triples through the light atom are a basis.

Then `Gtz.typeC_chart_local_domination` gives linear growth at each type-C tie, at its own
weights, and `Gtz.typeC_local_domination` gives the result in design form.

## The `(4,3)` facts

The apex relations, the null vectors and the null bases of a `(4,3)` tie are theorems of the
type-D module. The type-D split of a `(4,3)` design (`Gtz.fourThreeSplitDesign`, the atoms
`e₀, e₁, e₁, e₀, e₂, e₃`) is a type-D tie when the `(4,3)` design is a tie
(`Gtz.isTie_fourThreeSplitDesign`). This module applies those theorems to the type-D split of
the merged tie.
-/
import Mathlib
import Gtz.ClassLayer.TypeDTieLocalTheorem

namespace Gtz

open Matrix

/-! ## Generic

The results of this section do not depend on the type C. They are the type-D split of a `(4,3)`
design, the canonical stress in the chart of the type-D module at each tie with coplanar loose
triples, and the local theorem in that chart from a list of tight triples. -/

/-! ### G1. The type-D split of a `(4,3)` design -/

/-- **THE TYPE-D SPLIT OF A `(4,3)` DESIGN.** The atoms are `e₀, e₁, e₁, e₀, e₂, e₃` and the
weights are `T₀/2, T₁/2, T₁/2, T₀/2, T₂, T₃`. -/
noncomputable def fourThreeSplitDesign (E : WeightedDesign 4 3) : WeightedDesign 6 3 where
  atom := ![E.atom 0, E.atom 1, E.atom 1, E.atom 0, E.atom 2, E.atom 3]
  weight := ![E.weight 0 / 2, E.weight 1 / 2, E.weight 1 / 2, E.weight 0 / 2, E.weight 2,
    E.weight 3]
  weight_pos := by
    intro c
    have h0 := E.weight_pos 0
    have h1 := E.weight_pos 1
    have h2 := E.weight_pos 2
    have h3 := E.weight_pos 3
    fin_cases c <;> simp <;> positivity
  weight_sum_one := by
    have h := E.weight_sum_one
    rw [Fin.sum_univ_four] at h
    simp only [Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.sum_univ_zero]
    linarith
  isParseval := by
    have h := E.isParseval
    rw [Fin.sum_univ_four] at h
    simp only [Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.sum_univ_zero, add_zero]
    rw [← h]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring

/-- The atoms of the type-D split. -/
theorem fourThreeSplitDesign_atom (E : WeightedDesign 4 3) :
    (fourThreeSplitDesign E).atom = ![E.atom 0, E.atom 1, E.atom 1, E.atom 0, E.atom 2, E.atom 3] :=
  rfl

/-- The merge map of the type-D split. -/
def fourThreeMerge : Fin 6 → Fin 4 := ![0, 1, 1, 0, 2, 3]

/-- The lift of the labels of a `(4,3)` design into its type-D split. -/
def fourThreeLift : Fin 4 → Fin 6 := ![0, 1, 4, 5]

/-- The lift map is injective. -/
theorem fourThreeLift_injective : Function.Injective fourThreeLift := by decide

/-- Each atom of the type-D split is the atom of its merged label. -/
theorem fourThreeSplitDesign_atom_eq_merge (E : WeightedDesign 4 3) (c : Fin 6) :
    (fourThreeSplitDesign E).atom c = E.atom (fourThreeMerge c) := by
  fin_cases c <;> rfl

/-- A subset sum of the `(4,3)` design is the subset sum of its lift. -/
theorem subsetSum_fourThreeSplitDesign_image (E : WeightedDesign 4 3) (C : Finset (Fin 4)) :
    subsetSum (fourThreeSplitDesign E) (C.image fourThreeLift) = subsetSum E C := by
  rw [subsetSum, subsetSum, Finset.sum_image (fun x _ y _ h => fourThreeLift_injective h)]
  refine Finset.sum_congr rfl fun c _ => ?_
  fin_cases c <;> rfl

/-- **THE TYPE-D SPLIT OF A `(4,3)` TIE IS A TIE.** A dominator of the `(4,3)` tie lifts. A
triple of the split with two copies of one merged atom holds a parallel pair, so it does not
dominate. Each other triple has the subset sum of a merged triple, and a tie has no strict
dominator. -/
theorem isTie_fourThreeSplitDesign (E : WeightedDesign 4 3) (htie : IsTie E) :
    IsTie (fourThreeSplitDesign E) := by
  classical
  obtain ⟨⟨C, hcard, hdom⟩, hstrict⟩ := htie
  refine ⟨⟨C.image fourThreeLift, ?_, ?_⟩, fun S hS hpos => ?_⟩
  · rw [Finset.card_image_of_injective _ fourThreeLift_injective, hcard]
  · unfold Dominates
    rw [subsetSum_fourThreeSplitDesign_image]
    exact hdom
  · by_cases hinj : Set.InjOn fourThreeMerge (S : Set (Fin 6))
    · have hsum : subsetSum (fourThreeSplitDesign E) S = subsetSum E (S.image fourThreeMerge) := by
        rw [subsetSum, subsetSum, Finset.sum_image hinj]
        exact Finset.sum_congr rfl fun c _ => by rw [fourThreeSplitDesign_atom_eq_merge]
      have hcardImage : (S.image fourThreeMerge).card = 3 := by
        rw [Finset.card_image_of_injOn hinj, hS]
      rw [hsum] at hpos
      exact hstrict _ hcardImage hpos
    · rw [Set.InjOn] at hinj
      push Not at hinj
      obtain ⟨x, hx, y, hy, hxy, hne⟩ := hinj
      have hpar : (fourThreeSplitDesign E).atom y = (1 : ℝ) • (fourThreeSplitDesign E).atom x := by
        rw [one_smul, fourThreeSplitDesign_atom_eq_merge, fourThreeSplitDesign_atom_eq_merge, hxy]
      exact not_dominates_of_parallel (fourThreeSplitDesign E) S hS hx hy hne hpar
        hpos.posSemidef

/-! ### G3. The local theorem in the chart from a list of tight triples -/

/-- **THE LOCAL THEOREM IN THE CHART FROM A LIST OF TIGHT TRIPLES.** Take a tie and a list of
dominating triples whose gaps have a positive trace and a positive second invariant. If the
squared brackets of the list are a stress of the first-order forms, and the forms have no common
zero other than `0`, then near the tie some listed triple has a positive semidefinite chart gap
with a determinant of `c ‖H‖` or more, and off the tie this gap is positive definite. -/
theorem typeDChart_local_domination_of_tightList {n : ℕ} [NeZero n] (D : WeightedDesign 6 3)
    (htie : IsTie D) (T : Fin n → Finset (Fin 6)) (hcard : ∀ k, (T k).card = 3)
    (hdom : ∀ k, Dominates D (T k))
    (htrace : ∀ k, 0 < (subsetSum D (T k) - 1) 0 0 + (subsetSum D (T k) - 1) 1 1
      + (subsetSum D (T k) - 1) 2 2)
    (hsecond : ∀ k, 0 < secondInvariantThree (subsetSum D (T k) - 1))
    (hstress : ∀ H, ∑ k, shadowDeterminant D (T k) * typeDGapForm D (T k) H = 0)
    (hspan : ∀ H, (∀ k, typeDGapForm D (T k) H = 0) → H = 0) :
    ∃ c : ℝ, 0 < c ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ H : Fin 3 → Fin 3 → ℝ, ‖H‖ < δ →
      ∃ k : Fin n, c * ‖H‖ ≤ (typeDChartGap D (T k) H).det
        ∧ (typeDChartGap D (T k) H).PosSemidef
        ∧ (H ≠ 0 → (typeDChartGap D (T k) H).PosDef) := by
  set G : Fin n → Matrix (Fin 3) (Fin 3) ℝ := fun k => subsetSum D (T k) - 1 with hGdef
  set α := ∑ c, ∑ i, |D.atom c i| with hα
  have hα0 : 0 ≤ α := Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun i _ => abs_nonneg _
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨0, Finset.mem_univ _⟩
  have hΓ : ∀ k i j, |G k i j| ≤ ∑ k, ∑ i, ∑ j, |G k i j| := fun k i j =>
    ((Finset.single_le_sum (f := fun j => |G k i j|) (fun j _ => abs_nonneg _)
      (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, |G k i j|)
      (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ i))).trans
    (Finset.single_le_sum (f := fun k => ∑ i, ∑ j, |G k i j|)
      (fun k _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _)
      (Finset.mem_univ k))
  have hdet : ∀ k, (G k).det = 0 := fun k =>
    det_subsetSum_sub_one_eq_zero_of_isTie_of_dominates D htie (hcard k) (hdom k)
  have hLin : ∀ k H i j, |typeDGapLinear D (T k) H i j| ≤ 12 * α * ‖H‖ := by
    intro k H i j
    have h := abs_sum_typeDGapCoeff_smul_le D (T k)
      (fun c => vecMulVec (D.atom c) (typeDLightInc H c) + vecMulVec (typeDLightInc H c) (D.atom c))
      (2 * α * ‖H‖) i j fun c => by
        simp only [Matrix.add_apply, vecMulVec_apply]
        have a1 := abs_designAtom_le_sum D c i
        have a2 := abs_designAtom_le_sum D c j
        have b1 := abs_typeDLightInc_le H c i
        have b2 := abs_typeDLightInc_le H c j
        calc |D.atom c i * typeDLightInc H c j + typeDLightInc H c i * D.atom c j|
            ≤ |D.atom c i| * |typeDLightInc H c j| + |typeDLightInc H c i| * |D.atom c j| := by
              rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
          _ ≤ α * ‖H‖ + ‖H‖ * α := by
              gcongr
          _ = 2 * α * ‖H‖ := by ring
    unfold typeDGapLinear
    linarith
  have hQuad : ∀ k H i j, |typeDGapQuadratic D (T k) H i j| ≤ 6 * ‖H‖ ^ 2 := by
    intro k H i j
    have h := abs_sum_typeDGapCoeff_smul_le D (T k)
      (fun c => atomMatrix (typeDLightInc H c)) (‖H‖ ^ 2) i j fun c => by
        simp only [atomMatrix, vecMulVec_apply, abs_mul]
        have b1 := abs_typeDLightInc_le H c i
        have b2 := abs_typeDLightInc_le H c j
        rw [sq]
        exact mul_le_mul b1 b2 (abs_nonneg _) (norm_nonneg _)
    unfold typeDGapQuadratic
    exact h
  have hcert := local_domination_of_gapCertificate
    (fun k Z => typeDChartGap D (T k) Z) 0 G
    (fun k H => typeDGapLinear D (T k) H)
    (fun k H => typeDGapQuadratic D (T k) H)
    (fun k => typeDGapForm D (T k))
    (fun k => shadowDeterminant D (T k))
    (12 * α) 6 (∑ k, ∑ i, ∑ j, |G k i j|)
    (Finset.univ.inf' hne fun k => G k 0 0 + G k 1 1 + G k 2 2)
    (Finset.univ.inf' hne fun k => secondInvariantThree (G k)) (by positivity) (by norm_num)
    (fun k H => by rw [zero_add]; exact typeDChartGap_expand D _ H)
    (fun k Z => typeDChartGap_transpose D _ Z)
    (fun k H i j => by have := hLin k H i j; linarith)
    hQuad hΓ hdet (fun k => Finset.inf'_le _ (Finset.mem_univ k))
    ((Finset.lt_inf'_iff hne).mpr fun k _ => htrace k)
    (fun k => Finset.inf'_le _ (Finset.mem_univ k))
    ((Finset.lt_inf'_iff hne).mpr fun k _ => hsecond k)
    (fun k H => rfl)
    (fun k => shadowDeterminant_pos_of_dominates D (hcard k) (hdom k))
    hstress hspan
  simpa only [zero_add] using hcert

/-- **THE LOCAL THEOREM IN DESIGN FORM, FROM THE CHART FORM.** Each design in this theorem has the
weights of `D` and an invertible frame. If the chart point of the design has a norm less than
`δ`, then a listed triple dominates, and off the base design it dominates strictly. -/
theorem typeDChart_design_local_domination {n : ℕ} (D : WeightedDesign 6 3)
    (T : Fin n → Finset (Fin 6)) (hframe : (typeDFrame D).det ≠ 0)
    (hchart : ∃ c : ℝ, 0 < c ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ H : Fin 3 → Fin 3 → ℝ, ‖H‖ < δ →
      ∃ k : Fin n, c * ‖H‖ ≤ (typeDChartGap D (T k) H).det
        ∧ (typeDChartGap D (T k) H).PosSemidef
        ∧ (H ≠ 0 → (typeDChartGap D (T k) H).PosDef)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ D' : WeightedDesign 6 3, D'.weight = D.weight →
      (typeDFrame D').det ≠ 0 → ‖typeDChartOfDesign D D'‖ < δ →
        ∃ k : Fin n, Dominates D' (T k)
          ∧ (typeDChartOfDesign D D' ≠ 0 → (subsetSum D' (T k) - 1).PosDef) := by
  obtain ⟨_c, _hc, δ, hδ, hlocal⟩ := hchart
  refine ⟨δ, hδ, fun D' hw hD' hH => ?_⟩
  obtain ⟨k, _hgrow, hpsd, hpd⟩ := hlocal _ hH
  have hunit : IsUnit (typeDChartMap D D')ᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, typeDChartMap, Matrix.det_mul,
      Matrix.det_transpose, Matrix.det_nonsing_inv, Matrix.det_transpose]
    rw [Ring.inverse_eq_inv]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero hframe (inv_ne_zero hD'))
  rw [typeDChartGap_chartOfDesign D D' hD' hw] at hpsd hpd
  have hpsdIff := Matrix.IsUnit.posSemidef_star_left_conjugate_iff
    (x := subsetSum D' (T k) - 1) hunit
  have hpdIff := Matrix.IsUnit.posDef_star_left_conjugate_iff
    (x := subsetSum D' (T k) - 1) hunit
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_transpose] at hpsdIff hpdIff
  exact ⟨k, hpsdIff.mp hpsd, fun hne => hpdIff.mp (hpd hne)⟩

/-! ## 1. The merged `(4,3)` design of a type-C design -/

/-- **THE MERGED `(4,3)` DESIGN.** For a `(6,3)` design with `a₃ = a₁` and `a₅ = a₁`, this design
has the atoms `a₁, a₀, a₄, a₂` and the weights `t₁ + t₃ + t₅, t₀, t₄, t₂`. -/
noncomputable def typeCMergedDesign (D : WeightedDesign 6 3) (h3 : D.atom 3 = D.atom 1)
    (h5 : D.atom 5 = D.atom 1) : WeightedDesign 4 3 where
  atom := ![D.atom 1, D.atom 0, D.atom 4, D.atom 2]
  weight := ![D.weight 1 + D.weight 3 + D.weight 5, D.weight 0, D.weight 4, D.weight 2]
  weight_pos := by
    intro c
    have w0 := D.weight_pos 0
    have w1 := D.weight_pos 1
    have w2 := D.weight_pos 2
    have w3 := D.weight_pos 3
    have w4 := D.weight_pos 4
    have w5 := D.weight_pos 5
    fin_cases c <;> simp <;> linarith
  weight_sum_one := by
    have h := D.weight_sum_one
    rw [Fin.sum_univ_six] at h
    rw [Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    linarith
  isParseval := by
    have h := D.isParseval
    rw [Fin.sum_univ_six, h3, h5] at h
    rw [Fin.sum_univ_four, ← h]
    ext i j
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]
    ring

/-- The atoms of the merged design. -/
theorem typeCMergedDesign_atom (D : WeightedDesign 6 3) (h3 : D.atom 3 = D.atom 1)
    (h5 : D.atom 5 = D.atom 1) :
    (typeCMergedDesign D h3 h5).atom = ![D.atom 1, D.atom 0, D.atom 4, D.atom 2] := rfl

/-- The weights of the merged design. -/
theorem typeCMergedDesign_weight (D : WeightedDesign 6 3) (h3 : D.atom 3 = D.atom 1)
    (h5 : D.atom 5 = D.atom 1) :
    (typeCMergedDesign D h3 h5).weight
      = ![D.weight 1 + D.weight 3 + D.weight 5, D.weight 0, D.weight 4, D.weight 2] := rfl

/-- The label map of the merge. -/
def typeCLabel : Fin 4 → Fin 6 := ![1, 0, 4, 2]

/-- The label map of the merge is injective. -/
theorem typeCLabel_injective : Function.Injective typeCLabel := by decide

/-- A subset sum of the merged design is a subset sum of the type-C design. -/
theorem subsetSum_typeCMergedDesign (D : WeightedDesign 6 3) (h3 : D.atom 3 = D.atom 1)
    (h5 : D.atom 5 = D.atom 1) (C : Finset (Fin 4)) :
    subsetSum (typeCMergedDesign D h3 h5) C = subsetSum D (C.image typeCLabel) := by
  rw [subsetSum, subsetSum, Finset.sum_image (fun x _ y _ h => typeCLabel_injective h)]
  refine Finset.sum_congr rfl fun c _ => ?_
  fin_cases c <;> rfl

/-- **THE MERGED DESIGN OF A TYPE-C TIE IS A TIE.** The `(4,3)` cell gives a dominator. A strict
dominator of the merged design lifts to a strict dominator of the type-C tie. -/
theorem isTie_typeCMergedDesign (D : WeightedDesign 6 3) (h3 : D.atom 3 = D.atom 1)
    (h5 : D.atom 5 = D.atom 1) (htie : IsTie D) : IsTie (typeCMergedDesign D h3 h5) := by
  refine ⟨gtzWeighted_of_le_five 4 3 (by norm_num) (by norm_num) _, ?_⟩
  intro C hcard hposDef
  rw [subsetSum_typeCMergedDesign] at hposDef
  refine htie.2 (C.image typeCLabel) ?_ hposDef
  rw [Finset.card_image_of_injective _ typeCLabel_injective, hcard]

/-- **THE TYPE-D SPLIT OF THE MERGED TIE IS A TYPE-D TIE.** Its atoms are
`a₁, a₀, a₀, a₁, a₄, a₂`. -/
theorem isTie_typeCSplit (D : WeightedDesign 6 3) (h3 : D.atom 3 = D.atom 1)
    (h5 : D.atom 5 = D.atom 1) (htie : IsTie D) :
    IsTie (fourThreeSplitDesign (typeCMergedDesign D h3 h5)) :=
  isTie_fourThreeSplitDesign _ (isTie_typeCMergedDesign D h3 h5 htie)

/-! ## 2. The ten tight triples of a type-C tie

The tight list is `Gtz.tieCTight`: the three heavies `{0, 2, 4}`, and the nine triples of two
heavies and one light copy. -/

/-- Two triples with the same subset sum dominate together. -/
private theorem typeC_dominates_of_subsetSum_eq {D : WeightedDesign 6 3} {C C' : Finset (Fin 6)}
    (h : subsetSum D C = subsetSum D C') (hdom : Dominates D C') : Dominates D C := by
  unfold Dominates at hdom ⊢
  rw [h]
  exact hdom

/-- **EACH TIGHT TRIPLE OF A TYPE-C TIE DOMINATES.** The four merged triples dominate, because a
`(4,3)` tie is total. The six other tight triples are copies of three of them. -/
theorem typeC_tight_dominates (D : WeightedDesign 6 3) (h3 : D.atom 3 = D.atom 1)
    (h5 : D.atom 5 = D.atom 1) (htie : IsTie D) (k : Fin 10) : Dominates D (tieCTight k) := by
  have htieE := isTie_typeCMergedDesign D h3 h5 htie
  have hdom : ∀ S : Finset (Fin 4), S.card = 3 → Dominates D (S.image typeCLabel) := by
    intro S hS
    have h := corankOne_isTie_dominates (k := 3) (by norm_num) _ htieE hS
    unfold Dominates at h ⊢
    rwa [subsetSum_typeCMergedDesign] at h
  have d014 : Dominates D {0, 1, 4} := by
    have h : ({0, 1, 2} : Finset (Fin 4)).image typeCLabel = {0, 1, 4} := by decide
    rw [← h]
    exact hdom _ (by decide)
  have d012 : Dominates D {0, 1, 2} := by
    have h : ({0, 1, 3} : Finset (Fin 4)).image typeCLabel = {0, 1, 2} := by decide
    rw [← h]
    exact hdom _ (by decide)
  have d124 : Dominates D {1, 2, 4} := by
    have h : ({0, 2, 3} : Finset (Fin 4)).image typeCLabel = {1, 2, 4} := by decide
    rw [← h]
    exact hdom _ (by decide)
  have d024 : Dominates D {0, 2, 4} := by
    have h : ({1, 2, 3} : Finset (Fin 4)).image typeCLabel = {0, 2, 4} := by decide
    rw [← h]
    exact hdom _ (by decide)
  have copy : ∀ {a b c a' b' c' : Fin 6}, a ≠ b → a ≠ c → b ≠ c → a' ≠ b' → a' ≠ c' → b' ≠ c' →
      atomMatrix (D.atom a) + atomMatrix (D.atom b) + atomMatrix (D.atom c)
        = atomMatrix (D.atom a') + atomMatrix (D.atom b') + atomMatrix (D.atom c') →
      Dominates D {a', b', c'} → Dominates D {a, b, c} := by
    intro a b c a' b' c' hab hac hbc hab' hac' hbc' hsum hdom
    refine typeC_dominates_of_subsetSum_eq ?_ hdom
    rw [subsetSum_triple_of_ne D hab hac hbc, subsetSum_triple_of_ne D hab' hac' hbc', hsum]
  fin_cases k <;>
    simp only [tieCTight, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
  · exact d012
  · exact d014
  · exact copy (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by rw [h3]; abel) d012
  · exact d024
  · exact copy (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by rw [h5]; abel) d012
  · exact copy (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by rw [h3]) d014
  · exact copy (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by rw [h5]; abel) d014
  · exact d124
  · exact copy (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by rw [h3]; abel) d124
  · exact copy (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by rw [h5]; abel) d124

/-- **EACH OTHER TRIPLE OF A TYPE-C DESIGN IS COPLANAR.** A triple that is not in the tight list
holds two equal light atoms, so its squared bracket is zero. -/
theorem typeC_shadowDeterminant_eq_zero_of_not_tight (D : WeightedDesign 6 3)
    (h3 : D.atom 3 = D.atom 1) (h5 : D.atom 5 = D.atom 1) {C : Finset (Fin 6)}
    (hC : C.card = 3) (hnot : ∀ k, tieCTight k ≠ C) : shadowDeterminant D C = 0 := by
  have hmem : C ∈ uniformTriples := mem_uniformTriples.mpr hC
  rw [uniformTriples_eq_explicit] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  have z13 : ∀ S : Finset (Fin 6), S.card = 3 → 1 ∈ S → 3 ∈ S → shadowDeterminant D S = 0 :=
    fun S hS ha hb => shadowDeterminant_eq_zero_of_atom_eq D hS ha hb (by decide) h3.symm
  have z15 : ∀ S : Finset (Fin 6), S.card = 3 → 1 ∈ S → 5 ∈ S → shadowDeterminant D S = 0 :=
    fun S hS ha hb => shadowDeterminant_eq_zero_of_atom_eq D hS ha hb (by decide) h5.symm
  have z35 : ∀ S : Finset (Fin 6), S.card = 3 → 3 ∈ S → 5 ∈ S → shadowDeterminant D S = 0 :=
    fun S hS ha hb => shadowDeterminant_eq_zero_of_atom_eq D hS ha hb (by decide) (h3.trans h5.symm)
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (hnot 0 (by decide)).elim
  · exact z13 _ hC (by decide) (by decide)
  · exact (hnot 1 (by decide)).elim
  · exact z15 _ hC (by decide) (by decide)
  · exact (hnot 2 (by decide)).elim
  · exact (hnot 3 (by decide)).elim
  · exact (hnot 4 (by decide)).elim
  · exact (hnot 5 (by decide)).elim
  · exact z35 _ hC (by decide) (by decide)
  · exact (hnot 6 (by decide)).elim
  · exact z13 _ hC (by decide) (by decide)
  · exact (hnot 7 (by decide)).elim
  · exact z15 _ hC (by decide) (by decide)
  · exact z13 _ hC (by decide) (by decide)
  · exact z13 _ hC (by decide) (by decide)
  · exact z15 _ hC (by decide) (by decide)
  · exact (hnot 8 (by decide)).elim
  · exact z35 _ hC (by decide) (by decide)
  · exact (hnot 9 (by decide)).elim
  · exact z35 _ hC (by decide) (by decide)

/-- **THE LOOSE TRIPLES OF A TYPE-C TIE ARE COPLANAR.** -/
theorem typeC_nonDominatingCoplanar (D : WeightedDesign 6 3) (h3 : D.atom 3 = D.atom 1)
    (h5 : D.atom 5 = D.atom 1) (htie : IsTie D) : NonDominatingCoplanar D := by
  intro C hC hnd
  refine typeC_shadowDeterminant_eq_zero_of_not_tight D h3 h5 hC fun k hk => hnd ?_
  rw [← hk]
  exact typeC_tight_dominates D h3 h5 htie k

/-! ## 3. The atom facts of a type-C tie, from the type-D split -/

/-- **THE MERGED ATOMS OF A TYPE-C TIE.** The atoms `a₁, a₀, a₄, a₂` have leverages more than
one, positive pair gaps and nonzero pairings. -/
theorem typeC_merged_positivity (D : WeightedDesign 6 3) (h3 : D.atom 3 = D.atom 1)
    (h5 : D.atom 5 = D.atom 1) (htie : IsTie D) :
    (1 < D.atom 1 ⬝ᵥ D.atom 1 ∧ 1 < D.atom 0 ⬝ᵥ D.atom 0 ∧ 1 < D.atom 4 ⬝ᵥ D.atom 4
      ∧ 1 < D.atom 2 ⬝ᵥ D.atom 2)
    ∧ (0 < typeDAtomPairGap D 1 0 ∧ 0 < typeDAtomPairGap D 1 4 ∧ 0 < typeDAtomPairGap D 1 2
      ∧ 0 < typeDAtomPairGap D 0 4 ∧ 0 < typeDAtomPairGap D 0 2 ∧ 0 < typeDAtomPairGap D 4 2)
    ∧ (D.atom 1 ⬝ᵥ D.atom 0 ≠ 0 ∧ D.atom 1 ⬝ᵥ D.atom 4 ≠ 0 ∧ D.atom 1 ⬝ᵥ D.atom 2 ≠ 0
      ∧ D.atom 0 ⬝ᵥ D.atom 4 ≠ 0 ∧ D.atom 0 ⬝ᵥ D.atom 2 ≠ 0 ∧ D.atom 4 ⬝ᵥ D.atom 2 ≠ 0) := by
  set E := fourThreeSplitDesign (typeCMergedDesign D h3 h5) with hE
  have htieE : IsTie E := isTie_typeCSplit D h3 h5 htie
  obtain ⟨⟨g0, g1, g4, g5⟩, ⟨p01, p04, p05, p14, p15, p45⟩⟩ :=
    typeD_gap_positivity E rfl rfl htieE
  have hne := typeD_pairing_ne_zero E rfl rfl htieE
  exact ⟨⟨g0, g1, g4, g5⟩, ⟨p01, p04, p05, p14, p15, p45⟩,
    ⟨hne 0 1 (by decide), hne 0 4 (by decide), hne 0 5 (by decide), hne 1 4 (by decide),
      hne 1 5 (by decide), hne 4 5 (by decide)⟩⟩

/-- **THE APEX RELATIONS AT THE LIGHT ATOM.** For each merged triple through the light atom `a₁`,
with the apex `a₁`: `(|a₁|² - 1)(a_y · a_z) + 2 (a₁ · a_y)(a₁ · a_z) = 0`. -/
theorem typeC_apex_relations_light (D : WeightedDesign 6 3) (h3 : D.atom 3 = D.atom 1)
    (h5 : D.atom 5 = D.atom 1) (htie : IsTie D) :
    (D.atom 1 ⬝ᵥ D.atom 1 - 1) * (D.atom 0 ⬝ᵥ D.atom 4)
        + 2 * ((D.atom 1 ⬝ᵥ D.atom 0) * (D.atom 1 ⬝ᵥ D.atom 4)) = 0
      ∧ (D.atom 1 ⬝ᵥ D.atom 1 - 1) * (D.atom 0 ⬝ᵥ D.atom 2)
        + 2 * ((D.atom 1 ⬝ᵥ D.atom 0) * (D.atom 1 ⬝ᵥ D.atom 2)) = 0
      ∧ (D.atom 1 ⬝ᵥ D.atom 1 - 1) * (D.atom 4 ⬝ᵥ D.atom 2)
        + 2 * ((D.atom 1 ⬝ᵥ D.atom 4) * (D.atom 1 ⬝ᵥ D.atom 2)) = 0 := by
  set E := fourThreeSplitDesign (typeCMergedDesign D h3 h5) with hE
  have htieE : IsTie E := isTie_typeCSplit D h3 h5 htie
  obtain ⟨⟨r0a, -, -⟩, ⟨r1a, -, -⟩, ⟨r2a, -, -⟩, -⟩ := typeD_apex_relations E rfl rfl htieE
  exact ⟨r0a, r1a, r2a⟩

/-- **THE NULL PAIRINGS OF THE FOUR MERGED TRIPLES OF A TYPE-C TIE.** The pairing of each atom of
a merged triple with the null vector is the pairing of the two other atoms. -/
theorem typeC_null_pairings (D : WeightedDesign 6 3) (h3 : D.atom 3 = D.atom 1)
    (h5 : D.atom 5 = D.atom 1) (htie : IsTie D) :
    (D.atom 1 ⬝ᵥ typeDNull D 1 0 4 = D.atom 0 ⬝ᵥ D.atom 4
      ∧ D.atom 0 ⬝ᵥ typeDNull D 1 0 4 = D.atom 1 ⬝ᵥ D.atom 4
      ∧ D.atom 4 ⬝ᵥ typeDNull D 1 0 4 = D.atom 1 ⬝ᵥ D.atom 0)
    ∧ (D.atom 1 ⬝ᵥ typeDNull D 1 0 2 = D.atom 0 ⬝ᵥ D.atom 2
      ∧ D.atom 0 ⬝ᵥ typeDNull D 1 0 2 = D.atom 1 ⬝ᵥ D.atom 2
      ∧ D.atom 2 ⬝ᵥ typeDNull D 1 0 2 = D.atom 1 ⬝ᵥ D.atom 0)
    ∧ (D.atom 1 ⬝ᵥ typeDNull D 1 4 2 = D.atom 4 ⬝ᵥ D.atom 2
      ∧ D.atom 4 ⬝ᵥ typeDNull D 1 4 2 = D.atom 1 ⬝ᵥ D.atom 2
      ∧ D.atom 2 ⬝ᵥ typeDNull D 1 4 2 = D.atom 1 ⬝ᵥ D.atom 4)
    ∧ (D.atom 0 ⬝ᵥ typeDNull D 0 4 2 = D.atom 4 ⬝ᵥ D.atom 2
      ∧ D.atom 4 ⬝ᵥ typeDNull D 0 4 2 = D.atom 0 ⬝ᵥ D.atom 2
      ∧ D.atom 2 ⬝ᵥ typeDNull D 0 4 2 = D.atom 0 ⬝ᵥ D.atom 4) := by
  set E := fourThreeSplitDesign (typeCMergedDesign D h3 h5) with hE
  have htieE : IsTie E := isTie_typeCSplit D h3 h5 htie
  exact typeD_null_pairings E rfl rfl htieE

/-- **THE NULL VECTORS OF THE THREE MERGED TRIPLES THROUGH THE LIGHT ATOM ARE A BASIS.** -/
theorem typeC_null_basis (D : WeightedDesign 6 3) (h3 : D.atom 3 = D.atom 1)
    (h5 : D.atom 5 = D.atom 1) (htie : IsTie D) :
    (Matrix.of ![typeDNull D 1 0 2, typeDNull D 1 0 4, typeDNull D 1 4 2]).det ≠ 0 := by
  set E := fourThreeSplitDesign (typeCMergedDesign D h3 h5) with hE
  have htieE : IsTie E := isTie_typeCSplit D h3 h5 htie
  exact (typeD_null_bases E rfl rfl htieE).2

/-! ## 4. The tight gaps of a type-C tie -/

/-- The null vector of the gap of each tight triple, in the order of `Gtz.tieCTight`. It is the
null vector of its merged triple. -/
noncomputable def typeCTightNull (D : WeightedDesign 6 3) : Fin 10 → Fin 3 → ℝ :=
  ![typeDNull D 1 0 2, typeDNull D 1 0 4, typeDNull D 1 0 2, typeDNull D 0 4 2,
    typeDNull D 1 0 2, typeDNull D 1 0 4, typeDNull D 1 0 4, typeDNull D 1 4 2,
    typeDNull D 1 4 2, typeDNull D 1 4 2]

/-- **THE GAP OF EACH TIGHT TRIPLE OF A TYPE-C TIE SENDS ITS NULL VECTOR TO ZERO.** -/
theorem typeC_tightNull_mulVec (D : WeightedDesign 6 3) (h3 : D.atom 3 = D.atom 1)
    (h5 : D.atom 5 = D.atom 1) (htie : IsTie D) (k : Fin 10) :
    (subsetSum D (tieCTight k) - 1) *ᵥ typeCTightNull D k = 0 := by
  obtain ⟨⟨p0a, p0b, p0c⟩, ⟨p1a, p1b, p1c⟩, ⟨p2a, p2b, p2c⟩, ⟨p3a, p3b, p3c⟩⟩ :=
    typeC_null_pairings D h3 h5 htie
  have n104 := subsetSum_sub_one_mulVec_typeDNull D (x := 1) (y := 0) (z := 4) (by decide)
    (by decide) (by decide) p0a p0b p0c
  have n102 := subsetSum_sub_one_mulVec_typeDNull D (x := 1) (y := 0) (z := 2) (by decide)
    (by decide) (by decide) p1a p1b p1c
  have n142 := subsetSum_sub_one_mulVec_typeDNull D (x := 1) (y := 4) (z := 2) (by decide)
    (by decide) (by decide) p2a p2b p2c
  have n042 := subsetSum_sub_one_mulVec_typeDNull D (x := 0) (y := 4) (z := 2) (by decide)
    (by decide) (by decide) p3a p3b p3c
  have s104 : ({1, 0, 4} : Finset (Fin 6)) = {0, 1, 4} := by decide
  have s102 : ({1, 0, 2} : Finset (Fin 6)) = {0, 1, 2} := by decide
  have s142 : ({1, 4, 2} : Finset (Fin 6)) = {1, 2, 4} := by decide
  have s042 : ({0, 4, 2} : Finset (Fin 6)) = {0, 2, 4} := by decide
  rw [s104] at n104
  rw [s102] at n102
  rw [s142] at n142
  rw [s042] at n042
  have e023 : subsetSum D {0, 2, 3} = subsetSum D {0, 1, 2} := by
    rw [subsetSum_triple_of_ne D (by decide) (by decide) (by decide),
      subsetSum_triple_of_ne D (by decide) (by decide) (by decide), h3]
    abel
  have e025 : subsetSum D {0, 2, 5} = subsetSum D {0, 1, 2} := by
    rw [subsetSum_triple_of_ne D (by decide) (by decide) (by decide),
      subsetSum_triple_of_ne D (by decide) (by decide) (by decide), h5]
    abel
  have e034 : subsetSum D {0, 3, 4} = subsetSum D {0, 1, 4} := by
    rw [subsetSum_triple_of_ne D (by decide) (by decide) (by decide),
      subsetSum_triple_of_ne D (by decide) (by decide) (by decide), h3]
  have e045 : subsetSum D {0, 4, 5} = subsetSum D {0, 1, 4} := by
    rw [subsetSum_triple_of_ne D (by decide) (by decide) (by decide),
      subsetSum_triple_of_ne D (by decide) (by decide) (by decide), h5]
    abel
  have e234 : subsetSum D {2, 3, 4} = subsetSum D {1, 2, 4} := by
    rw [subsetSum_triple_of_ne D (by decide) (by decide) (by decide),
      subsetSum_triple_of_ne D (by decide) (by decide) (by decide), h3]
    abel
  have e245 : subsetSum D {2, 4, 5} = subsetSum D {1, 2, 4} := by
    rw [subsetSum_triple_of_ne D (by decide) (by decide) (by decide),
      subsetSum_triple_of_ne D (by decide) (by decide) (by decide), h5]
    abel
  fin_cases k <;>
    simp only [tieCTight, typeCTightNull, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
  · exact n102
  · exact n104
  · rw [e023]; exact n102
  · exact n042
  · rw [e025]; exact n102
  · rw [e034]; exact n104
  · rw [e045]; exact n104
  · exact n142
  · rw [e234]; exact n142
  · rw [e245]; exact n142

/-- **THE GAP OF EACH TIGHT TRIPLE OF A TYPE-C TIE HAS A POSITIVE TRACE AND A POSITIVE SECOND
INVARIANT.** Its determinant is zero. Then the gap is positive semidefinite of rank two. -/
theorem typeC_tight_invariants (D : WeightedDesign 6 3) (h3 : D.atom 3 = D.atom 1)
    (h5 : D.atom 5 = D.atom 1) (htie : IsTie D) (k : Fin 10) :
    0 < (subsetSum D (tieCTight k) - 1) 0 0 + (subsetSum D (tieCTight k) - 1) 1 1
        + (subsetSum D (tieCTight k) - 1) 2 2
      ∧ 0 < secondInvariantThree (subsetSum D (tieCTight k) - 1) := by
  obtain ⟨⟨g1, g0, g4, g2⟩, ⟨p10, p14, p12, p04, p02, p42⟩, -⟩ :=
    typeC_merged_positivity D h3 h5 htie
  unfold typeDAtomPairGap at p10 p14 p12 p04 p02 p42
  have c01 : D.atom 0 ⬝ᵥ D.atom 1 = D.atom 1 ⬝ᵥ D.atom 0 := dotProduct_comm _ _
  have c21 : D.atom 2 ⬝ᵥ D.atom 1 = D.atom 1 ⬝ᵥ D.atom 2 := dotProduct_comm _ _
  have c24 : D.atom 2 ⬝ᵥ D.atom 4 = D.atom 4 ⬝ᵥ D.atom 2 := dotProduct_comm _ _
  have c41 : D.atom 4 ⬝ᵥ D.atom 1 = D.atom 1 ⬝ᵥ D.atom 4 := dotProduct_comm _ _
  fin_cases k <;>
    simp only [tieCTight, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    rw [typeD_trace_subsetSum_sub_one_triple D (by decide) (by decide) (by decide),
      typeD_secondInvariantThree_subsetSum_sub_one D (by decide) (by decide) (by decide)] <;>
    simp only [typeDAtomPairGap, h3, h5, c01, c21, c24, c41] <;>
    constructor <;> linarith

/-! ## 5. The canonical stress of a type-C tie in the chart -/

/-- **THE CANONICAL STRESS OF A TYPE-C TIE IN THE CHART.** The squared Plücker coordinates of the
ten tight triples are a positive stress of their first-order forms, at each type-C tie, at its
own weights. -/
theorem typeC_chart_stress (D : WeightedDesign 6 3) (h3 : D.atom 3 = D.atom 1)
    (h5 : D.atom 5 = D.atom 1) (htie : IsTie D) (H : Fin 3 → Fin 3 → ℝ) :
    ∑ k, shadowDeterminant D (tieCTight k) * typeDGapForm D (tieCTight k) H = 0 := by
  have hsum := sum_shadowDeterminant_mul_typeDGapForm_eq_zero D htie
    (typeC_nonDominatingCoplanar D h3 h5 htie) H
  rw [sum_uniformTriples_eq_sum_enum tieCTight tieCTight_injective tieCTight_card] at hsum
  · exact hsum
  · intro C hC hnot
    rw [typeC_shadowDeterminant_eq_zero_of_not_tight D h3 h5 (mem_uniformTriples.mp hC) hnot,
      zero_mul]

/-! ## 6. The ten tight forms have full rank nine -/

/-- A vector orthogonal to three rows with a nonzero determinant is zero. -/
private theorem typeC_eq_zero_of_dotProduct_rows {u v w h : Fin 3 → ℝ}
    (hdet : (Matrix.of ![u, v, w]).det ≠ 0) (hu : h ⬝ᵥ u = 0) (hv : h ⬝ᵥ v = 0)
    (hw : h ⬝ᵥ w = 0) : h = 0 := by
  refine Matrix.eq_zero_of_mulVec_eq_zero hdet ?_
  ext i
  fin_cases i
  · simpa [Matrix.mulVec, dotProduct_comm] using hu
  · simpa [Matrix.mulVec, dotProduct_comm] using hv
  · simpa [Matrix.mulVec, dotProduct_comm] using hw

/-- **THE TEN TIGHT FORMS OF A TYPE-C TIE HAVE FULL RANK.** A chart direction is zero if each
tight form is zero on it. The three copies of each merged triple through the light atom separate
the three moved rows. The null vectors of these three merged triples are a basis. -/
theorem typeC_gapForm_eq_zero_imp (D : WeightedDesign 6 3) (h3 : D.atom 3 = D.atom 1)
    (h5 : D.atom 5 = D.atom 1) (htie : IsTie D) (H : Fin 3 → Fin 3 → ℝ)
    (hzero : ∀ k, typeDGapForm D (tieCTight k) H = 0) : H = 0 := by
  have heq : ∀ k, typeDGapCoeff D (tieCTight k) 3 * (D.atom 3 ⬝ᵥ typeCTightNull D k)
        * (H 0 ⬝ᵥ typeCTightNull D k)
      + typeDGapCoeff D (tieCTight k) 2 * (D.atom 2 ⬝ᵥ typeCTightNull D k)
        * (H 1 ⬝ᵥ typeCTightNull D k)
      + typeDGapCoeff D (tieCTight k) 5 * (D.atom 5 ⬝ᵥ typeCTightNull D k)
        * (H 2 ⬝ᵥ typeCTightNull D k) = 0 := by
    intro k
    have h := dotProduct_self_mul_typeDGapForm D (tieCTight k) H
      (typeC_tightNull_mulVec D h3 h5 htie k)
    rw [hzero k, mul_zero] at h
    have he2 := (typeC_tight_invariants D h3 h5 htie k).2
    rcases mul_eq_zero.mp h.symm with h0 | h0
    · exact absurd h0 he2.ne'
    · linarith
  -- `E1, E2, E3` are the copies `{0,1,2}, {0,2,3}, {0,2,5}` of the merged triple `{a₁, a₀, a₂}`.
  -- `E4, E5, E6` are the copies of `{a₁, a₀, a₄}`, and `E7, E8, E9` are the copies of `{a₁, a₄, a₂}`.
  have E1 := heq 0; have E2 := heq 2; have E3 := heq 4; have E4 := heq 1
  have E5 := heq 5; have E6 := heq 6; have E7 := heq 7; have E8 := heq 8; have E9 := heq 9
  simp +decide only [typeDGapCoeff, typeCTightNull, Matrix.cons_val, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, ite_true, ite_false, h3,
    h5] at E1 E2 E3 E4 E5 E6 E7 E8 E9
  obtain ⟨⟨p0a, -, -⟩, ⟨p1a, -, p1c⟩, ⟨p2a, -, p2c⟩, -⟩ := typeC_null_pairings D h3 h5 htie
  obtain ⟨r0a, r1a, r2a⟩ := typeC_apex_relations_light D h3 h5 htie
  obtain ⟨⟨g1, -, -, -⟩, -, ⟨n10, n14, n12, n04, n02, n42⟩⟩ :=
    typeC_merged_positivity D h3 h5 htie
  have hbase := typeC_null_basis D h3 h5 htie
  have w2 := D.weight_pos 2
  have hsum : D.weight 0 + D.weight 1 + D.weight 2 + D.weight 3 + D.weight 4 + D.weight 5 = 1 := by
    have h := D.weight_sum_one
    rw [Fin.sum_univ_six] at h
    exact h
  have l2 : 0 < 1 - D.weight 2 := by
    linarith [D.weight_pos 0, D.weight_pos 1, D.weight_pos 3, D.weight_pos 4, D.weight_pos 5]
  -- the outside pairing of the merged triple `{a₁, a₀, a₄}` with the atom `a₂`
  have hS2 : D.atom 2 ⬝ᵥ typeDNull D 1 0 4 ≠ 0 := by
    intro h0
    have hk : (D.atom 1 ⬝ᵥ D.atom 1 - 1) * (D.atom 2 ⬝ᵥ typeDNull D 1 0 4)
        = -6 * ((D.atom 1 ⬝ᵥ D.atom 0) * (D.atom 1 ⬝ᵥ D.atom 4) * (D.atom 1 ⬝ᵥ D.atom 2)) := by
      rw [dotProduct_typeDNull, dotProduct_comm (D.atom 2) (D.atom 1),
        dotProduct_comm (D.atom 2) (D.atom 0), dotProduct_comm (D.atom 2) (D.atom 4)]
      linear_combination (D.atom 1 ⬝ᵥ D.atom 2) * r0a + (D.atom 1 ⬝ᵥ D.atom 4) * r1a
        + (D.atom 1 ⬝ᵥ D.atom 0) * r2a
    rw [h0, mul_zero] at hk
    have : (D.atom 1 ⬝ᵥ D.atom 0) * (D.atom 1 ⬝ᵥ D.atom 4) * (D.atom 1 ⬝ᵥ D.atom 2) = 0 := by
      linarith
    rcases mul_eq_zero.mp this with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact n10 h
      · exact n14 h
    · exact n12 h
  rw [p1a, p1c] at E1 E2 E3
  rw [p0a] at E4 E5 E6
  rw [p2a, p2c] at E7 E8 E9
  -- the null vector of `{a₁, a₀, a₂}`
  have q0a : H 0 ⬝ᵥ typeDNull D 1 0 2 = 0 := by
    have h : (D.atom 0 ⬝ᵥ D.atom 2) * (H 0 ⬝ᵥ typeDNull D 1 0 2) = 0 := by
      linear_combination E2 - E1
    exact (mul_eq_zero.mp h).resolve_left n02
  have q2a : H 2 ⬝ᵥ typeDNull D 1 0 2 = 0 := by
    have h : (D.atom 0 ⬝ᵥ D.atom 2) * (H 2 ⬝ᵥ typeDNull D 1 0 2) = 0 := by
      linear_combination E3 - E1
    exact (mul_eq_zero.mp h).resolve_left n02
  have q1a : H 1 ⬝ᵥ typeDNull D 1 0 2 = 0 := by
    have h : ((1 - D.weight 2) * (D.atom 1 ⬝ᵥ D.atom 0)) * (H 1 ⬝ᵥ typeDNull D 1 0 2) = 0 := by
      rw [q0a, q2a] at E1
      linear_combination E1
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero l2.ne' n10)
  -- the null vector of `{a₁, a₀, a₄}`
  have q0b : H 0 ⬝ᵥ typeDNull D 1 0 4 = 0 := by
    have h : (D.atom 0 ⬝ᵥ D.atom 4) * (H 0 ⬝ᵥ typeDNull D 1 0 4) = 0 := by
      linear_combination E5 - E4
    exact (mul_eq_zero.mp h).resolve_left n04
  have q2b : H 2 ⬝ᵥ typeDNull D 1 0 4 = 0 := by
    have h : (D.atom 0 ⬝ᵥ D.atom 4) * (H 2 ⬝ᵥ typeDNull D 1 0 4) = 0 := by
      linear_combination E6 - E4
    exact (mul_eq_zero.mp h).resolve_left n04
  have q1b : H 1 ⬝ᵥ typeDNull D 1 0 4 = 0 := by
    have h : (D.weight 2 * (D.atom 2 ⬝ᵥ typeDNull D 1 0 4)) * (H 1 ⬝ᵥ typeDNull D 1 0 4) = 0 := by
      rw [q0b, q2b] at E4
      linear_combination -E4
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero w2.ne' hS2)
  -- the null vector of `{a₁, a₄, a₂}`
  have q0c : H 0 ⬝ᵥ typeDNull D 1 4 2 = 0 := by
    have h : (D.atom 4 ⬝ᵥ D.atom 2) * (H 0 ⬝ᵥ typeDNull D 1 4 2) = 0 := by
      linear_combination E8 - E7
    exact (mul_eq_zero.mp h).resolve_left n42
  have q2c : H 2 ⬝ᵥ typeDNull D 1 4 2 = 0 := by
    have h : (D.atom 4 ⬝ᵥ D.atom 2) * (H 2 ⬝ᵥ typeDNull D 1 4 2) = 0 := by
      linear_combination E9 - E7
    exact (mul_eq_zero.mp h).resolve_left n42
  have q1c : H 1 ⬝ᵥ typeDNull D 1 4 2 = 0 := by
    have h : ((1 - D.weight 2) * (D.atom 1 ⬝ᵥ D.atom 4)) * (H 1 ⬝ᵥ typeDNull D 1 4 2) = 0 := by
      rw [q0c, q2c] at E7
      linear_combination E7
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero l2.ne' n14)
  have hH0 : H 0 = 0 := typeC_eq_zero_of_dotProduct_rows hbase q0a q0b q0c
  have hH1 : H 1 = 0 := typeC_eq_zero_of_dotProduct_rows hbase q1a q1b q1c
  have hH2 : H 2 = 0 := typeC_eq_zero_of_dotProduct_rows hbase q2a q2b q2c
  funext j
  fin_cases j
  · exact hH0
  · exact hH1
  · exact hH2

/-! ## 7. The local theorem at each type-C tie -/

/-- **THE LOCAL THEOREM AT EACH TYPE-C TIE, CHART FORM.** At each type-C tie, at its own weights,
there are `c > 0` and `δ > 0` with this property. At each chart point `H` with `‖H‖ < δ`, some
tight triple has a positive semidefinite chart gap with a determinant of `c ‖H‖` or more. Off the
tie, this chart gap is positive definite. The proof is first order. -/
theorem typeC_chart_local_domination (D : WeightedDesign 6 3) (h3 : D.atom 3 = D.atom 1)
    (h5 : D.atom 5 = D.atom 1) (htie : IsTie D) :
    ∃ c : ℝ, 0 < c ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ H : Fin 3 → Fin 3 → ℝ, ‖H‖ < δ →
      ∃ k : Fin 10, c * ‖H‖ ≤ (typeDChartGap D (tieCTight k) H).det
        ∧ (typeDChartGap D (tieCTight k) H).PosSemidef
        ∧ (H ≠ 0 → (typeDChartGap D (tieCTight k) H).PosDef) :=
  typeDChart_local_domination_of_tightList D htie tieCTight tieCTight_card
    (typeC_tight_dominates D h3 h5 htie) (fun k => (typeC_tight_invariants D h3 h5 htie k).1)
    (fun k => (typeC_tight_invariants D h3 h5 htie k).2) (typeC_chart_stress D h3 h5 htie)
    (typeC_gapForm_eq_zero_imp D h3 h5 htie)

/-- **THE FRAME OF A TYPE-C TIE IS A BASIS.** The frame triple `{a₀, a₁, a₄}` is tight, so it
dominates. -/
theorem typeC_frame_det_ne_zero (D : WeightedDesign 6 3) (h3 : D.atom 3 = D.atom 1)
    (h5 : D.atom 5 = D.atom 1) (htie : IsTie D) : (typeDFrame D).det ≠ 0 :=
  atomBracket_ne_zero_of_dominates D 0 1 4 (typeC_tight_dominates D h3 h5 htie 1)

/-- **LOCAL GTZ AT EACH TYPE-C TIE, AT ITS OWN WEIGHTS.** Each design in this theorem has the
weights of the type-C tie and an invertible frame. If the chart point of the design has a norm
less than `δ`, then a tight triple dominates. Off the tie, this triple dominates strictly. The
tight triples are `Gtz.tieCTight`, the family of the link class `19`: the triples with two heavy
atoms or more. -/
theorem typeC_local_domination (D : WeightedDesign 6 3) (h3 : D.atom 3 = D.atom 1)
    (h5 : D.atom 5 = D.atom 1) (htie : IsTie D) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ D' : WeightedDesign 6 3, D'.weight = D.weight →
      (typeDFrame D').det ≠ 0 → ‖typeDChartOfDesign D D'‖ < δ →
        ∃ k : Fin 10, Dominates D' (tieCTight k)
          ∧ (typeDChartOfDesign D D' ≠ 0 → (subsetSum D' (tieCTight k) - 1).PosDef) :=
  typeDChart_design_local_domination D tieCTight (typeC_frame_det_ne_zero D h3 h5 htie)
    (typeC_chart_local_domination D h3 h5 htie)

end Gtz
