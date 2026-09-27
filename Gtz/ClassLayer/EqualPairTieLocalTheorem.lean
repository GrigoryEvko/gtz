/-
# The local theorem at the ties with one equal pair (types A and B)

A type-A or type-B tie is a `(6,3)` tie with one equal pair, and the merge of the pair is a
primitive `(5,3)` diamond tie. This module uses the labels `a₅ = a₀` for the pair and the chart
of `Gtz.ClassLayer.TypeDTieLocalTheorem`: the frame atoms `a₀, a₁, a₄` stay, and the light atoms
`a₃, a₂, a₅` move by the rows `H 0, H 1, H 2`.

## Generic results (section 1, for one shared place)

* `Gtz.sum_shadowDeterminant_mul_typeDGapForm_eq_zero`: at each tie whose non-dominating triples have zero
  shadow determinants, the shadow determinants are a stress of the chart forms.
* `Gtz.chart_local_domination_of_span`, `Gtz.local_domination_of_span`: at such a tie, the rank two
  of each dominating gap and the span of the dominating forms give the local theorem with linear
  growth at the weights of the tie (chart form and design form).
* `Gtz.exists_null_orthogonal_of_secondInvariant_nonpos`, `Gtz.add_atomMatrix_mulVec_adjugate_mulVec`,
  `Gtz.adjugate_null_of_dominates`, `Gtz.cross_decomposition`, `Gtz.pair_normal_equation`,
  `Gtz.dotProduct_eq_zero_of_two_pair_equations`, `Gtz.eq_zero_of_orthogonal_two_normals`: linear
  algebra in dimension three.

## The equal pair (sections 2 to 5)

* `Gtz.equalPairMergedDesign` merges the pair. The merge of a tie is a `(5,3)` tie.
* `Gtz.dominates_of_equalPair`, `Gtz.nonDominatingCoplanar_of_equalPair`: with a primitive merge,
  each triple with a nonzero bracket dominates (the `(5,3)` support law).
* `Gtz.equalPair_no_pairAnchor` (from the `(5,3)` pair-anchor theorem) and its consequences:
  `Gtz.secondInvariant_pos_of_equalPair` (each dominating gap has rank two),
  `Gtz.equalPair_atom0_dotProduct_ne_zero`, `Gtz.det_pairGap_ne_zero_of_equalPair`.
* `Gtz.dotProduct_self_mul_gapForm_copy_sub`: a triple through `a₀` and its copy through `a₅`
  have forms that differ by `2 e₂ (a₀ ⬝ n) (H 2 ⬝ n)`.
* `Gtz.gapForm_span_of_equalPair`: the span of the forms follows from `Gtz.EqualPairSeparation`
  and `Gtz.EqualPairMergedRank`. `Gtz.equalPair_chart_local_domination` and
  `Gtz.equalPair_local_domination` give the local theorem.

## The types (section 6)

* `Gtz.IsTypeATie`, `Gtz.IsTypeBTie`: the merge has exactly the coplanar triples `{0,1,2}` and
  `{1,3,4}` (type A) or `{0,1,2}` and `{0,3,4}` (type B).
* `Gtz.equalPairSeparation_of_typeA`, `Gtz.equalPairSeparation_of_typeB`: the separation holds.
* `Gtz.typeA_local_domination`, `Gtz.typeB_local_domination`: the local theorem at each tie of the
  type, at its own weights, with the merged rank as the one remaining condition.
-/
import Mathlib
import Gtz.ClassLayer.TypeDTieLocalTheorem
import Gtz.Ties.RankTwoTieStructure

namespace Gtz

open Matrix

/-! ## Generic -/

/-! ### 1b. The local theorem from the span of the tight forms -/

/-- The dominating triples of a `(6,3)` design. -/
noncomputable def dominatingTriples (D : WeightedDesign 6 3) : Finset (Finset (Fin 6)) := by
  classical
  exact uniformTriples.filter fun C => Dominates D C

/-- Membership in the dominating triples. -/
theorem mem_dominatingTriples {D : WeightedDesign 6 3} {C : Finset (Fin 6)} :
    C ∈ dominatingTriples D ↔ C.card = 3 ∧ Dominates D C := by
  classical
  unfold dominatingTriples
  rw [Finset.mem_filter, mem_uniformTriples]

/-- **A POSITIVE SEMIDEFINITE `3 × 3` MATRIX WITH A POSITIVE SECOND INVARIANT HAS A POSITIVE
TRACE.** If the trace is zero, the diagonal is zero, and the second invariant is minus a sum of
squares. -/
theorem trace_pos_of_posSemidef_of_secondInvariant_pos {G : Matrix (Fin 3) (Fin 3) ℝ}
    (hG : G.PosSemidef) (he : 0 < secondInvariantThree G) : 0 < G 0 0 + G 1 1 + G 2 2 := by
  have d0 : 0 ≤ G 0 0 := hG.diag_nonneg
  have d1 : 0 ≤ G 1 1 := hG.diag_nonneg
  have d2 : 0 ≤ G 2 2 := hG.diag_nonneg
  have hs : ∀ i j, G j i = G i j := fun i j => by
    have h := congrFun (congrFun hG.1 i) j
    simpa [Matrix.conjTranspose_apply] using h
  by_contra hneg
  have h0 : G 0 0 = 0 := by linarith
  have h1 : G 1 1 = 0 := by linarith
  have h2 : G 2 2 = 0 := by linarith
  unfold secondInvariantThree at he
  rw [h0, h1, h2, hs 0 1, hs 0 2, hs 1 2] at he
  nlinarith [sq_nonneg (G 0 1), sq_nonneg (G 0 2), sq_nonneg (G 1 2)]

/-- **THE LOCAL THEOREM FROM THE SPAN, CHART FORM.** Take a `(6,3)` tie whose non-dominating triples
are coplanar. Assume that the gap of each dominating triple has a positive second invariant, and
that the first-order forms of the dominating triples have no common zero other than `0`. Then
there are `c > 0` and `δ > 0` with this property, at the weights of the tie. At each chart point
`H` with `‖H‖ < δ`, some dominating triple has a positive semidefinite chart gap with a
determinant of `c ‖H‖` or more, and off the tie this gap is positive definite. -/
theorem chart_local_domination_of_span (D : WeightedDesign 6 3) (htie : IsTie D)
    (hntc : NonDominatingCoplanar D)
    (hsecond : ∀ C, C.card = 3 → Dominates D C → 0 < secondInvariantThree (subsetSum D C - 1))
    (hspan : ∀ H : Fin 3 → Fin 3 → ℝ,
      (∀ C, C.card = 3 → Dominates D C → typeDGapForm D C H = 0) → H = 0) :
    ∃ c : ℝ, 0 < c ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ H : Fin 3 → Fin 3 → ℝ, ‖H‖ < δ →
      ∃ C : Finset (Fin 6), C.card = 3 ∧ Dominates D C
        ∧ c * ‖H‖ ≤ (typeDChartGap D C H).det ∧ (typeDChartGap D C H).PosSemidef
        ∧ (H ≠ 0 → (typeDChartGap D C H).PosDef) := by
  classical
  set S := dominatingTriples D with hS
  obtain ⟨C₀, hC₀card, hC₀dom⟩ := htie.1
  have hSne : S.Nonempty := ⟨C₀, mem_dominatingTriples.mpr ⟨hC₀card, hC₀dom⟩⟩
  set n := S.card with hn
  have : NeZero n := ⟨(Finset.card_pos.mpr hSne).ne'⟩
  set e : Fin n → Finset (Fin 6) := fun k => (S.equivFin.symm k).1 with he
  have hemem : ∀ k, e k ∈ S := fun k => (S.equivFin.symm k).2
  have hecard : ∀ k, (e k).card = 3 := fun k => (mem_dominatingTriples.mp (hemem k)).1
  have hedom : ∀ k, Dominates D (e k) := fun k => (mem_dominatingTriples.mp (hemem k)).2
  set G : Fin n → Matrix (Fin 3) (Fin 3) ℝ := fun k => subsetSum D (e k) - 1 with hGdef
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
    det_subsetSum_sub_one_eq_zero_of_isTie_of_dominates D htie (hecard k) (hedom k)
  have hLin : ∀ k H i j, |typeDGapLinear D (e k) H i j| ≤ 12 * α * ‖H‖ := by
    intro k H i j
    have h := abs_sum_typeDGapCoeff_smul_le D (e k)
      (fun c => vecMulVec (D.atom c) (typeDLightInc H c) + vecMulVec (typeDLightInc H c) (D.atom c))
      (2 * α * ‖H‖) i j fun c => by
        simp only [Matrix.add_apply, vecMulVec_apply]
        have a1 := abs_designAtom_le_sum D c i; have a2 := abs_designAtom_le_sum D c j
        have b1 := abs_typeDLightInc_le H c i; have b2 := abs_typeDLightInc_le H c j
        calc |D.atom c i * typeDLightInc H c j + typeDLightInc H c i * D.atom c j|
            ≤ |D.atom c i| * |typeDLightInc H c j| + |typeDLightInc H c i| * |D.atom c j| := by
              rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
          _ ≤ α * ‖H‖ + ‖H‖ * α := by
              gcongr
          _ = 2 * α * ‖H‖ := by ring
    unfold typeDGapLinear
    linarith
  have hQuad : ∀ k H i j, |typeDGapQuadratic D (e k) H i j| ≤ 6 * ‖H‖ ^ 2 := by
    intro k H i j
    have h := abs_sum_typeDGapCoeff_smul_le D (e k)
      (fun c => atomMatrix (typeDLightInc H c)) (‖H‖ ^ 2) i j fun c => by
        simp only [atomMatrix, vecMulVec_apply, abs_mul]
        have b1 := abs_typeDLightInc_le H c i; have b2 := abs_typeDLightInc_le H c j
        rw [sq]
        exact mul_le_mul b1 b2 (abs_nonneg _) (norm_nonneg _)
    unfold typeDGapQuadratic
    exact h
  have hsec : ∀ k, 0 < secondInvariantThree (G k) := fun k => hsecond _ (hecard k) (hedom k)
  have htr : ∀ k, 0 < G k 0 0 + G k 1 1 + G k 2 2 := fun k =>
    trace_pos_of_posSemidef_of_secondInvariant_pos (hedom k) (hsec k)
  have hstressAll := sum_shadowDeterminant_mul_typeDGapForm_eq_zero D htie hntc
  have hstress : ∀ H, ∑ k, shadowDeterminant D (e k) * typeDGapForm D (e k) H = 0 := by
    intro H
    have hsplit : ∑ C ∈ uniformTriples, shadowDeterminant D C * typeDGapForm D C H
        = ∑ C ∈ S, shadowDeterminant D C * typeDGapForm D C H := by
      rw [hS, dominatingTriples, Finset.sum_filter]
      refine Finset.sum_congr rfl fun C hC => ?_
      split_ifs with hdom
      · rfl
      · rw [hntc C (mem_uniformTriples.mp hC) hdom, zero_mul]
    have hreindex : ∑ C ∈ S, shadowDeterminant D C * typeDGapForm D C H
        = ∑ k, shadowDeterminant D (e k) * typeDGapForm D (e k) H := by
      rw [← Finset.sum_coe_sort S]
      exact (Fintype.sum_equiv S.equivFin.symm _ _ fun k => rfl).symm
    rw [← hreindex, ← hsplit]
    exact hstressAll H
  have hspan' : ∀ H, (∀ k, typeDGapForm D (e k) H = 0) → H = 0 := by
    intro H hH
    refine hspan H fun C hC hdom => ?_
    obtain ⟨k, hk⟩ : ∃ k, e k = C :=
      ⟨S.equivFin ⟨C, mem_dominatingTriples.mpr ⟨hC, hdom⟩⟩, by simp [he]⟩
    rw [← hk]
    exact hH k
  have hcert := local_domination_of_gapCertificate
    (fun k Z => typeDChartGap D (e k) Z) 0 G
    (fun k H => typeDGapLinear D (e k) H)
    (fun k H => typeDGapQuadratic D (e k) H)
    (fun k => typeDGapForm D (e k))
    (fun k => shadowDeterminant D (e k))
    (12 * α) 6 (∑ k, ∑ i, ∑ j, |G k i j|)
    (Finset.univ.inf' hne fun k => G k 0 0 + G k 1 1 + G k 2 2)
    (Finset.univ.inf' hne fun k => secondInvariantThree (G k)) (by positivity) (by norm_num)
    (fun k H => by rw [zero_add]; exact typeDChartGap_expand D _ H)
    (fun k Z => typeDChartGap_transpose D _ Z)
    (fun k H i j => by have := hLin k H i j; linarith)
    hQuad hΓ hdet (fun k => Finset.inf'_le _ (Finset.mem_univ k))
    ((Finset.lt_inf'_iff hne).mpr fun k _ => htr k)
    (fun k => Finset.inf'_le _ (Finset.mem_univ k))
    ((Finset.lt_inf'_iff hne).mpr fun k _ => hsec k)
    (fun k H => rfl)
    (fun k => shadowDeterminant_pos_of_dominates D (hecard k) (hedom k))
    hstress hspan'
  obtain ⟨c, hc, δ, hδ, hloc⟩ := hcert
  refine ⟨c, hc, δ, hδ, fun H hH => ?_⟩
  obtain ⟨k, hgrow, hpsd, hpd⟩ := hloc H hH
  simp only [zero_add] at hgrow hpsd hpd
  exact ⟨e k, hecard k, hedom k, hgrow, hpsd, hpd⟩

/-- **THE LOCAL THEOREM FROM THE SPAN, DESIGN FORM.** Under the hypotheses of
`Gtz.chart_local_domination_of_span`, and with an invertible frame `a₀, a₁, a₄`, each design with
the weights of the tie, an invertible frame and a chart point of norm less than `δ` has a
dominating triple of the tie among its dominating triples. Off the tie this triple dominates
strictly. -/
theorem local_domination_of_span (D : WeightedDesign 6 3) (htie : IsTie D)
    (hntc : NonDominatingCoplanar D)
    (hsecond : ∀ C, C.card = 3 → Dominates D C → 0 < secondInvariantThree (subsetSum D C - 1))
    (hspan : ∀ H : Fin 3 → Fin 3 → ℝ,
      (∀ C, C.card = 3 → Dominates D C → typeDGapForm D C H = 0) → H = 0)
    (hframe : (typeDFrame D).det ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ D' : WeightedDesign 6 3, D'.weight = D.weight →
      (typeDFrame D').det ≠ 0 → ‖typeDChartOfDesign D D'‖ < δ →
        ∃ C : Finset (Fin 6), C.card = 3 ∧ Dominates D C ∧ Dominates D' C
          ∧ (typeDChartOfDesign D D' ≠ 0 → (subsetSum D' C - 1).PosDef) := by
  obtain ⟨_c, _hc, δ, hδ, hlocal⟩ := chart_local_domination_of_span D htie hntc hsecond hspan
  refine ⟨δ, hδ, fun D' hw hD' hH => ?_⟩
  obtain ⟨C, hcard, hdom, _hgrow, hpsd, hpd⟩ := hlocal _ hH
  have hunit : IsUnit (typeDChartMap D D')ᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, typeDChartMap, Matrix.det_mul,
      Matrix.det_transpose, Matrix.det_nonsing_inv, Matrix.det_transpose]
    rw [Ring.inverse_eq_inv]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero hframe (inv_ne_zero hD'))
  rw [typeDChartGap_chartOfDesign D D' hD' hw] at hpsd hpd
  have hpsdIff := Matrix.IsUnit.posSemidef_star_left_conjugate_iff
    (x := subsetSum D' C - 1) hunit
  have hpdIff := Matrix.IsUnit.posDef_star_left_conjugate_iff
    (x := subsetSum D' C - 1) hunit
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_transpose] at hpsdIff hpdIff
  exact ⟨C, hcard, hdom, hpsdIff.mp hpsd, fun hne => hpdIff.mp (hpd hne)⟩

/-! ### 1c. Three lemmas of linear algebra in dimension three -/

/-- Two null vectors of `G` with a nonzero `2 × 2` minor give a nonzero null vector of `G` that is
orthogonal to `a`. -/
private theorem exists_null_orthogonal_of_pair {G : Matrix (Fin 3) (Fin 3) ℝ} {u v : Fin 3 → ℝ}
    (a : Fin 3 → ℝ) (hu : G *ᵥ u = 0) (hv : G *ᵥ v = 0) {i j : Fin 3}
    (hminor : u i * v j - u j * v i ≠ 0) :
    ∃ n : Fin 3 → ℝ, n ≠ 0 ∧ G *ᵥ n = 0 ∧ a ⬝ᵥ n = 0 := by
  by_cases hboth : a ⬝ᵥ u = 0 ∧ a ⬝ᵥ v = 0
  · refine ⟨u, fun h => hminor ?_, hu, hboth.1⟩
    rw [h]
    simp
  · refine ⟨(a ⬝ᵥ v) • u - (a ⬝ᵥ u) • v, fun h => hboth ?_, ?_, ?_⟩
    · have hi := congrFun h i
      have hj := congrFun h j
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi hj
      have hu' : (a ⬝ᵥ u) * (u i * v j - u j * v i) = 0 := by
        linear_combination u j * hi - u i * hj
      have hv' : (a ⬝ᵥ v) * (u i * v j - u j * v i) = 0 := by
        linear_combination v j * hi - v i * hj
      exact ⟨(mul_eq_zero.mp hu').resolve_right hminor, (mul_eq_zero.mp hv').resolve_right hminor⟩
    · rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hu, hv]
      simp
    · rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      ring

/-- **A POSITIVE SEMIDEFINITE `3 × 3` MATRIX WITH NO POSITIVE SECOND INVARIANT HAS A NULL VECTOR
ORTHOGONAL TO EACH VECTOR.** The principal `2 × 2` minors are not negative, and their sum is not
positive. So each minor is zero. Two explicit null vectors with a nonzero minor then give a null
vector that is orthogonal to `a`. -/
theorem exists_null_orthogonal_of_secondInvariant_nonpos {G : Matrix (Fin 3) (Fin 3) ℝ}
    (hG : G.PosSemidef) (he : secondInvariantThree G ≤ 0) (a : Fin 3 → ℝ) :
    ∃ n : Fin 3 → ℝ, n ≠ 0 ∧ G *ᵥ n = 0 ∧ a ⬝ᵥ n = 0 := by
  have hs : ∀ i j, G j i = G i j := fun i j => by
    have h := congrFun (congrFun hG.1 i) j
    simpa [Matrix.conjTranspose_apply] using h
  have hm : ∀ i j : Fin 3, 0 ≤ G i i * G j j - G i j * G j i := fun i j => by
    have h := (hG.submatrix ![i, j]).det_nonneg
    rw [Matrix.det_fin_two] at h
    simpa [Matrix.submatrix_apply] using h
  have h10 := hs 0 1
  have h20 := hs 0 2
  have h21 := hs 1 2
  have m01 := hm 0 1
  have m02 := hm 0 2
  have m12 := hm 1 2
  rw [h10] at m01
  rw [h20] at m02
  rw [h21] at m12
  unfold secondInvariantThree at he
  rw [h10, h20, h21] at he
  have z01 : G 0 0 * G 1 1 - G 0 1 * G 0 1 = 0 := by linarith
  have z02 : G 0 0 * G 2 2 - G 0 2 * G 0 2 = 0 := by linarith
  have z12 : G 1 1 * G 2 2 - G 1 2 * G 1 2 = 0 := by linarith
  have hker : ∀ x : Fin 3 → ℝ, x ⬝ᵥ (G *ᵥ x) = 0 → G *ᵥ x = 0 := fun x hx =>
    (hG.dotProduct_mulVec_zero_iff x).mp (by rw [star_trivial]; exact hx)
  have hquad : ∀ p q r : ℝ, ![p, q, r] ⬝ᵥ (G *ᵥ ![p, q, r]) = G 0 0 * p * p + G 1 1 * q * q
      + G 2 2 * r * r + 2 * G 0 1 * p * q + 2 * G 0 2 * p * r + 2 * G 1 2 * q * r :=
    fun p q r => by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      rw [h10, h20, h21]
      ring
  by_cases h00 : G 0 0 = 0
  · have g01 : G 0 1 = 0 := mul_self_eq_zero.mp (by rw [h00] at z01; linarith)
    have g02 : G 0 2 = 0 := mul_self_eq_zero.mp (by rw [h00] at z02; linarith)
    have hu : G *ᵥ ![1, 0, 0] = 0 := hker _ (by rw [hquad, h00, g01, g02]; ring)
    by_cases h11 : G 1 1 = 0
    · have hv : G *ᵥ ![0, 1, 0] = 0 := hker _ (by rw [hquad, h11, g01]; ring)
      exact exists_null_orthogonal_of_pair a hu hv (i := 0) (j := 1) (by simp)
    · have hv : G *ᵥ ![0, G 1 2, -G 1 1] = 0 := hker _ (by
        rw [hquad]
        linear_combination G 1 1 * z12)
      exact exists_null_orthogonal_of_pair a hu hv (i := 0) (j := 2) (by simpa using h11)
  · have hu : G *ᵥ ![G 0 1, -G 0 0, 0] = 0 := hker _ (by
      rw [hquad]
      linear_combination G 0 0 * z01)
    have hv : G *ᵥ ![G 0 2, 0, -G 0 0] = 0 := hker _ (by
      rw [hquad]
      linear_combination G 0 0 * z02)
    exact exists_null_orthogonal_of_pair a hu hv (i := 1) (j := 2) (by simpa using h00)

/-- **THE MATRIX DETERMINANT LEMMA WITH THE ADJUGATE.** For each `3 × 3` matrix `M` and each
vector `u`, the matrix `M + u uᵀ` sends `adj(M) u` to `det(M + u uᵀ) u`. -/
theorem add_atomMatrix_mulVec_adjugate_mulVec (M : Matrix (Fin 3) (Fin 3) ℝ) (u : Fin 3 → ℝ) :
    (M + atomMatrix u) *ᵥ (adjugate M *ᵥ u) = (M + atomMatrix u).det • u := by
  ext i
  fin_cases i <;>
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.adjugate_fin_three,
    Matrix.det_fin_three, atomMatrix, vecMulVec_apply, Matrix.add_apply] <;> ring

/-- **THE ADJUGATE NULL VECTOR OF A DOMINATING TRIPLE.** At a `(6,3)` tie, let the triple
`{y, z, w}` dominate. Then `adj(a_y a_yᵀ + a_z a_zᵀ - 1) a_w` is a null vector of its gap. -/
theorem adjugate_null_of_dominates (D : WeightedDesign 6 3) (htie : IsTie D) {y z w : Fin 6}
    (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w) (hdom : Dominates D {y, z, w}) :
    (subsetSum D {y, z, w} - 1)
      *ᵥ (adjugate (atomMatrix (D.atom y) + atomMatrix (D.atom z) - 1) *ᵥ D.atom w) = 0 := by
  have hcard : ({y, z, w} : Finset (Fin 6)).card = 3 :=
    Finset.card_eq_three.mpr ⟨y, z, w, hyz, hyw, hzw, rfl⟩
  have hdet := det_subsetSum_sub_one_eq_zero_of_isTie_of_dominates D htie hcard hdom
  have hsum : subsetSum D {y, z, w} - 1
      = (atomMatrix (D.atom y) + atomMatrix (D.atom z) - 1) + atomMatrix (D.atom w) := by
    rw [subsetSum_triple_of_ne D hyz hyw hzw]
    abel
  rw [hsum] at hdet ⊢
  rw [add_atomMatrix_mulVec_adjugate_mulVec, hdet, zero_smul]

/-- The rank-one matrix `u uᵀ` sends `v` to `(u ⬝ v) u`. -/
private theorem atomMatrix_mulVec_smul (u v : Fin 3 → ℝ) :
    atomMatrix u *ᵥ v = (u ⬝ᵥ v) • u := by
  funext i
  simp only [atomMatrix, Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.smul_apply,
    smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **THE DECOMPOSITION ON TWO VECTORS AND THEIR CROSS PRODUCT.** For all `a`, `b`, `k`,
`|a × b|² k = ((a × b) ⬝ k)(a × b) + (|b|² (a ⬝ k) - (a ⬝ b)(b ⬝ k)) a
+ (|a|² (b ⬝ k) - (a ⬝ b)(a ⬝ k)) b`. -/
theorem cross_decomposition (a b k : Fin 3 → ℝ) :
    ((a ⨯₃ b) ⬝ᵥ (a ⨯₃ b)) • k = ((a ⨯₃ b) ⬝ᵥ k) • (a ⨯₃ b)
      + ((b ⬝ᵥ b) * (a ⬝ᵥ k) - (a ⬝ᵥ b) * (b ⬝ᵥ k)) • a
      + ((a ⬝ᵥ a) * (b ⬝ᵥ k) - (a ⬝ᵥ b) * (a ⬝ᵥ k)) • b := by
  ext i
  fin_cases i <;> simp [cross_apply, dotProduct, Fin.sum_univ_three, vecHead, vecTail] <;> ring

/-- The pairing of `a × c` with `(a × b) × (c × d)` is `-[a b c][a c d]`. -/
theorem cross_dotProduct_cross_cross (a b c d : Fin 3 → ℝ) :
    (a ⨯₃ c) ⬝ᵥ ((a ⨯₃ b) ⨯₃ (c ⨯₃ d)) = -(tripleBracket a b c * tripleBracket a c d) := by
  simp [cross_apply, dotProduct, Fin.sum_univ_three, tripleBracket_eq]
  ring

/-- The adjugate of a symmetric matrix moves across a dot product. -/
theorem adjugate_mulVec_dotProduct_of_symm {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : Mᵀ = M)
    (a h : Fin 3 → ℝ) : (adjugate M *ᵥ a) ⬝ᵥ h = a ⬝ᵥ (adjugate M *ᵥ h) := by
  have hadj : (adjugate M)ᵀ = adjugate M := by rw [Matrix.adjugate_transpose, hM]
  calc (adjugate M *ᵥ a) ⬝ᵥ h = h ⬝ᵥ (adjugate M *ᵥ a) := dotProduct_comm _ _
    _ = (h ᵥ* adjugate M) ⬝ᵥ a := Matrix.dotProduct_mulVec _ _ _
    _ = ((adjugate M)ᵀ *ᵥ h) ⬝ᵥ a := by rw [Matrix.mulVec_transpose]
    _ = a ⬝ᵥ (adjugate M *ᵥ h) := by rw [hadj, dotProduct_comm]

/-- The matrix `a aᵀ + b bᵀ - 1` is symmetric. -/
theorem atomPairGap_transpose (a b : Fin 3 → ℝ) :
    (atomMatrix a + atomMatrix b - 1)ᵀ = atomMatrix a + atomMatrix b - 1 := by
  rw [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_one, atomMatrix, atomMatrix,
    Matrix.transpose_vecMulVec, Matrix.transpose_vecMulVec]

/-- **THE PAIR EQUATION.** Let `M = a aᵀ + b bᵀ - 1`, and let `k = adj(M) h` be orthogonal to
`c` and `d`. Let `ν = c × d` be orthogonal to `a`. Then
`|ν|² det(M) h = (ν ⬝ k) ((b ⬝ ν) b - ν)`. The vector `k` is a multiple of `ν`, `M k = det(M) h`,
and `M ν = (b ⬝ ν) b - ν`. -/
theorem pair_normal_equation (a b c d h : Fin 3 → ℝ)
    (hc : c ⬝ᵥ (adjugate (atomMatrix a + atomMatrix b - 1) *ᵥ h) = 0)
    (hd : d ⬝ᵥ (adjugate (atomMatrix a + atomMatrix b - 1) *ᵥ h) = 0)
    (ha : a ⬝ᵥ (c ⨯₃ d) = 0) :
    (((c ⨯₃ d) ⬝ᵥ (c ⨯₃ d)) * (atomMatrix a + atomMatrix b - 1).det) • h
      = ((c ⨯₃ d) ⬝ᵥ (adjugate (atomMatrix a + atomMatrix b - 1) *ᵥ h))
        • ((b ⬝ᵥ (c ⨯₃ d)) • b - c ⨯₃ d) := by
  have hdec := cross_decomposition c d (adjugate (atomMatrix a + atomMatrix b - 1) *ᵥ h)
  rw [hc, hd] at hdec
  simp only [mul_zero, sub_zero, zero_smul, add_zero] at hdec
  have hMk : (atomMatrix a + atomMatrix b - 1) *ᵥ (adjugate (atomMatrix a + atomMatrix b - 1) *ᵥ h)
      = (atomMatrix a + atomMatrix b - 1).det • h := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hMν : (atomMatrix a + atomMatrix b - 1) *ᵥ (c ⨯₃ d) = (b ⬝ᵥ (c ⨯₃ d)) • b - c ⨯₃ d := by
    rw [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, atomMatrix_mulVec_smul,
      atomMatrix_mulVec_smul, ha, zero_smul, zero_add]
  rw [mul_smul, ← hMk, ← Matrix.mulVec_smul, hdec, Matrix.mulVec_smul, hMν]

/-- The dot product of both sides of a pair equation with a vector `w`. -/
private theorem dotProduct_of_pair_equation {c s b : ℝ} {h a ν : Fin 3 → ℝ}
    (E : c • h = s • (b • a - ν)) (w : Fin 3 → ℝ) :
    c * (h ⬝ᵥ w) = s * (b * (a ⬝ᵥ w) - ν ⬝ᵥ w) := by
  have h' := congrArg (fun v => v ⬝ᵥ w) E
  simp only [smul_dotProduct, sub_dotProduct, smul_eq_mul] at h'
  exact h'

/-- **TWO PAIR EQUATIONS WITH ONE NORMAL.** Let `P₁ h = s₁ (b₁ a₁ - ν)` and
`P₂ h = s₂ (b₂ a₂ - ν)` with `P₁ ≠ 0`, `P₂ ≠ 0` and `b₁ ≠ 0`. Let `ν'` be orthogonal to `a₁` and
to `a₂`, and let `μ` be orthogonal to `a₂` but not to `a₁`. Then `h ⬝ ν' = 0`. -/
theorem dotProduct_eq_zero_of_two_pair_equations {P₁ P₂ s₁ s₂ b₁ b₂ : ℝ}
    {h a₁ a₂ ν ν' μ : Fin 3 → ℝ} (hP₁ : P₁ ≠ 0) (hP₂ : P₂ ≠ 0) (hb₁ : b₁ ≠ 0)
    (E₁ : P₁ • h = s₁ • (b₁ • a₁ - ν)) (E₂ : P₂ • h = s₂ • (b₂ • a₂ - ν))
    (h1ν' : a₁ ⬝ᵥ ν' = 0) (h2ν' : a₂ ⬝ᵥ ν' = 0) (h2μ : a₂ ⬝ᵥ μ = 0) (h1μ : a₁ ⬝ᵥ μ ≠ 0) :
    h ⬝ᵥ ν' = 0 := by
  by_contra hne
  have A₁ := dotProduct_of_pair_equation E₁ ν'
  have A₂ := dotProduct_of_pair_equation E₂ ν'
  have B₁ := dotProduct_of_pair_equation E₁ μ
  have B₂ := dotProduct_of_pair_equation E₂ μ
  rw [h1ν'] at A₁
  rw [h2ν'] at A₂
  rw [h2μ] at B₂
  have hrel : s₂ * P₁ - s₁ * P₂ = 0 := by
    have h' : (s₂ * P₁ - s₁ * P₂) * (h ⬝ᵥ ν') = 0 := by linear_combination s₂ * A₁ - s₁ * A₂
    exact (mul_eq_zero.mp h').resolve_right hne
  have hs : s₁ * s₂ * (b₁ * (a₁ ⬝ᵥ μ)) = 0 := by
    linear_combination -(s₂ * B₁ - s₁ * B₂) + (h ⬝ᵥ μ) * hrel
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hs).resolve_right (mul_ne_zero hb₁ h1μ)) with h0 | h0
  · apply hne
    have h' : P₁ * (h ⬝ᵥ ν') = 0 := by rw [A₁, h0]; ring
    exact (mul_eq_zero.mp h').resolve_left hP₁
  · apply hne
    have h' : P₂ * (h ⬝ᵥ ν') = 0 := by rw [A₂, h0]; ring
    exact (mul_eq_zero.mp h').resolve_left hP₂

/-- **A VECTOR ORTHOGONAL TO TWO NORMALS AND TO A THIRD VECTOR IS ZERO.** Let `a` be orthogonal to
`ν` and `ν'`, with `ν × ν' ≠ 0`, and let `a ⬝ n ≠ 0`. If `h` is orthogonal to `ν`, `ν'` and `n`,
then `h = 0`. The vectors `a` and `h` are multiples of `ν × ν'`. -/
theorem eq_zero_of_orthogonal_two_normals {h a ν ν' n : Fin 3 → ℝ} (hν : ν ⬝ᵥ h = 0)
    (hν' : ν' ⬝ᵥ h = 0) (hn : n ⬝ᵥ h = 0) (haν : ν ⬝ᵥ a = 0) (haν' : ν' ⬝ᵥ a = 0)
    (han : a ⬝ᵥ n ≠ 0) (hw : ν ⨯₃ ν' ≠ 0) : h = 0 := by
  have hww : (ν ⨯₃ ν') ⬝ᵥ (ν ⨯₃ ν') ≠ 0 := fun h0 => hw (dotProduct_self_eq_zero.mp h0)
  have ha := cross_decomposition ν ν' a
  rw [haν, haν'] at ha
  simp only [mul_zero, sub_zero, zero_smul, add_zero] at ha
  have hh := cross_decomposition ν ν' h
  rw [hν, hν'] at hh
  simp only [mul_zero, sub_zero, zero_smul, add_zero] at hh
  have hwa := congrArg (fun v => v ⬝ᵥ n) ha
  have hwh := congrArg (fun v => v ⬝ᵥ n) hh
  simp only [smul_dotProduct, smul_eq_mul] at hwa hwh
  have hwn : (ν ⨯₃ ν') ⬝ᵥ n ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hwa
    exact han ((mul_eq_zero.mp hwa).resolve_left hww)
  have hhn : h ⬝ᵥ n = 0 := by
    rw [dotProduct_comm]
    exact hn
  rw [hhn, mul_zero] at hwh
  have hwh0 : (ν ⨯₃ ν') ⬝ᵥ h = 0 := (mul_eq_zero.mp hwh.symm).resolve_right hwn
  rw [hwh0, zero_smul] at hh
  exact (smul_eq_zero.mp hh).resolve_left hww

/-! ## 2. The merge of an equal pair -/

/-- **THE MERGE OF THE EQUAL PAIR `a₅ = a₀`.** Its atoms are `a₀, …, a₄`, and the weight of `a₀`
is `t₀ + t₅`. -/
noncomputable def equalPairMergedDesign (D : WeightedDesign 6 3) (hpair : D.atom 5 = D.atom 0) :
    WeightedDesign 5 3 where
  atom := fun i => D.atom (Fin.castSucc i)
  weight := ![D.weight 0 + D.weight 5, D.weight 1, D.weight 2, D.weight 3, D.weight 4]
  weight_pos := by
    intro c
    fin_cases c <;> simp <;> linarith [D.weight_pos 0, D.weight_pos 1, D.weight_pos 2,
      D.weight_pos 3, D.weight_pos 4, D.weight_pos 5]
  weight_sum_one := by
    have h := D.weight_sum_one
    rw [Fin.sum_univ_six] at h
    rw [Fin.sum_univ_five]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
    linarith
  isParseval := by
    have h := D.isParseval
    rw [Fin.sum_univ_six, hpair] at h
    rw [Fin.sum_univ_five]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, add_smul]
    rw [← h]
    simp only [Fin.castSucc_zero, Fin.isValue]
    have e1 : (Fin.castSucc (1 : Fin 5) : Fin 6) = 1 := rfl
    have e2 : (Fin.castSucc (2 : Fin 5) : Fin 6) = 2 := rfl
    have e3 : (Fin.castSucc (3 : Fin 5) : Fin 6) = 3 := rfl
    have e4 : (Fin.castSucc (4 : Fin 5) : Fin 6) = 4 := rfl
    rw [e1, e2, e3, e4]
    abel

/-- The atoms of the merge. -/
theorem equalPairMergedDesign_atom (D : WeightedDesign 6 3) (hpair : D.atom 5 = D.atom 0)
    (i : Fin 5) : (equalPairMergedDesign D hpair).atom i = D.atom (Fin.castSucc i) := rfl

/-- A subset sum of the merge is the subset sum of its image in the design. -/
theorem subsetSum_equalPairMergedDesign (D : WeightedDesign 6 3) (hpair : D.atom 5 = D.atom 0)
    (C : Finset (Fin 5)) :
    subsetSum (equalPairMergedDesign D hpair) C = subsetSum D (C.image Fin.castSucc) := by
  rw [subsetSum, subsetSum, Finset.sum_image (fun x _ y _ h => Fin.castSucc_injective 5 h)]
  rfl

/-- **THE MERGE OF A TIE IS A TIE.** The `(5,3)` cell gives a dominator. A strict dominator of the
merge is a strict dominator of the design, and a tie has none. -/
theorem isTie_equalPairMergedDesign (D : WeightedDesign 6 3) (hpair : D.atom 5 = D.atom 0)
    (htie : IsTie D) : IsTie (equalPairMergedDesign D hpair) := by
  refine ⟨gtzWeighted_of_le_five 5 3 (by norm_num) (by norm_num) _, ?_⟩
  intro C hcard hposDef
  rw [subsetSum_equalPairMergedDesign] at hposDef
  refine htie.2 (C.image Fin.castSucc) ?_ hposDef
  rw [Finset.card_image_of_injective _ (Fin.castSucc_injective 5), hcard]

/-! ## 3. The non-dominating triples of an equal-pair tie are coplanar -/

/-- A bracket with two equal first vectors is zero. -/
private theorem equalPair_bracket_left (u w : Fin 3 → ℝ) : tripleBracket u u w = 0 := by
  rw [tripleBracket_eq]; ring

/-- A bracket with equal first and last vectors is zero. -/
private theorem equalPair_bracket_outer (u w : Fin 3 → ℝ) : tripleBracket u w u = 0 := by
  rw [tripleBracket_eq]; ring

/-- A bracket with two equal last vectors is zero. -/
private theorem equalPair_bracket_right (u w : Fin 3 → ℝ) : tripleBracket w u u = 0 := by
  rw [tripleBracket_eq]; ring

/-- The label map onto the merge: `a₅` goes to the merged atom `0`, and the other labels stay. -/
private def equalPairLabel (c : Fin 6) : Fin 5 :=
  if h : c = 5 then 0 else c.castPred h

/-- The merged atom of a label is its atom. -/
private theorem equalPairMergedDesign_atom_label (D : WeightedDesign 6 3)
    (hpair : D.atom 5 = D.atom 0) (c : Fin 6) :
    (equalPairMergedDesign D hpair).atom (equalPairLabel c) = D.atom c := by
  rw [equalPairMergedDesign_atom]
  unfold equalPairLabel
  split_ifs with h
  · rw [h, hpair]
    rfl
  · rw [Fin.castSucc_castPred]

/-- Two distinct labels with the same merged label are the pair `{0, 5}`. -/
private theorem equalPairLabel_eq_imp {a b : Fin 6} (hab : a ≠ b)
    (h : equalPairLabel a = equalPairLabel b) : (a = 0 ∧ b = 5) ∨ (a = 5 ∧ b = 0) := by
  revert a b
  decide

/-- **A TRIPLE WITH A NONZERO BRACKET DOMINATES AT AN EQUAL-PAIR TIE.** Let `a₅ = a₀` at a `(6,3)`
tie whose merge is primitive. A triple with a nonzero bracket holds at most one atom of the pair.
Its merged triple has the same atom sum and the same bracket, and the support law of the `(5,3)`
cell makes it dominate. -/
theorem dominates_of_equalPair (D : WeightedDesign 6 3) (htie : IsTie D)
    (hpair : D.atom 5 = D.atom 0) (hprim : IsPrimitiveDesign (equalPairMergedDesign D hpair))
    {x y z : Fin 6} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hbr : tripleBracket (D.atom x) (D.atom y) (D.atom z) ≠ 0) : Dominates D {x, y, z} := by
  set E := equalPairMergedDesign D hpair with hE
  have hatom := equalPairMergedDesign_atom_label D hpair
  have hne : ∀ {a b : Fin 6}, a ≠ b → equalPairLabel a = equalPairLabel b →
      D.atom a = D.atom b := by
    intro a b hab h
    rcases equalPairLabel_eq_imp hab h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [ha, hb, hpair]
    · rw [ha, hb, hpair]
  have hxy' : equalPairLabel x ≠ equalPairLabel y := fun h => by
    have := hne hxy h
    exact hbr (by rw [this]; exact equalPair_bracket_left _ _)
  have hxz' : equalPairLabel x ≠ equalPairLabel z := fun h => by
    have := hne hxz h
    exact hbr (by rw [this]; exact equalPair_bracket_outer _ _)
  have hyz' : equalPairLabel y ≠ equalPairLabel z := fun h => by
    have := hne hyz h
    exact hbr (by rw [this]; exact equalPair_bracket_right _ _)
  have hbrE : tripleBracket (E.atom (equalPairLabel x)) (E.atom (equalPairLabel y))
      (E.atom (equalPairLabel z)) ≠ 0 := by
    rw [hatom, hatom, hatom]
    exact hbr
  have hdomE := supportLawFiveThree_holds E (isTie_equalPairMergedDesign D hpair htie) hprim
    _ _ _ hxy' hxz' hyz' hbrE
  have hsum : subsetSum D {x, y, z}
      = subsetSum E {equalPairLabel x, equalPairLabel y, equalPairLabel z} := by
    rw [subsetSum_triple_of_ne D hxy hxz hyz, subsetSum_triple_of_ne E hxy' hxz' hyz', hatom,
      hatom, hatom]
  unfold Dominates at hdomE ⊢
  rw [hsum]
  exact hdomE

/-- **THE NON-DOMINATING TRIPLES OF AN EQUAL-PAIR TIE ARE COPLANAR.** Let `a₅ = a₀` at a `(6,3)`
tie whose merge is primitive. By `Gtz.dominates_of_equalPair`, a triple that does not dominate
has a zero bracket, and so a zero shadow determinant. -/
theorem nonDominatingCoplanar_of_equalPair (D : WeightedDesign 6 3) (htie : IsTie D)
    (hpair : D.atom 5 = D.atom 0) (hprim : IsPrimitiveDesign (equalPairMergedDesign D hpair)) :
    NonDominatingCoplanar D := by
  intro C hC hnot
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hC
  rw [shadowDeterminant_triple_eq_weight_mul_bracket_sq D hxy hxz hyz]
  by_cases hbr : tripleBracket (D.atom x) (D.atom y) (D.atom z) = 0
  · rw [hbr]; ring
  · exact absurd (dominates_of_equalPair D htie hpair hprim hxy hxz hyz hbr) hnot

/-! ## 4. The pair anchor at an equal-pair tie -/

/-- **NO PAIR ANCHOR AT AN EQUAL-PAIR TIE.** Let `a₅ = a₀` at a `(6,3)` tie, and let `y ≠ z` be
labels that are not the pair `{0, 5}`. Then no nonzero vector `n` has
`(a_y a_yᵀ + a_z a_zᵀ) n = n`. The merge is a `(5,3)` tie, and the tree theorem
`Gtz.no_pairAnchor_of_isTie_fiveThree_unconditional` excludes a unit anchor there. -/
theorem equalPair_no_pairAnchor (D : WeightedDesign 6 3) (htie : IsTie D)
    (hpair : D.atom 5 = D.atom 0) {y z : Fin 6} (hyz : y ≠ z)
    (hnot : ¬((y = 0 ∧ z = 5) ∨ (y = 5 ∧ z = 0))) {n : Fin 3 → ℝ} (hn : n ≠ 0) :
    (atomMatrix (D.atom y) + atomMatrix (D.atom z)) *ᵥ n ≠ n := by
  intro h
  have hlab : equalPairLabel y ≠ equalPairLabel z := fun he =>
    hnot (equalPairLabel_eq_imp hyz he)
  have hnn : 0 < n ⬝ᵥ n := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (n i))
    (fun h0 => hn (dotProduct_self_eq_zero.mp h0.symm))
  set s := Real.sqrt (n ⬝ᵥ n) with hsdef
  have hs0 : s ≠ 0 := (Real.sqrt_pos.mpr hnn).ne'
  have hs2 : s ^ 2 = n ⬝ᵥ n := Real.sq_sqrt hnn.le
  have hunit : (s⁻¹ • n) ⬝ᵥ (s⁻¹ • n) = 1 := by
    rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← hs2]
    field_simp
  apply no_pairAnchor_of_isTie_fiveThree_unconditional (equalPairMergedDesign D hpair)
    (isTie_equalPairMergedDesign D hpair htie) hlab hunit
  rw [equalPairMergedDesign_atom_label, equalPairMergedDesign_atom_label, Matrix.mulVec_smul, h]

/-- **EACH ATOM OF A TIGHT TRIPLE PAIRS WITH ITS NULL VECTOR.** At an equal-pair tie, let `n ≠ 0`
be a null vector of the gap of `{x, y, z}`, where `{y, z}` is not the pair `{0, 5}`. Then
`a_x ⬝ n ≠ 0`. Otherwise `n` is an anchor of the pair `{y, z}`. -/
theorem equalPair_atom_dotProduct_ne_zero (D : WeightedDesign 6 3) (htie : IsTie D)
    (hpair : D.atom 5 = D.atom 0) {x y z : Fin 6} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hnot : ¬((y = 0 ∧ z = 5) ∨ (y = 5 ∧ z = 0))) {n : Fin 3 → ℝ} (hn : n ≠ 0)
    (hnull : (subsetSum D {x, y, z} - 1) *ᵥ n = 0) : D.atom x ⬝ᵥ n ≠ 0 := by
  intro hx
  apply equalPair_no_pairAnchor D htie hpair hyz hnot hn
  rw [subsetSum_triple_of_ne D hxy hxz hyz] at hnull
  have hax : atomMatrix (D.atom x) *ᵥ n = 0 := by
    rw [atomMatrix, Matrix.vecMulVec_mulVec, hx]
    simp
  rw [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.add_mulVec, hax, zero_add,
    Matrix.one_mulVec] at hnull
  rw [Matrix.add_mulVec]
  exact sub_eq_zero.mp hnull

/-- **THE COPIED ATOM PAIRS WITH EACH NULL VECTOR THROUGH IT.** At an equal-pair tie, let `C` hold
`0` but not `5`, and let `n ≠ 0` be a null vector of the gap of `C`. Then `a₀ ⬝ n ≠ 0`. -/
theorem equalPair_atom0_dotProduct_ne_zero (D : WeightedDesign 6 3) (htie : IsTie D)
    (hpair : D.atom 5 = D.atom 0) {C : Finset (Fin 6)} (hC : C.card = 3) (h0 : 0 ∈ C)
    (h5 : 5 ∉ C) {n : Fin 3 → ℝ} (hn : n ≠ 0) (hnull : (subsetSum D C - 1) *ᵥ n = 0) :
    D.atom 0 ⬝ᵥ n ≠ 0 := by
  have herase : (C.erase 0).card = 2 := by rw [Finset.card_erase_of_mem h0, hC]
  obtain ⟨y, z, hyz, hyzC⟩ := Finset.card_eq_two.mp herase
  have hy : y ∈ C.erase 0 := by
    rw [hyzC]
    exact Finset.mem_insert_self _ _
  have hz : z ∈ C.erase 0 := by
    rw [hyzC]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hy0 : y ≠ 0 := Finset.ne_of_mem_erase hy
  have hz0 : z ≠ 0 := Finset.ne_of_mem_erase hz
  have hy5 : y ≠ 5 := fun h => h5 (h ▸ Finset.mem_of_mem_erase hy)
  have hCeq : C = {0, y, z} := by rw [← hyzC, Finset.insert_erase h0]
  rw [hCeq] at hnull
  refine equalPair_atom_dotProduct_ne_zero D htie hpair (Ne.symm hy0) (Ne.symm hz0) hyz ?_ hn
    hnull
  rintro (⟨h1, -⟩ | ⟨h1, -⟩)
  · exact hy0 h1
  · exact hy5 h1

/-- **THE GAPS OF AN EQUAL-PAIR TIE HAVE RANK TWO.** At a `(6,3)` tie with `a₅ = a₀`, the gap of
each dominating triple has a positive second invariant. A second invariant of zero gives a null
vector orthogonal to one atom of the triple, and this vector is an anchor of the two other atoms.
The atom is chosen so that the two other atoms are not the pair `{0, 5}`. -/
theorem secondInvariant_pos_of_equalPair (D : WeightedDesign 6 3) (htie : IsTie D)
    (hpair : D.atom 5 = D.atom 0) {C : Finset (Fin 6)} (hC : C.card = 3)
    (hdom : Dominates D C) : 0 < secondInvariantThree (subsetSum D C - 1) := by
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hC
  by_contra hle
  rw [not_lt] at hle
  have hG : (subsetSum D {x, y, z} - 1).PosSemidef := hdom
  by_cases hbad : (y = 0 ∧ z = 5) ∨ (y = 5 ∧ z = 0)
  · have hnot : ¬((x = 0 ∧ z = 5) ∨ (x = 5 ∧ z = 0)) := by
      rcases hbad with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rintro (⟨h1, -⟩ | ⟨h1, -⟩)
        · exact hxy h1
        · exact hxz h1
      · rintro (⟨h1, -⟩ | ⟨h1, -⟩)
        · exact hxz h1
        · exact hxy h1
    obtain ⟨n, hn, hnull, horth⟩ :=
      exists_null_orthogonal_of_secondInvariant_nonpos hG hle (D.atom y)
    have hperm : ({x, y, z} : Finset (Fin 6)) = {y, x, z} := Finset.insert_comm x y {z}
    rw [hperm] at hnull
    exact equalPair_atom_dotProduct_ne_zero D htie hpair (Ne.symm hxy) hyz hxz hnot hn hnull
      horth
  · obtain ⟨n, hn, hnull, horth⟩ :=
      exists_null_orthogonal_of_secondInvariant_nonpos hG hle (D.atom x)
    exact equalPair_atom_dotProduct_ne_zero D htie hpair hxy hxz hyz hbad hn hnull horth

/-- **THE GAP OF A PAIR IS INVERTIBLE AT AN EQUAL-PAIR TIE.** For labels `y ≠ z` that are not the
pair `{0, 5}`, the matrix `a_y a_yᵀ + a_z a_zᵀ - 1` has a nonzero determinant. A null vector of
this matrix is an anchor of the pair. -/
theorem det_pairGap_ne_zero_of_equalPair (D : WeightedDesign 6 3) (htie : IsTie D)
    (hpair : D.atom 5 = D.atom 0) {y z : Fin 6} (hyz : y ≠ z)
    (hnot : ¬((y = 0 ∧ z = 5) ∨ (y = 5 ∧ z = 0))) :
    (atomMatrix (D.atom y) + atomMatrix (D.atom z) - 1).det ≠ 0 := by
  intro h0
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  apply equalPair_no_pairAnchor D htie hpair hyz hnot hv
  rw [Matrix.sub_mulVec, Matrix.one_mulVec] at hMv
  exact sub_eq_zero.mp hMv

/-! ## 5. The separation of the copy row -/

/-- The copy of a triple: the label `0` goes to the label `5`. -/
def equalPairCopy (C : Finset (Fin 6)) : Finset (Fin 6) :=
  insert 5 (C.erase 0)

/-- The copy of a triple through `a₀` that misses `a₅` has three labels. -/
theorem card_equalPairCopy {C : Finset (Fin 6)} (hC : C.card = 3) (h0 : 0 ∈ C) (h5 : 5 ∉ C) :
    (equalPairCopy C).card = 3 := by
  unfold equalPairCopy
  rw [Finset.card_insert_of_notMem (fun h => h5 (Finset.mem_of_mem_erase h)),
    Finset.card_erase_of_mem h0, hC]

/-- At an equal pair `a₅ = a₀`, the copy of a triple through `a₀` that misses `a₅` has the same
subset sum. -/
theorem subsetSum_equalPairCopy (D : WeightedDesign 6 3) (hpair : D.atom 5 = D.atom 0)
    {C : Finset (Fin 6)} (h0 : 0 ∈ C) (h5 : 5 ∉ C) :
    subsetSum D (equalPairCopy C) = subsetSum D C := by
  unfold equalPairCopy subsetSum
  rw [Finset.sum_insert (fun h => h5 (Finset.mem_of_mem_erase h)), hpair,
    Finset.add_sum_erase C (fun c => atomMatrix (D.atom c)) h0]

/-- The copy of a dominating triple through `a₀` that misses `a₅` dominates. -/
theorem dominates_equalPairCopy (D : WeightedDesign 6 3) (hpair : D.atom 5 = D.atom 0)
    {C : Finset (Fin 6)} (h0 : 0 ∈ C) (h5 : 5 ∉ C) (hdom : Dominates D C) :
    Dominates D (equalPairCopy C) := by
  unfold Dominates
  rw [subsetSum_equalPairCopy D hpair h0 h5]
  exact hdom

/-- **THE FORMS OF A TRIPLE AND ITS COPY DIFFER BY ONE PRODUCT.** Let `a₅ = a₀`, and let `C` hold
`0` but not `5`. The triple `C` and its copy have the same gap. For each null vector `n` of this
gap, the two scaled forms differ by `2 e₂ (a₀ ⬝ n) (H 2 ⬝ n)`. The coefficients of the atoms
`a₃` and `a₂` agree, and the coefficient of `a₅` increases by one. -/
theorem dotProduct_self_mul_gapForm_copy_sub (D : WeightedDesign 6 3)
    (hpair : D.atom 5 = D.atom 0) {C : Finset (Fin 6)} (h0 : 0 ∈ C) (h5 : 5 ∉ C)
    (H : Fin 3 → Fin 3 → ℝ) {n : Fin 3 → ℝ} (hnull : (subsetSum D C - 1) *ᵥ n = 0) :
    (n ⬝ᵥ n) * (typeDGapForm D (equalPairCopy C) H - typeDGapForm D C H)
      = secondInvariantThree (subsetSum D C - 1) * (2 * ((D.atom 0 ⬝ᵥ n) * (H 2 ⬝ᵥ n))) := by
  have hsum := subsetSum_equalPairCopy D hpair h0 h5
  have hnull' : (subsetSum D (equalPairCopy C) - 1) *ᵥ n = 0 := by
    rw [hsum]
    exact hnull
  have hC' := dotProduct_self_mul_typeDGapForm D (equalPairCopy C) H hnull'
  have hC := dotProduct_self_mul_typeDGapForm D C H hnull
  rw [hsum] at hC'
  have hmem : ∀ c : Fin 6, c ≠ 0 → c ≠ 5 → (c ∈ equalPairCopy C ↔ c ∈ C) := by
    intro c hc0 hc5
    unfold equalPairCopy
    rw [Finset.mem_insert, Finset.mem_erase]
    tauto
  have h3 : typeDGapCoeff D (equalPairCopy C) 3 = typeDGapCoeff D C 3 := by
    simp only [typeDGapCoeff, hmem 3 (by decide) (by decide)]
  have h2 : typeDGapCoeff D (equalPairCopy C) 2 = typeDGapCoeff D C 2 := by
    simp only [typeDGapCoeff, hmem 2 (by decide) (by decide)]
  have h5' : typeDGapCoeff D (equalPairCopy C) 5 = typeDGapCoeff D C 5 + 1 := by
    have hin : (5 : Fin 6) ∈ equalPairCopy C := by
      unfold equalPairCopy
      exact Finset.mem_insert_self _ _
    simp only [typeDGapCoeff, hin, h5, ↓reduceIte]
    ring
  rw [mul_sub, hC', hC, h3, h2, h5', hpair]
  ring

/-- **THE SEPARATION CONDITION.** No nonzero vector is orthogonal to each null vector of each
dominating triple through `a₀` that misses `a₅`. -/
def EqualPairSeparation (D : WeightedDesign 6 3) : Prop :=
  ∀ h : Fin 3 → ℝ, (∀ C : Finset (Fin 6), C.card = 3 → Dominates D C → 0 ∈ C → 5 ∉ C →
    ∀ n : Fin 3 → ℝ, (subsetSum D C - 1) *ᵥ n = 0 → n ⬝ᵥ h = 0) → h = 0

/-- **THE MERGED RANK.** On the rows `H 0` and `H 1`, with `H 2 = 0`, the forms of the dominating
triples that miss `a₅` have no common zero other than `0`. These triples are the dominating
triples of the merge. At `H 2 = 0` their forms are the forms of the merged `(5,3)` tie. -/
def EqualPairMergedRank (D : WeightedDesign 6 3) : Prop :=
  ∀ H : Fin 3 → Fin 3 → ℝ, H 2 = 0 →
    (∀ C : Finset (Fin 6), C.card = 3 → Dominates D C → 5 ∉ C → typeDGapForm D C H = 0) → H = 0

/-- **THE SEPARATION OF THE COPY ROW.** At an equal-pair tie with the separation condition, if the
forms of all dominating triples vanish at `H`, then the row `H 2` of the copy `a₅` is zero. The
forms of a triple through `a₀` and of its copy differ by `2 e₂ (a₀ ⬝ n) (H 2 ⬝ n)`, and the two
first factors are not zero. -/
theorem copyRow_eq_zero_of_separation (D : WeightedDesign 6 3) (htie : IsTie D)
    (hpair : D.atom 5 = D.atom 0) (hsep : EqualPairSeparation D) (H : Fin 3 → Fin 3 → ℝ)
    (hH : ∀ C, C.card = 3 → Dominates D C → typeDGapForm D C H = 0) : H 2 = 0 := by
  refine hsep _ fun C hC hdom h0 h5 n hnull => ?_
  by_cases hn : n = 0
  · rw [hn, zero_dotProduct]
  have hid := dotProduct_self_mul_gapForm_copy_sub D hpair h0 h5 H hnull
  rw [hH _ (card_equalPairCopy hC h0 h5) (dominates_equalPairCopy D hpair h0 h5 hdom),
    hH _ hC hdom, sub_zero, mul_zero] at hid
  have he := (secondInvariant_pos_of_equalPair D htie hpair hC hdom).ne'
  have ha0 := equalPair_atom0_dotProduct_ne_zero D htie hpair hC h0 h5 hn hnull
  rcases mul_eq_zero.mp hid.symm with h | h
  · exact absurd h he
  rcases mul_eq_zero.mp h with h | h
  · exact absurd h two_ne_zero
  rcases mul_eq_zero.mp h with h | h
  · exact absurd h ha0
  rw [dotProduct_comm]
  exact h

/-- **THE SPAN AT AN EQUAL-PAIR TIE.** With the separation condition and the merged rank, the
first-order forms of the dominating triples have no common zero other than `0`. -/
theorem gapForm_span_of_equalPair (D : WeightedDesign 6 3) (htie : IsTie D)
    (hpair : D.atom 5 = D.atom 0) (hsep : EqualPairSeparation D)
    (hmerged : EqualPairMergedRank D) :
    ∀ H : Fin 3 → Fin 3 → ℝ,
      (∀ C, C.card = 3 → Dominates D C → typeDGapForm D C H = 0) → H = 0 := fun H hH =>
  hmerged H (copyRow_eq_zero_of_separation D htie hpair hsep H hH) fun C hC hdom _ =>
    hH C hC hdom

/-- **THE LOCAL THEOREM AT AN EQUAL-PAIR TIE, CHART FORM.** Let `D` be a `(6,3)` tie with
`a₅ = a₀` and a primitive merge, with the separation condition and the merged rank. Then, at the
weights of the tie, each chart point `H` near `0` has a dominating triple of the tie whose chart
gap is positive semidefinite with a determinant of `c ‖H‖` or more, and positive definite off the
tie. -/
theorem equalPair_chart_local_domination (D : WeightedDesign 6 3) (htie : IsTie D)
    (hpair : D.atom 5 = D.atom 0) (hprim : IsPrimitiveDesign (equalPairMergedDesign D hpair))
    (hsep : EqualPairSeparation D) (hmerged : EqualPairMergedRank D) :
    ∃ c : ℝ, 0 < c ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ H : Fin 3 → Fin 3 → ℝ, ‖H‖ < δ →
      ∃ C : Finset (Fin 6), C.card = 3 ∧ Dominates D C
        ∧ c * ‖H‖ ≤ (typeDChartGap D C H).det ∧ (typeDChartGap D C H).PosSemidef
        ∧ (H ≠ 0 → (typeDChartGap D C H).PosDef) :=
  chart_local_domination_of_span D htie (nonDominatingCoplanar_of_equalPair D htie hpair hprim)
    (fun _ hC hdom => secondInvariant_pos_of_equalPair D htie hpair hC hdom)
    (gapForm_span_of_equalPair D htie hpair hsep hmerged)

/-- **THE LOCAL THEOREM AT AN EQUAL-PAIR TIE, DESIGN FORM.** Under the hypotheses of
`Gtz.equalPair_chart_local_domination`, and with an invertible frame `a₀, a₁, a₄`, each design
with the weights of the tie, an invertible frame and a chart point of norm less than `δ` has a
dominating triple of the tie among its dominating triples. Off the tie this triple dominates
strictly. -/
theorem equalPair_local_domination (D : WeightedDesign 6 3) (htie : IsTie D)
    (hpair : D.atom 5 = D.atom 0) (hprim : IsPrimitiveDesign (equalPairMergedDesign D hpair))
    (hsep : EqualPairSeparation D) (hmerged : EqualPairMergedRank D)
    (hframe : (typeDFrame D).det ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ D' : WeightedDesign 6 3, D'.weight = D.weight →
      (typeDFrame D').det ≠ 0 → ‖typeDChartOfDesign D D'‖ < δ →
        ∃ C : Finset (Fin 6), C.card = 3 ∧ Dominates D C ∧ Dominates D' C
          ∧ (typeDChartOfDesign D D' ≠ 0 → (subsetSum D' C - 1).PosDef) :=
  local_domination_of_span D htie (nonDominatingCoplanar_of_equalPair D htie hpair hprim)
    (fun _ hC hdom => secondInvariant_pos_of_equalPair D htie hpair hC hdom)
    (gapForm_span_of_equalPair D htie hpair hsep hmerged) hframe

/-! ## 6. The ties of type A and type B -/

/-- The merge of the pair `a₅ = a₀` has exactly the two coplanar triples `T₁` and `T₂`. -/
def MergedCoplanarTriples (D : WeightedDesign 6 3) (hpair : D.atom 5 = D.atom 0)
    (T₁ T₂ : Finset (Fin 5)) : Prop :=
  ∀ x y z : Fin 5, x ≠ y → x ≠ z → y ≠ z →
    (tripleBracket ((equalPairMergedDesign D hpair).atom x) ((equalPairMergedDesign D hpair).atom y)
        ((equalPairMergedDesign D hpair).atom z) = 0
      ↔ ({x, y, z} = T₁ ∨ {x, y, z} = T₂))

/-- **A TIE OF TYPE A, IN THE STANDARD LABELS.** A `(6,3)` tie with the equal pair `a₅ = a₀`
whose merge is a diamond with the coplanar triples `{0, 1, 2}` and `{1, 3, 4}`. The spine of the
diamond is `a₁`, and the split atom `a₀` is a rim atom. -/
def IsTypeATie (D : WeightedDesign 6 3) : Prop :=
  IsTie D ∧ ∃ hpair : D.atom 5 = D.atom 0, MergedCoplanarTriples D hpair {0, 1, 2} {1, 3, 4}

/-- **A TIE OF TYPE B, IN THE STANDARD LABELS.** A `(6,3)` tie with the equal pair `a₅ = a₀`
whose merge is a diamond with the coplanar triples `{0, 1, 2}` and `{0, 3, 4}`. The split atom
`a₀` is the spine of the diamond. -/
def IsTypeBTie (D : WeightedDesign 6 3) : Prop :=
  IsTie D ∧ ∃ hpair : D.atom 5 = D.atom 0, MergedCoplanarTriples D hpair {0, 1, 2} {0, 3, 4}

/-- If one atom is a multiple of another, each triple that holds the two atoms is coplanar. -/
private theorem tripleBracket_eq_zero_of_smul (u w : Fin 3 → ℝ) (r : ℝ) :
    tripleBracket u (r • u) w = 0 := by
  rw [tripleBracket_eq]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- **A MERGE WITH EXACTLY TWO COPLANAR TRIPLES IS PRIMITIVE.** A multiple pair makes the three
triples that hold it coplanar. The finite check shows that at most two of these three triples
are `T₁` or `T₂`. -/
theorem isPrimitiveDesign_of_mergedCoplanarTriples (D : WeightedDesign 6 3)
    (hpair : D.atom 5 = D.atom 0) (T₁ T₂ : Finset (Fin 5))
    (hcount : ∀ kept drop : Fin 5, kept ≠ drop → ∃ z : Fin 5, z ≠ kept ∧ z ≠ drop
      ∧ ¬({kept, drop, z} = T₁ ∨ {kept, drop, z} = T₂))
    (hcop : MergedCoplanarTriples D hpair T₁ T₂) :
    IsPrimitiveDesign (equalPairMergedDesign D hpair) := by
  intro kept drop ratio hne hdrop
  obtain ⟨z, hzk, hzd, hnot⟩ := hcount kept drop hne
  apply hnot
  refine (hcop kept drop z hne (Ne.symm hzk) (Ne.symm hzd)).mp ?_
  rw [hdrop]
  exact tripleBracket_eq_zero_of_smul _ _ _

/-- The finite check of `Gtz.isPrimitiveDesign_of_mergedCoplanarTriples` for type A. -/
theorem typeA_triples_count : ∀ kept drop : Fin 5, kept ≠ drop → ∃ z : Fin 5, z ≠ kept
    ∧ z ≠ drop ∧ ¬({kept, drop, z} = ({0, 1, 2} : Finset (Fin 5))
      ∨ {kept, drop, z} = ({1, 3, 4} : Finset (Fin 5))) := by
  decide

/-- The finite check of `Gtz.isPrimitiveDesign_of_mergedCoplanarTriples` for type B. -/
theorem typeB_triples_count : ∀ kept drop : Fin 5, kept ≠ drop → ∃ z : Fin 5, z ≠ kept
    ∧ z ≠ drop ∧ ¬({kept, drop, z} = ({0, 1, 2} : Finset (Fin 5))
      ∨ {kept, drop, z} = ({0, 3, 4} : Finset (Fin 5))) := by
  decide

/-- The bracket of three distinct merged labels whose triple is not `T₁` or `T₂` is not zero. -/
theorem tripleBracket_ne_zero_of_mergedCoplanarTriples (D : WeightedDesign 6 3)
    (hpair : D.atom 5 = D.atom 0) {T₁ T₂ : Finset (Fin 5)}
    (hcop : MergedCoplanarTriples D hpair T₁ T₂) (x y z : Fin 5) (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) (hnot : ¬(({x, y, z} : Finset (Fin 5)) = T₁ ∨ ({x, y, z} : Finset (Fin 5)) = T₂)) :
    tripleBracket (D.atom (Fin.castSucc x)) (D.atom (Fin.castSucc y))
      (D.atom (Fin.castSucc z)) ≠ 0 :=
  fun h => hnot ((hcop x y z hxy hxz hyz).mp h)

/-- The frame `a₀, a₁, a₄` of a merge with exactly two coplanar triples, neither of them
`{0, 1, 4}`, is invertible. -/
theorem typeDFrame_det_ne_zero_of_mergedCoplanarTriples (D : WeightedDesign 6 3)
    (hpair : D.atom 5 = D.atom 0) (T₁ T₂ : Finset (Fin 5))
    (hframe : ¬(({0, 1, 4} : Finset (Fin 5)) = T₁ ∨ ({0, 1, 4} : Finset (Fin 5)) = T₂))
    (hcop : MergedCoplanarTriples D hpair T₁ T₂) : (typeDFrame D).det ≠ 0 :=
  tripleBracket_ne_zero_of_mergedCoplanarTriples D hpair hcop 0 1 4 (by decide) (by decide)
    (by decide) hframe

/-- **THE SEPARATION AT A TYPE-A TIE.** The triples `{0, 3, 1}`, `{0, 3, 2}` and `{0, 3, 4}`
dominate and share the pair `{0, 3}`. Let `M = a₀ a₀ᵀ + a₃ a₃ᵀ - 1`. The vectors `adj(M) a₁`,
`adj(M) a₂` and `adj(M) a₄` are null vectors of their gaps. Their matrix is the matrix of
`a₁, a₂, a₄` times `adj(M)ᵀ`, with the determinant `[a₁ a₂ a₄] det(M)²`. This determinant is not
zero, because the pair `{0, 3}` has no anchor and `{1, 2, 4}` is not coplanar. -/
theorem equalPairSeparation_of_typeA (D : WeightedDesign 6 3) (htie : IsTie D)
    (hpair : D.atom 5 = D.atom 0) (hcop : MergedCoplanarTriples D hpair {0, 1, 2} {1, 3, 4}) :
    EqualPairSeparation D := by
  have hprim := isPrimitiveDesign_of_mergedCoplanarTriples D hpair _ _ typeA_triples_count hcop
  set M := atomMatrix (D.atom 0) + atomMatrix (D.atom 3) - 1 with hM
  have hMdet : M.det ≠ 0 :=
    det_pairGap_ne_zero_of_equalPair D htie hpair (y := 0) (z := 3) (by decide) (by decide)
  intro h hh
  have horth : ∀ w : Fin 6, w ≠ 0 → w ≠ 3 → w ≠ 5 →
      tripleBracket (D.atom 0) (D.atom 3) (D.atom w) ≠ 0 →
        (adjugate M *ᵥ D.atom w) ⬝ᵥ h = 0 := by
    intro w hw0 hw3 hw5 hbr
    have hdom := dominates_of_equalPair D htie hpair hprim (x := 0) (y := 3) (z := w)
      (by decide) (Ne.symm hw0) (Ne.symm hw3) hbr
    refine hh {0, 3, w}
      (Finset.card_eq_three.mpr ⟨0, 3, w, by decide, Ne.symm hw0, Ne.symm hw3, rfl⟩) hdom
      (by simp) (by simp [hw5.symm]) _ ?_
    exact adjugate_null_of_dominates D htie (by decide) (Ne.symm hw0) (Ne.symm hw3) hdom
  have h1 := horth 1 (by decide) (by decide) (by decide)
    (tripleBracket_ne_zero_of_mergedCoplanarTriples D hpair hcop 0 3 1 (by decide) (by decide)
      (by decide) (by decide))
  have h2 := horth 2 (by decide) (by decide) (by decide)
    (tripleBracket_ne_zero_of_mergedCoplanarTriples D hpair hcop 0 3 2 (by decide) (by decide)
      (by decide) (by decide))
  have h4 := horth 4 (by decide) (by decide) (by decide)
    (tripleBracket_ne_zero_of_mergedCoplanarTriples D hpair hcop 0 3 4 (by decide) (by decide)
      (by decide) (by decide))
  have hmat : Matrix.of ![adjugate M *ᵥ D.atom 1, adjugate M *ᵥ D.atom 2, adjugate M *ᵥ D.atom 4]
      = Matrix.of ![D.atom 1, D.atom 2, D.atom 4] * (adjugate M)ᵀ := by
    ext k j
    fin_cases k <;> simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
  have hdet : (Matrix.of ![adjugate M *ᵥ D.atom 1, adjugate M *ᵥ D.atom 2,
      adjugate M *ᵥ D.atom 4]).det ≠ 0 := by
    rw [hmat, Matrix.det_mul, Matrix.det_transpose, Matrix.det_adjugate]
    refine mul_ne_zero ?_ (pow_ne_zero _ hMdet)
    exact tripleBracket_ne_zero_of_mergedCoplanarTriples D hpair hcop 1 2 4 (by decide)
      (by decide) (by decide) (by decide)
  refine Matrix.eq_zero_of_mulVec_eq_zero hdet ?_
  funext k
  fin_cases k
  · exact h1
  · exact h2
  · exact h4

/-- **THE SEPARATION AT A TYPE-B TIE.** Let `h` be orthogonal to the null vectors of the four trees
`{0, y, z}` with `y ∈ {1, 2}` and `z ∈ {3, 4}`. Let `ν_A = a₁ × a₂` and `ν_B = a₃ × a₄` be the
normals of the two coplanar triples, both orthogonal to the spine `a₀`. The trees through the
pairs `{0, 1}` and `{0, 2}` give two pair equations with the normal `ν_B`, and so `h ⬝ ν_A = 0`.
The trees through the pairs `{0, 3}` and `{0, 4}` give `h ⬝ ν_B = 0`. The null vector of the tree
`{0, 1, 3}` pairs with `a₀`, and `ν_A × ν_B ≠ 0`. So `h = 0`. -/
theorem equalPairSeparation_of_typeB (D : WeightedDesign 6 3) (htie : IsTie D)
    (hpair : D.atom 5 = D.atom 0) (hcop : MergedCoplanarTriples D hpair {0, 1, 2} {0, 3, 4}) :
    EqualPairSeparation D := by
  have hprim := isPrimitiveDesign_of_mergedCoplanarTriples D hpair _ _ typeB_triples_count hcop
  intro h hh
  have br := tripleBracket_ne_zero_of_mergedCoplanarTriples D hpair hcop
  have b012 : tripleBracket (D.atom 0) (D.atom 1) (D.atom 2) = 0 :=
    (hcop 0 1 2 (by decide) (by decide) (by decide)).mpr (Or.inl rfl)
  have b034 : tripleBracket (D.atom 0) (D.atom 3) (D.atom 4) = 0 :=
    (hcop 0 3 4 (by decide) (by decide) (by decide)).mpr (Or.inr rfl)
  have b123 : tripleBracket (D.atom 1) (D.atom 2) (D.atom 3) ≠ 0 :=
    br 1 2 3 (by decide) (by decide) (by decide) (by decide)
  have b134 : tripleBracket (D.atom 1) (D.atom 3) (D.atom 4) ≠ 0 :=
    br 1 3 4 (by decide) (by decide) (by decide) (by decide)
  have b312 : tripleBracket (D.atom 3) (D.atom 1) (D.atom 2) ≠ 0 := by
    rw [tripleBracket_eq]
    rw [tripleBracket_eq] at b123
    intro h0
    exact b123 (by linarith)
  have b341 : tripleBracket (D.atom 3) (D.atom 4) (D.atom 1) ≠ 0 := by
    rw [tripleBracket_eq]
    rw [tripleBracket_eq] at b134
    intro h0
    exact b134 (by linarith)
  have hnull : ∀ z w : Fin 6, z ≠ 0 → w ≠ 0 → z ≠ w → z ≠ 5 → w ≠ 5 →
      tripleBracket (D.atom 0) (D.atom z) (D.atom w) ≠ 0 →
      (adjugate (atomMatrix (D.atom 0) + atomMatrix (D.atom z) - 1) *ᵥ D.atom w) ⬝ᵥ h = 0 := by
    intro z w hz0 hw0 hzw hz5 hw5 hbr
    have hdom := dominates_of_equalPair D htie hpair hprim (Ne.symm hz0) (Ne.symm hw0) hzw hbr
    exact hh {0, z, w}
      (Finset.card_eq_three.mpr ⟨0, z, w, Ne.symm hz0, Ne.symm hw0, hzw, rfl⟩) hdom
      (by simp) (by simp [hz5.symm, hw5.symm]) _
      (adjugate_null_of_dominates D htie (Ne.symm hz0) (Ne.symm hw0) hzw hdom)
  have horth : ∀ z w : Fin 6, z ≠ 0 → w ≠ 0 → z ≠ w → z ≠ 5 → w ≠ 5 →
      tripleBracket (D.atom 0) (D.atom z) (D.atom w) ≠ 0 →
      D.atom w ⬝ᵥ (adjugate (atomMatrix (D.atom 0) + atomMatrix (D.atom z) - 1) *ᵥ h) = 0 := by
    intro z w hz0 hw0 hzw hz5 hw5 hbr
    rw [← adjugate_mulVec_dotProduct_of_symm (atomPairGap_transpose _ _)]
    exact hnull z w hz0 hw0 hzw hz5 hw5 hbr
  have h0A : D.atom 0 ⬝ᵥ (D.atom 1 ⨯₃ D.atom 2) = 0 := by
    rw [← tripleBracket_eq_dotProduct_cross]
    exact b012
  have h0B : D.atom 0 ⬝ᵥ (D.atom 3 ⨯₃ D.atom 4) = 0 := by
    rw [← tripleBracket_eq_dotProduct_cross]
    exact b034
  have E1 := pair_normal_equation (D.atom 0) (D.atom 1) (D.atom 3) (D.atom 4) h
    (horth 1 3 (by decide) (by decide) (by decide) (by decide) (by decide)
      (br 0 1 3 (by decide) (by decide) (by decide) (by decide)))
    (horth 1 4 (by decide) (by decide) (by decide) (by decide) (by decide)
      (br 0 1 4 (by decide) (by decide) (by decide) (by decide))) h0B
  have E2 := pair_normal_equation (D.atom 0) (D.atom 2) (D.atom 3) (D.atom 4) h
    (horth 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
      (br 0 2 3 (by decide) (by decide) (by decide) (by decide)))
    (horth 2 4 (by decide) (by decide) (by decide) (by decide) (by decide)
      (br 0 2 4 (by decide) (by decide) (by decide) (by decide))) h0B
  have E3 := pair_normal_equation (D.atom 0) (D.atom 3) (D.atom 1) (D.atom 2) h
    (horth 3 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (br 0 3 1 (by decide) (by decide) (by decide) (by decide)))
    (horth 3 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (br 0 3 2 (by decide) (by decide) (by decide) (by decide))) h0A
  have E4 := pair_normal_equation (D.atom 0) (D.atom 4) (D.atom 1) (D.atom 2) h
    (horth 4 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (br 0 4 1 (by decide) (by decide) (by decide) (by decide)))
    (horth 4 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (br 0 4 2 (by decide) (by decide) (by decide) (by decide))) h0A
  have hdetM : ∀ z : Fin 6, z ≠ 0 → z ≠ 5 →
      (atomMatrix (D.atom 0) + atomMatrix (D.atom z) - 1).det ≠ 0 := fun z hz0 hz5 =>
    det_pairGap_ne_zero_of_equalPair D htie hpair (Ne.symm hz0) (by
      rintro (⟨-, h1⟩ | ⟨h1, -⟩)
      · exact hz5 h1
      · exact absurd h1 (by decide))
  have hνB : (D.atom 3 ⨯₃ D.atom 4) ⬝ᵥ (D.atom 3 ⨯₃ D.atom 4) ≠ 0 := fun h0 => b134 (by
    rw [tripleBracket_eq_dotProduct_cross, dotProduct_self_eq_zero.mp h0, dotProduct_zero])
  have hνA : (D.atom 1 ⨯₃ D.atom 2) ⬝ᵥ (D.atom 1 ⨯₃ D.atom 2) ≠ 0 := fun h0 => b312 (by
    rw [tripleBracket_eq_dotProduct_cross, dotProduct_self_eq_zero.mp h0, dotProduct_zero])
  have hA : h ⬝ᵥ (D.atom 1 ⨯₃ D.atom 2) = 0 :=
    dotProduct_eq_zero_of_two_pair_equations (μ := D.atom 2 ⨯₃ D.atom 3)
      (mul_ne_zero hνB (hdetM 1 (by decide) (by decide)))
      (mul_ne_zero hνB (hdetM 2 (by decide) (by decide)))
      (by rw [← tripleBracket_eq_dotProduct_cross]; exact b134) E1 E2
      (dot_self_cross _ _) (dot_cross_self _ _) (dot_self_cross _ _)
      (by rw [← tripleBracket_eq_dotProduct_cross]; exact b123)
  have hB : h ⬝ᵥ (D.atom 3 ⨯₃ D.atom 4) = 0 :=
    dotProduct_eq_zero_of_two_pair_equations (μ := D.atom 4 ⨯₃ D.atom 1)
      (mul_ne_zero hνA (hdetM 3 (by decide) (by decide)))
      (mul_ne_zero hνA (hdetM 4 (by decide) (by decide)))
      (by rw [← tripleBracket_eq_dotProduct_cross]; exact b312) E3 E4
      (dot_self_cross _ _) (dot_cross_self _ _) (dot_self_cross _ _)
      (by rw [← tripleBracket_eq_dotProduct_cross]; exact b341)
  have hb013 := br 0 1 3 (by decide) (by decide) (by decide) (by decide)
  have hdom013 := dominates_of_equalPair D htie hpair hprim (x := 0) (y := 1) (z := 3)
    (by decide) (by decide) (by decide) hb013
  have hn := hnull 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) hb013
  have hnnull := adjugate_null_of_dominates D htie (y := 0) (z := 1) (w := 3) (by decide)
    (by decide) (by decide) hdom013
  have hn0 : adjugate (atomMatrix (D.atom 0) + atomMatrix (D.atom 1) - 1) *ᵥ D.atom 3 ≠ 0 := by
    intro h0
    have hdetadj : (adjugate (atomMatrix (D.atom 0) + atomMatrix (D.atom 1) - 1)).det ≠ 0 := by
      rw [Matrix.det_adjugate]
      exact pow_ne_zero _ (hdetM 1 (by decide) (by decide))
    have ha3 := Matrix.eq_zero_of_mulVec_eq_zero hdetadj h0
    apply b134
    rw [ha3, tripleBracket_eq]
    simp
  have han := equalPair_atom0_dotProduct_ne_zero D htie hpair (C := {0, 1, 3})
    (by decide) (by decide) (by decide) hn0 hnnull
  have hw : (D.atom 1 ⨯₃ D.atom 2) ⨯₃ (D.atom 3 ⨯₃ D.atom 4) ≠ 0 := by
    intro h0
    have hkey := cross_dotProduct_cross_cross (D.atom 1) (D.atom 2) (D.atom 3) (D.atom 4)
    rw [h0, dotProduct_zero] at hkey
    exact mul_ne_zero b123 b134 (neg_eq_zero.mp hkey.symm)
  exact eq_zero_of_orthogonal_two_normals (a := D.atom 0)
    (by rw [dotProduct_comm]; exact hA) (by rw [dotProduct_comm]; exact hB) hn
    (by rw [dotProduct_comm]; exact h0A) (by rw [dotProduct_comm]; exact h0B) han hw

/-- **THE LOCAL THEOREM AT A TYPE-A TIE, AT ITS OWN WEIGHTS.** The primitive merge, the invertible
frame, the rank two of the gaps and the separation come from the type. The one remaining
condition is the merged rank, a statement about the merged `(5,3)` diamond tie. -/
theorem typeA_local_domination (D : WeightedDesign 6 3) (hA : IsTypeATie D)
    (hmerged : EqualPairMergedRank D) :
    (∃ c : ℝ, 0 < c ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ H : Fin 3 → Fin 3 → ℝ, ‖H‖ < δ →
      ∃ C : Finset (Fin 6), C.card = 3 ∧ Dominates D C
        ∧ c * ‖H‖ ≤ (typeDChartGap D C H).det ∧ (typeDChartGap D C H).PosSemidef
        ∧ (H ≠ 0 → (typeDChartGap D C H).PosDef))
    ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ D' : WeightedDesign 6 3, D'.weight = D.weight →
      (typeDFrame D').det ≠ 0 → ‖typeDChartOfDesign D D'‖ < δ →
        ∃ C : Finset (Fin 6), C.card = 3 ∧ Dominates D C ∧ Dominates D' C
          ∧ (typeDChartOfDesign D D' ≠ 0 → (subsetSum D' C - 1).PosDef) := by
  obtain ⟨htie, hpair, hcop⟩ := hA
  have hprim := isPrimitiveDesign_of_mergedCoplanarTriples D hpair _ _ typeA_triples_count hcop
  have hframe := typeDFrame_det_ne_zero_of_mergedCoplanarTriples D hpair _ _ (by decide) hcop
  have hsep := equalPairSeparation_of_typeA D htie hpair hcop
  exact ⟨equalPair_chart_local_domination D htie hpair hprim hsep hmerged,
    equalPair_local_domination D htie hpair hprim hsep hmerged hframe⟩

/-- **THE LOCAL THEOREM AT A TYPE-B TIE, AT ITS OWN WEIGHTS.** The primitive merge, the invertible
frame, the rank two of the gaps and the separation come from the type. The one remaining
condition is the merged rank, a statement about the merged `(5,3)` diamond tie. -/
theorem typeB_local_domination (D : WeightedDesign 6 3) (hB : IsTypeBTie D)
    (hmerged : EqualPairMergedRank D) :
    (∃ c : ℝ, 0 < c ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ H : Fin 3 → Fin 3 → ℝ, ‖H‖ < δ →
      ∃ C : Finset (Fin 6), C.card = 3 ∧ Dominates D C
        ∧ c * ‖H‖ ≤ (typeDChartGap D C H).det ∧ (typeDChartGap D C H).PosSemidef
        ∧ (H ≠ 0 → (typeDChartGap D C H).PosDef))
    ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ D' : WeightedDesign 6 3, D'.weight = D.weight →
      (typeDFrame D').det ≠ 0 → ‖typeDChartOfDesign D D'‖ < δ →
        ∃ C : Finset (Fin 6), C.card = 3 ∧ Dominates D C ∧ Dominates D' C
          ∧ (typeDChartOfDesign D D' ≠ 0 → (subsetSum D' C - 1).PosDef) := by
  obtain ⟨htie, hpair, hcop⟩ := hB
  have hprim := isPrimitiveDesign_of_mergedCoplanarTriples D hpair _ _ typeB_triples_count hcop
  have hframe := typeDFrame_det_ne_zero_of_mergedCoplanarTriples D hpair _ _ (by decide) hcop
  have hsep := equalPairSeparation_of_typeB D htie hpair hcop
  exact ⟨equalPair_chart_local_domination D htie hpair hprim hsep hmerged,
    equalPair_local_domination D htie hpair hprim hsep hmerged hframe⟩

end Gtz
