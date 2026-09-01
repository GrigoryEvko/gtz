/-
# The dominated pair

A pair `{e, f}` of a `(6,3)` design is DOMINATED when its Parseval mass sits
below its weight: `t_e A_e + t_f A_f ⪯ (t_e + t_f) 1`.  The complement `U` of
the pair then carries the identity up to its weight, `N_U ⪰ τ_U 1`.  The
four-set selector of `U` has a positive semidefinite scaled gap by the
four-set law, and the gap of the selector against the identity is the scaled
gap plus the pair deficit, both positive semidefinite.  So the selector
dominates.

A STRICTLY dominated pair gives a strict dominator.  So no tie has a strictly
dominated pair: at every `(6,3)` tie, every pair over-reads some probe at its
own weight.  No primitivity is necessary, because a dominated pair forces its
complement to dominate, and a dominating four-set is not coplanar.

The cell `Gtz.GtzWeighted 6 3` reduces to the designs without a dominated
pair.  A dominated pair exists at 55 percent of flat random designs and at
87 percent of designs with skewed weights (measured in doubles).
-/
import Gtz.Wave.FourSetSelector

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000

namespace Gtz

open Matrix

variable {m : ℕ}

/-! ## 1. The pair deficit -/

/-- The pair deficit `(t_e + t_f) 1 - t_e A_e - t_f A_f`. -/
noncomputable def pairDeficit (D : WeightedDesign m 3) (e f : Fin m) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  (D.weight e + D.weight f) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
    - (D.weight e • atomMatrix (D.atom e) + D.weight f • atomMatrix (D.atom f))

/-- A dominated pair: the pair deficit is positive semidefinite. -/
def DominatedPair (D : WeightedDesign m 3) (e f : Fin m) : Prop :=
  (pairDeficit D e f).PosSemidef

/-- A strictly dominated pair: the pair deficit is positive definite. -/
def StrictlyDominatedPair (D : WeightedDesign m 3) (e f : Fin m) : Prop :=
  (pairDeficit D e f).PosDef

theorem DominatedPair.of_strict {D : WeightedDesign m 3} {e f : Fin m}
    (h : StrictlyDominatedPair D e f) : DominatedPair D e f :=
  h.posSemidef

theorem pairDeficit_transpose (D : WeightedDesign m 3) (e f : Fin m) :
    (pairDeficit D e f)ᵀ = pairDeficit D e f := by
  have hT : ∀ g : Fin 3 → ℝ, (atomMatrix g)ᵀ = atomMatrix g := fun g =>
    transpose_eq_of_isHermitian (posSemidef_atomMatrix g).1
  unfold pairDeficit
  simp only [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_one, hT]

/-- The form of the pair deficit at a probe: the pair weight times the probe
length, minus the weighted readings of the pair. -/
theorem pairDeficit_form (D : WeightedDesign m 3) (e f : Fin m) (w : Fin 3 → ℝ) :
    w ⬝ᵥ (pairDeficit D e f *ᵥ w)
      = (D.weight e + D.weight f) * (w ⬝ᵥ w)
        - (D.weight e * (D.atom e ⬝ᵥ w) ^ 2 + D.weight f * (D.atom f ⬝ᵥ w) ^ 2) := by
  unfold pairDeficit
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    Matrix.one_mulVec, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec,
    Matrix.smul_mulVec, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    atom_form_eq_sq, atom_form_eq_sq]

/-- The weight outside a pair of a `(6,3)` design is positive. -/
theorem one_sub_pair_weight_pos (D : WeightedDesign 6 3) {e f : Fin 6} (hef : e ≠ f) :
    0 < 1 - D.weight e - D.weight f := by
  classical
  have hsplit := Finset.sum_add_sum_compl ({e, f} : Finset (Fin 6)) D.weight
  rw [D.weight_sum_one, Finset.sum_pair hef] at hsplit
  have hne : (({e, f} : Finset (Fin 6))ᶜ).Nonempty := by
    rw [← Finset.card_pos, Finset.card_compl, Finset.card_pair hef, Fintype.card_fin]
    norm_num
  have hpos : 0 < ∑ c ∈ ({e, f} : Finset (Fin 6))ᶜ, D.weight c :=
    Finset.sum_pos (fun c _ => D.weight_pos c) hne
  linarith

/-! ## 2. The gap of a triple is the scaled gap plus the pair deficit -/

/-- **THE GAP DECOMPOSITION.**  `τ_U (S_T - 1) = (τ_U S_T - N_U) + pairDeficit`,
where `τ_U = 1 - t_e - t_f` and `N_U = 1 - t_e A_e - t_f A_f`. -/
theorem smul_gap_eq_scaledGap_add_pairDeficit (D : WeightedDesign 6 3)
    (T : Finset (Fin 6)) (e f : Fin 6) :
    (1 - D.weight e - D.weight f) • (subsetSum D T - 1)
      = ((1 - D.weight e - D.weight f) • subsetSum D T
          - (1 - D.weight e • atomMatrix (D.atom e) - D.weight f • atomMatrix (D.atom f)))
        + pairDeficit D e f := by
  unfold pairDeficit
  module

/-- A triple with a positive semidefinite scaled gap dominates when the pair is
dominated. -/
theorem posSemidef_gap_of_scaledGap_of_dominatedPair (D : WeightedDesign 6 3)
    {T : Finset (Fin 6)} {e f : Fin 6} (hef : e ≠ f)
    (hscaled : ((1 - D.weight e - D.weight f) • subsetSum D T
      - (1 - D.weight e • atomMatrix (D.atom e)
          - D.weight f • atomMatrix (D.atom f))).PosSemidef)
    (hdom : DominatedPair D e f) : (subsetSum D T - 1).PosSemidef := by
  have hτ := one_sub_pair_weight_pos D hef
  have hsum := hscaled.add hdom
  rw [← smul_gap_eq_scaledGap_add_pairDeficit] at hsum
  have h := hsum.smul (inv_nonneg.mpr hτ.le)
  rwa [smul_smul, inv_mul_cancel₀ hτ.ne', one_smul] at h

/-- A triple with a positive semidefinite scaled gap dominates strictly when
the pair is strictly dominated. -/
theorem posDef_gap_of_scaledGap_of_strictlyDominatedPair (D : WeightedDesign 6 3)
    {T : Finset (Fin 6)} {e f : Fin 6} (hef : e ≠ f)
    (hscaled : ((1 - D.weight e - D.weight f) • subsetSum D T
      - (1 - D.weight e • atomMatrix (D.atom e)
          - D.weight f • atomMatrix (D.atom f))).PosSemidef)
    (hdom : StrictlyDominatedPair D e f) : (subsetSum D T - 1).PosDef := by
  have hτ := one_sub_pair_weight_pos D hef
  have hsum := hdom.add_posSemidef hscaled
  rw [add_comm, ← smul_gap_eq_scaledGap_add_pairDeficit] at hsum
  have h := hsum.smul (inv_pos.mpr hτ)
  rwa [smul_smul, inv_mul_cancel₀ hτ.ne', one_smul] at h

/-! ## 3. The complement of a dominated pair dominates, so it is not coplanar -/

/-- The pair deficit is the complement block minus the complement weight. -/
theorem pairDeficit_eq_fourBlock_sub (D : WeightedDesign 6 3) {a b c d e f : Fin 6}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hef : e ≠ f) (hcompl : ({e, f} : Finset (Fin 6))ᶜ = {a, b, c, d}) :
    pairDeficit D e f
      = fourBlock D a b c d
        - (1 - D.weight e - D.weight f) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [pairDeficit, fourBlock_eq_of_compl_pair D hab hac had hbc hbd hcd hef hcompl]
  module

/-- **THE COMPLEMENT OF A DOMINATED PAIR DOMINATES.**  The gap of the four-set
is `Σ_U (1 - t_x / τ_U) A_x + τ_U⁻¹ pairDeficit`, a sum of positive semidefinite
terms. -/
theorem dominates_compl_of_dominatedPair (D : WeightedDesign 6 3) {a b c d e f : Fin 6}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hef : e ≠ f) (hcompl : ({e, f} : Finset (Fin 6))ᶜ = {a, b, c, d})
    (hdom : DominatedPair D e f) :
    Dominates D ({a, b, c, d} : Finset (Fin 6)) := by
  have hτ := one_sub_pair_weight_pos D hef
  have hτeq : 1 - D.weight e - D.weight f
      = D.weight a + D.weight b + D.weight c + D.weight d := by
    rw [← fourWeight_eq_of_compl_pair D hab hac had hbc hbd hcd hef hcompl]
    rfl
  have hta := D.weight_pos a
  have htb := D.weight_pos b
  have htc := D.weight_pos c
  have htd := D.weight_pos d
  have hcoef : ∀ t : ℝ, 0 < t → t ≤ 1 - D.weight e - D.weight f →
      0 ≤ 1 - (1 - D.weight e - D.weight f)⁻¹ * t := by
    intro t _ ht
    rw [sub_nonneg, ← div_eq_inv_mul, div_le_one hτ]
    exact ht
  have hshape : subsetSum D ({a, b, c, d} : Finset (Fin 6)) - 1
      = ((1 - (1 - D.weight e - D.weight f)⁻¹ * D.weight a) • atomMatrix (D.atom a)
          + (1 - (1 - D.weight e - D.weight f)⁻¹ * D.weight b) • atomMatrix (D.atom b)
          + (1 - (1 - D.weight e - D.weight f)⁻¹ * D.weight c) • atomMatrix (D.atom c)
          + (1 - (1 - D.weight e - D.weight f)⁻¹ * D.weight d) • atomMatrix (D.atom d))
        + (1 - D.weight e - D.weight f)⁻¹ • pairDeficit D e f := by
    rw [pairDeficit_eq_fourBlock_sub D hab hac had hbc hbd hcd hef hcompl,
      subsetSum_four D hab hac had hbc hbd hcd, fourBlock, smul_sub, smul_smul,
      inv_mul_cancel₀ hτ.ne', one_smul]
    module
  rw [Dominates, hshape]
  refine Matrix.PosSemidef.add (Matrix.PosSemidef.add (Matrix.PosSemidef.add
    (Matrix.PosSemidef.add ?_ ?_) ?_) ?_) (hdom.smul (inv_nonneg.mpr hτ.le))
  · exact (posSemidef_atomMatrix _).smul (hcoef _ hta (by linarith))
  · exact (posSemidef_atomMatrix _).smul (hcoef _ htb (by linarith))
  · exact (posSemidef_atomMatrix _).smul (hcoef _ htc (by linarith))
  · exact (posSemidef_atomMatrix _).smul (hcoef _ htd (by linarith))

/-- The complement of a dominated pair is not coplanar. -/
theorem not_fourCoplanar_of_dominatedPair (D : WeightedDesign 6 3) {a b c d e f : Fin 6}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hef : e ≠ f) (hcompl : ({e, f} : Finset (Fin 6))ᶜ = {a, b, c, d})
    (hdom : DominatedPair D e f) : ¬ FourCoplanar D a b c d :=
  fun hflat => not_dominates_of_fourCoplanar D hab hac had hbc hbd hcd hflat
    (dominates_compl_of_dominatedPair D hab hac had hbc hbd hcd hef hcompl hdom)

/-! ## 4. A dominated pair gives a dominator in its complement -/

/-- **A DOMINATED PAIR GIVES A DOMINATOR.**  The four-set selector of the
complement of a dominated pair dominates. -/
theorem exists_dominates_of_dominatedPair (D : WeightedDesign 6 3) {e f : Fin 6}
    (hef : e ≠ f) (hdom : DominatedPair D e f) :
    ∃ T : Finset (Fin 6), T.card = 3 ∧ T ⊆ ({e, f} : Finset (Fin 6))ᶜ ∧ Dominates D T := by
  classical
  have hcard : (({e, f} : Finset (Fin 6))ᶜ).card = 4 := by
    rw [Finset.card_compl, Finset.card_pair hef]
    rfl
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hcompl⟩ := Finset.card_eq_four.mp hcard
  have hspan := not_fourCoplanar_of_dominatedPair D hab hac had hbc hbd hcd hef hcompl hdom
  obtain ⟨T, hT, hsub, hpsd⟩ :=
    exists_pairComplement_scaledGap_posSemidef D hab hac had hbc hbd hcd hef hcompl hspan
  refine ⟨T, hT, ?_, posSemidef_gap_of_scaledGap_of_dominatedPair D hef hpsd hdom⟩
  rw [hcompl]
  exact hsub

/-- **A STRICTLY DOMINATED PAIR GIVES A STRICT DOMINATOR.** -/
theorem exists_posDef_of_strictlyDominatedPair (D : WeightedDesign 6 3) {e f : Fin 6}
    (hef : e ≠ f) (hdom : StrictlyDominatedPair D e f) :
    ∃ T : Finset (Fin 6), T.card = 3 ∧ T ⊆ ({e, f} : Finset (Fin 6))ᶜ ∧
      (subsetSum D T - 1).PosDef := by
  classical
  have hcard : (({e, f} : Finset (Fin 6))ᶜ).card = 4 := by
    rw [Finset.card_compl, Finset.card_pair hef]
    rfl
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hcompl⟩ := Finset.card_eq_four.mp hcard
  have hspan := not_fourCoplanar_of_dominatedPair D hab hac had hbc hbd hcd hef hcompl
    (DominatedPair.of_strict hdom)
  obtain ⟨T, hT, hsub, hpsd⟩ :=
    exists_pairComplement_scaledGap_posSemidef D hab hac had hbc hbd hcd hef hcompl hspan
  refine ⟨T, hT, ?_, posDef_gap_of_scaledGap_of_strictlyDominatedPair D hef hpsd hdom⟩
  rw [hcompl]
  exact hsub

/-! ## 5. No tie has a strictly dominated pair -/

/-- **NO TIE HAS A STRICTLY DOMINATED PAIR.**  No primitivity is necessary. -/
theorem not_isTie_of_strictlyDominatedPair (D : WeightedDesign 6 3) {e f : Fin 6}
    (hef : e ≠ f) (hdom : StrictlyDominatedPair D e f) : ¬ IsTie D := by
  intro htie
  obtain ⟨T, hT, -, hpd⟩ := exists_posDef_of_strictlyDominatedPair D hef hdom
  exact htie.2 T hT hpd

theorem not_strictlyDominatedPair_of_isTie (D : WeightedDesign 6 3) (htie : IsTie D)
    {e f : Fin 6} (hef : e ≠ f) : ¬ StrictlyDominatedPair D e f :=
  fun hdom => not_isTie_of_strictlyDominatedPair D hef hdom htie

/-- **THE PAIR FLOOR AT A TIE.**  At a `(6,3)` tie, every pair over-reads some
nonzero probe at its own weight: `t_e u_e² + t_f u_f² ≥ (t_e + t_f) |w|²`. -/
theorem exists_pair_overread_probe_of_isTie (D : WeightedDesign 6 3) (htie : IsTie D)
    {e f : Fin 6} (hef : e ≠ f) :
    ∃ w : Fin 3 → ℝ, w ≠ 0 ∧
      (D.weight e + D.weight f) * (w ⬝ᵥ w)
        ≤ D.weight e * (D.atom e ⬝ᵥ w) ^ 2 + D.weight f * (D.atom f ⬝ᵥ w) ^ 2 := by
  by_contra hnone
  push Not at hnone
  refine not_strictlyDominatedPair_of_isTie D htie hef
    (Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun w hw => ?_⟩)
  · exact isHermitian_of_transpose_eq (pairDeficit_transpose D e f)
  · rw [star_trivial, pairDeficit_form]
    linarith [hnone w hw]

/-! ## 6. The cell reduces to the designs without a dominated pair -/

/-- A design is OVERWEIGHTED when no pair is dominated: every pair over-reads
some probe strictly above its weight. -/
def Overweighted (D : WeightedDesign m 3) : Prop :=
  ∀ e f : Fin m, e ≠ f → ¬ DominatedPair D e f

/-- **THE REDUCTION.**  The cell holds if it holds on the overweighted designs. -/
theorem gtzWeighted_six_three_of_overweighted
    (h : ∀ D : WeightedDesign 6 3, Overweighted D →
      ∃ C : Finset (Fin 6), C.card = 3 ∧ Dominates D C) :
    GtzWeighted 6 3 := by
  intro D
  by_cases hover : Overweighted D
  · exact h D hover
  · unfold Overweighted at hover
    push Not at hover
    obtain ⟨e, f, hef, hdom⟩ := hover
    obtain ⟨T, hT, -, hdomT⟩ := exists_dominates_of_dominatedPair D hef hdom
    exact ⟨T, hT, hdomT⟩

/-! ## 7. A singularly dominated pair whose complement over-reads the kernel -/

/-- The scaled form of the gap of a triple is the scaled-gap form plus the
deficit form. -/
theorem smul_gap_form_eq (D : WeightedDesign 6 3) (T : Finset (Fin 6)) (e f : Fin 6)
    (w : Fin 3 → ℝ) :
    (1 - D.weight e - D.weight f) * (w ⬝ᵥ ((subsetSum D T - 1) *ᵥ w))
      = w ⬝ᵥ (((1 - D.weight e - D.weight f) • subsetSum D T
          - (1 - D.weight e • atomMatrix (D.atom e) - D.weight f • atomMatrix (D.atom f))) *ᵥ w)
        + w ⬝ᵥ (pairDeficit D e f *ᵥ w) := by
  rw [← dotProduct_add, ← Matrix.add_mulVec, ← smul_gap_eq_scaledGap_add_pairDeficit,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- **THE KERNEL OVER-READ GIVES A STRICT DOMINATOR.**  If the pair `{e, f}` is
dominated and every triple of its complement over-reads every nonzero probe on
which the pair deficit form vanishes, then the four-set selector of the
complement dominates strictly. -/
theorem exists_posDef_of_dominatedPair_of_overread (D : WeightedDesign 6 3) {e f : Fin 6}
    (hef : e ≠ f) (hdom : DominatedPair D e f)
    (hread : ∀ T : Finset (Fin 6), T.card = 3 → T ⊆ ({e, f} : Finset (Fin 6))ᶜ →
      ∀ w : Fin 3 → ℝ, w ≠ 0 → w ⬝ᵥ (pairDeficit D e f *ᵥ w) = 0 →
        w ⬝ᵥ w < ∑ x ∈ T, (D.atom x ⬝ᵥ w) ^ 2) :
    ∃ T : Finset (Fin 6), T.card = 3 ∧ T ⊆ ({e, f} : Finset (Fin 6))ᶜ ∧
      (subsetSum D T - 1).PosDef := by
  classical
  have hcard : (({e, f} : Finset (Fin 6))ᶜ).card = 4 := by
    rw [Finset.card_compl, Finset.card_pair hef]
    rfl
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hcompl⟩ := Finset.card_eq_four.mp hcard
  have hspan := not_fourCoplanar_of_dominatedPair D hab hac had hbc hbd hcd hef hcompl hdom
  obtain ⟨T, hT, hsub, hpsd⟩ :=
    exists_pairComplement_scaledGap_posSemidef D hab hac had hbc hbd hcd hef hcompl hspan
  have hsub' : T ⊆ ({e, f} : Finset (Fin 6))ᶜ := by
    rw [hcompl]
    exact hsub
  refine ⟨T, hT, hsub', ?_⟩
  have hτ := one_sub_pair_weight_pos D hef
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun w hw => ?_⟩
  · exact isHermitian_of_transpose_eq (by
      rw [Matrix.transpose_sub, subsetSum_transpose, Matrix.transpose_one])
  · rw [star_trivial]
    have hscaled := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 w
    rw [star_trivial] at hscaled
    have hdef := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hdom).2 w
    rw [star_trivial] at hdef
    have hpos : 0 < w ⬝ᵥ (((1 - D.weight e - D.weight f) • subsetSum D T
        - (1 - D.weight e • atomMatrix (D.atom e) - D.weight f • atomMatrix (D.atom f))) *ᵥ w)
        + w ⬝ᵥ (pairDeficit D e f *ᵥ w) := by
      rcases lt_or_eq_of_le hdef with hlt | heq
      · linarith
      · have hover := hread T hT hsub' w hw heq.symm
        have hform := pairDeficit_form D e f w
        rw [← heq] at hform
        rw [pairScaledGap_form, ← heq]
        have hscale := mul_lt_mul_of_pos_left hover hτ
        linarith
    rw [← smul_gap_form_eq] at hpos
    exact (mul_pos_iff_of_pos_left hτ).mp hpos

/-- **NO TIE WITH A DOMINATED PAIR WHOSE COMPLEMENT OVER-READS THE KERNEL.** -/
theorem not_isTie_of_dominatedPair_of_overread (D : WeightedDesign 6 3) {e f : Fin 6}
    (hef : e ≠ f) (hdom : DominatedPair D e f)
    (hread : ∀ T : Finset (Fin 6), T.card = 3 → T ⊆ ({e, f} : Finset (Fin 6))ᶜ →
      ∀ w : Fin 3 → ℝ, w ≠ 0 → w ⬝ᵥ (pairDeficit D e f *ᵥ w) = 0 →
        w ⬝ᵥ w < ∑ x ∈ T, (D.atom x ⬝ᵥ w) ^ 2) : ¬ IsTie D := by
  intro htie
  obtain ⟨T, hT, -, hpd⟩ := exists_posDef_of_dominatedPair_of_overread D hef hdom hread
  exact htie.2 T hT hpd

end Gtz
