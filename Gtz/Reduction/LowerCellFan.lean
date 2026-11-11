/-
# The lower-cell fan: a certificate on scaled atoms gives a dominating subset

A weighted design `D` of rank `k` has the atom matrices `A_c = g_c g_cᵀ`. A LOWER-CELL REDUCTION
makes a second design `E` from scaled images of the atoms of `D`. The data are:

* an atom set `S`,
* a linear map `L` from the space of rank `k` to a space of rank `r`,
* a scale `u_c > 0` and a weight `w_c > 0` for each atom of `S`, with `∑ w_c = 1`.

The atoms of `E` are `sqrt u_c • (Rᵀ (L g_c))` and its weights are `w_c`. The matrix `R` makes the
frame operator `L Ω Lᵀ` the identity, with the REDUCED TARGET `Ω = ∑_{c ∈ S} w_c u_c A_c`. No
relation between `Ω` and the identity of `D` is necessary.

## The results

* `Gtz.exists_posSemidef_lowerCellGap`. THE TRANSFER. If the cell of the size `|S|` and the rank
  `r` is proved, some `r`-subset `C` of `S` has the OUTPUT INEQUALITY
  `L (∑_{c ∈ C} u_c A_c - Ω) Lᵀ ⪰ 0`.
* `Gtz.dominates_of_lowerCellGap_multiplier`. THE LIFT. A positive semidefinite output gap `M`, a
  multiplier `B` and `S_T - 1 - Bᵀ M B ⪰ 0` give that `T` dominates `D`.
* `Gtz.exists_dominating_of_lowerCellCertificate`. THE CERTIFICATE THEOREM. If each `r`-subset of
  `S` that can have the output inequality has a subset `T` and a multiplier `B` with the lift
  inequality, the design `D` has a dominating subset.
* `Gtz.exists_dominating_triple_of_scaledFan`. THE SCALED FAN at rank three: `L = 1`, `|S| ≤ 5`,
  and the inequality `∑_{c ∈ T} (1 - u_c) A_c + Ω ⪰ 1` for each triple `T` of `S` that can
  dominate `E`.
* `Gtz.exists_dominating_triple_of_fan`. THE FAN with one scale `τ = ∑ σ_c`:
  `(1 - τ) S_T + Ω ⪰ 1`. The fan of ledger XV.3 is the case `τ ≤ 1`. There is no condition on `τ`.
* `Gtz.exists_dominating_triple_of_fanWithSlack`. The fan of ledger XV.3 in its own variables.
* `Gtz.not_posDef_scaledGap_of_isTie`. TIE INHERITANCE: at a tie, the derived design of a fan
  certificate has no strict dominator.
* `Gtz.exists_dominating_triple_of_planarCertificate`. THE PLANAR FORM: `r = 2`, each `L`, and a
  third atom for each pair. `Gtz.gtz_rank_two` gives the pair.
* `Gtz.exists_dominating_triple_of_polePlane`. THE PLANAR FORM AT A POLE DIRECTION. The pole is a
  unit vector. It is not necessary that the pole is an atom. The plane form is
  `P (∑_{c ∈ C} u_c A_c - Ω) P` with `P = 1 - e eᵀ`.

## The field

The transfer is true over each field where the cell of `E` is true. The cell `(4,3)` has corank
one and is true for Hermitian designs. The cells `(5,3)` and rank two are real theorems. Thus a
certificate with five atoms in `E`, or with a planar `E` of four atoms or more, uses the real
field. A certificate with a `(4,3)` design `E` does not.

## The trivial corner

A certificate with `|S| = r` has one subset. It is the statement "this subset dominates". The
theorems of this module include that case. A measurement of the family must put a lower limit on
the number of the subsets.

The module makes no change to a declaration of the tree.
-/
import Mathlib
import Gtz.Reduction.Reductions
import Gtz.Reduction.SplitTransfer
import Gtz.Reduction.LiftingLemma
import Gtz.Certificates.ResidueDissolution

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix Finset

variable {m k r : ℕ}

/-! ## 1. The data of a reduction -/

/-- The reduced target `Ω = ∑_{c ∈ S} ρ_c A_c` of an atom set `S` and coefficients `ρ`. -/
noncomputable def reducedTarget (D : WeightedDesign m k) (S : Finset (Fin m)) (rho : Fin m → ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  ∑ c ∈ S, rho c • atomMatrix (D.atom c)

/-- The scaled subset sum `∑_{c ∈ C} u_c A_c`. -/
noncomputable def scaledSubsetSum (D : WeightedDesign m k) (u : Fin m → ℝ) (C : Finset (Fin m)) :
    Matrix (Fin k) (Fin k) ℝ :=
  ∑ c ∈ C, u c • atomMatrix (D.atom c)

/-- The output gap of a subset `C` of the lower cell: `L (∑_{c ∈ C} u_c A_c - Ω) Lᵀ`, with the
reduced target `Ω = ∑_{c ∈ S} w_c u_c A_c`. -/
noncomputable def lowerCellGap (D : WeightedDesign m k) (L : Matrix (Fin r) (Fin k) ℝ)
    (S : Finset (Fin m)) (u w : Fin m → ℝ) (C : Finset (Fin m)) : Matrix (Fin r) (Fin r) ℝ :=
  L * (scaledSubsetSum D u C - reducedTarget D S (fun c => w c * u c)) * Lᵀ

/-- The reduced target is symmetric. -/
theorem reducedTarget_transpose (D : WeightedDesign m k) (S : Finset (Fin m)) (rho : Fin m → ℝ) :
    (reducedTarget D S rho)ᵀ = reducedTarget D S rho := by
  rw [reducedTarget, Matrix.transpose_sum]
  exact Finset.sum_congr rfl fun c _ => by
    rw [Matrix.transpose_smul, transpose_eq_of_isHermitian (posSemidef_atomMatrix (D.atom c)).1]

/-- The scaled subset sum is symmetric. -/
theorem scaledSubsetSum_transpose (D : WeightedDesign m k) (u : Fin m → ℝ)
    (C : Finset (Fin m)) : (scaledSubsetSum D u C)ᵀ = scaledSubsetSum D u C := by
  rw [scaledSubsetSum, Matrix.transpose_sum]
  exact Finset.sum_congr rfl fun c _ => by
    rw [Matrix.transpose_smul, transpose_eq_of_isHermitian (posSemidef_atomMatrix (D.atom c)).1]

/-- The output gap is symmetric. -/
theorem lowerCellGap_transpose (D : WeightedDesign m k) (L : Matrix (Fin r) (Fin k) ℝ)
    (S : Finset (Fin m)) (u w : Fin m → ℝ) (C : Finset (Fin m)) :
    (lowerCellGap D L S u w C)ᵀ = lowerCellGap D L S u w C := by
  rw [lowerCellGap, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_sub, scaledSubsetSum_transpose, reducedTarget_transpose, Matrix.mul_assoc]

/-- The scaled subset sum with one scale is the scale times the subset sum. -/
theorem scaledSubsetSum_const (D : WeightedDesign m k) (scale : ℝ) (C : Finset (Fin m)) :
    scaledSubsetSum D (fun _ => scale) C = scale • subsetSum D C := by
  rw [scaledSubsetSum, subsetSum, Finset.smul_sum]

/-- The sum of a function along the order embedding of a finite set is the sum on the set. The
values are in each additive commutative monoid. `Gtz.sum_orderEmbOfFin_eq_sum` is the real case. -/
theorem sum_orderEmbOfFin_card_eq_sum {α : Type*} [AddCommMonoid α] (S : Finset (Fin m))
    (f : Fin m → α) : ∑ i : Fin S.card, f (S.orderEmbOfFin rfl i) = ∑ c ∈ S, f c := by
  have himage : Finset.image (S.orderEmbOfFin rfl) Finset.univ = S :=
    Finset.image_orderEmbOfFin_univ S rfl
  calc ∑ i : Fin S.card, f (S.orderEmbOfFin rfl i)
      = ∑ c ∈ Finset.image (S.orderEmbOfFin rfl) Finset.univ, f c :=
        (Finset.sum_image fun _ _ _ _ hab => (S.orderEmbOfFin rfl).injective hab).symm
    _ = ∑ c ∈ S, f c := by rw [himage]

/-- The atom matrix of a scaled image: `(sqrt s • L g)(sqrt s • L g)ᵀ = L (s • g gᵀ) Lᵀ`. -/
theorem atomMatrix_sqrt_smul_mulVec (L : Matrix (Fin r) (Fin k) ℝ) (g : Fin k → ℝ) {scale : ℝ}
    (hscale : 0 ≤ scale) :
    atomMatrix (Real.sqrt scale • (L *ᵥ g)) = L * (scale • atomMatrix g) * Lᵀ := by
  rw [atomMatrix_smul, Real.sq_sqrt hscale, atomMatrix_conj, Matrix.mul_smul, Matrix.smul_mul]

/-! ## 2. The transfer -/

/-- **THE TRANSFER.** Let the scaled images `sqrt u_c • L g_c` of the atoms of `S`, with the
weights `w_c` of sum one, have a positive definite frame operator `L Ω Lᵀ`. If the cell of the
size `|S|` and the rank `r` is proved, some `r`-subset `C` of `S` has a positive semidefinite
output gap `L (∑_{c ∈ C} u_c A_c - Ω) Lᵀ`. -/
theorem exists_posSemidef_lowerCellGap (D : WeightedDesign m k) (L : Matrix (Fin r) (Fin k) ℝ)
    (S : Finset (Fin m)) (u w : Fin m → ℝ) (hu : ∀ c ∈ S, 0 < u c) (hw : ∀ c ∈ S, 0 < w c)
    (hwsum : ∑ c ∈ S, w c = 1) (hcell : GtzWeighted S.card r)
    (hframe : (L * reducedTarget D S (fun c => w c * u c) * Lᵀ).PosDef) :
    ∃ C : Finset (Fin m), C ⊆ S ∧ C.card = r ∧ (lowerCellGap D L S u w C).PosSemidef := by
  classical
  obtain ⟨whitener, hwhitenerUnit, hwhitener⟩ := exists_congruence_to_one hframe
  have hmem : ∀ i : Fin S.card, S.orderEmbOfFin rfl i ∈ S :=
    fun i => Finset.orderEmbOfFin_mem S rfl i
  -- the family of the lower cell
  obtain ⟨atomFamily, hatomFamily⟩ : ∃ family : Fin S.card → (Fin r → ℝ), ∀ i,
      family i = Real.sqrt (u (S.orderEmbOfFin rfl i)) • (L *ᵥ D.atom (S.orderEmbOfFin rfl i)) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨weightFamily, hweightFamily⟩ : ∃ family : Fin S.card → ℝ, ∀ i,
      family i = w (S.orderEmbOfFin rfl i) := ⟨_, fun _ => rfl⟩
  have hweightPos : ∀ i, 0 < weightFamily i := fun i => by
    rw [hweightFamily i]
    exact hw _ (hmem i)
  have hweightSum : ∑ i, weightFamily i = 1 := by
    rw [← hwsum, ← sum_orderEmbOfFin_card_eq_sum S w]
    exact Finset.sum_congr rfl fun i _ => hweightFamily i
  have hatomMatrix : ∀ i, atomMatrix (atomFamily i)
      = L * (u (S.orderEmbOfFin rfl i) • atomMatrix (D.atom (S.orderEmbOfFin rfl i))) * Lᵀ :=
    fun i => by
      rw [hatomFamily i]
      exact atomMatrix_sqrt_smul_mulVec L _ (hu _ (hmem i)).le
  have hframeOperator : ∑ i, weightFamily i • atomMatrix (atomFamily i)
      = L * reducedTarget D S (fun c => w c * u c) * Lᵀ := by
    have hterm : ∀ i, weightFamily i • atomMatrix (atomFamily i)
        = L * ((w (S.orderEmbOfFin rfl i) * u (S.orderEmbOfFin rfl i))
            • atomMatrix (D.atom (S.orderEmbOfFin rfl i))) * Lᵀ := fun i => by
      rw [hatomMatrix i, hweightFamily i, ← Matrix.smul_mul, ← Matrix.mul_smul, smul_smul]
    rw [Finset.sum_congr rfl fun i _ => hterm i, ← Matrix.sum_mul, ← Matrix.mul_sum, reducedTarget,
      sum_orderEmbOfFin_card_eq_sum S fun c => (w c * u c) • atomMatrix (D.atom c)]
  have hwhiten : whitenerᵀ * (∑ i, weightFamily i • atomMatrix (atomFamily i)) * whitener = 1 := by
    rw [hframeOperator]
    exact hwhitener
  obtain ⟨chosen, hchosenCard, hchosenDominates⟩ :=
    hcell (whitenedFamilyDesign atomFamily weightFamily hweightPos hweightSum whitener hwhiten)
  refine ⟨chosen.image (S.orderEmbOfFin rfl), ?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hc
    exact hmem i
  · rw [Finset.card_image_of_injective _ (S.orderEmbOfFin rfl).injective, hchosenCard]
  · refine (posSemidef_congr_right (lowerCellGap_transpose D L S u w _) hwhitenerUnit).mpr ?_
    have hscaled : L * scaledSubsetSum D u (chosen.image (S.orderEmbOfFin rfl)) * Lᵀ
        = ∑ i ∈ chosen, atomMatrix (atomFamily i) := by
      rw [scaledSubsetSum,
        Finset.sum_image fun _ _ _ _ hab => (S.orderEmbOfFin rfl).injective hab, Matrix.mul_sum,
        Matrix.sum_mul]
      exact Finset.sum_congr rfl fun i _ => (hatomMatrix i).symm
    have hgap : whitenerᵀ * lowerCellGap D L S u w (chosen.image (S.orderEmbOfFin rfl)) * whitener
        = subsetSum (whitenedFamilyDesign atomFamily weightFamily hweightPos hweightSum whitener
            hwhiten) chosen - 1 := by
      rw [whitenedDesign_subsetSum_eq, lowerCellGap, Matrix.mul_sub, Matrix.sub_mul, hscaled,
        Matrix.mul_sub, Matrix.sub_mul, hwhitener, Matrix.mul_sum, Matrix.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun i _ => transpose_mul_atomMatrix_mul whitener (atomFamily i)
    rw [hgap]
    exact hchosenDominates

/-! ## 3. The lift -/

/-- **THE LIFT.** A positive semidefinite gap `M` of the lower cell, a multiplier `B` and the
inequality `S_T - 1 - Bᵀ M B ⪰ 0` give that `T` dominates. -/
theorem dominates_of_lowerCellGap_multiplier (D : WeightedDesign m k) {T : Finset (Fin m)}
    {gap : Matrix (Fin r) (Fin r) ℝ} (B : Matrix (Fin r) (Fin k) ℝ) (hgap : gap.PosSemidef)
    (hlift : (subsetSum D T - 1 - Bᵀ * gap * B).PosSemidef) : Dominates D T := by
  have hpulled : (Bᵀ * gap * B).PosSemidef := by
    have hcongruence := hgap.conjTranspose_mul_mul_same B
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at hcongruence
  have hsum := hlift.add hpulled
  rwa [sub_add_cancel] at hsum

/-- **THE REDUCTION.** If each `r`-subset of `S` with a positive semidefinite output gap gives a
dominating subset of `D`, the design `D` has a dominating subset. -/
theorem exists_dominating_of_lowerCell (D : WeightedDesign m k) (L : Matrix (Fin r) (Fin k) ℝ)
    (S : Finset (Fin m)) (u w : Fin m → ℝ) (hu : ∀ c ∈ S, 0 < u c) (hw : ∀ c ∈ S, 0 < w c)
    (hwsum : ∑ c ∈ S, w c = 1) (hcell : GtzWeighted S.card r)
    (hframe : (L * reducedTarget D S (fun c => w c * u c) * Lᵀ).PosDef)
    (hlift : ∀ C : Finset (Fin m), C ⊆ S → C.card = r → (lowerCellGap D L S u w C).PosSemidef →
      ∃ T : Finset (Fin m), T.card = k ∧ Dominates D T) :
    ∃ T : Finset (Fin m), T.card = k ∧ Dominates D T := by
  obtain ⟨C, hsubset, hcard, hgap⟩ := exists_posSemidef_lowerCellGap D L S u w hu hw hwsum hcell hframe
  exact hlift C hsubset hcard hgap

/-- **THE CERTIFICATE THEOREM.** Let each `r`-subset `C` of `S` that can have the output
inequality have a subset `T` of the size `k` and a multiplier `B` with
`S_T - 1 - Bᵀ (L (∑_{c ∈ C} u_c A_c - Ω) Lᵀ) B ⪰ 0`. Then the design has a dominating subset. -/
theorem exists_dominating_of_lowerCellCertificate (D : WeightedDesign m k)
    (L : Matrix (Fin r) (Fin k) ℝ) (S : Finset (Fin m)) (u w : Fin m → ℝ)
    (hu : ∀ c ∈ S, 0 < u c) (hw : ∀ c ∈ S, 0 < w c) (hwsum : ∑ c ∈ S, w c = 1)
    (hcell : GtzWeighted S.card r)
    (hframe : (L * reducedTarget D S (fun c => w c * u c) * Lᵀ).PosDef)
    (hcertificate : ∀ C : Finset (Fin m), C ⊆ S → C.card = r →
      (lowerCellGap D L S u w C).PosSemidef →
      ∃ (T : Finset (Fin m)) (B : Matrix (Fin r) (Fin k) ℝ), T.card = k
        ∧ (subsetSum D T - 1 - Bᵀ * lowerCellGap D L S u w C * B).PosSemidef) :
    ∃ T : Finset (Fin m), T.card = k ∧ Dominates D T := by
  refine exists_dominating_of_lowerCell D L S u w hu hw hwsum hcell hframe ?_
  intro C hsubset hcard hgap
  obtain ⟨T, B, hTcard, hlift⟩ := hcertificate C hsubset hcard hgap
  exact ⟨T, hTcard, dominates_of_lowerCellGap_multiplier D B hgap hlift⟩

/-! ## 4. The fan at rank three -/

/-- The output gap at the identity map is the scaled subset sum minus the reduced target. -/
theorem lowerCellGap_one (D : WeightedDesign m k) (S : Finset (Fin m)) (u w : Fin m → ℝ)
    (C : Finset (Fin m)) :
    lowerCellGap D (1 : Matrix (Fin k) (Fin k) ℝ) S u w C
      = scaledSubsetSum D u C - reducedTarget D S (fun c => w c * u c) := by
  rw [lowerCellGap, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]

/-- **THE SCALED FAN.** Let `S` be a set of five atoms or less of a design of rank three, with a
scale `u_c > 0` and a weight `w_c > 0` for each atom, `∑ w_c = 1`, and a positive definite
reduced target `Ω = ∑_{c ∈ S} w_c u_c A_c`. Let each triple `T` of `S` with
`∑_{c ∈ T} u_c A_c ⪰ Ω` have `∑_{c ∈ T} (1 - u_c) A_c + Ω ⪰ 1`. Then a triple of `S` dominates.
The triples of `S` that cannot dominate the lower design have no condition. -/
theorem exists_dominating_triple_of_scaledFan (D : WeightedDesign m 3) (S : Finset (Fin m))
    (hcard : S.card ≤ 5) (u w : Fin m → ℝ) (hu : ∀ c ∈ S, 0 < u c) (hw : ∀ c ∈ S, 0 < w c)
    (hwsum : ∑ c ∈ S, w c = 1)
    (htarget : (reducedTarget D S (fun c => w c * u c)).PosDef)
    (hfan : ∀ T : Finset (Fin m), T ⊆ S → T.card = 3 →
      (scaledSubsetSum D u T - reducedTarget D S (fun c => w c * u c)).PosSemidef →
      (∑ c ∈ T, (1 - u c) • atomMatrix (D.atom c)
        + reducedTarget D S (fun c => w c * u c) - 1).PosSemidef) :
    ∃ T : Finset (Fin m), T ⊆ S ∧ T.card = 3 ∧ Dominates D T := by
  have hframe : ((1 : Matrix (Fin 3) (Fin 3) ℝ) * reducedTarget D S (fun c => w c * u c)
      * (1 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ).PosDef := by
    rwa [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  obtain ⟨T, hsubset, hTcard, hgap⟩ := exists_posSemidef_lowerCellGap D 1 S u w hu hw hwsum
    (gtzWeighted_of_le_five S.card 3 (by norm_num) hcard) hframe
  rw [lowerCellGap_one] at hgap
  refine ⟨T, hsubset, hTcard, ?_⟩
  have hsum := (hfan T hsubset hTcard hgap).add hgap
  have hsplit : ∑ c ∈ T, (1 - u c) • atomMatrix (D.atom c)
        + reducedTarget D S (fun c => w c * u c) - 1
        + (scaledSubsetSum D u T - reducedTarget D S (fun c => w c * u c))
      = subsetSum D T - 1 := by
    have hparts : ∑ c ∈ T, (1 - u c) • atomMatrix (D.atom c) + scaledSubsetSum D u T
        = subsetSum D T := by
      rw [scaledSubsetSum, subsetSum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun c _ => by rw [← add_smul, sub_add_cancel, one_smul]
    rw [← hparts]
    abel
  rw [hsplit] at hsum
  exact hsum

/-- **THE FAN WITH ONE SCALE.** Let `S` be a set of five atoms or less of a design of rank three,
with coefficients `σ_c > 0` on `S`, the total `τ = ∑ σ_c` and a positive definite reduced target
`Ω = ∑_{c ∈ S} σ_c A_c`. Let each triple `T` of `S` with `τ S_T ⪰ Ω` have
`(1 - τ) S_T + Ω ⪰ 1`. Then a triple of `S` dominates. There is no condition on `τ`. The fan
certificate `1 ⪯ Y + Ω`, `Y ⪯ θ S_T`, `τ ≤ 1 - θ` of ledger XV.3 gives this hypothesis. -/
theorem exists_dominating_triple_of_fan (D : WeightedDesign m 3) (S : Finset (Fin m))
    (hcard : S.card ≤ 5) (sigma : Fin m → ℝ) (hsigma : ∀ c ∈ S, 0 < sigma c)
    (htarget : (reducedTarget D S sigma).PosDef)
    (hfan : ∀ T : Finset (Fin m), T ⊆ S → T.card = 3 →
      ((∑ c ∈ S, sigma c) • subsetSum D T - reducedTarget D S sigma).PosSemidef →
      ((1 - ∑ c ∈ S, sigma c) • subsetSum D T + reducedTarget D S sigma - 1).PosSemidef) :
    ∃ T : Finset (Fin m), T ⊆ S ∧ T.card = 3 ∧ Dominates D T := by
  have hnonempty : S.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hzero : reducedTarget D S sigma = 0 := by rw [reducedTarget, hempty, Finset.sum_empty]
    have hdet := htarget.det_pos
    rw [hzero, Matrix.det_zero] at hdet
    exact lt_irrefl _ hdet
  have htotalPos : 0 < ∑ c ∈ S, sigma c := Finset.sum_pos hsigma hnonempty
  have htargetEq : reducedTarget D S (fun c => sigma c / (∑ c ∈ S, sigma c) * (∑ c ∈ S, sigma c))
      = reducedTarget D S sigma := by
    rw [reducedTarget, reducedTarget]
    exact Finset.sum_congr rfl fun c _ => by rw [div_mul_cancel₀ _ htotalPos.ne']
  refine exists_dominating_triple_of_scaledFan D S hcard (fun _ => ∑ c ∈ S, sigma c)
    (fun c => sigma c / ∑ c ∈ S, sigma c) (fun _ _ => htotalPos)
    (fun c hc => div_pos (hsigma c hc) htotalPos) ?_ ?_ ?_
  · rw [← Finset.sum_div, div_self htotalPos.ne']
  · rw [htargetEq]
    exact htarget
  · intro T hsubset hTcard hgap
    rw [htargetEq, scaledSubsetSum_const] at hgap
    have hmain := hfan T hsubset hTcard hgap
    have hsumEq : ∑ c ∈ T, (1 - ∑ c ∈ S, sigma c) • atomMatrix (D.atom c)
        = (1 - ∑ c ∈ S, sigma c) • subsetSum D T := by
      rw [subsetSum, Finset.smul_sum]
    rw [htargetEq, hsumEq]
    exact hmain

/-- A subset sum is positive semidefinite. -/
theorem posSemidef_subsetSum_lowerCell (D : WeightedDesign m k) (T : Finset (Fin m)) :
    (subsetSum D T).PosSemidef := by
  rw [subsetSum]
  exact Matrix.posSemidef_sum T fun c _ => posSemidef_atomMatrix (D.atom c)

/-- **THE FAN OF LEDGER XV.3.** Let `S` be a set of five atoms or less, with coefficients
`σ_c > 0` on `S` and a positive definite reduced target `Ω`. Let a symmetric matrix `Y` and a
number `θ` have `1 ⪯ Y + Ω`, `∑ σ_c ≤ 1 - θ`, and `Y ⪯ θ S_T` for each triple `T` of `S`. Then a
triple of `S` dominates. The matrix `Y` and the number `θ` are not necessary: the hypothesis of
`Gtz.exists_dominating_triple_of_fan` follows from them. -/
theorem exists_dominating_triple_of_fanWithSlack (D : WeightedDesign m 3) (S : Finset (Fin m))
    (hcard : S.card ≤ 5) (sigma : Fin m → ℝ) (hsigma : ∀ c ∈ S, 0 < sigma c)
    (htarget : (reducedTarget D S sigma).PosDef) (Y : Matrix (Fin 3) (Fin 3) ℝ) (theta : ℝ)
    (htotal : ∑ c ∈ S, sigma c ≤ 1 - theta)
    (hmain : (Y + reducedTarget D S sigma - 1).PosSemidef)
    (hside : ∀ T : Finset (Fin m), T ⊆ S → T.card = 3 → (theta • subsetSum D T - Y).PosSemidef) :
    ∃ T : Finset (Fin m), T ⊆ S ∧ T.card = 3 ∧ Dominates D T := by
  refine exists_dominating_triple_of_fan D S hcard sigma hsigma htarget ?_
  intro T hsubset hTcard _
  have hrest : ((1 - ∑ c ∈ S, sigma c - theta) • subsetSum D T).PosSemidef :=
    (posSemidef_subsetSum_lowerCell D T).smul (by linarith)
  have hsum := (hmain.add (hside T hsubset hTcard)).add hrest
  have hsplit : Y + reducedTarget D S sigma - 1 + (theta • subsetSum D T - Y)
        + (1 - ∑ c ∈ S, sigma c - theta) • subsetSum D T
      = (1 - ∑ c ∈ S, sigma c) • subsetSum D T + reducedTarget D S sigma - 1 := by
    module
  rw [hsplit] at hsum
  exact hsum

/-- **TIE INHERITANCE.** Let a scaled fan inequality hold at each triple of `S` of a tie. Then the
derived design has no strict dominator: no triple `T` of `S` has `∑_{c ∈ T} u_c A_c ≻ Ω`. Thus a
fan is exact at a tie only if its derived design is a tie of the lower cell. -/
theorem not_posDef_scaledGap_of_isTie (D : WeightedDesign m 3) (htie : IsTie D)
    (S : Finset (Fin m)) (u rho : Fin m → ℝ)
    (hfan : ∀ T : Finset (Fin m), T ⊆ S → T.card = 3 →
      (∑ c ∈ T, (1 - u c) • atomMatrix (D.atom c) + reducedTarget D S rho - 1).PosSemidef)
    {T : Finset (Fin m)} (hsubset : T ⊆ S) (hcard : T.card = 3) :
    ¬ (scaledSubsetSum D u T - reducedTarget D S rho).PosDef := by
  intro hstrict
  have hsum := Matrix.PosDef.add_posSemidef hstrict (hfan T hsubset hcard)
  have hsplit : scaledSubsetSum D u T - reducedTarget D S rho
        + (∑ c ∈ T, (1 - u c) • atomMatrix (D.atom c) + reducedTarget D S rho - 1)
      = subsetSum D T - 1 := by
    have hparts : ∑ c ∈ T, (1 - u c) • atomMatrix (D.atom c) + scaledSubsetSum D u T
        = subsetSum D T := by
      rw [scaledSubsetSum, subsetSum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun c _ => by rw [← add_smul, sub_add_cancel, one_smul]
    rw [← hparts]
    abel
  rw [hsplit] at hsum
  exact htie.2 T hcard hsum

/-! ## 5. The planar form -/

/-- **THE PLANAR FORM.** Let `L` be a linear map from the space of a design of rank three to the
plane, and let the scaled images `sqrt u_c • L g_c` of the atoms of `S`, with the weights `w_c`
of sum one, have a positive definite frame operator. Let each pair `C` of `S` that can have the
output inequality have a third atom `i` and a multiplier `B` with
`S_{C + i} - 1 - Bᵀ (L (∑_{c ∈ C} u_c A_c - Ω) Lᵀ) B ⪰ 0`. Then a triple dominates. The pair comes
from `Gtz.gtz_rank_two`. -/
theorem exists_dominating_triple_of_planarCertificate (D : WeightedDesign m 3)
    (L : Matrix (Fin 2) (Fin 3) ℝ) (S : Finset (Fin m)) (u w : Fin m → ℝ)
    (hu : ∀ c ∈ S, 0 < u c) (hw : ∀ c ∈ S, 0 < w c) (hwsum : ∑ c ∈ S, w c = 1)
    (hframe : (L * reducedTarget D S (fun c => w c * u c) * Lᵀ).PosDef)
    (hcertificate : ∀ C : Finset (Fin m), C ⊆ S → C.card = 2 →
      (lowerCellGap D L S u w C).PosSemidef →
      ∃ (third : Fin m) (B : Matrix (Fin 2) (Fin 3) ℝ), third ∉ C
        ∧ (subsetSum D (insert third C) - 1 - Bᵀ * lowerCellGap D L S u w C * B).PosSemidef) :
    ∃ T : Finset (Fin m), T.card = 3 ∧ Dominates D T := by
  refine exists_dominating_of_lowerCellCertificate D L S u w hu hw hwsum (gtz_rank_two S.card)
    hframe ?_
  intro C hsubset hcard hgap
  obtain ⟨third, B, hnotMem, hlift⟩ := hcertificate C hsubset hcard hgap
  exact ⟨insert third C, B, by rw [Finset.card_insert_of_notMem hnotMem, hcard], hlift⟩

/-- **THE PLANAR FORM AT A POLE DIRECTION.** Let `e` be a unit vector and `P = 1 - e eᵀ` the
projection on its plane. It is not necessary that `e` is an atom. Let the atoms of `S` have the
scales `u_c > 0` and the weights `w_c > 0` of sum one, and let the reduced target
`Ω = ∑_{c ∈ S} w_c u_c A_c` be positive on the plane of `e`. Let each pair `C` of `S` have a third
atom `i` with `S_{C + i} - 1 - P (∑_{c ∈ C} u_c A_c - Ω) P ⪰ 0`. Then a triple dominates. -/
theorem exists_dominating_triple_of_polePlane (D : WeightedDesign m 3) {pole : Fin 3 → ℝ}
    (hunit : pole ⬝ᵥ pole = 1) (S : Finset (Fin m)) (u w : Fin m → ℝ)
    (hu : ∀ c ∈ S, 0 < u c) (hw : ∀ c ∈ S, 0 < w c) (hwsum : ∑ c ∈ S, w c = 1)
    (hplane : ∀ probe : Fin 3 → ℝ, probe ⬝ᵥ pole = 0 → probe ≠ 0 →
      0 < probe ⬝ᵥ (reducedTarget D S (fun c => w c * u c) *ᵥ probe))
    (hcertificate : ∀ C : Finset (Fin m), C ⊆ S → C.card = 2 →
      ∃ third : Fin m, third ∉ C
        ∧ (subsetSum D (insert third C) - 1
            - (1 - atomMatrix pole)
              * (scaledSubsetSum D u C - reducedTarget D S (fun c => w c * u c))
              * (1 - atomMatrix pole)).PosSemidef) :
    ∃ T : Finset (Fin m), T.card = 3 ∧ Dominates D T := by
  obtain ⟨deflator, hcoisometry, hkill, hsplit⟩ := exists_deflation_coisometry hunit
  have hprojector : deflatorᵀ * deflator = 1 - atomMatrix pole := eq_sub_of_add_eq hsplit
  have hframe : (deflator * reducedTarget D S (fun c => w c * u c) * deflatorᵀ).PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩
    · apply isHermitian_of_transpose_eq
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        reducedTarget_transpose, Matrix.mul_assoc]
    · intro coeff hcoeff
      rw [star_trivial]
      have hlifted : coeff ⬝ᵥ ((deflator * reducedTarget D S (fun c => w c * u c) * deflatorᵀ)
            *ᵥ coeff)
          = (deflatorᵀ *ᵥ coeff)
            ⬝ᵥ (reducedTarget D S (fun c => w c * u c) *ᵥ (deflatorᵀ *ᵥ coeff)) := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_mulVec,
          ← Matrix.mulVec_transpose]
      rw [hlifted]
      refine hplane _ ?_ ?_
      · rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          Matrix.transpose_transpose, hkill, zero_dotProduct]
      · intro hzero
        apply hcoeff
        have hback : deflator *ᵥ (deflatorᵀ *ᵥ coeff) = coeff := by
          rw [Matrix.mulVec_mulVec, hcoisometry, Matrix.one_mulVec]
        rw [← hback, hzero, Matrix.mulVec_zero]
  refine exists_dominating_triple_of_planarCertificate D deflator S u w hu hw hwsum hframe ?_
  intro C hsubset hcard _
  obtain ⟨third, hnotMem, hlift⟩ := hcertificate C hsubset hcard
  refine ⟨third, deflator, hnotMem, ?_⟩
  have hpulled : deflatorᵀ * lowerCellGap D deflator S u w C * deflator
      = (1 - atomMatrix pole)
        * (scaledSubsetSum D u C - reducedTarget D S (fun c => w c * u c))
        * (1 - atomMatrix pole) := by
    rw [lowerCellGap, ← hprojector]
    simp only [Matrix.mul_assoc]
  rw [hpulled]
  exact hlift

end Gtz
