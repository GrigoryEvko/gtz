/-
# The strict branch at a pole, and the pole dichotomy at a primitive tie

A strict planar pair at a pole covers the plane of the pole with a margin
above `1/(1 - t_e)`: with `delta` the smallest eigenvalue of its planar gap,
the cover has margin `(1 + delta)/(1 - t_e)`
(`Gtz.planar_cover_of_posSemidef_sub_smul`).  The landed strict lift then
forces, at a rank-three tie, a tilt of at least `(t_e + delta) l_e (l_e - 1)/(1 - t_e)`
(`Gtz.tilt_ge_of_posDef_planar_pair_of_isTie`): the planar strictness of the
pair is paid in tilt.

## The pole dichotomy at a primitive tie

Every atom of a primitive `(6,3)` tie is heavy, so every atom is a long pole.
`Gtz.pole_dichotomy_of_isPrimitiveDesign_of_isTie` packages the two branches
at every atom: a strict planar pair whose tilt clears the enlarged budget, or
two disjoint coplanar pairs through the pole.
-/
import Gtz.Wave.PolarPlanarTiePattern
import Gtz.Wave.ExactPolarCover
import Gtz.Wave.FiveThreeNormalProjectionWedge
import Gtz.Quantitative.HollowInvolution

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

open Matrix

variable {m : ℕ}

/-! ## 1. A scaled planar gap is a scaled cover -/

/-- **A SCALED PLANAR GAP COVERS AT A SCALED MARGIN.**  If the planar pair gap
clears `scale` times the identity, the pair covers the plane of the pole at the
margin `scale/(1 - t_e)`. -/
theorem planar_cover_of_posSemidef_sub_smul (D : WeightedDesign (m + 1) 3)
    {pole : Fin (m + 1)} (hlong : 1 < D.atom pole ⬝ᵥ D.atom pole) {a b : Fin m}
    (hab : a ≠ b) {scale : ℝ}
    (hpsd : (subsetSum (polarPlanarDesignAt D hlong) {a, b}
      - scale • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef)
    (p : Fin 3 → ℝ) (hp : p ⬝ᵥ D.atom pole = 0) :
    scale * (p ⬝ᵥ p)
      ≤ (1 - D.weight pole)
        * ((D.atom (pole.succAbove a) ⬝ᵥ p) ^ 2 + (D.atom (pole.succAbove b) ⬝ᵥ p) ^ 2) := by
  classical
  set E := polarPlanarDesignAt D hlong with hE
  have hslack : 0 < 1 - D.weight pole := by
    linarith [weight_lt_one_of_one_lt_selfDotProduct D hlong]
  have hsq : Real.sqrt (1 - D.weight pole) * Real.sqrt (1 - D.weight pole)
      = 1 - D.weight pole := Real.mul_self_sqrt hslack.le
  set coeff : Fin 2 → ℝ := fun j => p ⬝ᵥ poleFrame D pole j with hcoeff
  have hlift : p = planarLift (poleFrame D pole) coeff := poleFrame_span D hlong p hp
  have hread : ∀ i : Fin m, E.atom i ⬝ᵥ coeff
      = Real.sqrt (1 - D.weight pole) * (D.atom (pole.succAbove i) ⬝ᵥ p) := by
    intro i
    conv_rhs => rw [hlift]
    rw [dotProduct_planarLift]
    simp only [hE, polarPlanarDesignAt, polarPlanarDesign, dotProduct, Fin.sum_univ_two, hcoeff]
    ring
  have hnorm : coeff ⬝ᵥ coeff = p ⬝ᵥ p := by
    conv_rhs => rw [hlift]
    rw [planarLift_dotProduct_self (poleFrame D pole) (poleFrame_orthonormal D pole)]
  have hform := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 coeff
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul, subsetSum, Finset.sum_pair hab, Matrix.add_mulVec,
    dotProduct_add, atom_form_eq_sq, atom_form_eq_sq, hread, hread, hnorm] at hform
  nlinarith [hform, hsq]

/-! ## 2. The strict branch pays its margin in tilt -/

/-- **A STRICT PLANAR PAIR PAYS ITS MARGIN IN TILT.**  At a rank-three tie, a
strict planar pair at a long pole, with `delta` the smallest eigenvalue of its
planar gap, has tilt at least `(t_e + delta) l_e (l_e - 1)/(1 - t_e)`. -/
theorem tilt_ge_of_posDef_planar_pair_of_isTie (D : WeightedDesign (m + 1) 3)
    (htie : IsTie D) {pole : Fin (m + 1)} (hlong : 1 < D.atom pole ⬝ᵥ D.atom pole)
    {a b : Fin m} (hab : a ≠ b)
    (hstrict : (subsetSum (polarPlanarDesignAt D hlong) {a, b} - 1).PosDef) :
    (D.weight pole + lambdaMinMat (subsetSum (polarPlanarDesignAt D hlong) {a, b} - 1))
        / (1 - D.weight pole)
        * (D.atom pole ⬝ᵥ D.atom pole) * (D.atom pole ⬝ᵥ D.atom pole - 1)
      ≤ (D.atom (pole.succAbove a) ⬝ᵥ D.atom pole) ^ 2
        + (D.atom (pole.succAbove b) ⬝ᵥ D.atom pole) ^ 2 := by
  classical
  set E := polarPlanarDesignAt D hlong with hE
  set delta := lambdaMinMat (subsetSum E {a, b} - 1) with hdelta
  have hdeltaPos : 0 < delta := lambdaMinMat_pos_of_posDef hstrict
  have hslack : 0 < 1 - D.weight pole := by
    linarith [weight_lt_one_of_one_lt_selfDotProduct D hlong]
  have hweightPos := D.weight_pos pole
  -- the planar gap clears delta times the identity
  have hpsd : (subsetSum E {a, b} - (1 + delta) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef := by
    have hshift := (le_lambdaMinMat_iff_posSemidef_sub_smul_one (subsetSum E {a, b} - 1)
      (subsetSum_sub_one_transpose E _) delta).mp (le_refl delta)
    have hrewrite : subsetSum E {a, b} - 1 - delta • (1 : Matrix (Fin 2) (Fin 2) ℝ)
        = subsetSum E {a, b} - (1 + delta) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [add_smul, one_smul]
      abel
    rwa [hrewrite] at hshift
  -- the cover at margin (1 + delta)/(1 - t)
  set margin : ℝ := (D.weight pole + delta) / (1 - D.weight pole) with hmargin
  have hmarginPos : 0 < margin := div_pos (by linarith) hslack
  have hcover : ∀ probe : Fin 3 → ℝ, probe ⬝ᵥ D.atom pole = 0 →
      (1 + margin) * (probe ⬝ᵥ probe)
        ≤ ∑ label ∈ ({pole.succAbove a, pole.succAbove b} : Finset (Fin (m + 1))),
            (D.atom label ⬝ᵥ probe) ^ 2 := by
    intro probe hprobe
    have hplanar := planar_cover_of_posSemidef_sub_smul D hlong hab hpsd probe hprobe
    have hne : pole.succAbove a ≠ pole.succAbove b := fun h => hab (Fin.succAbove_right_injective h)
    rw [Finset.sum_pair hne]
    have hfactor : (1 + margin) * (1 - D.weight pole) = 1 + delta := by
      rw [hmargin]
      field_simp
      ring
    have hnn : 0 ≤ probe ⬝ᵥ probe := dotProduct_self_nonneg probe
    nlinarith [hplanar, hfactor, hnn]
  have hnotMem : pole ∉ ({pole.succAbove a, pole.succAbove b} : Finset (Fin (m + 1))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => Fin.succAbove_ne pole a h.symm, fun h => Fin.succAbove_ne pole b h.symm⟩
  by_contra hlt
  push Not at hlt
  have hne : pole.succAbove a ≠ pole.succAbove b := fun h => hab (Fin.succAbove_right_injective h)
  have htilt : ∑ label ∈ ({pole.succAbove a, pole.succAbove b} : Finset (Fin (m + 1))),
      (D.atom label ⬝ᵥ D.atom pole) ^ 2
      < margin * (D.atom pole ⬝ᵥ D.atom pole) * (D.atom pole ⬝ᵥ D.atom pole - 1) := by
    rw [Finset.sum_pair hne]
    exact hlt
  have hposDef := posDef_insert_of_polarCover D hnotMem hlong hmarginPos hcover htilt
  refine htie.2 _ ?_ hposDef
  rw [Finset.card_insert_of_notMem hnotMem, Finset.card_pair hne]

/-! ## 3. The pole dichotomy at a primitive tie -/

/-- Every atom of a primitive `(6,3)` tie is a long pole. -/
theorem one_lt_selfDotProduct_of_isPrimitiveDesign_of_isTie (D : WeightedDesign 6 3)
    (hprim : IsPrimitiveDesign D) (htie : IsTie D) (pole : Fin 6) :
    1 < D.atom pole ⬝ᵥ D.atom pole := by
  rw [dotProduct_self_eq_leverage]
  exact allHeavy_of_isPrimitiveDesign_of_isTie_sixThree D hprim htie pole

/-- **THE POLE DICHOTOMY AT A PRIMITIVE TIE.**  At every atom of a primitive
`(6,3)` tie, read as a pole: a strict planar pair whose tilt clears the
budget enlarged by its planar margin, or two disjoint coplanar pairs through
the pole. -/
theorem pole_dichotomy_of_isPrimitiveDesign_of_isTie (D : WeightedDesign 6 3)
    (hprim : IsPrimitiveDesign D) (htie : IsTie D) (pole : Fin 6)
    (hlong : 1 < D.atom pole ⬝ᵥ D.atom pole) :
    (∃ a b : Fin 5, a ≠ b
        ∧ (subsetSum (polarPlanarDesignAt D hlong) {a, b} - 1).PosDef
        ∧ (D.weight pole + lambdaMinMat (subsetSum (polarPlanarDesignAt D hlong) {a, b} - 1))
              / (1 - D.weight pole)
              * (D.atom pole ⬝ᵥ D.atom pole) * (D.atom pole ⬝ᵥ D.atom pole - 1)
            ≤ (D.atom (pole.succAbove a) ⬝ᵥ D.atom pole) ^ 2
              + (D.atom (pole.succAbove b) ⬝ᵥ D.atom pole) ^ 2)
      ∨ (∃ a b c d : Fin 5, a ≠ b ∧ c ≠ d ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d
          ∧ tripleBracket (D.atom pole) (D.atom (pole.succAbove a)) (D.atom (pole.succAbove b)) = 0
          ∧ tripleBracket (D.atom pole) (D.atom (pole.succAbove c)) (D.atom (pole.succAbove d)) = 0) := by
  classical
  rcases polarPlanarDesignAt_isTie_or_exists_posDef D hlong with htieE | ⟨C, hcard, hpd⟩
  · exact Or.inr (two_coplanar_pairs_of_polarPlanarDesignAt_isTie D hprim htie hlong htieE)
  · obtain ⟨a, b, hab, hC⟩ := Finset.card_eq_two.mp hcard
    subst hC
    exact Or.inl ⟨a, b, hab, hpd, tilt_ge_of_posDef_planar_pair_of_isTie D htie hlong hab hpd⟩

end Gtz
