/-
# Same-weight rigidity of corank-one ties

For a `(k+1,k)` tie, the complementary projection has rank one.  Its diagonal
is `(1-t_i)/k`, fixed entirely by the weights through the corank-one leverage
law.  Thus two ties with the same weights have complementary kernel vectors
with the same coordinate squares and differ only by independent row signs.
-/
import Gtz.Wave.FiveThreeDoubleMergeRecursion
import Gtz.Wave.FiveThreeSharpTieSection

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3200000

namespace Gtz

open Matrix

/-- **CORANK-ONE TIES WITH THE SAME WEIGHTS HAVE THE SAME CHART UP TO ROW
SIGNS.** -/
theorem exists_sign_signedRelabel_projection_eq_of_isTie_corankOne
    {k : ℕ} (hk : 1 ≤ k)
    (firstDesign secondDesign : WeightedDesign (k+1) k)
    (hfirstTie : IsTie firstDesign) (hsecondTie : IsTie secondDesign)
    (hweight : firstDesign.weight = secondDesign.weight) :
    ∃ sign : Fin (k+1) → ℝ, (∀ index, sign index ^ 2 = 1)
      ∧ signedRelabelMatrix (Equiv.refl (Fin (k+1))) sign
          (projectionOfDesign firstDesign)
        = projectionOfDesign secondDesign := by
  obtain ⟨firstCo, _hfirstUnit, hfirstEntry⟩ :=
    exists_coVector_corankOne firstDesign
  obtain ⟨secondCo, _hsecondUnit, hsecondEntry⟩ :=
    exists_coVector_corankOne secondDesign
  have hkReal : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_zero_of_lt hk)
  have hfirstSq (index : Fin (k+1)) :
      firstCo index * firstCo index
        = (1-firstDesign.weight index)/(k : ℝ) := by
    have hentry := hfirstEntry index index
    have hleverage := leverage_of_isTie hk firstDesign hfirstTie index
    rw [complementProjection, Matrix.sub_apply, Matrix.one_apply_eq,
      projectionOfDesign_diagonal, hleverage] at hentry
    have hweightNe : firstDesign.weight index ≠ 0 :=
      (firstDesign.weight_pos index).ne'
    field_simp [hweightNe, hkReal] at hentry ⊢
    nlinarith [hentry]
  have hsecondSq (index : Fin (k+1)) :
      secondCo index * secondCo index
        = (1-secondDesign.weight index)/(k : ℝ) := by
    have hentry := hsecondEntry index index
    have hleverage := leverage_of_isTie hk secondDesign hsecondTie index
    rw [complementProjection, Matrix.sub_apply, Matrix.one_apply_eq,
      projectionOfDesign_diagonal, hleverage] at hentry
    have hweightNe : secondDesign.weight index ≠ 0 :=
      (secondDesign.weight_pos index).ne'
    field_simp [hweightNe, hkReal] at hentry ⊢
    nlinarith [hentry]
  have hsq (index : Fin (k+1)) :
      firstCo index * firstCo index = secondCo index * secondCo index := by
    rw [hfirstSq, hsecondSq, ← hweight]
  have hfirstNe (index : Fin (k+1)) : firstCo index ≠ 0 := by
    have hlt := weight_lt_one firstDesign (by omega) index
    have hsquare := hfirstSq index
    intro hzero
    rw [hzero, zero_mul] at hsquare
    have hkPos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have : 0 < (1-firstDesign.weight index)/(k : ℝ) := by positivity
    linarith
  let sign : Fin (k+1) → ℝ := fun index => secondCo index/firstCo index
  have hsignScale (index : Fin (k+1)) :
      sign index * firstCo index = secondCo index := by
    dsimp only [sign]
    field_simp [hfirstNe index]
  have hsignSq (index : Fin (k+1)) : sign index ^ 2 = 1 := by
    dsimp only [sign]
    rw [div_pow]
    apply (div_eq_one_iff_eq (pow_ne_zero 2 (hfirstNe index))).mpr
    simpa only [pow_two] using (hsq index).symm
  refine ⟨sign, hsignSq, ?_⟩
  ext row column
  have hfirstProjection : projectionOfDesign firstDesign row column
      = (1 : Matrix (Fin (k+1)) (Fin (k+1)) ℝ) row column
        - firstCo row*firstCo column := by
    have hentry := hfirstEntry row column
    rw [complementProjection, Matrix.sub_apply] at hentry
    linarith
  have hsecondProjection : projectionOfDesign secondDesign row column
      = (1 : Matrix (Fin (k+1)) (Fin (k+1)) ℝ) row column
        - secondCo row*secondCo column := by
    have hentry := hsecondEntry row column
    rw [complementProjection, Matrix.sub_apply] at hentry
    linarith
  rw [signedRelabelMatrix]
  change sign row*sign column*projectionOfDesign firstDesign row column
    = projectionOfDesign secondDesign row column
  rw [hfirstProjection, hsecondProjection]
  by_cases hrow : row = column
  · subst column
    rw [Matrix.one_apply_eq, ← hsignScale row]
    have hsquare := hsignSq row
    rw [pow_two] at hsquare
    nlinarith
  · rw [Matrix.one_apply_ne hrow]
    rw [← hsignScale row, ← hsignScale column]
    ring

/-- The four-three specialization. -/
theorem exists_sign_projection_eq_of_isTie_fourThree_sameWeight
    (firstDesign secondDesign : WeightedDesign 4 3)
    (hfirstTie : IsTie firstDesign) (hsecondTie : IsTie secondDesign)
    (hweight : firstDesign.weight = secondDesign.weight) :
    ∃ sign : Fin 4 → ℝ, (∀ index, sign index ^ 2 = 1)
      ∧ signedRelabelMatrix (Equiv.refl (Fin 4)) sign
          (projectionOfDesign firstDesign)
        = projectionOfDesign secondDesign :=
  exists_sign_signedRelabel_projection_eq_of_isTie_corankOne
    (k := 3) (by norm_num) firstDesign secondDesign
      hfirstTie hsecondTie hweight

end Gtz
