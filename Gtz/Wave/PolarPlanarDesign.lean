/-
# The exact planar design at a pole

Fix a pole `e` of a rank-three design.  Read the other atoms against an
orthonormal frame of the plane orthogonal to `g_e`, scale them by
`sqrt (1 - t_e)`, and renormalize their weights by `1 - t_e`.  The result is
a genuine rank-two design on the other atoms
(`Gtz.polarPlanarDesign`).  The landed `Gtz.polarDeficitDesign` keeps the pole
with a share and shrinks every atom by `(1 - t_e)/(1 - share)`.  This design
has no share, so its pairs dominate exactly at the margin `1/(1 - t_e)`
(`Gtz.dominates_polarPlanarDesign_iff`).

## The rank-two dichotomy at a pole

Rank-two GTZ is a theorem, so the planar design has a dominating pair.  Either
it has a STRICT one, or it is a rank-two tie
(`Gtz.polarPlanarDesign_isTie_or_exists_posDef`).  In the tie branch the landed
rank-two rigidity applies to it.  Its first consequence in the coordinates of
the original design is a leverage law
(`Gtz.leverage_lt_of_polarPlanarDesign_isTie`): every other atom obeys

  `l_e < (1 - t_e) * crossNormSq (g_a) (g_e)`,

that is, its planar part is longer than `1/sqrt(1 - t_e)`.

## The frame

`Gtz.sum_sq_frame_reading_mul_leverage_eq_crossNormSq` reads the planar length
of an atom off the frame: `l_e * sum_j (g . f_j)^2 = crossNormSq g g_e`.  The
Householder frame of the landed polar cover supplies the frame, and
`Gtz.polarPlanarDesignAt` is the design at that frame.
-/
import Gtz.Reduction.PolarCoverDescent
import Gtz.Reduction.Reductions
import Gtz.Ties.RankTwoTieStructure
import Gtz.Design.MarginTransfer
import Gtz.Reduction.CertificateBall
import Gtz.LinAlg.SchurRankOne
import Gtz.Quantitative.PhaseFreeNoGo
import Gtz.Design.TripleGramSylvester

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

open Matrix

variable {m : ℕ}

/-! ## 1. A frame of the plane at a pole -/

/-- The lift of a coefficient vector into the plane spanned by the frame. -/
def planarLift (frame : Fin 2 → Fin 3 → ℝ) (coeff : Fin 2 → ℝ) : Fin 3 → ℝ :=
  coeff 0 • frame 0 + coeff 1 • frame 1

section Frame

variable (frame : Fin 2 → Fin 3 → ℝ)
  (horthonormal : ∀ i j : Fin 2, frame i ⬝ᵥ frame j = if i = j then 1 else 0)

include horthonormal in
/-- The lift is an isometry. -/
theorem planarLift_dotProduct_self (coeff : Fin 2 → ℝ) :
    planarLift frame coeff ⬝ᵥ planarLift frame coeff = coeff ⬝ᵥ coeff := by
  have h00 := horthonormal 0 0
  have h01 := horthonormal 0 1
  have h10 := horthonormal 1 0
  have h11 := horthonormal 1 1
  simp only [Fin.isValue, Fin.zero_eq_one_iff, OfNat.ofNat_ne_one, ↓reduceIte,
    Fin.one_eq_zero_iff] at h00 h01 h10 h11
  simp only [planarLift, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, h00, h01, h10, h11]
  simp only [dotProduct, Fin.sum_univ_two]
  ring

include horthonormal in
/-- The frame reads the lift back to its coefficients. -/
theorem planarLift_dotProduct_frame (coeff : Fin 2 → ℝ) (j : Fin 2) :
    planarLift frame coeff ⬝ᵥ frame j = coeff j := by
  rw [planarLift, add_dotProduct, smul_dotProduct, smul_dotProduct, horthonormal 0 j,
    horthonormal 1 j]
  fin_cases j <;> simp

/-- Any vector reads the lift through its frame readings. -/
theorem dotProduct_planarLift (g : Fin 3 → ℝ) (coeff : Fin 2 → ℝ) :
    g ⬝ᵥ planarLift frame coeff = coeff 0 * (g ⬝ᵥ frame 0) + coeff 1 * (g ⬝ᵥ frame 1) := by
  rw [planarLift, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]

end Frame

/-- **THE PLANAR LENGTH OFF THE FRAME.**  If the frame is orthonormal, orthogonal
to the pole, and spans the plane of the pole, then the squared frame readings
of any vector total its planar length: `l_e * sum_j (g . f_j)^2 = crossNormSq g g_e`. -/
theorem sum_sq_frame_reading_mul_leverage_eq_crossNormSq
    (frame : Fin 2 → Fin 3 → ℝ) (pole : Fin 3 → ℝ)
    (horthonormal : ∀ i j : Fin 2, frame i ⬝ᵥ frame j = if i = j then 1 else 0)
    (hpoleFlat : ∀ j, pole ⬝ᵥ frame j = 0)
    (hspan : ∀ p : Fin 3 → ℝ, p ⬝ᵥ pole = 0 →
      p = planarLift frame (fun j => p ⬝ᵥ frame j))
    (g : Fin 3 → ℝ) :
    (pole ⬝ᵥ pole) * ((g ⬝ᵥ frame 0) ^ 2 + (g ⬝ᵥ frame 1) ^ 2) = crossNormSq g pole := by
  set q : Fin 3 → ℝ := (pole ⬝ᵥ pole) • g - (g ⬝ᵥ pole) • pole with hq
  have hqperp : q ⬝ᵥ pole = 0 := by
    rw [hq, sub_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    ring
  have hqread : ∀ j, q ⬝ᵥ frame j = (pole ⬝ᵥ pole) * (g ⬝ᵥ frame j) := by
    intro j
    rw [hq, sub_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      hpoleFlat j]
    ring
  have hqq : q ⬝ᵥ q = (pole ⬝ᵥ pole) ^ 2 * ((g ⬝ᵥ frame 0) ^ 2 + (g ⬝ᵥ frame 1) ^ 2) := by
    have hlift := hspan q hqperp
    conv_lhs => rw [hlift]
    rw [planarLift_dotProduct_self frame horthonormal]
    show ∑ j : Fin 2, (q ⬝ᵥ frame j) * (q ⬝ᵥ frame j) = _
    rw [Fin.sum_univ_two, hqread 0, hqread 1]
    ring
  have hqq' : q ⬝ᵥ q = (pole ⬝ᵥ pole) * crossNormSq g pole := by
    rw [hq, crossNormSq_eq_leverage_mul_sub_sq]
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [dotProduct_comm pole g, ← dotProduct_self_eq_leverage g,
      ← dotProduct_self_eq_leverage pole]
    ring
  rcases eq_or_ne (pole ⬝ᵥ pole) 0 with hzero | hne
  · have hpoleZero : pole = 0 := dotProduct_self_eq_zero.mp hzero
    rw [hzero, zero_mul, hpoleZero, crossNormSq_eq_leverage_mul_sub_sq]
    simp [leverageOf]
  · have hcancel : (pole ⬝ᵥ pole) * ((pole ⬝ᵥ pole)
        * ((g ⬝ᵥ frame 0) ^ 2 + (g ⬝ᵥ frame 1) ^ 2))
        = (pole ⬝ᵥ pole) * crossNormSq g pole := by
      rw [← hqq', hqq]
      ring
    exact mul_left_cancel₀ hne hcancel

/-! ## 2. The design -/

/-- **THE EXACT PLANAR DESIGN AT A POLE.**  The other atoms read against a frame
of the plane of the pole, scaled by `sqrt (1 - t_e)`, with weights renormalized
by `1 - t_e`.  A genuine rank-two design. -/
noncomputable def polarPlanarDesign (D : WeightedDesign (m + 1) 3) (pole : Fin (m + 1))
    (frame : Fin 2 → Fin 3 → ℝ) (hslack : 0 < 1 - D.weight pole)
    (horthonormal : ∀ i j : Fin 2, frame i ⬝ᵥ frame j = if i = j then 1 else 0)
    (hpoleFlat : ∀ j, D.atom pole ⬝ᵥ frame j = 0) : WeightedDesign m 2 where
  atom i := fun j => Real.sqrt (1 - D.weight pole) * (D.atom (pole.succAbove i) ⬝ᵥ frame j)
  weight i := D.weight (pole.succAbove i) / (1 - D.weight pole)
  weight_pos i := div_pos (D.weight_pos _) hslack
  weight_sum_one := by
    rw [← Finset.sum_div]
    have hsplit := Fin.sum_univ_succAbove D.weight pole
    rw [D.weight_sum_one] at hsplit
    rw [show ∑ i, D.weight (pole.succAbove i) = 1 - D.weight pole from by linarith,
      div_self hslack.ne']
  isParseval := by
    ext j j'
    have hsq : Real.sqrt (1 - D.weight pole) * Real.sqrt (1 - D.weight pole)
        = 1 - D.weight pole := Real.mul_self_sqrt hslack.le
    rw [Matrix.sum_apply, Matrix.one_apply, ← horthonormal j j',
      dotProduct_eq_sum_weight_mul_pair D (frame j) (frame j'),
      Fin.sum_univ_succAbove _ pole, hpoleFlat j, zero_mul, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.smul_apply, atomMatrix, Matrix.vecMulVec_apply, smul_eq_mul]
    have hshape : Real.sqrt (1 - D.weight pole) * (D.atom (pole.succAbove i) ⬝ᵥ frame j)
          * (Real.sqrt (1 - D.weight pole) * (D.atom (pole.succAbove i) ⬝ᵥ frame j'))
        = (Real.sqrt (1 - D.weight pole) * Real.sqrt (1 - D.weight pole))
          * ((D.atom (pole.succAbove i) ⬝ᵥ frame j)
            * (D.atom (pole.succAbove i) ⬝ᵥ frame j')) := by ring
    rw [hshape, hsq, ← mul_assoc, div_mul_cancel₀ _ hslack.ne']

/-- The gap form of a rank-two subset, read as squared readings. -/
theorem gap_reading_diag_rankTwo (E : WeightedDesign m 2) (C : Finset (Fin m))
    (u : Fin 2 → ℝ) :
    u ⬝ᵥ ((subsetSum E C - 1) *ᵥ u) = (∑ c ∈ C, (E.atom c ⬝ᵥ u) ^ 2) - u ⬝ᵥ u := by
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec, subsetSum, Matrix.sum_mulVec,
    dotProduct_sum]
  congr 1
  exact Finset.sum_congr rfl fun c _ => atom_form_eq_sq (E.atom c) u

/-! ## 3. Domination transports exactly -/

/-- **A PAIR OF THE PLANAR DESIGN DOMINATES EXACTLY AT THE MARGIN `1/(1 - t_e)`.** -/
theorem dominates_polarPlanarDesign_iff (D : WeightedDesign (m + 1) 3) (pole : Fin (m + 1))
    (frame : Fin 2 → Fin 3 → ℝ) (hslack : 0 < 1 - D.weight pole)
    (horthonormal : ∀ i j : Fin 2, frame i ⬝ᵥ frame j = if i = j then 1 else 0)
    (hpoleFlat : ∀ j, D.atom pole ⬝ᵥ frame j = 0)
    (hspan : ∀ p : Fin 3 → ℝ, p ⬝ᵥ D.atom pole = 0 →
      p = planarLift frame (fun j => p ⬝ᵥ frame j))
    {a b : Fin m} (hab : a ≠ b) :
    Dominates (polarPlanarDesign D pole frame hslack horthonormal hpoleFlat) {a, b}
      ↔ ∀ p : Fin 3 → ℝ, p ⬝ᵥ D.atom pole = 0 →
          p ⬝ᵥ p ≤ (1 - D.weight pole)
            * ((D.atom (pole.succAbove a) ⬝ᵥ p) ^ 2 + (D.atom (pole.succAbove b) ⬝ᵥ p) ^ 2) := by
  classical
  set E := polarPlanarDesign D pole frame hslack horthonormal hpoleFlat with hE
  have hsq : Real.sqrt (1 - D.weight pole) * Real.sqrt (1 - D.weight pole)
      = 1 - D.weight pole := Real.mul_self_sqrt hslack.le
  -- the reading of a planar atom at a coefficient vector is the reading of the lift
  have hread : ∀ (i : Fin m) (coeff : Fin 2 → ℝ),
      E.atom i ⬝ᵥ coeff
        = Real.sqrt (1 - D.weight pole) * (D.atom (pole.succAbove i) ⬝ᵥ planarLift frame coeff) := by
    intro i coeff
    rw [dotProduct_planarLift]
    simp only [hE, polarPlanarDesign, dotProduct, Fin.sum_univ_two]
    ring
  have hform : ∀ coeff : Fin 2 → ℝ,
      coeff ⬝ᵥ ((subsetSum E {a, b} - 1) *ᵥ coeff)
        = (1 - D.weight pole)
            * ((D.atom (pole.succAbove a) ⬝ᵥ planarLift frame coeff) ^ 2
              + (D.atom (pole.succAbove b) ⬝ᵥ planarLift frame coeff) ^ 2)
          - planarLift frame coeff ⬝ᵥ planarLift frame coeff := by
    intro coeff
    rw [gap_reading_diag_rankTwo, Finset.sum_pair hab, hread, hread,
      planarLift_dotProduct_self frame horthonormal]
    linear_combination ((D.atom (pole.succAbove a) ⬝ᵥ planarLift frame coeff) ^ 2
      + (D.atom (pole.succAbove b) ⬝ᵥ planarLift frame coeff) ^ 2) * hsq
  have hliftPerp : ∀ coeff : Fin 2 → ℝ, planarLift frame coeff ⬝ᵥ D.atom pole = 0 := by
    intro coeff
    rw [planarLift, add_dotProduct, smul_dotProduct, smul_dotProduct,
      dotProduct_comm (frame 0), dotProduct_comm (frame 1), hpoleFlat 0, hpoleFlat 1]
    simp
  constructor
  · intro hdom p hp
    have hpsd := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hdom).2 (fun j => p ⬝ᵥ frame j)
    rw [star_trivial, hform, ← hspan p hp] at hpsd
    linarith
  · intro hcover
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
      ⟨isHermitian_of_transpose_eq (subsetSum_sub_one_transpose E _), fun coeff => ?_⟩
    rw [star_trivial, hform]
    have := hcover (planarLift frame coeff) (hliftPerp coeff)
    linarith

/-! ## 4. The rank-two dichotomy at a pole -/

/-- **A TIE OR A STRICT PAIR.**  Rank-two GTZ gives the planar design a
dominating pair.  Either some pair is strict, or the planar design is a
rank-two tie. -/
theorem polarPlanarDesign_isTie_or_exists_posDef (D : WeightedDesign (m + 1) 3)
    (pole : Fin (m + 1)) (frame : Fin 2 → Fin 3 → ℝ) (hslack : 0 < 1 - D.weight pole)
    (horthonormal : ∀ i j : Fin 2, frame i ⬝ᵥ frame j = if i = j then 1 else 0)
    (hpoleFlat : ∀ j, D.atom pole ⬝ᵥ frame j = 0) :
    IsTie (polarPlanarDesign D pole frame hslack horthonormal hpoleFlat)
      ∨ ∃ C : Finset (Fin m), C.card = 2
          ∧ (subsetSum (polarPlanarDesign D pole frame hslack horthonormal hpoleFlat) C
              - 1).PosDef := by
  by_cases hstrict : ∃ C : Finset (Fin m), C.card = 2
      ∧ (subsetSum (polarPlanarDesign D pole frame hslack horthonormal hpoleFlat) C
          - 1).PosDef
  · exact Or.inr hstrict
  · left
    refine ⟨gtz_rank_two m _, fun C hcard hpd => hstrict ⟨C, hcard, hpd⟩⟩

/-- **THE TIE BRANCH IS ALL-HEAVY IN THE PLANE.**  If the planar design at the
pole is a rank-two tie, every other atom has planar length above
`1/sqrt (1 - t_e)`: `l_e < (1 - t_e) * crossNormSq g_a g_e`. -/
theorem leverage_lt_of_polarPlanarDesign_isTie (D : WeightedDesign (m + 1) 3)
    (pole : Fin (m + 1)) (frame : Fin 2 → Fin 3 → ℝ) (hslack : 0 < 1 - D.weight pole)
    (horthonormal : ∀ i j : Fin 2, frame i ⬝ᵥ frame j = if i = j then 1 else 0)
    (hpoleFlat : ∀ j, D.atom pole ⬝ᵥ frame j = 0)
    (hspan : ∀ p : Fin 3 → ℝ, p ⬝ᵥ D.atom pole = 0 →
      p = planarLift frame (fun j => p ⬝ᵥ frame j))
    (hm : 2 ≤ m) (hpolePos : 0 < leverageOf (D.atom pole))
    (htie : IsTie (polarPlanarDesign D pole frame hslack horthonormal hpoleFlat))
    (i : Fin m) :
    leverageOf (D.atom pole)
      < (1 - D.weight pole) * crossNormSq (D.atom (pole.succAbove i)) (D.atom pole) := by
  have hheavy := one_lt_leverage_of_isTie_rankTwo _ hm htie i
  have hsq : Real.sqrt (1 - D.weight pole) ^ 2 = 1 - D.weight pole := Real.sq_sqrt hslack.le
  have hlev : leverageOf ((polarPlanarDesign D pole frame hslack horthonormal hpoleFlat).atom i)
      = (1 - D.weight pole)
        * ((D.atom (pole.succAbove i) ⬝ᵥ frame 0) ^ 2
          + (D.atom (pole.succAbove i) ⬝ᵥ frame 1) ^ 2) := by
    simp only [polarPlanarDesign, leverageOf, Fin.sum_univ_two]
    linear_combination ((D.atom (pole.succAbove i) ⬝ᵥ frame 0) ^ 2
      + (D.atom (pole.succAbove i) ⬝ᵥ frame 1) ^ 2) * hsq
  have hcross := sum_sq_frame_reading_mul_leverage_eq_crossNormSq frame (D.atom pole)
    horthonormal hpoleFlat hspan (D.atom (pole.succAbove i))
  rw [dotProduct_self_eq_leverage] at hcross
  rw [hlev] at hheavy
  nlinarith [hheavy, hcross, hpolePos, hslack]

/-! ## 5. The Householder instance -/

/-- The unit normal of a long pole. -/
noncomputable def poleUnitNormal (D : WeightedDesign (m + 1) 3) (pole : Fin (m + 1)) :
    Fin 3 → ℝ :=
  (Real.sqrt (D.atom pole ⬝ᵥ D.atom pole))⁻¹ • D.atom pole

/-- The Householder frame of the plane of a pole. -/
noncomputable def poleFrame (D : WeightedDesign (m + 1) 3) (pole : Fin (m + 1)) :
    Fin 2 → Fin 3 → ℝ :=
  householderFrame (rank := 3) (by norm_num) (poleUnitNormal D pole)

theorem poleFrame_orthonormal (D : WeightedDesign (m + 1) 3) (pole : Fin (m + 1))
    (i j : Fin 2) : poleFrame D pole i ⬝ᵥ poleFrame D pole j = if i = j then 1 else 0 :=
  householderFrame_orthonormal (rank := 3) (by norm_num) (poleUnitNormal D pole) i j

theorem poleUnitNormal_unit (D : WeightedDesign (m + 1) 3) {pole : Fin (m + 1)}
    (hlong : 1 < D.atom pole ⬝ᵥ D.atom pole) :
    poleUnitNormal D pole ⬝ᵥ poleUnitNormal D pole = 1 :=
  unit_of_ne_zero (D.atom pole) (atom_ne_zero_of_one_lt_selfDotProduct D hlong)

theorem poleFrame_flat (D : WeightedDesign (m + 1) 3) {pole : Fin (m + 1)}
    (hlong : 1 < D.atom pole ⬝ᵥ D.atom pole) (j : Fin 2) :
    D.atom pole ⬝ᵥ poleFrame D pole j = 0 := by
  have hread := householderFrame_dotProduct_normal (rank := 3) (by norm_num)
    (poleUnitNormal_unit D hlong) j
  rw [poleUnitNormal, dotProduct_smul, smul_eq_mul] at hread
  have hrootPos : 0 < Real.sqrt (D.atom pole ⬝ᵥ D.atom pole) :=
    Real.sqrt_pos.mpr (by linarith)
  rcases mul_eq_zero.mp hread with hinv | hdot
  · exact absurd hinv (by positivity)
  · rw [dotProduct_comm]
    exact hdot

theorem poleFrame_span (D : WeightedDesign (m + 1) 3) {pole : Fin (m + 1)}
    (hlong : 1 < D.atom pole ⬝ᵥ D.atom pole) (p : Fin 3 → ℝ) (hp : p ⬝ᵥ D.atom pole = 0) :
    p = planarLift (poleFrame D pole) (fun j => p ⬝ᵥ poleFrame D pole j) := by
  have hperp : p ⬝ᵥ poleUnitNormal D pole = 0 := by
    rw [poleUnitNormal, dotProduct_smul, hp, smul_zero]
  have hexp := householderFrame_spans (rank := 3) (by norm_num) (poleUnitNormal_unit D hlong) hperp
  rw [planarLift]
  conv_lhs => rw [hexp]
  change ∑ index : Fin 2, (p ⬝ᵥ householderFrame (rank := 3) (by norm_num)
      (poleUnitNormal D pole) index) • householderFrame (rank := 3) (by norm_num)
      (poleUnitNormal D pole) index = _
  rw [Fin.sum_univ_two]
  rfl

/-- **THE PLANAR DESIGN AT A LONG POLE**, with the Householder frame. -/
noncomputable def polarPlanarDesignAt (D : WeightedDesign (m + 1) 3) {pole : Fin (m + 1)}
    (hlong : 1 < D.atom pole ⬝ᵥ D.atom pole) : WeightedDesign m 2 :=
  polarPlanarDesign D pole (poleFrame D pole)
    (by linarith [weight_lt_one_of_one_lt_selfDotProduct D hlong])
    (poleFrame_orthonormal D pole) (poleFrame_flat D hlong)

/-- **DOMINATION AT A LONG POLE, EXACTLY.** -/
theorem dominates_polarPlanarDesignAt_iff (D : WeightedDesign (m + 1) 3) {pole : Fin (m + 1)}
    (hlong : 1 < D.atom pole ⬝ᵥ D.atom pole) {a b : Fin m} (hab : a ≠ b) :
    Dominates (polarPlanarDesignAt D hlong) {a, b}
      ↔ ∀ p : Fin 3 → ℝ, p ⬝ᵥ D.atom pole = 0 →
          p ⬝ᵥ p ≤ (1 - D.weight pole)
            * ((D.atom (pole.succAbove a) ⬝ᵥ p) ^ 2 + (D.atom (pole.succAbove b) ⬝ᵥ p) ^ 2) :=
  dominates_polarPlanarDesign_iff D pole (poleFrame D pole) _ (poleFrame_orthonormal D pole)
    (poleFrame_flat D hlong) (poleFrame_span D hlong) hab

/-- **THE DICHOTOMY AT A LONG POLE.** -/
theorem polarPlanarDesignAt_isTie_or_exists_posDef (D : WeightedDesign (m + 1) 3)
    {pole : Fin (m + 1)} (hlong : 1 < D.atom pole ⬝ᵥ D.atom pole) :
    IsTie (polarPlanarDesignAt D hlong)
      ∨ ∃ C : Finset (Fin m), C.card = 2 ∧ (subsetSum (polarPlanarDesignAt D hlong) C - 1).PosDef :=
  polarPlanarDesign_isTie_or_exists_posDef D pole (poleFrame D pole) _
    (poleFrame_orthonormal D pole) (poleFrame_flat D hlong)

/-- **THE TIE BRANCH AT A LONG POLE.**  Every other atom has
`l_e < (1 - t_e) * crossNormSq g_a g_e`. -/
theorem leverage_lt_of_polarPlanarDesignAt_isTie (D : WeightedDesign (m + 1) 3)
    {pole : Fin (m + 1)} (hlong : 1 < D.atom pole ⬝ᵥ D.atom pole) (hm : 2 ≤ m)
    (htie : IsTie (polarPlanarDesignAt D hlong)) (i : Fin m) :
    leverageOf (D.atom pole)
      < (1 - D.weight pole) * crossNormSq (D.atom (pole.succAbove i)) (D.atom pole) :=
  leverage_lt_of_polarPlanarDesign_isTie D pole (poleFrame D pole) _
    (poleFrame_orthonormal D pole) (poleFrame_flat D hlong) (poleFrame_span D hlong) hm
    (by rw [← dotProduct_self_eq_leverage]; linarith) htie i

end Gtz
