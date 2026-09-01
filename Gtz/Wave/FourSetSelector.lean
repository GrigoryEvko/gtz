/-
# The four-set law: the selected triple dominates its own Parseval block

Four atoms `U = {a, b, c, d}` of a rank-three design carry the Parseval block
`N_U = Σ_{x∈U} t_x g_x g_xᵀ` and the weight `τ_U = Σ_{x∈U} t_x`.  Each triple
`T ⊂ U` carries the volume mass `p_T = t_T [T]²` and the selector value
`p_T / t(T)`, its mass over its weight.  The law: the triple `T` of the largest
selector value satisfies `τ_U S_T ⪰ N_U`, and strictly so unless the weighted
average of the four selector values reaches the value at `T`.

The proof is Cramer plus Cauchy–Schwarz.  For a probe `w` with readings
`u_x = g_x ⬝ w`, the form of `τ_U S_T − N_U` is `Σ_{x∈T} (τ_U − t_x) u_x² −
t_d u_d²`.  Cramer writes `[T] u_d` through the readings of `T`, and a weighted
Cauchy–Schwarz bound turns the criterion into the weighted average of the four
selector values against the value at `T`.

At a `(6,3)` tie the block of the complement of a pair `{e, f}` is
`1 − t_e A_e − t_f A_f` and its weight is `1 − t_e − t_f`.  The selected triple
is refused at a tie, and its failing probe over-reads the pair:
`t_e u_e² + t_f u_f² ≥ (t_e + t_f) |w|²`.  At a primitive tie every pair has
such a triple, because no four atoms are coplanar.
-/
import Gtz.Reduction.Deflation
import Gtz.Reduction.PolarCrossWitness
import Gtz.Design.MarginTransfer
import Gtz.Ties.RankTwoTripleGapSplit
import Gtz.Wave.PrimitiveTiePackage
import Gtz.Wave.KOneWedgeCeiling
import Gtz.Design.RigidityBridge
import Gtz.Wave.SelfDualCocircuitExchange

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

open Matrix Finset

variable {m : ℕ}

/-! ## 1. The volume mass, the selector value, the block and the weight -/

/-- The volume mass `t_x t_y t_z [xyz]²` of a triple. -/
noncomputable def volumeMass (D : WeightedDesign m 3) (x y z : Fin m) : ℝ :=
  D.weight x * D.weight y * D.weight z * atomBracket D x y z ^ 2

/-- The weight `t_x + t_y + t_z` of a triple. -/
noncomputable def tripleWeightSum (D : WeightedDesign m 3) (x y z : Fin m) : ℝ :=
  D.weight x + D.weight y + D.weight z

/-- The selector value of a triple: its volume mass over its weight. -/
noncomputable def selectorValue (D : WeightedDesign m 3) (x y z : Fin m) : ℝ :=
  volumeMass D x y z / tripleWeightSum D x y z

/-- The Parseval block `Σ_{x∈U} t_x g_x g_xᵀ` of four atoms. -/
noncomputable def fourBlock (D : WeightedDesign m 3) (a b c d : Fin m) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  D.weight a • atomMatrix (D.atom a) + D.weight b • atomMatrix (D.atom b)
    + D.weight c • atomMatrix (D.atom c) + D.weight d • atomMatrix (D.atom d)

/-- The weight `Σ_{x∈U} t_x` of four atoms. -/
noncomputable def fourWeight (D : WeightedDesign m 3) (a b c d : Fin m) : ℝ :=
  D.weight a + D.weight b + D.weight c + D.weight d

theorem tripleWeightSum_pos (D : WeightedDesign m 3) (x y z : Fin m) :
    0 < tripleWeightSum D x y z := by
  unfold tripleWeightSum
  have := D.weight_pos x
  have := D.weight_pos y
  have := D.weight_pos z
  linarith

theorem volumeMass_nonneg (D : WeightedDesign m 3) (x y z : Fin m) :
    0 ≤ volumeMass D x y z := by
  unfold volumeMass
  have := D.weight_pos x
  have := D.weight_pos y
  have := D.weight_pos z
  positivity

theorem selectorValue_nonneg (D : WeightedDesign m 3) (x y z : Fin m) :
    0 ≤ selectorValue D x y z :=
  div_nonneg (volumeMass_nonneg D x y z) (tripleWeightSum_pos D x y z).le

/-- An independent triple has a positive selector value. -/
theorem selectorValue_pos_of_atomBracket_ne_zero (D : WeightedDesign m 3) {x y z : Fin m}
    (h : atomBracket D x y z ≠ 0) : 0 < selectorValue D x y z := by
  unfold selectorValue volumeMass
  refine div_pos ?_ (tripleWeightSum_pos D x y z)
  have hsq : 0 < atomBracket D x y z ^ 2 :=
    lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 h))
  exact mul_pos (mul_pos (mul_pos (D.weight_pos x) (D.weight_pos y)) (D.weight_pos z)) hsq

/-- A triple with a positive selector value is independent. -/
theorem atomBracket_ne_zero_of_selectorValue_pos (D : WeightedDesign m 3) {x y z : Fin m}
    (hpos : 0 < selectorValue D x y z) : atomBracket D x y z ≠ 0 := by
  intro h0
  have hzero : selectorValue D x y z = 0 := by
    unfold selectorValue volumeMass
    rw [h0]
    simp
  linarith

/-! ### A permutation of the triple keeps the selector value -/

theorem volumeMass_swapLeft (D : WeightedDesign m 3) (x y z : Fin m) :
    volumeMass D x y z = volumeMass D y x z := by
  unfold volumeMass atomBracket
  rw [tripleBracket_swapLeft (D.atom x)]
  ring

theorem volumeMass_swapRight (D : WeightedDesign m 3) (x y z : Fin m) :
    volumeMass D x y z = volumeMass D x z y := by
  unfold volumeMass atomBracket
  rw [tripleBracket_swapRight (D.atom x)]
  ring

theorem selectorValue_swapLeft (D : WeightedDesign m 3) (x y z : Fin m) :
    selectorValue D x y z = selectorValue D y x z := by
  unfold selectorValue tripleWeightSum
  rw [volumeMass_swapLeft D x y z, add_comm (D.weight x) (D.weight y)]

theorem selectorValue_swapRight (D : WeightedDesign m 3) (x y z : Fin m) :
    selectorValue D x y z = selectorValue D x z y := by
  unfold selectorValue tripleWeightSum
  rw [volumeMass_swapRight D x y z, add_right_comm (D.weight x) (D.weight y) (D.weight z)]

theorem selectorValue_cycle (D : WeightedDesign m 3) (x y z : Fin m) :
    selectorValue D x y z = selectorValue D y z x := by
  rw [selectorValue_swapLeft D x y z, selectorValue_swapRight D y x z]

/-! ## 2. The weighted Cauchy–Schwarz step -/

/-- **THE WEIGHTED CAUCHY–SCHWARZ STEP, WITHOUT DENOMINATORS.**  Three
readings `u`, three positive weights `l`, three coefficients `B` and a Cramer
relation `K u_d = B_a u_a − B_b u_b + B_c u_c`.  If the cleared coefficient
energy `t_d Σ_x B_x² Π_{y≠x} l_y` is at most `K² l_a l_b l_c`, the weighted
square `t_d u_d²` is at most the weighted energy of the readings. -/
theorem weightedSquare_le_of_cramer {la lb lc td K ua ub uc ud Ba Bb Bc : ℝ}
    (hla : 0 < la) (hlb : 0 < lb) (hlc : 0 < lc) (htd : 0 ≤ td) (hK : K ≠ 0)
    (hbound : td * (Ba ^ 2 * lb * lc + Bb ^ 2 * la * lc + Bc ^ 2 * la * lb)
      ≤ K ^ 2 * la * lb * lc)
    (hcramer : Ba * ua - Bb * ub + Bc * uc - K * ud = 0) :
    td * ud ^ 2 ≤ la * ua ^ 2 + lb * ub ^ 2 + lc * uc ^ 2 := by
  have hq : 0 ≤ la * ua ^ 2 + lb * ub ^ 2 + lc * uc ^ 2 := by positivity
  have hKud : K * ud = Ba * ua - Bb * ub + Bc * uc := by linarith
  have hcs : la * lb * lc * (Ba * ua - Bb * ub + Bc * uc) ^ 2
      ≤ (Ba ^ 2 * lb * lc + Bb ^ 2 * la * lc + Bc ^ 2 * la * lb)
          * (la * ua ^ 2 + lb * ub ^ 2 + lc * uc ^ 2) := by
    have hid : (Ba ^ 2 * lb * lc + Bb ^ 2 * la * lc + Bc ^ 2 * la * lb)
          * (la * ua ^ 2 + lb * ub ^ 2 + lc * uc ^ 2)
        - la * lb * lc * (Ba * ua - Bb * ub + Bc * uc) ^ 2
        = lc * (Ba * lb * ub + Bb * la * ua) ^ 2 + lb * (Ba * lc * uc - Bc * la * ua) ^ 2
          + la * (Bb * lc * uc + Bc * lb * ub) ^ 2 := by ring
    have hnn : 0 ≤ lc * (Ba * lb * ub + Bb * la * ua) ^ 2
        + lb * (Ba * lc * uc - Bc * la * ua) ^ 2 + la * (Bb * lc * uc + Bc * lb * ub) ^ 2 := by
      positivity
    linarith
  have hmain : (K ^ 2 * la * lb * lc) * (td * ud ^ 2)
      ≤ (K ^ 2 * la * lb * lc) * (la * ua ^ 2 + lb * ub ^ 2 + lc * uc ^ 2) := by
    calc (K ^ 2 * la * lb * lc) * (td * ud ^ 2) = td * (la * lb * lc * (K * ud) ^ 2) := by ring
      _ = td * (la * lb * lc * (Ba * ua - Bb * ub + Bc * uc) ^ 2) := by rw [hKud]
      _ ≤ td * ((Ba ^ 2 * lb * lc + Bb ^ 2 * la * lc + Bc ^ 2 * la * lb)
            * (la * ua ^ 2 + lb * ub ^ 2 + lc * uc ^ 2)) := mul_le_mul_of_nonneg_left hcs htd
      _ = (td * (Ba ^ 2 * lb * lc + Bb ^ 2 * la * lc + Bc ^ 2 * la * lb))
            * (la * ua ^ 2 + lb * ub ^ 2 + lc * uc ^ 2) := by ring
      _ ≤ (K ^ 2 * la * lb * lc) * (la * ua ^ 2 + lb * ub ^ 2 + lc * uc ^ 2) :=
          mul_le_mul_of_nonneg_right hbound hq
  have hpos : 0 < K ^ 2 * la * lb * lc := by
    have : 0 < K ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hK))
    positivity
  exact le_of_mul_le_mul_left hmain hpos

/-- The strict form of the weighted Cauchy–Schwarz step. -/
theorem weightedSquare_lt_of_cramer {la lb lc td K ua ub uc ud Ba Bb Bc : ℝ}
    (hla : 0 < la) (hlb : 0 < lb) (hlc : 0 < lc) (htd : 0 ≤ td) (hK : K ≠ 0)
    (hbound : td * (Ba ^ 2 * lb * lc + Bb ^ 2 * la * lc + Bc ^ 2 * la * lb)
      < K ^ 2 * la * lb * lc)
    (hcramer : Ba * ua - Bb * ub + Bc * uc - K * ud = 0)
    (hq : 0 < la * ua ^ 2 + lb * ub ^ 2 + lc * uc ^ 2) :
    td * ud ^ 2 < la * ua ^ 2 + lb * ub ^ 2 + lc * uc ^ 2 := by
  have hKud : K * ud = Ba * ua - Bb * ub + Bc * uc := by linarith
  have hcs : la * lb * lc * (Ba * ua - Bb * ub + Bc * uc) ^ 2
      ≤ (Ba ^ 2 * lb * lc + Bb ^ 2 * la * lc + Bc ^ 2 * la * lb)
          * (la * ua ^ 2 + lb * ub ^ 2 + lc * uc ^ 2) := by
    have hid : (Ba ^ 2 * lb * lc + Bb ^ 2 * la * lc + Bc ^ 2 * la * lb)
          * (la * ua ^ 2 + lb * ub ^ 2 + lc * uc ^ 2)
        - la * lb * lc * (Ba * ua - Bb * ub + Bc * uc) ^ 2
        = lc * (Ba * lb * ub + Bb * la * ua) ^ 2 + lb * (Ba * lc * uc - Bc * la * ua) ^ 2
          + la * (Bb * lc * uc + Bc * lb * ub) ^ 2 := by ring
    have hnn : 0 ≤ lc * (Ba * lb * ub + Bb * la * ua) ^ 2
        + lb * (Ba * lc * uc - Bc * la * ua) ^ 2 + la * (Bb * lc * uc + Bc * lb * ub) ^ 2 := by
      positivity
    linarith
  have hmain : (K ^ 2 * la * lb * lc) * (td * ud ^ 2)
      < (K ^ 2 * la * lb * lc) * (la * ua ^ 2 + lb * ub ^ 2 + lc * uc ^ 2) := by
    calc (K ^ 2 * la * lb * lc) * (td * ud ^ 2) = td * (la * lb * lc * (K * ud) ^ 2) := by ring
      _ = td * (la * lb * lc * (Ba * ua - Bb * ub + Bc * uc) ^ 2) := by rw [hKud]
      _ ≤ td * ((Ba ^ 2 * lb * lc + Bb ^ 2 * la * lc + Bc ^ 2 * la * lb)
            * (la * ua ^ 2 + lb * ub ^ 2 + lc * uc ^ 2)) := mul_le_mul_of_nonneg_left hcs htd
      _ = (td * (Ba ^ 2 * lb * lc + Bb ^ 2 * la * lc + Bc ^ 2 * la * lb))
            * (la * ua ^ 2 + lb * ub ^ 2 + lc * uc ^ 2) := by ring
      _ < (K ^ 2 * la * lb * lc) * (la * ua ^ 2 + lb * ub ^ 2 + lc * uc ^ 2) :=
          mul_lt_mul_of_pos_right hbound hq
  have hpos : 0 < K ^ 2 * la * lb * lc := by
    have : 0 < K ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hK))
    positivity
  exact lt_of_mul_lt_mul_left hmain hpos.le

/-! ## 3. The scaled gap of a triple inside a four-set -/

theorem fourBlock_transpose (D : WeightedDesign m 3) (a b c d : Fin m) :
    (fourBlock D a b c d)ᵀ = fourBlock D a b c d := by
  have hT : ∀ g : Fin 3 → ℝ, (atomMatrix g)ᵀ = atomMatrix g := fun g =>
    transpose_eq_of_isHermitian (posSemidef_atomMatrix g).1
  unfold fourBlock
  simp only [Matrix.transpose_add, Matrix.transpose_smul, hT]

theorem scaledGap_transpose (D : WeightedDesign m 3) (T : Finset (Fin m)) (a b c d : Fin m) :
    (fourWeight D a b c d • subsetSum D T - fourBlock D a b c d)ᵀ
      = fourWeight D a b c d • subsetSum D T - fourBlock D a b c d := by
  rw [Matrix.transpose_sub, Matrix.transpose_smul, subsetSum_transpose, fourBlock_transpose]

/-- The form of the scaled gap at a probe: the scaled energy of the triple
minus the weighted energy of the four atoms. -/
theorem scaledGap_form (D : WeightedDesign m 3) {a b c : Fin m} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (d : Fin m) (w : Fin 3 → ℝ) :
    w ⬝ᵥ ((fourWeight D a b c d • subsetSum D {a, b, c} - fourBlock D a b c d) *ᵥ w)
      = fourWeight D a b c d
          * ((D.atom a ⬝ᵥ w) ^ 2 + (D.atom b ⬝ᵥ w) ^ 2 + (D.atom c ⬝ᵥ w) ^ 2)
        - (D.weight a * (D.atom a ⬝ᵥ w) ^ 2 + D.weight b * (D.atom b ⬝ᵥ w) ^ 2
            + D.weight c * (D.atom c ⬝ᵥ w) ^ 2 + D.weight d * (D.atom d ⬝ᵥ w) ^ 2) := by
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    subsetSum_triple_of_ne D hab hac hbc]
  unfold fourBlock
  simp only [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul, atom_form_eq_sq]

/-- The weighted energy of the readings of an independent triple is positive at
a nonzero probe. -/
theorem readingEnergy_pos_of_ne_zero (D : WeightedDesign m 3) {a b c : Fin m}
    (habc : atomBracket D a b c ≠ 0) {la lb lc : ℝ} (hla : 0 < la) (hlb : 0 < lb)
    (hlc : 0 < lc) {w : Fin 3 → ℝ} (hw : w ≠ 0) :
    0 < la * (D.atom a ⬝ᵥ w) ^ 2 + lb * (D.atom b ⬝ᵥ w) ^ 2 + lc * (D.atom c ⬝ᵥ w) ^ 2 := by
  by_contra hle
  push Not at hle
  have h1 : 0 ≤ la * (D.atom a ⬝ᵥ w) ^ 2 := by positivity
  have h2 : 0 ≤ lb * (D.atom b ⬝ᵥ w) ^ 2 := by positivity
  have h3 : 0 ≤ lc * (D.atom c ⬝ᵥ w) ^ 2 := by positivity
  have hua : D.atom a ⬝ᵥ w = 0 := by
    have : la * (D.atom a ⬝ᵥ w) ^ 2 = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hla.ne'
    · exact pow_eq_zero_iff (by norm_num) |>.mp h
  have hub : D.atom b ⬝ᵥ w = 0 := by
    have : lb * (D.atom b ⬝ᵥ w) ^ 2 = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hlb.ne'
    · exact pow_eq_zero_iff (by norm_num) |>.mp h
  have huc : D.atom c ⬝ᵥ w = 0 := by
    have : lc * (D.atom c ⬝ᵥ w) ^ 2 = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hlc.ne'
    · exact pow_eq_zero_iff (by norm_num) |>.mp h
  have hcr := tripleBracket_cramer_dot (D.atom a) (D.atom b) (D.atom c) w w
  rw [hua, hub, huc] at hcr
  have hww : atomBracket D a b c * (w ⬝ᵥ w) = 0 := by
    unfold atomBracket
    linarith
  rcases mul_eq_zero.mp hww with h | h
  · exact habc h
  · exact hw (eq_zero_of_dotProduct_self_eq_zero h)

/-! ## 3a. The criterion, cleared of its denominators -/

/-- The four selector values with their denominators cleared. -/
theorem selectorValue_mul_tripleWeightSum (D : WeightedDesign m 3) (x y z : Fin m) :
    selectorValue D x y z * (D.weight x + D.weight y + D.weight z)
      = D.weight x * D.weight y * D.weight z * atomBracket D x y z ^ 2 := by
  unfold selectorValue tripleWeightSum volumeMass
  exact div_mul_cancel₀ _ (tripleWeightSum_pos D x y z).ne'

/-- The cleared coefficient energy, as the weighted average times the three
triple weights. -/
theorem fourSet_cleared_left (D : WeightedDesign m 3) (a b c d : Fin m) :
    (D.weight a * D.weight b * D.weight c)
      * (D.weight d * (atomBracket D b c d ^ 2 * (D.weight a + D.weight c + D.weight d)
            * (D.weight a + D.weight b + D.weight d)
          + atomBracket D a c d ^ 2 * (D.weight b + D.weight c + D.weight d)
            * (D.weight a + D.weight b + D.weight d)
          + atomBracket D a b d ^ 2 * (D.weight b + D.weight c + D.weight d)
            * (D.weight a + D.weight c + D.weight d)))
      = (D.weight b + D.weight c + D.weight d) * (D.weight a + D.weight c + D.weight d)
          * (D.weight a + D.weight b + D.weight d)
        * (D.weight a * selectorValue D b c d + D.weight b * selectorValue D a c d
            + D.weight c * selectorValue D a b d) := by
  have ea := selectorValue_mul_tripleWeightSum D b c d
  have eb := selectorValue_mul_tripleWeightSum D a c d
  have ec := selectorValue_mul_tripleWeightSum D a b d
  linear_combination
    (-(D.weight a * (D.weight a + D.weight c + D.weight d)
        * (D.weight a + D.weight b + D.weight d))) * ea
    - (D.weight b * (D.weight b + D.weight c + D.weight d)
        * (D.weight a + D.weight b + D.weight d)) * eb
    - (D.weight c * (D.weight b + D.weight c + D.weight d)
        * (D.weight a + D.weight c + D.weight d)) * ec

/-- The cleared bracket energy of the selected triple, as its weight times its
selector value times the three triple weights. -/
theorem fourSet_cleared_right (D : WeightedDesign m 3) (a b c d : Fin m) :
    (D.weight a * D.weight b * D.weight c)
      * (atomBracket D a b c ^ 2 * (D.weight b + D.weight c + D.weight d)
          * (D.weight a + D.weight c + D.weight d) * (D.weight a + D.weight b + D.weight d))
      = (D.weight b + D.weight c + D.weight d) * (D.weight a + D.weight c + D.weight d)
          * (D.weight a + D.weight b + D.weight d)
        * ((D.weight a + D.weight b + D.weight c) * selectorValue D a b c) := by
  have ed := selectorValue_mul_tripleWeightSum D a b c
  linear_combination
    (-((D.weight b + D.weight c + D.weight d) * (D.weight a + D.weight c + D.weight d)
        * (D.weight a + D.weight b + D.weight d))) * ed

/-- **THE CRITERION, CLEARED.**  The weighted-average inequality of the four
selector values is the cleared coefficient bound of the Cauchy–Schwarz step. -/
theorem fourSet_average_le_iff_cleared (D : WeightedDesign m 3) (a b c d : Fin m) :
    (D.weight a * selectorValue D b c d + D.weight b * selectorValue D a c d
        + D.weight c * selectorValue D a b d
      ≤ (D.weight a + D.weight b + D.weight c) * selectorValue D a b c)
    ↔ D.weight d * (atomBracket D b c d ^ 2 * (D.weight a + D.weight c + D.weight d)
            * (D.weight a + D.weight b + D.weight d)
          + atomBracket D a c d ^ 2 * (D.weight b + D.weight c + D.weight d)
            * (D.weight a + D.weight b + D.weight d)
          + atomBracket D a b d ^ 2 * (D.weight b + D.weight c + D.weight d)
            * (D.weight a + D.weight c + D.weight d))
      ≤ atomBracket D a b c ^ 2 * (D.weight b + D.weight c + D.weight d)
          * (D.weight a + D.weight c + D.weight d) * (D.weight a + D.weight b + D.weight d) := by
  have hta := D.weight_pos a
  have htb := D.weight_pos b
  have htc := D.weight_pos c
  have htd := D.weight_pos d
  have hL := fourSet_cleared_left D a b c d
  have hR := fourSet_cleared_right D a b c d
  have hlll : 0 < (D.weight b + D.weight c + D.weight d) * (D.weight a + D.weight c + D.weight d)
      * (D.weight a + D.weight b + D.weight d) := by positivity
  have httt : 0 < D.weight a * D.weight b * D.weight c := by positivity
  constructor
  · intro h
    have hmul := mul_le_mul_of_nonneg_left h hlll.le
    rw [← hL, ← hR] at hmul
    exact le_of_mul_le_mul_left hmul httt
  · intro h
    have hmul := mul_le_mul_of_nonneg_left h httt.le
    rw [hL, hR] at hmul
    exact le_of_mul_le_mul_left hmul hlll

/-- The strict form of the cleared criterion. -/
theorem fourSet_average_lt_iff_cleared (D : WeightedDesign m 3) (a b c d : Fin m) :
    (D.weight a * selectorValue D b c d + D.weight b * selectorValue D a c d
        + D.weight c * selectorValue D a b d
      < (D.weight a + D.weight b + D.weight c) * selectorValue D a b c)
    ↔ D.weight d * (atomBracket D b c d ^ 2 * (D.weight a + D.weight c + D.weight d)
            * (D.weight a + D.weight b + D.weight d)
          + atomBracket D a c d ^ 2 * (D.weight b + D.weight c + D.weight d)
            * (D.weight a + D.weight b + D.weight d)
          + atomBracket D a b d ^ 2 * (D.weight b + D.weight c + D.weight d)
            * (D.weight a + D.weight c + D.weight d))
      < atomBracket D a b c ^ 2 * (D.weight b + D.weight c + D.weight d)
          * (D.weight a + D.weight c + D.weight d) * (D.weight a + D.weight b + D.weight d) := by
  have hta := D.weight_pos a
  have htb := D.weight_pos b
  have htc := D.weight_pos c
  have htd := D.weight_pos d
  have hL := fourSet_cleared_left D a b c d
  have hR := fourSet_cleared_right D a b c d
  have hlll : 0 < (D.weight b + D.weight c + D.weight d) * (D.weight a + D.weight c + D.weight d)
      * (D.weight a + D.weight b + D.weight d) := by positivity
  have httt : 0 < D.weight a * D.weight b * D.weight c := by positivity
  constructor
  · intro h
    have hmul := mul_lt_mul_of_pos_left h hlll
    rw [← hL, ← hR] at hmul
    exact lt_of_mul_lt_mul_left hmul httt.le
  · intro h
    have hmul := mul_lt_mul_of_pos_left h httt
    rw [hL, hR] at hmul
    exact lt_of_mul_lt_mul_left hmul hlll.le

/-- **THE FOUR-SET LAW, SUM FORM.**  Inside the four-set `{a, b, c, d}`, if the
weighted average of the selector values of the three triples through `d` is at
most the weight of `{a, b, c}` times its selector value, then
`τ_U S_{abc} ⪰ N_U`. -/
theorem fourSet_scaledGap_posSemidef_of_average_le (D : WeightedDesign m 3) {a b c d : Fin m}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (habc : atomBracket D a b c ≠ 0)
    (havg : D.weight a * selectorValue D b c d + D.weight b * selectorValue D a c d
      + D.weight c * selectorValue D a b d
      ≤ (D.weight a + D.weight b + D.weight c) * selectorValue D a b c) :
    (fourWeight D a b c d • subsetSum D {a, b, c} - fourBlock D a b c d).PosSemidef := by
  have hta := D.weight_pos a
  have htb := D.weight_pos b
  have htc := D.weight_pos c
  have htd := D.weight_pos d
  have hla : 0 < D.weight b + D.weight c + D.weight d := by linarith
  have hlb : 0 < D.weight a + D.weight c + D.weight d := by linarith
  have hlc : 0 < D.weight a + D.weight b + D.weight d := by linarith
  have hcoef := (fourSet_average_le_iff_cleared D a b c d).mp havg
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨isHermitian_of_transpose_eq (scaledGap_transpose D _ a b c d), fun w => ?_⟩
  rw [star_trivial, scaledGap_form D hab hac hbc d w]
  have hcramer : atomBracket D b c d * (D.atom a ⬝ᵥ w) - atomBracket D a c d * (D.atom b ⬝ᵥ w)
      + atomBracket D a b d * (D.atom c ⬝ᵥ w) - atomBracket D a b c * (D.atom d ⬝ᵥ w) = 0 :=
    tripleBracket_cramer_dot (D.atom a) (D.atom b) (D.atom c) (D.atom d) w
  have hkey := weightedSquare_le_of_cramer hla hlb hlc htd.le habc hcoef hcramer
  have hform : fourWeight D a b c d
        * ((D.atom a ⬝ᵥ w) ^ 2 + (D.atom b ⬝ᵥ w) ^ 2 + (D.atom c ⬝ᵥ w) ^ 2)
      - (D.weight a * (D.atom a ⬝ᵥ w) ^ 2 + D.weight b * (D.atom b ⬝ᵥ w) ^ 2
          + D.weight c * (D.atom c ⬝ᵥ w) ^ 2 + D.weight d * (D.atom d ⬝ᵥ w) ^ 2)
      = ((D.weight b + D.weight c + D.weight d) * (D.atom a ⬝ᵥ w) ^ 2
          + (D.weight a + D.weight c + D.weight d) * (D.atom b ⬝ᵥ w) ^ 2
          + (D.weight a + D.weight b + D.weight d) * (D.atom c ⬝ᵥ w) ^ 2)
        - D.weight d * (D.atom d ⬝ᵥ w) ^ 2 := by
    unfold fourWeight
    ring
  linarith [hkey, hform]

/-- **THE FOUR-SET LAW, STRICT FORM.**  A strict inequality of the weighted
average against the selected triple gives a positive definite scaled gap. -/
theorem fourSet_scaledGap_posDef_of_average_lt (D : WeightedDesign m 3) {a b c d : Fin m}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (habc : atomBracket D a b c ≠ 0)
    (havg : D.weight a * selectorValue D b c d + D.weight b * selectorValue D a c d
      + D.weight c * selectorValue D a b d
      < (D.weight a + D.weight b + D.weight c) * selectorValue D a b c) :
    (fourWeight D a b c d • subsetSum D {a, b, c} - fourBlock D a b c d).PosDef := by
  have hta := D.weight_pos a
  have htb := D.weight_pos b
  have htc := D.weight_pos c
  have htd := D.weight_pos d
  have hla : 0 < D.weight b + D.weight c + D.weight d := by linarith
  have hlb : 0 < D.weight a + D.weight c + D.weight d := by linarith
  have hlc : 0 < D.weight a + D.weight b + D.weight d := by linarith
  have hcoef := (fourSet_average_lt_iff_cleared D a b c d).mp havg
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨isHermitian_of_transpose_eq (scaledGap_transpose D _ a b c d), fun w hw => ?_⟩
  rw [star_trivial, scaledGap_form D hab hac hbc d w]
  have hcramer : atomBracket D b c d * (D.atom a ⬝ᵥ w) - atomBracket D a c d * (D.atom b ⬝ᵥ w)
      + atomBracket D a b d * (D.atom c ⬝ᵥ w) - atomBracket D a b c * (D.atom d ⬝ᵥ w) = 0 :=
    tripleBracket_cramer_dot (D.atom a) (D.atom b) (D.atom c) (D.atom d) w
  have hq := readingEnergy_pos_of_ne_zero D habc hla hlb hlc hw
  have hkey := weightedSquare_lt_of_cramer hla hlb hlc htd.le habc hcoef hcramer hq
  have hform : fourWeight D a b c d
        * ((D.atom a ⬝ᵥ w) ^ 2 + (D.atom b ⬝ᵥ w) ^ 2 + (D.atom c ⬝ᵥ w) ^ 2)
      - (D.weight a * (D.atom a ⬝ᵥ w) ^ 2 + D.weight b * (D.atom b ⬝ᵥ w) ^ 2
          + D.weight c * (D.atom c ⬝ᵥ w) ^ 2 + D.weight d * (D.atom d ⬝ᵥ w) ^ 2)
      = ((D.weight b + D.weight c + D.weight d) * (D.atom a ⬝ᵥ w) ^ 2
          + (D.weight a + D.weight c + D.weight d) * (D.atom b ⬝ᵥ w) ^ 2
          + (D.weight a + D.weight b + D.weight d) * (D.atom c ⬝ᵥ w) ^ 2)
        - D.weight d * (D.atom d ⬝ᵥ w) ^ 2 := by
    unfold fourWeight
    ring
  linarith [hkey, hform]

/-- **THE FOUR-SET LAW, ARGMAX FORM.**  The triple of the largest selector
value inside a four-set dominates the scaled Parseval block of the four-set. -/
theorem fourSet_scaledGap_posSemidef_of_max (D : WeightedDesign m 3) {a b c d : Fin m}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (habc : atomBracket D a b c ≠ 0)
    (hka : selectorValue D b c d ≤ selectorValue D a b c)
    (hkb : selectorValue D a c d ≤ selectorValue D a b c)
    (hkc : selectorValue D a b d ≤ selectorValue D a b c) :
    (fourWeight D a b c d • subsetSum D {a, b, c} - fourBlock D a b c d).PosSemidef := by
  refine fourSet_scaledGap_posSemidef_of_average_le D hab hac hbc habc ?_
  have h1 := mul_le_mul_of_nonneg_left hka (D.weight_pos a).le
  have h2 := mul_le_mul_of_nonneg_left hkb (D.weight_pos b).le
  have h3 := mul_le_mul_of_nonneg_left hkc (D.weight_pos c).le
  calc D.weight a * selectorValue D b c d + D.weight b * selectorValue D a c d
        + D.weight c * selectorValue D a b d
      ≤ D.weight a * selectorValue D a b c + D.weight b * selectorValue D a b c
          + D.weight c * selectorValue D a b c := by linarith
    _ = (D.weight a + D.weight b + D.weight c) * selectorValue D a b c := by ring

/-! ## 4. The selector: one of the four triples is the argmax -/

/-- One of four real numbers is the largest, with the three comparisons. -/
theorem four_max_cases (sa sb sc sd : ℝ) :
    (sa ≤ sd ∧ sb ≤ sd ∧ sc ≤ sd) ∨ (sa ≤ sc ∧ sb ≤ sc ∧ sd ≤ sc)
      ∨ (sa ≤ sb ∧ sc ≤ sb ∧ sd ≤ sb) ∨ (sb ≤ sa ∧ sc ≤ sa ∧ sd ≤ sa) := by
  rcases le_total sa sb with h1 | h1
  · rcases le_total sc sd with h2 | h2
    · rcases le_total sb sd with h3 | h3
      · exact Or.inl ⟨by linarith, h3, h2⟩
      · exact Or.inr (Or.inr (Or.inl ⟨h1, by linarith, h3⟩))
    · rcases le_total sb sc with h3 | h3
      · exact Or.inr (Or.inl ⟨by linarith, h3, h2⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h1, h3, by linarith⟩))
  · rcases le_total sc sd with h2 | h2
    · rcases le_total sa sd with h3 | h3
      · exact Or.inl ⟨h3, by linarith, h2⟩
      · exact Or.inr (Or.inr (Or.inr ⟨h1, by linarith, h3⟩))
    · rcases le_total sa sc with h3 | h3
      · exact Or.inr (Or.inl ⟨h3, by linarith, h2⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨h1, h3, by linarith⟩))

theorem fourWeight_perm_abdc (D : WeightedDesign m 3) (a b c d : Fin m) :
    fourWeight D a b d c = fourWeight D a b c d := by
  unfold fourWeight
  ring

theorem fourWeight_perm_acdb (D : WeightedDesign m 3) (a b c d : Fin m) :
    fourWeight D a c d b = fourWeight D a b c d := by
  unfold fourWeight
  ring

theorem fourWeight_perm_bcda (D : WeightedDesign m 3) (a b c d : Fin m) :
    fourWeight D b c d a = fourWeight D a b c d := by
  unfold fourWeight
  ring

theorem fourBlock_perm_abdc (D : WeightedDesign m 3) (a b c d : Fin m) :
    fourBlock D a b d c = fourBlock D a b c d := by
  unfold fourBlock
  abel

theorem fourBlock_perm_acdb (D : WeightedDesign m 3) (a b c d : Fin m) :
    fourBlock D a c d b = fourBlock D a b c d := by
  unfold fourBlock
  abel

theorem fourBlock_perm_bcda (D : WeightedDesign m 3) (a b c d : Fin m) :
    fourBlock D b c d a = fourBlock D a b c d := by
  unfold fourBlock
  abel

/-- **THE SELECTOR.**  Four distinct atoms that are not coplanar contain a
triple whose scaled gap against the Parseval block of the four is positive
semidefinite: the triple of the largest selector value. -/
theorem exists_fourSet_scaledGap_posSemidef (D : WeightedDesign m 3) {a b c d : Fin m}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hspan : ¬ FourCoplanar D a b c d) :
    ∃ T : Finset (Fin m), T.card = 3 ∧ T ⊆ {a, b, c, d} ∧
      (fourWeight D a b c d • subsetSum D T - fourBlock D a b c d).PosSemidef := by
  classical
  have hpos : 0 < selectorValue D b c d ∨ 0 < selectorValue D a c d
      ∨ 0 < selectorValue D a b d ∨ 0 < selectorValue D a b c := by
    unfold FourCoplanar at hspan
    push Not at hspan
    by_cases h1 : atomBracket D a b c = 0
    · by_cases h2 : atomBracket D a b d = 0
      · by_cases h3 : atomBracket D a c d = 0
        · exact Or.inl (selectorValue_pos_of_atomBracket_ne_zero D (hspan h1 h2 h3))
        · exact Or.inr (Or.inl (selectorValue_pos_of_atomBracket_ne_zero D h3))
      · exact Or.inr (Or.inr (Or.inl (selectorValue_pos_of_atomBracket_ne_zero D h2)))
    · exact Or.inr (Or.inr (Or.inr (selectorValue_pos_of_atomBracket_ne_zero D h1)))
  rcases four_max_cases (selectorValue D b c d) (selectorValue D a c d) (selectorValue D a b d)
      (selectorValue D a b c) with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · -- the triple {a, b, c}
    have hmax : 0 < selectorValue D a b c := by
      rcases hpos with h | h | h | h <;> linarith
    refine ⟨{a, b, c}, Finset.card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩, ?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      tauto
    · exact fourSet_scaledGap_posSemidef_of_max D hab hac hbc
        (atomBracket_ne_zero_of_selectorValue_pos D hmax) h1 h2 h3
  · -- the triple {a, b, d}
    have hmax : 0 < selectorValue D a b d := by
      rcases hpos with h | h | h | h <;> linarith
    refine ⟨{a, b, d}, Finset.card_eq_three.mpr ⟨a, b, d, hab, had, hbd, rfl⟩, ?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      tauto
    · rw [← fourWeight_perm_abdc, ← fourBlock_perm_abdc]
      refine fourSet_scaledGap_posSemidef_of_max D hab had hbd
        (atomBracket_ne_zero_of_selectorValue_pos D hmax) ?_ ?_ ?_
      · rw [← selectorValue_swapRight D b c d]
        exact h1
      · rw [← selectorValue_swapRight D a c d]
        exact h2
      · exact h3
  · -- the triple {a, c, d}
    have hmax : 0 < selectorValue D a c d := by
      rcases hpos with h | h | h | h <;> linarith
    refine ⟨{a, c, d}, Finset.card_eq_three.mpr ⟨a, c, d, hac, had, hcd, rfl⟩, ?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      tauto
    · rw [← fourWeight_perm_acdb, ← fourBlock_perm_acdb]
      refine fourSet_scaledGap_posSemidef_of_max D hac had hcd
        (atomBracket_ne_zero_of_selectorValue_pos D hmax) ?_ ?_ ?_
      · rw [selectorValue_cycle D c d b, selectorValue_cycle D d b c]
        exact h1
      · rw [← selectorValue_swapRight D a b d]
        exact h2
      · rw [← selectorValue_swapRight D a b c]
        exact h3
  · -- the triple {b, c, d}
    have hmax : 0 < selectorValue D b c d := by
      rcases hpos with h | h | h | h <;> linarith
    refine ⟨{b, c, d}, Finset.card_eq_three.mpr ⟨b, c, d, hbc, hbd, hcd, rfl⟩, ?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      tauto
    · rw [← fourWeight_perm_bcda, ← fourBlock_perm_bcda]
      refine fourSet_scaledGap_posSemidef_of_max D hbc hbd hcd
        (atomBracket_ne_zero_of_selectorValue_pos D hmax) ?_ ?_ ?_
      · rw [selectorValue_cycle D c d a, selectorValue_cycle D d a c]
        exact h1
      · rw [selectorValue_cycle D b d a, selectorValue_cycle D d a b]
        exact h2
      · rw [selectorValue_cycle D b c a, selectorValue_cycle D c a b]
        exact h3

/-! ## 5. The complement of a pair in a `(6,3)` design -/

/-- The weight of the complement of a pair is one minus the pair weight. -/
theorem fourWeight_eq_of_compl_pair (D : WeightedDesign 6 3) {a b c d e f : Fin 6}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hef : e ≠ f) (hcompl : ({e, f} : Finset (Fin 6))ᶜ = {a, b, c, d}) :
    fourWeight D a b c d = 1 - D.weight e - D.weight f := by
  classical
  have hsplit := Finset.sum_add_sum_compl ({e, f} : Finset (Fin 6)) D.weight
  rw [D.weight_sum_one, Finset.sum_pair hef, hcompl,
    Finset.sum_insert (by simp [hab, hac, had]), Finset.sum_insert (by simp [hbc, hbd]),
    Finset.sum_pair hcd] at hsplit
  unfold fourWeight
  linarith

/-- The block of the complement of a pair is the identity minus the pair's
Parseval mass. -/
theorem fourBlock_eq_of_compl_pair (D : WeightedDesign 6 3) {a b c d e f : Fin 6}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hef : e ≠ f) (hcompl : ({e, f} : Finset (Fin 6))ᶜ = {a, b, c, d}) :
    fourBlock D a b c d
      = 1 - D.weight e • atomMatrix (D.atom e) - D.weight f • atomMatrix (D.atom f) := by
  classical
  have hsplit := Finset.sum_add_sum_compl ({e, f} : Finset (Fin 6))
    (fun x => D.weight x • atomMatrix (D.atom x))
  rw [D.isParseval, Finset.sum_pair hef, hcompl,
    Finset.sum_insert (by simp [hab, hac, had]), Finset.sum_insert (by simp [hbc, hbd]),
    Finset.sum_pair hcd] at hsplit
  unfold fourBlock
  rw [← hsplit]
  abel

/-- **THE PAIR SELECTOR AT `(6,3)`.**  For a pair `{e, f}` whose complement is
not coplanar, some triple of the complement satisfies
`(1 − t_e − t_f) S_T ⪰ 1 − t_e A_e − t_f A_f`. -/
theorem exists_pairComplement_scaledGap_posSemidef (D : WeightedDesign 6 3)
    {a b c d e f : Fin 6}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hef : e ≠ f) (hcompl : ({e, f} : Finset (Fin 6))ᶜ = {a, b, c, d})
    (hspan : ¬ FourCoplanar D a b c d) :
    ∃ T : Finset (Fin 6), T.card = 3 ∧ T ⊆ {a, b, c, d} ∧
      ((1 - D.weight e - D.weight f) • subsetSum D T
        - (1 - D.weight e • atomMatrix (D.atom e) - D.weight f • atomMatrix (D.atom f))).PosSemidef := by
  obtain ⟨T, hcard, hsub, hpsd⟩ :=
    exists_fourSet_scaledGap_posSemidef D hab hac had hbc hbd hcd hspan
  rw [fourWeight_eq_of_compl_pair D hab hac had hbc hbd hcd hef hcompl,
    fourBlock_eq_of_compl_pair D hab hac had hbc hbd hcd hef hcompl] at hpsd
  exact ⟨T, hcard, hsub, hpsd⟩

/-! ## 6. The consumer at a tie: the selected triple is refused, the pair over-reads -/

/-- The quadratic form of an unweighted atom sum. -/
theorem subsetSum_quadForm (D : WeightedDesign m 3) (T : Finset (Fin m)) (w : Fin 3 → ℝ) :
    w ⬝ᵥ (subsetSum D T *ᵥ w) = ∑ x ∈ T, (D.atom x ⬝ᵥ w) ^ 2 := by
  rw [subsetSum, Matrix.sum_mulVec, dotProduct_sum]
  exact Finset.sum_congr rfl fun x _ => atom_form_eq_sq _ _

/-- A subset that does not dominate strictly has a nonzero probe with
nonpositive gap. -/
theorem exists_probe_gap_nonpos_of_not_posDef (D : WeightedDesign m 3) (T : Finset (Fin m))
    (hnot : ¬ (subsetSum D T - 1).PosDef) :
    ∃ w : Fin 3 → ℝ, w ≠ 0 ∧ ∑ x ∈ T, (D.atom x ⬝ᵥ w) ^ 2 ≤ w ⬝ᵥ w := by
  by_contra hnone
  push Not at hnone
  refine hnot (Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun w hw => ?_⟩)
  · refine isHermitian_of_transpose_eq ?_
    rw [Matrix.transpose_sub, subsetSum_transpose, Matrix.transpose_one]
  · rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec, subsetSum_quadForm]
    linarith [hnone w hw]

/-- The form of the pair-scaled gap at a probe. -/
theorem pairScaledGap_form (D : WeightedDesign 6 3) (T : Finset (Fin 6)) (e f : Fin 6)
    (w : Fin 3 → ℝ) :
    w ⬝ᵥ (((1 - D.weight e - D.weight f) • subsetSum D T
        - (1 - D.weight e • atomMatrix (D.atom e) - D.weight f • atomMatrix (D.atom f))) *ᵥ w)
      = (1 - D.weight e - D.weight f) * ∑ x ∈ T, (D.atom x ⬝ᵥ w) ^ 2
        - (w ⬝ᵥ w - D.weight e * (D.atom e ⬝ᵥ w) ^ 2 - D.weight f * (D.atom f ⬝ᵥ w) ^ 2) := by
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    subsetSum_quadForm, Matrix.sub_mulVec, Matrix.sub_mulVec, dotProduct_sub, dotProduct_sub,
    Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, atom_form_eq_sq, atom_form_eq_sq]

/-- **THE OVER-READ FLOOR AT A TIE.**  At a `(6,3)` tie, for a pair `{e, f}`
whose complement is not coplanar, the selected triple of the complement is
refused, and its failing probe `w` reads the pair at least at the pair weight:
`t_e u_e² + t_f u_f² ≥ (t_e + t_f) |w|²`, while the triple reads at most `|w|²`. -/
theorem exists_overread_probe_of_isTie (D : WeightedDesign 6 3) (htie : IsTie D)
    {a b c d e f : Fin 6}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hef : e ≠ f) (hcompl : ({e, f} : Finset (Fin 6))ᶜ = {a, b, c, d})
    (hspan : ¬ FourCoplanar D a b c d) :
    ∃ T : Finset (Fin 6), T.card = 3 ∧ T ⊆ {a, b, c, d} ∧
      ∃ w : Fin 3 → ℝ, w ≠ 0 ∧ ∑ x ∈ T, (D.atom x ⬝ᵥ w) ^ 2 ≤ w ⬝ᵥ w ∧
        (D.weight e + D.weight f) * (w ⬝ᵥ w)
          ≤ D.weight e * (D.atom e ⬝ᵥ w) ^ 2 + D.weight f * (D.atom f ⬝ᵥ w) ^ 2 := by
  obtain ⟨T, hcard, hsub, hpsd⟩ :=
    exists_pairComplement_scaledGap_posSemidef D hab hac had hbc hbd hcd hef hcompl hspan
  obtain ⟨w, hw, hle⟩ := exists_probe_gap_nonpos_of_not_posDef D T (htie.2 T hcard)
  refine ⟨T, hcard, hsub, w, hw, hle, ?_⟩
  have hform := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 w
  rw [star_trivial, pairScaledGap_form] at hform
  have htau : 0 ≤ 1 - D.weight e - D.weight f := by
    have h := fourWeight_eq_of_compl_pair D hab hac had hbc hbd hcd hef hcompl
    unfold fourWeight at h
    have := D.weight_pos a
    have := D.weight_pos b
    have := D.weight_pos c
    have := D.weight_pos d
    linarith
  have hscale := mul_le_mul_of_nonneg_left hle htau
  linarith [hform, hscale]

/-- **THE FIFTEEN REFUSED TRIPLES.**  At a primitive `(6,3)` tie every pair
`{e, f}` has a selected triple in its complement that is refused, with a probe
that over-reads the pair. -/
theorem exists_overread_probe_of_isPrimitiveDesign_of_isTie (D : WeightedDesign 6 3)
    (hprim : IsPrimitiveDesign D) (htie : IsTie D) {e f : Fin 6} (hef : e ≠ f) :
    ∃ T : Finset (Fin 6), T.card = 3 ∧ T ⊆ ({e, f} : Finset (Fin 6))ᶜ ∧
      ∃ w : Fin 3 → ℝ, w ≠ 0 ∧ ∑ x ∈ T, (D.atom x ⬝ᵥ w) ^ 2 ≤ w ⬝ᵥ w ∧
        (D.weight e + D.weight f) * (w ⬝ᵥ w)
          ≤ D.weight e * (D.atom e ⬝ᵥ w) ^ 2 + D.weight f * (D.atom f ⬝ᵥ w) ^ 2 := by
  classical
  have hcard : (({e, f} : Finset (Fin 6))ᶜ).card = 4 := by
    rw [Finset.card_compl, Finset.card_pair hef]
    rfl
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hcompl⟩ := Finset.card_eq_four.mp hcard
  have hspan : ¬ FourCoplanar D a b c d := fun hflat =>
    not_fourCoplanar_of_isPrimitiveDesign_of_isTie D hprim htie hab hac had hbc hbd hcd hflat
  obtain ⟨T, hTcard, hsub, hprobe⟩ :=
    exists_overread_probe_of_isTie D htie hab hac had hbc hbd hcd hef hcompl hspan
  refine ⟨T, hTcard, ?_, hprobe⟩
  rw [hcompl]
  exact hsub

/-! ## 7. The rigidity at a `(4,3)` tie: the four selector values agree -/

theorem fourWeight_univ_fourThree (D : WeightedDesign 4 3) : fourWeight D 0 1 2 3 = 1 := by
  unfold fourWeight
  have h := D.weight_sum_one
  rw [Fin.sum_univ_four] at h
  exact h

theorem fourBlock_univ_fourThree (D : WeightedDesign 4 3) : fourBlock D 0 1 2 3 = 1 := by
  unfold fourBlock
  have h := D.isParseval
  rw [Fin.sum_univ_four] at h
  exact h

/-- **THE `(4,3)` TIE RIGIDITY.**  At a `(4,3)` tie no triple dominates
strictly, so the strict four-set law fails at every triple: each selector
value is at most the weighted average of the four.  Positive weights then force
the four selector values to agree. -/
theorem selectorValue_eq_of_isTie_fourThree (D : WeightedDesign 4 3) (htie : IsTie D) :
    selectorValue D 1 2 3 = selectorValue D 0 1 2
      ∧ selectorValue D 0 2 3 = selectorValue D 0 1 2
      ∧ selectorValue D 0 1 3 = selectorValue D 0 1 2 := by
  have hbr : ∀ x y z : Fin 4, x ≠ y → x ≠ z → y ≠ z → atomBracket D x y z ≠ 0 :=
    fun x y z hxy hxz hyz => tieAtFourThree_atomBracket_ne_zero D htie hxy hxz hyz
  have hW := fourWeight_univ_fourThree D
  have hB := fourBlock_univ_fourThree D
  have ht0 := D.weight_pos 0
  have ht1 := D.weight_pos 1
  have ht2 := D.weight_pos 2
  have ht3 := D.weight_pos 3
  have hsum4 : D.weight 0 + D.weight 1 + D.weight 2 + D.weight 3 = 1 := by
    have h := D.weight_sum_one
    rw [Fin.sum_univ_four] at h
    exact h
  -- the triple that omits `3`
  have h3 : (D.weight 0 + D.weight 1 + D.weight 2) * selectorValue D 0 1 2
      ≤ D.weight 0 * selectorValue D 1 2 3 + D.weight 1 * selectorValue D 0 2 3
        + D.weight 2 * selectorValue D 0 1 3 := by
    by_contra hlt
    push Not at hlt
    have hpd := fourSet_scaledGap_posDef_of_average_lt D (a := 0) (b := 1) (c := 2) (d := 3)
      (by decide) (by decide) (by decide) (hbr 0 1 2 (by decide) (by decide) (by decide)) hlt
    rw [hW, hB, one_smul] at hpd
    exact htie.2 {0, 1, 2} (by decide) hpd
  -- the triple that omits `2`
  have h2 : (D.weight 0 + D.weight 1 + D.weight 3) * selectorValue D 0 1 3
      ≤ D.weight 0 * selectorValue D 1 2 3 + D.weight 1 * selectorValue D 0 2 3
        + D.weight 3 * selectorValue D 0 1 2 := by
    by_contra hlt
    push Not at hlt
    have hlt' : D.weight 0 * selectorValue D 1 3 2 + D.weight 1 * selectorValue D 0 3 2
        + D.weight 3 * selectorValue D 0 1 2
        < (D.weight 0 + D.weight 1 + D.weight 3) * selectorValue D 0 1 3 := by
      rw [← selectorValue_swapRight D 1 2 3, ← selectorValue_swapRight D 0 2 3]
      exact hlt
    have hpd := fourSet_scaledGap_posDef_of_average_lt D (a := 0) (b := 1) (c := 3) (d := 2)
      (by decide) (by decide) (by decide) (hbr 0 1 3 (by decide) (by decide) (by decide)) hlt'
    rw [fourWeight_perm_abdc, fourBlock_perm_abdc, hW, hB, one_smul] at hpd
    exact htie.2 {0, 1, 3} (by decide) hpd
  -- the triple that omits `1`
  have h1 : (D.weight 0 + D.weight 2 + D.weight 3) * selectorValue D 0 2 3
      ≤ D.weight 0 * selectorValue D 1 2 3 + D.weight 2 * selectorValue D 0 1 3
        + D.weight 3 * selectorValue D 0 1 2 := by
    by_contra hlt
    push Not at hlt
    have hlt' : D.weight 0 * selectorValue D 2 3 1 + D.weight 2 * selectorValue D 0 3 1
        + D.weight 3 * selectorValue D 0 2 1
        < (D.weight 0 + D.weight 2 + D.weight 3) * selectorValue D 0 2 3 := by
      rw [selectorValue_cycle D 2 3 1, selectorValue_cycle D 3 1 2,
        ← selectorValue_swapRight D 0 1 3, ← selectorValue_swapRight D 0 1 2]
      exact hlt
    have hpd := fourSet_scaledGap_posDef_of_average_lt D (a := 0) (b := 2) (c := 3) (d := 1)
      (by decide) (by decide) (by decide) (hbr 0 2 3 (by decide) (by decide) (by decide)) hlt'
    rw [fourWeight_perm_acdb, fourBlock_perm_acdb, hW, hB, one_smul] at hpd
    exact htie.2 {0, 2, 3} (by decide) hpd
  -- the triple that omits `0`
  have h0 : (D.weight 1 + D.weight 2 + D.weight 3) * selectorValue D 1 2 3
      ≤ D.weight 1 * selectorValue D 0 2 3 + D.weight 2 * selectorValue D 0 1 3
        + D.weight 3 * selectorValue D 0 1 2 := by
    by_contra hlt
    push Not at hlt
    have hlt' : D.weight 1 * selectorValue D 2 3 0 + D.weight 2 * selectorValue D 1 3 0
        + D.weight 3 * selectorValue D 1 2 0
        < (D.weight 1 + D.weight 2 + D.weight 3) * selectorValue D 1 2 3 := by
      rw [selectorValue_cycle D 2 3 0, selectorValue_cycle D 3 0 2, selectorValue_cycle D 1 3 0,
        selectorValue_cycle D 3 0 1, selectorValue_cycle D 1 2 0, selectorValue_cycle D 2 0 1]
      exact hlt
    have hpd := fourSet_scaledGap_posDef_of_average_lt D (a := 1) (b := 2) (c := 3) (d := 0)
      (by decide) (by decide) (by decide) (hbr 1 2 3 (by decide) (by decide) (by decide)) hlt'
    rw [fourWeight_perm_bcda, fourBlock_perm_bcda, hW, hB, one_smul] at hpd
    exact htie.2 {1, 2, 3} (by decide) hpd
  -- each value is at most the weighted average
  set s0 := selectorValue D 1 2 3 with hs0
  set s1 := selectorValue D 0 2 3 with hs1
  set s2 := selectorValue D 0 1 3 with hs2
  set s3 := selectorValue D 0 1 2 with hs3
  have m0 : s0 ≤ D.weight 0 * s0 + D.weight 1 * s1 + D.weight 2 * s2 + D.weight 3 * s3 := by
    have e : s0 = D.weight 0 * s0 + (D.weight 1 + D.weight 2 + D.weight 3) * s0 := by
      rw [← add_mul, show D.weight 0 + (D.weight 1 + D.weight 2 + D.weight 3) = 1 by linarith,
        one_mul]
    linarith [e, h0]
  have m1 : s1 ≤ D.weight 0 * s0 + D.weight 1 * s1 + D.weight 2 * s2 + D.weight 3 * s3 := by
    have e : s1 = D.weight 1 * s1 + (D.weight 0 + D.weight 2 + D.weight 3) * s1 := by
      rw [← add_mul, show D.weight 1 + (D.weight 0 + D.weight 2 + D.weight 3) = 1 by linarith,
        one_mul]
    linarith [e, h1]
  have m2 : s2 ≤ D.weight 0 * s0 + D.weight 1 * s1 + D.weight 2 * s2 + D.weight 3 * s3 := by
    have e : s2 = D.weight 2 * s2 + (D.weight 0 + D.weight 1 + D.weight 3) * s2 := by
      rw [← add_mul, show D.weight 2 + (D.weight 0 + D.weight 1 + D.weight 3) = 1 by linarith,
        one_mul]
    linarith [e, h2]
  have m3 : s3 ≤ D.weight 0 * s0 + D.weight 1 * s1 + D.weight 2 * s2 + D.weight 3 * s3 := by
    have e : s3 = D.weight 3 * s3 + (D.weight 0 + D.weight 1 + D.weight 2) * s3 := by
      rw [← add_mul, show D.weight 3 + (D.weight 0 + D.weight 1 + D.weight 2) = 1 by linarith,
        one_mul]
    linarith [e, h3]
  -- the slacks are nonnegative and add to zero
  set μ := D.weight 0 * s0 + D.weight 1 * s1 + D.weight 2 * s2 + D.weight 3 * s3 with hμ
  have hzero : D.weight 0 * (μ - s0) + D.weight 1 * (μ - s1) + D.weight 2 * (μ - s2)
      + D.weight 3 * (μ - s3) = 0 := by
    rw [hμ]
    linear_combination (D.weight 0 * s0 + D.weight 1 * s1 + D.weight 2 * s2 + D.weight 3 * s3)
      * hsum4
  have p0 : 0 ≤ D.weight 0 * (μ - s0) := mul_nonneg ht0.le (by linarith)
  have p1 : 0 ≤ D.weight 1 * (μ - s1) := mul_nonneg ht1.le (by linarith)
  have p2 : 0 ≤ D.weight 2 * (μ - s2) := mul_nonneg ht2.le (by linarith)
  have p3 : 0 ≤ D.weight 3 * (μ - s3) := mul_nonneg ht3.le (by linarith)
  have q0 : μ - s0 = 0 := by
    have hz : D.weight 0 * (μ - s0) = 0 := by linarith
    rcases mul_eq_zero.mp hz with h | h
    · exact absurd h ht0.ne'
    · exact h
  have q1 : μ - s1 = 0 := by
    have hz : D.weight 1 * (μ - s1) = 0 := by linarith
    rcases mul_eq_zero.mp hz with h | h
    · exact absurd h ht1.ne'
    · exact h
  have q2 : μ - s2 = 0 := by
    have hz : D.weight 2 * (μ - s2) = 0 := by linarith
    rcases mul_eq_zero.mp hz with h | h
    · exact absurd h ht2.ne'
    · exact h
  have q3 : μ - s3 = 0 := by
    have hz : D.weight 3 * (μ - s3) = 0 := by linarith
    rcases mul_eq_zero.mp hz with h | h
    · exact absurd h ht3.ne'
    · exact h
  exact ⟨by linarith, by linarith, by linarith⟩

/-! ## 8. The probe with prescribed readings, and the exact criterion -/

/-- The probe whose readings at an independent triple are prescribed. -/
noncomputable def readingProbe (D : WeightedDesign m 3) (a b c : Fin m) (ra rb rc : ℝ) :
    Fin 3 → ℝ :=
  (atomBracket D a b c)⁻¹ • (ra • bracketNormal (D.atom b) (D.atom c)
    + rb • bracketNormal (D.atom c) (D.atom a) + rc • bracketNormal (D.atom a) (D.atom b))

/-- The prescribed readings of the probe at the three atoms. -/
theorem atom_dotProduct_readingProbe (D : WeightedDesign m 3) {a b c : Fin m}
    (habc : atomBracket D a b c ≠ 0) (ra rb rc : ℝ) :
    D.atom a ⬝ᵥ readingProbe D a b c ra rb rc = ra
      ∧ D.atom b ⬝ᵥ readingProbe D a b c ra rb rc = rb
      ∧ D.atom c ⬝ᵥ readingProbe D a b c ra rb rc = rc := by
  have habc' : tripleBracket (D.atom a) (D.atom b) (D.atom c) = atomBracket D a b c := rfl
  have hbca : tripleBracket (D.atom b) (D.atom c) (D.atom a) = atomBracket D a b c :=
    (tripleBracket_rotate (D.atom a) (D.atom b) (D.atom c)).symm
  have hcab : tripleBracket (D.atom c) (D.atom a) (D.atom b) = atomBracket D a b c := by
    unfold atomBracket
    rw [tripleBracket_rotate (D.atom a), tripleBracket_rotate (D.atom b)]
  have hzero : ∀ u v : Fin 3 → ℝ, tripleBracket u v u = 0 ∧ tripleBracket u v v = 0 := by
    intro u v
    constructor <;> simp only [tripleBracket_eq] <;> ring
  simp only [readingProbe, dotProduct_smul, dotProduct_add, dotProduct_bracketNormal_third,
    smul_eq_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [hbca, (hzero (D.atom c) (D.atom a)).2, (hzero (D.atom a) (D.atom b)).1]
    field_simp
    try ring
  · rw [(hzero (D.atom b) (D.atom c)).1, hcab, (hzero (D.atom a) (D.atom b)).2]
    field_simp
    try ring
  · rw [(hzero (D.atom b) (D.atom c)).2, (hzero (D.atom c) (D.atom a)).1, habc']
    field_simp
    try ring

/-- **THE CRITERION IS NECESSARY.**  If the scaled gap of an independent triple
is positive semidefinite, the weighted average of the four selector values is at
most the weight of the triple times its selector value. -/
theorem average_le_of_fourSet_scaledGap_posSemidef (D : WeightedDesign m 3) {a b c d : Fin m}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (habc : atomBracket D a b c ≠ 0)
    (hpsd : (fourWeight D a b c d • subsetSum D {a, b, c} - fourBlock D a b c d).PosSemidef) :
    D.weight a * selectorValue D b c d + D.weight b * selectorValue D a c d
      + D.weight c * selectorValue D a b d
      ≤ (D.weight a + D.weight b + D.weight c) * selectorValue D a b c := by
  rw [fourSet_average_le_iff_cleared D a b c d]
  have hta := D.weight_pos a
  have htb := D.weight_pos b
  have htc := D.weight_pos c
  have htd := D.weight_pos d
  have hla : 0 < D.weight b + D.weight c + D.weight d := by linarith
  have hlb : 0 < D.weight a + D.weight c + D.weight d := by linarith
  have hlc : 0 < D.weight a + D.weight b + D.weight d := by linarith
  have hla' : D.weight b + D.weight c + D.weight d ≠ 0 := hla.ne'
  have hlb' : D.weight a + D.weight c + D.weight d ≠ 0 := hlb.ne'
  have hlc' : D.weight a + D.weight b + D.weight d ≠ 0 := hlc.ne'
  obtain ⟨hra, hrb, hrc⟩ := atom_dotProduct_readingProbe D habc
    (atomBracket D b c d / (D.weight b + D.weight c + D.weight d))
    (-atomBracket D a c d / (D.weight a + D.weight c + D.weight d))
    (atomBracket D a b d / (D.weight a + D.weight b + D.weight d))
  set w := readingProbe D a b c
    (atomBracket D b c d / (D.weight b + D.weight c + D.weight d))
    (-atomBracket D a c d / (D.weight a + D.weight c + D.weight d))
    (atomBracket D a b d / (D.weight a + D.weight b + D.weight d)) with hw
  have hform := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 w
  rw [star_trivial, scaledGap_form D hab hac hbc d w, hra, hrb, hrc] at hform
  have hcramer : atomBracket D b c d * (D.atom a ⬝ᵥ w) - atomBracket D a c d * (D.atom b ⬝ᵥ w)
      + atomBracket D a b d * (D.atom c ⬝ᵥ w) - atomBracket D a b c * (D.atom d ⬝ᵥ w) = 0 :=
    tripleBracket_cramer_dot (D.atom a) (D.atom b) (D.atom c) (D.atom d) w
  rw [hra, hrb, hrc] at hcramer
  have hval : D.weight d * (D.atom d ⬝ᵥ w) ^ 2
      ≤ atomBracket D b c d ^ 2 / (D.weight b + D.weight c + D.weight d)
        + atomBracket D a c d ^ 2 / (D.weight a + D.weight c + D.weight d)
        + atomBracket D a b d ^ 2 / (D.weight a + D.weight b + D.weight d) := by
    have hid : fourWeight D a b c d
          * ((atomBracket D b c d / (D.weight b + D.weight c + D.weight d)) ^ 2
            + (-atomBracket D a c d / (D.weight a + D.weight c + D.weight d)) ^ 2
            + (atomBracket D a b d / (D.weight a + D.weight b + D.weight d)) ^ 2)
        - (D.weight a * (atomBracket D b c d / (D.weight b + D.weight c + D.weight d)) ^ 2
            + D.weight b * (-atomBracket D a c d / (D.weight a + D.weight c + D.weight d)) ^ 2
            + D.weight c * (atomBracket D a b d / (D.weight a + D.weight b + D.weight d)) ^ 2
            + D.weight d * (D.atom d ⬝ᵥ w) ^ 2)
        = atomBracket D b c d ^ 2 / (D.weight b + D.weight c + D.weight d)
          + atomBracket D a c d ^ 2 / (D.weight a + D.weight c + D.weight d)
          + atomBracket D a b d ^ 2 / (D.weight a + D.weight b + D.weight d)
          - D.weight d * (D.atom d ⬝ᵥ w) ^ 2 := by
      unfold fourWeight
      field_simp
      try ring
    linarith [hform, hid]
  have hKud : atomBracket D a b c * (D.atom d ⬝ᵥ w)
      = atomBracket D b c d ^ 2 / (D.weight b + D.weight c + D.weight d)
        + atomBracket D a c d ^ 2 / (D.weight a + D.weight c + D.weight d)
        + atomBracket D a b d ^ 2 / (D.weight a + D.weight b + D.weight d) := by
    linear_combination (-1 : ℝ) * hcramer
  set K := atomBracket D a b c with hK
  set Ba := atomBracket D b c d with hBa
  set Bb := atomBracket D a c d with hBb
  set Bc := atomBracket D a b d with hBc
  set la := D.weight b + D.weight c + D.weight d with hla_def
  set lb := D.weight a + D.weight c + D.weight d with hlb_def
  set lc := D.weight a + D.weight b + D.weight d with hlc_def
  set td := D.weight d with htd_def
  set ud := D.atom d ⬝ᵥ w with hud_def
  set S := Ba ^ 2 / la + Bb ^ 2 / lb + Bc ^ 2 / lc with hS
  have hSnn : 0 ≤ S := by
    rw [hS]
    positivity
  rcases eq_or_lt_of_le hSnn with hS0 | hSpos
  · have h1 : 0 ≤ Ba ^ 2 / la := by positivity
    have h2 : 0 ≤ Bb ^ 2 / lb := by positivity
    have h3 : 0 ≤ Bc ^ 2 / lc := by positivity
    have hBa0 : Ba = 0 := by
      have : Ba ^ 2 / la = 0 := by linarith
      rcases div_eq_zero_iff.mp this with h | h
      · exact pow_eq_zero_iff (by norm_num) |>.mp h
      · exact absurd h hla'
    have hBb0 : Bb = 0 := by
      have : Bb ^ 2 / lb = 0 := by linarith
      rcases div_eq_zero_iff.mp this with h | h
      · exact pow_eq_zero_iff (by norm_num) |>.mp h
      · exact absurd h hlb'
    have hBc0 : Bc = 0 := by
      have : Bc ^ 2 / lc = 0 := by linarith
      rcases div_eq_zero_iff.mp this with h | h
      · exact pow_eq_zero_iff (by norm_num) |>.mp h
      · exact absurd h hlc'
    rw [hBa0, hBb0, hBc0]
    calc td * (0 ^ 2 * lb * lc + 0 ^ 2 * la * lc + 0 ^ 2 * la * lb) = 0 := by ring
      _ ≤ K ^ 2 * la * lb * lc := by positivity
  · have hud : ud = S / K := by
      rw [eq_div_iff habc, mul_comm]
      exact hKud
    have h2 : td * S * S ≤ K ^ 2 * S := by
      have hmul := mul_le_mul_of_nonneg_left hval (sq_nonneg K)
      calc td * S * S = K ^ 2 * (td * ud ^ 2) := by
            rw [hud]
            field_simp
            try ring
        _ ≤ K ^ 2 * S := hmul
    have h1 : td * S ≤ K ^ 2 := le_of_mul_le_mul_right h2 hSpos
    have hexp : Ba ^ 2 * lb * lc + Bb ^ 2 * la * lc + Bc ^ 2 * la * lb = S * (la * lb * lc) := by
      rw [hS]
      field_simp
      try ring
    calc td * (Ba ^ 2 * lb * lc + Bb ^ 2 * la * lc + Bc ^ 2 * la * lb)
        = (td * S) * (la * lb * lc) := by rw [hexp]; ring
      _ ≤ K ^ 2 * (la * lb * lc) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = K ^ 2 * la * lb * lc := by ring

/-- **THE STRICT CRITERION IS NECESSARY.**  A positive definite scaled gap of an
independent triple forces the strict weighted-average inequality. -/
theorem average_lt_of_fourSet_scaledGap_posDef (D : WeightedDesign m 3) {a b c d : Fin m}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (habc : atomBracket D a b c ≠ 0)
    (hpd : (fourWeight D a b c d • subsetSum D {a, b, c} - fourBlock D a b c d).PosDef) :
    D.weight a * selectorValue D b c d + D.weight b * selectorValue D a c d
      + D.weight c * selectorValue D a b d
      < (D.weight a + D.weight b + D.weight c) * selectorValue D a b c := by
  rw [fourSet_average_lt_iff_cleared D a b c d]
  have hta := D.weight_pos a
  have htb := D.weight_pos b
  have htc := D.weight_pos c
  have htd := D.weight_pos d
  have hla : 0 < D.weight b + D.weight c + D.weight d := by linarith
  have hlb : 0 < D.weight a + D.weight c + D.weight d := by linarith
  have hlc : 0 < D.weight a + D.weight b + D.weight d := by linarith
  have hla' : D.weight b + D.weight c + D.weight d ≠ 0 := hla.ne'
  have hlb' : D.weight a + D.weight c + D.weight d ≠ 0 := hlb.ne'
  have hlc' : D.weight a + D.weight b + D.weight d ≠ 0 := hlc.ne'
  obtain ⟨hra, hrb, hrc⟩ := atom_dotProduct_readingProbe D habc
    (atomBracket D b c d / (D.weight b + D.weight c + D.weight d))
    (-atomBracket D a c d / (D.weight a + D.weight c + D.weight d))
    (atomBracket D a b d / (D.weight a + D.weight b + D.weight d))
  set w := readingProbe D a b c
    (atomBracket D b c d / (D.weight b + D.weight c + D.weight d))
    (-atomBracket D a c d / (D.weight a + D.weight c + D.weight d))
    (atomBracket D a b d / (D.weight a + D.weight b + D.weight d)) with hw
  have hcramer : atomBracket D b c d * (D.atom a ⬝ᵥ w) - atomBracket D a c d * (D.atom b ⬝ᵥ w)
      + atomBracket D a b d * (D.atom c ⬝ᵥ w) - atomBracket D a b c * (D.atom d ⬝ᵥ w) = 0 :=
    tripleBracket_cramer_dot (D.atom a) (D.atom b) (D.atom c) (D.atom d) w
  rw [hra, hrb, hrc] at hcramer
  have hKud : atomBracket D a b c * (D.atom d ⬝ᵥ w)
      = atomBracket D b c d ^ 2 / (D.weight b + D.weight c + D.weight d)
        + atomBracket D a c d ^ 2 / (D.weight a + D.weight c + D.weight d)
        + atomBracket D a b d ^ 2 / (D.weight a + D.weight b + D.weight d) := by
    linear_combination (-1 : ℝ) * hcramer
  have hid : fourWeight D a b c d
        * ((atomBracket D b c d / (D.weight b + D.weight c + D.weight d)) ^ 2
          + (-atomBracket D a c d / (D.weight a + D.weight c + D.weight d)) ^ 2
          + (atomBracket D a b d / (D.weight a + D.weight b + D.weight d)) ^ 2)
      - (D.weight a * (atomBracket D b c d / (D.weight b + D.weight c + D.weight d)) ^ 2
          + D.weight b * (-atomBracket D a c d / (D.weight a + D.weight c + D.weight d)) ^ 2
          + D.weight c * (atomBracket D a b d / (D.weight a + D.weight b + D.weight d)) ^ 2
          + D.weight d * (D.atom d ⬝ᵥ w) ^ 2)
      = atomBracket D b c d ^ 2 / (D.weight b + D.weight c + D.weight d)
        + atomBracket D a c d ^ 2 / (D.weight a + D.weight c + D.weight d)
        + atomBracket D a b d ^ 2 / (D.weight a + D.weight b + D.weight d)
        - D.weight d * (D.atom d ⬝ᵥ w) ^ 2 := by
    unfold fourWeight
    field_simp
    try ring
  set K := atomBracket D a b c with hK
  set Ba := atomBracket D b c d with hBa
  set Bb := atomBracket D a c d with hBb
  set Bc := atomBracket D a b d with hBc
  set la := D.weight b + D.weight c + D.weight d with hla_def
  set lb := D.weight a + D.weight c + D.weight d with hlb_def
  set lc := D.weight a + D.weight b + D.weight d with hlc_def
  set td := D.weight d with htd_def
  set ud := D.atom d ⬝ᵥ w with hud_def
  set S := Ba ^ 2 / la + Bb ^ 2 / lb + Bc ^ 2 / lc with hS
  have hSnn : 0 ≤ S := by
    rw [hS]
    positivity
  rcases eq_or_lt_of_le hSnn with hS0 | hSpos
  · have h1 : 0 ≤ Ba ^ 2 / la := by positivity
    have h2 : 0 ≤ Bb ^ 2 / lb := by positivity
    have h3 : 0 ≤ Bc ^ 2 / lc := by positivity
    have hBa0 : Ba = 0 := by
      have : Ba ^ 2 / la = 0 := by linarith
      rcases div_eq_zero_iff.mp this with h | h
      · exact pow_eq_zero_iff (by norm_num) |>.mp h
      · exact absurd h hla'
    have hBb0 : Bb = 0 := by
      have : Bb ^ 2 / lb = 0 := by linarith
      rcases div_eq_zero_iff.mp this with h | h
      · exact pow_eq_zero_iff (by norm_num) |>.mp h
      · exact absurd h hlb'
    have hBc0 : Bc = 0 := by
      have : Bc ^ 2 / lc = 0 := by linarith
      rcases div_eq_zero_iff.mp this with h | h
      · exact pow_eq_zero_iff (by norm_num) |>.mp h
      · exact absurd h hlc'
    rw [hBa0, hBb0, hBc0]
    calc td * (0 ^ 2 * lb * lc + 0 ^ 2 * la * lc + 0 ^ 2 * la * lb) = 0 := by ring
      _ < K ^ 2 * la * lb * lc := by
          have : 0 < K ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 habc))
          positivity
  · have hwne : w ≠ 0 := by
      intro hw0
      rw [hw0, dotProduct_zero] at hra hrb hrc
      have hBa0 : Ba = 0 := by
        rcases div_eq_zero_iff.mp hra.symm with h | h
        · exact h
        · exact absurd h hla'
      have hBb0 : Bb = 0 := by
        rcases div_eq_zero_iff.mp hrb.symm with h | h
        · exact neg_eq_zero.mp h
        · exact absurd h hlb'
      have hBc0 : Bc = 0 := by
        rcases div_eq_zero_iff.mp hrc.symm with h | h
        · exact h
        · exact absurd h hlc'
      rw [hS, hBa0, hBb0, hBc0] at hSpos
      norm_num at hSpos
    have hform := (Matrix.posDef_iff_dotProduct_mulVec.mp hpd).2 hwne
    rw [star_trivial, scaledGap_form D hab hac hbc d w, hra, hrb, hrc] at hform
    have hval : td * ud ^ 2 < S := by linarith [hform, hid]
    have hud : ud = S / K := by
      rw [eq_div_iff habc, mul_comm]
      exact hKud
    have h2 : td * S * S < K ^ 2 * S := by
      have hK2 : 0 < K ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 habc))
      have hmul := mul_lt_mul_of_pos_left hval hK2
      calc td * S * S = K ^ 2 * (td * ud ^ 2) := by
            rw [hud]
            field_simp
            try ring
        _ < K ^ 2 * S := hmul
    have h1 : td * S < K ^ 2 := lt_of_mul_lt_mul_right h2 hSpos.le
    have hexp : Ba ^ 2 * lb * lc + Bb ^ 2 * la * lc + Bc ^ 2 * la * lb = S * (la * lb * lc) := by
      rw [hS]
      field_simp
      try ring
    calc td * (Ba ^ 2 * lb * lc + Bb ^ 2 * la * lc + Bc ^ 2 * la * lb)
        = (td * S) * (la * lb * lc) := by rw [hexp]; ring
      _ < K ^ 2 * (la * lb * lc) := mul_lt_mul_of_pos_right h1 (by positivity)
      _ = K ^ 2 * la * lb * lc := by ring

/-- **THE EXACT CRITERION.**  For an independent triple, the scaled gap is
positive semidefinite exactly when the weighted average of the four selector
values is at most the weight of the triple times its value. -/
theorem fourSet_scaledGap_posSemidef_iff (D : WeightedDesign m 3) {a b c d : Fin m}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (habc : atomBracket D a b c ≠ 0) :
    (fourWeight D a b c d • subsetSum D {a, b, c} - fourBlock D a b c d).PosSemidef
      ↔ D.weight a * selectorValue D b c d + D.weight b * selectorValue D a c d
          + D.weight c * selectorValue D a b d
        ≤ (D.weight a + D.weight b + D.weight c) * selectorValue D a b c :=
  ⟨average_le_of_fourSet_scaledGap_posSemidef D hab hac hbc habc,
    fourSet_scaledGap_posSemidef_of_average_le D hab hac hbc habc⟩

/-- **THE EXACT STRICT CRITERION.** -/
theorem fourSet_scaledGap_posDef_iff (D : WeightedDesign m 3) {a b c d : Fin m}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (habc : atomBracket D a b c ≠ 0) :
    (fourWeight D a b c d • subsetSum D {a, b, c} - fourBlock D a b c d).PosDef
      ↔ D.weight a * selectorValue D b c d + D.weight b * selectorValue D a c d
          + D.weight c * selectorValue D a b d
        < (D.weight a + D.weight b + D.weight c) * selectorValue D a b c :=
  ⟨average_lt_of_fourSet_scaledGap_posDef D hab hac hbc habc,
    fourSet_scaledGap_posDef_of_average_lt D hab hac hbc habc⟩

/-! ## 9. The four-set tie: no strict scaled gap exactly when the four values agree -/

/-- **THE FOUR-SET TIE.**  In a four-set whose four triples are independent, no
triple has a positive definite scaled gap exactly when the four selector values
agree. -/
theorem selectorValue_eq_iff_forall_not_posDef (D : WeightedDesign m 3) {a b c d : Fin m}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (habc : atomBracket D a b c ≠ 0) (habd : atomBracket D a b d ≠ 0)
    (hacd : atomBracket D a c d ≠ 0) (hbcd : atomBracket D b c d ≠ 0) :
    (selectorValue D b c d = selectorValue D a b c
        ∧ selectorValue D a c d = selectorValue D a b c
        ∧ selectorValue D a b d = selectorValue D a b c)
      ↔ (¬ (fourWeight D a b c d • subsetSum D {a, b, c} - fourBlock D a b c d).PosDef
        ∧ ¬ (fourWeight D a b c d • subsetSum D {a, b, d} - fourBlock D a b c d).PosDef
        ∧ ¬ (fourWeight D a b c d • subsetSum D {a, c, d} - fourBlock D a b c d).PosDef
        ∧ ¬ (fourWeight D a b c d • subsetSum D {b, c, d} - fourBlock D a b c d).PosDef) := by
  have hta := D.weight_pos a
  have htb := D.weight_pos b
  have htc := D.weight_pos c
  have htd := D.weight_pos d
  have hiff_d := fourSet_scaledGap_posDef_iff D hab hac hbc habc (d := d)
  have hiff_c := fourSet_scaledGap_posDef_iff D hab had hbd habd (d := c)
  have hiff_b := fourSet_scaledGap_posDef_iff D hac had hcd hacd (d := b)
  have hiff_a := fourSet_scaledGap_posDef_iff D hbc hbd hcd hbcd (d := a)
  rw [fourWeight_perm_abdc, fourBlock_perm_abdc] at hiff_c
  rw [fourWeight_perm_acdb, fourBlock_perm_acdb] at hiff_b
  rw [fourWeight_perm_bcda, fourBlock_perm_bcda] at hiff_a
  rw [← selectorValue_swapRight D b c d, ← selectorValue_swapRight D a c d] at hiff_c
  rw [selectorValue_cycle D c d b, selectorValue_cycle D d b c, ← selectorValue_swapRight D a b d,
    ← selectorValue_swapRight D a b c] at hiff_b
  rw [selectorValue_cycle D c d a, selectorValue_cycle D d a c, selectorValue_cycle D b d a,
    selectorValue_cycle D d a b, selectorValue_cycle D b c a, selectorValue_cycle D c a b] at hiff_a
  rw [hiff_d, hiff_c, hiff_b, hiff_a]
  constructor
  · rintro ⟨h1, h2, h3⟩
    rw [h1, h2, h3]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> exact not_lt.mpr (le_of_eq (by ring))
  · rintro ⟨hd, hc, hb, ha⟩
    rw [not_lt] at hd hc hb ha
    set s0 := selectorValue D b c d with hs0
    set s1 := selectorValue D a c d with hs1
    set s2 := selectorValue D a b d with hs2
    set s3 := selectorValue D a b c with hs3
    set τ := D.weight a + D.weight b + D.weight c + D.weight d with hτ
    set μ := D.weight a * s0 + D.weight b * s1 + D.weight c * s2 + D.weight d * s3 with hμ
    have m3 : τ * s3 ≤ μ := by
      rw [hτ, hμ]
      linarith
    have m2 : τ * s2 ≤ μ := by
      rw [hτ, hμ]
      linarith
    have m1 : τ * s1 ≤ μ := by
      rw [hτ, hμ]
      linarith
    have m0 : τ * s0 ≤ μ := by
      rw [hτ, hμ]
      linarith
    have hzero : D.weight a * (μ - τ * s0) + D.weight b * (μ - τ * s1)
        + D.weight c * (μ - τ * s2) + D.weight d * (μ - τ * s3) = 0 := by
      rw [hτ, hμ]
      ring
    have p0 : 0 ≤ D.weight a * (μ - τ * s0) := mul_nonneg hta.le (by linarith)
    have p1 : 0 ≤ D.weight b * (μ - τ * s1) := mul_nonneg htb.le (by linarith)
    have p2 : 0 ≤ D.weight c * (μ - τ * s2) := mul_nonneg htc.le (by linarith)
    have p3 : 0 ≤ D.weight d * (μ - τ * s3) := mul_nonneg htd.le (by linarith)
    have q0 : μ - τ * s0 = 0 := by
      have hz : D.weight a * (μ - τ * s0) = 0 := by linarith
      rcases mul_eq_zero.mp hz with h | h
      · exact absurd h hta.ne'
      · exact h
    have q1 : μ - τ * s1 = 0 := by
      have hz : D.weight b * (μ - τ * s1) = 0 := by linarith
      rcases mul_eq_zero.mp hz with h | h
      · exact absurd h htb.ne'
      · exact h
    have q2 : μ - τ * s2 = 0 := by
      have hz : D.weight c * (μ - τ * s2) = 0 := by linarith
      rcases mul_eq_zero.mp hz with h | h
      · exact absurd h htc.ne'
      · exact h
    have q3 : μ - τ * s3 = 0 := by
      have hz : D.weight d * (μ - τ * s3) = 0 := by linarith
      rcases mul_eq_zero.mp hz with h | h
      · exact absurd h htd.ne'
      · exact h
    have hτpos : 0 < τ := by
      rw [hτ]
      linarith
    refine ⟨?_, ?_, ?_⟩
    · exact mul_left_cancel₀ hτpos.ne' (by linarith)
    · exact mul_left_cancel₀ hτpos.ne' (by linarith)
    · exact mul_left_cancel₀ hτpos.ne' (by linarith)

/-! ## 10. The dual over-read floor: the co-atoms read the same pair -/

/-- A sharp atom reads a probe as the co-atom, scaled, reads the whitened probe. -/
theorem naimarkSharpAtom_dotProduct {k r : ℕ} {D : WeightedDesign m k} {N : NaimarkDual D r}
    (F : SharpFrame N) (c : Fin m) (p : Fin r → ℝ) :
    naimarkSharpAtom F c ⬝ᵥ p = sharpScale D c * (N.co c ⬝ᵥ (F.whiten *ᵥ p)) := by
  rw [naimarkSharpAtom, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, smul_dotProduct,
    smul_eq_mul]

/-- The squared length of a probe is the sharp-target form of the whitened probe. -/
theorem dotProduct_self_eq_sharpTarget_form {k r : ℕ} {D : WeightedDesign m k}
    {N : NaimarkDual D r} (F : SharpFrame N) (p : Fin r → ℝ) :
    p ⬝ᵥ p = (F.whiten *ᵥ p) ⬝ᵥ (naimarkSharpTarget N *ᵥ (F.whiten *ᵥ p)) := by
  rw [Matrix.mulVec_mulVec, ← Matrix.vecMul_transpose, Matrix.dotProduct_mulVec,
    Matrix.vecMul_vecMul, ← Matrix.mul_assoc, F.spec, Matrix.vecMul_one]

/-- **THE DUAL OVER-READ FLOOR.**  At a primitive `(6,3)` tie, for every pair
`{e, f}` there is a triple of the complement and a nonzero probe `q` of the
co-design such that the triple reads at most the sharp-target form of `q`,
while the pair reads at least the pair weight times that form.  This is the
over-read floor of the sharp design, read through the co-atoms. -/
theorem exists_dual_overread_probe_of_isPrimitiveDesign_of_isTie (D : WeightedDesign 6 3)
    (hprim : IsPrimitiveDesign D) (htie : IsTie D) {N : NaimarkDual D 3} (F : SharpFrame N)
    {e f : Fin 6} (hef : e ≠ f) :
    ∃ T : Finset (Fin 6), T.card = 3 ∧ T ⊆ ({e, f} : Finset (Fin 6))ᶜ ∧
      ∃ q : Fin 3 → ℝ, q ≠ 0 ∧
        ∑ x ∈ T, D.weight x / (1 - D.weight x) * (N.co x ⬝ᵥ q) ^ 2
            ≤ q ⬝ᵥ (naimarkSharpTarget N *ᵥ q) ∧
        (D.weight e + D.weight f) * (q ⬝ᵥ (naimarkSharpTarget N *ᵥ q))
          ≤ D.weight e * (D.weight e / (1 - D.weight e) * (N.co e ⬝ᵥ q) ^ 2)
            + D.weight f * (D.weight f / (1 - D.weight f) * (N.co f ⬝ᵥ q) ^ 2) := by
  have hsix : (2 : ℕ) ≤ 6 := by norm_num
  have hEprim : IsPrimitiveDesign (naimarkSharpDesign F hsix) :=
    isPrimitiveDesign_naimarkSharpDesign_of_isPrimitiveDesign_of_isTie D N F hsix hprim htie
  have hEtie : IsTie (naimarkSharpDesign F hsix) :=
    (isTie_naimarkSharpDesign_iff_selfDual D F hsix).mpr htie
  obtain ⟨T, hcard, hsub, p, hp, hle, hfloor⟩ :=
    exists_overread_probe_of_isPrimitiveDesign_of_isTie (naimarkSharpDesign F hsix) hEprim hEtie
      hef
  have hsq : ∀ c : Fin 6, ((naimarkSharpDesign F hsix).atom c ⬝ᵥ p) ^ 2
      = D.weight c / (1 - D.weight c) * (N.co c ⬝ᵥ (F.whiten *ᵥ p)) ^ 2 := by
    intro c
    rw [naimarkSharpDesign_atom, naimarkSharpAtom_dotProduct, mul_pow, sharpScale,
      Real.sq_sqrt (sharpScale_nonneg D hsix c)]
  have hnorm := dotProduct_self_eq_sharpTarget_form F p
  refine ⟨T, hcard, hsub, F.whiten *ᵥ p, ?_, ?_, ?_⟩
  · intro h0
    rw [h0, Matrix.mulVec_zero, dotProduct_zero] at hnorm
    exact hp (eq_zero_of_dotProduct_self_eq_zero hnorm)
  · rw [← hnorm, ← Finset.sum_congr rfl fun x _ => hsq x]
    exact hle
  · rw [← hnorm, ← hsq e, ← hsq f]
    exact hfloor

end Gtz
