/-
# The octahedron with a full-pair triple: Theorem F and the family theorem (agent OC3)

## What this file does

It gives Theorem F of agent OC3 (report `oc3_report.txt`, sections 2 to 5 and 13) and the
family theorem of the octahedron.

* **Theorem F** (`Gtz.SixThreeCrux.false_of_octaFullPair_mem_chartArgmaxFamily`): no crux has
  the eight transversals of three pairs and one full-pair triple in its argmax family.
* **The family theorem** (`Gtz.SixThreeCrux.false_of_holdsOctahedron_chartArgmaxFamily`): no
  crux has the eight transversals of three pairs in its argmax family.  Its two cases are the
  kernel Theorem O (`Gtz.SixThreeCrux.false_of_octahedron_chartArgmaxFamily`) and Theorem F.

## The steps

1. **The Parseval identity at two vectors** (`Gtz.OctaTwoFaces.parseval_bilinear`):
   `x ⬝ y = Σ s_c (a_c ⬝ x) (a_c ⬝ y)`.
2. **Lemma CT, the complementary triple identity**
   (`Gtz.OctaTwoFaces.complementary_triple_identity`).  The vector `n` is in the kernel of the
   gap of the triple `a 0, a 1, a 2`.  Then for each vector `n'`:
   `Σ_{c ≤ 2} (1 - s_c) (a_c ⬝ n) (a_c ⬝ n') = Σ_{c ≥ 3} s_c (a_c ⬝ n) (a_c ⬝ n')`.
   If `n'` is in the kernel of the gap of the complementary triple, the two sums of the numbers
   `(a_c ⬝ n) (a_c ⬝ n')` on the two triples are equal
   (`Gtz.OctaTwoFaces.complementary_sum_eq`).  No weight has a sign in these statements.
3. **The sign step of the master identity** (`Gtz.OctaTwoFaces.sq_lt_sq_of_master`).  Six
   positive weights have the sum below one, and `P ((s₂ + s₆) - (s₁ + s₅)) = L (1 - s₃ - s₄)` with
   `P ≠ 0`.  Then `L² < P²`.
4. **The block of the triple** (`Gtz.OctaTwoFaces.detC_eq_sq_sub_sq`,
   `Gtz.OctaTwoFaces.detC_pos_of_master`): for two unit pairs the determinant of the cosine
   block is `(s s')² - (ξ - c c')²`, and the master identity makes it positive.

5. **The homogeneous chart** (`Gtz.OctaTwoFaces.IsOctaChart`) and **the master identity**
   (`Gtz.OctaTwoFaces.master_identity`).  The chart has the phase letters `r, v_x, d_x, κ` of
   the kernel and no unit pair.  The master identity is one linear combination of four Parseval
   identities.  `Gtz.OctaTwoFaces.posDef_gap_of_chart` gives a positive definite gap of the
   triple `a₂, a₃, a₄`.
6. **Lemma CHART** (`Gtz.OctaTwoFaces.chart_core`, the four lemmas
   `Gtz.OctaTwoFaces.im_eq_zero_of_products_one` to `_four`,
   `Gtz.OctaTwoFaces.false_of_products`): the eight sign cases of the four products of an odd
   hub.  Four cases give a real phase.  Four cases give one of the four rows of the chart.
7. **The two hubs** (`Gtz.OctaTwoFaces.exists_odd_phase`,
   `Gtz.OctaTwoFaces.hub_sum_eq_one_of_linkDet`, `Gtz.OctaTwoFaces.false_of_odd_phase`).
8. **Theorem F on six labels** (`Gtz.OctaTwoFaces.false_of_octaFullPair`) and the crux form.
9. **The family theorem**: the three changes of the labels of an octahedron
   (`Gtz.HoldsOctahedron.swapLast`, `Gtz.HoldsOctahedron.rotate`,
   `Gtz.HoldsOctahedron.swapPairs`), the full pair of a triple that is not a transversal
   (`Gtz.OctaTwoFaces.pair_mem_of_not_separated`), and the two cases.

## Field status

Items 1, 2 and 4 are blind to the field.  The master identity of item 5 is a polynomial
identity.  Item 3, the link readings of items 6 and 7, Theorem F and the family theorem are
real-only.
-/
import Mathlib
import Gtz.Wave.TwoHubSum
import Gtz.Wave.AngleModel
import Gtz.Wave.CruxLever
import Gtz.Wave.OctahedronO

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

namespace OctaTwoFaces

open LightAtom

/-! ## The Parseval identity at two vectors -/

/-- The bilinear form of an atom: `xᵀ (g gᵀ) y = (g ⬝ x) (g ⬝ y)`. -/
theorem bilin_atom (g x y : Fin 3 → ℝ) :
    x ⬝ᵥ (atomMatrix g *ᵥ y) = (g ⬝ᵥ x) * (g ⬝ᵥ y) := by
  rw [atomMatrix, vecMulVec_mulVec_eq, dotProduct_smul, smul_eq_mul, dotProduct_comm x g]
  ring

/-- **THE PARSEVAL IDENTITY AT TWO VECTORS.**  Six atoms have a Parseval identity
`Σ s_c a_c a_cᵀ = 1`.  Then `x ⬝ y = Σ s_c (a_c ⬝ x) (a_c ⬝ y)` for each two vectors.  Blind to
the field. -/
theorem parseval_bilinear {a : Fin 6 → Fin 3 → ℝ} {s : Fin 6 → ℝ}
    (hpars : ∑ c, s c • atomMatrix (a c) = 1) (x y : Fin 3 → ℝ) :
    x ⬝ᵥ y = ∑ c, s c * ((a c ⬝ᵥ x) * (a c ⬝ᵥ y)) := by
  have h : x ⬝ᵥ ((∑ c, s c • atomMatrix (a c)) *ᵥ y) = x ⬝ᵥ y := by
    rw [hpars, one_mulVec]
  rw [← h, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, bilin_atom]

/-! ## Lemma CT -/

/-- **LEMMA CT, THE COMPLEMENTARY TRIPLE IDENTITY (OC3, section 2).**  Six atoms have a Parseval
identity.  The vector `n` is in the kernel of the gap of the triple `a 0, a 1, a 2`.  Then for
each vector `n'` the numbers `ω_c = (a_c ⬝ n) (a_c ⬝ n')` have
`Σ_{c ≤ 2} (1 - s_c) ω_c = Σ_{c ≥ 3} s_c ω_c`.  No weight has a sign in the statement.  Blind to
the field. -/
theorem complementary_triple_identity {a : Fin 6 → Fin 3 → ℝ} {s : Fin 6 → ℝ}
    (hpars : ∑ c, s c • atomMatrix (a c) = 1) {n : Fin 3 → ℝ} (n' : Fin 3 → ℝ)
    (hn : lightTripleGap (a 0) (a 1) (a 2) *ᵥ n = 0) :
    (1 - s 0) * ((a 0 ⬝ᵥ n) * (a 0 ⬝ᵥ n')) + (1 - s 1) * ((a 1 ⬝ᵥ n) * (a 1 ⬝ᵥ n'))
        + (1 - s 2) * ((a 2 ⬝ᵥ n) * (a 2 ⬝ᵥ n'))
      = s 3 * ((a 3 ⬝ᵥ n) * (a 3 ⬝ᵥ n')) + s 4 * ((a 4 ⬝ᵥ n) * (a 4 ⬝ᵥ n'))
        + s 5 * ((a 5 ⬝ᵥ n) * (a 5 ⬝ᵥ n')) := by
  have hk : n' ⬝ᵥ (lightTripleGap (a 0) (a 1) (a 2) *ᵥ n) = 0 := by
    rw [hn, dotProduct_zero]
  rw [lightTripleGap, sub_mulVec, add_mulVec, add_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_add, dotProduct_add, bilin_atom, bilin_atom, bilin_atom] at hk
  have hp := parseval_bilinear hpars n' n
  rw [Fin.sum_univ_six] at hp
  linear_combination hk + hp

/-- **The two sums of the numbers `ω_c` on two complementary triples are equal.**  The vector
`n` is in the kernel of the gap of `a 0, a 1, a 2`, and the vector `n'` is in the kernel of the
gap of `a 3, a 4, a 5`.  Then the two sums are equal to `n ⬝ n'`.  The Parseval identity is not
a hypothesis. -/
theorem complementary_sum_eq {a : Fin 6 → Fin 3 → ℝ} {n n' : Fin 3 → ℝ}
    (hn : lightTripleGap (a 0) (a 1) (a 2) *ᵥ n = 0)
    (hn' : lightTripleGap (a 3) (a 4) (a 5) *ᵥ n' = 0) :
    (a 0 ⬝ᵥ n) * (a 0 ⬝ᵥ n') + (a 1 ⬝ᵥ n) * (a 1 ⬝ᵥ n') + (a 2 ⬝ᵥ n) * (a 2 ⬝ᵥ n')
      = (a 3 ⬝ᵥ n) * (a 3 ⬝ᵥ n') + (a 4 ⬝ᵥ n) * (a 4 ⬝ᵥ n') + (a 5 ⬝ᵥ n) * (a 5 ⬝ᵥ n') := by
  have hk : n' ⬝ᵥ (lightTripleGap (a 0) (a 1) (a 2) *ᵥ n) = 0 := by
    rw [hn, dotProduct_zero]
  rw [lightTripleGap, sub_mulVec, add_mulVec, add_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_add, dotProduct_add, bilin_atom, bilin_atom, bilin_atom] at hk
  have hk' : n ⬝ᵥ (lightTripleGap (a 3) (a 4) (a 5) *ᵥ n') = 0 := by
    rw [hn', dotProduct_zero]
  rw [lightTripleGap, sub_mulVec, add_mulVec, add_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_add, dotProduct_add, bilin_atom, bilin_atom, bilin_atom] at hk'
  have hcomm : n' ⬝ᵥ n = n ⬝ᵥ n' := dotProduct_comm n' n
  linear_combination hk - hk' + hcomm

/-! ## The sign step of the master identity -/

/-- **THE SIGN STEP (OC3, section 4, Theorem E2).**  Six weights have the sum below one, and the
four weights `s₁, s₂, s₅, s₆` are positive.  The master identity is
`P ((s₂ + s₆) - (s₁ + s₅)) = L (1 - s₃ - s₄)` with `P ≠ 0`.  Then `L² < P²`.  The proof:
`|(s₂ + s₆) - (s₁ + s₅)| < 1 - s₃ - s₄`.  Real-only. -/
theorem sq_lt_sq_of_master {s1 s2 s3 s4 s5 s6 P L : ℝ} (h1 : 0 < s1) (h2 : 0 < s2)
    (h5 : 0 < s5) (h6 : 0 < s6)
    (hW : s1 + s2 + s3 + s4 + s5 + s6 < 1) (hP : P ≠ 0)
    (hM : P * ((s2 + s6) - (s1 + s5)) = L * (1 - s3 - s4)) : L ^ 2 < P ^ 2 := by
  have hlow : 0 < (1 - s3 - s4) - ((s2 + s6) - (s1 + s5)) := by linarith
  have hupp : 0 < (1 - s3 - s4) + ((s2 + s6) - (s1 + s5)) := by linarith
  have hd : 0 < (1 - s3 - s4) ^ 2 - ((s2 + s6) - (s1 + s5)) ^ 2 := by
    have h := mul_pos hlow hupp
    linarith [h]
  have hP2 : 0 < P ^ 2 := lt_of_le_of_ne (sq_nonneg P) (Ne.symm (pow_ne_zero 2 hP))
  have e : L ^ 2 * (1 - s3 - s4) ^ 2 = P ^ 2 * ((s2 + s6) - (s1 + s5)) ^ 2 := by
    linear_combination (-(L * (1 - s3 - s4)) - P * ((s2 + s6) - (s1 + s5))) * hM
  by_contra hcon
  have hle : P ^ 2 ≤ L ^ 2 := not_lt.mp hcon
  have hq : 0 ≤ (1 - s3 - s4) ^ 2 := sq_nonneg _
  have h7 := mul_le_mul_of_nonneg_right hle hq
  have h8 := mul_pos hP2 hd
  linarith [h7, h8, e]

/-! ## The block of the triple -/

/-- **The determinant of a cosine block with two unit pairs.**  The entries of the block are
`c`, `c'` and `ξ`, with unit pairs `(c, s)` and `(c', s')`.  Then the determinant is
`(s s')² - (ξ - c c')²`. -/
theorem detC_eq_sq_sub_sq {c s c' s' : ℝ} (h : c ^ 2 + s ^ 2 = 1) (h' : c' ^ 2 + s' ^ 2 = 1)
    (ξ : ℝ) : AngleModel.detC c c' ξ = (s * s') ^ 2 - (ξ - c * c') ^ 2 := by
  unfold AngleModel.detC
  linear_combination (-(s' ^ 2)) * h - (1 - c ^ 2) * h'

/-- **THE MASTER IDENTITY MAKES THE BLOCK OF THE TRIPLE POSITIVE (OC3, Theorem E2, the second
part).**  The pairs `(c, s)` and `(c', s')` are the cosines and the sines of the two angles
`f₂ + f₃` and `f₂ + f₄`, with `s s' ≠ 0`.  The number `ξ` is the cosine of the pair `34`.  Six
positive weights have the sum below one and obey the master identity with `P = s s'` and
`L = ξ - c c'`.  Then the determinant of the cosine block of the triple `234` is positive.  The
weights `s₃, s₄` have no sign hypothesis. -/
theorem detC_pos_of_master {c s c' s' ξ s1 s2 s3 s4 s5 s6 : ℝ} (h : c ^ 2 + s ^ 2 = 1)
    (h' : c' ^ 2 + s' ^ 2 = 1) (hss : s * s' ≠ 0) (h1 : 0 < s1) (h2 : 0 < s2)
    (h5 : 0 < s5) (h6 : 0 < s6) (hW : s1 + s2 + s3 + s4 + s5 + s6 < 1)
    (hM : s * s' * ((s2 + s6) - (s1 + s5)) = (ξ - c * c') * (1 - s3 - s4)) :
    0 < AngleModel.detC c c' ξ := by
  rw [detC_eq_sq_sub_sq h h']
  have hlt := sq_lt_sq_of_master h1 h2 h5 h6 hW hss hM
  linarith

/-! ## A positive definite gap from the link data -/

open LinkConfig in
/-- **THE STRICT LINK CONDITION GIVES A POSITIVE DEFINITE GAP.**  The center `z` has `|z| > 1`,
the link excess of `x` is positive, and the square of the link form of `x, y` is below the
product of the two link excesses.  Then the gap of the triple `z, x, y` is positive definite.
The kernel has the tight form `Gtz.LinkConfig.isTightGap_iff_link`.  The proof uses the same
identity for the Gram form, with strict signs. -/
theorem posDef_gap_of_link {z x y : Fin 3 → ℝ} (hz : 1 < z ⬝ᵥ z) (hx : 0 < linkExcess z x)
    (hlt : linkForm z x y ^ 2 < linkExcess z x * linkExcess z y) :
    (lightTripleGap z x y).PosDef := by
  have hσ : 0 < z ⬝ᵥ z - 1 := sub_pos.mpr hz
  set rows : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![z, x, y] with hrows
  have hsum : rowsᵀ * rows - 1 = lightTripleGap z x y := by
    rw [transpose_mul_self_eq_sum_rows, Fin.sum_univ_three, lightTripleGap]
    rfl
  have hentry : rows * rowsᵀ - 1 = !![z ⬝ᵥ z - 1, z ⬝ᵥ x, z ⬝ᵥ y; z ⬝ᵥ x, x ⬝ᵥ x - 1, x ⬝ᵥ y;
      z ⬝ᵥ y, x ⬝ᵥ y, y ⬝ᵥ y - 1] := by
    ext i j
    rw [Matrix.sub_apply, Matrix.mul_apply']
    fin_cases i <;> fin_cases j <;> simp [hrows] <;>
      first
        | rfl
        | exact dotProduct_comm x z
        | exact dotProduct_comm y z
        | exact dotProduct_comm y x
  have hpd : (rows * rowsᵀ - 1).PosDef := by
    rw [hentry]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun c hc0 => ?_
    · ext i j
      fin_cases i <;> fin_cases j <;> simp
    · have hc : c = ![c 0, c 1, c 2] := by
        funext i
        fin_cases i <;> rfl
      have hAE : 0 < linkExcess z x * linkExcess z y - linkForm z x y ^ 2 := by linarith
      have hbin : linkExcess z x * (linkExcess z x * c 1 ^ 2 + 2 * linkForm z x y * c 1 * c 2
          + linkExcess z y * c 2 ^ 2)
          = (linkExcess z x * c 1 + linkForm z x y * c 2) ^ 2
            + (linkExcess z x * linkExcess z y - linkForm z x y ^ 2) * c 2 ^ 2 := by
        ring
      have hkey : (z ⬝ᵥ z - 1) * ((z ⬝ᵥ z - 1) * c 0 ^ 2 + (x ⬝ᵥ x - 1) * c 1 ^ 2
          + (y ⬝ᵥ y - 1) * c 2 ^ 2 + 2 * c 0 * c 1 * (z ⬝ᵥ x) + 2 * c 0 * c 2 * (z ⬝ᵥ y)
          + 2 * c 1 * c 2 * (x ⬝ᵥ y))
          = ((z ⬝ᵥ z - 1) * c 0 + (z ⬝ᵥ x) * c 1 + (z ⬝ᵥ y) * c 2) ^ 2
            + (linkExcess z x * c 1 ^ 2 + 2 * linkForm z x y * c 1 * c 2
              + linkExcess z y * c 2 ^ 2) := by
        simp only [linkExcess, linkForm]
        ring
      have hpos : 0 < (z ⬝ᵥ z - 1) * ((z ⬝ᵥ z - 1) * c 0 ^ 2 + (x ⬝ᵥ x - 1) * c 1 ^ 2
          + (y ⬝ᵥ y - 1) * c 2 ^ 2 + 2 * c 0 * c 1 * (z ⬝ᵥ x) + 2 * c 0 * c 2 * (z ⬝ᵥ y)
          + 2 * c 1 * c 2 * (x ⬝ᵥ y)) := by
        rw [hkey]
        by_cases h2 : c 2 = 0
        · by_cases h1 : c 1 = 0
          · have h0 : c 0 ≠ 0 := by
              intro h0
              apply hc0
              funext i
              fin_cases i
              · exact h0
              · exact h1
              · exact h2
            have hsq : 0 < ((z ⬝ᵥ z - 1) * c 0) ^ 2 :=
              lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (mul_ne_zero hσ.ne' h0)))
            rw [h1, h2]
            linarith [hsq]
          · have hsq : 0 < (linkExcess z x * c 1) ^ 2 :=
              lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (mul_ne_zero hx.ne' h1)))
            have hb : 0 < linkExcess z x * (linkExcess z x * c 1 ^ 2
                + 2 * linkForm z x y * c 1 * c 2 + linkExcess z y * c 2 ^ 2) := by
              rw [hbin, h2]
              linarith [hsq]
            have hb' := (mul_pos_iff_of_pos_left hx).mp hb
            linarith [sq_nonneg ((z ⬝ᵥ z - 1) * c 0 + (z ⬝ᵥ x) * c 1 + (z ⬝ᵥ y) * c 2)]
        · have hsq : 0 < c 2 ^ 2 :=
            lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 h2))
          have hb : 0 < linkExcess z x * (linkExcess z x * c 1 ^ 2
              + 2 * linkForm z x y * c 1 * c 2 + linkExcess z y * c 2 ^ 2) := by
            rw [hbin]
            linarith [mul_pos hAE hsq, sq_nonneg (linkExcess z x * c 1 + linkForm z x y * c 2)]
          have hb' := (mul_pos_iff_of_pos_left hx).mp hb
          linarith [sq_nonneg ((z ⬝ᵥ z - 1) * c 0 + (z ⬝ᵥ x) * c 1 + (z ⬝ᵥ y) * c 2)]
      rw [star_trivial, hc, quad_sym3]
      exact (mul_pos_iff_of_pos_left hσ).mp hpos
  rw [← hsum]
  exact (posDef_transpose_mul_sub_one_comm rows).mpr hpd

/-! ## The chart of two even hubs in the phase letters -/

/-- **The chart `(O*)` in the phase letters.**  The letters `v_x, d_x` (`x = 1, …, 4`) are the
phase data of the hub `a₅` (`Gtz.TwoHub.IsPhase`): with `Z_x = v_x + i d_x` and
`R_x = v_x² + d_x²` the structure holds `|a_x|² = 1 + R_x`, `a₅ ⬝ a_x = r v_x` and
`a_x ⬝ a_y = Re (Z_x Z_y)` on the four pairs `13, 14, 23, 24`.  The atom `a₆` has
`a₆ ⬝ a₁ = κ Re (Z₁ Z₂ Z₃ Z₄)`, `a₆ ⬝ a₂ = κ R₂ Re (conj Z₃ Z₄)`, `a₆ ⬝ a₃ = κ R₃ Re (Z₂ Z₄)`,
`a₆ ⬝ a₄ = κ R₄ Re (Z₂ Z₃)` and `|a₆|² = 1 + κ² R₂ R₃ R₄`.  The three dot products `a₁ ⬝ a₂`,
`a₃ ⬝ a₄` and `a₅ ⬝ a₆` are free.  No unit pair and no square root is in the structure. -/
structure IsOctaChart (a1 a2 a3 a4 a5 a6 : Fin 3 → ℝ) (r v1 d1 v2 d2 v3 d3 v4 d4 κ : ℝ) :
    Prop where
  /-- The norm of `a₁`. -/
  n1 : a1 ⬝ᵥ a1 = 1 + (v1 ^ 2 + d1 ^ 2)
  /-- The norm of `a₂`. -/
  n2 : a2 ⬝ᵥ a2 = 1 + (v2 ^ 2 + d2 ^ 2)
  /-- The norm of `a₃`. -/
  n3 : a3 ⬝ᵥ a3 = 1 + (v3 ^ 2 + d3 ^ 2)
  /-- The norm of `a₄`. -/
  n4 : a4 ⬝ᵥ a4 = 1 + (v4 ^ 2 + d4 ^ 2)
  /-- The norm of the hub `a₅`. -/
  n5 : a5 ⬝ᵥ a5 = 1 + r ^ 2
  /-- The norm of `a₆`. -/
  n6 : a6 ⬝ᵥ a6 = 1 + κ ^ 2 * ((v2 ^ 2 + d2 ^ 2) * (v3 ^ 2 + d3 ^ 2) * (v4 ^ 2 + d4 ^ 2))
  /-- The dot product of the hub `a₅` with `a₁`. -/
  d51 : a5 ⬝ᵥ a1 = r * v1
  /-- The dot product of the hub `a₅` with `a₂`. -/
  d52 : a5 ⬝ᵥ a2 = r * v2
  /-- The dot product of the hub `a₅` with `a₃`. -/
  d53 : a5 ⬝ᵥ a3 = r * v3
  /-- The dot product of the hub `a₅` with `a₄`. -/
  d54 : a5 ⬝ᵥ a4 = r * v4
  /-- The product law of the pair `13`. -/
  d13 : a1 ⬝ᵥ a3 = v1 * v3 - d1 * d3
  /-- The product law of the pair `14`. -/
  d14 : a1 ⬝ᵥ a4 = v1 * v4 - d1 * d4
  /-- The product law of the pair `23`. -/
  d23 : a2 ⬝ᵥ a3 = v2 * v3 - d2 * d3
  /-- The product law of the pair `24`. -/
  d24 : a2 ⬝ᵥ a4 = v2 * v4 - d2 * d4
  /-- The dot product of `a₆` with `a₁`. -/
  d61 : a6 ⬝ᵥ a1 = κ * ((v1 * v2 - d1 * d2) * (v3 * v4 - d3 * d4)
    - (d1 * v2 + v1 * d2) * (d3 * v4 + v3 * d4))
  /-- The dot product of `a₆` with `a₂`. -/
  d62 : a6 ⬝ᵥ a2 = κ * ((v2 ^ 2 + d2 ^ 2) * (v3 * v4 + d3 * d4))
  /-- The dot product of `a₆` with `a₃`. -/
  d63 : a6 ⬝ᵥ a3 = κ * ((v3 ^ 2 + d3 ^ 2) * (v2 * v4 - d2 * d4))
  /-- The dot product of `a₆` with `a₄`. -/
  d64 : a6 ⬝ᵥ a4 = κ * ((v4 ^ 2 + d4 ^ 2) * (v2 * v3 - d2 * d3))

/-- The Parseval identity of six named atoms at two vectors. -/
theorem parseval_six {a1 a2 a3 a4 a5 a6 : Fin 3 → ℝ} {w1 w2 w3 w4 w5 w6 : ℝ}
    (hpars : w1 • atomMatrix a1 + w2 • atomMatrix a2 + w3 • atomMatrix a3 + w4 • atomMatrix a4
      + w5 • atomMatrix a5 + w6 • atomMatrix a6 = 1) (x y : Fin 3 → ℝ) :
    x ⬝ᵥ y = w1 * ((a1 ⬝ᵥ x) * (a1 ⬝ᵥ y)) + w2 * ((a2 ⬝ᵥ x) * (a2 ⬝ᵥ y))
      + w3 * ((a3 ⬝ᵥ x) * (a3 ⬝ᵥ y)) + w4 * ((a4 ⬝ᵥ x) * (a4 ⬝ᵥ y))
      + w5 * ((a5 ⬝ᵥ x) * (a5 ⬝ᵥ y)) + w6 * ((a6 ⬝ᵥ x) * (a6 ⬝ᵥ y)) := by
  have h : x ⬝ᵥ ((w1 • atomMatrix a1 + w2 • atomMatrix a2 + w3 • atomMatrix a3
      + w4 • atomMatrix a4 + w5 • atomMatrix a5 + w6 • atomMatrix a6) *ᵥ y) = x ⬝ᵥ y := by
    rw [hpars, one_mulVec]
  rw [← h]
  simp only [add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
    bilin_atom]

/-- **THE MASTER IDENTITY (OC3, section 4, Theorem E2, the first part).**  Six atoms on the
chart `(O*)` have a Parseval identity with the weights `w₁, …, w₆`.  Then
`κ r d₁ (d₃ v₄ - v₃ d₄) [P ((w₂ + w₆) - (w₁ + w₅)) - L (1 - w₃ - w₄)] = 0` with
`P = Im (Z₂ Z₃) Im (Z₂ Z₄)` and `L = R₂ (a₃ ⬝ a₄) - Re (Z₂ Z₃) Re (Z₂ Z₄)`.  The number `L` is the
link form of `a₃, a₄` at the center `a₂`.

The proof.  The Parseval identity at four pairs of vectors: the kernel vectors of the gaps of
the complementary transversals `135 | 246`, `145 | 236`, `235 | 146` and `245 | 136`.  The sum
with the signs `+, -, +, -` is the claim.  It is a polynomial identity in the phase letters.
No weight has a sign in the statement.  Blind to the field. -/
theorem master_identity {a1 a2 a3 a4 a5 a6 : Fin 3 → ℝ} {r v1 d1 v2 d2 v3 d3 v4 d4 κ : ℝ}
    (h : IsOctaChart a1 a2 a3 a4 a5 a6 r v1 d1 v2 d2 v3 d3 v4 d4 κ) {w1 w2 w3 w4 w5 w6 : ℝ}
    (hpars : w1 • atomMatrix a1 + w2 • atomMatrix a2 + w3 • atomMatrix a3 + w4 • atomMatrix a4
      + w5 • atomMatrix a5 + w6 • atomMatrix a6 = 1) :
    κ * r * d1 * (d3 * v4 - v3 * d4)
        * ((d2 * v3 + v2 * d3) * (d2 * v4 + v2 * d4) * ((w2 + w6) - (w1 + w5))
          - ((v2 ^ 2 + d2 ^ 2) * (a3 ⬝ᵥ a4) - (v2 * v3 - d2 * d3) * (v2 * v4 - d2 * d4))
            * (1 - w3 - w4)) = 0 := by
  have e15 : a1 ⬝ᵥ a5 = r * v1 := by rw [dotProduct_comm]; exact h.d51
  have e25 : a2 ⬝ᵥ a5 = r * v2 := by rw [dotProduct_comm]; exact h.d52
  have e35 : a3 ⬝ᵥ a5 = r * v3 := by rw [dotProduct_comm]; exact h.d53
  have e45 : a4 ⬝ᵥ a5 = r * v4 := by rw [dotProduct_comm]; exact h.d54
  have e31 : a3 ⬝ᵥ a1 = v1 * v3 - d1 * d3 := by rw [dotProduct_comm]; exact h.d13
  have e41 : a4 ⬝ᵥ a1 = v1 * v4 - d1 * d4 := by rw [dotProduct_comm]; exact h.d14
  have e32 : a3 ⬝ᵥ a2 = v2 * v3 - d2 * d3 := by rw [dotProduct_comm]; exact h.d23
  have e42 : a4 ⬝ᵥ a2 = v2 * v4 - d2 * d4 := by rw [dotProduct_comm]; exact h.d24
  have e16 := h.d61
  have e26 := h.d62
  have e36 := h.d63
  have e46 := h.d64
  rw [dotProduct_comm] at e16 e26 e36 e46
  have hp1 := parseval_six hpars
    ((d1 * v3 + v1 * d3) • a5 - (r * d3) • a1 - (r * d1) • a3)
    ((κ * (v4 ^ 2 + d4 ^ 2) * (d2 * v3 + v2 * d3)) • a2
      - (κ * (v2 ^ 2 + d2 ^ 2) * (d3 * v4 - v3 * d4)) • a4 - (d2 * v4 + v2 * d4) • a6)
  have hp2 := parseval_six hpars
    ((d1 * v4 + v1 * d4) • a5 - (r * d4) • a1 - (r * d1) • a4)
    ((κ * (v3 ^ 2 + d3 ^ 2) * (d2 * v4 + v2 * d4)) • a2
      + (κ * (v2 ^ 2 + d2 ^ 2) * (d3 * v4 - v3 * d4)) • a3 - (d2 * v3 + v2 * d3) • a6)
  have hp3 := parseval_six hpars
    ((d2 * v3 + v2 * d3) • a5 - (r * d3) • a2 - (r * d2) • a3)
    ((κ * ((d1 * v2 + v1 * d2) * (v3 * v4 - d3 * d4)
        + (v1 * v2 - d1 * d2) * (d3 * v4 + v3 * d4))) • a4
      - (κ * (v4 ^ 2 + d4 ^ 2) * (d2 * v3 + v2 * d3)) • a1 - (d1 * v4 + v1 * d4) • a6)
  have hp4 := parseval_six hpars
    ((d2 * v4 + v2 * d4) • a5 - (r * d4) • a2 - (r * d2) • a4)
    ((κ * ((d1 * v2 + v1 * d2) * (v3 * v4 - d3 * d4)
        + (v1 * v2 - d1 * d2) * (d3 * v4 + v3 * d4))) • a3
      - (κ * (v3 ^ 2 + d3 ^ 2) * (d2 * v4 + v2 * d4)) • a1 - (d1 * v3 + v1 * d3) • a6)
  simp only [dotProduct_add, dotProduct_sub, sub_dotProduct, dotProduct_smul,
    smul_dotProduct, smul_eq_mul, dotProduct_comm a2 a1, dotProduct_comm a4 a3,
    dotProduct_comm a6 a5, h.n1, h.n2, h.n3, h.n4, h.n5, h.n6, h.d51, h.d52, h.d53, h.d54,
    h.d13, h.d14, h.d23, h.d24, h.d61, h.d62, h.d63, h.d64, e15, e25, e35, e45, e31, e41, e32,
    e42, e16, e26, e36, e46] at hp1 hp2 hp3 hp4
  linear_combination (-1 / 2 : ℝ) * hp1 + (1 / 2 : ℝ) * hp2 - (1 / 2 : ℝ) * hp3
    + (1 / 2 : ℝ) * hp4

open LinkConfig in
/-- **THEOREM E2, THE SECOND PART: THE TRIPLE `a₂, a₃, a₄` IS ABOVE.**  Six atoms on the chart
`(O*)` have a Parseval identity.  The scales `κ, r, d₁`, the number `d₃ v₄ - v₃ d₄` and the two
numbers `Im (Z₂ Z₃)`, `Im (Z₂ Z₄)` are not zero.  The weights `w₁, w₂, w₅, w₆` are positive and
the sum of the six weights is below one.  Then the gap of `a₂, a₃, a₄` is positive definite.

The proof.  The master identity and the sign step give `L² < P²`.  The number `L` is the link
form of `a₃, a₄` at the center `a₂`, and `P²` is the product of the two link excesses.
Real-only. -/
theorem posDef_gap_of_chart {a1 a2 a3 a4 a5 a6 : Fin 3 → ℝ} {r v1 d1 v2 d2 v3 d3 v4 d4 κ : ℝ}
    (h : IsOctaChart a1 a2 a3 a4 a5 a6 r v1 d1 v2 d2 v3 d3 v4 d4 κ) {w1 w2 w3 w4 w5 w6 : ℝ}
    (hpars : w1 • atomMatrix a1 + w2 • atomMatrix a2 + w3 • atomMatrix a3 + w4 • atomMatrix a4
      + w5 • atomMatrix a5 + w6 • atomMatrix a6 = 1)
    (hκ : κ ≠ 0) (hr : r ≠ 0) (hd1 : d1 ≠ 0) (hD : d3 * v4 - v3 * d4 ≠ 0)
    (hS3 : d2 * v3 + v2 * d3 ≠ 0) (hS4 : d2 * v4 + v2 * d4 ≠ 0)
    (hw1 : 0 < w1) (hw2 : 0 < w2) (hw5 : 0 < w5) (hw6 : 0 < w6)
    (hW : w1 + w2 + w3 + w4 + w5 + w6 < 1) : (lightTripleGap a2 a3 a4).PosDef := by
  have hM := master_identity h hpars
  have hfac : κ * r * d1 * (d3 * v4 - v3 * d4) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hκ hr) hd1) hD
  have hM' := sub_eq_zero.mp ((mul_eq_zero.mp hM).resolve_left hfac)
  have hlt := sq_lt_sq_of_master hw1 hw2 hw5 hw6 hW (mul_ne_zero hS3 hS4) hM'
  have hR2 : 0 < v2 ^ 2 + d2 ^ 2 := by
    rcases (add_nonneg (sq_nonneg v2) (sq_nonneg d2)).lt_or_eq with hpos | hzero
    · exact hpos
    · exfalso
      have hv : v2 = 0 := by nlinarith [sq_nonneg v2, sq_nonneg d2]
      have hd : d2 = 0 := by nlinarith [sq_nonneg v2, sq_nonneg d2]
      apply hS3
      rw [hv, hd]
      ring
  have hz : 1 < a2 ⬝ᵥ a2 := by
    rw [h.n2]
    linarith
  have hE3 : linkExcess a2 a3 = (d2 * v3 + v2 * d3) ^ 2 := by
    simp only [linkExcess, linkForm, h.n2, h.n3, h.d23]
    ring
  have hE4 : linkExcess a2 a4 = (d2 * v4 + v2 * d4) ^ 2 := by
    simp only [linkExcess, linkForm, h.n2, h.n4, h.d24]
    ring
  have hL : linkForm a2 a3 a4 = (v2 ^ 2 + d2 ^ 2) * (a3 ⬝ᵥ a4)
      - (v2 * v3 - d2 * d3) * (v2 * v4 - d2 * d4) := by
    simp only [linkForm, h.n2, h.d23, h.d24]
    ring
  refine posDef_gap_of_link hz ?_ ?_
  · rw [hE3]
    exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hS3))
  · rw [hE3, hE4, hL]
    have e : (d2 * v3 + v2 * d3) ^ 2 * (d2 * v4 + v2 * d4) ^ 2
        = ((d2 * v3 + v2 * d3) * (d2 * v4 + v2 * d4)) ^ 2 := by ring
    rw [e]
    exact hlt

/-! ## Lemma CHART with complex numbers -/

section Chart

open scoped ComplexConjugate

/-- **LEMMA CHART, THE CORE (OC3, section 3, the row `(Oa)`).**  The numbers `Z_x` are the
phases of the hub `5` and the numbers `W_x` are the phases of the hub `6`.  The four products
are `W₁ W₃ = Z₁ Z₃`, `W₁ W₄ = Z₁ Z₄`, `W₂ W₃ = conj (Z₂ Z₃)` and `W₂ conj W₄ = Z₂ Z₄`, and
`|W₃| = |Z₃|`.  Then there is a real number `k` with `k² |Z₂|² |Z₃|² |Z₄|² = 1` and
`W₁ = k Z₁ Z₂ Z₃ Z₄`, `W₂ = k |Z₂|² conj Z₃ Z₄`, `W₃ = k |Z₃|² conj (Z₂ Z₄)`,
`W₄ = k |Z₄|² conj (Z₂ Z₃)`.

The proof.  The first two products give `W₃ Z₄ = W₄ Z₃`.  With the last two products the number
`W₃ Z₂ Z₄` is real.  Call it `t`.  Then `t² = |Z₂|² |Z₃|² |Z₄|²` and `k = t / t²`. -/
theorem chart_core {Z1 Z2 Z3 Z4 W1 W2 W3 W4 : ℂ} (hZ2 : Z2 ≠ 0) (hZ3 : Z3 ≠ 0) (hZ4 : Z4 ≠ 0)
    (hW1 : W1 ≠ 0) (hW3 : W3 ≠ 0) (hn3 : Complex.normSq W3 = Complex.normSq Z3)
    (h13 : W1 * W3 = Z1 * Z3) (h14 : W1 * W4 = Z1 * Z4)
    (h23 : W2 * W3 = conj (Z2 * Z3)) (h24 : W2 * conj W4 = Z2 * Z4) :
    ∃ k : ℝ, k ^ 2 * (Complex.normSq Z2 * Complex.normSq Z3 * Complex.normSq Z4) = 1 ∧
      W1 = (k : ℂ) * (Z1 * Z2 * Z3 * Z4) ∧
      W2 = (k : ℂ) * (Complex.normSq Z2 : ℂ) * (conj Z3 * Z4) ∧
      W3 = (k : ℂ) * (Complex.normSq Z3 : ℂ) * (conj Z2 * conj Z4) ∧
      W4 = (k : ℂ) * (Complex.normSq Z4 : ℂ) * (conj Z2 * conj Z3) := by
  have m2 : Z2 * conj Z2 = (Complex.normSq Z2 : ℂ) := Complex.mul_conj Z2
  have m3 : Z3 * conj Z3 = (Complex.normSq Z3 : ℂ) := Complex.mul_conj Z3
  have m4 : Z4 * conj Z4 = (Complex.normSq Z4 : ℂ) := Complex.mul_conj Z4
  have p2 : 0 < Complex.normSq Z2 := Complex.normSq_pos.mpr hZ2
  have p3 : 0 < Complex.normSq Z3 := Complex.normSq_pos.mpr hZ3
  have p4 : 0 < Complex.normSq Z4 := Complex.normSq_pos.mpr hZ4
  have s1 : W3 * Z4 = W4 * Z3 := by
    have e : W1 * (W3 * Z4 - W4 * Z3) = 0 := by linear_combination Z4 * h13 - Z3 * h14
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hW1)
  have h23' : W2 * W3 = conj Z2 * conj Z3 := by rw [h23, map_mul]
  have s1c : conj W3 * conj Z4 = conj W4 * conj Z3 := by
    have e := congrArg conj s1
    rwa [map_mul, map_mul] at e
  have ht : conj (W3 * Z2 * Z4) = W3 * Z2 * Z4 := by
    rw [map_mul, map_mul]
    linear_combination (conj Z2) * s1c - (conj W4) * h23' + W3 * h24
  obtain ⟨tr, htr⟩ := Complex.conj_eq_iff_real.mp ht
  have hnorm : tr * tr = Complex.normSq Z3 * Complex.normSq Z2 * Complex.normSq Z4 := by
    have e := congrArg Complex.normSq htr
    rw [Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal, hn3] at e
    exact e.symm
  have hprod : 0 < Complex.normSq Z2 * Complex.normSq Z3 * Complex.normSq Z4 :=
    mul_pos (mul_pos p2 p3) p4
  obtain ⟨k, hk⟩ : ∃ k : ℝ,
      k * (Complex.normSq Z2 * Complex.normSq Z3 * Complex.normSq Z4) = tr :=
    ⟨tr / (Complex.normSq Z2 * Complex.normSq Z3 * Complex.normSq Z4),
      div_mul_cancel₀ _ hprod.ne'⟩
  have hk2 : k ^ 2 * (Complex.normSq Z2 * Complex.normSq Z3 * Complex.normSq Z4) = 1 := by
    have e : (Complex.normSq Z2 * Complex.normSq Z3 * Complex.normSq Z4)
        * (k ^ 2 * (Complex.normSq Z2 * Complex.normSq Z3 * Complex.normSq Z4) - 1) = 0 := by
      linear_combination
        (k * (Complex.normSq Z2 * Complex.normSq Z3 * Complex.normSq Z4) + tr) * hk + hnorm
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hprod.ne')
  have hkt : k * tr = 1 := by linear_combination hk2 - k * hk
  have hkC : (k : ℂ) * ((Complex.normSq Z2 : ℂ) * (Complex.normSq Z3 : ℂ)
      * (Complex.normSq Z4 : ℂ)) = (tr : ℂ) := by exact_mod_cast hk
  have hktC : (k : ℂ) * (tr : ℂ) = 1 := by exact_mod_cast hkt
  have hne24 : (Complex.normSq Z2 : ℂ) * (Complex.normSq Z4 : ℂ) ≠ 0 := by
    exact_mod_cast (mul_pos p2 p4).ne'
  have hW3f : W3 = (k : ℂ) * (Complex.normSq Z3 : ℂ) * (conj Z2 * conj Z4) := by
    have e : (Complex.normSq Z2 : ℂ) * (Complex.normSq Z4 : ℂ)
        * (W3 - (k : ℂ) * (Complex.normSq Z3 : ℂ) * (conj Z2 * conj Z4)) = 0 := by
      linear_combination (-(W3 * (Complex.normSq Z4 : ℂ))) * m2 - (W3 * Z2 * conj Z2) * m4
        + (conj Z2 * conj Z4) * htr - (conj Z2 * conj Z4) * hkC
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hne24)
  have hW4f : W4 = (k : ℂ) * (Complex.normSq Z4 : ℂ) * (conj Z2 * conj Z3) := by
    have e : Z3 * (W4 - (k : ℂ) * (Complex.normSq Z4 : ℂ) * (conj Z2 * conj Z3)) = 0 := by
      linear_combination (-1 : ℂ) * s1 + Z4 * hW3f
        + ((k : ℂ) * (Complex.normSq Z3 : ℂ) * conj Z2) * m4
        - ((k : ℂ) * (Complex.normSq Z4 : ℂ) * conj Z2) * m3
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hZ3)
  have hW1f : W1 = (k : ℂ) * (Z1 * Z2 * Z3 * Z4) := by
    have e : W3 * (W1 - (k : ℂ) * (Z1 * Z2 * Z3 * Z4)) = 0 := by
      linear_combination h13 - ((k : ℂ) * Z1 * Z3) * htr - (Z1 * Z3) * hktC
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hW3)
  have hW2f : W2 = (k : ℂ) * (Complex.normSq Z2 : ℂ) * (conj Z3 * Z4) := by
    have e : Z2 * W3 * (W2 - (k : ℂ) * (Complex.normSq Z2 : ℂ) * (conj Z3 * Z4)) = 0 := by
      linear_combination Z2 * h23' + (conj Z3) * m2
        - ((k : ℂ) * (Complex.normSq Z2 : ℂ) * conj Z3) * htr
        - ((Complex.normSq Z2 : ℂ) * conj Z3) * hktC
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (mul_ne_zero hZ2 hW3))
  exact ⟨k, hk2, hW1f, hW2f, hW3f, hW4f⟩

/-- **A case of Lemma CHART with a real phase (1).**  The four products are `W₁ W₃ = Z₁ Z₃`,
`W₁ W₄ = Z₁ Z₄`, `W₂ W₃ = Z₂ Z₃` and `W₂ conj W₄ = Z₂ Z₄`.  Then `W₄` is real. -/
theorem im_eq_zero_of_products_one {Z1 Z2 Z3 Z4 W1 W2 W3 W4 : ℂ} (hZ2 : Z2 ≠ 0) (hZ3 : Z3 ≠ 0)
    (hW1 : W1 ≠ 0) (h13 : W1 * W3 = Z1 * Z3) (h14 : W1 * W4 = Z1 * Z4)
    (h23 : W2 * W3 = Z2 * Z3) (h24 : W2 * conj W4 = Z2 * Z4) : W4.im = 0 := by
  have s1 : W3 * Z4 = W4 * Z3 := by
    have e : W1 * (W3 * Z4 - W4 * Z3) = 0 := by linear_combination Z4 * h13 - Z3 * h14
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hW1)
  have s3 : Z3 * conj W4 = Z4 * W3 := by
    have e : Z2 * (Z3 * conj W4 - Z4 * W3) = 0 := by
      linear_combination (-(conj W4)) * h23 + W3 * h24
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hZ2)
  have e : Z3 * (conj W4 - W4) = 0 := by linear_combination s3 + s1
  exact Complex.conj_eq_iff_im.mp (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hZ3))

/-- **A case of Lemma CHART with a real phase (2).**  The four products are `W₁ W₃ = Z₁ Z₃`,
`W₁ W₄ = Z₁ Z₄`, `W₂ W₃ = Z₂ Z₃` and `W₂ conj W₄ = conj (Z₂ Z₄)`.  Then `W₂` is real. -/
theorem im_eq_zero_of_products_two {Z1 Z2 Z3 Z4 W1 W2 W3 W4 : ℂ} (hZ3 : Z3 ≠ 0)
    (hW1 : W1 ≠ 0) (hW4 : W4 ≠ 0) (h13 : W1 * W3 = Z1 * Z3) (h14 : W1 * W4 = Z1 * Z4)
    (h23 : W2 * W3 = Z2 * Z3) (h24 : W2 * conj W4 = conj (Z2 * Z4)) : W2.im = 0 := by
  have s1 : W3 * Z4 = W4 * Z3 := by
    have e : W1 * (W3 * Z4 - W4 * Z3) = 0 := by linear_combination Z4 * h13 - Z3 * h14
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hW1)
  have s4 : W2 * W4 = Z2 * Z4 := by
    have e : Z3 * (W2 * W4 - Z2 * Z4) = 0 := by linear_combination Z4 * h23 - W2 * s1
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hZ3)
  have c24 : conj W2 * W4 = Z2 * Z4 := by
    have e := congrArg conj h24
    simpa only [map_mul, Complex.conj_conj] using e
  have e : (conj W2 - W2) * W4 = 0 := by linear_combination c24 - s4
  exact Complex.conj_eq_iff_im.mp (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right hW4))

/-- **A case of Lemma CHART with a real phase (3).**  The four products are `W₁ W₃ = Z₁ Z₃`,
`W₁ W₄ = Z₁ Z₄`, `W₂ W₃ = conj (Z₂ Z₃)` and `W₂ conj W₄ = conj (Z₂ Z₄)`.  Then `W₃` is real. -/
theorem im_eq_zero_of_products_three {Z1 Z2 Z3 Z4 W1 W2 W3 W4 : ℂ} (hZ4 : Z4 ≠ 0)
    (hW1 : W1 ≠ 0) (hW2 : W2 ≠ 0) (h13 : W1 * W3 = Z1 * Z3) (h14 : W1 * W4 = Z1 * Z4)
    (h23 : W2 * W3 = conj (Z2 * Z3)) (h24 : W2 * conj W4 = conj (Z2 * Z4)) : W3.im = 0 := by
  have s1 : W3 * Z4 = W4 * Z3 := by
    have e : W1 * (W3 * Z4 - W4 * Z3) = 0 := by linear_combination Z4 * h13 - Z3 * h14
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hW1)
  have c23 : conj W2 * conj W3 = Z2 * Z3 := by
    have e := congrArg conj h23
    simpa only [map_mul, Complex.conj_conj] using e
  have c24 : conj W2 * W4 = Z2 * Z4 := by
    have e := congrArg conj h24
    simpa only [map_mul, Complex.conj_conj] using e
  have hc2 : conj W2 ≠ 0 := fun h0 => hW2 (by simpa using h0)
  have s5 : W4 * Z3 = conj W3 * Z4 := by
    have e : conj W2 * (W4 * Z3 - conj W3 * Z4) = 0 := by
      linear_combination Z3 * c24 - Z4 * c23
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hc2)
  have e : (conj W3 - W3) * Z4 = 0 := by linear_combination (-1 : ℂ) * s1 - s5
  exact Complex.conj_eq_iff_im.mp (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right hZ4))

/-- **A case of Lemma CHART with a real phase (4).**  The four products are `W₁ W₃ = Z₁ Z₃`,
`W₁ W₄ = conj (Z₁ Z₄)`, `W₂ W₃ = Z₂ Z₃` and `W₂ conj W₄ = Z₂ Z₄`.  Then `W₁` is real. -/
theorem im_eq_zero_of_products_four {Z1 Z2 Z3 Z4 W1 W2 W3 W4 : ℂ} (hZ2 : Z2 ≠ 0)
    (hW3 : W3 ≠ 0) (hW4 : W4 ≠ 0) (h13 : W1 * W3 = Z1 * Z3)
    (h14 : W1 * W4 = conj (Z1 * Z4)) (h23 : W2 * W3 = Z2 * Z3)
    (h24 : W2 * conj W4 = Z2 * Z4) : W1.im = 0 := by
  have s6 : W1 * Z2 = W2 * Z1 := by
    have e : W3 * (W1 * Z2 - W2 * Z1) = 0 := by linear_combination Z2 * h13 - Z1 * h23
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hW3)
  have c14 : conj W1 * conj W4 = Z1 * Z4 := by
    have e := congrArg conj h14
    simpa only [map_mul, Complex.conj_conj] using e
  have hc4 : conj W4 ≠ 0 := fun h0 => hW4 (by simpa using h0)
  have s7 : W2 * Z1 = conj W1 * Z2 := by
    have e : conj W4 * (W2 * Z1 - conj W1 * Z2) = 0 := by
      linear_combination Z1 * h24 - Z2 * c14
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hc4)
  have e : (conj W1 - W1) * Z2 = 0 := by linear_combination (-1 : ℂ) * s6 - s7
  exact Complex.conj_eq_iff_im.mp (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right hZ2))

/-! ## From the phases to the chart -/

/-- The phase data of a hub with the labels `1` and `2` in the opposite order. -/
theorem isPhase_swap12 {z a₁ a₂ a₃ a₄ : Fin 3 → ℝ} {r v₁ v₂ v₃ v₄ δ₁ δ₂ δ₃ δ₄ : ℝ}
    (h : TwoHub.IsPhase z a₁ a₂ a₃ a₄ r v₁ v₂ v₃ v₄ δ₁ δ₂ δ₃ δ₄) :
    TwoHub.IsPhase z a₂ a₁ a₃ a₄ r v₂ v₁ v₃ v₄ δ₂ δ₁ δ₃ δ₄ where
  r_pos := h.r_pos
  r_sq := h.r_sq
  dot₁ := h.dot₂
  dot₂ := h.dot₁
  dot₃ := h.dot₃
  dot₄ := h.dot₄
  norm₁ := h.norm₂
  norm₂ := h.norm₁
  norm₃ := h.norm₃
  norm₄ := h.norm₄
  re₁₃ := h.re₂₃
  re₁₄ := h.re₂₄
  re₂₃ := h.re₁₃
  re₂₄ := h.re₁₄
  ne₁ := h.ne₂
  ne₂ := h.ne₁
  ne₃ := h.ne₃
  ne₄ := h.ne₄

/-- The phase data of a hub with the two pairs `1, 2` and `3, 4` in the opposite order. -/
theorem isPhase_swapPairs {z a₁ a₂ a₃ a₄ : Fin 3 → ℝ} {r v₁ v₂ v₃ v₄ δ₁ δ₂ δ₃ δ₄ : ℝ}
    (h : TwoHub.IsPhase z a₁ a₂ a₃ a₄ r v₁ v₂ v₃ v₄ δ₁ δ₂ δ₃ δ₄) :
    TwoHub.IsPhase z a₃ a₄ a₁ a₂ r v₃ v₄ v₁ v₂ δ₃ δ₄ δ₁ δ₂ where
  r_pos := h.r_pos
  r_sq := h.r_sq
  dot₁ := h.dot₃
  dot₂ := h.dot₄
  dot₃ := h.dot₁
  dot₄ := h.dot₂
  norm₁ := h.norm₃
  norm₂ := h.norm₄
  norm₃ := h.norm₁
  norm₄ := h.norm₂
  re₁₃ := by rw [dotProduct_comm]; linear_combination h.re₁₃
  re₁₄ := by rw [dotProduct_comm]; linear_combination h.re₂₃
  re₂₃ := by rw [dotProduct_comm]; linear_combination h.re₁₄
  re₂₄ := by rw [dotProduct_comm]; linear_combination h.re₂₄
  ne₁ := h.ne₃
  ne₂ := h.ne₄
  ne₃ := h.ne₁
  ne₄ := h.ne₂

/-- **The chart `(O*)` from the phase data of the hub `5` and the row `(Oa)` of the atom `6`.**
The numbers `u_x` are the dot products of `a₆` with `a_x` over the scale `r₆`.  The scale of
the chart is `κ = r₆ k`. -/
theorem isOctaChart_of_phase {a1 a2 a3 a4 a5 a6 : Fin 3 → ℝ}
    {r v1 v2 v3 v4 d1 d2 d3 d4 r6 k u1 u2 u3 u4 : ℝ}
    (hP : TwoHub.IsPhase a5 a1 a2 a3 a4 r v1 v2 v3 v4 d1 d2 d3 d4)
    (hr6 : r6 ^ 2 = a6 ⬝ᵥ a6 - 1) (hu1 : r6 * u1 = a6 ⬝ᵥ a1) (hu2 : r6 * u2 = a6 ⬝ᵥ a2)
    (hu3 : r6 * u3 = a6 ⬝ᵥ a3) (hu4 : r6 * u4 = a6 ⬝ᵥ a4)
    (hk : k ^ 2 * ((v2 ^ 2 + d2 ^ 2) * (v3 ^ 2 + d3 ^ 2) * (v4 ^ 2 + d4 ^ 2)) = 1)
    (e1 : u1 = k * ((v1 * v2 - d1 * d2) * (v3 * v4 - d3 * d4)
      - (d1 * v2 + v1 * d2) * (d3 * v4 + v3 * d4)))
    (e2 : u2 = k * ((v2 ^ 2 + d2 ^ 2) * (v3 * v4 + d3 * d4)))
    (e3 : u3 = k * ((v3 ^ 2 + d3 ^ 2) * (v2 * v4 - d2 * d4)))
    (e4 : u4 = k * ((v4 ^ 2 + d4 ^ 2) * (v2 * v3 - d2 * d3))) :
    IsOctaChart a1 a2 a3 a4 a5 a6 r v1 d1 v2 d2 v3 d3 v4 d4 (r6 * k) where
  n1 := by linarith [hP.norm₁]
  n2 := by linarith [hP.norm₂]
  n3 := by linarith [hP.norm₃]
  n4 := by linarith [hP.norm₄]
  n5 := by linarith [hP.r_sq]
  n6 := by linear_combination (-1 : ℝ) * hr6 - r6 ^ 2 * hk
  d51 := hP.dot₁.symm
  d52 := hP.dot₂.symm
  d53 := hP.dot₃.symm
  d54 := hP.dot₄.symm
  d13 := hP.re₁₃.symm
  d14 := hP.re₁₄.symm
  d23 := hP.re₂₃.symm
  d24 := hP.re₂₄.symm
  d61 := by rw [← hu1, e1]; ring
  d62 := by rw [← hu2, e2]; ring
  d63 := by rw [← hu3, e3]; ring
  d64 := by rw [← hu4, e4]; ring

/-- **THE ROW `(Oa)` HAS A TRIPLE ABOVE.**  The hub `a₅` has phase data on `a₁, a₂, a₃, a₄` with
the complex numbers `Z_x = v_x + i d_x`.  The atom `a₆` has the numbers `W_x` with
`a₆ ⬝ a_x = r₆ Re W_x` and the four products of the row `(Oa)`.  The numbers `W₂, W₃, W₄` are
not real.  Six atoms have a Parseval identity, the weights `w₁, w₂, w₅, w₆` are positive and
the weight sum is below one.  Then the gap of `a₂, a₃, a₄` is positive definite.  The statement
has the form of a contradiction: the hypothesis `hnot` tells that this gap is not positive
definite. -/
theorem false_of_core {a1 a2 a3 a4 a5 a6 : Fin 3 → ℝ} {r v1 v2 v3 v4 d1 d2 d3 d4 r6 : ℝ}
    {W1 W2 W3 W4 : ℂ} (hP : TwoHub.IsPhase a5 a1 a2 a3 a4 r v1 v2 v3 v4 d1 d2 d3 d4)
    (hr6 : r6 ^ 2 = a6 ⬝ᵥ a6 - 1) (hr60 : r6 ≠ 0)
    (hu1 : r6 * W1.re = a6 ⬝ᵥ a1) (hu2 : r6 * W2.re = a6 ⬝ᵥ a2)
    (hu3 : r6 * W3.re = a6 ⬝ᵥ a3) (hu4 : r6 * W4.re = a6 ⬝ᵥ a4)
    (hW1 : W1 ≠ 0) (hW3 : W3 ≠ 0)
    (hn3 : Complex.normSq W3 = Complex.normSq (⟨v3, d3⟩ : ℂ))
    (hi2 : W2.im ≠ 0) (hi3 : W3.im ≠ 0) (hi4 : W4.im ≠ 0)
    (h13 : W1 * W3 = (⟨v1, d1⟩ : ℂ) * ⟨v3, d3⟩) (h14 : W1 * W4 = (⟨v1, d1⟩ : ℂ) * ⟨v4, d4⟩)
    (h23 : W2 * W3 = conj ((⟨v2, d2⟩ : ℂ) * ⟨v3, d3⟩))
    (h24 : W2 * conj W4 = (⟨v2, d2⟩ : ℂ) * ⟨v4, d4⟩)
    {w1 w2 w3 w4 w5 w6 : ℝ}
    (hpars : w1 • atomMatrix a1 + w2 • atomMatrix a2 + w3 • atomMatrix a3 + w4 • atomMatrix a4
      + w5 • atomMatrix a5 + w6 • atomMatrix a6 = 1)
    (hw1 : 0 < w1) (hw2 : 0 < w2) (hw5 : 0 < w5) (hw6 : 0 < w6)
    (hW : w1 + w2 + w3 + w4 + w5 + w6 < 1)
    (hnot : ¬ (lightTripleGap a2 a3 a4).PosDef) : False := by
  have hZ2 : (⟨v2, d2⟩ : ℂ) ≠ 0 := fun h0 => hP.ne₂ (by simpa using congrArg Complex.im h0)
  have hZ3 : (⟨v3, d3⟩ : ℂ) ≠ 0 := fun h0 => hP.ne₃ (by simpa using congrArg Complex.im h0)
  have hZ4 : (⟨v4, d4⟩ : ℂ) ≠ 0 := fun h0 => hP.ne₄ (by simpa using congrArg Complex.im h0)
  obtain ⟨k, hk2, f1, f2, f3, f4⟩ := chart_core hZ2 hZ3 hZ4 hW1 hW3 hn3 h13 h14 h23 h24
  rw [Complex.normSq_mk, Complex.normSq_mk, Complex.normSq_mk] at hk2
  have hk' : k ^ 2 * ((v2 ^ 2 + d2 ^ 2) * (v3 ^ 2 + d3 ^ 2) * (v4 ^ 2 + d4 ^ 2)) = 1 := by
    linear_combination hk2
  have e1 : W1.re = k * ((v1 * v2 - d1 * d2) * (v3 * v4 - d3 * d4)
      - (d1 * v2 + v1 * d2) * (d3 * v4 + v3 * d4)) := by
    rw [f1]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have e2 : W2.re = k * ((v2 ^ 2 + d2 ^ 2) * (v3 * v4 + d3 * d4)) := by
    rw [f2]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im, Complex.normSq_mk]
    ring
  have e3 : W3.re = k * ((v3 ^ 2 + d3 ^ 2) * (v2 * v4 - d2 * d4)) := by
    rw [f3]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im, Complex.normSq_mk]
    ring
  have e4 : W4.re = k * ((v4 ^ 2 + d4 ^ 2) * (v2 * v3 - d2 * d3)) := by
    rw [f4]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im, Complex.normSq_mk]
    ring
  have i2 : W2.im = k * ((v2 ^ 2 + d2 ^ 2) * (v3 * d4 - d3 * v4)) := by
    rw [f2]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im, Complex.normSq_mk]
    ring
  have i3 : W3.im = -(k * ((v3 ^ 2 + d3 ^ 2) * (d2 * v4 + v2 * d4))) := by
    rw [f3]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im, Complex.normSq_mk]
    ring
  have i4 : W4.im = -(k * ((v4 ^ 2 + d4 ^ 2) * (d2 * v3 + v2 * d3))) := by
    rw [f4]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im, Complex.normSq_mk]
    ring
  have hchart := isOctaChart_of_phase hP hr6 hu1 hu2 hu3 hu4 hk' e1 e2 e3 e4
  have hk0 : k ≠ 0 := by
    intro h0
    rw [h0] at hk'
    norm_num at hk'
  have hD : d3 * v4 - v3 * d4 ≠ 0 := by
    intro h0
    apply hi2
    rw [i2]
    linear_combination (-(k * (v2 ^ 2 + d2 ^ 2))) * h0
  have hS4 : d2 * v4 + v2 * d4 ≠ 0 := by
    intro h0
    apply hi3
    rw [i3]
    linear_combination (-(k * (v3 ^ 2 + d3 ^ 2))) * h0
  have hS3 : d2 * v3 + v2 * d3 ≠ 0 := by
    intro h0
    apply hi4
    rw [i4]
    linear_combination (-(k * (v4 ^ 2 + d4 ^ 2))) * h0
  exact hnot (posDef_gap_of_chart hchart hpars (mul_ne_zero hr60 hk0) hP.r_pos.ne' hP.ne₁ hD
    hS3 hS4 hw1 hw2 hw5 hw6 hW)

/-- A product is equal to a number or to its conjugate.  Then the product of the two
conjugates is equal to the same number or to its conjugate. -/
theorem conj_mul_alt {A B Y : ℂ} (h : A * B = Y ∨ A * B = conj Y) :
    conj A * conj B = Y ∨ conj A * conj B = conj Y := by
  rw [← map_mul]
  rcases h with h | h
  · right
    rw [h]
  · left
    rw [h, Complex.conj_conj]

/-- **LEMMA CHART, THE EIGHT CASES (OC3, section 3).**  The hub `a₅` has phase data with the
numbers `Z_x = v_x + i d_x`.  The atom `a₆` has the numbers `W_x` with `|W_x| = |Z_x|`,
`a₆ ⬝ a_x = r₆ Re W_x` and no `W_x` is real.  The first product is `W₁ W₃ = Z₁ Z₃`.  Each of the
products `W₁ W₄`, `W₂ W₃` and `W₂ conj W₄` is the product of the numbers `Z` or its conjugate.
Six atoms have a Parseval identity with positive weights and a weight sum below one.  Then one
of the four gaps of the triples `234`, `134`, `412`, `312` is positive definite.

The proof.  Four of the eight cases give a real number `W_x`.  The four other cases are the
rows `(Oa)`, `(Ob)`, `(34)(Ob)` and `(12)(Oa)`.  Each one is `Gtz.OctaTwoFaces.false_of_core`
after a change of the labels. -/
theorem false_of_products {a1 a2 a3 a4 a5 a6 : Fin 3 → ℝ} {r v1 v2 v3 v4 d1 d2 d3 d4 r6 : ℝ}
    {W1 W2 W3 W4 : ℂ} (hP : TwoHub.IsPhase a5 a1 a2 a3 a4 r v1 v2 v3 v4 d1 d2 d3 d4)
    (hr6 : r6 ^ 2 = a6 ⬝ᵥ a6 - 1) (hr60 : r6 ≠ 0)
    (hu1 : r6 * W1.re = a6 ⬝ᵥ a1) (hu2 : r6 * W2.re = a6 ⬝ᵥ a2)
    (hu3 : r6 * W3.re = a6 ⬝ᵥ a3) (hu4 : r6 * W4.re = a6 ⬝ᵥ a4)
    (hn1 : Complex.normSq W1 = Complex.normSq (⟨v1, d1⟩ : ℂ))
    (hn3 : Complex.normSq W3 = Complex.normSq (⟨v3, d3⟩ : ℂ))
    (hi1 : W1.im ≠ 0) (hi2 : W2.im ≠ 0) (hi3 : W3.im ≠ 0) (hi4 : W4.im ≠ 0)
    (h13 : W1 * W3 = (⟨v1, d1⟩ : ℂ) * ⟨v3, d3⟩)
    (h14 : W1 * W4 = (⟨v1, d1⟩ : ℂ) * ⟨v4, d4⟩
      ∨ W1 * W4 = conj ((⟨v1, d1⟩ : ℂ) * ⟨v4, d4⟩))
    (h23 : W2 * W3 = (⟨v2, d2⟩ : ℂ) * ⟨v3, d3⟩
      ∨ W2 * W3 = conj ((⟨v2, d2⟩ : ℂ) * ⟨v3, d3⟩))
    (h24 : W2 * conj W4 = (⟨v2, d2⟩ : ℂ) * ⟨v4, d4⟩
      ∨ W2 * conj W4 = conj ((⟨v2, d2⟩ : ℂ) * ⟨v4, d4⟩))
    {w1 w2 w3 w4 w5 w6 : ℝ}
    (hpars : w1 • atomMatrix a1 + w2 • atomMatrix a2 + w3 • atomMatrix a3 + w4 • atomMatrix a4
      + w5 • atomMatrix a5 + w6 • atomMatrix a6 = 1)
    (hw1 : 0 < w1) (hw2 : 0 < w2) (hw3 : 0 < w3) (hw4 : 0 < w4) (hw5 : 0 < w5) (hw6 : 0 < w6)
    (hW : w1 + w2 + w3 + w4 + w5 + w6 < 1)
    (hnot2 : ¬ (lightTripleGap a2 a3 a4).PosDef) (hnot1 : ¬ (lightTripleGap a1 a3 a4).PosDef)
    (hnot4 : ¬ (lightTripleGap a4 a1 a2).PosDef) (hnot3 : ¬ (lightTripleGap a3 a1 a2).PosDef) :
    False := by
  have hW1 : W1 ≠ 0 := fun h0 => hi1 (by rw [h0]; rfl)
  have hW2 : W2 ≠ 0 := fun h0 => hi2 (by rw [h0]; rfl)
  have hW3 : W3 ≠ 0 := fun h0 => hi3 (by rw [h0]; rfl)
  have hW4 : W4 ≠ 0 := fun h0 => hi4 (by rw [h0]; rfl)
  have hZ2 : (⟨v2, d2⟩ : ℂ) ≠ 0 := fun h0 => hP.ne₂ (by simpa using congrArg Complex.im h0)
  have hZ3 : (⟨v3, d3⟩ : ℂ) ≠ 0 := fun h0 => hP.ne₃ (by simpa using congrArg Complex.im h0)
  have hZ4 : (⟨v4, d4⟩ : ℂ) ≠ 0 := fun h0 => hP.ne₄ (by simpa using congrArg Complex.im h0)
  have hc1 : conj W1 ≠ 0 := fun h0 => hW1 (by simpa using h0)
  have hc2 : conj W2 ≠ 0 := fun h0 => hW2 (by simpa using h0)
  have hc3 : conj W3 ≠ 0 := fun h0 => hW3 (by simpa using h0)
  have hc4 : conj W4 ≠ 0 := fun h0 => hW4 (by simpa using h0)
  rcases h14 with h14 | h14 <;> rcases h23 with h23 | h23 <;> rcases h24 with h24 | h24
  · exact hi4 (im_eq_zero_of_products_one hZ2 hZ3 hW1 h13 h14 h23 h24)
  · exact hi2 (im_eq_zero_of_products_two hZ3 hW1 hW4 h13 h14 h23 h24)
  · exact false_of_core hP hr6 hr60 hu1 hu2 hu3 hu4 hW1 hW3 hn3 hi2 hi3 hi4 h13 h14 h23 h24
      hpars hw1 hw2 hw5 hw6 hW hnot2
  · exact hi3 (im_eq_zero_of_products_three hZ4 hW1 hW2 h13 h14 h23 h24)
  · exact hi1 (im_eq_zero_of_products_four hZ2 hW3 hW4 h13 h14 h23 h24)
  · -- the row (Ob): the labels (3, 4, 1, 2)
    have c24 : conj W2 * W4 = (⟨v2, d2⟩ : ℂ) * ⟨v4, d4⟩ := by
      have e := congrArg conj h24
      simpa only [map_mul, Complex.conj_conj] using e
    exact false_of_core (isPhase_swapPairs hP) hr6 hr60 hu3 hu4 hu1 hu2 hW3 hW1 hn1 hi4 hi1 hi2
      ((mul_comm _ _).trans (h13.trans (mul_comm _ _)))
      ((mul_comm _ _).trans (h23.trans (mul_comm _ _)))
      ((mul_comm _ _).trans (h14.trans (by rw [mul_comm])))
      ((mul_comm _ _).trans (c24.trans (mul_comm _ _)))
      (by rw [← hpars]; abel) hw3 hw4 hw5 hw6 (by linarith) hnot4
  · -- the row (34)(Ob): the labels (4, 3, 1, 2) and three conjugate numbers
    have e14 : conj W1 * conj W4 = (⟨v1, d1⟩ : ℂ) * ⟨v4, d4⟩ := by
      have e := congrArg conj h14
      simpa only [map_mul, Complex.conj_conj] using e
    have e23 : conj W2 * conj W3 = (⟨v2, d2⟩ : ℂ) * ⟨v3, d3⟩ := by
      have e := congrArg conj h23
      simpa only [map_mul, Complex.conj_conj] using e
    exact false_of_core (W1 := conj W4) (W2 := conj W3) (W3 := conj W1) (W4 := W2)
      (isPhase_swap12 (isPhase_swapPairs hP)) hr6 hr60
      (by rw [Complex.conj_re]; exact hu4) (by rw [Complex.conj_re]; exact hu3)
      (by rw [Complex.conj_re]; exact hu1) hu2 hc4 hc1
      (by rw [Complex.normSq_conj]; exact hn1)
      (by rw [Complex.conj_im]; exact neg_ne_zero.mpr hi3)
      (by rw [Complex.conj_im]; exact neg_ne_zero.mpr hi1) hi2
      ((mul_comm _ _).trans (e14.trans (mul_comm _ _)))
      ((mul_comm _ _).trans (h24.trans (mul_comm _ _)))
      (by rw [← map_mul, mul_comm W3 W1, h13, mul_comm])
      ((mul_comm _ _).trans (e23.trans (mul_comm _ _)))
      (by rw [← hpars]; abel) hw4 hw3 hw5 hw6 (by linarith) hnot3
  · -- the row (12)(Oa): the labels (2, 1, 3, 4) and three conjugate numbers
    have e14 : conj W1 * conj W4 = (⟨v1, d1⟩ : ℂ) * ⟨v4, d4⟩ := by
      have e := congrArg conj h14
      simpa only [map_mul, Complex.conj_conj] using e
    have e23 : conj W2 * conj W3 = (⟨v2, d2⟩ : ℂ) * ⟨v3, d3⟩ := by
      have e := congrArg conj h23
      simpa only [map_mul, Complex.conj_conj] using e
    have c24 : conj W2 * W4 = (⟨v2, d2⟩ : ℂ) * ⟨v4, d4⟩ := by
      have e := congrArg conj h24
      simpa only [map_mul, Complex.conj_conj] using e
    exact false_of_core (W1 := conj W2) (W2 := conj W1) (W3 := conj W3) (W4 := W4)
      (isPhase_swap12 hP) hr6 hr60
      (by rw [Complex.conj_re]; exact hu2) (by rw [Complex.conj_re]; exact hu1)
      (by rw [Complex.conj_re]; exact hu3) hu4 hc2 hc3
      (by rw [Complex.normSq_conj]; exact hn3)
      (by rw [Complex.conj_im]; exact neg_ne_zero.mpr hi1)
      (by rw [Complex.conj_im]; exact neg_ne_zero.mpr hi3) hi4
      e23 c24 (by rw [← map_mul, h13]) e14
      (by rw [← hpars]; abel) hw2 hw1 hw5 hw6 (by linarith) hnot1

/-- **AN EVEN HUB `5` AND AN ODD HUB `6` GIVE A TRIPLE ABOVE (the real form).**  The hub `a₅`
has the phase data `v_x, d_x`.  The hub `a₆` has the numbers `u_x, e_x` with
`a₆ ⬝ a_x = r₆ u_x`, `u_x² + e_x² = |a_x|² - 1`, `a_x ⬝ a_y = u_x u_y - e_x e_y` on the pairs
`13, 14, 23` and `a₂ ⬝ a₄ = u₂ u₄ + e₂ e₄`, and no `e_x` is zero.  Six atoms have a Parseval
identity with positive weights and a weight sum below one.  Then one of the four gaps of the
triples `234`, `134`, `412`, `312` is positive definite.

The proof.  With `Z_x = v_x + i d_x` and `W_x = u_x + i e_x` each of the four products
`W₁ W₃`, `W₁ W₄`, `W₂ W₃`, `W₂ conj W₄` has the modulus and the real part of the product of the
numbers `Z`.  So it is this product or its conjugate
(`Gtz.TwoHub.eq_or_eq_conj_of_normSq_of_re`).  If the first product is the conjugate, the
numbers `conj W_x` have the same hypotheses.  Then `Gtz.OctaTwoFaces.false_of_products`
applies. -/
theorem false_of_odd_phase {a1 a2 a3 a4 a5 a6 : Fin 3 → ℝ}
    {r v1 v2 v3 v4 d1 d2 d3 d4 r6 u1 u2 u3 u4 e1 e2 e3 e4 : ℝ}
    (hP : TwoHub.IsPhase a5 a1 a2 a3 a4 r v1 v2 v3 v4 d1 d2 d3 d4)
    (hr6 : r6 ^ 2 = a6 ⬝ᵥ a6 - 1) (hr60 : r6 ≠ 0)
    (hu1 : r6 * u1 = a6 ⬝ᵥ a1) (hu2 : r6 * u2 = a6 ⬝ᵥ a2)
    (hu3 : r6 * u3 = a6 ⬝ᵥ a3) (hu4 : r6 * u4 = a6 ⬝ᵥ a4)
    (hm1 : u1 ^ 2 + e1 ^ 2 = a1 ⬝ᵥ a1 - 1) (hm2 : u2 ^ 2 + e2 ^ 2 = a2 ⬝ᵥ a2 - 1)
    (hm3 : u3 ^ 2 + e3 ^ 2 = a3 ⬝ᵥ a3 - 1) (hm4 : u4 ^ 2 + e4 ^ 2 = a4 ⬝ᵥ a4 - 1)
    (q13 : u1 * u3 - e1 * e3 = a1 ⬝ᵥ a3) (q14 : u1 * u4 - e1 * e4 = a1 ⬝ᵥ a4)
    (q23 : u2 * u3 - e2 * e3 = a2 ⬝ᵥ a3) (q24 : u2 * u4 + e2 * e4 = a2 ⬝ᵥ a4)
    (he1 : e1 ≠ 0) (he2 : e2 ≠ 0) (he3 : e3 ≠ 0) (he4 : e4 ≠ 0)
    {w1 w2 w3 w4 w5 w6 : ℝ}
    (hpars : w1 • atomMatrix a1 + w2 • atomMatrix a2 + w3 • atomMatrix a3 + w4 • atomMatrix a4
      + w5 • atomMatrix a5 + w6 • atomMatrix a6 = 1)
    (hw1 : 0 < w1) (hw2 : 0 < w2) (hw3 : 0 < w3) (hw4 : 0 < w4) (hw5 : 0 < w5) (hw6 : 0 < w6)
    (hW : w1 + w2 + w3 + w4 + w5 + w6 < 1)
    (hnot2 : ¬ (lightTripleGap a2 a3 a4).PosDef) (hnot1 : ¬ (lightTripleGap a1 a3 a4).PosDef)
    (hnot4 : ¬ (lightTripleGap a4 a1 a2).PosDef) (hnot3 : ¬ (lightTripleGap a3 a1 a2).PosDef) :
    False := by
  have hn1 : Complex.normSq (⟨u1, e1⟩ : ℂ) = Complex.normSq (⟨v1, d1⟩ : ℂ) := by
    rw [Complex.normSq_mk, Complex.normSq_mk]
    linear_combination hm1 - hP.norm₁
  have hn2 : Complex.normSq (⟨u2, e2⟩ : ℂ) = Complex.normSq (⟨v2, d2⟩ : ℂ) := by
    rw [Complex.normSq_mk, Complex.normSq_mk]
    linear_combination hm2 - hP.norm₂
  have hn3 : Complex.normSq (⟨u3, e3⟩ : ℂ) = Complex.normSq (⟨v3, d3⟩ : ℂ) := by
    rw [Complex.normSq_mk, Complex.normSq_mk]
    linear_combination hm3 - hP.norm₃
  have hn4 : Complex.normSq (⟨u4, e4⟩ : ℂ) = Complex.normSq (⟨v4, d4⟩ : ℂ) := by
    rw [Complex.normSq_mk, Complex.normSq_mk]
    linear_combination hm4 - hP.norm₄
  have N13 : Complex.normSq ((⟨u1, e1⟩ : ℂ) * ⟨u3, e3⟩)
      = Complex.normSq ((⟨v1, d1⟩ : ℂ) * ⟨v3, d3⟩) := by
    rw [Complex.normSq_mul, Complex.normSq_mul, hn1, hn3]
  have N14 : Complex.normSq ((⟨u1, e1⟩ : ℂ) * ⟨u4, e4⟩)
      = Complex.normSq ((⟨v1, d1⟩ : ℂ) * ⟨v4, d4⟩) := by
    rw [Complex.normSq_mul, Complex.normSq_mul, hn1, hn4]
  have N23 : Complex.normSq ((⟨u2, e2⟩ : ℂ) * ⟨u3, e3⟩)
      = Complex.normSq ((⟨v2, d2⟩ : ℂ) * ⟨v3, d3⟩) := by
    rw [Complex.normSq_mul, Complex.normSq_mul, hn2, hn3]
  have N24 : Complex.normSq ((⟨u2, e2⟩ : ℂ) * conj (⟨u4, e4⟩ : ℂ))
      = Complex.normSq ((⟨v2, d2⟩ : ℂ) * ⟨v4, d4⟩) := by
    rw [Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_conj, hn2, hn4]
  have r13 : ((⟨u1, e1⟩ : ℂ) * ⟨u3, e3⟩).re = ((⟨v1, d1⟩ : ℂ) * ⟨v3, d3⟩).re := by
    simp only [Complex.mul_re]
    linarith [q13, hP.re₁₃]
  have r14 : ((⟨u1, e1⟩ : ℂ) * ⟨u4, e4⟩).re = ((⟨v1, d1⟩ : ℂ) * ⟨v4, d4⟩).re := by
    simp only [Complex.mul_re]
    linarith [q14, hP.re₁₄]
  have r23 : ((⟨u2, e2⟩ : ℂ) * ⟨u3, e3⟩).re = ((⟨v2, d2⟩ : ℂ) * ⟨v3, d3⟩).re := by
    simp only [Complex.mul_re]
    linarith [q23, hP.re₂₃]
  have r24 : ((⟨u2, e2⟩ : ℂ) * conj (⟨u4, e4⟩ : ℂ)).re
      = ((⟨v2, d2⟩ : ℂ) * ⟨v4, d4⟩).re := by
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    linarith [q24, hP.re₂₄]
  have a13 := TwoHub.eq_or_eq_conj_of_normSq_of_re N13 r13
  have a14 := TwoHub.eq_or_eq_conj_of_normSq_of_re N14 r14
  have a23 := TwoHub.eq_or_eq_conj_of_normSq_of_re N23 r23
  have a24 := TwoHub.eq_or_eq_conj_of_normSq_of_re N24 r24
  rcases a13 with h13 | h13
  · exact false_of_products hP hr6 hr60 hu1 hu2 hu3 hu4 hn1 hn3 he1 he2 he3 he4 h13 a14 a23 a24
      hpars hw1 hw2 hw3 hw4 hw5 hw6 hW hnot2 hnot1 hnot4 hnot3
  · exact false_of_products (W1 := conj (⟨u1, e1⟩ : ℂ)) (W2 := conj (⟨u2, e2⟩ : ℂ))
      (W3 := conj (⟨u3, e3⟩ : ℂ)) (W4 := conj (⟨u4, e4⟩ : ℂ)) hP hr6 hr60
      (by rw [Complex.conj_re]; exact hu1) (by rw [Complex.conj_re]; exact hu2)
      (by rw [Complex.conj_re]; exact hu3) (by rw [Complex.conj_re]; exact hu4)
      (by rw [Complex.normSq_conj]; exact hn1) (by rw [Complex.normSq_conj]; exact hn3)
      (by rw [Complex.conj_im]; exact neg_ne_zero.mpr he1)
      (by rw [Complex.conj_im]; exact neg_ne_zero.mpr he2)
      (by rw [Complex.conj_im]; exact neg_ne_zero.mpr he3)
      (by rw [Complex.conj_im]; exact neg_ne_zero.mpr he4)
      (by rw [← map_mul, h13, Complex.conj_conj]) (conj_mul_alt a14) (conj_mul_alt a23)
      (conj_mul_alt a24) hpars hw1 hw2 hw3 hw4 hw5 hw6 hW hnot2 hnot1 hnot4 hnot3

end Chart

/-! ## The phases of an odd hub and the case of two even partners -/

open LinkConfig TwoHub in
/-- **THE PHASES OF AN ODD HUB.**  The center `z` has `|z| > 1`.  The four triples of `z` with
the pairs `13, 14, 23, 24` are tight, and the link determinant
`L₁₃ L₂₄ - L₁₄ L₂₃` of `z` is not zero.  Then there are a scale `r` with `r² = |z|² - 1` and
numbers `u_x, e_x` with `z ⬝ a_x = r u_x`, `u_x² + e_x² = |a_x|² - 1`,
`a_x ⬝ a_y = u_x u_y - e_x e_y` on the pairs `13, 14, 23`, `a₂ ⬝ a₄ = u₂ u₄ + e₂ e₄`, and no
`e_x` is zero.

The proof.  The link readings give `(L₁₃ L₂₄)² = (L₁₄ L₂₃)²`.  So `L₁₃ L₂₄ = -L₁₄ L₂₃`, and this
number is not zero.  The kernel lemma `Gtz.TwoHub.exists_delta_of_cycle` applies with the
number `-L₂₄` in the place of `L₂₄`.  Real-only. -/
theorem exists_odd_phase {z a₁ a₂ a₃ a₄ : Fin 3 → ℝ} (hz : 1 < z ⬝ᵥ z)
    (h₁₃ : IsTightGap (lightTripleGap z a₁ a₃)) (h₁₄ : IsTightGap (lightTripleGap z a₁ a₄))
    (h₂₃ : IsTightGap (lightTripleGap z a₂ a₃)) (h₂₄ : IsTightGap (lightTripleGap z a₂ a₄))
    (hodd : linkForm z a₁ a₃ * linkForm z a₂ a₄ ≠ linkForm z a₁ a₄ * linkForm z a₂ a₃) :
    ∃ r u₁ u₂ u₃ u₄ e₁ e₂ e₃ e₄ : ℝ, r ^ 2 = z ⬝ᵥ z - 1 ∧ r ≠ 0 ∧
      r * u₁ = z ⬝ᵥ a₁ ∧ r * u₂ = z ⬝ᵥ a₂ ∧ r * u₃ = z ⬝ᵥ a₃ ∧ r * u₄ = z ⬝ᵥ a₄ ∧
      u₁ ^ 2 + e₁ ^ 2 = a₁ ⬝ᵥ a₁ - 1 ∧ u₂ ^ 2 + e₂ ^ 2 = a₂ ⬝ᵥ a₂ - 1 ∧
      u₃ ^ 2 + e₃ ^ 2 = a₃ ⬝ᵥ a₃ - 1 ∧ u₄ ^ 2 + e₄ ^ 2 = a₄ ⬝ᵥ a₄ - 1 ∧
      u₁ * u₃ - e₁ * e₃ = a₁ ⬝ᵥ a₃ ∧ u₁ * u₄ - e₁ * e₄ = a₁ ⬝ᵥ a₄ ∧
      u₂ * u₃ - e₂ * e₃ = a₂ ⬝ᵥ a₃ ∧ u₂ * u₄ + e₂ * e₄ = a₂ ⬝ᵥ a₄ ∧
      e₁ ≠ 0 ∧ e₂ ≠ 0 ∧ e₃ ≠ 0 ∧ e₄ ≠ 0 := by
  have hσ : 0 < z ⬝ᵥ z - 1 := sub_pos.mpr hz
  obtain ⟨ha₁, ha₃, r₁₃⟩ := link_reading hz h₁₃
  obtain ⟨-, ha₄, r₁₄⟩ := link_reading hz h₁₄
  obtain ⟨ha₂, -, r₂₃⟩ := link_reading hz h₂₃
  obtain ⟨-, -, r₂₄⟩ := link_reading hz h₂₄
  have hsq : (linkForm z a₁ a₃ * linkForm z a₂ a₄ - linkForm z a₁ a₄ * linkForm z a₂ a₃)
      * (linkForm z a₁ a₃ * linkForm z a₂ a₄ + linkForm z a₁ a₄ * linkForm z a₂ a₃) = 0 := by
    linear_combination (-(linkForm z a₂ a₄ ^ 2)) * r₁₃
      - (linkExcess z a₁ * linkExcess z a₃) * r₂₄ + (linkForm z a₂ a₃ ^ 2) * r₁₄
      + (linkExcess z a₁ * linkExcess z a₄) * r₂₃
  have hneg : linkForm z a₁ a₃ * linkForm z a₂ a₄
      = -(linkForm z a₁ a₄ * linkForm z a₂ a₃) := by
    rcases mul_eq_zero.mp hsq with h | h
    · exact absurd (sub_eq_zero.mp h) hodd
    · linarith
  have hne : linkForm z a₁ a₄ * linkForm z a₂ a₃ ≠ 0 := by
    intro h0
    apply hodd
    rw [hneg, h0, neg_zero]
  have n₁₄ := left_ne_zero_of_mul hne
  have hne' : linkForm z a₁ a₃ * linkForm z a₂ a₄ ≠ 0 := by
    rw [hneg]
    exact neg_ne_zero.mpr hne
  have n₁₃ := left_ne_zero_of_mul hne'
  have n₂₄ := right_ne_zero_of_mul hne'
  obtain ⟨p₁, p₃⟩ := excess_pos_of_ne ha₁ ha₃ r₁₃ n₁₃
  obtain ⟨p₂, p₄⟩ := excess_pos_of_ne ha₂ ha₄ r₂₄ n₂₄
  have hpar : 0 < linkForm z a₁ a₃ * linkForm z a₂ a₃ * (-linkForm z a₂ a₄)
      * linkForm z a₁ a₄ := by
    have e : linkForm z a₁ a₃ * linkForm z a₂ a₃ * (-linkForm z a₂ a₄) * linkForm z a₁ a₄
        = (linkForm z a₁ a₄ * linkForm z a₂ a₃) ^ 2 := by
      linear_combination (-(linkForm z a₂ a₃ * linkForm z a₁ a₄)) * hneg
    rw [e]
    exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hne))
  obtain ⟨e₁, e₂, e₃, e₄, q₁, q₂, q₃, q₄, q₁₃, q₁₄, q₂₃, q₂₄⟩ :=
    exists_delta_of_cycle (B₂₄ := -linkForm z a₂ a₄) hσ p₁ r₁₃ r₁₄ r₂₃
      (by rw [neg_sq]; exact r₂₄) hpar
  obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, 0 < r ∧ r ^ 2 = z ⬝ᵥ z - 1 :=
    ⟨Real.sqrt (z ⬝ᵥ z - 1), Real.sqrt_pos.mpr hσ, Real.sq_sqrt hσ.le⟩
  obtain ⟨u, hu⟩ : ∃ u : ℝ, r * u = 1 := ⟨r⁻¹, mul_inv_cancel₀ hr0.ne'⟩
  have d : ∀ a : Fin 3 → ℝ, r * (z ⬝ᵥ a * u) = z ⬝ᵥ a := fun a => by
    linear_combination (z ⬝ᵥ a) * hu
  have hnz : ∀ δ A : ℝ, (z ⬝ᵥ z - 1) * δ ^ 2 = A → 0 < A → δ ≠ 0 := by
    intro δ A h hA h0
    rw [h0] at h
    have hA0 : A = 0 := by linarith
    exact hA.ne' hA0
  have m₁ := hnz e₁ _ q₁ p₁
  have m₂ := hnz e₂ _ q₂ p₂
  have m₃ := hnz e₃ _ q₃ p₃
  have m₄ := hnz e₄ _ q₄ p₄
  simp only [linkExcess, linkForm] at q₁ q₂ q₃ q₄ q₁₃ q₁₄ q₂₃ q₂₄
  have t₂₄ : z ⬝ᵥ a₂ * u * (z ⬝ᵥ a₄ * u) - e₂ * -e₄ = a₂ ⬝ᵥ a₄ :=
    re_of_link hσ.ne' hr (d a₂) (d a₄) (by linear_combination (-1 : ℝ) * q₂₄)
  exact ⟨r, z ⬝ᵥ a₁ * u, z ⬝ᵥ a₂ * u, z ⬝ᵥ a₃ * u, z ⬝ᵥ a₄ * u, e₁, e₂, e₃, e₄, hr, hr0.ne',
    d a₁, d a₂, d a₃, d a₄, norm_of_link hσ.ne' hr (d a₁) q₁, norm_of_link hσ.ne' hr (d a₂) q₂,
    norm_of_link hσ.ne' hr (d a₃) q₃, norm_of_link hσ.ne' hr (d a₄) q₄,
    re_of_link hσ.ne' hr (d a₁) (d a₃) q₁₃, re_of_link hσ.ne' hr (d a₁) (d a₄) q₁₄,
    re_of_link hσ.ne' hr (d a₂) (d a₃) q₂₃, by linarith [t₂₄], m₁, m₂, m₃, m₄⟩

open TwoHubSum LinkConfig in
/-- **TWO PARTNER HUBS WITH A LINK DETERMINANT ZERO HAVE THE WEIGHT SUM ONE.**  This is the
kernel theorem `Gtz.TwoHubSum.hub_sum_eq_one` with the two link determinants in the
hypotheses.  The hubs `c` and `d` are heavy, and
`L_km L_ln = L_kn L_lm` for the link forms of each hub.  Six atoms have a Parseval identity and
no common quadric, the atoms `k, l` are not parallel and the atoms `m, n` are not parallel.
Then `s_c + s_d = 1`. -/
theorem hub_sum_eq_one_of_linkDet {ac ad ak al am an : Fin 3 → ℝ} {sc sd sk sl sm sn : ℝ}
    (hpars : sk • atomMatrix ak + sl • atomMatrix al + sm • atomMatrix am + sn • atomMatrix an
      + sc • atomMatrix ac + sd • atomMatrix ad = 1)
    (hquad : ∀ S : Matrix (Fin 3) (Fin 3) ℝ, Sᵀ = S → ak ⬝ᵥ (S *ᵥ ak) = 0 →
      al ⬝ᵥ (S *ᵥ al) = 0 → am ⬝ᵥ (S *ᵥ am) = 0 → an ⬝ᵥ (S *ᵥ an) = 0 →
      ac ⬝ᵥ (S *ᵥ ac) = 0 → ad ⬝ᵥ (S *ᵥ ad) = 0 → S = 0)
    (hkl : ak ⨯₃ al ≠ 0) (hmn : am ⨯₃ an ≠ 0) (hc : 1 < ac ⬝ᵥ ac) (hd : 1 < ad ⬝ᵥ ad)
    (hlc : linkForm ac ak am * linkForm ac al an = linkForm ac ak an * linkForm ac al am)
    (hld : linkForm ad ak am * linkForm ad al an = linkForm ad ak an * linkForm ad al am) :
    sc + sd = 1 := by
  have ec := bracket_eq_cross hc hlc
  have ed := bracket_eq_cross hd hld
  have hD := cross_number_ne_zero hquad hkl hmn ec ed
  have hP := parseval_brackets hpars
  rw [ec, ed] at hP
  have e : (sc + sd - 1)
      * ((ak ⬝ᵥ am) * (al ⬝ᵥ an) - (ak ⬝ᵥ an) * (al ⬝ᵥ am)) = 0 := by
    linear_combination hP
  have hsum := (mul_eq_zero.mp e).resolve_right hD
  linarith

/-! ## Theorem F on six labels -/

/-- A tight triple stays tight after one cyclic shift of its three vectors. -/
theorem isTightGap_rot {a b c : Fin 3 → ℝ} (h : IsTightGap (lightTripleGap a b c)) :
    IsTightGap (lightTripleGap c a b) :=
  TightFour.isTightGap_of_eq h (by simp only [lightTripleGap]; abel)

open TwoHubSum Pivot Light9 TightFour in
/-- **THEOREM F OF AGENT OC3 (the octahedron with one full-pair triple), the form with six
labels.**  Six vectors `a 0, …, a 5` of `ℝ³` have a Parseval identity `Σ s c (a c) (a c)ᵀ = 1`
with positive weights and a weight sum below one.  The six atom matrices are linearly
independent.  The labels are in the three pairs `{0, 1}`, `{2, 3}`, `{4, 5}`.  The eight
transversals of the three pairs are tight, and the full-pair triple `0, 1, 4` is tight.  Then
the gap of one of the four triples `1 2 3`, `0 2 3`, `3 0 1`, `2 0 1` is positive definite.
The statement has the form of a contradiction: the four gaps are not positive definite in the
hypotheses.

The proof.  The two hubs `a 4` and `a 5` are heavy (`Gtz.TwoHubSum.one_lt_hub`).  The hub `a 4`
has phase data, because the triple `0, 1, 4` is tight
(`Gtz.TwoHub.exists_isPhase_of_hub`).  Case 1: the link determinant of the hub `a 5` is zero.
The link determinant of the hub `a 4` is zero too (`Gtz.TwoHubSum.linkDet_eq_zero`).  Then
`s 4 + s 5 = 1` (`Gtz.OctaTwoFaces.hub_sum_eq_one_of_linkDet`), and the weight sum is above
one.  Case 2: the link determinant of the hub `a 5` is not zero.  Then the hub `a 5` has the
odd phase data (`Gtz.OctaTwoFaces.exists_odd_phase`), and
`Gtz.OctaTwoFaces.false_of_odd_phase` applies.  Real-only. -/
theorem false_of_octaFullPair {a : Fin 6 → Fin 3 → ℝ} {s : Fin 6 → ℝ}
    (hpars : ∑ c, s c • atomMatrix (a c) = 1)
    (hindep : LinearIndependent ℝ fun c => atomMatrix (a c))
    (hs : ∀ c, 0 < s c) (hsum : ∑ c, s c < 1)
    (t401 : IsTightGap (lightTripleGap (a 4) (a 0) (a 1)))
    (t402 : IsTightGap (lightTripleGap (a 4) (a 0) (a 2)))
    (t403 : IsTightGap (lightTripleGap (a 4) (a 0) (a 3)))
    (t412 : IsTightGap (lightTripleGap (a 4) (a 1) (a 2)))
    (t413 : IsTightGap (lightTripleGap (a 4) (a 1) (a 3)))
    (t502 : IsTightGap (lightTripleGap (a 5) (a 0) (a 2)))
    (t503 : IsTightGap (lightTripleGap (a 5) (a 0) (a 3)))
    (t512 : IsTightGap (lightTripleGap (a 5) (a 1) (a 2)))
    (t513 : IsTightGap (lightTripleGap (a 5) (a 1) (a 3)))
    (hnot123 : ¬ (lightTripleGap (a 1) (a 2) (a 3)).PosDef)
    (hnot023 : ¬ (lightTripleGap (a 0) (a 2) (a 3)).PosDef)
    (hnot301 : ¬ (lightTripleGap (a 3) (a 0) (a 1)).PosDef)
    (hnot201 : ¬ (lightTripleGap (a 2) (a 0) (a 1)).PosDef) : False := by
  have hne : ∀ c, a c ≠ 0 := fun c h0 => by
    apply hindep.ne_zero c
    show atomMatrix (a c) = 0
    rw [h0, atomMatrix, vecMulVec_zero]
  have hpars' : s 0 • atomMatrix (a 0) + s 1 • atomMatrix (a 1) + s 2 • atomMatrix (a 2)
      + s 3 • atomMatrix (a 3) + s 4 • atomMatrix (a 4) + s 5 • atomMatrix (a 5) = 1 := by
    rw [← hpars, Fin.sum_univ_six]
  have hquad : ∀ S : Matrix (Fin 3) (Fin 3) ℝ, Sᵀ = S → a 0 ⬝ᵥ (S *ᵥ a 0) = 0 →
      a 1 ⬝ᵥ (S *ᵥ a 1) = 0 → a 2 ⬝ᵥ (S *ᵥ a 2) = 0 → a 3 ⬝ᵥ (S *ᵥ a 3) = 0 →
      a 4 ⬝ᵥ (S *ᵥ a 4) = 0 → a 5 ⬝ᵥ (S *ᵥ a 5) = 0 → S = 0 :=
    fun S hS q0 q1 q2 q3 q4 q5 => no_common_quadric_of_linearIndependent hindep hS (fun c => by
      fin_cases c
      exacts [q0, q1, q2, q3, q4, q5])
  have h4 : 1 < a 4 ⬝ᵥ a 4 := one_lt_hub hquad t402 t413
  have h5 : 1 < a 5 ⬝ᵥ a 5 :=
    one_lt_hub (fun S hS q0 q1 q2 q3 q5 q4 => hquad S hS q0 q1 q2 q3 q4 q5) t502 t513
  have hW : s 0 + s 1 + s 2 + s 3 + s 4 + s 5 < 1 := by
    rw [Fin.sum_univ_six] at hsum
    exact hsum
  obtain ⟨r, v1, v2, v3, v4, d1, d2, d3, d4, hP, -⟩ :=
    TwoHub.exists_isPhase_of_hub h4 t401 t402 t403 t412 t413
  by_cases hdet : LinkConfig.linkForm (a 5) (a 0) (a 2) * LinkConfig.linkForm (a 5) (a 1) (a 3)
      = LinkConfig.linkForm (a 5) (a 0) (a 3) * LinkConfig.linkForm (a 5) (a 1) (a 2)
  · have h := hub_sum_eq_one_of_linkDet hpars' hquad
      (cross_ne_zero_of_not_parallel (hne 0)
        (fun ρ => not_parallel_of_linearIndependent hindep (c := 0) (d := 1) (by decide) ρ))
      (cross_ne_zero_of_not_parallel (hne 2)
        (fun ρ => not_parallel_of_linearIndependent hindep (c := 2) (d := 3) (by decide) ρ))
      h4 h5 (linkDet_eq_zero h4 t402 t412 t413 t403 (Or.inl t401)) hdet
    linarith [hs 0, hs 1, hs 2, hs 3]
  · obtain ⟨r6, u1, u2, u3, u4, e1, e2, e3, e4, hr6, hr60, hu1, hu2, hu3, hu4, hm1, hm2, hm3,
      hm4, q13, q14, q23, q24, he1, he2, he3, he4⟩ :=
      exists_odd_phase h5 t502 t503 t512 t513 hdet
    exact false_of_odd_phase hP hr6 hr60 hu1 hu2 hu3 hu4 hm1 hm2 hm3 hm4 q13 q14 q23 q24
      he1 he2 he3 he4 hpars' (hs 0) (hs 1) (hs 2) (hs 3) (hs 4) (hs 5) hW
      hnot123 hnot023 hnot301 hnot201

end OctaTwoFaces

/-! ## The crux form of Theorem F -/

/-- A configuration of Theorem F in a family of triples of `Fin 6`: six distinct labels in the
three pairs `{b₁, b₂}`, `{b₃, b₄}`, `{b₅, b₆}`, the eight transversals of the three pairs in
the family, and the full-pair triple `{b₁, b₂, b₅}` in the family. -/
def IsOctaFullPairConfiguration (family : Finset (Finset (Fin 6)))
    (b₁ b₂ b₃ b₄ b₅ b₆ : Fin 6) : Prop :=
  Function.Injective ![b₁, b₂, b₃, b₄, b₅, b₆] ∧
    {b₁, b₃, b₅} ∈ family ∧ {b₁, b₃, b₆} ∈ family ∧ {b₁, b₄, b₅} ∈ family ∧
    {b₁, b₄, b₆} ∈ family ∧ {b₂, b₃, b₅} ∈ family ∧ {b₂, b₃, b₆} ∈ family ∧
    {b₂, b₄, b₅} ∈ family ∧ {b₂, b₄, b₆} ∈ family ∧ {b₁, b₂, b₅} ∈ family

open OctaTwoFaces Pivot Light9 LightAtom TightFour in
/-- **NO CRUX HAS THE EIGHT TRANSVERSALS OF THREE PAIRS AND ONE FULL-PAIR TRIPLE IN ITS ARGMAX
FAMILY (Theorem F of agent OC3, the crux form).**  Six distinct labels are in the three pairs
`{b₁, b₂}`, `{b₃, b₄}`, `{b₅, b₆}`.  The argmax family of a crux does not hold the eight
transversals of the three pairs and the triple `{b₁, b₂, b₅}`.  The family can hold more
triples.

The proof.  The nine triples are tight for the scaled atoms
(`Gtz.SixThreeCrux.isTightGap_cruxScaledAtom`).  The scaled atoms have a Parseval identity
with the positive weights `t_c + v`, and the weight sum is `1 + 6 v < 1`.  Their atom matrices
are linearly independent.  No gap of three scaled atoms is positive definite
(`Gtz.SixThreeCrux.not_posDef_cruxScaledGap`).  `Gtz.OctaTwoFaces.false_of_octaFullPair`
gives the contradiction.  Real-only. -/
theorem SixThreeCrux.false_of_octaFullPair_mem_chartArgmaxFamily (crux : SixThreeCrux)
    {b₁ b₂ b₃ b₄ b₅ b₆ : Fin 6}
    (hconfig : IsOctaFullPairConfiguration (chartArgmaxFamily (chartPointOfDesign crux.design))
      b₁ b₂ b₃ b₄ b₅ b₆) : False := by
  obtain ⟨hinj, m135, m136, m145, m146, m235, m236, m245, m246, m125⟩ := hconfig
  obtain ⟨d12, d13, d14, d15, d16, d23, d24, d25, d26, d34, d35, d36, d45, d46, -⟩ :=
    distinct_of_injective hinj
  obtain ⟨multiplier, selection, hdata⟩ := crux.exists_multiplier_isChartStationaryData
  have hvneg := crux.hasNegativeChartValue
  have hP := crux.sum_smul_atomMatrix_cruxScaledAtom_labels hinj
  have hW := crux.sum_weight_add_value_labels hinj
  exact false_of_octaFullPair
    (a := fun i : Fin 6 => cruxScaledAtom crux (![b₁, b₂, b₃, b₄, b₅, b₆] i))
    (s := fun i : Fin 6 => crux.design.weight (![b₁, b₂, b₃, b₄, b₅, b₆] i)
      + chartObjective (chartPointOfDesign crux.design))
    hP (crux.linearIndependent_atomMatrix_cruxScaledAtom hinj)
    (fun i => crux.weight_add_value_pos hdata (![b₁, b₂, b₃, b₄, b₅, b₆] i))
    (hW.trans_lt (by linarith))
    (isTightGap_rot (crux.isTightGap_cruxScaledAtom d12 d15 d25 m125))
    (isTightGap_rot (crux.isTightGap_cruxScaledAtom d13 d15 d35 m135))
    (isTightGap_rot (crux.isTightGap_cruxScaledAtom d14 d15 d45 m145))
    (isTightGap_rot (crux.isTightGap_cruxScaledAtom d23 d25 d35 m235))
    (isTightGap_rot (crux.isTightGap_cruxScaledAtom d24 d25 d45 m245))
    (isTightGap_rot (crux.isTightGap_cruxScaledAtom d13 d16 d36 m136))
    (isTightGap_rot (crux.isTightGap_cruxScaledAtom d14 d16 d46 m146))
    (isTightGap_rot (crux.isTightGap_cruxScaledAtom d23 d26 d36 m236))
    (isTightGap_rot (crux.isTightGap_cruxScaledAtom d24 d26 d46 m246))
    (crux.not_posDef_cruxScaledGap d23 d24 d34)
    (crux.not_posDef_cruxScaledGap d13 d14 d34)
    (crux.not_posDef_cruxScaledGap d14.symm d24.symm d12)
    (crux.not_posDef_cruxScaledGap d13.symm d23.symm d12)

/-! ## The family theorem: no argmax family of a crux holds an octahedron -/

/-- The family holds an octahedron: six distinct labels in the three pairs `{b₁, b₂}`,
`{b₃, b₄}`, `{b₅, b₆}`, and the eight transversals of the three pairs in the family.  The
family can hold more triples.  There is no condition on the other triples. -/
def HoldsOctahedron (family : Finset (Finset (Fin 6))) (b₁ b₂ b₃ b₄ b₅ b₆ : Fin 6) : Prop :=
  Function.Injective ![b₁, b₂, b₃, b₄, b₅, b₆] ∧
    {b₁, b₃, b₅} ∈ family ∧ {b₁, b₃, b₆} ∈ family ∧ {b₁, b₄, b₅} ∈ family ∧
    {b₁, b₄, b₆} ∈ family ∧ {b₂, b₃, b₅} ∈ family ∧ {b₂, b₃, b₆} ∈ family ∧
    {b₂, b₄, b₅} ∈ family ∧ {b₂, b₄, b₆} ∈ family

open Pivot in
/-- An octahedron stays an octahedron when the two labels of the third pair change places. -/
theorem HoldsOctahedron.swapLast {family : Finset (Finset (Fin 6))} {b₁ b₂ b₃ b₄ b₅ b₆ : Fin 6}
    (h : HoldsOctahedron family b₁ b₂ b₃ b₄ b₅ b₆) :
    HoldsOctahedron family b₁ b₂ b₃ b₄ b₆ b₅ := by
  obtain ⟨hinj, m135, m136, m145, m146, m235, m236, m245, m246⟩ := h
  obtain ⟨d12, d13, d14, d15, d16, d23, d24, d25, d26, d34, d35, d36, d45, d46, d56⟩ :=
    distinct_of_injective hinj
  exact ⟨RungFourteen.injective_of_distinct6 d12 d13 d14 d16 d15 d23 d24 d26 d25 d34 d36 d35
    d46 d45 d56.symm, m136, m135, m146, m145, m236, m235, m246, m245⟩

open Pivot in
/-- An octahedron stays an octahedron after a cyclic shift of the three pairs. -/
theorem HoldsOctahedron.rotate {family : Finset (Finset (Fin 6))} {b₁ b₂ b₃ b₄ b₅ b₆ : Fin 6}
    (h : HoldsOctahedron family b₁ b₂ b₃ b₄ b₅ b₆) :
    HoldsOctahedron family b₃ b₄ b₅ b₆ b₁ b₂ := by
  obtain ⟨hinj, m135, m136, m145, m146, m235, m236, m245, m246⟩ := h
  obtain ⟨d12, d13, d14, d15, d16, d23, d24, d25, d26, d34, d35, d36, d45, d46, d56⟩ :=
    distinct_of_injective hinj
  refine ⟨RungFourteen.injective_of_distinct6 d34 d35 d36 d13.symm d23.symm d45 d46 d14.symm
    d24.symm d56 d15.symm d25.symm d16.symm d26.symm d12, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [triple_rot' b₁ b₃ b₅]
    exact m135
  · rw [triple_rot' b₂ b₃ b₅]
    exact m235
  · rw [triple_rot' b₁ b₃ b₆]
    exact m136
  · rw [triple_rot' b₂ b₃ b₆]
    exact m236
  · rw [triple_rot' b₁ b₄ b₅]
    exact m145
  · rw [triple_rot' b₂ b₄ b₅]
    exact m245
  · rw [triple_rot' b₁ b₄ b₆]
    exact m146
  · rw [triple_rot' b₂ b₄ b₆]
    exact m246

open Pivot in
/-- An octahedron stays an octahedron when the second pair and the third pair change
places. -/
theorem HoldsOctahedron.swapPairs {family : Finset (Finset (Fin 6))} {b₁ b₂ b₃ b₄ b₅ b₆ : Fin 6}
    (h : HoldsOctahedron family b₁ b₂ b₃ b₄ b₅ b₆) :
    HoldsOctahedron family b₁ b₂ b₅ b₆ b₃ b₄ := by
  obtain ⟨hinj, m135, m136, m145, m146, m235, m236, m245, m246⟩ := h
  obtain ⟨d12, d13, d14, d15, d16, d23, d24, d25, d26, d34, d35, d36, d45, d46, d56⟩ :=
    distinct_of_injective hinj
  refine ⟨RungFourteen.injective_of_distinct6 d12 d15 d16 d13 d14 d25 d26 d23 d24 d56 d35.symm
    d45.symm d36.symm d46.symm d34, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [triple_swap b₁ b₃ b₅]
    exact m135
  · rw [triple_swap b₁ b₄ b₅]
    exact m145
  · rw [triple_swap b₁ b₃ b₆]
    exact m136
  · rw [triple_swap b₁ b₄ b₆]
    exact m146
  · rw [triple_swap b₂ b₃ b₅]
    exact m235
  · rw [triple_swap b₂ b₄ b₅]
    exact m245
  · rw [triple_swap b₂ b₃ b₆]
    exact m236
  · rw [triple_swap b₂ b₄ b₆]
    exact m246

namespace OctaTwoFaces

/-- A set `D` of three labels is in the family, and three distinct labels `x, y, z` are in
`D`.  Then the triple `{x, y, z}` is in the family: it is the set `D`. -/
theorem triple_mem_of_mem_of_card {family : Finset (Finset (Fin 6))} {D : Finset (Fin 6)}
    (hD : D ∈ family) (hcard : D.card = 3) {x y z : Fin 6} (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D) :
    ({x, y, z} : Finset (Fin 6)) ∈ family := by
  have hsub : ({x, y, z} : Finset (Fin 6)) ⊆ D := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with e | e | e
    · rw [e]
      exact hx
    · rw [e]
      exact hy
    · rw [e]
      exact hz
  have hc : ({x, y, z} : Finset (Fin 6)).card = 3 :=
    Finset.card_eq_three.mpr ⟨x, y, z, hxy, hxz, hyz, rfl⟩
  have he : ({x, y, z} : Finset (Fin 6)) = D :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hc])
  rw [he]
  exact hD

/-- A set of three labels has a label that is not one of two specified labels. -/
theorem exists_third_mem {D : Finset (Fin 6)} (hcard : D.card = 3) (p q : Fin 6) :
    ∃ x ∈ D, x ≠ p ∧ x ≠ q := by
  have hlt : ({p, q} : Finset (Fin 6)).card < D.card := by
    rw [hcard]
    exact lt_of_le_of_lt Finset.card_le_two (by norm_num)
  obtain ⟨x, hx, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
  exact ⟨x, hx, hnot.1, hnot.2⟩

/-- Each label of `Fin 6` is one of six distinct labels. -/
theorem eq_label_of_injective {b₁ b₂ b₃ b₄ b₅ b₆ : Fin 6}
    (hinj : Function.Injective ![b₁, b₂, b₃, b₄, b₅, b₆]) (x : Fin 6) :
    x = b₁ ∨ x = b₂ ∨ x = b₃ ∨ x = b₄ ∨ x = b₅ ∨ x = b₆ := by
  obtain ⟨i, hi⟩ := Finite.injective_iff_surjective.mp hinj x
  rw [← hi]
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

/-- Two statements are not true together.  Then their two indicator numbers have a sum of
one or less. -/
theorem ite_pair_le {P Q : Prop} [Decidable P] [Decidable Q] (h : ¬ (P ∧ Q)) :
    (if P then 1 else 0) + (if Q then 1 else 0) ≤ 1 := by
  by_cases p : P
  · have q : ¬ Q := fun q => h ⟨p, q⟩
    have e : (if P then 1 else 0) + (if Q then 1 else 0) = 1 + 0 :=
      congrArg₂ (· + ·) (ite_eq_left p) (ite_eq_right q)
    exact e.le
  · have e : (if P then 1 else 0) + (if Q then 1 else 0) = 0 + (if Q then 1 else 0) :=
      congrArg₂ (· + ·) (ite_eq_right p) rfl
    rw [e, zero_add]
    by_cases q : Q
    · exact (ite_eq_left q).le
    · exact ((ite_eq_right q).trans_le (Nat.zero_le 1))

/-- Two statements are not true together, and it is not the case that exactly one is true.
Then their two indicator numbers have the sum zero. -/
theorem ite_pair_eq_zero {P Q : Prop} [Decidable P] [Decidable Q] (h : ¬ (P ∧ Q))
    (hs : ¬ ((P ∧ ¬ Q) ∨ (¬ P ∧ Q))) : (if P then 1 else 0) + (if Q then 1 else 0) = 0 := by
  have p : ¬ P := fun p => by
    by_cases q : Q
    · exact h ⟨p, q⟩
    · exact hs (Or.inl ⟨p, q⟩)
  have q : ¬ Q := fun q => hs (Or.inr ⟨p, q⟩)
  exact congrArg₂ (· + ·) (ite_eq_right p) (ite_eq_right q)

/-- **A TRIPLE THAT IS NOT A TRANSVERSAL HOLDS A FULL PAIR.**  Six distinct labels are in the
three pairs `{b₁, b₂}`, `{b₃, b₄}`, `{b₅, b₆}`.  A set `D` of three labels does not hold
exactly one label of each pair.  Then `D` holds the two labels of one pair.

The proof.  The number of the labels of `D` is the sum of six indicator numbers, one for each
label.  The sum is three.  If no pair is in `D`, each pair gives one or less to the sum.  A
pair with no label in `D` and with no second label out of `D` gives zero.  Then the sum is two
or less. -/
theorem pair_mem_of_not_separated {b₁ b₂ b₃ b₄ b₅ b₆ : Fin 6}
    (hinj : Function.Injective ![b₁, b₂, b₃, b₄, b₅, b₆]) {D : Finset (Fin 6)}
    (hcard : D.card = 3)
    (hns : ¬ (((b₁ ∈ D ∧ b₂ ∉ D) ∨ (b₁ ∉ D ∧ b₂ ∈ D))
      ∧ ((b₃ ∈ D ∧ b₄ ∉ D) ∨ (b₃ ∉ D ∧ b₄ ∈ D)) ∧ ((b₅ ∈ D ∧ b₆ ∉ D) ∨ (b₅ ∉ D ∧ b₆ ∈ D)))) :
    (b₁ ∈ D ∧ b₂ ∈ D) ∨ (b₃ ∈ D ∧ b₄ ∈ D) ∨ (b₅ ∈ D ∧ b₆ ∈ D) := by
  have hc : ∑ x : Fin 6, (if x ∈ D then 1 else 0) = 3 := by
    rw [← Finset.card_filter, Finset.filter_univ_mem]
    exact hcard
  have hc' : (if b₁ ∈ D then 1 else 0) + (if b₂ ∈ D then 1 else 0) + (if b₃ ∈ D then 1 else 0)
      + (if b₄ ∈ D then 1 else 0) + (if b₅ ∈ D then 1 else 0) + (if b₆ ∈ D then 1 else 0)
      = 3 :=
    (Light9.sum_six_labels hinj (fun x => if x ∈ D then 1 else 0)).symm.trans hc
  by_contra hno
  have n12 : ¬ (b₁ ∈ D ∧ b₂ ∈ D) := fun h => hno (Or.inl h)
  have n34 : ¬ (b₃ ∈ D ∧ b₄ ∈ D) := fun h => hno (Or.inr (Or.inl h))
  have n56 : ¬ (b₅ ∈ D ∧ b₆ ∈ D) := fun h => hno (Or.inr (Or.inr h))
  have l12 := ite_pair_le n12
  have l34 := ite_pair_le n34
  have l56 := ite_pair_le n56
  by_cases s12 : (b₁ ∈ D ∧ b₂ ∉ D) ∨ (b₁ ∉ D ∧ b₂ ∈ D)
  · by_cases s34 : (b₃ ∈ D ∧ b₄ ∉ D) ∨ (b₃ ∉ D ∧ b₄ ∈ D)
    · by_cases s56 : (b₅ ∈ D ∧ b₆ ∉ D) ∨ (b₅ ∉ D ∧ b₆ ∈ D)
      · exact hns ⟨s12, s34, s56⟩
      · have z := ite_pair_eq_zero n56 s56
        linarith
    · have z := ite_pair_eq_zero n34 s34
      linarith
  · have z := ite_pair_eq_zero n12 s12
    linarith

end OctaTwoFaces

open OctaTwoFaces Pivot in
/-- An octahedron in a family and a set `D` of three labels of the family with the labels
`b₁, b₂, b₅` give a configuration of Theorem F. -/
theorem HoldsOctahedron.isOctaFullPair {family : Finset (Finset (Fin 6))}
    {b₁ b₂ b₃ b₄ b₅ b₆ : Fin 6} (h : HoldsOctahedron family b₁ b₂ b₃ b₄ b₅ b₆)
    {D : Finset (Fin 6)} (hD : D ∈ family) (hcard : D.card = 3) (h1 : b₁ ∈ D) (h2 : b₂ ∈ D)
    (h5 : b₅ ∈ D) : IsOctaFullPairConfiguration family b₁ b₂ b₃ b₄ b₅ b₆ := by
  obtain ⟨hinj, m135, m136, m145, m146, m235, m236, m245, m246⟩ := h
  obtain ⟨d12, -, -, d15, -, -, -, d25, -, -, -, -, -, -, -⟩ := distinct_of_injective hinj
  exact ⟨hinj, m135, m136, m145, m146, m235, m236, m245, m246,
    triple_mem_of_mem_of_card hD hcard d12 d15 d25 h1 h2 h5⟩

open OctaTwoFaces in
/-- **NO TRIPLE OF THE ARGMAX FAMILY OF A CRUX HOLDS A FULL PAIR OF AN OCTAHEDRON OF THE
FAMILY.**  The argmax family of a crux holds the octahedron of the pairs `{b₁, b₂}`,
`{b₃, b₄}`, `{b₅, b₆}`.  Then no set `D` of the family holds the two labels `b₁` and `b₂`.

The proof.  The set `D` has three labels.  Its third label is one of `b₃, b₄, b₅, b₆`.  A
change of the labels of the octahedron puts this label in the place of `b₅`.  Theorem F
(`Gtz.SixThreeCrux.false_of_octaFullPair_mem_chartArgmaxFamily`) applies. -/
theorem SixThreeCrux.false_of_holdsOctahedron_of_pair_mem (crux : SixThreeCrux)
    {b₁ b₂ b₃ b₄ b₅ b₆ : Fin 6}
    (h : HoldsOctahedron (chartArgmaxFamily (chartPointOfDesign crux.design))
      b₁ b₂ b₃ b₄ b₅ b₆)
    {D : Finset (Fin 6)} (hD : D ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    (h1 : b₁ ∈ D) (h2 : b₂ ∈ D) : False := by
  have hcard : D.card = 3 := ((mem_chartArgmaxFamily_iff _ _).mp hD).1
  obtain ⟨x, hx, hx1, hx2⟩ := exists_third_mem hcard b₁ b₂
  rcases eq_label_of_injective h.1 x with e | e | e | e | e | e
  · exact hx1 e
  · exact hx2 e
  · exact crux.false_of_octaFullPair_mem_chartArgmaxFamily
      (h.swapPairs.isOctaFullPair hD hcard h1 h2 (e ▸ hx))
  · exact crux.false_of_octaFullPair_mem_chartArgmaxFamily
      (h.swapPairs.swapLast.isOctaFullPair hD hcard h1 h2 (e ▸ hx))
  · exact crux.false_of_octaFullPair_mem_chartArgmaxFamily
      (h.isOctaFullPair hD hcard h1 h2 (e ▸ hx))
  · exact crux.false_of_octaFullPair_mem_chartArgmaxFamily
      (h.swapLast.isOctaFullPair hD hcard h1 h2 (e ▸ hx))

open OctaTwoFaces in
/-- **NO CRUX HAS AN ARGMAX FAMILY THAT HOLDS AN OCTAHEDRON (the family theorem of the
octahedron).**  Six distinct labels are in three pairs.  The argmax family of a crux does not
hold the eight transversals of the three pairs.  There is no condition on the other triples
of the family.

The proof has two cases.  Case 1: each triple of the family holds exactly one label of each
pair.  This is the hypothesis `Gtz.IsOctahedronFamily` of the kernel Theorem O
(`Gtz.SixThreeCrux.false_of_octahedron_chartArgmaxFamily`).  Case 2: a triple `D` of the family
does not hold exactly one label of each pair.  The set `D` has three labels.  Then `D` holds
the two labels of one pair (`Gtz.OctaTwoFaces.pair_mem_of_not_separated`).  A cyclic shift of
the three pairs puts this pair in the first place, and
`Gtz.SixThreeCrux.false_of_holdsOctahedron_of_pair_mem` (Theorem F) applies.  Real-only. -/
theorem SixThreeCrux.false_of_holdsOctahedron_chartArgmaxFamily (crux : SixThreeCrux)
    {b₁ b₂ b₃ b₄ b₅ b₆ : Fin 6}
    (h : HoldsOctahedron (chartArgmaxFamily (chartPointOfDesign crux.design))
      b₁ b₂ b₃ b₄ b₅ b₆) : False := by
  by_cases hsep : ∀ D ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      ((b₁ ∈ D ∧ b₂ ∉ D) ∨ (b₁ ∉ D ∧ b₂ ∈ D)) ∧ ((b₃ ∈ D ∧ b₄ ∉ D) ∨ (b₃ ∉ D ∧ b₄ ∈ D))
        ∧ ((b₅ ∈ D ∧ b₆ ∉ D) ∨ (b₅ ∉ D ∧ b₆ ∈ D))
  · obtain ⟨hinj, m135, m136, m145, m146, m235, m236, m245, m246⟩ := h
    exact crux.false_of_octahedron_chartArgmaxFamily
      ⟨hinj, m135, m136, m145, m146, m235, m236, m245, m246, hsep⟩
  · obtain ⟨D, hD⟩ := not_forall.mp hsep
    obtain ⟨hDmem, hns⟩ := Classical.not_imp.mp hD
    have hcard : D.card = 3 := ((mem_chartArgmaxFamily_iff _ _).mp hDmem).1
    rcases pair_mem_of_not_separated h.1 hcard hns with ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩
    · exact crux.false_of_holdsOctahedron_of_pair_mem h hDmem p q
    · exact crux.false_of_holdsOctahedron_of_pair_mem h.rotate hDmem p q
    · exact crux.false_of_holdsOctahedron_of_pair_mem h.rotate.rotate hDmem p q

end Gtz
