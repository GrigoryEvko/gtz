/-
# Two hubs on one four-cycle have the weight sum one (agent LA21)

## What this module does

It is the kernel text of Theorem A of agent TP1 (report `tp1_report.txt`, sections 2 and 8).
Six vectors of `ℝ³` have the labels `c, d, k, l, m, n` and a Parseval identity
`Σ sₑ aₑ aₑᵀ = 1`.  The six atom matrices are linearly independent.  The labels `c` and `d` are
hubs on the four-cycle `k - m - l - n`: the eight triples of one hub and one pair of the cycle
are tight.  Each hub has one tight diagonal triple (`h, k, l` or `h, m, n`).  Then
`s_c + s_d = 1`.  The weight sum is `1 + s_k + s_l + s_m + s_n`.  It is above one if the four
other weights have a positive sum.

No crux has such a configuration in its argmax family: the weights of the scaled atoms are
positive and their sum is below one.  This closes the classes with the masks 32736 and 31203.

## The proof

For a hub `h` put `m_h = |a_h|² - 1`, `D = (aₖ ⬝ aₘ) (aₗ ⬝ aₙ) - (aₖ ⬝ aₙ) (aₗ ⬝ aₘ)` and
`Λ_h = L_km L_ln - L_kn L_lm` with the link forms `L_xy` of the hub
(`Gtz.LinkConfig.linkForm`).

1. **The bracket identity** (`Gtz.TwoHubSum.bracket_identity`): a polynomial identity,
   `m_h ([h, k, l] [h, m, n] - D) = Λ_h`.
2. **The Parseval identity at two cross products** (`Gtz.TwoHubSum.parseval_brackets`):
   `s_c [c, k, l] [c, m, n] + s_d [d, k, l] [d, m, n] = D`.  It is the pair identity
   `Gtz.Pivot.pair_identity`.
3. **The even cycle** (`Gtz.TwoHubSum.even_cycle`, `Gtz.TwoHubSum.linkDet_eq_zero`): the four
   link readings and two triangle laws give `Λ_h = 0`.
4. **A hub is heavy** (`Gtz.TwoHubSum.one_lt_hub`): `m_h > 0`.  If not, the hub is a unit vector
   orthogonal to the four atoms of the cycle, and a product of two linear forms is zero at the
   six atoms.
5. So `[h, k, l] [h, m, n] = D` at the two hubs (`Gtz.TwoHubSum.bracket_eq_cross`), and step 2
   is `(s_c + s_d - 1) D = 0`.
6. **The cross number is not zero** (`Gtz.TwoHubSum.cross_number_ne_zero`).  If `D = 0`, the
   quadric `x ↦ ((aₖ × aₗ) ⬝ x) ((aₘ × aₙ) ⬝ x)` is zero at the six atoms.

## A deviation from the hand text

The hand text proves step 6 with five more polynomial identities and four cases.  The kernel
text does not use them: step 5 gives `[h, k, l] [h, m, n] = D = 0` at each hub, and this is the
common quadric directly.  The hypothesis "the link form `L_km` is not zero" is not necessary.

## Field status

Real-only: the triangle law `Gtz.LinkConfig.link_triangle` is real-only.
-/
import Mathlib
import Gtz.Wave.PairIdentity
import Gtz.Wave.TwinEleven

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

namespace TwoHubSum

open LightAtom LinkConfig TightFour SpectralChain Light9 Pivot

/-! ## The polynomial identities -/

/-- **THE BRACKET IDENTITY (TP1, section 8, A1).**  For a hub `h` and four vectors `k, l, m, n`:
`(|h|² - 1) ([h, k, l] [h, m, n] - D)` is the link determinant
`L_km L_ln - L_kn L_lm` of the hub.  The number `D` is
`(k ⬝ m) (l ⬝ n) - (k ⬝ n) (l ⬝ m)`.  A polynomial identity. -/
theorem bracket_identity (h k l m n : Fin 3 → ℝ) :
    (h ⬝ᵥ h - 1) * (h ⬝ᵥ (k ⨯₃ l) * (h ⬝ᵥ (m ⨯₃ n))
        - ((k ⬝ᵥ m) * (l ⬝ᵥ n) - (k ⬝ᵥ n) * (l ⬝ᵥ m)))
      = linkForm h k m * linkForm h l n - linkForm h k n * linkForm h l m := by
  rw [triple_mul_triple k l h m n h, dotProduct_comm k h, dotProduct_comm l h]
  simp only [det3, linkForm]
  ring

/-- **THE PARSEVAL IDENTITY AT TWO CROSS PRODUCTS (TP1, section 8, A2).**  Six atoms with the
labels `k, l, m, n, c, d` have a Parseval identity.  Then
`s_c [c, k, l] [c, m, n] + s_d [d, k, l] [d, m, n] = D`.  This is the pair identity
`Gtz.Pivot.pair_identity` with the two determinants as products of triple products. -/
theorem parseval_brackets {ak al am an ac ad : Fin 3 → ℝ} {sk sl sm sn sc sd : ℝ}
    (hpars : sk • atomMatrix ak + sl • atomMatrix al + sm • atomMatrix am + sn • atomMatrix an
      + sc • atomMatrix ac + sd • atomMatrix ad = 1) :
    sc * (ac ⬝ᵥ (ak ⨯₃ al) * (ac ⬝ᵥ (am ⨯₃ an)))
        + sd * (ad ⬝ᵥ (ak ⨯₃ al) * (ad ⬝ᵥ (am ⨯₃ an)))
      = (ak ⬝ᵥ am) * (al ⬝ᵥ an) - (ak ⬝ᵥ an) * (al ⬝ᵥ am) := by
  rw [triple_mul_triple ak al ac am an ac, triple_mul_triple ak al ad am an ad]
  exact pair_identity hpars

/-! ## The even cycle of a hub -/

/-- **THE EVEN CYCLE, the statement on real numbers (TP1, section 8, A4).**  Four numbers
`X_k, X_l, X_m, X_n` and four numbers `P₁, P₂, P₃, P₄` have `X_k X_m = P₁²`, `X_l X_m = P₂²`,
`X_l X_n = P₃²` and `X_k X_n = P₄²`.  A number `T` has `T P₁ P₂ < 0` and `T P₄ P₃ < 0`.  Then
`P₁ P₃ = P₄ P₂`.  The two products have equal squares, and their product is positive. -/
theorem even_cycle {Xk Xl Xm Xn P1 P2 P3 P4 T : ℝ} (h1 : Xk * Xm = P1 ^ 2)
    (h2 : Xl * Xm = P2 ^ 2) (h3 : Xl * Xn = P3 ^ 2) (h4 : Xk * Xn = P4 ^ 2)
    (t1 : T * P1 * P2 < 0) (t2 : T * P4 * P3 < 0) : P1 * P3 = P4 * P2 := by
  have hsq : (P1 * P3 - P4 * P2) * (P1 * P3 + P4 * P2) = 0 := by
    linear_combination (-P3 ^ 2) * h1 - Xk * Xm * h3 + P2 ^ 2 * h4 + Xk * Xn * h2
  rcases mul_eq_zero.mp hsq with h | h
  · linarith
  · exfalso
    have hpos : 0 < T * P1 * P2 * (T * P4 * P3) := mul_pos_of_neg_of_neg t1 t2
    have e : T * P1 * P2 * (T * P4 * P3) = -(T * P4 * P2) ^ 2 := by
      linear_combination (T ^ 2 * P4 * P2) * h
    rw [e] at hpos
    linarith [sq_nonneg (T * P4 * P2)]

/-- **THE LINK DETERMINANT OF A HUB IS ZERO (TP1, Lemma 2 and section 8, A5).**  The hub `h` has
`|h| > 1`.  The four triples of `h` with the pairs `km`, `lm`, `ln`, `kn` of the cycle are
tight, and one of the two diagonal triples `h, k, l` and `h, m, n` is tight.  Then
`L_km L_ln = L_kn L_lm` for the link forms of the hub.  The proof uses the four link readings
(`Gtz.LinkConfig.link_reading`) and two triangle laws (`Gtz.LinkConfig.link_triangle`).
Real-only. -/
theorem linkDet_eq_zero {h k l m n : Fin 3 → ℝ} (hh : 1 < h ⬝ᵥ h)
    (tkm : IsTightGap (lightTripleGap h k m)) (tlm : IsTightGap (lightTripleGap h l m))
    (tln : IsTightGap (lightTripleGap h l n)) (tkn : IsTightGap (lightTripleGap h k n))
    (hdiag : IsTightGap (lightTripleGap h k l) ∨ IsTightGap (lightTripleGap h m n)) :
    linkForm h k m * linkForm h l n = linkForm h k n * linkForm h l m := by
  obtain ⟨-, -, rkm⟩ := link_reading hh tkm
  obtain ⟨-, -, rlm⟩ := link_reading hh tlm
  obtain ⟨-, -, rln⟩ := link_reading hh tln
  obtain ⟨-, -, rkn⟩ := link_reading hh tkn
  rcases hdiag with tkl | tmn
  · exact even_cycle rkm rlm rln rkn (link_triangle hh tkl tkm tlm)
      (link_triangle hh tkl tkn tln)
  · have tmk : IsTightGap (lightTripleGap h m k) :=
      isTightGap_of_eq tkm (by simp only [lightTripleGap]; abel)
    have tnk : IsTightGap (lightTripleGap h n k) :=
      isTightGap_of_eq tkn (by simp only [lightTripleGap]; abel)
    have tml : IsTightGap (lightTripleGap h m l) :=
      isTightGap_of_eq tlm (by simp only [lightTripleGap]; abel)
    have tnl : IsTightGap (lightTripleGap h n l) :=
      isTightGap_of_eq tln (by simp only [lightTripleGap]; abel)
    have t1 := link_triangle hh tmn tmk tnk
    have t2 := link_triangle hh tmn tml tnl
    rw [linkForm_comm h m k, linkForm_comm h n k] at t1
    rw [linkForm_comm h m l, linkForm_comm h n l] at t2
    have e := even_cycle (Xk := linkExcess h m) (Xl := linkExcess h n) (Xm := linkExcess h k)
      (Xn := linkExcess h l) (by rw [mul_comm]; exact rkm) (by rw [mul_comm]; exact rkn)
      (by rw [mul_comm]; exact rln) (by rw [mul_comm]; exact rlm) t1 t2
    linear_combination e

/-- **The bracket product of a hub is the cross number.**  The hub `h` has `|h| > 1` and a
link determinant zero.  Then `[h, k, l] [h, m, n] = D`.  This is the bracket identity with the
right side zero. -/
theorem bracket_eq_cross {h k l m n : Fin 3 → ℝ} (hh : 1 < h ⬝ᵥ h)
    (hlam : linkForm h k m * linkForm h l n = linkForm h k n * linkForm h l m) :
    h ⬝ᵥ (k ⨯₃ l) * (h ⬝ᵥ (m ⨯₃ n)) = (k ⬝ᵥ m) * (l ⬝ᵥ n) - (k ⬝ᵥ n) * (l ⬝ᵥ m) := by
  have hb := bracket_identity h k l m n
  rw [hlam, sub_self] at hb
  have hm : h ⬝ᵥ h - 1 ≠ 0 := (sub_pos.mpr hh).ne'
  exact sub_eq_zero.mp ((mul_eq_zero.mp hb).resolve_left hm)

/-! ## The common quadric of two linear forms -/

/-- **A PRODUCT OF TWO LINEAR FORMS IS NOT ZERO AT SIX ATOMS WITH NO COMMON QUADRIC (TP1,
section 8, A8, the fact (Q6)).**  Two nonzero vectors `w` and `w'` have
`(w ⬝ a) (w' ⬝ a) = 0` at each of six atoms.  Then the symmetric matrix `w w'ᵀ + w' wᵀ` is a
nonzero quadric that is zero at the six atoms. -/
theorem false_of_product_quadric {a1 a2 a3 a4 a5 a6 w w' : Fin 3 → ℝ}
    (hquad : ∀ S : Matrix (Fin 3) (Fin 3) ℝ, Sᵀ = S → a1 ⬝ᵥ (S *ᵥ a1) = 0 →
      a2 ⬝ᵥ (S *ᵥ a2) = 0 → a3 ⬝ᵥ (S *ᵥ a3) = 0 → a4 ⬝ᵥ (S *ᵥ a4) = 0 →
      a5 ⬝ᵥ (S *ᵥ a5) = 0 → a6 ⬝ᵥ (S *ᵥ a6) = 0 → S = 0)
    (hw : w ≠ 0) (hw' : w' ≠ 0) (h1 : w ⬝ᵥ a1 * (w' ⬝ᵥ a1) = 0)
    (h2 : w ⬝ᵥ a2 * (w' ⬝ᵥ a2) = 0) (h3 : w ⬝ᵥ a3 * (w' ⬝ᵥ a3) = 0)
    (h4 : w ⬝ᵥ a4 * (w' ⬝ᵥ a4) = 0) (h5 : w ⬝ᵥ a5 * (w' ⬝ᵥ a5) = 0)
    (h6 : w ⬝ᵥ a6 * (w' ⬝ᵥ a6) = 0) : False := by
  have hS := hquad (vecMulVec w w' + vecMulVec w' w)
    (by rw [transpose_add, transpose_vecMulVec, transpose_vecMulVec, add_comm])
    (by rw [quad_rank_two]; linear_combination 2 * h1)
    (by rw [quad_rank_two]; linear_combination 2 * h2)
    (by rw [quad_rank_two]; linear_combination 2 * h3)
    (by rw [quad_rank_two]; linear_combination 2 * h4)
    (by rw [quad_rank_two]; linear_combination 2 * h5)
    (by rw [quad_rank_two]; linear_combination 2 * h6)
  have q1 := quad_rank_two w w' w
  have q2 := quad_rank_two w w' (w + w')
  rw [hS, zero_mulVec, dotProduct_zero] at q1 q2
  have hww := dot_self_pos hw
  have hww' := dot_self_pos hw'
  have hcross : w' ⬝ᵥ w = 0 := by
    rcases mul_eq_zero.mp q1.symm with h | h
    · linarith
    · exact h
  rw [dotProduct_add, dotProduct_add, dotProduct_comm w w', hcross] at q2
  nlinarith [mul_pos hww hww']

/-- Two vectors of `ℝ³` have a common nonzero orthogonal vector.  The matrix with the rows
`a, b, 0` has the determinant zero. -/
theorem exists_ne_zero_orthogonal_pair (a b : Fin 3 → ℝ) :
    ∃ p : Fin 3 → ℝ, p ≠ 0 ∧ p ⬝ᵥ a = 0 ∧ p ⬝ᵥ b = 0 := by
  have hdet : (Matrix.of ![a, b, 0]).det = 0 :=
    Matrix.det_eq_zero_of_row_eq_zero 2 (fun _ => rfl)
  obtain ⟨p, hp, hMp⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  refine ⟨p, hp, ?_, ?_⟩
  · rw [dotProduct_comm]
    exact congrFun hMp 0
  · rw [dotProduct_comm]
    exact congrFun hMp 1

/-- **A HUB IS HEAVY (TP1, Lemma 0 and section 8, A9).**  The six atoms `k, l, m, n, h, d` have
no common quadric, and the triples `h, k, m` and `h, l, n` are tight.  Then `|h| > 1`.  If
`|h| = 1`, the hub is orthogonal to `k, l, m, n` (`Gtz.LinkConfig.dot_eq_zero_of_unit`).  A
nonzero vector `p` is orthogonal to `h` and `d`.  The product of the two linear forms of `h`
and `p` is zero at the six atoms. -/
theorem one_lt_hub {h d k l m n : Fin 3 → ℝ}
    (hquad : ∀ S : Matrix (Fin 3) (Fin 3) ℝ, Sᵀ = S → k ⬝ᵥ (S *ᵥ k) = 0 →
      l ⬝ᵥ (S *ᵥ l) = 0 → m ⬝ᵥ (S *ᵥ m) = 0 → n ⬝ᵥ (S *ᵥ n) = 0 →
      h ⬝ᵥ (S *ᵥ h) = 0 → d ⬝ᵥ (S *ᵥ d) = 0 → S = 0)
    (tkm : IsTightGap (lightTripleGap h k m)) (tln : IsTightGap (lightTripleGap h l n)) :
    1 < h ⬝ᵥ h := by
  rcases (one_le_of_isTightGap tkm).lt_or_eq with hlt | heq
  · exact hlt
  · exfalso
    obtain ⟨hk, hm⟩ := dot_eq_zero_of_unit tkm heq.symm
    obtain ⟨hl, hn⟩ := dot_eq_zero_of_unit tln heq.symm
    have h0 : h ≠ 0 := by
      intro hz
      rw [hz, dotProduct_zero] at heq
      exact one_ne_zero heq
    obtain ⟨p, hp, hph, hpd⟩ := exists_ne_zero_orthogonal_pair h d
    exact false_of_product_quadric hquad h0 hp (by rw [hk, zero_mul]) (by rw [hl, zero_mul])
      (by rw [hm, zero_mul]) (by rw [hn, zero_mul]) (by rw [hph, mul_zero])
      (by rw [hpd, mul_zero])

/-- **THE CROSS NUMBER IS NOT ZERO (TP1, Lemma 3).**  The six atoms have no common quadric, the
atoms `k, l` are not parallel and the atoms `m, n` are not parallel.  The bracket product
`[h, k, l] [h, m, n]` of each hub is the cross number `D`.  Then `D ≠ 0`.  If `D = 0`, the
product of the linear forms of `k × l` and `m × n` is zero at the six atoms. -/
theorem cross_number_ne_zero {ac ad ak al am an : Fin 3 → ℝ}
    (hquad : ∀ S : Matrix (Fin 3) (Fin 3) ℝ, Sᵀ = S → ak ⬝ᵥ (S *ᵥ ak) = 0 →
      al ⬝ᵥ (S *ᵥ al) = 0 → am ⬝ᵥ (S *ᵥ am) = 0 → an ⬝ᵥ (S *ᵥ an) = 0 →
      ac ⬝ᵥ (S *ᵥ ac) = 0 → ad ⬝ᵥ (S *ᵥ ad) = 0 → S = 0)
    (hkl : ak ⨯₃ al ≠ 0) (hmn : am ⨯₃ an ≠ 0)
    (ec : ac ⬝ᵥ (ak ⨯₃ al) * (ac ⬝ᵥ (am ⨯₃ an))
      = (ak ⬝ᵥ am) * (al ⬝ᵥ an) - (ak ⬝ᵥ an) * (al ⬝ᵥ am))
    (ed : ad ⬝ᵥ (ak ⨯₃ al) * (ad ⬝ᵥ (am ⨯₃ an))
      = (ak ⬝ᵥ am) * (al ⬝ᵥ an) - (ak ⬝ᵥ an) * (al ⬝ᵥ am)) :
    (ak ⬝ᵥ am) * (al ⬝ᵥ an) - (ak ⬝ᵥ an) * (al ⬝ᵥ am) ≠ 0 := by
  intro h0
  rw [h0] at ec ed
  refine false_of_product_quadric hquad hkl hmn ?_ ?_ ?_ ?_ ?_ ?_
  · rw [dotProduct_comm (ak ⨯₃ al) ak, dot_self_cross, zero_mul]
  · rw [dotProduct_comm (ak ⨯₃ al) al, dot_cross_self, zero_mul]
  · rw [dotProduct_comm (am ⨯₃ an) am, dot_self_cross, mul_zero]
  · rw [dotProduct_comm (am ⨯₃ an) an, dot_cross_self, mul_zero]
  · rw [dotProduct_comm (ak ⨯₃ al) ac, dotProduct_comm (am ⨯₃ an) ac]
    exact ec
  · rw [dotProduct_comm (ak ⨯₃ al) ad, dotProduct_comm (am ⨯₃ an) ad]
    exact ed

/-! ## Theorem A on six named vectors -/

/-- **THEOREM A OF TP1, the form with six named vectors.**  Six atoms `k, l, m, n, c, d` of `ℝ³`
have a Parseval identity `Σ sₑ aₑ aₑᵀ = 1` and no common quadric.  The atoms `k, l` are not
parallel, and the atoms `m, n` are not parallel.  The eight triples of a hub `c` or `d` with a
pair `km`, `lm`, `ln`, `kn` of the cycle are tight.  One diagonal triple of `c` (`c, k, l` or
`c, m, n`) is tight, and one diagonal triple of `d` is tight.  Then `s_c + s_d = 1`.

No sign of a weight is a hypothesis, and no triple out of the ten triples is in the
statement.  Real-only. -/
theorem hub_sum_eq_one {ac ad ak al am an : Fin 3 → ℝ} {sc sd sk sl sm sn : ℝ}
    (hpars : sk • atomMatrix ak + sl • atomMatrix al + sm • atomMatrix am + sn • atomMatrix an
      + sc • atomMatrix ac + sd • atomMatrix ad = 1)
    (hquad : ∀ S : Matrix (Fin 3) (Fin 3) ℝ, Sᵀ = S → ak ⬝ᵥ (S *ᵥ ak) = 0 →
      al ⬝ᵥ (S *ᵥ al) = 0 → am ⬝ᵥ (S *ᵥ am) = 0 → an ⬝ᵥ (S *ᵥ an) = 0 →
      ac ⬝ᵥ (S *ᵥ ac) = 0 → ad ⬝ᵥ (S *ᵥ ad) = 0 → S = 0)
    (hkl : ak ⨯₃ al ≠ 0) (hmn : am ⨯₃ an ≠ 0)
    (ckm : IsTightGap (lightTripleGap ac ak am)) (clm : IsTightGap (lightTripleGap ac al am))
    (cln : IsTightGap (lightTripleGap ac al an)) (ckn : IsTightGap (lightTripleGap ac ak an))
    (dkm : IsTightGap (lightTripleGap ad ak am)) (dlm : IsTightGap (lightTripleGap ad al am))
    (dln : IsTightGap (lightTripleGap ad al an)) (dkn : IsTightGap (lightTripleGap ad ak an))
    (cdiag : IsTightGap (lightTripleGap ac ak al) ∨ IsTightGap (lightTripleGap ac am an))
    (ddiag : IsTightGap (lightTripleGap ad ak al) ∨ IsTightGap (lightTripleGap ad am an)) :
    sc + sd = 1 := by
  have hc1 : 1 < ac ⬝ᵥ ac := one_lt_hub hquad ckm cln
  have hd1 : 1 < ad ⬝ᵥ ad :=
    one_lt_hub (fun S hS qk ql qm qn qd qc => hquad S hS qk ql qm qn qc qd) dkm dln
  have ec := bracket_eq_cross hc1 (linkDet_eq_zero hc1 ckm clm cln ckn cdiag)
  have ed := bracket_eq_cross hd1 (linkDet_eq_zero hd1 dkm dlm dln dkn ddiag)
  have hD := cross_number_ne_zero hquad hkl hmn ec ed
  have hP := parseval_brackets hpars
  rw [ec, ed] at hP
  have e : (sc + sd - 1)
      * ((ak ⬝ᵥ am) * (al ⬝ᵥ an) - (ak ⬝ᵥ an) * (al ⬝ᵥ am)) = 0 := by
    linear_combination hP
  have hsum := (mul_eq_zero.mp e).resolve_right hD
  linarith

end TwoHubSum

/-! ## Theorem A on six labels -/

open TwoHubSum Pivot Light9 LightAtom TightFour in
/-- **THEOREM A OF TP1 (two hubs on one four-cycle have the weight sum one), the form with six
labels.**  Six vectors `a 0, …, a 5` of `ℝ³` have a Parseval identity `Σ s c (a c) (a c)ᵀ = 1`,
and the six atom matrices are linearly independent.  The labels are
`(c, d, k, l, m, n) = (0, 1, 2, 3, 4, 5)`.  The eight triples of a hub `c` or `d` with a pair
`km`, `lm`, `ln`, `kn` of the cycle `k - m - l - n` are tight.  One diagonal triple of `c`
(`c, k, l` or `c, m, n`) is tight, and one diagonal triple of `d` is tight.  Then
`s c + s d = 1`.

The hypotheses are the Parseval identity, the independence of the six dyads and ten tight
triples.  No sign of a weight is a hypothesis.  Real-only. -/
theorem sum_eq_one_of_twoHubSum {a : Fin 6 → Fin 3 → ℝ} {s : Fin 6 → ℝ}
    (hpars : ∑ c, s c • atomMatrix (a c) = 1)
    (hindep : LinearIndependent ℝ fun c => atomMatrix (a c))
    (ckm : IsTightGap (lightTripleGap (a 0) (a 2) (a 4)))
    (clm : IsTightGap (lightTripleGap (a 0) (a 3) (a 4)))
    (cln : IsTightGap (lightTripleGap (a 0) (a 3) (a 5)))
    (ckn : IsTightGap (lightTripleGap (a 0) (a 2) (a 5)))
    (dkm : IsTightGap (lightTripleGap (a 1) (a 2) (a 4)))
    (dlm : IsTightGap (lightTripleGap (a 1) (a 3) (a 4)))
    (dln : IsTightGap (lightTripleGap (a 1) (a 3) (a 5)))
    (dkn : IsTightGap (lightTripleGap (a 1) (a 2) (a 5)))
    (cdiag : IsTightGap (lightTripleGap (a 0) (a 2) (a 3))
      ∨ IsTightGap (lightTripleGap (a 0) (a 4) (a 5)))
    (ddiag : IsTightGap (lightTripleGap (a 1) (a 2) (a 3))
      ∨ IsTightGap (lightTripleGap (a 1) (a 4) (a 5))) :
    s 0 + s 1 = 1 := by
  have hne : ∀ c, a c ≠ 0 := fun c h0 => by
    apply hindep.ne_zero c
    show atomMatrix (a c) = 0
    rw [h0, atomMatrix, vecMulVec_zero]
  have hpars' : s 2 • atomMatrix (a 2) + s 3 • atomMatrix (a 3) + s 4 • atomMatrix (a 4)
      + s 5 • atomMatrix (a 5) + s 0 • atomMatrix (a 0) + s 1 • atomMatrix (a 1) = 1 := by
    rw [← hpars, Fin.sum_univ_six]
    abel
  exact hub_sum_eq_one hpars'
    (fun S hS q2 q3 q4 q5 q0 q1 => no_common_quadric_of_linearIndependent hindep hS (fun c => by
      fin_cases c
      exacts [q0, q1, q2, q3, q4, q5]))
    (cross_ne_zero_of_not_parallel (hne 2)
      (fun ρ => not_parallel_of_linearIndependent hindep (c := 2) (d := 3) (by decide) ρ))
    (cross_ne_zero_of_not_parallel (hne 4)
      (fun ρ => not_parallel_of_linearIndependent hindep (c := 4) (d := 5) (by decide) ρ))
    ckm clm cln ckn dkm dlm dln dkn cdiag ddiag

open TwoHubSum in
/-- **THE WEIGHT SUM OF TWO HUBS ON ONE FOUR-CYCLE IS ABOVE ONE.**  The hypotheses of
`Gtz.sum_eq_one_of_twoHubSum`, and the four weights of the cycle have a positive sum.  Then
the weight sum is above one: it is `1 + s k + s l + s m + s n`. -/
theorem one_lt_sum_of_twoHubSum {a : Fin 6 → Fin 3 → ℝ} {s : Fin 6 → ℝ}
    (hpos : 0 < s 2 + s 3 + s 4 + s 5) (hpars : ∑ c, s c • atomMatrix (a c) = 1)
    (hindep : LinearIndependent ℝ fun c => atomMatrix (a c))
    (ckm : IsTightGap (lightTripleGap (a 0) (a 2) (a 4)))
    (clm : IsTightGap (lightTripleGap (a 0) (a 3) (a 4)))
    (cln : IsTightGap (lightTripleGap (a 0) (a 3) (a 5)))
    (ckn : IsTightGap (lightTripleGap (a 0) (a 2) (a 5)))
    (dkm : IsTightGap (lightTripleGap (a 1) (a 2) (a 4)))
    (dlm : IsTightGap (lightTripleGap (a 1) (a 3) (a 4)))
    (dln : IsTightGap (lightTripleGap (a 1) (a 3) (a 5)))
    (dkn : IsTightGap (lightTripleGap (a 1) (a 2) (a 5)))
    (cdiag : IsTightGap (lightTripleGap (a 0) (a 2) (a 3))
      ∨ IsTightGap (lightTripleGap (a 0) (a 4) (a 5)))
    (ddiag : IsTightGap (lightTripleGap (a 1) (a 2) (a 3))
      ∨ IsTightGap (lightTripleGap (a 1) (a 4) (a 5))) :
    1 < ∑ c, s c := by
  have h := sum_eq_one_of_twoHubSum hpars hindep ckm clm cln ckn dkm dlm dln dkn cdiag ddiag
  rw [Fin.sum_univ_six]
  linarith

/-! ## The crux form -/

/-- A configuration of Theorem A in a family of triples of `Fin 6`: six distinct labels
`c, d, k, l, m, n`, the eight triples of a hub `c` or `d` with a pair `km`, `lm`, `ln`, `kn` of
the cycle `k - m - l - n` in the family, one diagonal triple of `c` (`c k l` or `c m n`) in the
family, and one diagonal triple of `d` in the family. -/
def IsTwoHubSumConfiguration (family : Finset (Finset (Fin 6))) (c d k l m n : Fin 6) : Prop :=
  Function.Injective ![c, d, k, l, m, n] ∧
    {c, k, m} ∈ family ∧ {c, l, m} ∈ family ∧ {c, l, n} ∈ family ∧ {c, k, n} ∈ family ∧
    {d, k, m} ∈ family ∧ {d, l, m} ∈ family ∧ {d, l, n} ∈ family ∧ {d, k, n} ∈ family ∧
    ({c, k, l} ∈ family ∨ {c, m, n} ∈ family) ∧ ({d, k, l} ∈ family ∨ {d, m, n} ∈ family)

open Pivot Light9 LightAtom TightFour in
/-- **NO CRUX HAS A CONFIGURATION OF THEOREM A IN ITS ARGMAX FAMILY (Theorem A of TP1, the crux
form).**  Six distinct labels `c, d, k, l, m, n` do not have the eight cycle triples of the
hubs `c, d` and one diagonal triple of each hub in the argmax family of a crux.  The family can
hold more triples.

The proof.  The ten triples are tight for the scaled atoms
(`Gtz.SixThreeCrux.isTightGap_cruxScaledAtom`), the scaled atoms have a Parseval identity with
the weights `t_c + v` (`Gtz.SixThreeCrux.sum_smul_atomMatrix_cruxScaledAtom`), and their atom
matrices are linearly independent.  `Gtz.sum_eq_one_of_twoHubSum` gives the weight sum one for
the two hubs.  The four other weights are positive
(`Gtz.SixThreeCrux.weight_add_value_pos`).  So the weight sum is above one.  But the weight sum
of a crux is `1 + 6 v < 1` (`Gtz.SixThreeCrux.sum_weight_add_value`).  Real-only. -/
theorem SixThreeCrux.false_of_twoHubSum_mem_chartArgmaxFamily (crux : SixThreeCrux)
    {c d k l m n : Fin 6}
    (hconfig : IsTwoHubSumConfiguration (chartArgmaxFamily (chartPointOfDesign crux.design))
      c d k l m n) : False := by
  obtain ⟨hinj, mckm, mclm, mcln, mckn, mdkm, mdlm, mdln, mdkn, mc, md⟩ := hconfig
  obtain ⟨-, dck, dcl, dcm, dcn, ddk, ddl, ddm, ddn, dkl, dkm, dkn, dlm, dln, dmn⟩ :=
    distinct_of_injective hinj
  obtain ⟨multiplier, selection, hdata⟩ := crux.exists_multiplier_isChartStationaryData
  have hvneg := crux.hasNegativeChartValue
  have hP := crux.sum_smul_atomMatrix_cruxScaledAtom
  rw [sum_six_labels hinj] at hP
  have hW := crux.sum_weight_add_value
  rw [sum_six_labels hinj] at hW
  have hpars : ∑ i : Fin 6,
      (fun i : Fin 6 => crux.design.weight (![c, d, k, l, m, n] i)
        + chartObjective (chartPointOfDesign crux.design)) i
      • atomMatrix ((fun i : Fin 6 => cruxScaledAtom crux (![c, d, k, l, m, n] i)) i)
      = 1 := by
    rw [Fin.sum_univ_six]
    exact hP
  have h : crux.design.weight c + chartObjective (chartPointOfDesign crux.design)
      + (crux.design.weight d + chartObjective (chartPointOfDesign crux.design)) = 1 :=
    sum_eq_one_of_twoHubSum
      (a := fun i : Fin 6 => cruxScaledAtom crux (![c, d, k, l, m, n] i))
      (s := fun i : Fin 6 => crux.design.weight (![c, d, k, l, m, n] i)
        + chartObjective (chartPointOfDesign crux.design))
      hpars (crux.linearIndependent_atomMatrix_cruxScaledAtom hinj)
      (crux.isTightGap_cruxScaledAtom dck dcm dkm mckm)
      (crux.isTightGap_cruxScaledAtom dcl dcm dlm mclm)
      (crux.isTightGap_cruxScaledAtom dcl dcn dln mcln)
      (crux.isTightGap_cruxScaledAtom dck dcn dkn mckn)
      (crux.isTightGap_cruxScaledAtom ddk ddm dkm mdkm)
      (crux.isTightGap_cruxScaledAtom ddl ddm dlm mdlm)
      (crux.isTightGap_cruxScaledAtom ddl ddn dln mdln)
      (crux.isTightGap_cruxScaledAtom ddk ddn dkn mdkn)
      (mc.imp (crux.isTightGap_cruxScaledAtom dck dcl dkl)
        (crux.isTightGap_cruxScaledAtom dcm dcn dmn))
      (md.imp (crux.isTightGap_cruxScaledAtom ddk ddl dkl)
        (crux.isTightGap_cruxScaledAtom ddm ddn dmn))
  have hk := crux.weight_add_value_pos hdata k
  have hl := crux.weight_add_value_pos hdata l
  have hm := crux.weight_add_value_pos hdata m
  have hn := crux.weight_add_value_pos hdata n
  linarith

/-- A configuration of the class with the mask 32736 in a family of triples of `Fin 6`, in the
labels of the list of the classes: six distinct labels `b₁, …, b₆` and the ten triples
`135 136 145 146 156 234 235 236 245 246` of the labels in the family. -/
def IsClass32736Configuration (family : Finset (Finset (Fin 6)))
    (b₁ b₂ b₃ b₄ b₅ b₆ : Fin 6) : Prop :=
  Function.Injective ![b₁, b₂, b₃, b₄, b₅, b₆] ∧
    {b₁, b₃, b₅} ∈ family ∧ {b₁, b₃, b₆} ∈ family ∧ {b₁, b₄, b₅} ∈ family ∧
    {b₁, b₄, b₆} ∈ family ∧ {b₁, b₅, b₆} ∈ family ∧ {b₂, b₃, b₄} ∈ family ∧
    {b₂, b₃, b₅} ∈ family ∧ {b₂, b₃, b₆} ∈ family ∧ {b₂, b₄, b₅} ∈ family ∧
    {b₂, b₄, b₆} ∈ family

/-- The ten triples of the class 32736 are a configuration of Theorem A with the hubs
`b₁, b₂` and the cycle `b₃ - b₅ - b₄ - b₆`.  The diagonal triples are `b₁ b₅ b₆` and
`b₂ b₃ b₄`. -/
theorem IsClass32736Configuration.isTwoHubSum {family : Finset (Finset (Fin 6))}
    {b₁ b₂ b₃ b₄ b₅ b₆ : Fin 6} (h : IsClass32736Configuration family b₁ b₂ b₃ b₄ b₅ b₆) :
    IsTwoHubSumConfiguration family b₁ b₂ b₃ b₄ b₅ b₆ := by
  obtain ⟨hinj, m135, m136, m145, m146, m156, m234, m235, m236, m245, m246⟩ := h
  exact ⟨hinj, m135, m145, m146, m136, m235, m245, m246, m236, Or.inr m156, Or.inl m234⟩

/-- **NO CRUX HAS A CONFIGURATION OF THE CLASS 32736 IN ITS ARGMAX FAMILY (Corollary A1 of TP1, the
crux form).**  Six distinct labels do not have the ten triples
`135 136 145 146 156 234 235 236 245 246` in the argmax family of a crux.  The family can hold
more triples. -/
theorem SixThreeCrux.false_of_class32736_mem_chartArgmaxFamily (crux : SixThreeCrux)
    {b₁ b₂ b₃ b₄ b₅ b₆ : Fin 6}
    (hconfig : IsClass32736Configuration (chartArgmaxFamily (chartPointOfDesign crux.design))
      b₁ b₂ b₃ b₄ b₅ b₆) : False :=
  crux.false_of_twoHubSum_mem_chartArgmaxFamily hconfig.isTwoHubSum

/-- A configuration of the class with the mask 31203 in a family of triples of `Fin 6`, in the
labels of the list of the classes: six distinct labels `b₁, …, b₆` and the ten triples
`123 124 135 136 145 146 235 236 245 246` of the labels in the family. -/
def IsClass31203Configuration (family : Finset (Finset (Fin 6)))
    (b₁ b₂ b₃ b₄ b₅ b₆ : Fin 6) : Prop :=
  Function.Injective ![b₁, b₂, b₃, b₄, b₅, b₆] ∧
    {b₁, b₂, b₃} ∈ family ∧ {b₁, b₂, b₄} ∈ family ∧ {b₁, b₃, b₅} ∈ family ∧
    {b₁, b₃, b₆} ∈ family ∧ {b₁, b₄, b₅} ∈ family ∧ {b₁, b₄, b₆} ∈ family ∧
    {b₂, b₃, b₅} ∈ family ∧ {b₂, b₃, b₆} ∈ family ∧ {b₂, b₄, b₅} ∈ family ∧
    {b₂, b₄, b₆} ∈ family

open Pivot in
/-- The ten triples of the class 31203 are a configuration of Theorem A with the hubs
`b₃, b₄` and the cycle `b₁ - b₅ - b₂ - b₆`.  The diagonal triples are `b₁ b₂ b₃` and
`b₁ b₂ b₄`. -/
theorem IsClass31203Configuration.isTwoHubSum {family : Finset (Finset (Fin 6))}
    {b₁ b₂ b₃ b₄ b₅ b₆ : Fin 6} (h : IsClass31203Configuration family b₁ b₂ b₃ b₄ b₅ b₆) :
    IsTwoHubSumConfiguration family b₃ b₄ b₁ b₂ b₅ b₆ := by
  obtain ⟨hinj, m123, m124, m135, m136, m145, m146, m235, m236, m245, m246⟩ := h
  obtain ⟨d12, d13, d14, d15, d16, d23, d24, d25, d26, d34, d35, d36, d45, d46, d56⟩ :=
    distinct_of_injective hinj
  refine ⟨RungFourteen.injective_of_distinct6 d34 d13.symm d23.symm d35 d36 d14.symm d24.symm
    d45 d46 d12 d15 d16 d25 d26 d56, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, Or.inl ?_, Or.inl ?_⟩
  · rw [Finset.insert_comm]
    exact m135
  · rw [Finset.insert_comm]
    exact m235
  · rw [Finset.insert_comm]
    exact m236
  · rw [Finset.insert_comm]
    exact m136
  · rw [Finset.insert_comm]
    exact m145
  · rw [Finset.insert_comm]
    exact m245
  · rw [Finset.insert_comm]
    exact m246
  · rw [Finset.insert_comm]
    exact m146
  · rw [triple_rot]
    exact m123
  · rw [triple_rot]
    exact m124

/-- **NO CRUX HAS A CONFIGURATION OF THE CLASS 31203 IN ITS ARGMAX FAMILY (Corollary A2 of TP1, the
crux form).**  Six distinct labels do not have the ten triples
`123 124 135 136 145 146 235 236 245 246` in the argmax family of a crux.  The family can hold
more triples. -/
theorem SixThreeCrux.false_of_class31203_mem_chartArgmaxFamily (crux : SixThreeCrux)
    {b₁ b₂ b₃ b₄ b₅ b₆ : Fin 6}
    (hconfig : IsClass31203Configuration (chartArgmaxFamily (chartPointOfDesign crux.design))
      b₁ b₂ b₃ b₄ b₅ b₆) : False :=
  crux.false_of_twoHubSum_mem_chartArgmaxFamily hconfig.isTwoHubSum

end Gtz
