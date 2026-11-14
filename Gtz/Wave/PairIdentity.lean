/-
# The pair identity of six atoms (agent LA17)

## What this module does

Six vectors of `ℝ³` have a Parseval identity.  For each partition of the six labels into three
pairs `{k, l}`, `{m, n}`, `{c, d}` the Parseval identity at the two cross products `aₖ × aₗ` and
`aₘ × aₙ` has only the two terms of `c` and `d`.  This is the pair identity of agent VR4
(report `vr4_report.txt`, section 2.2), with the second read of agent VR5 (`vr5_report.txt`,
sections 1.1 and 3.1).  It is a general tool for the class theorems 12.G, 12.E and 12.F: the
ten pair identities of the class 12.G and the relations of Lemma G of the type C are instances.

## The contents

1. **The product of two triple products** (`Gtz.Pivot.triple_mul_triple`): the determinant of
   the `3 × 3` matrix of the dot products (`Gtz.Pivot.det3`).
2. **The mixed pair identity** (`Gtz.Pivot.mixed_pair_identity`): two families `a`, `b` of six
   vectors with `Σ wₑ aₑ bₑᵀ = 1`.
3. **The Euclidean form** (`Gtz.Pivot.pair_identity`): `b = a` and the Parseval weights.  In
   the letters of VR4 it is `D (s_c + s_d - 1) + μ_c q_c + μ_d q_d = 0`.
4. **The form of the readings** (`Gtz.Pivot.pair_identity_reading`): a form
   `F = Σ wₑ aₑ aₑᵀ` with the symmetric inverse `N`, `bₑ = N aₑ`.  In the letters of VR5 it is
   `(PN)`: `D (σ_c + σ_d) + θ_c μ_c + θ_d μ_d = 0`.
5. **One instance for the gap of three pivot atoms** (`Gtz.Pivot.gap_eq_of_parseval`,
   `Gtz.Pivot.pair_identity_partner`): the pair `{h₁, x₁}` and the partition `h₂ h₃ | x₂ x₃`.
6. **The twin lemma in the Euclidean form** (`Gtz.Pivot.weight_eq_zero_of_proportional_rows`):
   step 3 of Theorem G12 of CF16.

## Field status

The identities are blind to the field: each one is a polynomial identity.
-/
import Mathlib
import Gtz.Wave.LightNinePairLaw

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

namespace Pivot

open LightAtom LinkConfig TightFour SpectralChain Light9

/-- The determinant of the `3 × 3` matrix with the rows `(x₁₁, x₁₂, x₁₃)`, `(x₂₁, x₂₂, x₂₃)`
and `(x₃₁, x₃₂, x₃₃)`, in the expansion on the first row. -/
def det3 (x11 x12 x13 x21 x22 x23 x31 x32 x33 : ℝ) : ℝ :=
  x11 * (x22 * x33 - x23 * x32) - x12 * (x21 * x33 - x23 * x31)
    + x13 * (x21 * x32 - x22 * x31)

/-- **The Schur step at the last entry.**  The determinant is linear in the entry `x₃₃`: it is
`x₃₃` times the minor `D = x₁₁ x₂₂ - x₁₂ x₂₁` plus the determinant with the entry zero.  In the
pair identity the entry `x₃₃` is the only diagonal entry of the Gram matrix. -/
theorem det3_eq_add (x11 x12 x13 x21 x22 x23 x31 x32 x33 : ℝ) :
    det3 x11 x12 x13 x21 x22 x23 x31 x32 x33
      = x33 * (x11 * x22 - x12 * x21)
        + (x13 * (x21 * x32 - x22 * x31) - x23 * (x11 * x32 - x12 * x31)) := by
  unfold det3
  ring

/-- **THE PRODUCT OF TWO TRIPLE PRODUCTS.**  The product `det(p, q, c) det(m, n, c')` is the
determinant of the matrix of the dot products of `p, q, c` with `m, n, c'`. -/
theorem triple_mul_triple (p q c m n c' : Fin 3 → ℝ) :
    (c ⬝ᵥ (p ⨯₃ q)) * (c' ⬝ᵥ (m ⨯₃ n))
      = det3 (p ⬝ᵥ m) (p ⬝ᵥ n) (p ⬝ᵥ c') (q ⬝ᵥ m) (q ⬝ᵥ n) (q ⬝ᵥ c') (c ⬝ᵥ m) (c ⬝ᵥ n)
        (c ⬝ᵥ c') := by
  simp only [det3, cross_apply, dotProduct, Fin.sum_univ_three, cons_val_zero, cons_val_one,
    head_cons, cons_val_two, tail_cons]
  ring

/-- **THE MIXED PAIR IDENTITY.**  Two families `a` and `b` of six vectors and six weights have
`Σ wₑ (aₑ ⬝ p) (bₑ ⬝ q) = p ⬝ q` for all vectors `p, q` (that is `Σ wₑ aₑ bₑᵀ = 1`).  The labels
are `k, l, m, n, c, d`.  Then the two terms of `c` and `d` give the minor
`D = (aₖ ⬝ bₘ) (aₗ ⬝ bₙ) - (aₖ ⬝ bₙ) (aₗ ⬝ bₘ)`:
`w_c det(k, l, c | m, n, c) + w_d det(k, l, d | m, n, d) = D`.

The proof: `p = aₖ × aₗ` and `q = bₘ × bₙ`.  The terms of `k, l, m, n` are zero, `p ⬝ q = D` is
the Binet-Cauchy identity, and each of the two other terms is a product of two triple
products. -/
theorem mixed_pair_identity {ak al am an ac ad bk bl bm bn bc bd : Fin 3 → ℝ}
    {wk wl wm wn wc wd : ℝ}
    (hmix : ∀ p q : Fin 3 → ℝ, wk * ((ak ⬝ᵥ p) * (bk ⬝ᵥ q)) + wl * ((al ⬝ᵥ p) * (bl ⬝ᵥ q))
      + wm * ((am ⬝ᵥ p) * (bm ⬝ᵥ q)) + wn * ((an ⬝ᵥ p) * (bn ⬝ᵥ q))
      + wc * ((ac ⬝ᵥ p) * (bc ⬝ᵥ q)) + wd * ((ad ⬝ᵥ p) * (bd ⬝ᵥ q)) = p ⬝ᵥ q) :
    wc * det3 (ak ⬝ᵥ bm) (ak ⬝ᵥ bn) (ak ⬝ᵥ bc) (al ⬝ᵥ bm) (al ⬝ᵥ bn) (al ⬝ᵥ bc) (ac ⬝ᵥ bm)
          (ac ⬝ᵥ bn) (ac ⬝ᵥ bc)
        + wd * det3 (ak ⬝ᵥ bm) (ak ⬝ᵥ bn) (ak ⬝ᵥ bd) (al ⬝ᵥ bm) (al ⬝ᵥ bn) (al ⬝ᵥ bd)
          (ad ⬝ᵥ bm) (ad ⬝ᵥ bn) (ad ⬝ᵥ bd)
      = (ak ⬝ᵥ bm) * (al ⬝ᵥ bn) - (ak ⬝ᵥ bn) * (al ⬝ᵥ bm) := by
  have h := hmix (ak ⨯₃ al) (bm ⨯₃ bn)
  rw [dot_self_cross ak al, dot_cross_self ak al, dot_self_cross bm bn, dot_cross_self bm bn,
    cross_dot_cross, triple_mul_triple ak al ac bm bn bc, triple_mul_triple ak al ad bm bn bd]
    at h
  linear_combination h

/-- **THE PAIR IDENTITY, THE EUCLIDEAN FORM (VR4, section 2.2).**  Six atoms with the labels
`k, l, m, n, c, d` have a Parseval identity `Σ sₑ aₑ aₑᵀ = 1`.  Then
`s_c det(k, l, c | m, n, c) + s_d det(k, l, d | m, n, d) = D` with the Gram minor
`D = (aₖ ⬝ aₘ) (aₗ ⬝ aₙ) - (aₖ ⬝ aₙ) (aₗ ⬝ aₘ)`.

By `Gtz.Pivot.det3_eq_add` the determinant of `c` is `|a_c|² D + μ_c`, and `μ_c` holds no
diagonal entry of the Gram matrix.  For the vectors `b_c` of VR4 with `Σ q_c b_c b_cᵀ = 1`,
`|b_c|² = 1 + E_c` and `s_c = q_c E_c` this is `D (s_c + s_d - 1) + μ_c q_c + μ_d q_d = 0`.
Blind to the field. -/
theorem pair_identity {ak al am an ac ad : Fin 3 → ℝ} {sk sl sm sn sc sd : ℝ}
    (hpars : sk • atomMatrix ak + sl • atomMatrix al + sm • atomMatrix am + sn • atomMatrix an
      + sc • atomMatrix ac + sd • atomMatrix ad = 1) :
    sc * det3 (ak ⬝ᵥ am) (ak ⬝ᵥ an) (ak ⬝ᵥ ac) (al ⬝ᵥ am) (al ⬝ᵥ an) (al ⬝ᵥ ac) (ac ⬝ᵥ am)
          (ac ⬝ᵥ an) (ac ⬝ᵥ ac)
        + sd * det3 (ak ⬝ᵥ am) (ak ⬝ᵥ an) (ak ⬝ᵥ ad) (al ⬝ᵥ am) (al ⬝ᵥ an) (al ⬝ᵥ ad)
          (ad ⬝ᵥ am) (ad ⬝ᵥ an) (ad ⬝ᵥ ad)
      = (ak ⬝ᵥ am) * (al ⬝ᵥ an) - (ak ⬝ᵥ an) * (al ⬝ᵥ am) :=
  mixed_pair_identity fun p q => parseval_dot hpars p q

/-- **THE PAIR IDENTITY, THE FORM OF THE READINGS (VR5, section 3.1, the identity (PN)).**  A
form `F = Σ wₑ aₑ aₑᵀ` of six atoms with the labels `k, l, m, n, c, d` has the symmetric
right inverse `N`.  Then the readings `M_uv = a_uᵀ N a_v` have
`w_c det(k, l, c | m, n, c) + w_d det(k, l, d | m, n, d) = D`, `D = M_km M_ln - M_kn M_lm`, with
the determinants of the readings.

For the gap `F` of three pivot atoms and a Parseval identity `Σ sₑ aₑ aₑᵀ = 1` the weights are
`wₑ = 1 - sₑ` at a pivot atom and `wₑ = -sₑ` at a light atom.  By `Gtz.Pivot.det3_eq_add` the
determinant of `c` is `M_cc D + μ_c`.  In the scaled frame of the pivot form this is the
identity `(PN)`: `D (σ_c + σ_d) + θ_c μ_c + θ_d μ_d = 0`.  The twin identity is the case
`D = 0`.  Blind to the field. -/
theorem pair_identity_reading {F N : Matrix (Fin 3) (Fin 3) ℝ} (hFN : F * N = 1)
    (hsym : Nᵀ = N) {ak al am an ac ad : Fin 3 → ℝ} {wk wl wm wn wc wd : ℝ}
    (hF : F = wk • atomMatrix ak + wl • atomMatrix al + wm • atomMatrix am + wn • atomMatrix an
      + wc • atomMatrix ac + wd • atomMatrix ad) :
    wc * det3 (ak ⬝ᵥ (N *ᵥ am)) (ak ⬝ᵥ (N *ᵥ an)) (ak ⬝ᵥ (N *ᵥ ac)) (al ⬝ᵥ (N *ᵥ am))
          (al ⬝ᵥ (N *ᵥ an)) (al ⬝ᵥ (N *ᵥ ac)) (ac ⬝ᵥ (N *ᵥ am)) (ac ⬝ᵥ (N *ᵥ an))
          (ac ⬝ᵥ (N *ᵥ ac))
        + wd * det3 (ak ⬝ᵥ (N *ᵥ am)) (ak ⬝ᵥ (N *ᵥ an)) (ak ⬝ᵥ (N *ᵥ ad)) (al ⬝ᵥ (N *ᵥ am))
          (al ⬝ᵥ (N *ᵥ an)) (al ⬝ᵥ (N *ᵥ ad)) (ad ⬝ᵥ (N *ᵥ am)) (ad ⬝ᵥ (N *ᵥ an))
          (ad ⬝ᵥ (N *ᵥ ad))
      = (ak ⬝ᵥ (N *ᵥ am)) * (al ⬝ᵥ (N *ᵥ an)) - (ak ⬝ᵥ (N *ᵥ an)) * (al ⬝ᵥ (N *ᵥ am)) := by
  refine mixed_pair_identity (bk := N *ᵥ ak) (bl := N *ᵥ al) (wk := wk) (wl := wl) (wm := wm)
    (wn := wn) (an := an) (am := am) fun p q => ?_
  have key : ∀ e : Fin 3 → ℝ, (N *ᵥ e) ⬝ᵥ q = e ⬝ᵥ (N *ᵥ q) := fun e => by
    rw [dotProduct_comm, dot_mulVec_comm hsym]
  have h : p ⬝ᵥ (F *ᵥ (N *ᵥ q)) = p ⬝ᵥ q := by rw [mulVec_mulVec, hFN, one_mulVec]
  rw [hF] at h
  simp only [add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
    dot_atomMatrix_mulVec] at h
  rw [key, key, key, key, key, key]
  exact h

/-- **The gap of three pivot atoms as a form of the six atoms.**  The six atoms have a Parseval
identity.  Then the gap of the pivot atoms has the weights `1 - sᵢ` at the pivot atoms and
`-rⱼ` at the light atoms.  This is the hypothesis `hF` of `Gtz.Pivot.pair_identity_reading`
after a change of the sequence of the six terms. -/
theorem gap_eq_of_parseval {h1 h2 h3 x1 x2 x3 : Fin 3 → ℝ} {s1 s2 s3 r1 r2 r3 : ℝ}
    (hpars : s1 • atomMatrix h1 + s2 • atomMatrix h2 + s3 • atomMatrix h3 + r1 • atomMatrix x1
      + r2 • atomMatrix x2 + r3 • atomMatrix x3 = 1) :
    lightTripleGap h1 h2 h3 = (1 - s1) • atomMatrix h1 + (1 - s2) • atomMatrix h2
      + (1 - s3) • atomMatrix h3 + (-r1) • atomMatrix x1 + (-r2) • atomMatrix x2
      + (-r3) • atomMatrix x3 := by
  rw [lightTripleGap, ← hpars]
  module

/-- **THE PAIR IDENTITY OF A PARTNER PAIR (VR5, section 3.3, the relations (G-I) and (G-III)).**
The pair `{h₁, x₁}` and the partition `h₂ h₃ | x₂ x₃` of the four other atoms: an instance of
`Gtz.Pivot.pair_identity_reading` for the gap of the pivot atoms.  If the columns of `x₂, x₃`
are proportional in the rows two and three, the right side is zero: this is the twin
identity. -/
theorem pair_identity_partner {h1 h2 h3 x1 x2 x3 : Fin 3 → ℝ} {N : Matrix (Fin 3) (Fin 3) ℝ}
    {s1 s2 s3 r1 r2 r3 : ℝ} (hFN : lightTripleGap h1 h2 h3 * N = 1) (hsym : Nᵀ = N)
    (hpars : s1 • atomMatrix h1 + s2 • atomMatrix h2 + s3 • atomMatrix h3 + r1 • atomMatrix x1
      + r2 • atomMatrix x2 + r3 • atomMatrix x3 = 1) :
    (1 - s1) * det3 (h2 ⬝ᵥ (N *ᵥ x2)) (h2 ⬝ᵥ (N *ᵥ x3)) (h2 ⬝ᵥ (N *ᵥ h1)) (h3 ⬝ᵥ (N *ᵥ x2))
          (h3 ⬝ᵥ (N *ᵥ x3)) (h3 ⬝ᵥ (N *ᵥ h1)) (h1 ⬝ᵥ (N *ᵥ x2)) (h1 ⬝ᵥ (N *ᵥ x3))
          (h1 ⬝ᵥ (N *ᵥ h1))
        + (-r1) * det3 (h2 ⬝ᵥ (N *ᵥ x2)) (h2 ⬝ᵥ (N *ᵥ x3)) (h2 ⬝ᵥ (N *ᵥ x1))
          (h3 ⬝ᵥ (N *ᵥ x2)) (h3 ⬝ᵥ (N *ᵥ x3)) (h3 ⬝ᵥ (N *ᵥ x1)) (x1 ⬝ᵥ (N *ᵥ x2))
          (x1 ⬝ᵥ (N *ᵥ x3)) (x1 ⬝ᵥ (N *ᵥ x1))
      = (h2 ⬝ᵥ (N *ᵥ x2)) * (h3 ⬝ᵥ (N *ᵥ x3)) - (h2 ⬝ᵥ (N *ᵥ x3)) * (h3 ⬝ᵥ (N *ᵥ x2)) :=
  pair_identity_reading hFN hsym (wk := 1 - s2) (wl := 1 - s3) (wm := -r2) (wn := -r3)
    ((gap_eq_of_parseval hpars).trans (by abel))

/-- **THE TWIN LEMMA IN THE EUCLIDEAN FORM (CF10 1.4, and step 3 of Theorem G12 of CF16).**  Six
atoms have a Parseval identity.  The dot products of `a₂` with `a₃, a₄, a₆` are one multiple
`ρ` of the dot products of `a₁` (the vector `a₂ - ρ a₁` is orthogonal to the three atoms).
The triples `a₁ a₂ a₅` and `a₃ a₄ a₅` are bases.  Then the weight of `a₅` is zero.

The proof is the pair identity of the partition `12 | 34 | 56`: the minor `D` is zero, the
determinant of the label `6` has two proportional rows, and the determinant of the label `5`
is a product of two triple products.  In the class 12.G this closes the type `p = 0`: the
weight `s₅` is not zero.  Blind to the field. -/
theorem weight_eq_zero_of_proportional_rows {a1 a2 a3 a4 a5 a6 : Fin 3 → ℝ}
    {s1 s2 s3 s4 s5 s6 ρ : ℝ}
    (hpars : s1 • atomMatrix a1 + s2 • atomMatrix a2 + s3 • atomMatrix a3 + s4 • atomMatrix a4
      + s5 • atomMatrix a5 + s6 • atomMatrix a6 = 1)
    (h3 : a2 ⬝ᵥ a3 = ρ * (a1 ⬝ᵥ a3)) (h4 : a2 ⬝ᵥ a4 = ρ * (a1 ⬝ᵥ a4))
    (h6 : a2 ⬝ᵥ a6 = ρ * (a1 ⬝ᵥ a6)) (hb1 : a5 ⬝ᵥ (a1 ⨯₃ a2) ≠ 0)
    (hb2 : a5 ⬝ᵥ (a3 ⨯₃ a4) ≠ 0) : s5 = 0 := by
  have h := pair_identity hpars
  rw [← triple_mul_triple a1 a2 a5 a3 a4 a5, h3, h4, h6] at h
  have h0 : det3 (a1 ⬝ᵥ a3) (a1 ⬝ᵥ a4) (a1 ⬝ᵥ a6) (ρ * (a1 ⬝ᵥ a3)) (ρ * (a1 ⬝ᵥ a4))
      (ρ * (a1 ⬝ᵥ a6)) (a6 ⬝ᵥ a3) (a6 ⬝ᵥ a4) (a6 ⬝ᵥ a6) = 0 := by
    unfold det3
    ring
  rw [h0] at h
  have e : s5 * (a5 ⬝ᵥ (a1 ⨯₃ a2) * (a5 ⬝ᵥ (a3 ⨯₃ a4))) = 0 := by linear_combination h
  exact (mul_eq_zero.mp e).resolve_right (mul_ne_zero hb1 hb2)

end Pivot

end Gtz
