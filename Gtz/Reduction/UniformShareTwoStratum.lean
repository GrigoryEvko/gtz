import Gtz.Reduction.UniformShareOneCross
import Gtz.Reduction.CanonicalStress
import Gtz.Quantitative.PlueckerRealness

/-!
# The share-two pair law on its extremal stratum

`Gtz.UniformShareTwoPairLaw` carries all of U.  Its least excess
`g* = 0.0023053…` sits on one stratum.  After the two pair rotations the atom `b` has share zero
and the atom `e` has share one, so `a, c, d, f` span a plane and `e` is its normal.  This module
proves the law on that stratum with the margin `1/2160`, and the only hypothesis is
`D_{abd} ≥ 0`.  No order hypothesis and no two-low hypothesis on `{a, b, c}` enter.

## The proof

1. THE ROWS.  The chart is an idempotent.  Share zero kills row `b`, and share one kills the
   other entries of row `e`.
2. THE SIX COORDINATES.  `π_xy = P_xx P_yy - P_xy²` for `x, y ∈ {a, c, d, f}`.  The idempotent
   and the trace give the four marginals `s_x = Σ_y π_xy` and the total `Σ π = 1`.
3. THE DETERMINANTS.  `D_{abc} = -(1/6)(π_ac - (s_a + s_c)/6 + 1/36)`, the same form holds for
   `{a, b, d}`, and `D_{def}`, `D_{cef}` have the factor `5/6`.  The two pair blocks of the law
   are `(5/12) s_f - 5/27` and `25/108 - (5/12) s_a`.
4. THE PLÜCKER BOUND.  `π_exy = [e x y]² / 216`, and the three-term relation through `e` gives
   `2 min(π_af, π_cd) ≤ π_ac + π_ad + π_cf + π_df`.  The proof uses only the triangle
   inequality, so this bound also holds over `ℂ`.
5. THE CERTIFICATE.  When `π_af ≤ π_cd`,

     `(13/50)(L₁ - δ) + (13/50)(L₂ - δ) + (1/50)(M₁ - δ) + (23/50)(M₂ - δ)
        = D_{abd} + (99/2160)(π_ac + π_ad + π_cf + π_df - 2 π_af) + 1/2160`,

   with `δ = D_{abc}`, `L₁ = D_{def}`, `L₂ = D_{cef}` and `M₁`, `M₂` the two pair means.  The
   other case is the mirror `M₁ ↔ M₂`.

The tangent form of step 4 makes the same linear program exact: its value is `g*`.  Without
step 4 the program reaches `-0.000418`, so the Plücker relation is necessary.
-/

namespace Gtz

open Matrix

/-! ## 1. The certificate -/

/-- **THE STRATUM CERTIFICATE.**  Six numbers with total one, four shares that are their
marginals, and the four quantities of the pair law in the stratum form.  The weighted sum of the
four excesses is at least `D + 1/2160` when the Plücker bound holds at `π_af`. -/
theorem stratumPairCertificate {sa sc sd sf pac pad paf pcd pcf pdf δ D L1 L2 : ℝ}
    (hma : sa = pac + pad + paf) (hmc : sc = pac + pcd + pcf) (hmd : sd = pad + pcd + pdf)
    (hmf : sf = paf + pcf + pdf) (htotal : pac + pad + paf + pcd + pcf + pdf = 1)
    (hδ : δ = -(1 / 6) * (pac - (sa + sc) / 6 + 1 / 36))
    (hD : D = -(1 / 6) * (pad - (sa + sd) / 6 + 1 / 36))
    (hL1 : L1 = 5 / 6 * (pdf - (sd + sf) / 6 + 1 / 36))
    (hL2 : L2 = 5 / 6 * (pcf - (sc + sf) / 6 + 1 / 36))
    (hplu : 2 * paf ≤ pac + pad + pcf + pdf) :
    D + 1 / 2160 ≤ 13 / 50 * (L1 - δ) + 13 / 50 * (L2 - δ)
        + 1 / 100 * ((5 / 12 * sf - 5 / 27) - L1 - L2 - 2 * δ)
        + 23 / 100 * ((25 / 108 - 5 / 12 * sa) - L1 - L2 - 2 * δ) := by
  subst hδ hD hL1 hL2 hma hmc hmd hmf
  linarith

/-- **THE MIRROR CERTIFICATE.**  The same bound when the Plücker bound holds at `π_cd`. -/
theorem stratumPairCertificate_mirror {sa sc sd sf pac pad paf pcd pcf pdf δ D L1 L2 : ℝ}
    (hma : sa = pac + pad + paf) (hmc : sc = pac + pcd + pcf) (hmd : sd = pad + pcd + pdf)
    (hmf : sf = paf + pcf + pdf) (htotal : pac + pad + paf + pcd + pcf + pdf = 1)
    (hδ : δ = -(1 / 6) * (pac - (sa + sc) / 6 + 1 / 36))
    (hD : D = -(1 / 6) * (pad - (sa + sd) / 6 + 1 / 36))
    (hL1 : L1 = 5 / 6 * (pdf - (sd + sf) / 6 + 1 / 36))
    (hL2 : L2 = 5 / 6 * (pcf - (sc + sf) / 6 + 1 / 36))
    (hplu : 2 * pcd ≤ pac + pad + pcf + pdf) :
    D + 1 / 2160 ≤ 13 / 50 * (L1 - δ) + 13 / 50 * (L2 - δ)
        + 23 / 100 * ((5 / 12 * sf - 5 / 27) - L1 - L2 - 2 * δ)
        + 1 / 100 * ((25 / 108 - 5 / 12 * sa) - L1 - L2 - 2 * δ) := by
  subst hδ hD hL1 hL2 hma hmc hmd hmf
  linarith

/-- **THE STRATUM LAW IN COORDINATES.**  With `D ≥ 0` and the Plücker bound at the smaller of
`π_af` and `π_cd`, one of the four comparisons of the pair law holds. -/
theorem stratumPairLaw_of_coordinates {sa sc sd sf pac pad paf pcd pcf pdf δ D L1 L2 : ℝ}
    (hma : sa = pac + pad + paf) (hmc : sc = pac + pcd + pcf) (hmd : sd = pad + pcd + pdf)
    (hmf : sf = paf + pcf + pdf) (htotal : pac + pad + paf + pcd + pcf + pdf = 1)
    (hδ : δ = -(1 / 6) * (pac - (sa + sc) / 6 + 1 / 36))
    (hDdef : D = -(1 / 6) * (pad - (sa + sd) / 6 + 1 / 36))
    (hL1 : L1 = 5 / 6 * (pdf - (sd + sf) / 6 + 1 / 36))
    (hL2 : L2 = 5 / 6 * (pcf - (sc + sf) / 6 + 1 / 36))
    (hD : 0 ≤ D) (hplu : 2 * min paf pcd ≤ pac + pad + pcf + pdf) :
    δ < L1 ∨ δ < L2 ∨ 2 * δ + L1 + L2 < 5 / 12 * sf - 5 / 27
      ∨ 2 * δ + L1 + L2 < 25 / 108 - 5 / 12 * sa := by
  by_contra hcon
  simp only [not_or, not_lt] at hcon
  obtain ⟨h1, h2, h3, h4⟩ := hcon
  rcases le_total paf pcd with hle | hle
  · rw [min_eq_left hle] at hplu
    have := stratumPairCertificate hma hmc hmd hmf htotal hδ hDdef hL1 hL2 hplu
    linarith
  · rw [min_eq_right hle] at hplu
    have := stratumPairCertificate_mirror hma hmc hmd hmf htotal hδ hDdef hL1 hL2 hplu
    linarith

/-! ## 2. The Plücker bound -/

/-- **THE THREE-TERM RELATION BOUNDS THE SMALLER SQUARE.**  If `u₁u₂ - u₃u₄ + u₅u₆ = 0`, then
twice the smaller of `u₅²` and `u₆²` is at most `u₁² + u₂² + u₃² + u₄²`.  The proof is
`min² ≤ u₅²u₆² = (u₃u₄ - u₁u₂)²` and two AM-GM steps. -/
theorem two_mul_min_sq_le_of_threeTerm {u1 u2 u3 u4 u5 u6 : ℝ}
    (h : u1 * u2 - u3 * u4 + u5 * u6 = 0) :
    2 * min (u5 ^ 2) (u6 ^ 2) ≤ u1 ^ 2 + u2 ^ 2 + u3 ^ 2 + u4 ^ 2 := by
  have hup : u5 * u6 ≤ (u1 ^ 2 + u2 ^ 2 + u3 ^ 2 + u4 ^ 2) / 2 := by
    nlinarith [sq_nonneg (u3 - u4), sq_nonneg (u1 + u2)]
  have hlow : -((u1 ^ 2 + u2 ^ 2 + u3 ^ 2 + u4 ^ 2) / 2) ≤ u5 * u6 := by
    nlinarith [sq_nonneg (u3 + u4), sq_nonneg (u1 - u2)]
  have hsq : (u5 * u6) ^ 2 ≤ ((u1 ^ 2 + u2 ^ 2 + u3 ^ 2 + u4 ^ 2) / 2) ^ 2 := sq_le_sq' hlow hup
  have hm1 : min (u5 ^ 2) (u6 ^ 2) ≤ u5 ^ 2 := min_le_left _ _
  have hm2 : min (u5 ^ 2) (u6 ^ 2) ≤ u6 ^ 2 := min_le_right _ _
  have hm0 : 0 ≤ min (u5 ^ 2) (u6 ^ 2) := le_min (sq_nonneg _) (sq_nonneg _)
  have hmm : min (u5 ^ 2) (u6 ^ 2) * min (u5 ^ 2) (u6 ^ 2) ≤ u5 ^ 2 * u6 ^ 2 :=
    mul_le_mul hm1 hm2 hm0 (sq_nonneg _)
  have hS : 0 ≤ (u1 ^ 2 + u2 ^ 2 + u3 ^ 2 + u4 ^ 2) / 2 := by positivity
  have hprod : u5 ^ 2 * u6 ^ 2 = (u5 * u6) ^ 2 := by ring
  nlinarith

/-! ## 3. The design on the stratum -/

/-- If five squares have the sum zero, the first square is zero. -/
private theorem stratum_eq_zero_of_sq_sum {x y1 y2 y3 y4 : ℝ}
    (h : x ^ 2 + y1 ^ 2 + y2 ^ 2 + y3 ^ 2 + y4 ^ 2 = 0) : x = 0 := by
  have hx : x ^ 2 = 0 := by
    nlinarith [sq_nonneg x, sq_nonneg y1, sq_nonneg y2, sq_nonneg y3, sq_nonneg y4]
  exact (pow_eq_zero_iff two_ne_zero).mp hx

/-- Six distinct labels: a sum over `Fin 6` in the order of the labels. -/
private theorem stratum_sum_fin_six {a b c d e f : Fin 6} (hnodup : [a, b, c, d, e, f].Nodup)
    (g : Fin 6 → ℝ) : ∑ x, g x = g a + g b + g c + g d + g e + g f := by
  have huniv : [a, b, c, d, e, f].toFinset = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [List.toFinset_card_of_nodup hnodup]
    rfl
  rw [← huniv, List.sum_toFinset _ hnodup]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

/-- **THE STRATUM LAW.**  A uniform `(6,3)` design whose atom `b` has share zero and whose atom
`e` has share one satisfies every comparison set of the share-two pair law, as soon as
`D_{abd} ≥ 0`.  The four comparisons are those of `Gtz.UniformShareTwoPairLaw`. -/
theorem uniformShareTwoPairLaw_of_zeroShare_unitShare (D : WeightedDesign 6 3)
    (huniform : ∀ i, D.weight i = 1 / 6) {a b c d e f : Fin 6}
    (hnodup : [a, b, c, d, e, f].Nodup)
    (hb : projectionOfDesign D b b = 0) (he : projectionOfDesign D e e = 1)
    (hD : 0 ≤ uniformTripleDet D {a, b, d}) :
    uniformTripleDet D {a, b, c} < uniformTripleDet D {d, e, f}
      ∨ uniformTripleDet D {a, b, c} < uniformTripleDet D {c, e, f}
      ∨ 2 * uniformTripleDet D {a, b, c} + uniformTripleDet D {c, e, f}
          + uniformTripleDet D {d, e, f}
        < 2 / 3 * ((projectionOfDesign D e e - 1 / 6) * (projectionOfDesign D f f - 1 / 6)
            - projectionOfDesign D e f ^ 2)
          - 5 / 36 * (projectionOfDesign D e e + projectionOfDesign D f f - 1 / 3)
      ∨ 2 * uniformTripleDet D {a, b, c} + uniformTripleDet D {c, e, f}
          + uniformTripleDet D {d, e, f}
        < 2 / 3 * ((5 / 6 - projectionOfDesign D a a) * (5 / 6 - projectionOfDesign D b b)
            - projectionOfDesign D a b ^ 2)
          - 5 / 36 * (5 / 3 - projectionOfDesign D a a - projectionOfDesign D b b) := by
  have hnd := hnodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or,
    List.nodup_nil] at hnd
  obtain ⟨⟨hab, hac, had, hae, haf, -⟩, ⟨hbc, hbd, hbe, hbf, -⟩, ⟨hcd, hce, hcf, -⟩,
    ⟨hde, hdf, -⟩, ⟨hef, -⟩, -, -⟩ := hnd
  set P := projectionOfDesign D with hPdef
  -- the chart is symmetric and idempotent, of trace three
  have hsym : ∀ i j, P i j = P j i := fun i j => by
    have h := congrFun (congrFun (projectionOfDesign_transpose D) j) i
    rw [← hPdef, Matrix.transpose_apply] at h
    exact h
  have hidem : ∀ i, P i a ^ 2 + P i b ^ 2 + P i c ^ 2 + P i d ^ 2 + P i e ^ 2 + P i f ^ 2
      = P i i := fun i => by
    have h := congrFun (congrFun (projectionOfDesign_mul_self D) i) i
    rw [← hPdef, Matrix.mul_apply, stratum_sum_fin_six hnodup] at h
    rw [← h, ← hsym a i, ← hsym b i, ← hsym c i, ← hsym d i, ← hsym e i, ← hsym f i]
    ring
  have htr : P a a + P b b + P c c + P d d + P e e + P f f = 3 := by
    have h := trace_projectionOfDesign D
    rw [← hPdef] at h
    simp only [Matrix.trace, Matrix.diag_apply] at h
    rw [stratum_sum_fin_six hnodup] at h
    exact_mod_cast h
  -- step 1: the rows of `b` and `e`
  have hrowb := hidem b
  rw [hb] at hrowb
  norm_num at hrowb
  have hba : P b a = 0 := stratum_eq_zero_of_sq_sum (y1 := P b c) (y2 := P b d) (y3 := P b e)
    (y4 := P b f) (by linarith)
  have hbc' : P b c = 0 := stratum_eq_zero_of_sq_sum (y1 := P b a) (y2 := P b d) (y3 := P b e)
    (y4 := P b f) (by linarith)
  have hbd' : P b d = 0 := stratum_eq_zero_of_sq_sum (y1 := P b a) (y2 := P b c) (y3 := P b e)
    (y4 := P b f) (by linarith)
  have hbe' : P b e = 0 := stratum_eq_zero_of_sq_sum (y1 := P b a) (y2 := P b c) (y3 := P b d)
    (y4 := P b f) (by linarith)
  have hbf' : P b f = 0 := stratum_eq_zero_of_sq_sum (y1 := P b a) (y2 := P b c) (y3 := P b d)
    (y4 := P b e) (by linarith)
  have hrowe := hidem e
  rw [he] at hrowe
  norm_num at hrowe
  have hea : P e a = 0 := stratum_eq_zero_of_sq_sum (y1 := P e b) (y2 := P e c) (y3 := P e d)
    (y4 := P e f) (by linarith)
  have hec : P e c = 0 := stratum_eq_zero_of_sq_sum (y1 := P e a) (y2 := P e b) (y3 := P e d)
    (y4 := P e f) (by linarith)
  have hed : P e d = 0 := stratum_eq_zero_of_sq_sum (y1 := P e a) (y2 := P e b) (y3 := P e c)
    (y4 := P e f) (by linarith)
  have hef' : P e f = 0 := stratum_eq_zero_of_sq_sum (y1 := P e a) (y2 := P e b) (y3 := P e c)
    (y4 := P e d) (by linarith)
  -- step 2: the six coordinates and their marginals
  have htr' : P a a + P c c + P d d + P f f = 2 := by linarith
  have hia := hidem a
  have hic := hidem c
  have hid := hidem d
  have hif := hidem f
  rw [hsym a b, hba, hsym a e, hea] at hia
  rw [hsym c b, hbc', hsym c e, hec] at hic
  rw [hsym d b, hbd', hsym d e, hed] at hid
  rw [hsym f b, hbf', hsym f e, hef'] at hif
  have hma : P a a = (P a a * P c c - P a c ^ 2) + (P a a * P d d - P a d ^ 2)
      + (P a a * P f f - P a f ^ 2) := by
    linear_combination (-(P a a)) * htr' + hia
  have hmc : P c c = (P a a * P c c - P a c ^ 2) + (P c c * P d d - P c d ^ 2)
      + (P c c * P f f - P c f ^ 2) := by
    rw [hsym c a] at hic
    linear_combination (-(P c c)) * htr' + hic
  have hmd : P d d = (P a a * P d d - P a d ^ 2) + (P c c * P d d - P c d ^ 2)
      + (P d d * P f f - P d f ^ 2) := by
    rw [hsym d a, hsym d c] at hid
    linear_combination (-(P d d)) * htr' + hid
  have hmf : P f f = (P a a * P f f - P a f ^ 2) + (P c c * P f f - P c f ^ 2)
      + (P d d * P f f - P d f ^ 2) := by
    rw [hsym f a, hsym f c, hsym f d] at hif
    linear_combination (-(P f f)) * htr' + hif
  have htotal : (P a a * P c c - P a c ^ 2) + (P a a * P d d - P a d ^ 2)
      + (P a a * P f f - P a f ^ 2) + (P c c * P d d - P c d ^ 2)
      + (P c c * P f f - P c f ^ 2) + (P d d * P f f - P d f ^ 2) = 1 := by
    linarith
  -- step 3: the four determinants
  have hδ : uniformTripleDet D {a, b, c}
      = -(1 / 6) * ((P a a * P c c - P a c ^ 2) - (P a a + P c c) / 6 + 1 / 36) := by
    rw [uniformTripleDet_triple_eq_det_gapBlock_vecCons D hab hac hbc,
      det_gapBlock_vecCons_expand]
    simp only [uniformGap_diag, uniformGap_offDiag D hab, uniformGap_offDiag D hac,
      uniformGap_offDiag D hbc]
    rw [← hPdef, hsym a b, hba, hb, hbc']
    ring
  have hDd : uniformTripleDet D {a, b, d}
      = -(1 / 6) * ((P a a * P d d - P a d ^ 2) - (P a a + P d d) / 6 + 1 / 36) := by
    rw [uniformTripleDet_triple_eq_det_gapBlock_vecCons D hab had hbd,
      det_gapBlock_vecCons_expand]
    simp only [uniformGap_diag, uniformGap_offDiag D hab, uniformGap_offDiag D had,
      uniformGap_offDiag D hbd]
    rw [← hPdef, hsym a b, hba, hb, hbd']
    ring
  have hL1 : uniformTripleDet D {d, e, f}
      = 5 / 6 * ((P d d * P f f - P d f ^ 2) - (P d d + P f f) / 6 + 1 / 36) := by
    rw [uniformTripleDet_triple_eq_det_gapBlock_vecCons D hde hdf hef,
      det_gapBlock_vecCons_expand]
    simp only [uniformGap_diag, uniformGap_offDiag D hde, uniformGap_offDiag D hdf,
      uniformGap_offDiag D hef]
    rw [← hPdef, hsym d e, hed, he, hef']
    ring
  have hL2 : uniformTripleDet D {c, e, f}
      = 5 / 6 * ((P c c * P f f - P c f ^ 2) - (P c c + P f f) / 6 + 1 / 36) := by
    rw [uniformTripleDet_triple_eq_det_gapBlock_vecCons D hce hcf hef,
      det_gapBlock_vecCons_expand]
    simp only [uniformGap_diag, uniformGap_offDiag D hce, uniformGap_offDiag D hcf,
      uniformGap_offDiag D hef]
    rw [← hPdef, hsym c e, hec, he, hef']
    ring
  -- step 4: the Plücker bound through `e`
  have hsymm : Pᵀ = P := by rw [hPdef]; exact projectionOfDesign_transpose D
  have hcoord : ∀ x y : Fin 6, e ≠ x → e ≠ y → x ≠ y → P e x = 0 → P e y = 0 →
      tripleBracket (D.atom e) (D.atom x) (D.atom y) ^ 2 = 216 * (P x x * P y y - P x y ^ 2) := by
    intro x y hex hey hxy hx hy
    have h1 := shadowDeterminant_triple_eq_weight_mul_bracket_sq D hex hey hxy
    have h2 := shadowDeterminant_triple_eq_det_tripleBlock D hex hey hxy
    rw [← hPdef, det_tripleBlock P hsymm e x y, he, hx, hy] at h2
    rw [huniform e, huniform x, huniform y] at h1
    have h3 := h1.symm.trans h2
    linear_combination 216 * h3
  have hpac := hcoord a c (Ne.symm hae) (Ne.symm hce) hac hea hec
  have hpad := hcoord a d (Ne.symm hae) (Ne.symm hde) had hea hed
  have hpaf := hcoord a f (Ne.symm hae) hef haf hea hef'
  have hpcd := hcoord c d (Ne.symm hce) (Ne.symm hde) hcd hec hed
  have hpcf := hcoord c f (Ne.symm hce) hef hcf hec hef'
  have hpdf := hcoord d f (Ne.symm hde) hef hdf hed hef'
  have hrel := threeTermAtomBracketRelation D e a c d f
  simp only [atomBracket] at hrel
  have hmin := two_mul_min_sq_le_of_threeTerm hrel
  rw [hpac, hpdf, hpad, hpcf, hpaf, hpcd] at hmin
  have hplu : 2 * min (P a a * P f f - P a f ^ 2) (P c c * P d d - P c d ^ 2)
      ≤ (P a a * P c c - P a c ^ 2) + (P a a * P d d - P a d ^ 2)
        + (P c c * P f f - P c f ^ 2) + (P d d * P f f - P d f ^ 2) := by
    rcases le_total (P a a * P f f - P a f ^ 2) (P c c * P d d - P c d ^ 2) with hle | hle
    · rw [min_eq_left hle]
      rw [min_eq_left (by linarith)] at hmin
      linarith
    · rw [min_eq_right hle]
      rw [min_eq_right (by linarith)] at hmin
      linarith
  -- step 5: the certificate
  have hlaw := stratumPairLaw_of_coordinates hma hmc hmd hmf htotal hδ hDd hL1 hL2 hD hplu
  have hR3 : 2 / 3 * ((P e e - 1 / 6) * (P f f - 1 / 6) - P e f ^ 2)
      - 5 / 36 * (P e e + P f f - 1 / 3) = 5 / 12 * P f f - 5 / 27 := by
    rw [he, hef']
    ring
  have hR4 : 2 / 3 * ((5 / 6 - P a a) * (5 / 6 - P b b) - P a b ^ 2)
      - 5 / 36 * (5 / 3 - P a a - P b b) = 25 / 108 - 5 / 12 * P a a := by
    rw [hb, hsym a b, hba]
    ring
  rw [hR3, hR4]
  rcases hlaw with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl (by linarith)))
  · exact Or.inr (Or.inr (Or.inr (by linarith)))

/-! ## 4. The rank-two condition of `S_ef` in the normal frame

After the rotation of `{a, b}` the chart block `S_ab` is `diag(x₁, x₂, 0)`.  Put
`M = 1 - S_ab = diag(m₁, m₂, m₃)`.  The pair `{e, f}` then has `S_ef = M - c cᵀ - d dᵀ`.  The two
identities below are the joint rank-two condition `det S_ef = 0` in the two forms that the
linear relaxation of the full law uses. -/

/-- **THE DETERMINANT OF `S_ef` IN THE NORMAL FRAME.**  For a diagonal `M` and two vectors
`c, d`, `det(M - c cᵀ - d dᵀ) = det M - Σ_i (c_i² + d_i²) m_j m_k + Σ_i m_i (c × d)_i²`. -/
theorem det_diag_sub_two_rankOne (m1 m2 m3 c1 c2 c3 d1 d2 d3 : ℝ) :
    (Matrix.of ![![m1 - c1 * c1 - d1 * d1, -(c1 * c2) - d1 * d2, -(c1 * c3) - d1 * d3],
        ![-(c2 * c1) - d2 * d1, m2 - c2 * c2 - d2 * d2, -(c2 * c3) - d2 * d3],
        ![-(c3 * c1) - d3 * d1, -(c3 * c2) - d3 * d2, m3 - c3 * c3 - d3 * d3]]).det
      = m1 * m2 * m3
        - ((c1 ^ 2 + d1 ^ 2) * (m2 * m3) + (c2 ^ 2 + d2 ^ 2) * (m1 * m3)
            + (c3 ^ 2 + d3 ^ 2) * (m1 * m2))
        + (m1 * (c2 * d3 - c3 * d2) ^ 2 + m2 * (c3 * d1 - c1 * d3) ^ 2
            + m3 * (c1 * d2 - c2 * d1) ^ 2) := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.empty_val',
    Matrix.cons_val_fin_one, Matrix.head_fin_const]
  ring

/-- **THE CROSS BOUND.**  If `det S_ef = 0` and every `m_i ≤ 1`, then `|c × d|²` is at least the
affine form `Σ_i (c_i² + d_i²) m_j m_k - det M` in the squared coordinates.  This is the lower
bound of `e₂(S_ef)` that the relaxation uses: `det M (tr K - 1)` with `K = Wᵀ M⁻¹ W`. -/
theorem crossSq_ge_of_det_eq_zero {m1 m2 m3 c1 c2 c3 d1 d2 d3 : ℝ}
    (hm1 : m1 ≤ 1) (hm2 : m2 ≤ 1) (hm3 : m3 ≤ 1)
    (hdet : m1 * m2 * m3
        - ((c1 ^ 2 + d1 ^ 2) * (m2 * m3) + (c2 ^ 2 + d2 ^ 2) * (m1 * m3)
            + (c3 ^ 2 + d3 ^ 2) * (m1 * m2))
        + (m1 * (c2 * d3 - c3 * d2) ^ 2 + m2 * (c3 * d1 - c1 * d3) ^ 2
            + m3 * (c1 * d2 - c2 * d1) ^ 2) = 0) :
    (c1 ^ 2 + d1 ^ 2) * (m2 * m3) + (c2 ^ 2 + d2 ^ 2) * (m1 * m3) + (c3 ^ 2 + d3 ^ 2) * (m1 * m2)
        - m1 * m2 * m3
      ≤ (c2 * d3 - c3 * d2) ^ 2 + (c3 * d1 - c1 * d3) ^ 2 + (c1 * d2 - c2 * d1) ^ 2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hm1) (sq_nonneg (c2 * d3 - c3 * d2)),
    mul_nonneg (sub_nonneg.mpr hm2) (sq_nonneg (c3 * d1 - c1 * d3)),
    mul_nonneg (sub_nonneg.mpr hm3) (sq_nonneg (c1 * d2 - c2 * d1))]

/-- **THE PENCIL IDENTITY.**  `det M · det(M - c cᵀ - d dᵀ)` is
`(det M - Σ c_i² m_j m_k)(det M - Σ d_i² m_j m_k) - (Σ c_i d_i m_j m_k)²`.  At `det S_ef = 0` it
gives `(1 - K₁₁)(1 - K₂₂) = K₁₂²`, the source of the polygon inequality of the relaxation. -/
theorem det_mul_det_diag_sub_two_rankOne (m1 m2 m3 c1 c2 c3 d1 d2 d3 : ℝ) :
    (m1 * m2 * m3)
        * (m1 * m2 * m3
          - ((c1 ^ 2 + d1 ^ 2) * (m2 * m3) + (c2 ^ 2 + d2 ^ 2) * (m1 * m3)
              + (c3 ^ 2 + d3 ^ 2) * (m1 * m2))
          + (m1 * (c2 * d3 - c3 * d2) ^ 2 + m2 * (c3 * d1 - c1 * d3) ^ 2
              + m3 * (c1 * d2 - c2 * d1) ^ 2))
      = (m1 * m2 * m3 - (c1 ^ 2 * (m2 * m3) + c2 ^ 2 * (m1 * m3) + c3 ^ 2 * (m1 * m2)))
          * (m1 * m2 * m3 - (d1 ^ 2 * (m2 * m3) + d2 ^ 2 * (m1 * m3) + d3 ^ 2 * (m1 * m2)))
        - (c1 * d1 * (m2 * m3) + c2 * d2 * (m1 * m3) + c3 * d3 * (m1 * m2)) ^ 2 := by
  ring

end Gtz
