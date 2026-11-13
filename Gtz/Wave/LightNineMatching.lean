/-
# LIGHT9 with two tight matching triples: Theorem L9M2 and the rung thirteen (agent LA6)

## What this module does

The module gives a kernel proof of Theorem L9M2 of agent CF6 in the form that agent VF1
repaired, and of the rung thirteen of the crux ladder.

Six vectors of `ℝ³` are three heavy atoms `h₁, h₂, h₃` and three light atoms `x₁, x₂, x₃`.
The nine triples of two heavy atoms and one light atom are tight (LIGHT9), the gap of the
heavy atoms is not positive semidefinite, and the matching triples `h₂ x₁ x₃` and `h₃ x₁ x₂`
are tight.  The matching triple `h₁ x₂ x₃` is not above the level.  If the heavy atoms are a
basis, each Parseval solution with weights in `(0, 1)` has a weight sum above one.  A crux
has a weight sum `1 + 6 v < 1`, and no crux has this pattern in its argmax family.

## The contents

1. **The algebraic core** (`Gtz.Light9`).  The pivot coordinates `Aₖ, Bₖ`, the six completion
   equations (`Gtz.Light9.IsCompletion`), the chain quadratic
   (`Gtz.Light9.IsCompletion.quadratic`), the two weights of one place
   (`Gtz.Light9.pair_weight`) and the weight sum (`Gtz.Light9.one_lt_weight_sum`).  The chain
   quadratic of CF6 has the common factor `-32 L`, and the reduced quadratic
   `a₀ x² - 2 b₁ x + c₁` has the discriminant polynomial `DD = b₁² - a₀ c₁`.

2. **The certificate** (`Gtz.Light9.num_sq_lt_four_mul_disc`).  The inequality `F² < 4 DD` on
   the stratum `A₂ B₂ = 1`, `A₃ B₃ = 1`, `A₁ B₁ ≥ 1` of the canonical sheet.  Three polynomials
   with positive coefficients only (385, 488 and 500 monomials) are the proof.

3. **The geometry.**  The form `F` of the heavy atoms, its inverse `N`, the readings of `N`,
   the gauge (`Gtz.Light9.exists_gauge`), the determinant of a matching triple
   (`Gtz.Light9.det_matching`), the two completions (`Gtz.Light9.completions`) and the sign
   patterns.  The pattern of the heavy side comes from two determinant identities and
   `Gtz.TightFour.posDef_of_det_pos_of_add_atom`, with no inertia theorem.

4. **The vector forms.**  `Gtz.Light9.one_lt_weight_sum_of_basis` (explicit vectors) and
   `Gtz.one_lt_sum_of_light9_two_matching` (six labels).  The independence hypothesis on the
   heavy atoms is necessary (VF1, section 4.3).

5. **Lemma A.**  `Gtz.Light9.exists_common_quadric_of_coplanar` and
   `Gtz.not_linearIndependent_atomMatrix_of_light9_dependent`: if the heavy atoms are in one
   plane, the six atom matrices are linearly dependent.

6. **The crux form.**  `Gtz.IsLight9M2Configuration` and
   `Gtz.SixThreeCrux.false_of_light9M2_mem_chartArgmaxFamily`.

7. **The rung thirteen.**  `Gtz.exists_pattern_of_thirteen_le_card`,
   `Gtz.SixThreeCrux.card_chartArgmaxFamily_le_twelve` and
   `Gtz.isSixThreeActiveCountExcluded_of_thirteen_le`.

## Field status

The statements are real-only: the sign vectors of the cross readings, the reverse
Cauchy-Schwarz inequality of the readings and the sign patterns use the order of `ℝ`.

## Reused tree names

`Gtz.lightTripleGap`, `Gtz.IsTightGap`, `Gtz.atomMatrix`, `Gtz.cruxScaledAtom`,
`Gtz.LightAtom.quad_gap`, `Gtz.LightAtom.adjugate_minor`, `Gtz.LinkConfig.gram_of_isTightGap`,
`Gtz.LinkConfig.not_posSemidef_iff_det_neg_of_covered`, `Gtz.LinkConfig.exists_null_comb`,
`Gtz.LinkConfig.eq_zero_of_orthogonal_frame`, `Gtz.LinkConfig.eq_smul_of_comb_eq_zero`,
`Gtz.TightFour.posDef_of_det_pos_of_add_atom`, `Gtz.TightFour.isTightGap_of_eq`,
`Gtz.TightFour.of_mul_mul_transpose_apply`, `Gtz.SpectralChain.det_add_three_atoms`,
`Gtz.SpectralChain.det_pair_atoms`, `Gtz.SpectralChain.eq_smul_cross_of_orthogonal`,
`Gtz.SpectralChain.sq_le_mul_of_forall_nonneg`, `Gtz.SpectralChain.eq_zero_of_forall_nonneg`,
`Gtz.N1037.det_sub_atom_of_mul`, `Gtz.N1037.det_sub_add_atom`, `Gtz.N1037.det_sub_two_atoms`,
`Gtz.N1037.det_atom_sub_one`, `Gtz.det_fin_four`, `Gtz.dot_mulVec_comm`,
`Gtz.vecMulVec_mulVec_eq`, `Gtz.exists_stress_of_commonQuadric`,
`Gtz.hasNoCommonQuadric_of_stressFree`, `Gtz.SixThreeCrux.stress_eq_zero`,
`Gtz.SixThreeCrux.isTightGap_cruxScaledAtom`, `Gtz.SixThreeCrux.not_posDef_cruxScaledGap`,
`Gtz.SixThreeCrux.one_lt_cruxScaledAtom_dot`,
`Gtz.SixThreeCrux.sum_smul_atomMatrix_cruxScaledAtom`, `Gtz.SixThreeCrux.sum_weight_add_value`,
`Gtz.SixThreeCrux.not_posSemidef_shiftedBlockSum_sub_one_of_notMem`,
`Gtz.SixThreeCrux.false_of_isTightFourSet`,
`Gtz.SixThreeCrux.false_of_forall_pairStar_mem_chartArgmaxFamily`,
`Gtz.SixThreeCrux.false_of_n10254_mem_chartArgmaxFamily`, `Gtz.IsTightFourSet`,
`Gtz.IsN10254Configuration`, `Gtz.exists_tightFourSet_or_n10254_of_fourteen_le_card`,
`Gtz.RungFourteen.avoid_sum`, `Gtz.RungFourteen.avoid_ge_three`,
`Gtz.RungFourteen.exists_start`, `Gtz.RungFourteen.third_triple` and
`Gtz.RungFourteen.cover_of_not_tight` come from the tree.
-/
import Mathlib
import Gtz.Wave.ComplementPatterns
import Gtz.Quantitative.SixThreeStressExclusion
import Gtz.Quantitative.FourSetTripleProducts
import Gtz.Wave.InactiveBlockGap
import Gtz.Design.LineFreeConicBridge

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

namespace Light9

open LightAtom LinkConfig TightFour SpectralChain

/-! ## The polynomials of the completion chain -/

/-- The link sum `L` of the chain quadratic.  Each term is positive on the canonical sheet. -/
def linkSum (A1 A2 A3 B1 B2 B3 : ℝ) : ℝ :=
  A1*B1 + A1*B2 + A1 + A2*B2 + A2*B3 + A2 + A3*B1 + A3*B3 + A3 + B1 + B2 + B3 + 1

/-- The first coefficient `a₀ = (1 + B₂ + B₃) (2 A₁ B₁ + A₁ + B₁)` of the reduced quadratic. -/
def lead (A1 B1 B2 B3 : ℝ) : ℝ := (1 + B2 + B3) * (2*A1*B1 + A1 + B1)

/-- The middle coefficient `b₁` of the reduced quadratic `a₀ x² - 2 b₁ x + c₁` (33 monomials). -/
def mid (A1 A2 A3 B1 B2 B3 : ℝ) : ℝ :=
  2*A1*A2*B1*B3 + A1*A2*B1 + 2*A1*A2*B2*B3 + A1*A2*B2 + 2*A1*A2*B3 + A1*A2 + 2*A1*A3*B1*B2
    + A1*A3*B1 + 2*A1*A3*B2*B3 + 2*A1*A3*B2 + A1*A3*B3 + A1*A3 + A1*B1*B2 + A1*B1*B3 + 2*A1*B1
    + 2*A1*B2*B3 + A1*B2 + A1*B3 + A1 - 2*A2*A3*B1*B2 - 2*A2*A3*B1*B3 - 2*A2*A3*B1 - A2*A3*B2
    - A2*A3*B3 - A2*A3 - A2*B1*B2 + A2*B2*B3 - A3*B1*B3 + A3*B2*B3 + B1 + B2*B3

/-- The last coefficient `c₁` of the reduced quadratic `a₀ x² - 2 b₁ x + c₁` (48 monomials). -/
def tail (A1 A2 A3 B1 B2 B3 : ℝ) : ℝ :=
  2*A1*A2*B1 + 2*A1*A2*B2 + 2*A1*A2 + 2*A1*A3*B1 + 2*A1*A3*B3 + 2*A1*A3 + 2*A1*B1 + A1*B2
    + A1*B3 + A1 - 8*A2^2*A3*B1*B3 - 4*A2^2*A3*B1 - 8*A2^2*A3*B2*B3 - 4*A2^2*A3*B2
    - 8*A2^2*A3*B3 - 4*A2^2*A3 - 4*A2^2*B1*B3 - 4*A2^2*B2*B3 - 4*A2^2*B3 - 8*A2*A3^2*B1*B2
    - 4*A2*A3^2*B1 - 8*A2*A3^2*B2*B3 - 8*A2*A3^2*B2 - 4*A2*A3^2*B3 - 4*A2*A3^2 - 8*A2*A3*B1*B2
    - 8*A2*A3*B1*B3 - 8*A2*A3*B1 - 16*A2*A3*B2*B3 - 10*A2*A3*B2 - 10*A2*A3*B3 - 6*A2*A3
    - 2*A2*B1*B2 - 4*A2*B1*B3 - 6*A2*B2*B3 - 4*A2*B3 - 4*A3^2*B1*B2 - 4*A3^2*B2*B3 - 4*A3^2*B2
    - 4*A3*B1*B2 - 2*A3*B1*B3 - 6*A3*B2*B3 - 4*A3*B2 - B1*B2 - B1*B3 + B1 - 2*B2*B3

/-- The discriminant polynomial `DD = b₁² - a₀ c₁`.  It is the polynomial `DD6` of CF6. -/
def disc (A1 A2 A3 B1 B2 B3 : ℝ) : ℝ :=
  mid A1 A2 A3 B1 B2 B3 ^ 2 - lead A1 B1 B2 B3 * tail A1 A2 A3 B1 B2 B3

/-- The numerator `M₁` of the pair of the place one: the two weights of the place have the sum
`1 - M₁ / √DD`. -/
def pairNum (A1 A2 A3 B1 B2 B3 : ℝ) : ℝ :=
  ((1 + A2) * (1 + B3) + (1 + A3) * (1 + B2)) * (2*A1*B1 + A1 + B1)

/-- The numerator `F = M₁ + M₂ + M₃` of the weight sum: `W = 3 - F / √DD`. -/
def num (A1 A2 A3 B1 B2 B3 : ℝ) : ℝ :=
  pairNum A1 A2 A3 B1 B2 B3 + pairNum A2 A3 A1 B2 B3 B1 + pairNum A3 A1 A2 B3 B1 B2

/-- **The six completion equations.**  The symmetric matrices `X` and `Z` have the entries
`-1 - 2 Aₖ` and `-1 - 2 Bₖ` off the diagonal and the diagonals `x` and `z`.  The equations are
the three diagonal entries and the three cyclic entries `(1,2)`, `(2,3)`, `(3,1)` of
`X E Z = 2 D`, with `E = J - 1` and `D = J - 2`.  The diagonal equations are affine in
`(xᵢ, zᵢ)`, and each other equation is a Moebius relation of `xᵢ` and `zⱼ`.  The six
equations are in a cyclic form, and a cyclic shift of the indices gives the same list. -/
def IsCompletion (A1 A2 A3 B1 B2 B3 x1 x2 x3 z1 z2 z3 : ℝ) : Prop :=
  -2*(1+B2+B3)*x1 - 2*(1+A2+A3)*z1 + (4*A2*B3 + 4*A3*B2 + 2*A2 + 2*A3 + 2*B2 + 2*B3 + 4) = 0 ∧
  -2*(1+B3+B1)*x2 - 2*(1+A3+A1)*z2 + (4*A3*B1 + 4*A1*B3 + 2*A3 + 2*A1 + 2*B3 + 2*B1 + 4) = 0 ∧
  -2*(1+B1+B2)*x3 - 2*(1+A1+A2)*z3 + (4*A1*B2 + 4*A2*B1 + 2*A1 + 2*A2 + 2*B1 + 2*B2 + 4) = 0 ∧
  (x1 - 1 - 2*A2)*(z2 - 1 - 2*B1) = 4*(A2*B1 - A2*B3 - A3*B1 - A3*B3 - A3 - B3) ∧
  (x2 - 1 - 2*A3)*(z3 - 1 - 2*B2) = 4*(A3*B2 - A3*B1 - A1*B2 - A1*B1 - A1 - B1) ∧
  (x3 - 1 - 2*A1)*(z1 - 1 - 2*B3) = 4*(A1*B3 - A1*B2 - A2*B3 - A2*B2 - A2 - B2)

/-- The completion equations do not change under the cyclic shift of the three indices. -/
theorem IsCompletion.rotate {A1 A2 A3 B1 B2 B3 x1 x2 x3 z1 z2 z3 : ℝ}
    (h : IsCompletion A1 A2 A3 B1 B2 B3 x1 x2 x3 z1 z2 z3) :
    IsCompletion A2 A3 A1 B2 B3 B1 x2 x3 x1 z2 z3 z1 :=
  ⟨h.2.1, h.2.2.1, h.1, h.2.2.2.2.1, h.2.2.2.2.2, h.2.2.2.1⟩

/-- **The chain of three bilinear relations.**  The relations `u₁ (w₂ - e₂ u₂) = d₂ c₁₂`,
`u₂ (w₃ - e₃ u₃) = d₃ c₂₃` and `u₃ v₁ = d₁ c₃₁` give one relation between `u₁` and `v₁`.  The
proof uses multiplications only. -/
theorem chain_core (u1 u2 u3 v1 w2 w3 e2 e3 d1 d2 d3 c12 c23 c31 : ℝ)
    (h1 : u1 * (w2 - e2 * u2) = d2 * c12) (h2 : u2 * (w3 - e3 * u3) = d3 * c23)
    (h3 : u3 * v1 = d1 * c31) :
    (w3 * (w2 * u1 - d2 * c12) - e2 * d3 * c23 * u1) * v1
      - e3 * d1 * c31 * (w2 * u1 - d2 * c12) = 0 := by
  linear_combination (w3 * v1 - e3 * d1 * c31) * h1 + e2 * u1 * v1 * h2 + e2 * e3 * u1 * u2 * h3

set_option maxHeartbeats 1000000 in
/-- **THE CHAIN QUADRATIC (CF6, section 3.2).**  Each completion has
`L (a₀ x₁² - 2 b₁ x₁ + c₁) = 0`.  The diagonal equations change each Moebius relation into a
bilinear relation of two diagonal entries of `X`, and `Gtz.Light9.chain_core` removes `x₂`
and `x₃`.  The result is `-32 L` times the reduced quadratic. -/
theorem IsCompletion.quadratic {A1 A2 A3 B1 B2 B3 x1 x2 x3 z1 z2 z3 : ℝ}
    (h : IsCompletion A1 A2 A3 B1 B2 B3 x1 x2 x3 z1 z2 z3) :
    linkSum A1 A2 A3 B1 B2 B3 * (lead A1 B1 B2 B3 * x1 ^ 2 - 2 * mid A1 A2 A3 B1 B2 B3 * x1
      + tail A1 A2 A3 B1 B2 B3) = 0 := by
  obtain ⟨h11, h22, h33, h12, h23, h31⟩ := h
  have H1 : (x1 - 1 - 2*A2) * (-4*(A1*B1 - A1*B3 + A3*B1 + A3*B3 + A3 + B1)
      - 2*(1+B3+B1) * (x2 - 1 - 2*A3))
      = 2*(1+A3+A1) * (4*(A2*B1 - A2*B3 - A3*B1 - A3*B3 - A3 - B3)) := by
    linear_combination 2*(1+A3+A1) * h12 + (x1 - 1 - 2*A2) * h22
  have H2 : (x2 - 1 - 2*A3) * (-4*(A2*B2 - A2*B1 + A1*B2 + A1*B1 + A1 + B2)
      - 2*(1+B1+B2) * (x3 - 1 - 2*A1))
      = 2*(1+A1+A2) * (4*(A3*B2 - A3*B1 - A1*B2 - A1*B1 - A1 - B1)) := by
    linear_combination 2*(1+A1+A2) * h23 + (x2 - 1 - 2*A3) * h33
  have H3 : (x3 - 1 - 2*A1) * (2*(2*A3*B2 - 2*A3*B3 + B2 - B3 + 1) - 2*(1+B2+B3) * x1)
      = 2*(1+A2+A3) * (4*(A1*B3 - A1*B2 - A2*B3 - A2*B2 - A2 - B2)) := by
    linear_combination 2*(1+A2+A3) * h31 + (x3 - 1 - 2*A1) * h11
  have hT := chain_core _ _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H2 H3
  unfold linkSum lead mid tail
  linear_combination (-1/32 : ℝ) * hT

/-- The discriminant polynomial does not change under the cyclic shift of the three indices. -/
theorem disc_rotate (A1 A2 A3 B1 B2 B3 : ℝ) :
    disc A2 A3 A1 B2 B3 B1 = disc A1 A2 A3 B1 B2 B3 := by
  unfold disc lead mid tail
  ring


/-- The link sum is positive on the canonical sheet. -/
theorem linkSum_pos {A1 A2 A3 B1 B2 B3 : ℝ} (hA1 : 0 < A1) (hA2 : 0 < A2) (hA3 : 0 < A3)
    (hB1 : 0 < B1) (hB2 : 0 < B2) (hB3 : 0 < B3) : 0 < linkSum A1 A2 A3 B1 B2 B3 := by
  unfold linkSum
  positivity

/-- The first coefficient is positive on the canonical sheet. -/
theorem lead_pos {A1 B1 B2 B3 : ℝ} (hA1 : 0 < A1) (hB1 : 0 < B1) (hB2 : 0 < B2) (hB3 : 0 < B3) :
    0 < lead A1 B1 B2 B3 := by
  unfold lead
  positivity

/-- **THE TWO WEIGHTS OF ONE PLACE.**  Two completions `(x, z)` and `(x', z')` on the canonical
sheet have `x₁' < x₁`.  Then `x₁` and `x₁'` are the two roots of the reduced quadratic, the
number `σ = a₀ (x₁ - x₁') / 2` is positive with `σ² = DD`, and the two weights
`(-x₁' - 1) / (x₁ - x₁')` and `(-z₁ - 1) / (z₁' - z₁)` of the place one have the sum
`1 - M₁ / σ`.  The diagonal equation gives `(1 + A₂ + A₃) (z₁' - z₁) = (1 + B₂ + B₃) (x₁ - x₁')`. -/
theorem pair_weight {A1 A2 A3 B1 B2 B3 x1 x2 x3 z1 z2 z3 x1' x2' x3' z1' z2' z3' : ℝ}
    (hA1 : 0 < A1) (hA2 : 0 < A2) (hA3 : 0 < A3) (hB1 : 0 < B1) (hB2 : 0 < B2) (hB3 : 0 < B3)
    (h : IsCompletion A1 A2 A3 B1 B2 B3 x1 x2 x3 z1 z2 z3)
    (h' : IsCompletion A1 A2 A3 B1 B2 B3 x1' x2' x3' z1' z2' z3') (hδ : 0 < x1 - x1') :
    ∃ σ : ℝ, 0 < σ ∧ σ ^ 2 = disc A1 A2 A3 B1 B2 B3 ∧
      (-x1' - 1) / (x1 - x1') + (-z1 - 1) / (z1' - z1)
        = 1 - pairNum A1 A2 A3 B1 B2 B3 / σ := by
  have hL := linkSum_pos hA1 hA2 hA3 hB1 hB2 hB3
  have ha := lead_pos hA1 hB1 hB2 hB3
  have Q := (mul_eq_zero.mp h.quadratic).resolve_left hL.ne'
  have Q' := (mul_eq_zero.mp h'.quadratic).resolve_left hL.ne'
  have hsum : lead A1 B1 B2 B3 * (x1 + x1') = 2 * mid A1 A2 A3 B1 B2 B3 := by
    have e : (x1 - x1') * (lead A1 B1 B2 B3 * (x1 + x1') - 2 * mid A1 A2 A3 B1 B2 B3) = 0 := by
      linear_combination Q - Q'
    have e' := (mul_eq_zero.mp e).resolve_left hδ.ne'
    linarith
  have E := h.1
  have E' := h'.1
  have hφ : (1 + A2 + A3) * (z1' - z1) = (1 + B2 + B3) * (x1 - x1') := by
    linear_combination (1 / 2 : ℝ) * E - (1 / 2 : ℝ) * E'
  have hφpos : 0 < z1' - z1 := by
    have hprod : 0 < (1 + A2 + A3) * (z1' - z1) := by
      rw [hφ]
      positivity
    by_contra hc
    push Not at hc
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 1 + A2 + A3) (neg_nonneg.mpr hc)]
  have hσpos : 0 < lead A1 B1 B2 B3 * (x1 - x1') / 2 := by positivity
  refine ⟨lead A1 B1 B2 B3 * (x1 - x1') / 2, hσpos, ?_, ?_⟩
  · unfold disc
    linear_combination lead A1 B1 B2 B3 * Q
      + (lead A1 B1 B2 B3 * (x1' - x1) / 2
        - (lead A1 B1 B2 B3 * (x1 + x1') - 2 * mid A1 A2 A3 B1 B2 B3) / 4) * hsum
  · rw [div_add_div _ _ hδ.ne' hφpos.ne', eq_sub_iff_add_eq,
      div_add_div _ _ (mul_ne_zero hδ.ne' hφpos.ne') hσpos.ne',
      div_eq_one_iff_eq (mul_ne_zero (mul_ne_zero hδ.ne' hφpos.ne') hσpos.ne')]
    unfold pairNum lead
    linear_combination ((2 * A1 * B1 + A1 + B1) * (x1 - x1') * (z1' - z1) / 4) * E
      + ((2 * A1 * B1 + A1 + B1) * (x1 - x1') * (z1 + 1) / 2) * hφ

/-- **THE WEIGHT SUM FROM TWO COMPLETIONS (CF6, section 4.1).**  Two completions on the
canonical sheet have `xᵢ' < xᵢ` at the three places, and the certificate `F² < 4 DD` holds.
Then the six weights have a sum above one.  The three places have the same `σ`, because the
discriminant polynomial is cyclic, and the sum is `3 - F / σ`. -/
theorem one_lt_weight_sum {A1 A2 A3 B1 B2 B3 x1 x2 x3 z1 z2 z3 x1' x2' x3' z1' z2' z3' : ℝ}
    (hA1 : 0 < A1) (hA2 : 0 < A2) (hA3 : 0 < A3) (hB1 : 0 < B1) (hB2 : 0 < B2) (hB3 : 0 < B3)
    (hcert : num A1 A2 A3 B1 B2 B3 ^ 2 < 4 * disc A1 A2 A3 B1 B2 B3)
    (h : IsCompletion A1 A2 A3 B1 B2 B3 x1 x2 x3 z1 z2 z3)
    (h' : IsCompletion A1 A2 A3 B1 B2 B3 x1' x2' x3' z1' z2' z3')
    (hδ1 : 0 < x1 - x1') (hδ2 : 0 < x2 - x2') (hδ3 : 0 < x3 - x3') :
    1 < (-x1' - 1) / (x1 - x1') + (-z1 - 1) / (z1' - z1)
      + ((-x2' - 1) / (x2 - x2') + (-z2 - 1) / (z2' - z2))
      + ((-x3' - 1) / (x3 - x3') + (-z3 - 1) / (z3' - z3)) := by
  obtain ⟨σ1, hσ1, hsq1, e1⟩ := pair_weight hA1 hA2 hA3 hB1 hB2 hB3 h h' hδ1
  obtain ⟨σ2, hσ2, hsq2, e2⟩ := pair_weight hA2 hA3 hA1 hB2 hB3 hB1 h.rotate h'.rotate hδ2
  obtain ⟨σ3, hσ3, hsq3, e3⟩ :=
    pair_weight hA3 hA1 hA2 hB3 hB1 hB2 h.rotate.rotate h'.rotate.rotate hδ3
  rw [disc_rotate] at hsq2
  rw [disc_rotate, disc_rotate] at hsq3
  have h21 : σ2 = σ1 := by
    have e : (σ2 - σ1) * (σ2 + σ1) = 0 := by linear_combination hsq2 - hsq1
    have e' := (mul_eq_zero.mp e).resolve_right (by positivity)
    linarith
  have h31 : σ3 = σ1 := by
    have e : (σ3 - σ1) * (σ3 + σ1) = 0 := by linear_combination hsq3 - hsq1
    have e' := (mul_eq_zero.mp e).resolve_right (by positivity)
    linarith
  rw [h21] at e2
  rw [h31] at e3
  have hnum : num A1 A2 A3 B1 B2 B3 < 2 * σ1 := by
    by_contra hc
    push Not at hc
    have hsq := mul_self_le_mul_self (by positivity : (0 : ℝ) ≤ 2 * σ1) hc
    nlinarith
  have hdiv : num A1 A2 A3 B1 B2 B3 / σ1 < 2 := (div_lt_iff₀ hσ1).mpr hnum
  have hsplit : pairNum A1 A2 A3 B1 B2 B3 / σ1 + pairNum A2 A3 A1 B2 B3 B1 / σ1
      + pairNum A3 A1 A2 B3 B1 B2 / σ1 = num A1 A2 A3 B1 B2 B3 / σ1 := by
    unfold num
    ring
  rw [e1, e2, e3]
  linarith

/-- The reversed first coefficient. -/
def leadRev (r1 B1 B2 B3 : ℝ) : ℝ :=
  r1*B1*B2 + r1*B1*B3 + r1*B1 + 2*B1*B2 + 2*B1*B3 + 2*B1 + B2 + B3 + 1

/-- The reversed middle coefficient. -/
def midRev (r1 r2 r3 B1 B2 B3 : ℝ) : ℝ :=
  r1*r2*r3*B1 + r1*r2*r3*B2*B3 - r1*r2*B1*B3 + r1*r2*B2*B3 - r1*r3*B1*B2 + r1*r3*B2*B3
    - 2*r1*B1*B2 - 2*r1*B1*B3 - 2*r1*B1 - r1*B2 - r1*B3 - r1 + r2*r3*B1*B2 + r2*r3*B1*B3
    + 2*r2*r3*B1 + 2*r2*r3*B2*B3 + r2*r3*B2 + r2*r3*B3 + r2*r3 + 2*r2*B1*B2 + r2*B1
    + 2*r2*B2*B3 + 2*r2*B2 + r2*B3 + r2 + 2*r3*B1*B3 + r3*B1 + 2*r3*B2*B3 + r3*B2 + 2*r3*B3 + r3

/-- The reversed last coefficient. -/
def tailRev (r1 r2 r3 B1 B2 B3 : ℝ) : ℝ :=
  -r1*r2^2*r3^2*B1*B2 - r1*r2^2*r3^2*B1*B3 + r1*r2^2*r3^2*B1 - 2*r1*r2^2*r3^2*B2*B3
    - 4*r1*r2^2*r3*B1*B2 - 2*r1*r2^2*r3*B1*B3 - 6*r1*r2^2*r3*B2*B3 - 4*r1*r2^2*r3*B2
    - 4*r1*r2^2*B1*B2 - 4*r1*r2^2*B2*B3 - 4*r1*r2^2*B2 - 2*r1*r2*r3^2*B1*B2
    - 4*r1*r2*r3^2*B1*B3 - 6*r1*r2*r3^2*B2*B3 - 4*r1*r2*r3^2*B3 - 8*r1*r2*r3*B1*B2
    - 8*r1*r2*r3*B1*B3 - 8*r1*r2*r3*B1 - 16*r1*r2*r3*B2*B3 - 10*r1*r2*r3*B2 - 10*r1*r2*r3*B3
    - 6*r1*r2*r3 - 8*r1*r2*B1*B2 - 4*r1*r2*B1 - 8*r1*r2*B2*B3 - 8*r1*r2*B2 - 4*r1*r2*B3
    - 4*r1*r2 - 4*r1*r3^2*B1*B3 - 4*r1*r3^2*B2*B3 - 4*r1*r3^2*B3 - 8*r1*r3*B1*B3 - 4*r1*r3*B1
    - 8*r1*r3*B2*B3 - 4*r1*r3*B2 - 8*r1*r3*B3 - 4*r1*r3 + 2*r2^2*r3^2*B1 + r2^2*r3^2*B2
    + r2^2*r3^2*B3 + r2^2*r3^2 + 2*r2^2*r3*B1 + 2*r2^2*r3*B3 + 2*r2^2*r3 + 2*r2*r3^2*B1
    + 2*r2*r3^2*B2 + 2*r2*r3^2

/-- The reversed numerator. -/
def numRev (r1 r2 r3 B1 B2 B3 : ℝ) : ℝ :=
  2*r1*r2*r3*B1*B2 + 2*r1*r2*r3*B1*B3 + 2*r1*r2*r3*B1 + 2*r1*r2*r3*B2*B3 + 2*r1*r2*r3*B2
    + 2*r1*r2*r3*B3 + 2*r1*r2*B1*B2 + 2*r1*r2*B1*B3 + 2*r1*r2*B1 + 2*r1*r2*B2*B3 + 2*r1*r2*B2
    + 4*r1*r2*B3 + 2*r1*r2 + 2*r1*r3*B1*B2 + 2*r1*r3*B1*B3 + 2*r1*r3*B1 + 2*r1*r3*B2*B3
    + 4*r1*r3*B2 + 2*r1*r3*B3 + 2*r1*r3 + 2*r1*B1*B2 + 2*r1*B1*B3 + 2*r1*B1 + 2*r1*B2 + 2*r1*B3
    + 2*r1 + 2*r2*r3*B1*B2 + 2*r2*r3*B1*B3 + 4*r2*r3*B1 + 2*r2*r3*B2*B3 + 2*r2*r3*B2
    + 2*r2*r3*B3 + 2*r2*r3 + 2*r2*B1*B2 + 2*r2*B1 + 2*r2*B2*B3 + 2*r2*B2 + 2*r2*B3 + 2*r2
    + 2*r3*B1*B3 + 2*r3*B1 + 2*r3*B2*B3 + 2*r3*B2 + 2*r3*B3 + 2*r3

/-- The reversed gap polynomial on the stratum with two tight matching triples. -/
def gapRev (r1 r2 r3 t : ℝ) : ℝ :=
  4 * (midRev r1 r2 r3 (r1 * (1 + t)) r2 r3 ^ 2
      - leadRev r1 (r1 * (1 + t)) r2 r3 * tailRev r1 r2 r3 (r1 * (1 + t)) r2 r3)
    - numRev r1 r2 r3 (r1 * (1 + t)) r2 r3 ^ 2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- The certificate of the first position: `r₁ ≤ r₂ ≤ r₃`.  The polynomial has positive coefficients only. -/
theorem gapRev_pos_low {a x y t : ℝ} (ha : 0 < a) (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t) :
    0 < gapRev a (a + x) (a + x + y) t := by
  have key : gapRev a (a + x) (a + x + y) t =
      t^2 * (a^9 * (16) + a^8 * (80*x + 40*y + 92) + a^7 * (160*x^2 + 160*x*y + 384*x + 48*y^2
        + 192*y + 208) + a^6 * (160*x^3 + 240*x^2*y + 616*x^2 + 144*x*y^2 + 616*x*y + 688*x
        + 32*y^3 + 212*y^2 + 344*y + 232) + a^5 * (80*x^4 + 160*x^3*y + 464*x^3 + 144*x^2*y^2
        + 696*x^2*y + 816*x^2 + 64*x*y^3 + 488*x*y^2 + 816*x*y + 560*x + 8*y^4 + 128*y^3 + 336*y^2
        + 280*y + 128) + a^4 * (16*x^5 + 40*x^4*y + 156*x^4 + 48*x^3*y^2 + 312*x^3*y + 400*x^3
        + 32*x^2*y^3 + 340*x^2*y^2 + 600*x^2*y + 424*x^2 + 8*x*y^4 + 184*x*y^3 + 552*x*y^2
        + 424*x*y + 192*x + 28*y^4 + 176*y^3 + 216*y^2 + 96*y + 28) + a^3 * (16*x^5 + 40*x^4*y
        + 64*x^4 + 64*x^3*y^2 + 128*x^3*y + 96*x^3 + 56*x^2*y^3 + 232*x^2*y^2 + 144*x^2*y + 64*x^2
        + 16*x*y^4 + 168*x*y^3 + 224*x*y^2 + 64*x*y + 16*x + 32*y^4 + 88*y^3 + 40*y^2 + 8*y) + a^2
        * (16*x^3*y^2 + 24*x^2*y^3 + 48*x^2*y^2 + 8*x*y^4 + 48*x*y^3 + 16*x*y^2 + 12*y^4 + 8*y^3))
        + t * (a^9 * (40) + a^8 * (224*x + 112*y + 240) + a^7 * (536*x^2 + 536*x*y + 1152*x
        + 144*y^2 + 576*y + 584) + a^6 * (720*x^3 + 1080*x^2*y + 2328*x^2 + 552*x*y^2 + 2328*x*y
        + 2320*x + 96*y^3 + 688*y^2 + 1160*y + 736) + a^5 * (600*x^4 + 1200*x^3*y + 2608*x^3
        + 864*x^2*y^2 + 3912*x^2*y + 3792*x^2 + 264*x*y^3 + 2152*x*y^2 + 3792*x*y + 2304*x
        + 24*y^4 + 424*y^3 + 1264*y^2 + 1152*y + 504) + a^4 * (320*x^5 + 800*x^4*y + 1792*x^4
        + 720*x^3*y^2 + 3584*x^3*y + 3360*x^3 + 280*x^2*y^3 + 2696*x^2*y^2 + 5040*x^2*y + 2864*x^2
        + 40*x*y^4 + 904*x*y^3 + 3104*x*y^2 + 2864*x*y + 1152*x + 96*y^4 + 712*y^3 + 1104*y^2
        + 576*y + 176) + a^3 * (104*x^6 + 312*x^5*y + 768*x^5 + 336*x^4*y^2 + 1920*x^4*y
        + 1768*x^4 + 152*x^3*y^3 + 1760*x^3*y^2 + 3536*x^3*y + 1856*x^3 + 24*x^2*y^4 + 720*x^2*y^3
        + 2904*x^2*y^2 + 2784*x^2*y + 984*x^2 + 112*x*y^4 + 1136*x*y^3 + 2032*x*y^2 + 984*x*y
        + 256*x + 144*y^4 + 552*y^3 + 448*y^2 + 128*y + 24) + a^2 * (16*x^7 + 56*x^6*y + 184*x^6
        + 72*x^5*y^2 + 552*x^5*y + 528*x^5 + 40*x^4*y^3 + 600*x^4*y^2 + 1320*x^4*y + 656*x^4
        + 8*x^3*y^4 + 280*x^3*y^3 + 1280*x^3*y^2 + 1312*x^3*y + 400*x^3 + 48*x^2*y^4 + 600*x^2*y^3
        + 1280*x^2*y^2 + 600*x^2*y + 120*x^2 + 112*x*y^4 + 624*x*y^3 + 568*x*y^2 + 120*x*y + 16*x
        + 96*y^4 + 184*y^3 + 64*y^2 + 8*y) + a * (16*x^7 + 56*x^6*y + 64*x^6 + 72*x^5*y^2
        + 192*x^5*y + 96*x^5 + 40*x^4*y^3 + 216*x^4*y^2 + 240*x^4*y + 64*x^4 + 8*x^3*y^4
        + 112*x^3*y^3 + 272*x^3*y^2 + 128*x^3*y + 16*x^3 + 24*x^2*y^4 + 168*x^2*y^3 + 184*x^2*y^2
        + 24*x^2*y + 40*x*y^4 + 120*x*y^3 + 40*x*y^2 + 24*y^4 + 16*y^3)) + (a^9 * (16) + a^8 *
        (96*x + 48*y + 96) + a^7 * (264*x^2 + 264*x*y + 512*x + 72*y^2 + 256*y + 240) + a^6 *
        (448*x^3 + 672*x^2*y + 1280*x^2 + 336*x*y^2 + 1280*x*y + 1120*x + 56*y^3 + 384*y^2 + 560*y
        + 320) + a^5 * (520*x^4 + 1040*x^3*y + 2016*x^3 + 720*x^2*y^2 + 3024*x^2*y + 2520*x^2
        + 200*x*y^3 + 1584*x*y^2 + 2520*x*y + 1280*x + 16*y^4 + 288*y^3 + 840*y^2 + 640*y + 240)
        + a^4 * (416*x^5 + 1040*x^4*y + 2156*x^4 + 912*x^3*y^2 + 4312*x^3*y + 3600*x^3
        + 328*x^2*y^3 + 3028*x^2*y^2 + 5400*x^2*y + 2560*x^2 + 40*x*y^4 + 872*x*y^3 + 3000*x*y^2
        + 2560*x*y + 800*x + 76*y^4 + 600*y^3 + 960*y^2 + 400*y + 96) + a^3 * (216*x^6 + 648*x^5*y
        + 1520*x^5 + 696*x^4*y^2 + 3800*x^4*y + 3344*x^4 + 312*x^3*y^3 + 3344*x^3*y^2 + 6688*x^3*y
        + 3200*x^3 + 48*x^2*y^4 + 1216*x^2*y^3 + 4832*x^2*y^2 + 4800*x^2*y + 1400*x^2 + 152*x*y^4
        + 1488*x*y^3 + 2880*x*y^2 + 1400*x*y + 256*x + 144*y^4 + 640*y^3 + 600*y^2 + 128*y + 16)
        + a^2 * (64*x^7 + 224*x^6*y + 648*x^6 + 288*x^5*y^2 + 1944*x^5*y + 1872*x^5 + 160*x^4*y^3
        + 2092*x^4*y^2 + 4680*x^4*y + 2376*x^4 + 32*x^3*y^4 + 944*x^3*y^3 + 4176*x^3*y^2
        + 4752*x^3*y + 1440*x^3 + 148*x^2*y^4 + 1584*x^2*y^3 + 3608*x^2*y^2 + 2160*x^2*y + 384*x^2
        + 216*x*y^4 + 1232*x*y^3 + 1440*x*y^2 + 384*x*y + 32*x + 136*y^4 + 360*y^3 + 192*y^2
        + 16*y) + a * (8*x^8 + 32*x^7*y + 144*x^7 + 48*x^6*y^2 + 504*x^6*y + 552*x^6 + 32*x^5*y^3
        + 648*x^5*y^2 + 1656*x^5*y + 912*x^5 + 8*x^4*y^4 + 360*x^4*y^3 + 1792*x^4*y^2 + 2280*x^4*y
        + 744*x^4 + 72*x^3*y^4 + 824*x^3*y^3 + 2096*x^3*y^2 + 1488*x^3*y + 288*x^3 + 136*x^2*y^4
        + 864*x^2*y^3 + 1232*x^2*y^2 + 432*x^2*y + 40*x^2 + 136*x*y^4 + 488*x*y^3 + 336*x*y^2
        + 40*x*y + 64*y^4 + 96*y^3 + 24*y^2) + (12*x^8 + 48*x^7*y + 64*x^7 + 72*x^6*y^2
        + 224*x^6*y + 136*x^6 + 48*x^5*y^3 + 288*x^5*y^2 + 408*x^5*y + 144*x^5 + 12*x^4*y^4
        + 160*x^4*y^3 + 448*x^4*y^2 + 360*x^4*y + 76*x^4 + 32*x^3*y^4 + 216*x^3*y^3 + 352*x^3*y^2
        + 152*x^3*y + 16*x^3 + 40*x^2*y^4 + 168*x^2*y^3 + 148*x^2*y^2 + 24*x^2*y + 32*x*y^4
        + 72*x*y^3 + 24*x*y^2 + 12*y^4 + 8*y^3)) := by
    unfold gapRev midRev leadRev tailRev numRev
    ring
  rw [key]
  positivity

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- The certificate of the second position: `r₂ ≤ r₁ ≤ r₃`.  The polynomial has positive coefficients only. -/
theorem gapRev_pos_mid {a x y t : ℝ} (ha : 0 < a) (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t) :
    0 < gapRev (a + x) a (a + x + y) t := by
  have key : gapRev (a + x) a (a + x + y) t =
      t^2 * (a^9 * (16) + a^8 * (104*x + 40*y + 92) + a^7 * (304*x^2 + 256*x*y + 544*x + 48*y^2
        + 192*y + 208) + a^6 * (528*x^3 + 720*x^2*y + 1444*x^2 + 288*x*y^2 + 1152*x*y + 1112*x
        + 32*y^3 + 212*y^2 + 344*y + 232) + a^5 * (600*x^4 + 1152*x^3*y + 2264*x^3 + 720*x^2*y^2
        + 2984*x^2*y + 2640*x^2 + 160*x*y^3 + 1168*x*y^2 + 1920*x*y + 1112*x + 8*y^4 + 128*y^3
        + 336*y^2 + 280*y + 128) + a^4 * (456*x^5 + 1128*x^4*y + 2288*x^4 + 960*x^3*y^2
        + 4288*x^3*y + 3624*x^3 + 320*x^2*y^3 + 2616*x^2*y^2 + 4464*x^2*y + 2296*x^2 + 32*x*y^4
        + 568*x*y^3 + 1656*x*y^2 + 1408*x*y + 544*x + 28*y^4 + 176*y^3 + 216*y^2 + 96*y + 28)
        + a^3 * (224*x^6 + 672*x^5*y + 1504*x^5 + 720*x^4*y^2 + 3648*x^4*y + 3088*x^4
        + 320*x^3*y^3 + 3032*x^3*y^2 + 5496*x^3*y + 2616*x^3 + 48*x^2*y^4 + 984*x^2*y^3
        + 3184*x^2*y^2 + 2792*x^2*y + 936*x^2 + 96*x*y^4 + 664*x*y^3 + 904*x*y^2 + 400*x*y + 104*x
        + 32*y^4 + 88*y^3 + 40*y^2 + 8*y) + a^2 * (64*x^7 + 224*x^6*y + 612*x^6 + 288*x^5*y^2
        + 1808*x^5*y + 1608*x^5 + 160*x^4*y^3 + 1900*x^4*y^2 + 3752*x^4*y + 1724*x^4 + 32*x^3*y^4
        + 824*x^3*y^3 + 2984*x^3*y^2 + 2728*x^3*y + 816*x^3 + 120*x^2*y^4 + 928*x^2*y^3
        + 1392*x^2*y^2 + 616*x^2*y + 144*x^2 + 88*x*y^4 + 264*x*y^3 + 128*x*y^2 + 24*x*y + 12*y^4
        + 8*y^3) + a * (8*x^8 + 32*x^7*y + 136*x^7 + 48*x^6*y^2 + 472*x^6*y + 464*x^6 + 32*x^5*y^3
        + 600*x^5*y^2 + 1336*x^5*y + 616*x^5 + 8*x^4*y^4 + 328*x^4*y^3 + 1360*x^4*y^2 + 1312*x^4*y
        + 360*x^4 + 64*x^3*y^4 + 568*x^3*y^3 + 936*x^3*y^2 + 416*x^3*y + 88*x^3 + 80*x^2*y^4
        + 264*x^2*y^3 + 136*x^2*y^2 + 24*x^2*y + 24*x*y^4 + 16*x*y^3) + (12*x^8 + 48*x^7*y
        + 56*x^7 + 72*x^6*y^2 + 192*x^6*y + 92*x^6 + 48*x^5*y^3 + 240*x^5*y^2 + 248*x^5*y + 64*x^5
        + 12*x^4*y^4 + 128*x^4*y^3 + 232*x^4*y^2 + 104*x^4*y + 20*x^4 + 24*x^3*y^4 + 88*x^3*y^3
        + 48*x^3*y^2 + 8*x^3*y + 12*x^2*y^4 + 8*x^2*y^3)) + t * (a^9 * (40) + a^8 * (248*x + 112*y
        + 240) + a^7 * (688*x^2 + 648*x*y + 1344*x + 144*y^2 + 576*y + 584) + a^6 * (1136*x^3
        + 1664*x^2*y + 3376*x^2 + 744*x*y^2 + 3080*x*y + 2928*x + 96*y^3 + 688*y^2 + 1160*y + 736)
        + a^5 * (1240*x^4 + 2480*x^3*y + 5048*x^3 + 1656*x^2*y^2 + 7264*x^2*y + 6568*x^2
        + 408*x*y^3 + 3248*x*y^2 + 5696*x*y + 3264*x + 24*y^4 + 424*y^3 + 1264*y^2 + 1152*y + 504)
        + a^4 * (920*x^5 + 2320*x^4*y + 4936*x^4 + 2040*x^3*y^2 + 9760*x^3*y + 8648*x^3
        + 720*x^2*y^3 + 6480*x^2*y^2 + 12048*x^2*y + 6384*x^2 + 80*x*y^4 + 1600*x*y^3 + 5352*x*y^2
        + 5104*x*y + 1944*x + 96*y^4 + 712*y^3 + 1104*y^2 + 576*y + 176) + a^3 * (448*x^6
        + 1352*x^5*y + 3184*x^5 + 1464*x^4*y^2 + 7952*x^4*y + 7176*x^4 + 664*x^3*y^3
        + 6928*x^3*y^2 + 13872*x^3*y + 7064*x^3 + 104*x^2*y^4 + 2432*x^2*y^3 + 9128*x^2*y^2
        + 9272*x^2*y + 3184*x^2 + 272*x*y^4 + 2288*x*y^3 + 4040*x*y^2 + 2216*x*y + 576*x + 144*y^4
        + 552*y^3 + 448*y^2 + 128*y + 24) + a^2 * (128*x^7 + 448*x^6*y + 1280*x^6 + 576*x^5*y^2
        + 3832*x^5*y + 3664*x^5 + 320*x^4*y^3 + 4112*x^4*y^2 + 9000*x^4*y + 4584*x^4 + 64*x^3*y^4
        + 1848*x^3*y^3 + 7760*x^3*y^2 + 8472*x^3*y + 2744*x^3 + 288*x^2*y^4 + 2744*x^2*y^3
        + 5480*x^2*y^2 + 3208*x^2*y + 736*x^2 + 320*x*y^4 + 1416*x*y^3 + 1328*x*y^2 + 392*x*y
        + 64*x + 96*y^4 + 184*y^3 + 64*y^2 + 8*y) + a * (16*x^8 + 64*x^7*y + 280*x^7 + 96*x^6*y^2
        + 976*x^6*y + 1032*x^6 + 64*x^5*y^3 + 1248*x^5*y^2 + 3056*x^5*y + 1608*x^5 + 16*x^4*y^4
        + 688*x^4*y^3 + 3248*x^4*y^2 + 3824*x^4*y + 1216*x^4 + 136*x^3*y^4 + 1456*x^3*y^3
        + 3248*x^3*y^2 + 2048*x^3*y + 432*x^3 + 232*x^2*y^4 + 1184*x^2*y^3 + 1280*x^2*y^2
        + 392*x^2*y + 56*x^2 + 152*x*y^4 + 344*x*y^3 + 136*x*y^2 + 16*x*y + 24*y^4 + 16*y^3)
        + (24*x^8 + 96*x^7*y + 120*x^7 + 144*x^6*y^2 + 416*x^6*y + 232*x^6 + 96*x^5*y^3
        + 528*x^5*y^2 + 672*x^5*y + 216*x^5 + 24*x^4*y^4 + 288*x^4*y^3 + 704*x^4*y^2 + 480*x^4*y
        + 96*x^4 + 56*x^3*y^4 + 320*x^3*y^3 + 400*x^3*y^2 + 128*x^3*y + 16*x^3 + 56*x^2*y^4
        + 160*x^2*y^3 + 72*x^2*y^2 + 8*x^2*y + 24*x*y^4 + 16*x*y^3)) + (a^9 * (16) + a^8 * (96*x
        + 48*y + 96) + a^7 * (264*x^2 + 264*x*y + 512*x + 72*y^2 + 256*y + 240) + a^6 * (448*x^3
        + 672*x^2*y + 1280*x^2 + 336*x*y^2 + 1280*x*y + 1120*x + 56*y^3 + 384*y^2 + 560*y + 320)
        + a^5 * (520*x^4 + 1040*x^3*y + 2016*x^3 + 720*x^2*y^2 + 3024*x^2*y + 2520*x^2 + 200*x*y^3
        + 1584*x*y^2 + 2520*x*y + 1280*x + 16*y^4 + 288*y^3 + 840*y^2 + 640*y + 240) + a^4 *
        (416*x^5 + 1040*x^4*y + 2156*x^4 + 912*x^3*y^2 + 4312*x^3*y + 3600*x^3 + 328*x^2*y^3
        + 3028*x^2*y^2 + 5400*x^2*y + 2560*x^2 + 40*x*y^4 + 872*x*y^3 + 3000*x*y^2 + 2560*x*y
        + 800*x + 76*y^4 + 600*y^3 + 960*y^2 + 400*y + 96) + a^3 * (216*x^6 + 648*x^5*y + 1520*x^5
        + 696*x^4*y^2 + 3800*x^4*y + 3344*x^4 + 312*x^3*y^3 + 3344*x^3*y^2 + 6688*x^3*y + 3200*x^3
        + 48*x^2*y^4 + 1216*x^2*y^3 + 4832*x^2*y^2 + 4800*x^2*y + 1400*x^2 + 152*x*y^4
        + 1488*x*y^3 + 2880*x*y^2 + 1400*x*y + 256*x + 144*y^4 + 640*y^3 + 600*y^2 + 128*y + 16)
        + a^2 * (64*x^7 + 224*x^6*y + 648*x^6 + 288*x^5*y^2 + 1944*x^5*y + 1872*x^5 + 160*x^4*y^3
        + 2092*x^4*y^2 + 4680*x^4*y + 2376*x^4 + 32*x^3*y^4 + 944*x^3*y^3 + 4176*x^3*y^2
        + 4752*x^3*y + 1440*x^3 + 148*x^2*y^4 + 1584*x^2*y^3 + 3608*x^2*y^2 + 2160*x^2*y + 384*x^2
        + 216*x*y^4 + 1232*x*y^3 + 1440*x*y^2 + 384*x*y + 32*x + 136*y^4 + 360*y^3 + 192*y^2
        + 16*y) + a * (8*x^8 + 32*x^7*y + 144*x^7 + 48*x^6*y^2 + 504*x^6*y + 552*x^6 + 32*x^5*y^3
        + 648*x^5*y^2 + 1656*x^5*y + 912*x^5 + 8*x^4*y^4 + 360*x^4*y^3 + 1792*x^4*y^2 + 2280*x^4*y
        + 744*x^4 + 72*x^3*y^4 + 824*x^3*y^3 + 2096*x^3*y^2 + 1488*x^3*y + 288*x^3 + 136*x^2*y^4
        + 864*x^2*y^3 + 1232*x^2*y^2 + 432*x^2*y + 40*x^2 + 136*x*y^4 + 488*x*y^3 + 336*x*y^2
        + 40*x*y + 64*y^4 + 96*y^3 + 24*y^2) + (12*x^8 + 48*x^7*y + 64*x^7 + 72*x^6*y^2
        + 224*x^6*y + 136*x^6 + 48*x^5*y^3 + 288*x^5*y^2 + 408*x^5*y + 144*x^5 + 12*x^4*y^4
        + 160*x^4*y^3 + 448*x^4*y^2 + 360*x^4*y + 76*x^4 + 32*x^3*y^4 + 216*x^3*y^3 + 352*x^3*y^2
        + 152*x^3*y + 16*x^3 + 40*x^2*y^4 + 168*x^2*y^3 + 148*x^2*y^2 + 24*x^2*y + 32*x*y^4
        + 72*x*y^3 + 24*x*y^2 + 12*y^4 + 8*y^3)) := by
    unfold gapRev midRev leadRev tailRev numRev
    ring
  rw [key]
  positivity

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- The certificate of the third position: `r₂ ≤ r₃ ≤ r₁`.  The polynomial has positive coefficients only. -/
theorem gapRev_pos_high {a x y t : ℝ} (ha : 0 < a) (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t) :
    0 < gapRev (a + x + y) a (a + x) t := by
  have key : gapRev (a + x + y) a (a + x) t =
      t^2 * (a^9 * (16) + a^8 * (104*x + 64*y + 92) + a^7 * (304*x^2 + 352*x*y + 544*x + 96*y^2
        + 352*y + 208) + a^6 * (528*x^3 + 864*x^2*y + 1444*x^2 + 432*x*y^2 + 1736*x*y + 1112*x
        + 64*y^3 + 504*y^2 + 768*y + 232) + a^5 * (600*x^4 + 1248*x^3*y + 2264*x^3 + 864*x^2*y^2
        + 3808*x^2*y + 2640*x^2 + 224*x*y^3 + 1992*x*y^2 + 3360*x*y + 1112*x + 16*y^4 + 320*y^3
        + 1056*y^2 + 832*y + 128) + a^4 * (456*x^5 + 1152*x^4*y + 2288*x^4 + 1008*x^3*y^2
        + 4864*x^3*y + 3624*x^3 + 352*x^2*y^3 + 3480*x^2*y^2 + 6408*x^2*y + 2296*x^2 + 40*x*y^4
        + 952*x*y^3 + 3600*x*y^2 + 3184*x*y + 544*x + 76*y^4 + 640*y^3 + 1104*y^2 + 448*y + 28)
        + a^3 * (224*x^6 + 672*x^5*y + 1504*x^5 + 720*x^4*y^2 + 3872*x^4*y + 3088*x^4
        + 320*x^3*y^3 + 3480*x^3*y^2 + 6856*x^3*y + 2616*x^3 + 48*x^2*y^4 + 1264*x^2*y^3
        + 5224*x^2*y^2 + 5056*x^2*y + 936*x^2 + 152*x*y^4 + 1568*x*y^3 + 3168*x*y^2 + 1472*x*y
        + 104*x + 144*y^4 + 640*y^3 + 576*y^2 + 96*y) + a^2 * (64*x^7 + 224*x^6*y + 612*x^6
        + 288*x^5*y^2 + 1864*x^5*y + 1608*x^5 + 160*x^4*y^3 + 2040*x^4*y^2 + 4288*x^4*y + 1724*x^4
        + 32*x^3*y^4 + 936*x^3*y^3 + 4056*x^3*y^2 + 4168*x^3*y + 816*x^3 + 148*x^2*y^4
        + 1592*x^2*y^3 + 3552*x^2*y^2 + 1832*x^2*y + 144*x^2 + 216*x*y^4 + 1232*x*y^3 + 1344*x*y^2
        + 264*x*y + 136*y^4 + 320*y^3 + 120*y^2) + a * (8*x^8 + 32*x^7*y + 136*x^7 + 48*x^6*y^2
        + 480*x^6*y + 464*x^6 + 32*x^5*y^3 + 624*x^5*y^2 + 1448*x^5*y + 616*x^5 + 8*x^4*y^4
        + 352*x^4*y^3 + 1640*x^4*y^2 + 1768*x^4*y + 360*x^4 + 72*x^3*y^4 + 792*x^3*y^3
        + 1848*x^3*y^2 + 1024*x^3*y + 88*x^3 + 136*x^2*y^4 + 832*x^2*y^3 + 1048*x^2*y^2
        + 240*x^2*y + 136*x*y^4 + 448*x*y^3 + 216*x*y^2 + 64*y^4 + 64*y^3) + (12*x^8 + 48*x^7*y
        + 56*x^7 + 72*x^6*y^2 + 200*x^6*y + 92*x^6 + 48*x^5*y^3 + 264*x^5*y^2 + 304*x^5*y + 64*x^5
        + 12*x^4*y^4 + 152*x^4*y^3 + 372*x^4*y^2 + 216*x^4*y + 20*x^4 + 32*x^3*y^4 + 200*x^3*y^3
        + 272*x^3*y^2 + 72*x^3*y + 40*x^2*y^4 + 152*x^2*y^3 + 96*x^2*y^2 + 32*x*y^4 + 56*x*y^3
        + 12*y^4)) + t * (a^9 * (40) + a^8 * (248*x + 136*y + 240) + a^7 * (688*x^2 + 728*x*y
        + 1344*x + 184*y^2 + 768*y + 584) + a^6 * (1136*x^3 + 1744*x^2*y + 3376*x^2 + 824*x*y^2
        + 3672*x*y + 2928*x + 120*y^3 + 984*y^2 + 1768*y + 736) + a^5 * (1240*x^4 + 2480*x^3*y
        + 5048*x^3 + 1656*x^2*y^2 + 7880*x^2*y + 6568*x^2 + 424*x*y^3 + 3864*x*y^2 + 7440*x*y
        + 3264*x + 32*y^4 + 608*y^3 + 2136*y^2 + 2112*y + 504) + a^4 * (920*x^5 + 2280*x^4*y
        + 4936*x^4 + 1960*x^3*y^2 + 9984*x^3*y + 8648*x^3 + 680*x^2*y^3 + 6816*x^2*y^2
        + 13896*x^2*y + 6384*x^2 + 80*x*y^4 + 1824*x*y^3 + 7200*x*y^2 + 7664*x*y + 1944*x
        + 152*y^4 + 1240*y^3 + 2384*y^2 + 1368*y + 176) + a^3 * (448*x^6 + 1336*x^5*y + 3184*x^5
        + 1424*x^4*y^2 + 7968*x^4*y + 7176*x^4 + 632*x^3*y^3 + 6960*x^3*y^2 + 14832*x^3*y
        + 7064*x^3 + 96*x^2*y^4 + 2480*x^2*y^3 + 10568*x^2*y^2 + 11920*x^2*y + 3184*x^2
        + 304*x*y^4 + 3056*x*y^3 + 6688*x*y^2 + 4152*x*y + 576*x + 288*y^4 + 1280*y^3 + 1416*y^2
        + 448*y + 24) + a^2 * (128*x^7 + 448*x^6*y + 1280*x^6 + 576*x^5*y^2 + 3848*x^5*y
        + 3664*x^5 + 320*x^4*y^3 + 4152*x^4*y^2 + 9320*x^4*y + 4584*x^4 + 64*x^3*y^4
        + 1880*x^3*y^3 + 8400*x^3*y^2 + 9864*x^3*y + 2744*x^3 + 296*x^2*y^4 + 3176*x^2*y^3
        + 7568*x^2*y^2 + 5024*x^2*y + 736*x^2 + 432*x*y^4 + 2464*x*y^3 + 3144*x*y^2 + 1080*x*y
        + 64*x + 272*y^4 + 680*y^3 + 408*y^2 + 56*y) + a * (16*x^8 + 64*x^7*y + 280*x^7
        + 96*x^6*y^2 + 984*x^6*y + 1032*x^6 + 64*x^5*y^3 + 1272*x^5*y^2 + 3136*x^5*y + 1608*x^5
        + 16*x^4*y^4 + 712*x^4*y^3 + 3448*x^4*y^2 + 4216*x^4*y + 1216*x^4 + 144*x^3*y^4
        + 1616*x^3*y^3 + 4032*x^3*y^2 + 2816*x^3*y + 432*x^3 + 272*x^2*y^4 + 1696*x^2*y^3
        + 2432*x^2*y^2 + 904*x^2*y + 56*x^2 + 272*x*y^4 + 936*x*y^3 + 648*x*y^2 + 96*x*y + 128*y^4
        + 160*y^3 + 40*y^2) + (24*x^8 + 96*x^7*y + 120*x^7 + 144*x^6*y^2 + 424*x^6*y + 232*x^6
        + 96*x^5*y^3 + 552*x^5*y^2 + 720*x^5*y + 216*x^5 + 24*x^4*y^4 + 312*x^4*y^3 + 824*x^4*y^2
        + 600*x^4*y + 96*x^4 + 64*x^3*y^4 + 416*x^3*y^3 + 640*x^3*y^2 + 256*x^3*y + 16*x^3
        + 80*x^2*y^4 + 320*x^2*y^3 + 264*x^2*y^2 + 40*x^2*y + 64*x*y^4 + 128*x*y^3 + 32*x*y^2
        + 24*y^4 + 8*y^3)) + (a^9 * (16) + a^8 * (96*x + 48*y + 96) + a^7 * (264*x^2 + 264*x*y
        + 512*x + 72*y^2 + 256*y + 240) + a^6 * (448*x^3 + 672*x^2*y + 1280*x^2 + 336*x*y^2
        + 1280*x*y + 1120*x + 56*y^3 + 384*y^2 + 560*y + 320) + a^5 * (520*x^4 + 1040*x^3*y
        + 2016*x^3 + 720*x^2*y^2 + 3024*x^2*y + 2520*x^2 + 200*x*y^3 + 1584*x*y^2 + 2520*x*y
        + 1280*x + 16*y^4 + 288*y^3 + 840*y^2 + 640*y + 240) + a^4 * (416*x^5 + 1040*x^4*y
        + 2156*x^4 + 912*x^3*y^2 + 4312*x^3*y + 3600*x^3 + 328*x^2*y^3 + 3028*x^2*y^2 + 5400*x^2*y
        + 2560*x^2 + 40*x*y^4 + 872*x*y^3 + 3000*x*y^2 + 2560*x*y + 800*x + 76*y^4 + 600*y^3
        + 960*y^2 + 400*y + 96) + a^3 * (216*x^6 + 648*x^5*y + 1520*x^5 + 696*x^4*y^2 + 3800*x^4*y
        + 3344*x^4 + 312*x^3*y^3 + 3344*x^3*y^2 + 6688*x^3*y + 3200*x^3 + 48*x^2*y^4
        + 1216*x^2*y^3 + 4832*x^2*y^2 + 4800*x^2*y + 1400*x^2 + 152*x*y^4 + 1488*x*y^3
        + 2880*x*y^2 + 1400*x*y + 256*x + 144*y^4 + 640*y^3 + 600*y^2 + 128*y + 16) + a^2 *
        (64*x^7 + 224*x^6*y + 648*x^6 + 288*x^5*y^2 + 1944*x^5*y + 1872*x^5 + 160*x^4*y^3
        + 2092*x^4*y^2 + 4680*x^4*y + 2376*x^4 + 32*x^3*y^4 + 944*x^3*y^3 + 4176*x^3*y^2
        + 4752*x^3*y + 1440*x^3 + 148*x^2*y^4 + 1584*x^2*y^3 + 3608*x^2*y^2 + 2160*x^2*y + 384*x^2
        + 216*x*y^4 + 1232*x*y^3 + 1440*x*y^2 + 384*x*y + 32*x + 136*y^4 + 360*y^3 + 192*y^2
        + 16*y) + a * (8*x^8 + 32*x^7*y + 144*x^7 + 48*x^6*y^2 + 504*x^6*y + 552*x^6 + 32*x^5*y^3
        + 648*x^5*y^2 + 1656*x^5*y + 912*x^5 + 8*x^4*y^4 + 360*x^4*y^3 + 1792*x^4*y^2 + 2280*x^4*y
        + 744*x^4 + 72*x^3*y^4 + 824*x^3*y^3 + 2096*x^3*y^2 + 1488*x^3*y + 288*x^3 + 136*x^2*y^4
        + 864*x^2*y^3 + 1232*x^2*y^2 + 432*x^2*y + 40*x^2 + 136*x*y^4 + 488*x*y^3 + 336*x*y^2
        + 40*x*y + 64*y^4 + 96*y^3 + 24*y^2) + (12*x^8 + 48*x^7*y + 64*x^7 + 72*x^6*y^2
        + 224*x^6*y + 136*x^6 + 48*x^5*y^3 + 288*x^5*y^2 + 408*x^5*y + 144*x^5 + 12*x^4*y^4
        + 160*x^4*y^3 + 448*x^4*y^2 + 360*x^4*y + 76*x^4 + 32*x^3*y^4 + 216*x^3*y^3 + 352*x^3*y^2
        + 152*x^3*y + 16*x^3 + 40*x^2*y^4 + 168*x^2*y^3 + 148*x^2*y^2 + 24*x^2*y + 32*x*y^4
        + 72*x*y^3 + 24*x*y^2 + 12*y^4 + 8*y^3)) := by
    unfold gapRev midRev leadRev tailRev numRev
    ring
  rw [key]
  positivity

/-- The gap polynomial does not change when the places two and three change places. -/
theorem gapRev_swap (r1 r2 r3 t : ℝ) : gapRev r1 r3 r2 t = gapRev r1 r2 r3 t := by
  unfold gapRev midRev leadRev tailRev numRev
  ring

/-- **THE GAP POLYNOMIAL IS POSITIVE.**  The polynomial is symmetric in `r₂` and `r₃`, so
`r₂ ≤ r₃` is sufficient.  The three positions of `r₁` are the three certificates. -/
theorem gapRev_pos {r1 r2 r3 t : ℝ} (h1 : 0 < r1) (h2 : 0 < r2) (h3 : 0 < r3) (ht : 0 ≤ t) :
    0 < gapRev r1 r2 r3 t := by
  wlog h23 : r2 ≤ r3 with H
  · have h := H h1 h3 h2 ht (le_of_not_ge h23)
    rwa [gapRev_swap] at h
  rcases le_total r1 r2 with h12 | h12
  · have h := gapRev_pos_low (a := r1) (x := r2 - r1) (y := r3 - r2) (t := t) h1
      (sub_nonneg.mpr h12) (sub_nonneg.mpr h23) ht
    convert h using 2 <;> ring
  · rcases le_total r1 r3 with h13 | h13
    · have h := gapRev_pos_mid (a := r2) (x := r1 - r2) (y := r3 - r1) (t := t) h2
        (sub_nonneg.mpr h12) (sub_nonneg.mpr h13) ht
      convert h using 2 <;> ring
    · have h := gapRev_pos_high (a := r2) (x := r3 - r2) (y := r1 - r3) (t := t) h2
        (sub_nonneg.mpr h23) (sub_nonneg.mpr h13) ht
      convert h using 2 <;> ring

/-- The reversed form of the middle coefficient. -/
theorem mid_rev {r1 r2 r3 : ℝ} (h1 : r1 ≠ 0) (h2 : r2 ≠ 0) (h3 : r3 ≠ 0) (B1 B2 B3 : ℝ) :
    mid r1⁻¹ r2⁻¹ r3⁻¹ B1 B2 B3 * (r1 * r2 * r3) = midRev r1 r2 r3 B1 B2 B3 := by
  unfold mid midRev
  field_simp
  ring

/-- The reversed form of the first coefficient. -/
theorem lead_rev {r1 : ℝ} (h1 : r1 ≠ 0) (B1 B2 B3 : ℝ) :
    lead r1⁻¹ B1 B2 B3 * r1 = leadRev r1 B1 B2 B3 := by
  unfold lead leadRev
  field_simp
  ring

/-- The reversed form of the last coefficient. -/
theorem tail_rev {r1 r2 r3 : ℝ} (h1 : r1 ≠ 0) (h2 : r2 ≠ 0) (h3 : r3 ≠ 0) (B1 B2 B3 : ℝ) :
    tail r1⁻¹ r2⁻¹ r3⁻¹ B1 B2 B3 * (r1 * (r2 * r3) ^ 2) = tailRev r1 r2 r3 B1 B2 B3 := by
  unfold tail tailRev
  field_simp
  ring

/-- The reversed form of the numerator. -/
theorem num_rev {r1 r2 r3 : ℝ} (h1 : r1 ≠ 0) (h2 : r2 ≠ 0) (h3 : r3 ≠ 0) (B1 B2 B3 : ℝ) :
    num r1⁻¹ r2⁻¹ r3⁻¹ B1 B2 B3 * (r1 * r2 * r3) = numRev r1 r2 r3 B1 B2 B3 := by
  unfold num pairNum numRev
  field_simp
  ring

/-- **THE CERTIFICATE ON THE STRATUM WITH TWO TIGHT MATCHING TRIPLES (CF6, section 3.5).**  On
the canonical sheet with `A₂ B₂ = 1`, `A₃ B₃ = 1` and `A₁ B₁ ≥ 1`, the numerator `F` of the
weight sum has `F² < 4 DD`.  The substitution `A₁ = 1 / r₁`, `B₁ = r₁ (1 + t)`, `B₂ = r₂`,
`B₃ = r₃` and the factor `(r₁ r₂ r₃)²` give the polynomial `Gtz.Light9.gapRev`.  This is the
certificate of CF6 on the stratum that Theorem L9M2 uses.  The certificate on the full
chamber `Aₖ Bₖ ≥ 1` (2729 monomials) is not in this file. -/
theorem num_sq_lt_four_mul_disc {A1 A2 A3 B1 B2 B3 : ℝ} (hA1 : 0 < A1) (hA2 : 0 < A2)
    (hA3 : 0 < A3) (hB2 : 0 < B2) (hB3 : 0 < B3) (h1 : 1 ≤ A1 * B1) (h2 : A2 * B2 = 1)
    (h3 : A3 * B3 = 1) :
    num A1 A2 A3 B1 B2 B3 ^ 2 < 4 * disc A1 A2 A3 B1 B2 B3 := by
  obtain rfl : A2 = B2⁻¹ := eq_inv_of_mul_eq_one_left h2
  obtain rfl : A3 = B3⁻¹ := eq_inv_of_mul_eq_one_left h3
  have hr1 : 0 < A1⁻¹ := inv_pos.mpr hA1
  have hB1eq : A1⁻¹ * (1 + (A1 * B1 - 1)) = B1 := by
    field_simp
    ring
  have key : (4 * disc A1⁻¹⁻¹ B2⁻¹ B3⁻¹ (A1⁻¹ * (1 + (A1 * B1 - 1))) B2 B3
      - num A1⁻¹⁻¹ B2⁻¹ B3⁻¹ (A1⁻¹ * (1 + (A1 * B1 - 1))) B2 B3 ^ 2) * (A1⁻¹ * B2 * B3) ^ 2
      = gapRev A1⁻¹ B2 B3 (A1 * B1 - 1) := by
    have e : (4 * disc A1⁻¹⁻¹ B2⁻¹ B3⁻¹ (A1⁻¹ * (1 + (A1 * B1 - 1))) B2 B3
        - num A1⁻¹⁻¹ B2⁻¹ B3⁻¹ (A1⁻¹ * (1 + (A1 * B1 - 1))) B2 B3 ^ 2) * (A1⁻¹ * B2 * B3) ^ 2
        = 4 * ((mid A1⁻¹⁻¹ B2⁻¹ B3⁻¹ (A1⁻¹ * (1 + (A1 * B1 - 1))) B2 B3 * (A1⁻¹ * B2 * B3)) ^ 2
          - lead A1⁻¹⁻¹ (A1⁻¹ * (1 + (A1 * B1 - 1))) B2 B3 * A1⁻¹
            * (tail A1⁻¹⁻¹ B2⁻¹ B3⁻¹ (A1⁻¹ * (1 + (A1 * B1 - 1))) B2 B3
              * (A1⁻¹ * (B2 * B3) ^ 2)))
          - (num A1⁻¹⁻¹ B2⁻¹ B3⁻¹ (A1⁻¹ * (1 + (A1 * B1 - 1))) B2 B3 * (A1⁻¹ * B2 * B3)) ^ 2 := by
      unfold disc
      ring
    rw [e, mid_rev hr1.ne' hB2.ne' hB3.ne', lead_rev hr1.ne', tail_rev hr1.ne' hB2.ne' hB3.ne',
      num_rev hr1.ne' hB2.ne' hB3.ne']
    rfl
  rw [inv_inv, hB1eq] at key
  have hpos : 0 < gapRev A1⁻¹ B2 B3 (A1 * B1 - 1) :=
    gapRev_pos hr1 hB2 hB3 (by linarith)
  rw [← key] at hpos
  have hq : 0 < (A1⁻¹ * B2 * B3) ^ 2 := by positivity
  by_contra hc
  push Not at hc
  nlinarith [mul_nonneg (sub_nonneg.mpr hc) hq.le]

/-! ## Scalar lemmas -/

/-- A negative number times a number is negative.  Then the second number is positive. -/
theorem pos_of_neg_mul_neg {a b : ℝ} (ha : a < 0) (h : a * b < 0) : 0 < b := by
  by_contra hb
  push Not at hb
  nlinarith [mul_nonneg (neg_nonneg.mpr ha.le) (neg_nonneg.mpr hb)]

/-- A positive number times a number is positive.  Then the second number is positive. -/
theorem pos_of_pos_mul_pos {a b : ℝ} (ha : 0 < a) (h : 0 < a * b) : 0 < b := by
  by_contra hb
  push Not at hb
  nlinarith [mul_nonneg ha.le (neg_nonneg.mpr hb)]

/-- A negative number times a number is positive.  Then the second number is negative. -/
theorem neg_of_neg_mul_pos {a b : ℝ} (ha : a < 0) (h : 0 < a * b) : b < 0 := by
  by_contra hb
  push Not at hb
  nlinarith [mul_nonneg (neg_nonneg.mpr ha.le) hb]

/-- A negative number times a number is not positive.  Then the second number is not
negative. -/
theorem nonneg_of_neg_mul_nonpos {a b : ℝ} (ha : a < 0) (h : a * b ≤ 0) : 0 ≤ b := by
  by_contra hb
  push Not at hb
  nlinarith [mul_pos (neg_pos.mpr ha) (neg_pos.mpr hb)]

/-- A negative number times a number is not negative.  Then the second number is not
positive. -/
theorem nonpos_of_neg_mul_nonneg {a b : ℝ} (ha : a < 0) (h : 0 ≤ a * b) : b ≤ 0 := by
  by_contra hb
  push Not at hb
  nlinarith [mul_pos (neg_pos.mpr ha) hb]

/-- **The triangle rule of a form with one negative direction.**  The symmetric matrix with
the rows `(a, b, c)`, `(b, d, e)` and `(c, e, f)` has a negative diagonal, three `2 × 2`
principal minors that are not positive, and a determinant that is not positive.  Then the
product `b c e` of the three other entries is negative. -/
theorem triangle_neg_of_lorentz {a d f b c e : ℝ} (ha : a < 0) (hd : d < 0) (hf : f < 0)
    (hb : a * d ≤ b ^ 2) (hc : a * f ≤ c ^ 2) (he : d * f ≤ e ^ 2)
    (hdet : a * d * f - a * e ^ 2 - b ^ 2 * f + 2 * b * c * e - c ^ 2 * d ≤ 0) :
    b * c * e < 0 := by
  have h1 := mul_nonneg (neg_nonneg.mpr ha.le) (sub_nonneg.mpr he)
  have h2 := mul_nonneg (neg_nonneg.mpr hf.le) (sub_nonneg.mpr hb)
  have h3 := mul_nonneg (neg_nonneg.mpr hd.le) (sub_nonneg.mpr hc)
  have h4 := mul_pos (mul_pos (neg_pos.mpr ha) (neg_pos.mpr hd)) (neg_pos.mpr hf)
  nlinarith

/-- **The sheet of a tight matching triple.**  Two numbers `l` and `m` have squares above
one, and `(m + 1) (l + 1) = 4`.  Then the two numbers are less than `-1`. -/
theorem lt_neg_one_of_matching {l m : ℝ} (hl : 1 < l ^ 2) (hm : 1 < m ^ 2)
    (h : (m + 1) * (l + 1) = 4) : l < -1 ∧ m < -1 := by
  have hl' : l < -1 := by
    by_contra hc
    push Not at hc
    have h1l : 1 < l := by
      by_contra h'
      push Not at h'
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - l) (by linarith : (0 : ℝ) ≤ 1 + l)]
    have h1 : 0 < m + 1 := by
      by_contra h0
      push Not at h0
      nlinarith [mul_nonneg (neg_nonneg.mpr h0) (by linarith : (0 : ℝ) ≤ l + 1)]
    have h2 : m + 1 < 2 := by nlinarith [mul_pos h1 (by linarith : (0 : ℝ) < l - 1)]
    nlinarith [mul_pos h1 (by linarith : (0 : ℝ) < 1 - m)]
  refine ⟨hl', ?_⟩
  by_contra hc
  push Not at hc
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ m + 1) (by linarith : (0 : ℝ) ≤ -(l + 1))]

/-- A number with a square above one that is negative is less than `-1`. -/
theorem lt_neg_one_of_sq {l : ℝ} (hl : 1 < l ^ 2) (hneg : l < 0) : l < -1 := by
  by_contra hc
  push Not at hc
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + l) (by linarith : (0 : ℝ) ≤ -l)]

/-- Two numbers `τ = -1 - X` and `τ' = -1 - X'` are positive, and `X X' ≤ n²`.  Then
`τ τ' < n²`. -/
theorem prod_lt_of_rev {τ τ' X X' n : ℝ} (hτ : τ = -1 - X) (hτ' : τ' = -1 - X') (hpos : 0 < τ)
    (hpos' : 0 < τ') (h : X * X' ≤ n ^ 2) : τ * τ' < n ^ 2 := by
  subst hτ hτ'
  nlinarith

/-- The scaled cross reading has the square one. -/
theorem sq_cross_eq_one {κ μ β τ n : ℝ} (hκ : κ * κ * β = 1) (hμ : μ * μ * τ = 1)
    (hn : n ^ 2 = β * τ) : (κ * μ * n) ^ 2 = 1 := by
  linear_combination (κ * κ * μ * μ) * hn + (μ * μ * τ) * hκ + hμ

/-- A scaled reading with a square above the product of the two scales has a square above
one. -/
theorem one_lt_sq_scaled {κ κ' β β' n : ℝ} (hκ : κ * κ * β = 1) (hκ' : κ' * κ' * β' = 1)
    (hκne : κ ≠ 0) (hκ'ne : κ' ≠ 0) (h : β * β' < n ^ 2) : 1 < (κ * κ' * n) ^ 2 := by
  have e : (κ * κ' * n) ^ 2 - 1 = κ * κ * (κ' * κ') * (n ^ 2 - β * β') := by
    linear_combination (κ' * κ' * β') * hκ + hκ'
  have hpos := mul_pos (mul_pos (mul_self_pos.mpr hκne) (mul_self_pos.mpr hκ'ne))
    (sub_pos.mpr h)
  linarith

/-- **The gauge.**  The squares of five cross readings are the products `βᵢ τⱼ` of positive
numbers.  Then scale factors `κᵢ` and `μⱼ` exist with `κᵢ² βᵢ = 1`, `μⱼ² τⱼ = 1`, and the
five scaled cross readings of the first row and of the first column have the values of the
matrix `D = J - 2`. -/
theorem exists_gauge {β1 β2 β3 τ1 τ2 τ3 n11 n12 n13 n21 n31 : ℝ} (hβ1 : 0 < β1)
    (hβ2 : 0 < β2) (hβ3 : 0 < β3) (hτ1 : 0 < τ1) (hτ2 : 0 < τ2) (hτ3 : 0 < τ3)
    (h11 : n11 ^ 2 = β1 * τ1) (h12 : n12 ^ 2 = β1 * τ2) (h13 : n13 ^ 2 = β1 * τ3)
    (h21 : n21 ^ 2 = β2 * τ1) (h31 : n31 ^ 2 = β3 * τ1) :
    ∃ κ1 κ2 κ3 μ1 μ2 μ3 : ℝ, κ1 * κ1 * β1 = 1 ∧ κ2 * κ2 * β2 = 1 ∧ κ3 * κ3 * β3 = 1 ∧
      μ1 * μ1 * τ1 = 1 ∧ μ2 * μ2 * τ2 = 1 ∧ μ3 * μ3 * τ3 = 1 ∧ κ1 * μ1 * n11 = -1 ∧
      κ1 * μ2 * n12 = 1 ∧ κ1 * μ3 * n13 = 1 ∧ κ2 * μ1 * n21 = 1 ∧ κ3 * μ1 * n31 = 1 := by
  have hn11 : n11 ≠ 0 := by
    rintro rfl
    nlinarith [mul_pos hβ1 hτ1]
  have hn12 : n12 ≠ 0 := by
    rintro rfl
    nlinarith [mul_pos hβ1 hτ2]
  have hn13 : n13 ≠ 0 := by
    rintro rfl
    nlinarith [mul_pos hβ1 hτ3]
  have hn21 : n21 ≠ 0 := by
    rintro rfl
    nlinarith [mul_pos hβ2 hτ1]
  have hn31 : n31 ≠ 0 := by
    rintro rfl
    nlinarith [mul_pos hβ3 hτ1]
  have hsqrt := Real.mul_self_sqrt hβ1.le
  have hsne : Real.sqrt β1 ≠ 0 := (Real.sqrt_pos.mpr hβ1).ne'
  obtain ⟨κ1, hκ1⟩ : ∃ κ : ℝ, κ = (Real.sqrt β1)⁻¹ := ⟨_, rfl⟩
  have hκ1s : κ1 * Real.sqrt β1 = 1 := by
    rw [hκ1]
    exact inv_mul_cancel₀ hsne
  have hκ1sq : κ1 * κ1 * β1 = 1 := by
    linear_combination (-κ1 * κ1) * hsqrt + (κ1 * Real.sqrt β1 + 1) * hκ1s
  have hκ1ne : κ1 ≠ 0 := by
    rintro rfl
    simp at hκ1sq
  obtain ⟨μ1, hμ1⟩ : ∃ μ : ℝ, μ = -(κ1 * n11)⁻¹ := ⟨_, rfl⟩
  obtain ⟨μ2, hμ2⟩ : ∃ μ : ℝ, μ = (κ1 * n12)⁻¹ := ⟨_, rfl⟩
  obtain ⟨μ3, hμ3⟩ : ∃ μ : ℝ, μ = (κ1 * n13)⁻¹ := ⟨_, rfl⟩
  have c11 : κ1 * μ1 * n11 = -1 := by
    rw [hμ1]
    field_simp
  have c12 : κ1 * μ2 * n12 = 1 := by
    rw [hμ2]
    field_simp
  have c13 : κ1 * μ3 * n13 = 1 := by
    rw [hμ3]
    field_simp
  have hμ1sq : μ1 * μ1 * τ1 = 1 := by
    linear_combination (-μ1 * μ1 * τ1) * hκ1sq + (-κ1 * κ1 * μ1 * μ1) * h11
      + (κ1 * μ1 * n11 - 1) * c11
  have hμ2sq : μ2 * μ2 * τ2 = 1 := by
    linear_combination (-μ2 * μ2 * τ2) * hκ1sq + (-κ1 * κ1 * μ2 * μ2) * h12
      + (κ1 * μ2 * n12 + 1) * c12
  have hμ3sq : μ3 * μ3 * τ3 = 1 := by
    linear_combination (-μ3 * μ3 * τ3) * hκ1sq + (-κ1 * κ1 * μ3 * μ3) * h13
      + (κ1 * μ3 * n13 + 1) * c13
  have hμ1ne : μ1 ≠ 0 := by
    rintro rfl
    simp at hμ1sq
  obtain ⟨κ2, hκ2⟩ : ∃ κ : ℝ, κ = (μ1 * n21)⁻¹ := ⟨_, rfl⟩
  obtain ⟨κ3, hκ3⟩ : ∃ κ : ℝ, κ = (μ1 * n31)⁻¹ := ⟨_, rfl⟩
  have c21 : κ2 * μ1 * n21 = 1 := by
    rw [hκ2]
    field_simp
  have c31 : κ3 * μ1 * n31 = 1 := by
    rw [hκ3]
    field_simp
  have hκ2sq : κ2 * κ2 * β2 = 1 := by
    linear_combination (-κ2 * κ2 * β2) * hμ1sq + (-κ2 * κ2 * μ1 * μ1) * h21
      + (κ2 * μ1 * n21 + 1) * c21
  have hκ3sq : κ3 * κ3 * β3 = 1 := by
    linear_combination (-κ3 * κ3 * β3) * hμ1sq + (-κ3 * κ3 * μ1 * μ1) * h31
      + (κ3 * μ1 * n31 + 1) * c31
  exact ⟨κ1, κ2, κ3, μ1, μ2, μ3, hκ1sq, hκ2sq, hκ3sq, hμ1sq, hμ2sq, hμ3sq, c11, c12, c13, c21,
    c31⟩

/-! ## The two cross matrices -/

/-- The cross block `D = J - 2` of the pivot form. -/
def crossD : Matrix (Fin 3) (Fin 3) ℝ := !![-1, 1, 1; 1, -1, 1; 1, 1, -1]

/-- The matrix `E = J - 1`, with `E D = 2`. -/
def crossE : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 1; 1, 0, 1; 1, 1, 0]

/-- The cross block is symmetric. -/
theorem crossD_transpose : crossDᵀ = crossD := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [crossD]

/-- The product `E D` is two times the identity. -/
theorem crossE_mul_crossD : crossE * crossD = (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [crossE, crossD, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

/-- The product `D E` is two times the identity. -/
theorem crossD_mul_crossE : crossD * crossE = (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [crossE, crossD, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

/-! ## Readings of a form with an inverse -/

/-- The reading of two scaled vectors. -/
theorem smul_reading (N : Matrix (Fin 3) (Fin 3) ℝ) (a b : ℝ) (p q : Fin 3 → ℝ) :
    (a • p) ⬝ᵥ (N *ᵥ (b • q)) = a * b * (p ⬝ᵥ (N *ᵥ q)) := by
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, mul_assoc]

/-- The atom of a scaled vector. -/
theorem atomMatrix_smul (a : ℝ) (p : Fin 3 → ℝ) :
    atomMatrix (a • p) = (a * a) • atomMatrix p := by
  rw [atomMatrix, atomMatrix, smul_vecMulVec, vecMulVec_smul, smul_smul]

/-- The gap of three vectors with the first vector replaced. -/
theorem gap_replace_first (h1 h2 h3 x : Fin 3 → ℝ) :
    lightTripleGap h1 h2 h3 - atomMatrix h1 + atomMatrix x = lightTripleGap h2 h3 x := by
  simp only [lightTripleGap]
  abel

/-- The gap of three vectors with the second vector replaced. -/
theorem gap_replace_second (h1 h2 h3 x : Fin 3 → ℝ) :
    lightTripleGap h1 h2 h3 - atomMatrix h2 + atomMatrix x = lightTripleGap h1 h3 x := by
  simp only [lightTripleGap]
  abel

/-- The gap of three vectors with the third vector replaced. -/
theorem gap_replace_third (h1 h2 h3 x : Fin 3 → ℝ) :
    lightTripleGap h1 h2 h3 - atomMatrix h3 + atomMatrix x = lightTripleGap h1 h2 x := by
  simp only [lightTripleGap]
  abel

/-- The adjugate of a matrix with a right inverse `N` is `det F` times `N`. -/
theorem adjugate_eq_smul {F N : Matrix (Fin 3) (Fin 3) ℝ} (hFN : F * N = 1) :
    F.adjugate = F.det • N := by
  calc F.adjugate = F.adjugate * (F * N) := by rw [hFN, Matrix.mul_one]
    _ = F.adjugate * F * N := by rw [Matrix.mul_assoc]
    _ = F.det • N := by rw [Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]

/-- **The `2 × 2` minor of the readings.**  The form `F` has the symmetric inverse `N`.
Then `det F` times the minor `(xᵀ N x) (yᵀ N y) - (xᵀ N y)²` is the form of `F` at the cross
product `x × y`.  The two sides have one more factor `det F`. -/
theorem minor_reading {F N : Matrix (Fin 3) (Fin 3) ℝ} (hFN : F * N = 1) (hsym : Nᵀ = N)
    (x y : Fin 3 → ℝ) :
    F.det * (F.det * (x ⬝ᵥ (N *ᵥ x) * (y ⬝ᵥ (N *ᵥ y)) - (x ⬝ᵥ (N *ᵥ y)) ^ 2))
      = F.det * ((x ⨯₃ y) ⬝ᵥ (F *ᵥ (x ⨯₃ y))) := by
  have h := adjugate_minor F x y
  rw [adjugate_eq_smul hFN] at h
  simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at h
  rw [dot_mulVec_comm hsym y x] at h
  linear_combination h

/-- **The reverse Cauchy-Schwarz inequality of the readings.**  The form `F` has a negative
determinant and the symmetric inverse `N`, and the form of `F` at `x × y` is not negative.
Then `(xᵀ N x) (yᵀ N y) ≤ (xᵀ N y)²`.  Real-only. -/
theorem reading_sq_ge {F N : Matrix (Fin 3) (Fin 3) ℝ} (hFN : F * N = 1) (hsym : Nᵀ = N)
    (hdet : F.det < 0) {x y : Fin 3 → ℝ} (hform : 0 ≤ (x ⨯₃ y) ⬝ᵥ (F *ᵥ (x ⨯₃ y))) :
    x ⬝ᵥ (N *ᵥ x) * (y ⬝ᵥ (N *ᵥ y)) ≤ (x ⬝ᵥ (N *ᵥ y)) ^ 2 := by
  have h := mul_left_cancel₀ hdet.ne (minor_reading hFN hsym x y)
  by_contra hlt
  push Not at hlt
  have hneg := mul_neg_of_neg_of_pos hdet (sub_pos.mpr hlt)
  linarith

/-- The gap of `h₁, h₂, h₃` is not negative at the cross product of a completion `x` of the
pair `h₁, h₂` with a vector `y`.  The gap of `h₁, h₂, x` is positive semidefinite, and `x` is
orthogonal to `x × y`. -/
theorem cross_form_nonneg {h1 h2 h3 x : Fin 3 → ℝ} (hx : (lightTripleGap h1 h2 x).PosSemidef)
    (y : Fin 3 → ℝ) : 0 ≤ (x ⨯₃ y) ⬝ᵥ (lightTripleGap h1 h2 h3 *ᵥ (x ⨯₃ y)) := by
  have k := quad_nonneg hx (x ⨯₃ y)
  rw [quad_gap, dot_self_cross] at k
  rw [quad_gap]
  nlinarith [sq_nonneg (h3 ⬝ᵥ (x ⨯₃ y))]

/-- **The determinant of the readings of three vectors.**  The determinant of the symmetric
matrix of the readings `xᵢᵀ N xⱼ` is `det(x₁, x₂, x₃)² det N`. -/
theorem det_reading_gram {N : Matrix (Fin 3) (Fin 3) ℝ} (hsym : Nᵀ = N)
    (x1 x2 x3 : Fin 3 → ℝ) :
    x1 ⬝ᵥ (N *ᵥ x1) * (x2 ⬝ᵥ (N *ᵥ x2)) * (x3 ⬝ᵥ (N *ᵥ x3))
        - x1 ⬝ᵥ (N *ᵥ x1) * (x2 ⬝ᵥ (N *ᵥ x3)) ^ 2
        - (x1 ⬝ᵥ (N *ᵥ x2)) ^ 2 * (x3 ⬝ᵥ (N *ᵥ x3))
        + 2 * (x1 ⬝ᵥ (N *ᵥ x2)) * (x1 ⬝ᵥ (N *ᵥ x3)) * (x2 ⬝ᵥ (N *ᵥ x3))
        - (x1 ⬝ᵥ (N *ᵥ x3)) ^ 2 * (x2 ⬝ᵥ (N *ᵥ x2))
      = (Matrix.of ![x1, x2, x3]).det ^ 2 * N.det := by
  have e : !![x1 ⬝ᵥ (N *ᵥ x1), x1 ⬝ᵥ (N *ᵥ x2), x1 ⬝ᵥ (N *ᵥ x3);
      x1 ⬝ᵥ (N *ᵥ x2), x2 ⬝ᵥ (N *ᵥ x2), x2 ⬝ᵥ (N *ᵥ x3);
      x1 ⬝ᵥ (N *ᵥ x3), x2 ⬝ᵥ (N *ᵥ x3), x3 ⬝ᵥ (N *ᵥ x3)]
      = Matrix.of ![x1, x2, x3] * (N * (Matrix.of ![x1, x2, x3])ᵀ) := by
    ext r s
    rw [of_mul_mul_transpose_apply]
    fin_cases r <;> fin_cases s <;> simp <;> exact dot_mulVec_comm hsym _ _
  rw [← det_sym3, e, det_mul, det_mul, det_transpose]
  ring

/-- **The determinant of a rank-three update, in the readings.**  The form `F` has the
symmetric inverse `N`.  The determinant of `F + Σ εᵢ cᵢ cᵢᵀ` is `det F` times a polynomial in
the six readings of `c₁, c₂, c₃`. -/
theorem det_three_readings {F N : Matrix (Fin 3) (Fin 3) ℝ} (hFN : F * N = 1) (hsym : Nᵀ = N)
    (c1 c2 c3 : Fin 3 → ℝ) (ε1 ε2 ε3 : ℝ) :
    (F + ε1 • atomMatrix c1 + ε2 • atomMatrix c2 + ε3 • atomMatrix c3).det
      = F.det * ((1 + ε1 * (c1 ⬝ᵥ (N *ᵥ c1))) * (1 + ε2 * (c2 ⬝ᵥ (N *ᵥ c2)))
            * (1 + ε3 * (c3 ⬝ᵥ (N *ᵥ c3)))
          - (1 + ε1 * (c1 ⬝ᵥ (N *ᵥ c1))) * ε2 * ε3 * (c2 ⬝ᵥ (N *ᵥ c3)) ^ 2
          - (1 + ε2 * (c2 ⬝ᵥ (N *ᵥ c2))) * ε1 * ε3 * (c1 ⬝ᵥ (N *ᵥ c3)) ^ 2
          - (1 + ε3 * (c3 ⬝ᵥ (N *ᵥ c3))) * ε1 * ε2 * (c1 ⬝ᵥ (N *ᵥ c2)) ^ 2
          + 2 * ε1 * ε2 * ε3 * (c1 ⬝ᵥ (N *ᵥ c2)) * (c1 ⬝ᵥ (N *ᵥ c3))
            * (c2 ⬝ᵥ (N *ᵥ c3))) := by
  rw [det_add_three_atoms hFN c1 c2 c3 ε1 ε2 ε3]
  congr 1
  rw [det_fin_three, dot_mulVec_comm hsym c2 c1, dot_mulVec_comm hsym c3 c1,
    dot_mulVec_comm hsym c3 c2]
  simp only [of_apply, cons_val_zero, cons_val_one, head_cons, cons_val_two, tail_cons]
  ring

/-! ## The rank-four update of a determinant -/

/-- The entries of a product `A N Bᵀ` for two matrices with four rows. -/
theorem of4_mul_mul_transpose_apply (a b : Fin 4 → Fin 3 → ℝ) (N : Matrix (Fin 3) (Fin 3) ℝ)
    (r s : Fin 4) :
    (Matrix.of a * (N * (Matrix.of b)ᵀ)) r s = a r ⬝ᵥ (N *ᵥ b s) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, dotProduct, mulVec,
    Fin.sum_univ_three]

/-- **THE RANK-FOUR UPDATE OF A DETERMINANT (Weinstein-Aronszajn).**  The matrix `F` has the
right inverse `N`.  Then the determinant of `F + Σ εᵢ pᵢ pᵢᵀ` (four terms) is `det F` times
the determinant of the `4 × 4` matrix `1 + (εⱼ pᵢᵀ N pⱼ)`. -/
theorem det_add_four_atoms {F N : Matrix (Fin 3) (Fin 3) ℝ} (hFN : F * N = 1)
    (p : Fin 4 → Fin 3 → ℝ) (ε : Fin 4 → ℝ) :
    (F + ε 0 • atomMatrix (p 0) + ε 1 • atomMatrix (p 1) + ε 2 • atomMatrix (p 2)
        + ε 3 • atomMatrix (p 3)).det
      = F.det * (1 + Matrix.of p * (N * (Matrix.of fun r => ε r • p r)ᵀ)).det := by
  have hUV : (Matrix.of fun r => ε r • p r)ᵀ * Matrix.of p
      = ε 0 • atomMatrix (p 0) + ε 1 • atomMatrix (p 1) + ε 2 • atomMatrix (p 2)
        + ε 3 • atomMatrix (p 3) := by
    ext i j
    simp [Matrix.mul_apply, Fin.sum_univ_four, atomMatrix, Matrix.vecMulVec_apply]
    ring
  have hfac : F + ε 0 • atomMatrix (p 0) + ε 1 • atomMatrix (p 1) + ε 2 • atomMatrix (p 2)
        + ε 3 • atomMatrix (p 3)
      = F * (1 + N * (Matrix.of fun r => ε r • p r)ᵀ * Matrix.of p) := by
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hFN,
      Matrix.one_mul, hUV]
    abel
  rw [hfac, Matrix.det_mul,
    Matrix.det_one_add_mul_comm (N * (Matrix.of fun r => ε r • p r)ᵀ) (Matrix.of p)]

set_option maxRecDepth 20000 in
/-- **THE DETERMINANT OF A MATCHING TRIPLE IN THE PIVOT FORM (CF6, section 2.5).**  The form
`F` has the right inverse `N`.  Two vectors `cᵢ, cⱼ` and two vectors `wᵢ, wⱼ` have the
readings of the pivot form: the diagonal readings `λ` and `-k` with `β λ = 1 - β` and
`τ k = 1 + τ`, the readings `l` and `κ` of the two pairs, and the cross readings
`-1, 1, 1, ε`.  Then the determinant of `F - βᵢ cᵢ cᵢᵀ - βⱼ cⱼ cⱼᵀ + τᵢ wᵢ wᵢᵀ + τⱼ wⱼ wⱼᵀ` is
`det F βᵢ βⱼ τᵢ τⱼ (κ - 1) (l - 1) ((κ + 1) (l + 1) - 2 (1 - ε))`. -/
theorem det_matching {F N : Matrix (Fin 3) (Fin 3) ℝ} (hFN : F * N = 1)
    {ci cj wi wj : Fin 3 → ℝ} {βi βj τi τj l κ ε : ℝ}
    (hii : βi * (ci ⬝ᵥ (N *ᵥ ci)) = 1 - βi) (hjj : βj * (cj ⬝ᵥ (N *ᵥ cj)) = 1 - βj)
    (hwi : τi * (wi ⬝ᵥ (N *ᵥ wi)) = -(1 + τi)) (hwj : τj * (wj ⬝ᵥ (N *ᵥ wj)) = -(1 + τj))
    (hij : ci ⬝ᵥ (N *ᵥ cj) = l) (hji : cj ⬝ᵥ (N *ᵥ ci) = l)
    (hκ : wi ⬝ᵥ (N *ᵥ wj) = κ) (hκ' : wj ⬝ᵥ (N *ᵥ wi) = κ)
    (e11 : ci ⬝ᵥ (N *ᵥ wi) = -1) (e11' : wi ⬝ᵥ (N *ᵥ ci) = -1)
    (e12 : ci ⬝ᵥ (N *ᵥ wj) = 1) (e12' : wj ⬝ᵥ (N *ᵥ ci) = 1)
    (e21 : cj ⬝ᵥ (N *ᵥ wi) = 1) (e21' : wi ⬝ᵥ (N *ᵥ cj) = 1)
    (e22 : cj ⬝ᵥ (N *ᵥ wj) = ε) (e22' : wj ⬝ᵥ (N *ᵥ cj) = ε) :
    (F + (-βi) • atomMatrix ci + (-βj) • atomMatrix cj + τi • atomMatrix wi
        + τj • atomMatrix wj).det
      = F.det * (βi * βj * τi * τj
        * ((κ - 1) * (l - 1) * ((κ + 1) * (l + 1) - 2 * (1 - ε)))) := by
  have h : (F + (-βi) • atomMatrix ci + (-βj) • atomMatrix cj + τi • atomMatrix wi
        + τj • atomMatrix wj).det
      = F.det * (1 + Matrix.of ![ci, cj, wi, wj]
        * (N * (Matrix.of fun r => (![-βi, -βj, τi, τj] : Fin 4 → ℝ) r
          • (![ci, cj, wi, wj] : Fin 4 → Fin 3 → ℝ) r)ᵀ)).det :=
    det_add_four_atoms hFN ![ci, cj, wi, wj] ![-βi, -βj, τi, τj]
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin 4) (Fin 4) ℝ, M = 1 + Matrix.of ![ci, cj, wi, wj]
      * (N * (Matrix.of fun r => (![-βi, -βj, τi, τj] : Fin 4 → ℝ) r
        • (![ci, cj, wi, wj] : Fin 4 → Fin 3 → ℝ) r)ᵀ) := ⟨_, rfl⟩
  have hent : ∀ r s : Fin 4, M r s = (1 : Matrix (Fin 4) (Fin 4) ℝ) r s
      + (![-βi, -βj, τi, τj] : Fin 4 → ℝ) s
        * ((![ci, cj, wi, wj] : Fin 4 → Fin 3 → ℝ) r
          ⬝ᵥ (N *ᵥ (![ci, cj, wi, wj] : Fin 4 → Fin 3 → ℝ) s)) := fun r s => by
    rw [hM, Matrix.add_apply, of4_mul_mul_transpose_apply, mulVec_smul, dotProduct_smul,
      smul_eq_mul]
  have m00 : M 0 0 = βi := by
    rw [hent]
    simp
    linarith [hii]
  have m01 : M 0 1 = -βj * l := by
    rw [hent]
    simp [hij]
  have m02 : M 0 2 = -τi := by
    rw [hent]
    simp [e11]
  have m03 : M 0 3 = τj := by
    rw [hent]
    simp [e12]
  have m10 : M 1 0 = -βi * l := by
    rw [hent]
    simp [hji]
  have m11 : M 1 1 = βj := by
    rw [hent]
    simp
    linarith [hjj]
  have m12 : M 1 2 = τi := by
    rw [hent]
    simp [e21]
  have m13 : M 1 3 = τj * ε := by
    rw [hent]
    simp [e22]
  have m20 : M 2 0 = βi := by
    rw [hent]
    simp [e11']
  have m21 : M 2 1 = -βj := by
    rw [hent]
    simp [e21']
  have m22 : M 2 2 = -τi := by
    rw [hent]
    simp
    linarith [hwi]
  have m23 : M 2 3 = τj * κ := by
    rw [hent]
    simp [hκ]
  have m30 : M 3 0 = -βi := by
    rw [hent]
    simp [e12']
  have m31 : M 3 1 = -βj * ε := by
    rw [hent]
    simp [e22']
  have m32 : M 3 2 = τi * κ := by
    rw [hent]
    simp [hκ']
  have m33 : M 3 3 = -τj := by
    rw [hent]
    simp
    linarith [hwj]
  rw [h, ← hM, det_fin_four, m00, m01, m02, m03, m10, m11, m12, m13, m20, m21, m22, m23, m30,
    m31, m32, m33]
  ring

/-- **A PARALLEL PAIR MAKES NO POSITIVE SEMIDEFINITE GAP.**  The gap of `p`, `x` and a
multiple of `x` is not positive semidefinite.  The two atoms of `p` and `x` have a common
null vector, and the gap is negative there. -/
theorem not_posSemidef_of_parallel (p x : Fin 3 → ℝ) (r : ℝ) :
    ¬ (lightTripleGap p x (r • x)).PosSemidef := by
  intro hpsd
  have hdet : (atomMatrix p + (1 + r * r) • atomMatrix x).det = 0 := by
    simp [det_fin_three, atomMatrix, Matrix.vecMulVec_apply]
    ring
  obtain ⟨v, hv, hzero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hq : v ⬝ᵥ ((atomMatrix p + (1 + r * r) • atomMatrix x) *ᵥ v) = 0 := by
    rw [hzero, dotProduct_zero]
  rw [add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, quad_atom, quad_atom,
    smul_eq_mul] at hq
  have k := quad_nonneg hpsd v
  rw [quad_gap, smul_dotProduct, smul_eq_mul] at k
  nlinarith [dot_self_pos hv]

/-- **THE PAIR GAP OF TWO HEAVY ATOMS IS POSITIVE (CF6, section 2.9).**  The pair `u, v` has
two completions `x` and `y`, the gap of `u, x, y` is positive semidefinite, and `|u| > 1`.
Then the Gram minor `(|u|² - 1) (|v|² - 1) - (u ⬝ v)²` is positive.  If the minor is zero,
the vector `ζ = (u ⬝ v) u - (|u|² - 1) v` is orthogonal to `x` and to `y`, and the gap of
`u, x, y` has the value `-(|u|² - 1)²` at `ζ`. -/
theorem pairGap_pos {u v x y : Fin 3 → ℝ} (hu : 1 < u ⬝ᵥ u)
    (hx : IsTightGap (lightTripleGap u v x)) (hy : IsTightGap (lightTripleGap u v y))
    (hm : (lightTripleGap u x y).PosSemidef) :
    0 < (u ⬝ᵥ u - 1) * (v ⬝ᵥ v - 1) - (u ⬝ᵥ v) ^ 2 := by
  have gx := (gram_of_isTightGap hx).1
  have gy := (gram_of_isTightGap hy).1
  have hle : (u ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ u - 1) * (v ⬝ᵥ v - 1) :=
    sq_le_mul_of_forall_nonneg (A := u ⬝ᵥ u - 1) (B := u ⬝ᵥ v) (C := v ⬝ᵥ v - 1)
      fun s t => by
        have k := gx s t 0
        linarith
  rcases hle.lt_or_eq with hlt | heq
  · linarith
  · exfalso
    have hzx : (u ⬝ᵥ v) * (u ⬝ᵥ x) - (u ⬝ᵥ u - 1) * (v ⬝ᵥ x) = 0 :=
      eq_zero_of_forall_nonneg (C := x ⬝ᵥ x - 1) fun s => by
        have k := gx (u ⬝ᵥ v) (-(u ⬝ᵥ u - 1)) s
        have h0 : (u ⬝ᵥ u - 1) * (u ⬝ᵥ v) ^ 2
            = (u ⬝ᵥ u - 1) * ((u ⬝ᵥ u - 1) * (v ⬝ᵥ v - 1)) := by rw [heq]
        nlinarith
    have hzy : (u ⬝ᵥ v) * (u ⬝ᵥ y) - (u ⬝ᵥ u - 1) * (v ⬝ᵥ y) = 0 :=
      eq_zero_of_forall_nonneg (C := y ⬝ᵥ y - 1) fun s => by
        have k := gy (u ⬝ᵥ v) (-(u ⬝ᵥ u - 1)) s
        have h0 : (u ⬝ᵥ u - 1) * (u ⬝ᵥ v) ^ 2
            = (u ⬝ᵥ u - 1) * ((u ⬝ᵥ u - 1) * (v ⬝ᵥ v - 1)) := by rw [heq]
        nlinarith
    have hζ : ∀ w : Fin 3 → ℝ, w ⬝ᵥ ((u ⬝ᵥ v) • u - (u ⬝ᵥ u - 1) • v)
        = (u ⬝ᵥ v) * (w ⬝ᵥ u) - (u ⬝ᵥ u - 1) * (w ⬝ᵥ v) := fun w => by
      simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul]
    have hu' : u ⬝ᵥ ((u ⬝ᵥ v) • u - (u ⬝ᵥ u - 1) • v) = u ⬝ᵥ v := by
      rw [hζ]
      ring
    have hv' : v ⬝ᵥ ((u ⬝ᵥ v) • u - (u ⬝ᵥ u - 1) • v) = -(u ⬝ᵥ u - 1) := by
      rw [hζ, dotProduct_comm v u]
      linear_combination heq
    have hx' : x ⬝ᵥ ((u ⬝ᵥ v) • u - (u ⬝ᵥ u - 1) • v) = 0 := by
      rw [hζ, dotProduct_comm x u, dotProduct_comm x v]
      exact hzx
    have hy' : y ⬝ᵥ ((u ⬝ᵥ v) • u - (u ⬝ᵥ u - 1) • v) = 0 := by
      rw [hζ, dotProduct_comm y u, dotProduct_comm y v]
      exact hzy
    have hζζ : ((u ⬝ᵥ v) • u - (u ⬝ᵥ u - 1) • v) ⬝ᵥ ((u ⬝ᵥ v) • u - (u ⬝ᵥ u - 1) • v)
        = (u ⬝ᵥ v) ^ 2 + (u ⬝ᵥ u - 1) ^ 2 := by
      rw [sub_dotProduct, smul_dotProduct, smul_dotProduct, hu', hv', smul_eq_mul, smul_eq_mul]
      ring
    have k := quad_nonneg hm ((u ⬝ᵥ v) • u - (u ⬝ᵥ u - 1) • v)
    rw [quad_gap, hu', hx', hy', hζζ] at k
    nlinarith [mul_pos (sub_pos.mpr hu) (sub_pos.mpr hu)]

/-! ## The two completions as matrix identities -/

/-- **THE TWO COMPLETIONS (CF6, sections 2.3 and 2.4).**  The symmetric matrix `N` is a left
inverse of `F`.  The rows of `C` are a basis, the rows of `W` have the cross readings
`C N Wᵀ = D`, and `F = Cᵀ Π C - Wᵀ Y W` with invertible diagonal matrices `Π` and `Y`.  Put
`Λ = C N Cᵀ` and `K = W N Wᵀ`.  Then `Λ E K = 2 D` and `(Λ - Π⁻¹) E (K + Y⁻¹) = 2 D`.

The proof.  Write `W = αᵀ C`.  Then `Λ α = D` and `K = D α`, and `E D = 2` gives the first
identity.  The identity `N F N = N` on the rows of `C` is `Λ Π Λ - D Y D = Λ`.  The matrix
`Λ` has an inverse, and `Π Λ - α Y D = 1`.  The second identity follows after a
multiplication by `Π` on the left and by `Y` on the right. -/
theorem completions {F N C W : Matrix (Fin 3) (Fin 3) ℝ} {π y : Fin 3 → ℝ}
    (hNF : N * F = 1) (hsym : Nᵀ = N) (hC : C.det ≠ 0) (hcross : C * (N * Wᵀ) = crossD)
    (hF : F = Cᵀ * Matrix.diagonal π * C - Wᵀ * Matrix.diagonal y * W)
    (hπ : ∀ i, π i ≠ 0) (hy : ∀ j, y j ≠ 0) :
    C * (N * Cᵀ) * crossE * (W * (N * Wᵀ)) = (2 : ℝ) • crossD ∧
      (C * (N * Cᵀ) - Matrix.diagonal fun i => (π i)⁻¹) * crossE
        * (W * (N * Wᵀ) + Matrix.diagonal fun j => (y j)⁻¹) = (2 : ℝ) • crossD := by
  have hCunit : IsUnit C.det := isUnit_iff_ne_zero.mpr hC
  obtain ⟨α, hα⟩ : ∃ α : Matrix (Fin 3) (Fin 3) ℝ, α = (W * C⁻¹)ᵀ := ⟨_, rfl⟩
  have hW : W = αᵀ * C := by
    rw [hα, Matrix.transpose_transpose, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hCunit,
      Matrix.mul_one]
  have hWt : Wᵀ = Cᵀ * α := by
    rw [hW, Matrix.transpose_mul, Matrix.transpose_transpose]
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Matrix (Fin 3) (Fin 3) ℝ, Λ = C * (N * Cᵀ) := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : Matrix (Fin 3) (Fin 3) ℝ, K = W * (N * Wᵀ) := ⟨_, rfl⟩
  rw [← hΛ, ← hK]
  have hKsym : Kᵀ = K := by
    rw [hK, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hsym,
      Matrix.mul_assoc]
  have hΛα : Λ * α = crossD := by
    rw [hΛ, Matrix.mul_assoc, Matrix.mul_assoc, ← hWt, hcross]
  have hKα : K = crossD * α := by
    have h1 : K = αᵀ * crossD := by
      rw [hK, ← hcross, ← Matrix.mul_assoc αᵀ C (N * Wᵀ), ← hW]
    rw [← hKsym, h1, Matrix.transpose_mul, Matrix.transpose_transpose, crossD_transpose]
  refine ⟨?_, ?_⟩
  · rw [hKα, Matrix.mul_assoc Λ crossE, ← Matrix.mul_assoc crossE crossD α, crossE_mul_crossD,
      Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, hΛα]
  · obtain ⟨Pm, hPm⟩ : ∃ Pm : Matrix (Fin 3) (Fin 3) ℝ, Pm = Matrix.diagonal π := ⟨_, rfl⟩
    obtain ⟨Ym, hYm⟩ : ∃ Ym : Matrix (Fin 3) (Fin 3) ℝ, Ym = Matrix.diagonal y := ⟨_, rfl⟩
    obtain ⟨Pinv, hPinv⟩ : ∃ Pinv : Matrix (Fin 3) (Fin 3) ℝ,
        Pinv = Matrix.diagonal fun i => (π i)⁻¹ := ⟨_, rfl⟩
    obtain ⟨Yinv, hYinv⟩ : ∃ Yinv : Matrix (Fin 3) (Fin 3) ℝ,
        Yinv = Matrix.diagonal fun j => (y j)⁻¹ := ⟨_, rfl⟩
    rw [← hPinv, ← hYinv]
    rw [← hPm, ← hYm] at hF
    have hPP : Pm * Pinv = 1 := by
      rw [hPm, hPinv, Matrix.diagonal_mul_diagonal]
      have e : (fun i => π i * (π i)⁻¹) = fun _ => (1 : ℝ) :=
        funext fun i => mul_inv_cancel₀ (hπ i)
      rw [e, Matrix.diagonal_one]
    have hPP' : Pinv * Pm = 1 := by
      rw [hPm, hPinv, Matrix.diagonal_mul_diagonal]
      have e : (fun i => (π i)⁻¹ * π i) = fun _ => (1 : ℝ) :=
        funext fun i => inv_mul_cancel₀ (hπ i)
      rw [e, Matrix.diagonal_one]
    have hYY : Ym * Yinv = 1 := by
      rw [hYm, hYinv, Matrix.diagonal_mul_diagonal]
      have e : (fun j => y j * (y j)⁻¹) = fun _ => (1 : ℝ) :=
        funext fun j => mul_inv_cancel₀ (hy j)
      rw [e, Matrix.diagonal_one]
    have hYY' : Yinv * Ym = 1 := by
      rw [hYm, hYinv, Matrix.diagonal_mul_diagonal]
      have e : (fun j => (y j)⁻¹ * y j) = fun _ => (1 : ℝ) :=
        funext fun j => inv_mul_cancel₀ (hy j)
      rw [e, Matrix.diagonal_one]
    have hcross' : W * (N * Cᵀ) = crossD := by
      have h := congrArg Matrix.transpose hcross
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hsym,
        crossD_transpose, Matrix.mul_assoc] at h
      exact h
    have hstar : Λ * Pm * Λ - crossD * Ym * crossD = Λ := by
      calc Λ * Pm * Λ - crossD * Ym * crossD
          = C * (N * Cᵀ) * Pm * (C * (N * Cᵀ)) - C * (N * Wᵀ) * Ym * (W * (N * Cᵀ)) := by
            rw [hΛ, hcross, hcross']
        _ = C * (N * (Cᵀ * Pm * C - Wᵀ * Ym * W)) * (N * Cᵀ) := by noncomm_ring
        _ = Λ := by rw [← hF, hNF, Matrix.mul_one, hΛ]
    obtain ⟨Λi, hΛi⟩ : ∃ Λi : Matrix (Fin 3) (Fin 3) ℝ, Λi = (1 / 2 : ℝ) • (α * crossE) :=
      ⟨_, rfl⟩
    have hΛΛi : Λ * Λi = 1 := by
      rw [hΛi, Matrix.mul_smul, ← Matrix.mul_assoc, hΛα, crossD_mul_crossE, smul_smul]
      norm_num
    have hΛiΛ : Λi * Λ = 1 := mul_eq_one_comm.mp hΛΛi
    have hsharp : Pm * Λ - α * Ym * crossD = 1 := by
      have e : Λ * (Pm * Λ - α * Ym * crossD - 1) = 0 := by
        have e' : Λ * (Pm * Λ - α * Ym * crossD - 1)
            = Λ * Pm * Λ - Λ * α * Ym * crossD - Λ := by noncomm_ring
        rw [e', hΛα, hstar, sub_self]
      have h0 : Pm * Λ - α * Ym * crossD - 1 = 0 := by
        calc Pm * Λ - α * Ym * crossD - 1
            = Λi * Λ * (Pm * Λ - α * Ym * crossD - 1) := by rw [hΛiΛ, Matrix.one_mul]
          _ = Λi * (Λ * (Pm * Λ - α * Ym * crossD - 1)) := by rw [Matrix.mul_assoc]
          _ = 0 := by rw [e, Matrix.mul_zero]
      exact sub_eq_zero.mp h0
    have cancel : ∀ M M' : Matrix (Fin 3) (Fin 3) ℝ, Pm * M * Ym = Pm * M' * Ym → M = M' := by
      intro M M' h
      have e : ∀ X : Matrix (Fin 3) (Fin 3) ℝ, Pinv * (Pm * X * Ym) * Yinv = X := fun X => by
        have e' : Pinv * (Pm * X * Ym) * Yinv = Pinv * Pm * X * (Ym * Yinv) := by noncomm_ring
        rw [e', hPP', hYY, Matrix.one_mul, Matrix.mul_one]
      rw [← e M, h, e M']
    apply cancel
    have e1 : Pm * ((Λ - Pinv) * crossE * (K + Yinv)) * Ym
        = (Pm * Λ - Pm * Pinv) * crossE * (K * Ym + Yinv * Ym) := by noncomm_ring
    have e2 : Pm * Λ - 1 = α * Ym * crossD := by
      rw [← hsharp]
      noncomm_ring
    have e3 : Pm * crossD = α + α * Ym * K := by
      calc Pm * crossD = Pm * Λ * α := by rw [Matrix.mul_assoc, hΛα]
        _ = (1 + α * Ym * crossD) * α := by
            rw [← e2]
            noncomm_ring
        _ = α + α * Ym * (crossD * α) := by noncomm_ring
        _ = α + α * Ym * K := by rw [← hKα]
    rw [e1, hPP, hYY', e2, Matrix.mul_smul, Matrix.smul_mul, e3,
      Matrix.mul_assoc (α * Ym) crossD crossE, crossD_mul_crossE, Matrix.mul_smul,
      Matrix.mul_one, Matrix.smul_mul]
    congr 1
    noncomm_ring

/-- **The scalar form of a completion.**  The matrix identity `X E Z = 2 D` for two symmetric
matrices with the entries `lₖ` and `mₖ` off the diagonal gives the six completion equations
at `Aₖ = -(1 + lₖ) / 2` and `Bₖ = -(1 + mₖ) / 2`. -/
theorem isCompletion_of_matrix {l1 l2 l3 m1 m2 m3 x1 x2 x3 z1 z2 z3 : ℝ}
    (h : !![x1, l3, l2; l3, x2, l1; l2, l1, x3] * crossE
        * !![z1, m3, m2; m3, z2, m1; m2, m1, z3] = (2 : ℝ) • crossD) :
    IsCompletion (-(1 + l1) / 2) (-(1 + l2) / 2) (-(1 + l3) / 2) (-(1 + m1) / 2)
      (-(1 + m2) / 2) (-(1 + m3) / 2) x1 x2 x3 z1 z2 z3 := by
  have h00 := congrFun (congrFun h 0) 0
  have h11 := congrFun (congrFun h 1) 1
  have h22 := congrFun (congrFun h 2) 2
  have h01 := congrFun (congrFun h 0) 1
  have h12 := congrFun (congrFun h 1) 2
  have h20 := congrFun (congrFun h 2) 0
  simp [crossE, crossD, Matrix.mul_apply, Fin.sum_univ_three] at h00 h11 h22 h01 h12 h20
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination h00
  · linear_combination h11
  · linear_combination h22
  · linear_combination h01
  · linear_combination h12
  · linear_combination h20

/-- The matrix of the readings of three vectors. -/
theorem reading_matrix {N : Matrix (Fin 3) (Fin 3) ℝ} (hsym : Nᵀ = N) (c1 c2 c3 : Fin 3 → ℝ) :
    Matrix.of ![c1, c2, c3] * (N * (Matrix.of ![c1, c2, c3])ᵀ)
      = !![c1 ⬝ᵥ (N *ᵥ c1), c1 ⬝ᵥ (N *ᵥ c2), c1 ⬝ᵥ (N *ᵥ c3);
        c1 ⬝ᵥ (N *ᵥ c2), c2 ⬝ᵥ (N *ᵥ c2), c2 ⬝ᵥ (N *ᵥ c3);
        c1 ⬝ᵥ (N *ᵥ c3), c2 ⬝ᵥ (N *ᵥ c3), c3 ⬝ᵥ (N *ᵥ c3)] := by
  ext r s
  rw [of_mul_mul_transpose_apply]
  fin_cases r <;> fin_cases s <;> simp <;> exact dot_mulVec_comm hsym _ _

/-- The product `Cᵀ diag(d) C` is the sum of the atoms of the rows of `C` with the weights
`d`. -/
theorem transpose_mul_diagonal_mul (c1 c2 c3 : Fin 3 → ℝ) (d1 d2 d3 : ℝ) :
    (Matrix.of ![c1, c2, c3])ᵀ * Matrix.diagonal ![d1, d2, d3] * Matrix.of ![c1, c2, c3]
      = d1 • atomMatrix c1 + d2 • atomMatrix c2 + d3 • atomMatrix c3 := by
  ext i j
  simp [Matrix.mul_apply, Fin.sum_univ_three, atomMatrix, Matrix.vecMulVec_apply,
    Matrix.diagonal_apply]
  ring

/-- **THE COMPLEMENT OF A HEAVY ATOM HAS NO POSITIVE DETERMINANT.**  The vector `g` has
`|g| > 1`, the weights `sₚ, s_q` are not negative, `s_g < 1`, and
`1 - sₚ p pᵀ - s_q q qᵀ - s_g g gᵀ` is positive semidefinite.  Then
`det (1 - g gᵀ - sₚ p pᵀ - s_q q qᵀ) ≤ 0`.  If not, this matrix is positive definite
(`Gtz.TightFour.posDef_of_det_pos_of_add_atom`), but its value at `g` is negative. -/
theorem det_complement_nonpos {p q g : Fin 3 → ℝ} {sp sq sg : ℝ} (hg : 1 < g ⬝ᵥ g)
    (hsp : 0 ≤ sp) (hsq : 0 ≤ sq) (hsg : sg < 1)
    (hpsd : (1 - sp • atomMatrix p - sq • atomMatrix q - sg • atomMatrix g).PosSemidef) :
    (1 - atomMatrix g - sp • atomMatrix p - sq • atomMatrix q).det ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have hsymB : (1 - atomMatrix g - sp • atomMatrix p - sq • atomMatrix q)ᵀ
      = 1 - atomMatrix g - sp • atomMatrix p - sq • atomMatrix q := by
    simp only [atomMatrix, transpose_sub, transpose_smul, transpose_vecMulVec, transpose_one]
  have hP : (1 - atomMatrix g - sp • atomMatrix p - sq • atomMatrix q
      + atomMatrix (Real.sqrt (1 - sg) • g)).PosSemidef := by
    have e : 1 - atomMatrix g - sp • atomMatrix p - sq • atomMatrix q
        + atomMatrix (Real.sqrt (1 - sg) • g)
        = 1 - sp • atomMatrix p - sq • atomMatrix q - sg • atomMatrix g := by
      rw [atomMatrix_smul, Real.mul_self_sqrt (by linarith)]
      module
    rw [e]
    exact hpsd
  have hPD := posDef_of_det_pos_of_add_atom hsymB hP hpos
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp at hg
    linarith
  have hq := hPD.dotProduct_mulVec_pos hg0
  rw [star_trivial, sub_mulVec, sub_mulVec, sub_mulVec, one_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, dotProduct_sub, dotProduct_sub, dotProduct_sub, dotProduct_smul,
    dotProduct_smul, quad_atom, quad_atom, quad_atom, smul_eq_mul, smul_eq_mul] at hq
  nlinarith [mul_nonneg hsp (sq_nonneg (p ⬝ᵥ g)), mul_nonneg hsq (sq_nonneg (q ⬝ᵥ g)),
    mul_pos (by linarith : (0 : ℝ) < g ⬝ᵥ g) (by linarith : (0 : ℝ) < g ⬝ᵥ g - 1)]

/-! ## The vector form with explicit vectors -/

set_option maxHeartbeats 8000000 in
/-- **THEOREM L9M2, THE VECTOR FORM WITH A BASIS (CF6 section 4.3, repaired by VF1).**  The
three heavy atoms `h₁, h₂, h₃` are a basis, and `xⱼ` is the light atom of the partner `hⱼ`.
The nine triples `hᵢ, hⱼ, x` are tight, the gap of `h₁, h₂, h₃` is not positive semidefinite,
the matching triples of `h₂` and `h₃` are tight, and the matching triple of `h₁` is not above
the level.  The Parseval identity holds with weights `0 < sᵢ < 1` on the heavy atoms and
`0 < rⱼ` on the light atoms.  Then the weight sum is above one.  Real-only. -/
theorem one_lt_weight_sum_of_basis {h1 h2 h3 x1 x2 x3 : Fin 3 → ℝ} {s1 s2 s3 r1 r2 r3 : ℝ}
    (hs1 : 0 < s1) (hs2 : 0 < s2) (hs3 : 0 < s3) (hs1' : s1 < 1) (hs2' : s2 < 1)
    (hs3' : s3 < 1) (hr1 : 0 < r1) (hr2 : 0 < r2) (hr3 : 0 < r3)
    (hpars : s1 • atomMatrix h1 + s2 • atomMatrix h2 + s3 • atomMatrix h3 + r1 • atomMatrix x1
      + r2 • atomMatrix x2 + r3 • atomMatrix x3 = 1)
    (hh1 : 1 < h1 ⬝ᵥ h1) (hh2 : 1 < h2 ⬝ᵥ h2) (hh3 : 1 < h3 ⬝ᵥ h3)
    (hx1 : x1 ≠ 0) (hx2 : x2 ≠ 0) (hx3 : x3 ≠ 0) (hbasis : h1 ⬝ᵥ (h2 ⨯₃ h3) ≠ 0)
    (t12a : IsTightGap (lightTripleGap h1 h2 x1)) (t12b : IsTightGap (lightTripleGap h1 h2 x2))
    (t12c : IsTightGap (lightTripleGap h1 h2 x3))
    (t13a : IsTightGap (lightTripleGap h1 h3 x1)) (t13b : IsTightGap (lightTripleGap h1 h3 x2))
    (t13c : IsTightGap (lightTripleGap h1 h3 x3))
    (t23a : IsTightGap (lightTripleGap h2 h3 x1)) (t23b : IsTightGap (lightTripleGap h2 h3 x2))
    (t23c : IsTightGap (lightTripleGap h2 h3 x3))
    (hH : ¬ (lightTripleGap h1 h2 h3).PosSemidef)
    (hm2 : IsTightGap (lightTripleGap h2 x1 x3)) (hm3 : IsTightGap (lightTripleGap h3 x1 x2))
    (hm1 : ¬ (lightTripleGap h1 x2 x3).PosDef) :
    1 < s1 + s2 + s3 + r1 + r2 + r3 := by
  -- the form of the three heavy atoms and its inverse
  obtain ⟨F, hF⟩ : ∃ F : Matrix (Fin 3) (Fin 3) ℝ, F = lightTripleGap h1 h2 h3 := ⟨_, rfl⟩
  have hFdef : F = atomMatrix h1 + atomMatrix h2 + atomMatrix h3 - 1 := hF
  have hdet : F.det < 0 := by
    rw [hF]
    exact (not_posSemidef_iff_det_neg_of_covered t12a t13a t23a).mp hH
  have hunit : IsUnit F.det := isUnit_iff_ne_zero.mpr hdet.ne
  obtain ⟨N, hN⟩ : ∃ N : Matrix (Fin 3) (Fin 3) ℝ, N = F⁻¹ := ⟨_, rfl⟩
  have hFN : F * N = 1 := by
    rw [hN]
    exact Matrix.mul_nonsing_inv F hunit
  have hNF : N * F = 1 := by
    rw [hN]
    exact Matrix.nonsing_inv_mul F hunit
  have hsym : Nᵀ = N := by
    rw [hN, Matrix.transpose_nonsing_inv, hF, gap_transpose]
  have hdetN : N.det < 0 := by
    have h := congrArg Matrix.det hFN
    rw [det_mul, det_one] at h
    by_contra hc
    push Not at hc
    linarith [mul_nonneg (neg_nonneg.mpr hdet.le) hc]
  -- the pair gaps
  have Δ23 : 0 < (h2 ⬝ᵥ h2 - 1) * (h3 ⬝ᵥ h3 - 1) - (h2 ⬝ᵥ h3) ^ 2 :=
    pairGap_pos hh2 t23a t23c hm2.1
  have Δ12 : 0 < (h2 ⬝ᵥ h2 - 1) * (h1 ⬝ᵥ h1 - 1) - (h2 ⬝ᵥ h1) ^ 2 :=
    pairGap_pos hh2 (by rw [gap_swap]; exact t12a) (by rw [gap_swap]; exact t12c) hm2.1
  have Δ13 : 0 < (h3 ⬝ᵥ h3 - 1) * (h1 ⬝ᵥ h1 - 1) - (h3 ⬝ᵥ h1) ^ 2 :=
    pairGap_pos hh3 (by rw [gap_swap]; exact t13a) (by rw [gap_swap]; exact t13b) hm3.1
  rw [dotProduct_comm h2 h1] at Δ12
  rw [dotProduct_comm h3 h1] at Δ13
  -- the numbers β
  obtain ⟨β1, hβ1⟩ : ∃ β : ℝ, β = 1 - h1 ⬝ᵥ (N *ᵥ h1) := ⟨_, rfl⟩
  obtain ⟨β2, hβ2⟩ : ∃ β : ℝ, β = 1 - h2 ⬝ᵥ (N *ᵥ h2) := ⟨_, rfl⟩
  obtain ⟨β3, hβ3⟩ : ∃ β : ℝ, β = 1 - h3 ⬝ᵥ (N *ᵥ h3) := ⟨_, rfl⟩
  have hβ1pos : 0 < β1 := by
    have e := N1037.det_sub_atom_of_mul hFN h1
    have e' : F - atomMatrix h1 = atomMatrix h2 + atomMatrix h3 - 1 := by
      rw [hFdef]
      abel
    rw [e', det_pair_atoms, ← hβ1] at e
    exact pos_of_neg_mul_neg hdet (by rw [← e]; linarith)
  have hβ2pos : 0 < β2 := by
    have e := N1037.det_sub_atom_of_mul hFN h2
    have e' : F - atomMatrix h2 = atomMatrix h1 + atomMatrix h3 - 1 := by
      rw [hFdef]
      abel
    rw [e', det_pair_atoms, ← hβ2] at e
    exact pos_of_neg_mul_neg hdet (by rw [← e]; linarith)
  have hβ3pos : 0 < β3 := by
    have e := N1037.det_sub_atom_of_mul hFN h3
    have e' : F - atomMatrix h3 = atomMatrix h1 + atomMatrix h2 - 1 := by
      rw [hFdef]
      abel
    rw [e', det_pair_atoms, ← hβ3] at e
    exact pos_of_neg_mul_neg hdet (by rw [← e]; linarith)
  -- the numbers τ and the squares of the cross readings
  obtain ⟨τ1, hτ1⟩ : ∃ τ : ℝ, τ = -1 - x1 ⬝ᵥ (N *ᵥ x1) := ⟨_, rfl⟩
  obtain ⟨τ2, hτ2⟩ : ∃ τ : ℝ, τ = -1 - x2 ⬝ᵥ (N *ᵥ x2) := ⟨_, rfl⟩
  obtain ⟨τ3, hτ3⟩ : ∃ τ : ℝ, τ = -1 - x3 ⬝ᵥ (N *ᵥ x3) := ⟨_, rfl⟩
  have cross : ∀ {p x : Fin 3 → ℝ}, (F - atomMatrix p + atomMatrix x).det = 0 →
      (p ⬝ᵥ (N *ᵥ x)) ^ 2 = (1 - p ⬝ᵥ (N *ᵥ p)) * (-1 - x ⬝ᵥ (N *ᵥ x)) := fun {p x} h0 => by
    have e := N1037.det_sub_add_atom hFN hsym p x
    rw [h0] at e
    have e' := (mul_eq_zero.mp e.symm).resolve_left hdet.ne
    linear_combination e'
  have n11 : (h1 ⬝ᵥ (N *ᵥ x1)) ^ 2 = β1 * τ1 := by
    rw [hβ1, hτ1]
    exact cross (by rw [hF, gap_replace_first]; exact t23a.2)
  have n12 : (h1 ⬝ᵥ (N *ᵥ x2)) ^ 2 = β1 * τ2 := by
    rw [hβ1, hτ2]
    exact cross (by rw [hF, gap_replace_first]; exact t23b.2)
  have n13 : (h1 ⬝ᵥ (N *ᵥ x3)) ^ 2 = β1 * τ3 := by
    rw [hβ1, hτ3]
    exact cross (by rw [hF, gap_replace_first]; exact t23c.2)
  have n21 : (h2 ⬝ᵥ (N *ᵥ x1)) ^ 2 = β2 * τ1 := by
    rw [hβ2, hτ1]
    exact cross (by rw [hF, gap_replace_second]; exact t13a.2)
  have n22 : (h2 ⬝ᵥ (N *ᵥ x2)) ^ 2 = β2 * τ2 := by
    rw [hβ2, hτ2]
    exact cross (by rw [hF, gap_replace_second]; exact t13b.2)
  have n23 : (h2 ⬝ᵥ (N *ᵥ x3)) ^ 2 = β2 * τ3 := by
    rw [hβ2, hτ3]
    exact cross (by rw [hF, gap_replace_second]; exact t13c.2)
  have n31 : (h3 ⬝ᵥ (N *ᵥ x1)) ^ 2 = β3 * τ1 := by
    rw [hβ3, hτ1]
    exact cross (by rw [hF, gap_replace_third]; exact t12a.2)
  have n32 : (h3 ⬝ᵥ (N *ᵥ x2)) ^ 2 = β3 * τ2 := by
    rw [hβ3, hτ2]
    exact cross (by rw [hF, gap_replace_third]; exact t12b.2)
  have n33 : (h3 ⬝ᵥ (N *ᵥ x3)) ^ 2 = β3 * τ3 := by
    rw [hβ3, hτ3]
    exact cross (by rw [hF, gap_replace_third]; exact t12c.2)
  have hτpos : ∀ {x : Fin 3 → ℝ} {τ : ℝ}, x ≠ 0 → (h1 ⬝ᵥ (N *ᵥ x)) ^ 2 = β1 * τ →
      (h2 ⬝ᵥ (N *ᵥ x)) ^ 2 = β2 * τ → (h3 ⬝ᵥ (N *ᵥ x)) ^ 2 = β3 * τ → 0 < τ := by
    intro x τ hx0 e1 e2 e3
    have hnn : 0 ≤ τ := by
      by_contra hc
      push Not at hc
      linarith [sq_nonneg (h1 ⬝ᵥ (N *ᵥ x)), mul_pos hβ1pos (neg_pos.mpr hc)]
    rcases hnn.lt_or_eq with hpos | hzero
    · exact hpos
    · exfalso
      subst hzero
      rw [mul_zero] at e1 e2 e3
      have z1 := pow_eq_zero_iff two_ne_zero |>.mp e1
      have z2 := pow_eq_zero_iff two_ne_zero |>.mp e2
      have z3 := pow_eq_zero_iff two_ne_zero |>.mp e3
      have hNx : N *ᵥ x = 0 := eq_zero_of_orthogonal_frame hbasis
        (by rw [dotProduct_comm]; exact z1) (by rw [dotProduct_comm]; exact z2)
        (by rw [dotProduct_comm]; exact z3)
      apply hx0
      have h := congrArg (fun v => F *ᵥ v) hNx
      simp only [mulVec_mulVec, hFN, one_mulVec, mulVec_zero] at h
      exact h
  have hτ1pos : 0 < τ1 := hτpos hx1 n11 n21 n31
  have hτ2pos : 0 < τ2 := hτpos hx2 n12 n22 n32
  have hτ3pos : 0 < τ3 := hτpos hx3 n13 n23 n33
  -- the root step for the heavy atoms
  have root12 : β1 * β2 < (h1 ⬝ᵥ (N *ᵥ h2)) ^ 2 := by
    have e := N1037.det_sub_two_atoms hFN hsym h1 h2
    have e' : F - atomMatrix h1 - atomMatrix h2 = atomMatrix h3 - 1 := by
      rw [hFdef]
      abel
    rw [e', N1037.det_atom_sub_one, ← hβ1, ← hβ2] at e
    have h := neg_of_neg_mul_pos hdet (by rw [← e]; linarith)
    linarith
  have root13 : β1 * β3 < (h1 ⬝ᵥ (N *ᵥ h3)) ^ 2 := by
    have e := N1037.det_sub_two_atoms hFN hsym h1 h3
    have e' : F - atomMatrix h1 - atomMatrix h3 = atomMatrix h2 - 1 := by
      rw [hFdef]
      abel
    rw [e', N1037.det_atom_sub_one, ← hβ1, ← hβ3] at e
    have h := neg_of_neg_mul_pos hdet (by rw [← e]; linarith)
    linarith
  have root23 : β2 * β3 < (h2 ⬝ᵥ (N *ᵥ h3)) ^ 2 := by
    have e := N1037.det_sub_two_atoms hFN hsym h2 h3
    have e' : F - atomMatrix h2 - atomMatrix h3 = atomMatrix h1 - 1 := by
      rw [hFdef]
      abel
    rw [e', N1037.det_atom_sub_one, ← hβ2, ← hβ3] at e
    have h := neg_of_neg_mul_pos hdet (by rw [← e]; linarith)
    linarith
  -- the reverse Cauchy-Schwarz inequality for the light atoms
  have rev12 : x1 ⬝ᵥ (N *ᵥ x1) * (x2 ⬝ᵥ (N *ᵥ x2)) ≤ (x1 ⬝ᵥ (N *ᵥ x2)) ^ 2 :=
    reading_sq_ge hFN hsym hdet (by rw [hF]; exact cross_form_nonneg t12a.1 x2)
  have rev13 : x1 ⬝ᵥ (N *ᵥ x1) * (x3 ⬝ᵥ (N *ᵥ x3)) ≤ (x1 ⬝ᵥ (N *ᵥ x3)) ^ 2 :=
    reading_sq_ge hFN hsym hdet (by rw [hF]; exact cross_form_nonneg t12a.1 x3)
  have rev23 : x2 ⬝ᵥ (N *ᵥ x2) * (x3 ⬝ᵥ (N *ᵥ x3)) ≤ (x2 ⬝ᵥ (N *ᵥ x3)) ^ 2 :=
    reading_sq_ge hFN hsym hdet (by rw [hF]; exact cross_form_nonneg t12b.1 x3)
  -- the gauge
  obtain ⟨κ1, κ2, κ3, μ1, μ2, μ3, hκ1, hκ2, hκ3, hμ1, hμ2, hμ3, c11, c12, c13, c21, c31⟩ :=
    exists_gauge hβ1pos hβ2pos hβ3pos hτ1pos hτ2pos hτ3pos n11 n12 n13 n21 n31
  have hκ1ne : κ1 ≠ 0 := by
    rintro rfl
    simp at hκ1
  have hκ2ne : κ2 ≠ 0 := by
    rintro rfl
    simp at hκ2
  have hκ3ne : κ3 ≠ 0 := by
    rintro rfl
    simp at hκ3
  have hμ1ne : μ1 ≠ 0 := by
    rintro rfl
    simp at hμ1
  have hμ2ne : μ2 ≠ 0 := by
    rintro rfl
    simp at hμ2
  have hμ3ne : μ3 ≠ 0 := by
    rintro rfl
    simp at hμ3
  obtain ⟨c1, hc1⟩ : ∃ c : Fin 3 → ℝ, c = κ1 • h1 := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ c : Fin 3 → ℝ, c = κ2 • h2 := ⟨_, rfl⟩
  obtain ⟨c3, hc3⟩ : ∃ c : Fin 3 → ℝ, c = κ3 • h3 := ⟨_, rfl⟩
  obtain ⟨w1, hw1⟩ : ∃ w : Fin 3 → ℝ, w = μ1 • x1 := ⟨_, rfl⟩
  obtain ⟨w2, hw2⟩ : ∃ w : Fin 3 → ℝ, w = μ2 • x2 := ⟨_, rfl⟩
  obtain ⟨w3, hw3⟩ : ∃ w : Fin 3 → ℝ, w = μ3 • x3 := ⟨_, rfl⟩
  have hcbasis : c1 ⬝ᵥ (c2 ⨯₃ c3) ≠ 0 := by
    rw [hc1, hc2, hc3, triple_smul]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hκ1ne hκ2ne) hκ3ne) hbasis
  -- the atoms of the scaled vectors
  have ha1 : β1 • atomMatrix c1 = atomMatrix h1 := by
    rw [hc1, atomMatrix_smul, smul_smul, show β1 * (κ1 * κ1) = 1 by linear_combination hκ1,
      one_smul]
  have ha2 : β2 • atomMatrix c2 = atomMatrix h2 := by
    rw [hc2, atomMatrix_smul, smul_smul, show β2 * (κ2 * κ2) = 1 by linear_combination hκ2,
      one_smul]
  have ha3 : β3 • atomMatrix c3 = atomMatrix h3 := by
    rw [hc3, atomMatrix_smul, smul_smul, show β3 * (κ3 * κ3) = 1 by linear_combination hκ3,
      one_smul]
  have hb1 : τ1 • atomMatrix w1 = atomMatrix x1 := by
    rw [hw1, atomMatrix_smul, smul_smul, show τ1 * (μ1 * μ1) = 1 by linear_combination hμ1,
      one_smul]
  have hb2 : τ2 • atomMatrix w2 = atomMatrix x2 := by
    rw [hw2, atomMatrix_smul, smul_smul, show τ2 * (μ2 * μ2) = 1 by linear_combination hμ2,
      one_smul]
  have hb3 : τ3 • atomMatrix w3 = atomMatrix x3 := by
    rw [hw3, atomMatrix_smul, smul_smul, show τ3 * (μ3 * μ3) = 1 by linear_combination hμ3,
      one_smul]
  -- the diagonal readings
  have hlam1 : β1 * (c1 ⬝ᵥ (N *ᵥ c1)) = 1 - β1 := by
    rw [hc1, smul_reading]
    linear_combination (h1 ⬝ᵥ (N *ᵥ h1)) * hκ1 + hβ1
  have hlam2 : β2 * (c2 ⬝ᵥ (N *ᵥ c2)) = 1 - β2 := by
    rw [hc2, smul_reading]
    linear_combination (h2 ⬝ᵥ (N *ᵥ h2)) * hκ2 + hβ2
  have hlam3 : β3 * (c3 ⬝ᵥ (N *ᵥ c3)) = 1 - β3 := by
    rw [hc3, smul_reading]
    linear_combination (h3 ⬝ᵥ (N *ᵥ h3)) * hκ3 + hβ3
  have hnu1 : τ1 * (w1 ⬝ᵥ (N *ᵥ w1)) = -(1 + τ1) := by
    rw [hw1, smul_reading]
    linear_combination (x1 ⬝ᵥ (N *ᵥ x1)) * hμ1 + hτ1
  have hnu2 : τ2 * (w2 ⬝ᵥ (N *ᵥ w2)) = -(1 + τ2) := by
    rw [hw2, smul_reading]
    linear_combination (x2 ⬝ᵥ (N *ᵥ x2)) * hμ2 + hτ2
  have hnu3 : τ3 * (w3 ⬝ᵥ (N *ᵥ w3)) = -(1 + τ3) := by
    rw [hw3, smul_reading]
    linear_combination (x3 ⬝ᵥ (N *ᵥ x3)) * hμ3 + hτ3
  -- the cross readings of the first row and of the first column
  have e11 : c1 ⬝ᵥ (N *ᵥ w1) = -1 := by
    rw [hc1, hw1, smul_reading]
    exact c11
  have e12 : c1 ⬝ᵥ (N *ᵥ w2) = 1 := by
    rw [hc1, hw2, smul_reading]
    exact c12
  have e13 : c1 ⬝ᵥ (N *ᵥ w3) = 1 := by
    rw [hc1, hw3, smul_reading]
    exact c13
  have e21 : c2 ⬝ᵥ (N *ᵥ w1) = 1 := by
    rw [hc2, hw1, smul_reading]
    exact c21
  have e31 : c3 ⬝ᵥ (N *ᵥ w1) = 1 := by
    rw [hc3, hw1, smul_reading]
    exact c31
  -- the four other cross readings have the square one
  have q22 : (c2 ⬝ᵥ (N *ᵥ w2)) ^ 2 = 1 := by
    rw [hc2, hw2, smul_reading]
    exact sq_cross_eq_one hκ2 hμ2 n22
  have q23 : (c2 ⬝ᵥ (N *ᵥ w3)) ^ 2 = 1 := by
    rw [hc2, hw3, smul_reading]
    exact sq_cross_eq_one hκ2 hμ3 n23
  have q32 : (c3 ⬝ᵥ (N *ᵥ w2)) ^ 2 = 1 := by
    rw [hc3, hw2, smul_reading]
    exact sq_cross_eq_one hκ3 hμ2 n32
  have q33 : (c3 ⬝ᵥ (N *ᵥ w3)) ^ 2 = 1 := by
    rw [hc3, hw3, smul_reading]
    exact sq_cross_eq_one hκ3 hμ3 n33
  -- the readings of the pairs: the root step
  have hl3 : 1 < (c1 ⬝ᵥ (N *ᵥ c2)) ^ 2 := by
    rw [hc1, hc2, smul_reading]
    exact one_lt_sq_scaled hκ1 hκ2 hκ1ne hκ2ne root12
  have hl2 : 1 < (c1 ⬝ᵥ (N *ᵥ c3)) ^ 2 := by
    rw [hc1, hc3, smul_reading]
    exact one_lt_sq_scaled hκ1 hκ3 hκ1ne hκ3ne root13
  have hl1 : 1 < (c2 ⬝ᵥ (N *ᵥ c3)) ^ 2 := by
    rw [hc2, hc3, smul_reading]
    exact one_lt_sq_scaled hκ2 hκ3 hκ2ne hκ3ne root23
  have hm3sq : 1 < (w1 ⬝ᵥ (N *ᵥ w2)) ^ 2 := by
    rw [hw1, hw2, smul_reading]
    exact one_lt_sq_scaled hμ1 hμ2 hμ1ne hμ2ne (prod_lt_of_rev hτ1 hτ2 hτ1pos hτ2pos rev12)
  have hm2sq : 1 < (w1 ⬝ᵥ (N *ᵥ w3)) ^ 2 := by
    rw [hw1, hw3, smul_reading]
    exact one_lt_sq_scaled hμ1 hμ3 hμ1ne hμ3ne (prod_lt_of_rev hτ1 hτ3 hτ1pos hτ3pos rev13)
  have hm1sq : 1 < (w2 ⬝ᵥ (N *ᵥ w3)) ^ 2 := by
    rw [hw2, hw3, smul_reading]
    exact one_lt_sq_scaled hμ2 hμ3 hμ2ne hμ3ne (prod_lt_of_rev hτ2 hτ3 hτ2pos hτ3pos rev23)
  -- names for the readings
  have sw := fun a b : Fin 3 → ℝ => dot_mulVec_comm hsym a b
  obtain ⟨l1, hl1def⟩ : ∃ l : ℝ, c2 ⬝ᵥ (N *ᵥ c3) = l := ⟨_, rfl⟩
  obtain ⟨l2, hl2def⟩ : ∃ l : ℝ, c1 ⬝ᵥ (N *ᵥ c3) = l := ⟨_, rfl⟩
  obtain ⟨l3, hl3def⟩ : ∃ l : ℝ, c1 ⬝ᵥ (N *ᵥ c2) = l := ⟨_, rfl⟩
  obtain ⟨m1, hm1def⟩ : ∃ m : ℝ, w2 ⬝ᵥ (N *ᵥ w3) = m := ⟨_, rfl⟩
  obtain ⟨m2, hm2def⟩ : ∃ m : ℝ, w1 ⬝ᵥ (N *ᵥ w3) = m := ⟨_, rfl⟩
  obtain ⟨m3, hm3def⟩ : ∃ m : ℝ, w1 ⬝ᵥ (N *ᵥ w2) = m := ⟨_, rfl⟩
  obtain ⟨lam1, hlam1def⟩ : ∃ t : ℝ, c1 ⬝ᵥ (N *ᵥ c1) = t := ⟨_, rfl⟩
  obtain ⟨lam2, hlam2def⟩ : ∃ t : ℝ, c2 ⬝ᵥ (N *ᵥ c2) = t := ⟨_, rfl⟩
  obtain ⟨lam3, hlam3def⟩ : ∃ t : ℝ, c3 ⬝ᵥ (N *ᵥ c3) = t := ⟨_, rfl⟩
  obtain ⟨nu1, hnu1def⟩ : ∃ t : ℝ, w1 ⬝ᵥ (N *ᵥ w1) = t := ⟨_, rfl⟩
  obtain ⟨nu2, hnu2def⟩ : ∃ t : ℝ, w2 ⬝ᵥ (N *ᵥ w2) = t := ⟨_, rfl⟩
  obtain ⟨nu3, hnu3def⟩ : ∃ t : ℝ, w3 ⬝ᵥ (N *ᵥ w3) = t := ⟨_, rfl⟩
  obtain ⟨ε22, hε22⟩ : ∃ ε : ℝ, c2 ⬝ᵥ (N *ᵥ w2) = ε := ⟨_, rfl⟩
  obtain ⟨ε23, hε23⟩ : ∃ ε : ℝ, c2 ⬝ᵥ (N *ᵥ w3) = ε := ⟨_, rfl⟩
  obtain ⟨ε32, hε32⟩ : ∃ ε : ℝ, c3 ⬝ᵥ (N *ᵥ w2) = ε := ⟨_, rfl⟩
  obtain ⟨ε33, hε33⟩ : ∃ ε : ℝ, c3 ⬝ᵥ (N *ᵥ w3) = ε := ⟨_, rfl⟩
  rw [hl1def] at hl1
  rw [hl2def] at hl2
  rw [hl3def] at hl3
  rw [hm1def] at hm1sq
  rw [hm2def] at hm2sq
  rw [hm3def] at hm3sq
  rw [hε22] at q22
  rw [hε23] at q23
  rw [hε32] at q32
  rw [hε33] at q33
  have hlam1s : β1 * lam1 = 1 - β1 := by
    rw [← hlam1def]
    exact hlam1
  have hlam2s : β2 * lam2 = 1 - β2 := by
    rw [← hlam2def]
    exact hlam2
  have hlam3s : β3 * lam3 = 1 - β3 := by
    rw [← hlam3def]
    exact hlam3
  have hnu1s : τ1 * nu1 = -(1 + τ1) := by
    rw [← hnu1def]
    exact hnu1
  have hnu2s : τ2 * nu2 = -(1 + τ2) := by
    rw [← hnu2def]
    exact hnu2
  have hnu3s : τ3 * nu3 = -(1 + τ3) := by
    rw [← hnu3def]
    exact hnu3
  -- the tight matching triple of h₂: the rows c₁, c₃ and the columns w₁, w₃
  have gap2 : F + (-β1) • atomMatrix c1 + (-β3) • atomMatrix c3 + τ1 • atomMatrix w1
      + τ3 • atomMatrix w3 = lightTripleGap h2 x1 x3 := by
    rw [neg_smul, neg_smul, ha1, ha3, hb1, hb3, hFdef]
    simp only [lightTripleGap]
    abel
  have det2 := det_matching hFN hlam1 hlam3 hnu1 hnu3 hl2def ((sw c3 c1).trans hl2def) hm2def
    ((sw w3 w1).trans hm2def) e11 ((sw w1 c1).trans e11) e13 ((sw w3 c1).trans e13) e31
    ((sw w1 c3).trans e31) hε33 ((sw w3 c3).trans hε33)
  rw [gap2, hm2.2] at det2
  have hm2ne : m2 - 1 ≠ 0 := fun h => by
    have h1 : m2 = 1 := by linarith
    rw [h1] at hm2sq
    norm_num at hm2sq
  have hl2ne : l2 - 1 ≠ 0 := fun h => by
    have h1 : l2 = 1 := by linarith
    rw [h1] at hl2
    norm_num at hl2
  have hfac2 : (m2 + 1) * (l2 + 1) = 2 * (1 - ε33) := by
    have hpos : β1 * β3 * τ1 * τ3 ≠ 0 := by positivity
    have h := (mul_eq_zero.mp det2.symm).resolve_left hdet.ne
    have h' := (mul_eq_zero.mp h).resolve_left hpos
    have h'' := (mul_eq_zero.mp h').resolve_left (mul_ne_zero hm2ne hl2ne)
    linarith
  have hε33v : ε33 = -1 := by
    have hcases : (ε33 - 1) * (ε33 + 1) = 0 := by linear_combination q33
    rcases mul_eq_zero.mp hcases with h | h
    · exfalso
      have h1 : ε33 = 1 := by linarith
      rw [h1] at hfac2
      have h0 : (m2 + 1) * (l2 + 1) = 0 := by linarith
      rcases mul_eq_zero.mp h0 with h2 | h2
      · have h3 : m2 = -1 := by linarith
        rw [h3] at hm2sq
        norm_num at hm2sq
      · have h3 : l2 = -1 := by linarith
        rw [h3] at hl2
        norm_num at hl2
    · linarith
  have hfac2' : (m2 + 1) * (l2 + 1) = 4 := by
    rw [hfac2, hε33v]
    norm_num
  obtain ⟨hl2neg, hm2neg⟩ := lt_neg_one_of_matching hl2 hm2sq hfac2'
  -- the tight matching triple of h₃: the rows c₁, c₂ and the columns w₁, w₂
  have gap3 : F + (-β1) • atomMatrix c1 + (-β2) • atomMatrix c2 + τ1 • atomMatrix w1
      + τ2 • atomMatrix w2 = lightTripleGap h3 x1 x2 := by
    rw [neg_smul, neg_smul, ha1, ha2, hb1, hb2, hFdef]
    simp only [lightTripleGap]
    abel
  have det3 := det_matching hFN hlam1 hlam2 hnu1 hnu2 hl3def ((sw c2 c1).trans hl3def) hm3def
    ((sw w2 w1).trans hm3def) e11 ((sw w1 c1).trans e11) e12 ((sw w2 c1).trans e12) e21
    ((sw w1 c2).trans e21) hε22 ((sw w2 c2).trans hε22)
  rw [gap3, hm3.2] at det3
  have hm3ne : m3 - 1 ≠ 0 := fun h => by
    have h1 : m3 = 1 := by linarith
    rw [h1] at hm3sq
    norm_num at hm3sq
  have hl3ne : l3 - 1 ≠ 0 := fun h => by
    have h1 : l3 = 1 := by linarith
    rw [h1] at hl3
    norm_num at hl3
  have hfac3 : (m3 + 1) * (l3 + 1) = 2 * (1 - ε22) := by
    have hpos : β1 * β2 * τ1 * τ2 ≠ 0 := by positivity
    have h := (mul_eq_zero.mp det3.symm).resolve_left hdet.ne
    have h' := (mul_eq_zero.mp h).resolve_left hpos
    have h'' := (mul_eq_zero.mp h').resolve_left (mul_ne_zero hm3ne hl3ne)
    linarith
  have hε22v : ε22 = -1 := by
    have hcases : (ε22 - 1) * (ε22 + 1) = 0 := by linear_combination q22
    rcases mul_eq_zero.mp hcases with h | h
    · exfalso
      have h1 : ε22 = 1 := by linarith
      rw [h1] at hfac3
      have h0 : (m3 + 1) * (l3 + 1) = 0 := by linarith
      rcases mul_eq_zero.mp h0 with h2 | h2
      · have h3 : m3 = -1 := by linarith
        rw [h3] at hm3sq
        norm_num at hm3sq
      · have h3 : l3 = -1 := by linarith
        rw [h3] at hl3
        norm_num at hl3
    · linarith
  have hfac3' : (m3 + 1) * (l3 + 1) = 4 := by
    rw [hfac3, hε22v]
    norm_num
  obtain ⟨hl3neg, hm3neg⟩ := lt_neg_one_of_matching hl3 hm3sq hfac3'
  -- the two other cross readings: a parallel pair of light atoms is not possible
  have hε23v : ε23 = 1 := by
    have hcases : (ε23 - 1) * (ε23 + 1) = 0 := by linear_combination q23
    rcases mul_eq_zero.mp hcases with h | h
    · linarith
    · exfalso
      have hε : ε23 = -1 := by linarith
      have hNv : N *ᵥ (w1 + w3) = 0 := by
        refine eq_zero_of_orthogonal_frame hcbasis ?_ ?_ ?_
        · rw [dotProduct_comm, mulVec_add, dotProduct_add, e11, e13]
          norm_num
        · rw [dotProduct_comm, mulVec_add, dotProduct_add, e21, hε23, hε]
          norm_num
        · rw [dotProduct_comm, mulVec_add, dotProduct_add, e31, hε33, hε33v]
          norm_num
      have hv : w1 + w3 = 0 := by
        have h' := congrArg (fun v => F *ᵥ v) hNv
        simp only [mulVec_mulVec, hFN, one_mulVec, mulVec_zero] at h'
        exact h'
      rw [hw1, hw3] at hv
      have hx3eq := eq_smul_of_comb_eq_zero hμ3ne hv
      rw [hx3eq] at hm2
      exact not_posSemidef_of_parallel h2 x1 _ hm2.1
  have hε32v : ε32 = 1 := by
    have hcases : (ε32 - 1) * (ε32 + 1) = 0 := by linear_combination q32
    rcases mul_eq_zero.mp hcases with h | h
    · linarith
    · exfalso
      have hε : ε32 = -1 := by linarith
      have hNv : N *ᵥ (w1 + w2) = 0 := by
        refine eq_zero_of_orthogonal_frame hcbasis ?_ ?_ ?_
        · rw [dotProduct_comm, mulVec_add, dotProduct_add, e11, e12]
          norm_num
        · rw [dotProduct_comm, mulVec_add, dotProduct_add, e21, hε22, hε22v]
          norm_num
        · rw [dotProduct_comm, mulVec_add, dotProduct_add, e31, hε32, hε]
          norm_num
      have hv : w1 + w2 = 0 := by
        have h' := congrArg (fun v => F *ᵥ v) hNv
        simp only [mulVec_mulVec, hFN, one_mulVec, mulVec_zero] at h'
        exact h'
      rw [hw1, hw2] at hv
      have hx2eq := eq_smul_of_comb_eq_zero hμ2ne hv
      rw [hx2eq] at hm3
      exact not_posSemidef_of_parallel h3 x1 _ hm3.1
  -- the matching triple of h₁: the rows c₂, c₃ and the columns w₂, w₃
  have gap1 : F + (-β2) • atomMatrix c2 + (-β3) • atomMatrix c3 + τ2 • atomMatrix w2
      + τ3 • atomMatrix w3 = lightTripleGap h1 x2 x3 := by
    rw [neg_smul, neg_smul, ha2, ha3, hb2, hb3, hFdef]
    simp only [lightTripleGap]
    abel
  have det1 := det_matching hFN hlam2 hlam3 hnu2 hnu3 hl1def ((sw c3 c2).trans hl1def) hm1def
    ((sw w3 w2).trans hm1def) (hε22.trans hε22v) ((sw w2 c2).trans (hε22.trans hε22v))
    (hε23.trans hε23v) ((sw w3 c2).trans (hε23.trans hε23v)) (hε32.trans hε32v)
    ((sw w2 c3).trans (hε32.trans hε32v)) hε33 ((sw w3 c3).trans hε33)
  rw [gap1] at det1
  have hdet1 : (lightTripleGap h1 x2 x3).det ≤ 0 := by
    by_contra hc
    push Not at hc
    apply hm1
    refine posDef_of_det_pos_of_add_atom (gap_transpose h1 x2 x3) (a := h2) ?_ hc
    have e : lightTripleGap h1 x2 x3 + atomMatrix h2
        = lightTripleGap h1 h2 x2 + atomMatrix x3 := by
      simp only [lightTripleGap]
      abel
    rw [e]
    exact t12b.1.add (posSemidef_atomMatrix x3)
  have hE : 0 ≤ (m1 - 1) * (l1 - 1) * ((m1 + 1) * (l1 + 1) - 2 * (1 - ε33)) := by
    have h := nonneg_of_neg_mul_nonpos hdet (by rw [← det1]; exact hdet1)
    exact nonneg_of_mul_nonneg_right h (by positivity)
  rw [hε33v] at hE
  -- the light side: the reading m₁ is less than -1
  have hnu1neg : nu1 < 0 := by
    by_contra hc
    push Not at hc
    linarith [mul_nonneg hτ1pos.le hc]
  have hnu2neg : nu2 < 0 := by
    by_contra hc
    push Not at hc
    linarith [mul_nonneg hτ2pos.le hc]
  have hnu3neg : nu3 < 0 := by
    by_contra hc
    push Not at hc
    linarith [mul_nonneg hτ3pos.le hc]
  have rv12 : nu1 * nu2 ≤ m3 ^ 2 := by
    rw [← hnu1def, ← hnu2def, ← hm3def, hw1, hw2, smul_reading, smul_reading, smul_reading]
    have h := mul_le_mul_of_nonneg_left rev12 (mul_self_nonneg (μ1 * μ2))
    linarith
  have rv13 : nu1 * nu3 ≤ m2 ^ 2 := by
    rw [← hnu1def, ← hnu3def, ← hm2def, hw1, hw3, smul_reading, smul_reading, smul_reading]
    have h := mul_le_mul_of_nonneg_left rev13 (mul_self_nonneg (μ1 * μ3))
    linarith
  have rv23 : nu2 * nu3 ≤ m1 ^ 2 := by
    rw [← hnu2def, ← hnu3def, ← hm1def, hw2, hw3, smul_reading, smul_reading, smul_reading]
    have h := mul_le_mul_of_nonneg_left rev23 (mul_self_nonneg (μ2 * μ3))
    linarith
  have hdetK := det_reading_gram hsym w1 w2 w3
  rw [hnu1def, hnu2def, hnu3def, hm1def, hm2def, hm3def] at hdetK
  have hK0 : nu1 * nu2 * nu3 - nu1 * m1 ^ 2 - m3 ^ 2 * nu3 + 2 * m3 * m2 * m1 - m2 ^ 2 * nu2
      ≤ 0 := by
    rw [hdetK]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hdetN.le
  have htriK := triangle_neg_of_lorentz hnu1neg hnu2neg hnu3neg rv12 rv13 rv23 hK0
  have hm1neg : m1 < -1 := by
    refine lt_neg_one_of_sq hm1sq ?_
    by_contra hc
    push Not at hc
    linarith [mul_nonneg (mul_pos (by linarith : (0 : ℝ) < -m3) (by linarith : (0 : ℝ) < -m2)).le
      hc]
  -- the weights
  obtain ⟨π1, hπ1⟩ : ∃ t : ℝ, t = (1 - s1) * β1 := ⟨_, rfl⟩
  obtain ⟨π2, hπ2⟩ : ∃ t : ℝ, t = (1 - s2) * β2 := ⟨_, rfl⟩
  obtain ⟨π3, hπ3⟩ : ∃ t : ℝ, t = (1 - s3) * β3 := ⟨_, rfl⟩
  obtain ⟨y1, hy1⟩ : ∃ t : ℝ, t = r1 * τ1 := ⟨_, rfl⟩
  obtain ⟨y2, hy2⟩ : ∃ t : ℝ, t = r2 * τ2 := ⟨_, rfl⟩
  obtain ⟨y3, hy3⟩ : ∃ t : ℝ, t = r3 * τ3 := ⟨_, rfl⟩
  have hπ1pos : 0 < π1 := by
    rw [hπ1]
    exact mul_pos (by linarith) hβ1pos
  have hπ2pos : 0 < π2 := by
    rw [hπ2]
    exact mul_pos (by linarith) hβ2pos
  have hπ3pos : 0 < π3 := by
    rw [hπ3]
    exact mul_pos (by linarith) hβ3pos
  have hy1pos : 0 < y1 := by
    rw [hy1]
    exact mul_pos hr1 hτ1pos
  have hy2pos : 0 < y2 := by
    rw [hy2]
    exact mul_pos hr2 hτ2pos
  have hy3pos : 0 < y3 := by
    rw [hy3]
    exact mul_pos hr3 hτ3pos
  have hp1 : π1 • atomMatrix c1 = (1 - s1) • atomMatrix h1 := by rw [hπ1, mul_smul, ha1]
  have hp2 : π2 • atomMatrix c2 = (1 - s2) • atomMatrix h2 := by rw [hπ2, mul_smul, ha2]
  have hp3 : π3 • atomMatrix c3 = (1 - s3) • atomMatrix h3 := by rw [hπ3, mul_smul, ha3]
  have hq1 : y1 • atomMatrix w1 = r1 • atomMatrix x1 := by rw [hy1, mul_smul, hb1]
  have hq2 : y2 • atomMatrix w2 = r2 • atomMatrix x2 := by rw [hy2, mul_smul, hb2]
  have hq3 : y3 • atomMatrix w3 = r3 • atomMatrix x3 := by rw [hy3, mul_smul, hb3]
  have hone : (1 : Matrix (Fin 3) (Fin 3) ℝ) = s1 • atomMatrix h1 + s2 • atomMatrix h2
      + s3 • atomMatrix h3 + r1 • atomMatrix x1 + r2 • atomMatrix x2 + r3 • atomMatrix x3 :=
    hpars.symm
  have hXpsd : (r1 • atomMatrix x1 + r2 • atomMatrix x2 + r3 • atomMatrix x3).PosSemidef :=
    (((posSemidef_atomMatrix x1).smul hr1.le).add ((posSemidef_atomMatrix x2).smul hr2.le)).add
      ((posSemidef_atomMatrix x3).smul hr3.le)
  have hFsplit : F = π1 • atomMatrix c1 + π2 • atomMatrix c2 + π3 • atomMatrix c3
      - (y1 • atomMatrix w1 + y2 • atomMatrix w2 + y3 • atomMatrix w3) := by
    rw [hp1, hp2, hp3, hq1, hq2, hq3, hFdef, hone]
    module
  -- the heavy side: the reading l₁ is less than -1
  have hπl1 : π1 * (lam1 + 1) = 1 - s1 := by
    rw [hπ1]
    linear_combination (1 - s1) * hlam1s
  have hπl2 : π2 * (lam2 + 1) = 1 - s2 := by
    rw [hπ2]
    linear_combination (1 - s2) * hlam2s
  have hπl3 : π3 * (lam3 + 1) = 1 - s3 := by
    rw [hπ3]
    linear_combination (1 - s3) * hlam3s
  obtain ⟨p1, hp1def⟩ : ∃ t : ℝ, t = π1⁻¹ - lam1 := ⟨_, rfl⟩
  obtain ⟨p2, hp2def⟩ : ∃ t : ℝ, t = π2⁻¹ - lam2 := ⟨_, rfl⟩
  obtain ⟨p3, hp3def⟩ : ∃ t : ℝ, t = π3⁻¹ - lam3 := ⟨_, rfl⟩
  have hinv1 : π1 * π1⁻¹ = 1 := mul_inv_cancel₀ hπ1pos.ne'
  have hinv2 : π2 * π2⁻¹ = 1 := mul_inv_cancel₀ hπ2pos.ne'
  have hinv3 : π3 * π3⁻¹ = 1 := mul_inv_cancel₀ hπ3pos.ne'
  have hπp1 : π1 * p1 = 1 - π1 * lam1 := by
    rw [hp1def]
    linear_combination hinv1
  have hπp2 : π2 * p2 = 1 - π2 * lam2 := by
    rw [hp2def]
    linear_combination hinv2
  have hπp3 : π3 * p3 = 1 - π3 * lam3 := by
    rw [hp3def]
    linear_combination hinv3
  have hp1pos : 0 < p1 := pos_of_pos_mul_pos hπ1pos (by rw [hπp1]; linarith)
  have hp2pos : 0 < p2 := pos_of_pos_mul_pos hπ2pos (by rw [hπp2]; linarith)
  have hp3pos : 0 < p3 := pos_of_pos_mul_pos hπ3pos (by rw [hπp3]; linarith)
  have hXeq : 1 - s1 • atomMatrix h1 - s2 • atomMatrix h2 - s3 • atomMatrix h3
      = r1 • atomMatrix x1 + r2 • atomMatrix x2 + r3 • atomMatrix x3 := by
    rw [hone]
    abel
  have hcard : (-1 : ℝ) ^ Fintype.card (Fin 3) = -1 := by
    rw [Fintype.card_fin]
    norm_num
  -- the principal minors of the second completion
  have pp12 : p1 * p2 ≤ l3 ^ 2 := by
    have hB : (1 - atomMatrix h3 - s1 • atomMatrix h1 - s2 • atomMatrix h2).det ≤ 0 :=
      det_complement_nonpos hh3 hs1.le hs2.le hs3' (by rw [hXeq]; exact hXpsd)
    have d := det_three_readings hFN hsym c1 c2 c3 (-π1) (-π2) 0
    have e : F + (-π1) • atomMatrix c1 + (-π2) • atomMatrix c2 + (0 : ℝ) • atomMatrix c3
        = -(1 - atomMatrix h3 - s1 • atomMatrix h1 - s2 • atomMatrix h2) := by
      rw [neg_smul, neg_smul, hp1, hp2, hFdef]
      module
    rw [e, Matrix.det_neg, hcard, hlam1def, hlam2def, hlam3def, hl1def, hl2def, hl3def] at d
    have h0 : 0 ≤ -1 * (1 - atomMatrix h3 - s1 • atomMatrix h1 - s2 • atomMatrix h2).det := by
      linarith
    rw [d] at h0
    have h := nonpos_of_neg_mul_nonneg hdet h0
    have h' : π1 * p1 * (π2 * p2) - π1 * π2 * l3 ^ 2 ≤ 0 := by
      rw [hπp1, hπp2]
      linarith
    by_contra hc
    push Not at hc
    linarith [mul_pos (mul_pos hπ1pos hπ2pos) (sub_pos.mpr hc)]
  have pp13 : p1 * p3 ≤ l2 ^ 2 := by
    have hB : (1 - atomMatrix h2 - s1 • atomMatrix h1 - s3 • atomMatrix h3).det ≤ 0 :=
      det_complement_nonpos hh2 hs1.le hs3.le hs2' (by
        have e : 1 - s1 • atomMatrix h1 - s3 • atomMatrix h3 - s2 • atomMatrix h2
            = r1 • atomMatrix x1 + r2 • atomMatrix x2 + r3 • atomMatrix x3 := by
          rw [hone]
          abel
        rw [e]
        exact hXpsd)
    have d := det_three_readings hFN hsym c1 c2 c3 (-π1) 0 (-π3)
    have e : F + (-π1) • atomMatrix c1 + (0 : ℝ) • atomMatrix c2 + (-π3) • atomMatrix c3
        = -(1 - atomMatrix h2 - s1 • atomMatrix h1 - s3 • atomMatrix h3) := by
      rw [neg_smul, neg_smul, hp1, hp3, hFdef]
      module
    rw [e, Matrix.det_neg, hcard, hlam1def, hlam2def, hlam3def, hl1def, hl2def, hl3def] at d
    have h0 : 0 ≤ -1 * (1 - atomMatrix h2 - s1 • atomMatrix h1 - s3 • atomMatrix h3).det := by
      linarith
    rw [d] at h0
    have h := nonpos_of_neg_mul_nonneg hdet h0
    have h' : π1 * p1 * (π3 * p3) - π1 * π3 * l2 ^ 2 ≤ 0 := by
      rw [hπp1, hπp3]
      linarith
    by_contra hc
    push Not at hc
    linarith [mul_pos (mul_pos hπ1pos hπ3pos) (sub_pos.mpr hc)]
  have pp23 : p2 * p3 ≤ l1 ^ 2 := by
    have hB : (1 - atomMatrix h1 - s2 • atomMatrix h2 - s3 • atomMatrix h3).det ≤ 0 :=
      det_complement_nonpos hh1 hs2.le hs3.le hs1' (by
        have e : 1 - s2 • atomMatrix h2 - s3 • atomMatrix h3 - s1 • atomMatrix h1
            = r1 • atomMatrix x1 + r2 • atomMatrix x2 + r3 • atomMatrix x3 := by
          rw [hone]
          abel
        rw [e]
        exact hXpsd)
    have d := det_three_readings hFN hsym c1 c2 c3 0 (-π2) (-π3)
    have e : F + (0 : ℝ) • atomMatrix c1 + (-π2) • atomMatrix c2 + (-π3) • atomMatrix c3
        = -(1 - atomMatrix h1 - s2 • atomMatrix h2 - s3 • atomMatrix h3) := by
      rw [neg_smul, neg_smul, hp2, hp3, hFdef]
      module
    rw [e, Matrix.det_neg, hcard, hlam1def, hlam2def, hlam3def, hl1def, hl2def, hl3def] at d
    have h0 : 0 ≤ -1 * (1 - atomMatrix h1 - s2 • atomMatrix h2 - s3 • atomMatrix h3).det := by
      linarith
    rw [d] at h0
    have h := nonpos_of_neg_mul_nonneg hdet h0
    have h' : π2 * p2 * (π3 * p3) - π2 * π3 * l1 ^ 2 ≤ 0 := by
      rw [hπp2, hπp3]
      linarith
    by_contra hc
    push Not at hc
    linarith [mul_pos (mul_pos hπ2pos hπ3pos) (sub_pos.mpr hc)]
  -- the determinant of the second completion
  have hdetP : 0 ≤ p1 * p2 * p3 - p1 * l1 ^ 2 - p2 * l2 ^ 2 - p3 * l3 ^ 2 - 2 * l1 * l2 * l3 := by
    have d := det_three_readings hFN hsym c1 c2 c3 (-π1) (-π2) (-π3)
    have e : F + (-π1) • atomMatrix c1 + (-π2) • atomMatrix c2 + (-π3) • atomMatrix c3
        = -(r1 • atomMatrix x1 + r2 • atomMatrix x2 + r3 • atomMatrix x3) := by
      rw [neg_smul, neg_smul, neg_smul, hp1, hp2, hp3, hFdef, hone]
      module
    rw [e, Matrix.det_neg, hcard, hlam1def, hlam2def, hlam3def, hl1def, hl2def, hl3def] at d
    have h0 : -1 * (r1 • atomMatrix x1 + r2 • atomMatrix x2 + r3 • atomMatrix x3).det ≤ 0 := by
      linarith [hXpsd.det_nonneg]
    rw [d] at h0
    have h := nonneg_of_neg_mul_nonpos hdet h0
    have h' : 0 ≤ π1 * π2 * π3
        * (p1 * p2 * p3 - p1 * l1 ^ 2 - p2 * l2 ^ 2 - p3 * l3 ^ 2 - 2 * l1 * l2 * l3) := by
      have e1 : π1 * π2 * π3
          * (p1 * p2 * p3 - p1 * l1 ^ 2 - p2 * l2 ^ 2 - p3 * l3 ^ 2 - 2 * l1 * l2 * l3)
          = π1 * p1 * (π2 * p2) * (π3 * p3) - π1 * p1 * π2 * π3 * l1 ^ 2
            - π2 * p2 * π1 * π3 * l2 ^ 2 - π3 * p3 * π1 * π2 * l3 ^ 2
            - 2 * π1 * π2 * π3 * l1 * l2 * l3 := by ring
      rw [e1, hπp1, hπp2, hπp3]
      linarith
    exact nonneg_of_mul_nonneg_right h' (by positivity)
  have htriP := triangle_neg_of_lorentz (a := -p1) (d := -p2) (f := -p3) (b := l3) (c := l2)
    (e := l1) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith)
  have hl1neg : l1 < -1 := by
    refine lt_neg_one_of_sq hl1 ?_
    by_contra hc
    push Not at hc
    linarith [mul_nonneg (mul_pos (by linarith : (0 : ℝ) < -l3) (by linarith : (0 : ℝ) < -l2)).le
      hc]
  -- the two completions
  have hC : (Matrix.of ![c1, c2, c3]).det ≠ 0 := by
    have e : (Matrix.of ![c1, c2, c3]).det = c1 ⬝ᵥ (c2 ⨯₃ c3) :=
      (triple_product_eq_det c1 c2 c3).symm
    rw [e]
    exact hcbasis
  have hcrossM : Matrix.of ![c1, c2, c3] * (N * (Matrix.of ![w1, w2, w3])ᵀ) = crossD := by
    ext r s
    rw [of_mul_mul_transpose_apply]
    fin_cases r <;> fin_cases s <;>
      simp [crossD, e11, e12, e13, e21, e31, hε22, hε23, hε32, hε33, hε22v, hε23v, hε32v,
        hε33v]
  have hFM : F = (Matrix.of ![c1, c2, c3])ᵀ * Matrix.diagonal ![π1, π2, π3]
        * Matrix.of ![c1, c2, c3]
      - (Matrix.of ![w1, w2, w3])ᵀ * Matrix.diagonal ![y1, y2, y3] * Matrix.of ![w1, w2, w3] := by
    rw [transpose_mul_diagonal_mul, transpose_mul_diagonal_mul]
    exact hFsplit
  have hπne : ∀ i, (![π1, π2, π3] : Fin 3 → ℝ) i ≠ 0 := fun i => by
    fin_cases i <;> simp [hπ1pos.ne', hπ2pos.ne', hπ3pos.ne']
  have hyne : ∀ j, (![y1, y2, y3] : Fin 3 → ℝ) j ≠ 0 := fun j => by
    fin_cases j <;> simp [hy1pos.ne', hy2pos.ne', hy3pos.ne']
  obtain ⟨hcomp1, hcomp2⟩ := completions hNF hsym hC hcrossM hFM hπne hyne
  rw [reading_matrix hsym c1 c2 c3, reading_matrix hsym w1 w2 w3, hlam1def, hlam2def, hlam3def,
    hl1def, hl2def, hl3def, hnu1def, hnu2def, hnu3def, hm1def, hm2def, hm3def] at hcomp1 hcomp2
  have hsub : !![lam1, l3, l2; l3, lam2, l1; l2, l1, lam3]
      - Matrix.diagonal (fun i => ((![π1, π2, π3] : Fin 3 → ℝ) i)⁻¹)
      = !![lam1 - π1⁻¹, l3, l2; l3, lam2 - π2⁻¹, l1; l2, l1, lam3 - π3⁻¹] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hadd : !![nu1, m3, m2; m3, nu2, m1; m2, m1, nu3]
      + Matrix.diagonal (fun j => ((![y1, y2, y3] : Fin 3 → ℝ) j)⁻¹)
      = !![nu1 + y1⁻¹, m3, m2; m3, nu2 + y2⁻¹, m1; m2, m1, nu3 + y3⁻¹] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hsub, hadd] at hcomp2
  have comp1 := isCompletion_of_matrix hcomp1
  have comp2 := isCompletion_of_matrix hcomp2
  -- the canonical sheet and the certificate
  have hA1 : 0 < -(1 + l1) / 2 := by linarith
  have hA2 : 0 < -(1 + l2) / 2 := by linarith
  have hA3 : 0 < -(1 + l3) / 2 := by linarith
  have hB1 : 0 < -(1 + m1) / 2 := by linarith
  have hB2 : 0 < -(1 + m2) / 2 := by linarith
  have hB3 : 0 < -(1 + m3) / 2 := by linarith
  have hAB2 : -(1 + l2) / 2 * (-(1 + m2) / 2) = 1 := by
    linear_combination (1 / 4 : ℝ) * hfac2'
  have hAB3 : -(1 + l3) / 2 * (-(1 + m3) / 2) = 1 := by
    linear_combination (1 / 4 : ℝ) * hfac3'
  have hAB1 : 1 ≤ -(1 + l1) / 2 * (-(1 + m1) / 2) := by
    have hprod : 0 < (m1 - 1) * (l1 - 1) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
    have h4 : 4 ≤ (m1 + 1) * (l1 + 1) := by
      by_contra hc
      push Not at hc
      linarith [mul_pos hprod (by linarith : (0 : ℝ) < 4 - (m1 + 1) * (l1 + 1))]
    linarith
  have hcert := num_sq_lt_four_mul_disc hA1 hA2 hA3 hB2 hB3 hAB1 hAB2 hAB3
  have hδ1 : 0 < lam1 - (lam1 - π1⁻¹) := by
    have h := inv_pos.mpr hπ1pos
    linarith
  have hδ2 : 0 < lam2 - (lam2 - π2⁻¹) := by
    have h := inv_pos.mpr hπ2pos
    linarith
  have hδ3 : 0 < lam3 - (lam3 - π3⁻¹) := by
    have h := inv_pos.mpr hπ3pos
    linarith
  have hsum := one_lt_weight_sum hA1 hA2 hA3 hB1 hB2 hB3 hcert comp1 comp2 hδ1 hδ2 hδ3
  -- the weights from the two completions
  have w1eq : (-(lam1 - π1⁻¹) - 1) / (lam1 - (lam1 - π1⁻¹)) = s1 := by
    rw [show lam1 - (lam1 - π1⁻¹) = π1⁻¹ by ring, div_eq_iff (inv_ne_zero hπ1pos.ne')]
    linear_combination (-π1⁻¹) * hπl1 + (lam1 + 1) * hinv1
  have w2eq : (-(lam2 - π2⁻¹) - 1) / (lam2 - (lam2 - π2⁻¹)) = s2 := by
    rw [show lam2 - (lam2 - π2⁻¹) = π2⁻¹ by ring, div_eq_iff (inv_ne_zero hπ2pos.ne')]
    linear_combination (-π2⁻¹) * hπl2 + (lam2 + 1) * hinv2
  have w3eq : (-(lam3 - π3⁻¹) - 1) / (lam3 - (lam3 - π3⁻¹)) = s3 := by
    rw [show lam3 - (lam3 - π3⁻¹) = π3⁻¹ by ring, div_eq_iff (inv_ne_zero hπ3pos.ne')]
    linear_combination (-π3⁻¹) * hπl3 + (lam3 + 1) * hinv3
  have v1eq : (-nu1 - 1) / (nu1 + y1⁻¹ - nu1) = r1 := by
    have hinv : y1 * y1⁻¹ = 1 := mul_inv_cancel₀ hy1pos.ne'
    have hyn : y1 * (-nu1 - 1) = r1 := by
      rw [hy1]
      linear_combination (-r1) * hnu1s
    rw [show nu1 + y1⁻¹ - nu1 = y1⁻¹ by ring, div_eq_iff (inv_ne_zero hy1pos.ne')]
    linear_combination y1⁻¹ * hyn + (nu1 + 1) * hinv
  have v2eq : (-nu2 - 1) / (nu2 + y2⁻¹ - nu2) = r2 := by
    have hinv : y2 * y2⁻¹ = 1 := mul_inv_cancel₀ hy2pos.ne'
    have hyn : y2 * (-nu2 - 1) = r2 := by
      rw [hy2]
      linear_combination (-r2) * hnu2s
    rw [show nu2 + y2⁻¹ - nu2 = y2⁻¹ by ring, div_eq_iff (inv_ne_zero hy2pos.ne')]
    linear_combination y2⁻¹ * hyn + (nu2 + 1) * hinv
  have v3eq : (-nu3 - 1) / (nu3 + y3⁻¹ - nu3) = r3 := by
    have hinv : y3 * y3⁻¹ = 1 := mul_inv_cancel₀ hy3pos.ne'
    have hyn : y3 * (-nu3 - 1) = r3 := by
      rw [hy3]
      linear_combination (-r3) * hnu3s
    rw [show nu3 + y3⁻¹ - nu3 = y3⁻¹ by ring, div_eq_iff (inv_ne_zero hy3pos.ne')]
    linear_combination y3⁻¹ * hyn + (nu3 + 1) * hinv
  rw [w1eq, v1eq, w2eq, v2eq, w3eq, v3eq] at hsum
  linarith

/-! ## Lemma A: a coplanar triple of heavy atoms gives a common quadric -/

/-- A null combination of two vectors with a nonzero cross product has zero coefficients. -/
theorem comb_eq_zero_of_cross_ne {p q : Fin 3 → ℝ} {a b : ℝ} (hpq : p ⨯₃ q ≠ 0)
    (h : a • p + b • q = 0) : a = 0 ∧ b = 0 := by
  have ha : a • (p ⨯₃ q) = 0 := by
    have e : (a • p + b • q) ⨯₃ q = a • (p ⨯₃ q) := by
      rw [LinearMap.map_add₂, LinearMap.map_smul₂, LinearMap.map_smul₂, cross_self, smul_zero,
        add_zero]
    rw [← e, h, LinearMap.map_zero₂]
  have hb : b • (p ⨯₃ q) = 0 := by
    have e : p ⨯₃ (a • p + b • q) = b • (p ⨯₃ q) := by
      rw [map_add, map_smul, map_smul, cross_self, smul_zero, zero_add]
    rw [← e, h, map_zero]
  exact ⟨(smul_eq_zero.mp ha).resolve_right hpq, (smul_eq_zero.mp hb).resolve_right hpq⟩

/-- Two heavy vectors with a positive pair gap have a nonzero cross product. -/
theorem cross_ne_zero_of_pairGap {u v : Fin 3 → ℝ} (hu : 1 < u ⬝ᵥ u) (hv : 1 < v ⬝ᵥ v)
    (hΔ : 0 < (u ⬝ᵥ u - 1) * (v ⬝ᵥ v - 1) - (u ⬝ᵥ v) ^ 2) : u ⨯₃ v ≠ 0 := by
  intro h0
  have e := cross_dot_cross u v u v
  rw [h0, zero_dotProduct, dotProduct_comm v u] at e
  nlinarith

/-- The form of the symmetric matrix `n lᵀ + l nᵀ` at a vector `a` is `2 (n ⬝ a) (l ⬝ a)`. -/
theorem quad_rank_two (n l a : Fin 3 → ℝ) :
    a ⬝ᵥ ((vecMulVec n l + vecMulVec l n) *ᵥ a) = 2 * (n ⬝ᵥ a) * (l ⬝ᵥ a) := by
  rw [add_mulVec, vecMulVec_mulVec_eq, vecMulVec_mulVec_eq, dotProduct_add, dotProduct_smul,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, dotProduct_comm a n, dotProduct_comm a l]
  ring

/-- **One sign class.**  Two triples `a` and `b` of readings have the squares `βᵢ τ` and
`βᵢ τ'`, and the two triples are orthogonal to a vector `v` with three nonzero entries.  Then
the two triples are parallel.  If not, the two sign classes differ at one place, and the
entry of `v` at that place is zero. -/
theorem parallel_of_sign_classes {v1 v2 v3 a1 a2 a3 b1 b2 b3 β1 β2 β3 τ τ' : ℝ} (hv1 : v1 ≠ 0)
    (hv2 : v2 ≠ 0) (hv3 : v3 ≠ 0) (hβ1 : 0 < β1) (hβ2 : 0 < β2) (hβ3 : 0 < β3) (hτ : 0 < τ)
    (hτ' : 0 < τ') (ha1 : a1 ^ 2 = β1 * τ) (ha2 : a2 ^ 2 = β2 * τ) (ha3 : a3 ^ 2 = β3 * τ)
    (hb1 : b1 ^ 2 = β1 * τ') (hb2 : b2 ^ 2 = β2 * τ') (hb3 : b3 ^ 2 = β3 * τ')
    (hva : v1 * a1 + v2 * a2 + v3 * a3 = 0) (hvb : v1 * b1 + v2 * b2 + v3 * b3 = 0) :
    b2 * a1 = b1 * a2 ∧ b3 * a1 = b1 * a3 := by
  have na1 : a1 ≠ 0 := by
    rintro rfl
    nlinarith [mul_pos hβ1 hτ]
  have na2 : a2 ≠ 0 := by
    rintro rfl
    nlinarith [mul_pos hβ2 hτ]
  have na3 : a3 ≠ 0 := by
    rintro rfl
    nlinarith [mul_pos hβ3 hτ]
  have nb1 : b1 ≠ 0 := by
    rintro rfl
    nlinarith [mul_pos hβ1 hτ']
  have e2 : (b2 * a1 - b1 * a2) * (b2 * a1 + b1 * a2) = 0 := by
    linear_combination a1 ^ 2 * hb2 + β2 * τ' * ha1 - a2 ^ 2 * hb1 - β1 * τ' * ha2
  have e3 : (b3 * a1 - b1 * a3) * (b3 * a1 + b1 * a3) = 0 := by
    linear_combination a1 ^ 2 * hb3 + β3 * τ' * ha1 - a3 ^ 2 * hb1 - β1 * τ' * ha3
  have key : v2 * (b2 * a1 - b1 * a2) + v3 * (b3 * a1 - b1 * a3) = 0 := by
    linear_combination a1 * hvb - b1 * hva
  rcases mul_eq_zero.mp e2 with d2 | s2
  · rcases mul_eq_zero.mp e3 with d3 | s3
    · exact ⟨by linarith, by linarith⟩
    · exfalso
      have h0 : v3 * b1 * a3 = 0 := by
        linear_combination (-1 / 2 : ℝ) * key + (v2 / 2) * d2 + (v3 / 2) * s3
      exact mul_ne_zero (mul_ne_zero hv3 nb1) na3 h0
  · rcases mul_eq_zero.mp e3 with d3 | s3
    · exfalso
      have h0 : v2 * b1 * a2 = 0 := by
        linear_combination (-1 / 2 : ℝ) * key + (v2 / 2) * s2 + (v3 / 2) * d3
      exact mul_ne_zero (mul_ne_zero hv2 nb1) na2 h0
    · exfalso
      have h0 : b1 * (v2 * a2 + v3 * a3) = 0 := by
        linear_combination (-1 / 2 : ℝ) * key + (v2 / 2) * s2 + (v3 / 2) * s3
      have h1 : v2 * a2 + v3 * a3 = 0 := (mul_eq_zero.mp h0).resolve_left nb1
      have h2 : v1 * a1 = 0 := by linarith
      exact mul_ne_zero hv1 na1 h2

set_option maxHeartbeats 4000000 in
/-- **LEMMA A (VF1, section 4.4): A COPLANAR TRIPLE OF HEAVY ATOMS GIVES A COMMON QUADRIC.**
The three heavy atoms `h₁, h₂, h₃` are in one plane (the triple product is zero).  The nine
triples `hᵢ, hⱼ, x` are tight, the gap of `h₁, h₂, h₃` is not positive semidefinite, and the
gaps of the matching triples of `h₂` and `h₃` are positive semidefinite.  Then a nonzero
symmetric matrix `S` has `aᵀ S a = 0` at the six atoms.

The proof.  Put `n = h₂ × h₃`, the normal of the plane.  The form `F` of the heavy atoms has
`F n = -n`.  The readings of a light atom `x` have the squares `βᵢ τₓ`, and a null
combination `v` of the heavy atoms makes the three reading triples orthogonal to `v`.  So
the reading triples of the three light atoms are parallel
(`Gtz.Light9.parallel_of_sign_classes`), and each light atom is a combination of `x₁` and
`n`.  The three light atoms are in one plane with a normal `l`, and `S = n lᵀ + l nᵀ`.
Real-only. -/
theorem exists_common_quadric_of_coplanar {h1 h2 h3 x1 x2 x3 : Fin 3 → ℝ}
    (hh1 : 1 < h1 ⬝ᵥ h1) (hh2 : 1 < h2 ⬝ᵥ h2) (hh3 : 1 < h3 ⬝ᵥ h3) (hxx1 : 1 < x1 ⬝ᵥ x1)
    (hxx2 : 1 < x2 ⬝ᵥ x2) (hxx3 : 1 < x3 ⬝ᵥ x3) (hdep : h1 ⬝ᵥ (h2 ⨯₃ h3) = 0)
    (t12a : IsTightGap (lightTripleGap h1 h2 x1)) (t12b : IsTightGap (lightTripleGap h1 h2 x2))
    (t12c : IsTightGap (lightTripleGap h1 h2 x3))
    (t13a : IsTightGap (lightTripleGap h1 h3 x1)) (t13b : IsTightGap (lightTripleGap h1 h3 x2))
    (t13c : IsTightGap (lightTripleGap h1 h3 x3))
    (t23a : IsTightGap (lightTripleGap h2 h3 x1)) (t23b : IsTightGap (lightTripleGap h2 h3 x2))
    (t23c : IsTightGap (lightTripleGap h2 h3 x3))
    (hH : ¬ (lightTripleGap h1 h2 h3).PosSemidef)
    (hm2 : (lightTripleGap h2 x1 x3).PosSemidef) (hm3 : (lightTripleGap h3 x1 x2).PosSemidef) :
    ∃ S : Matrix (Fin 3) (Fin 3) ℝ, Sᵀ = S ∧ S ≠ 0 ∧ h1 ⬝ᵥ (S *ᵥ h1) = 0 ∧
      h2 ⬝ᵥ (S *ᵥ h2) = 0 ∧ h3 ⬝ᵥ (S *ᵥ h3) = 0 ∧ x1 ⬝ᵥ (S *ᵥ x1) = 0 ∧
      x2 ⬝ᵥ (S *ᵥ x2) = 0 ∧ x3 ⬝ᵥ (S *ᵥ x3) = 0 := by
  -- the form of the three heavy atoms and its inverse
  obtain ⟨F, hF⟩ : ∃ F : Matrix (Fin 3) (Fin 3) ℝ, F = lightTripleGap h1 h2 h3 := ⟨_, rfl⟩
  have hFdef : F = atomMatrix h1 + atomMatrix h2 + atomMatrix h3 - 1 := hF
  have hdet : F.det < 0 := by
    rw [hF]
    exact (not_posSemidef_iff_det_neg_of_covered t12a t13a t23a).mp hH
  have hunit : IsUnit F.det := isUnit_iff_ne_zero.mpr hdet.ne
  obtain ⟨N, hN⟩ : ∃ N : Matrix (Fin 3) (Fin 3) ℝ, N = F⁻¹ := ⟨_, rfl⟩
  have hFN : F * N = 1 := by
    rw [hN]
    exact Matrix.mul_nonsing_inv F hunit
  have hNF : N * F = 1 := by
    rw [hN]
    exact Matrix.nonsing_inv_mul F hunit
  have hsym : Nᵀ = N := by
    rw [hN, Matrix.transpose_nonsing_inv, hF, gap_transpose]
  -- the pair gaps and the normal of the plane
  have Δ23 : 0 < (h2 ⬝ᵥ h2 - 1) * (h3 ⬝ᵥ h3 - 1) - (h2 ⬝ᵥ h3) ^ 2 :=
    pairGap_pos hh2 t23a t23c hm2
  have Δ21 : 0 < (h2 ⬝ᵥ h2 - 1) * (h1 ⬝ᵥ h1 - 1) - (h2 ⬝ᵥ h1) ^ 2 :=
    pairGap_pos hh2 (by rw [gap_swap]; exact t12a) (by rw [gap_swap]; exact t12c) hm2
  have Δ31 : 0 < (h3 ⬝ᵥ h3 - 1) * (h1 ⬝ᵥ h1 - 1) - (h3 ⬝ᵥ h1) ^ 2 :=
    pairGap_pos hh3 (by rw [gap_swap]; exact t13a) (by rw [gap_swap]; exact t13b) hm3
  have Δ12 : 0 < (h1 ⬝ᵥ h1 - 1) * (h2 ⬝ᵥ h2 - 1) - (h1 ⬝ᵥ h2) ^ 2 := by
    rw [dotProduct_comm h1 h2]
    linarith
  have Δ13 : 0 < (h1 ⬝ᵥ h1 - 1) * (h3 ⬝ᵥ h3 - 1) - (h1 ⬝ᵥ h3) ^ 2 := by
    rw [dotProduct_comm h1 h3]
    linarith
  have c23 := cross_ne_zero_of_pairGap hh2 hh3 Δ23
  have c12 := cross_ne_zero_of_pairGap hh1 hh2 Δ12
  have c13 := cross_ne_zero_of_pairGap hh1 hh3 Δ13
  obtain ⟨n, hn⟩ : ∃ n : Fin 3 → ℝ, n = h2 ⨯₃ h3 := ⟨_, rfl⟩
  have hn0 : n ≠ 0 := by
    rw [hn]
    exact c23
  have hn1 : h1 ⬝ᵥ n = 0 := by
    rw [hn]
    exact hdep
  have hn2 : h2 ⬝ᵥ n = 0 := by
    rw [hn]
    exact dot_self_cross h2 h3
  have hn3 : h3 ⬝ᵥ n = 0 := by
    rw [hn]
    exact dot_cross_self h2 h3
  have hFn : F *ᵥ n = -n := by
    rw [hFdef, sub_mulVec, add_mulVec, add_mulVec, one_mulVec, atomMatrix, atomMatrix, atomMatrix,
      vecMulVec_mulVec_eq, vecMulVec_mulVec_eq, vecMulVec_mulVec_eq, hn1, hn2, hn3]
    simp
  have hNn : N *ᵥ n = -n := by
    have h := congrArg (fun v => N *ᵥ v) hFn
    simp only [mulVec_mulVec, hNF, one_mulVec, mulVec_neg] at h
    exact neg_eq_iff_eq_neg.mp h.symm
  -- the numbers β
  obtain ⟨β1, hβ1⟩ : ∃ β : ℝ, β = 1 - h1 ⬝ᵥ (N *ᵥ h1) := ⟨_, rfl⟩
  obtain ⟨β2, hβ2⟩ : ∃ β : ℝ, β = 1 - h2 ⬝ᵥ (N *ᵥ h2) := ⟨_, rfl⟩
  obtain ⟨β3, hβ3⟩ : ∃ β : ℝ, β = 1 - h3 ⬝ᵥ (N *ᵥ h3) := ⟨_, rfl⟩
  have hβ1pos : 0 < β1 := by
    have e := N1037.det_sub_atom_of_mul hFN h1
    have e' : F - atomMatrix h1 = atomMatrix h2 + atomMatrix h3 - 1 := by
      rw [hFdef]
      abel
    rw [e', det_pair_atoms, ← hβ1] at e
    exact pos_of_neg_mul_neg hdet (by rw [← e]; linarith)
  have hβ2pos : 0 < β2 := by
    have e := N1037.det_sub_atom_of_mul hFN h2
    have e' : F - atomMatrix h2 = atomMatrix h1 + atomMatrix h3 - 1 := by
      rw [hFdef]
      abel
    rw [e', det_pair_atoms, ← hβ2] at e
    exact pos_of_neg_mul_neg hdet (by rw [← e]; linarith)
  have hβ3pos : 0 < β3 := by
    have e := N1037.det_sub_atom_of_mul hFN h3
    have e' : F - atomMatrix h3 = atomMatrix h1 + atomMatrix h2 - 1 := by
      rw [hFdef]
      abel
    rw [e', det_pair_atoms, ← hβ3] at e
    exact pos_of_neg_mul_neg hdet (by rw [← e]; linarith)
  -- the numbers τ and the squares of the cross readings
  obtain ⟨τ1, hτ1⟩ : ∃ τ : ℝ, τ = -1 - x1 ⬝ᵥ (N *ᵥ x1) := ⟨_, rfl⟩
  obtain ⟨τ2, hτ2⟩ : ∃ τ : ℝ, τ = -1 - x2 ⬝ᵥ (N *ᵥ x2) := ⟨_, rfl⟩
  obtain ⟨τ3, hτ3⟩ : ∃ τ : ℝ, τ = -1 - x3 ⬝ᵥ (N *ᵥ x3) := ⟨_, rfl⟩
  have cross : ∀ {p x : Fin 3 → ℝ}, (F - atomMatrix p + atomMatrix x).det = 0 →
      (p ⬝ᵥ (N *ᵥ x)) ^ 2 = (1 - p ⬝ᵥ (N *ᵥ p)) * (-1 - x ⬝ᵥ (N *ᵥ x)) := fun {p x} h0 => by
    have e := N1037.det_sub_add_atom hFN hsym p x
    rw [h0] at e
    have e' := (mul_eq_zero.mp e.symm).resolve_left hdet.ne
    linear_combination e'
  have n11 : (h1 ⬝ᵥ (N *ᵥ x1)) ^ 2 = β1 * τ1 := by
    rw [hβ1, hτ1]
    exact cross (by rw [hF, gap_replace_first]; exact t23a.2)
  have n12 : (h1 ⬝ᵥ (N *ᵥ x2)) ^ 2 = β1 * τ2 := by
    rw [hβ1, hτ2]
    exact cross (by rw [hF, gap_replace_first]; exact t23b.2)
  have n13 : (h1 ⬝ᵥ (N *ᵥ x3)) ^ 2 = β1 * τ3 := by
    rw [hβ1, hτ3]
    exact cross (by rw [hF, gap_replace_first]; exact t23c.2)
  have n21 : (h2 ⬝ᵥ (N *ᵥ x1)) ^ 2 = β2 * τ1 := by
    rw [hβ2, hτ1]
    exact cross (by rw [hF, gap_replace_second]; exact t13a.2)
  have n22 : (h2 ⬝ᵥ (N *ᵥ x2)) ^ 2 = β2 * τ2 := by
    rw [hβ2, hτ2]
    exact cross (by rw [hF, gap_replace_second]; exact t13b.2)
  have n23 : (h2 ⬝ᵥ (N *ᵥ x3)) ^ 2 = β2 * τ3 := by
    rw [hβ2, hτ3]
    exact cross (by rw [hF, gap_replace_second]; exact t13c.2)
  have n31 : (h3 ⬝ᵥ (N *ᵥ x1)) ^ 2 = β3 * τ1 := by
    rw [hβ3, hτ1]
    exact cross (by rw [hF, gap_replace_third]; exact t12a.2)
  have n32 : (h3 ⬝ᵥ (N *ᵥ x2)) ^ 2 = β3 * τ2 := by
    rw [hβ3, hτ2]
    exact cross (by rw [hF, gap_replace_third]; exact t12b.2)
  have n33 : (h3 ⬝ᵥ (N *ᵥ x3)) ^ 2 = β3 * τ3 := by
    rw [hβ3, hτ3]
    exact cross (by rw [hF, gap_replace_third]; exact t12c.2)
  -- a vector with zero readings is a multiple of the normal
  have hspan : ∀ d : Fin 3 → ℝ, h2 ⬝ᵥ (N *ᵥ d) = 0 → h3 ⬝ᵥ (N *ᵥ d) = 0 →
      ∃ c : ℝ, d = c • n := by
    intro d e2 e3
    have hNd := eq_smul_cross_of_orthogonal c23 (m := N *ᵥ d)
      (by rw [dotProduct_comm]; exact e2) (by rw [dotProduct_comm]; exact e3)
    rw [← hn] at hNd
    refine ⟨-((N *ᵥ d) ⬝ᵥ n / (n ⬝ᵥ n)), ?_⟩
    have h := congrArg (fun v => F *ᵥ v) hNd
    simp only [mulVec_mulVec, hFN, one_mulVec, mulVec_smul, hFn] at h
    rw [neg_smul, ← smul_neg]
    exact h
  have hτpos : ∀ {x : Fin 3 → ℝ} {τ : ℝ}, 1 < x ⬝ᵥ x → τ = -1 - x ⬝ᵥ (N *ᵥ x) →
      (h1 ⬝ᵥ (N *ᵥ x)) ^ 2 = β1 * τ → (h2 ⬝ᵥ (N *ᵥ x)) ^ 2 = β2 * τ →
      (h3 ⬝ᵥ (N *ᵥ x)) ^ 2 = β3 * τ → 0 < τ := by
    intro x τ hx hτ e1 e2 e3
    have hnn : 0 ≤ τ := by
      by_contra hc
      push Not at hc
      linarith [sq_nonneg (h1 ⬝ᵥ (N *ᵥ x)), mul_pos hβ1pos (neg_pos.mpr hc)]
    rcases hnn.lt_or_eq with hpos | hzero
    · exact hpos
    · exfalso
      rw [← hzero, mul_zero] at e2 e3
      have z2 := pow_eq_zero_iff two_ne_zero |>.mp e2
      have z3 := pow_eq_zero_iff two_ne_zero |>.mp e3
      obtain ⟨c, hc⟩ := hspan x z2 z3
      have hxN : x ⬝ᵥ (N *ᵥ x) = -(x ⬝ᵥ x) := by
        have e : N *ᵥ x = -x := by
          rw [hc, mulVec_smul, hNn, smul_neg]
        rw [e, dotProduct_neg]
      rw [hxN] at hτ
      linarith
  have hτ1pos : 0 < τ1 := hτpos hxx1 hτ1 n11 n21 n31
  have hτ2pos : 0 < τ2 := hτpos hxx2 hτ2 n12 n22 n32
  have hτ3pos : 0 < τ3 := hτpos hxx3 hτ3 n13 n23 n33
  -- a null combination of the heavy atoms
  obtain ⟨v1, v2, v3, hv, hcomb⟩ := exists_null_comb hdep
  have hv1 : v1 ≠ 0 := by
    rintro rfl
    rw [zero_smul, zero_add] at hcomb
    obtain ⟨e2, e3⟩ := comb_eq_zero_of_cross_ne c23 hcomb
    rcases hv with h | h | h
    · exact h rfl
    · exact h e2
    · exact h e3
  have hv2 : v2 ≠ 0 := by
    rintro rfl
    rw [zero_smul, add_zero] at hcomb
    obtain ⟨e1, e3⟩ := comb_eq_zero_of_cross_ne c13 hcomb
    rcases hv with h | h | h
    · exact h e1
    · exact h rfl
    · exact h e3
  have hv3 : v3 ≠ 0 := by
    rintro rfl
    rw [zero_smul, add_zero] at hcomb
    obtain ⟨e1, e2⟩ := comb_eq_zero_of_cross_ne c12 hcomb
    rcases hv with h | h | h
    · exact h e1
    · exact h e2
    · exact h rfl
  have hvx : ∀ x : Fin 3 → ℝ, v1 * (h1 ⬝ᵥ (N *ᵥ x)) + v2 * (h2 ⬝ᵥ (N *ᵥ x))
      + v3 * (h3 ⬝ᵥ (N *ᵥ x)) = 0 := by
    intro x
    have h := congrArg (fun w => w ⬝ᵥ (N *ᵥ x)) hcomb
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, zero_dotProduct] at h
    exact h
  -- the light atoms x₂ and x₃ are combinations of x₁ and the normal
  have hna1 : h1 ⬝ᵥ (N *ᵥ x1) ≠ 0 := by
    intro h0
    rw [h0] at n11
    nlinarith [mul_pos hβ1pos hτ1pos]
  have hlight : ∀ {x : Fin 3 → ℝ} {τ : ℝ}, 0 < τ → (h1 ⬝ᵥ (N *ᵥ x)) ^ 2 = β1 * τ →
      (h2 ⬝ᵥ (N *ᵥ x)) ^ 2 = β2 * τ → (h3 ⬝ᵥ (N *ᵥ x)) ^ 2 = β3 * τ →
      ∃ ρ c : ℝ, x = ρ • x1 + c • n := by
    intro x τ hτ e1 e2 e3
    obtain ⟨p2, p3⟩ := parallel_of_sign_classes hv1 hv2 hv3 hβ1pos hβ2pos hβ3pos hτ1pos hτ n11
      n21 n31 e1 e2 e3 (hvx x1) (hvx x)
    obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = h1 ⬝ᵥ (N *ᵥ x) / (h1 ⬝ᵥ (N *ᵥ x1)) := ⟨_, rfl⟩
    have hρ1 : ρ * (h1 ⬝ᵥ (N *ᵥ x1)) = h1 ⬝ᵥ (N *ᵥ x) := by
      rw [hρ]
      field_simp
    have r2 : h2 ⬝ᵥ (N *ᵥ (x - ρ • x1)) = 0 := by
      rw [mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      have e : (h2 ⬝ᵥ (N *ᵥ x) - ρ * (h2 ⬝ᵥ (N *ᵥ x1))) * (h1 ⬝ᵥ (N *ᵥ x1)) = 0 := by
        linear_combination p2 - (h2 ⬝ᵥ (N *ᵥ x1)) * hρ1
      exact (mul_eq_zero.mp e).resolve_right hna1
    have r3 : h3 ⬝ᵥ (N *ᵥ (x - ρ • x1)) = 0 := by
      rw [mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      have e : (h3 ⬝ᵥ (N *ᵥ x) - ρ * (h3 ⬝ᵥ (N *ᵥ x1))) * (h1 ⬝ᵥ (N *ᵥ x1)) = 0 := by
        linear_combination p3 - (h3 ⬝ᵥ (N *ᵥ x1)) * hρ1
      exact (mul_eq_zero.mp e).resolve_right hna1
    obtain ⟨c, hc⟩ := hspan _ r2 r3
    exact ⟨ρ, c, by rw [← hc]; abel⟩
  obtain ⟨ρ2, γ2, hx2⟩ := hlight hτ2pos n12 n22 n32
  obtain ⟨ρ3, γ3, hx3⟩ := hlight hτ3pos n13 n23 n33
  -- the three light atoms are in one plane
  have htriple : x1 ⬝ᵥ (x2 ⨯₃ x3) = 0 := by
    rw [hx2, hx3]
    simp only [cross_apply, dotProduct, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, cons_val_zero, cons_val_one, head_cons, cons_val_two, tail_cons]
    ring
  rw [triple_product_eq_det] at htriple
  obtain ⟨l, hl0, hl⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr htriple
  have hl1 : x1 ⬝ᵥ l = 0 := by
    have h := congrFun hl 0
    simpa [mulVec] using h
  have hl2 : x2 ⬝ᵥ l = 0 := by
    have h := congrFun hl 1
    simpa [mulVec] using h
  have hl3 : x3 ⬝ᵥ l = 0 := by
    have h := congrFun hl 2
    simpa [mulVec] using h
  -- the common quadric
  refine ⟨vecMulVec n l + vecMulVec l n, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [transpose_add, transpose_vecMulVec, transpose_vecMulVec, add_comm]
  · intro hS
    have q1 := quad_rank_two n l n
    have q2 := quad_rank_two n l (n + l)
    rw [hS, zero_mulVec, dotProduct_zero] at q1 q2
    have hnn := dot_self_pos hn0
    have hll := dot_self_pos hl0
    have hnl : l ⬝ᵥ n = 0 := by
      rcases mul_eq_zero.mp q1.symm with h | h
      · linarith
      · exact h
    rw [dotProduct_add, dotProduct_add, dotProduct_comm n l, hnl] at q2
    nlinarith [mul_pos hnn hll]
  · rw [quad_rank_two, dotProduct_comm n h1, hn1]
    ring
  · rw [quad_rank_two, dotProduct_comm n h2, hn2]
    ring
  · rw [quad_rank_two, dotProduct_comm n h3, hn3]
    ring
  · rw [quad_rank_two, dotProduct_comm l x1, hl1]
    ring
  · rw [quad_rank_two, dotProduct_comm l x2, hl2]
    ring
  · rw [quad_rank_two, dotProduct_comm l x3, hl3]
    ring

/-! ## The forms with six labels -/

/-- Three vectors with a nonzero triple product are linearly independent. -/
theorem linearIndependent_of_triple_ne_zero {u v w : Fin 3 → ℝ} (h : u ⬝ᵥ (v ⨯₃ w) ≠ 0) :
    LinearIndependent ℝ ![u, v, w] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_three] at hg
  simp only [cons_val_zero, cons_val_one, head_cons, cons_val_two, tail_cons] at hg
  have e0 := congrArg (fun z => z ⬝ᵥ (v ⨯₃ w)) hg
  have e1 := congrArg (fun z => z ⬝ᵥ (w ⨯₃ u)) hg
  have e2 := congrArg (fun z => z ⬝ᵥ (u ⨯₃ v)) hg
  simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, zero_dotProduct, dot_self_cross,
    dot_cross_self, mul_zero, add_zero, zero_add] at e0 e1 e2
  rw [← triple_product_permutation u v w] at e1
  rw [triple_product_permutation w u v] at e2
  intro i
  fin_cases i
  · exact (mul_eq_zero.mp e0).resolve_right h
  · exact (mul_eq_zero.mp e1).resolve_right h
  · exact (mul_eq_zero.mp e2).resolve_right h

/-- Three linearly independent vectors have a nonzero triple product. -/
theorem triple_ne_zero_of_linearIndependent {u v w : Fin 3 → ℝ}
    (h : LinearIndependent ℝ ![u, v, w]) : u ⬝ᵥ (v ⨯₃ w) ≠ 0 := by
  intro h0
  obtain ⟨c1, c2, c3, hc, hcomb⟩ := exists_null_comb h0
  have hz := Fintype.linearIndependent_iff.mp h ![c1, c2, c3] (by
    rw [Fin.sum_univ_three]
    simpa using hcomb)
  have z0 : c1 = 0 := by simpa using hz 0
  have z1 : c2 = 0 := by simpa using hz 1
  have z2 : c3 = 0 := by simpa using hz 2
  rcases hc with h | h | h
  · exact h z0
  · exact h z1
  · exact h z2

end Light9

open Light9 LightAtom TightFour in
/-- **THEOREM L9M2, THE VECTOR FORM (CF6 section 8.2, repaired by VF1: statement V2).**  Six
vectors `a 0, …, a 5` of `ℝ³` have the weights `0 < s c < 1` of a Parseval identity
`Σ s c (a c) (a c)ᵀ = 1`, and each vector has a square norm above one.  The heavy atoms are
`a 0, a 2, a 3`, and they are linearly independent.  The nine triples of two heavy atoms and
one light atom are tight, the gap of the three heavy atoms is not positive semidefinite, the
matching triples `a 1, a 2, a 5` and `a 1, a 3, a 4` are tight, and the gap of the matching
triple `a 0, a 4, a 5` is not positive definite.  Then the weight sum is above one.

The statement without the independence hypothesis is false (VF1, section 4.3).  The
statement has no hypothesis on parallel pairs.  Real-only. -/
theorem one_lt_sum_of_light9_two_matching {a : Fin 6 → Fin 3 → ℝ} {s : Fin 6 → ℝ}
    (hs : ∀ c, 0 < s c) (hs1 : ∀ c, s c < 1) (hpars : ∑ c, s c • atomMatrix (a c) = 1)
    (hheavy : ∀ c, 1 < a c ⬝ᵥ a c) (hindep : LinearIndependent ℝ ![a 0, a 2, a 3])
    (h123 : IsTightGap (lightTripleGap (a 0) (a 1) (a 2)))
    (h124 : IsTightGap (lightTripleGap (a 0) (a 1) (a 3)))
    (h234 : IsTightGap (lightTripleGap (a 1) (a 2) (a 3)))
    (h135 : IsTightGap (lightTripleGap (a 0) (a 2) (a 4)))
    (h145 : IsTightGap (lightTripleGap (a 0) (a 3) (a 4)))
    (h345 : IsTightGap (lightTripleGap (a 2) (a 3) (a 4)))
    (h136 : IsTightGap (lightTripleGap (a 0) (a 2) (a 5)))
    (h146 : IsTightGap (lightTripleGap (a 0) (a 3) (a 5)))
    (h346 : IsTightGap (lightTripleGap (a 2) (a 3) (a 5)))
    (hH : ¬ (lightTripleGap (a 0) (a 2) (a 3)).PosSemidef)
    (h236 : IsTightGap (lightTripleGap (a 1) (a 2) (a 5)))
    (h245 : IsTightGap (lightTripleGap (a 1) (a 3) (a 4)))
    (h156 : ¬ (lightTripleGap (a 0) (a 4) (a 5)).PosDef) :
    1 < ∑ c, s c := by
  have hne : ∀ c, a c ≠ 0 := by
    intro c h0
    have h := hheavy c
    rw [h0, dotProduct_zero] at h
    linarith
  rw [Fin.sum_univ_six] at hpars ⊢
  have hpars' : s 0 • atomMatrix (a 0) + s 2 • atomMatrix (a 2) + s 3 • atomMatrix (a 3)
      + s 1 • atomMatrix (a 1) + s 4 • atomMatrix (a 4) + s 5 • atomMatrix (a 5) = 1 := by
    rw [← hpars]
    abel
  have h := one_lt_weight_sum_of_basis (hs 0) (hs 2) (hs 3) (hs1 0) (hs1 2) (hs1 3) (hs 1)
    (hs 4) (hs 5) hpars' (hheavy 0) (hheavy 2) (hheavy 3) (hne 1) (hne 4) (hne 5)
    (triple_ne_zero_of_linearIndependent hindep)
    (isTightGap_of_eq h123 (by simp only [lightTripleGap]; abel)) h135 h136
    (isTightGap_of_eq h124 (by simp only [lightTripleGap]; abel)) h145 h146
    (isTightGap_of_eq h234 (by simp only [lightTripleGap]; abel)) h345 h346 hH
    (isTightGap_of_eq h236 (by simp only [lightTripleGap]; abel))
    (isTightGap_of_eq h245 (by simp only [lightTripleGap]; abel)) h156
  linarith

open Light9 LightAtom TightFour in
/-- **LEMMA A, THE FORM WITH SIX LABELS (VF1, section 4.4).**  The hypotheses of
`Gtz.one_lt_sum_of_light9_two_matching` on the eleven triples and on the gap of the heavy
atoms hold, and each vector has a square norm above one.  If the heavy atoms `a 0, a 2, a 3`
are linearly dependent, the six atom matrices are linearly dependent.  No weight is
necessary.  Real-only. -/
theorem not_linearIndependent_atomMatrix_of_light9_dependent {a : Fin 6 → Fin 3 → ℝ}
    (hheavy : ∀ c, 1 < a c ⬝ᵥ a c) (hdep : ¬ LinearIndependent ℝ ![a 0, a 2, a 3])
    (h123 : IsTightGap (lightTripleGap (a 0) (a 1) (a 2)))
    (h124 : IsTightGap (lightTripleGap (a 0) (a 1) (a 3)))
    (h234 : IsTightGap (lightTripleGap (a 1) (a 2) (a 3)))
    (h135 : IsTightGap (lightTripleGap (a 0) (a 2) (a 4)))
    (h145 : IsTightGap (lightTripleGap (a 0) (a 3) (a 4)))
    (h345 : IsTightGap (lightTripleGap (a 2) (a 3) (a 4)))
    (h136 : IsTightGap (lightTripleGap (a 0) (a 2) (a 5)))
    (h146 : IsTightGap (lightTripleGap (a 0) (a 3) (a 5)))
    (h346 : IsTightGap (lightTripleGap (a 2) (a 3) (a 5)))
    (hH : ¬ (lightTripleGap (a 0) (a 2) (a 3)).PosSemidef)
    (h236 : IsTightGap (lightTripleGap (a 1) (a 2) (a 5)))
    (h245 : IsTightGap (lightTripleGap (a 1) (a 3) (a 4))) :
    ¬ LinearIndependent ℝ (fun c : Fin 6 => atomMatrix (a c)) := by
  intro hind
  have hzero : a 0 ⬝ᵥ (a 2 ⨯₃ a 3) = 0 := by
    by_contra hne
    exact hdep (linearIndependent_of_triple_ne_zero hne)
  obtain ⟨S, hSsym, hS0, q0, q2, q3, q1, q4, q5⟩ := exists_common_quadric_of_coplanar
    (hheavy 0) (hheavy 2) (hheavy 3) (hheavy 1) (hheavy 4) (hheavy 5) hzero
    (isTightGap_of_eq h123 (by simp only [lightTripleGap]; abel)) h135 h136
    (isTightGap_of_eq h124 (by simp only [lightTripleGap]; abel)) h145 h146
    (isTightGap_of_eq h234 (by simp only [lightTripleGap]; abel)) h345 h346 hH
    (isTightGap_of_eq h236 (by simp only [lightTripleGap]; abel)).1
    (isTightGap_of_eq h245 (by simp only [lightTripleGap]; abel)).1
  obtain ⟨stress, hstress0, hstress⟩ := exists_stress_of_commonQuadric a hSsym hS0 (by
    intro c
    fin_cases c
    · exact q0
    · exact q1
    · exact q2
    · exact q3
    · exact q4
    · exact q5)
  exact hstress0 (funext (Fintype.linearIndependent_iff.mp hind stress hstress))

/-! ## The crux form -/

namespace Light9

/-- The sum of a function of the six labels, in the sequence of six distinct labels. -/
theorem sum_six_labels {M : Type*} [AddCommMonoid M] {b₁ b₂ b₃ b₄ b₅ b₆ : Fin 6}
    (hinj : Function.Injective ![b₁, b₂, b₃, b₄, b₅, b₆]) (f : Fin 6 → M) :
    ∑ c, f c = f b₁ + f b₂ + f b₃ + f b₄ + f b₅ + f b₆ := by
  have h := Fintype.sum_bijective ![b₁, b₂, b₃, b₄, b₅, b₆]
    ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩ (fun i => f (![b₁, b₂, b₃, b₄, b₅, b₆] i)) f
    (fun _ => rfl)
  rw [← h, Fin.sum_univ_six]
  rfl

/-- The shifted atom of the tree is the scaled atom of a crux. -/
theorem shiftedAtom_eq_cruxScaledAtom (crux : SixThreeCrux) (c : Fin 6) :
    shiftedAtom crux.design c = cruxScaledAtom crux c := by
  rw [shiftedAtom, cruxScaledAtom, scaledAtomRows_row, smul_smul, div_eq_mul_inv, mul_comm]
  rfl

end Light9

open Light9 LightAtom TightFour in
/-- **A TRIPLE OUTSIDE THE ARGMAX FAMILY HAS A SCALED GAP THAT IS NOT POSITIVE SEMIDEFINITE.**
The gap of the scaled atoms of a triple is the shifted block of the tree minus the identity,
and `Gtz.SixThreeCrux.not_posSemidef_shiftedBlockSum_sub_one_of_notMem` is the inactive law
of the tree. -/
theorem SixThreeCrux.not_posSemidef_cruxScaledGap_of_notMem (crux : SixThreeCrux)
    {x y z : Fin 6} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hnot : ({x, y, z} : Finset (Fin 6))
      ∉ chartArgmaxFamily (chartPointOfDesign crux.design)) :
    ¬ (lightTripleGap (cruxScaledAtom crux x) (cruxScaledAtom crux y)
      (cruxScaledAtom crux z)).PosSemidef := by
  have hcard : ({x, y, z} : Finset (Fin 6)).card = 3 :=
    Finset.card_eq_three.mpr ⟨x, y, z, hxy, hxz, hyz, rfl⟩
  have h := crux.not_posSemidef_shiftedBlockSum_sub_one_of_notMem hcard hnot
  have e : shiftedBlockSum crux.design {x, y, z} - 1
      = lightTripleGap (cruxScaledAtom crux x) (cruxScaledAtom crux y)
        (cruxScaledAtom crux z) := by
    rw [shiftedBlockSum, Finset.sum_insert (by simp [hxy, hxz]),
      Finset.sum_insert (by simp [hyz]), Finset.sum_singleton, shiftedAtom_eq_cruxScaledAtom,
      shiftedAtom_eq_cruxScaledAtom, shiftedAtom_eq_cruxScaledAtom, lightTripleGap]
    abel
  rwa [e] at h

/-- A LIGHT9 configuration with two matching triples (the pattern L9M2) in a family of
triples of `Fin 6`: six distinct labels `b₁, …, b₆` and the eleven triples
`123 124 234 135 145 345 136 146 346 236 245` of the labels in the family.  The heavy labels
are `b₁, b₃, b₄`, and the triple `b₁ b₃ b₄` is free. -/
def IsLight9M2Configuration (family : Finset (Finset (Fin 6))) (b₁ b₂ b₃ b₄ b₅ b₆ : Fin 6) :
    Prop :=
  Function.Injective ![b₁, b₂, b₃, b₄, b₅, b₆] ∧
    {b₁, b₂, b₃} ∈ family ∧ {b₁, b₂, b₄} ∈ family ∧ {b₂, b₃, b₄} ∈ family ∧
    {b₁, b₃, b₅} ∈ family ∧ {b₁, b₄, b₅} ∈ family ∧ {b₃, b₄, b₅} ∈ family ∧
    {b₁, b₃, b₆} ∈ family ∧ {b₁, b₄, b₆} ∈ family ∧ {b₃, b₄, b₆} ∈ family ∧
    {b₂, b₃, b₆} ∈ family ∧ {b₂, b₄, b₅} ∈ family

open Light9 LightAtom TightFour in
/-- **NO CRUX HAS AN L9M2 CONFIGURATION IN ITS ARGMAX FAMILY (CF6 section 4.4, repaired by
VF1).**  If the triple `b₁ b₃ b₄` is in the family, the labels `b₁, b₂, b₃, b₄` are a tight
four-set, against `Gtz.SixThreeCrux.false_of_isTightFourSet`.  If not, the gap of the scaled
atoms of `b₁, b₃, b₄` is not positive semidefinite.  The six atom matrices of a crux are
linearly independent, and no common quadric exists, and Lemma A makes the three heavy scaled
atoms a basis.  Then `Gtz.Light9.one_lt_weight_sum_of_basis` gives a weight sum above one,
against `Σ (t_c + v) = 1 + 6 v < 1`.  Real-only. -/
theorem SixThreeCrux.false_of_light9M2_mem_chartArgmaxFamily (crux : SixThreeCrux)
    {b₁ b₂ b₃ b₄ b₅ b₆ : Fin 6}
    (hconfig : IsLight9M2Configuration (chartArgmaxFamily (chartPointOfDesign crux.design))
      b₁ b₂ b₃ b₄ b₅ b₆) : False := by
  obtain ⟨hinj, m123, m124, m234, m135, m145, m345, m136, m146, m346, m236, m245⟩ := hconfig
  have d : ∀ i j : Fin 6, i ≠ j →
      (![b₁, b₂, b₃, b₄, b₅, b₆] : Fin 6 → Fin 6) i ≠ ![b₁, b₂, b₃, b₄, b₅, b₆] j :=
    fun i j h => hinj.ne h
  have d12 : b₁ ≠ b₂ := d 0 1 (by decide)
  have d13 : b₁ ≠ b₃ := d 0 2 (by decide)
  have d14 : b₁ ≠ b₄ := d 0 3 (by decide)
  have d15 : b₁ ≠ b₅ := d 0 4 (by decide)
  have d16 : b₁ ≠ b₆ := d 0 5 (by decide)
  have d23 : b₂ ≠ b₃ := d 1 2 (by decide)
  have d24 : b₂ ≠ b₄ := d 1 3 (by decide)
  have d25 : b₂ ≠ b₅ := d 1 4 (by decide)
  have d26 : b₂ ≠ b₆ := d 1 5 (by decide)
  have d34 : b₃ ≠ b₄ := d 2 3 (by decide)
  have d35 : b₃ ≠ b₅ := d 2 4 (by decide)
  have d36 : b₃ ≠ b₆ := d 2 5 (by decide)
  have d45 : b₄ ≠ b₅ := d 3 4 (by decide)
  have d46 : b₄ ≠ b₆ := d 3 5 (by decide)
  have d56 : b₅ ≠ b₆ := d 4 5 (by decide)
  by_cases hH : ({b₁, b₃, b₄} : Finset (Fin 6))
      ∈ chartArgmaxFamily (chartPointOfDesign crux.design)
  · exact crux.false_of_isTightFourSet ⟨d12, d13, d14, d23, d24, d34, m123, m124, hH, m234⟩
  · obtain ⟨multiplier, selection, hdata⟩ := crux.exists_multiplier_isChartStationaryData
    have hvneg := crux.hasNegativeChartValue
    have hpos : ∀ c, 0 < crux.design.weight c
        + chartObjective (chartPointOfDesign crux.design) :=
      fun c => crux.weight_add_value_pos hdata c
    have hlt : ∀ c, crux.design.weight c
        + chartObjective (chartPointOfDesign crux.design) < 1 := by
      intro c
      have h1 : crux.design.weight c ≤ ∑ c', crux.design.weight c' :=
        Finset.single_le_sum (fun i _ => (crux.design.weight_pos i).le) (Finset.mem_univ c)
      rw [crux.design.weight_sum_one] at h1
      linarith
    have hheavy := crux.one_lt_cruxScaledAtom_dot
    have hne : ∀ c, cruxScaledAtom crux c ≠ 0 := by
      intro c h0
      have h := hheavy c
      rw [h0, dotProduct_zero] at h
      linarith
    -- the tight triples of the scaled atoms
    have t12a := isTightGap_of_eq (crux.isTightGap_cruxScaledAtom d12 d13 d23 m123)
      (show _ = lightTripleGap (cruxScaledAtom crux b₁) (cruxScaledAtom crux b₃)
        (cruxScaledAtom crux b₂) by simp only [lightTripleGap]; abel)
    have t12b := crux.isTightGap_cruxScaledAtom d13 d15 d35 m135
    have t12c := crux.isTightGap_cruxScaledAtom d13 d16 d36 m136
    have t13a := isTightGap_of_eq (crux.isTightGap_cruxScaledAtom d12 d14 d24 m124)
      (show _ = lightTripleGap (cruxScaledAtom crux b₁) (cruxScaledAtom crux b₄)
        (cruxScaledAtom crux b₂) by simp only [lightTripleGap]; abel)
    have t13b := crux.isTightGap_cruxScaledAtom d14 d15 d45 m145
    have t13c := crux.isTightGap_cruxScaledAtom d14 d16 d46 m146
    have t23a := isTightGap_of_eq (crux.isTightGap_cruxScaledAtom d23 d24 d34 m234)
      (show _ = lightTripleGap (cruxScaledAtom crux b₃) (cruxScaledAtom crux b₄)
        (cruxScaledAtom crux b₂) by simp only [lightTripleGap]; abel)
    have t23b := crux.isTightGap_cruxScaledAtom d34 d35 d45 m345
    have t23c := crux.isTightGap_cruxScaledAtom d34 d36 d46 m346
    have hHgap := crux.not_posSemidef_cruxScaledGap_of_notMem d13 d14 d34 hH
    have hm2 := isTightGap_of_eq (crux.isTightGap_cruxScaledAtom d23 d26 d36 m236)
      (show _ = lightTripleGap (cruxScaledAtom crux b₃) (cruxScaledAtom crux b₂)
        (cruxScaledAtom crux b₆) by simp only [lightTripleGap]; abel)
    have hm3 := isTightGap_of_eq (crux.isTightGap_cruxScaledAtom d24 d25 d45 m245)
      (show _ = lightTripleGap (cruxScaledAtom crux b₄) (cruxScaledAtom crux b₂)
        (cruxScaledAtom crux b₅) by simp only [lightTripleGap]; abel)
    have hm1 := crux.not_posDef_cruxScaledGap d15 d16 d56
    -- the three heavy scaled atoms are a basis
    have hbasis : cruxScaledAtom crux b₁
        ⬝ᵥ (cruxScaledAtom crux b₃ ⨯₃ cruxScaledAtom crux b₄) ≠ 0 := by
      intro hzero
      obtain ⟨S, hSsym, hS0, q1, q3, q4, q2, q5, q6⟩ := exists_common_quadric_of_coplanar
        (hheavy b₁) (hheavy b₃) (hheavy b₄) (hheavy b₂) (hheavy b₅) (hheavy b₆) hzero t12a t12b
        t12c t13a t13b t13c t23a t23b t23c hHgap hm2.1 hm3.1
      have hscale : ∀ c, cruxScaledAtom crux c ⬝ᵥ (S *ᵥ cruxScaledAtom crux c) = 0 →
          crux.design.atom c ⬝ᵥ (S *ᵥ crux.design.atom c) = 0 := by
        intro c h
        rw [cruxScaledAtom, smul_reading] at h
        have hκ : 0 < Real.sqrt (crux.design.weight c) / Real.sqrt (crux.design.weight c
            + chartObjective (chartPointOfDesign crux.design)) :=
          div_pos (Real.sqrt_pos.mpr (crux.design.weight_pos c)) (Real.sqrt_pos.mpr (hpos c))
        exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hκ.ne' hκ.ne')
      have hquad : ∀ c, crux.design.atom c ⬝ᵥ (S *ᵥ crux.design.atom c) = 0 := by
        intro c
        obtain ⟨i, rfl⟩ := (Finite.injective_iff_surjective.mp hinj) c
        fin_cases i
        · exact hscale _ q1
        · exact hscale _ q2
        · exact hscale _ q3
        · exact hscale _ q4
        · exact hscale _ q5
        · exact hscale _ q6
      exact hS0 (hasNoCommonQuadric_of_stressFree crux.design
        (fun stress hstress => crux.stress_eq_zero hstress) S hSsym hquad)
    -- the Parseval identity and the weight sum in the sequence of the labels
    have hP := crux.sum_smul_atomMatrix_cruxScaledAtom
    rw [sum_six_labels hinj] at hP
    have hW := crux.sum_weight_add_value
    rw [sum_six_labels hinj] at hW
    have hpars : (crux.design.weight b₁ + chartObjective (chartPointOfDesign crux.design))
          • atomMatrix (cruxScaledAtom crux b₁)
        + (crux.design.weight b₃ + chartObjective (chartPointOfDesign crux.design))
          • atomMatrix (cruxScaledAtom crux b₃)
        + (crux.design.weight b₄ + chartObjective (chartPointOfDesign crux.design))
          • atomMatrix (cruxScaledAtom crux b₄)
        + (crux.design.weight b₂ + chartObjective (chartPointOfDesign crux.design))
          • atomMatrix (cruxScaledAtom crux b₂)
        + (crux.design.weight b₅ + chartObjective (chartPointOfDesign crux.design))
          • atomMatrix (cruxScaledAtom crux b₅)
        + (crux.design.weight b₆ + chartObjective (chartPointOfDesign crux.design))
          • atomMatrix (cruxScaledAtom crux b₆) = 1 := by
      rw [← hP]
      abel
    have h := one_lt_weight_sum_of_basis (hpos b₁) (hpos b₃) (hpos b₄) (hlt b₁) (hlt b₃)
      (hlt b₄) (hpos b₂) (hpos b₅) (hpos b₆) hpars (hheavy b₁) (hheavy b₃) (hheavy b₄) (hne b₂)
      (hne b₅) (hne b₆) hbasis t12a t12b t12c t13a t13b t13c t23a t23b t23c hHgap hm2 hm3 hm1
    linarith

/-! ## The rung thirteen: the count lemma -/

namespace RungThirteen

open RungFourteen

/-- Each triple of `Fin 6` is one of the twenty triples. -/
theorem triple_cases : ∀ B : Finset (Fin 6), B.card = 3 →
    B = {0, 1, 2} ∨ B = {0, 1, 3} ∨ B = {0, 1, 4} ∨ B = {0, 1, 5} ∨ B = {0, 2, 3} ∨
    B = {0, 2, 4} ∨ B = {0, 2, 5} ∨ B = {0, 3, 4} ∨ B = {0, 3, 5} ∨ B = {0, 4, 5} ∨
    B = {1, 2, 3} ∨ B = {1, 2, 4} ∨ B = {1, 2, 5} ∨ B = {1, 3, 4} ∨ B = {1, 3, 5} ∨
    B = {1, 4, 5} ∨ B = {2, 3, 4} ∨ B = {2, 3, 5} ∨ B = {2, 4, 5} ∨ B = {3, 4, 5} := by
  decide

/-- The labels `b` give an N10254 pattern with no triple in the family `M0` of missing triples. -/
def AvoidsN10254 (M0 : Finset (Finset (Fin 6))) (b : Fin 6 → Fin 6) : Prop :=
  {b 0, b 1, b 2} ∉ M0 ∧ {b 0, b 1, b 3} ∉ M0 ∧ {b 0, b 1, b 5} ∉ M0 ∧ {b 0, b 3, b 4} ∉ M0 ∧
    {b 0, b 3, b 5} ∉ M0 ∧ {b 0, b 4, b 5} ∉ M0 ∧ {b 1, b 2, b 3} ∉ M0 ∧ {b 1, b 2, b 5} ∉ M0 ∧
    {b 1, b 3, b 4} ∉ M0 ∧ {b 2, b 3, b 4} ∉ M0

/-- The labels `b` give an L9M2 pattern with no triple in the family `M0` of missing triples. -/
def AvoidsL9M2 (M0 : Finset (Finset (Fin 6))) (b : Fin 6 → Fin 6) : Prop :=
  {b 0, b 1, b 2} ∉ M0 ∧ {b 0, b 1, b 3} ∉ M0 ∧ {b 1, b 2, b 3} ∉ M0 ∧ {b 0, b 2, b 4} ∉ M0 ∧
    {b 0, b 3, b 4} ∉ M0 ∧ {b 2, b 3, b 4} ∉ M0 ∧ {b 0, b 2, b 5} ∉ M0 ∧ {b 0, b 3, b 5} ∉ M0 ∧
    {b 2, b 3, b 5} ∉ M0 ∧ {b 1, b 2, b 5} ∉ M0 ∧ {b 1, b 3, b 4} ∉ M0

/-- The five missing triples that each case holds, in the index labels. -/
def baseFive : Finset (Finset (Fin 6)) := {{3, 4, 5}, {2, 4, 5}, {1, 2, 3}, {0, 1, 4}, {0, 1, 5}}

/-- A family of seven triples has no subfamily of eight triples. -/
theorem false_of_eight {M0 S : Finset (Finset (Fin 6))} (hcard : M0.card = 7) (hS : S ⊆ M0)
    (h8 : 8 ≤ S.card) : False := by
  have h := Finset.card_le_card hS
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **THE INDEX CORE OF THE RUNG THIRTEEN.**  A family `M0` of seven triples of `Fin 6` holds
`345`, `245` and `123`, and each triple of `M0` that does not contain the label `0` is one of these
three.  Each pair of labels is in a triple of `M0`, and each pair of labels is outside a
triple of `M0`.  Then six distinct labels give an N10254 pattern or an L9M2 pattern with no
triple in `M0`.

The proof.  The pairs `1 4` and `1 5` give `014` and `015`.  If `023` is in `M0`, the
seventh triple has one of seven values, and each value has an N10254 pattern.  If not, the
four-sets `0234` and `0235` and the pairs `0 2` and `0 3` leave two families, and each one
has an L9M2 pattern. -/
theorem index_core (M0 : Finset (Finset (Fin 6))) (hM3 : ∀ B ∈ M0, B.card = 3)
    (hcard : M0.card = 7) (h345 : ({3, 4, 5} : Finset (Fin 6)) ∈ M0)
    (h245 : ({2, 4, 5} : Finset (Fin 6)) ∈ M0) (h123 : ({1, 2, 3} : Finset (Fin 6)) ∈ M0)
    (hav : ∀ B ∈ M0, (0 : Fin 6) ∉ B → B = {3, 4, 5} ∨ B = {2, 4, 5} ∨ B = {1, 2, 3})
    (hpair : ∀ p q : Fin 6, p ≠ q → ∃ B ∈ M0, p ∈ B ∧ q ∈ B)
    (hfour : ∀ p q : Fin 6, p ≠ q → ∃ B ∈ M0, p ∉ B ∧ q ∉ B) :
    ∃ b : Fin 6 → Fin 6, Function.Injective b ∧ (AvoidsN10254 M0 b ∨ AvoidsL9M2 M0 b) := by
  have h014 : ({0, 1, 4} : Finset (Fin 6)) ∈ M0 := by
    obtain ⟨B, hB, h1, h4⟩ := hpair 1 4 (by decide)
    rcases triple_cases B (hM3 B hB) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact hB
      | (exfalso; revert h1 h4; decide)
      | (exfalso; have h := hav _ hB (by decide); revert h; decide)
  have h015 : ({0, 1, 5} : Finset (Fin 6)) ∈ M0 := by
    obtain ⟨B, hB, h1, h5⟩ := hpair 1 5 (by decide)
    rcases triple_cases B (hM3 B hB) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact hB
      | (exfalso; revert h1 h5; decide)
      | (exfalso; have h := hav _ hB (by decide); revert h; decide)
  have hsub5 : baseFive ⊆ M0 := by
    intro B hB
    simp only [baseFive, Finset.mem_insert, Finset.mem_singleton] at hB
    rcases hB with rfl | rfl | rfl | rfl | rfl <;> assumption
  by_cases h023 : ({0, 2, 3} : Finset (Fin 6)) ∈ M0
  · -- the seventh triple
    have hsub6 : insert {0, 2, 3} baseFive ⊆ M0 := Finset.insert_subset h023 hsub5
    obtain ⟨R, hR, hRS⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := insert {0, 2, 3} baseFive) (t := M0) (by rw [hcard]; decide)
    rcases triple_cases R (hM3 R hR) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | (exfalso; exact hRS (by decide))
      | (exfalso; have h := hav _ hR (by decide); revert h; decide)
      | (obtain rfl := Finset.eq_of_subset_of_card_le (Finset.insert_subset hR hsub6)
            (by rw [hcard]; decide)
         first
         | exact ⟨![0, 3, 1, 4, 2, 5], by decide, Or.inl (by unfold AvoidsN10254; decide)⟩
         | exact ⟨![0, 2, 1, 4, 3, 5], by decide, Or.inl (by unfold AvoidsN10254; decide)⟩
         | exact ⟨![1, 3, 0, 5, 2, 4], by decide, Or.inl (by unfold AvoidsN10254; decide)⟩
         | exact ⟨![1, 3, 0, 4, 2, 5], by decide, Or.inl (by unfold AvoidsN10254; decide)⟩
         | exact ⟨![1, 2, 0, 5, 3, 4], by decide, Or.inl (by unfold AvoidsN10254; decide)⟩
         | exact ⟨![1, 2, 0, 4, 3, 5], by decide, Or.inl (by unfold AvoidsN10254; decide)⟩)
  · -- the four-sets 0234 and 0235, and the pairs 0 2 and 0 3
    have hc : ({0, 2, 4} : Finset (Fin 6)) ∈ M0 ∨ ({0, 3, 4} : Finset (Fin 6)) ∈ M0 := by
      obtain ⟨B, hB, h1, h5⟩ := hfour 1 5 (by decide)
      rcases triple_cases B (hM3 B hB) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first
        | exact Or.inl hB
        | exact Or.inr hB
        | exact absurd hB h023
        | (exfalso; revert h1 h5; decide)
        | (exfalso; have h := hav _ hB (by decide); revert h; decide)
    have hd : ({0, 2, 5} : Finset (Fin 6)) ∈ M0 ∨ ({0, 3, 5} : Finset (Fin 6)) ∈ M0 := by
      obtain ⟨B, hB, h1, h4⟩ := hfour 1 4 (by decide)
      rcases triple_cases B (hM3 B hB) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first
        | exact Or.inl hB
        | exact Or.inr hB
        | exact absurd hB h023
        | (exfalso; revert h1 h4; decide)
        | (exfalso; have h := hav _ hB (by decide); revert h; decide)
    have hy : ({0, 1, 2} : Finset (Fin 6)) ∈ M0 ∨ ({0, 2, 4} : Finset (Fin 6)) ∈ M0 ∨
        ({0, 2, 5} : Finset (Fin 6)) ∈ M0 := by
      obtain ⟨B, hB, h0, h2⟩ := hpair 0 2 (by decide)
      rcases triple_cases B (hM3 B hB) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first
        | exact Or.inl hB
        | exact Or.inr (Or.inl hB)
        | exact Or.inr (Or.inr hB)
        | exact absurd hB h023
        | (exfalso; revert h0 h2; decide)
    have hz : ({0, 1, 3} : Finset (Fin 6)) ∈ M0 ∨ ({0, 3, 4} : Finset (Fin 6)) ∈ M0 ∨
        ({0, 3, 5} : Finset (Fin 6)) ∈ M0 := by
      obtain ⟨B, hB, h0, h3⟩ := hpair 0 3 (by decide)
      rcases triple_cases B (hM3 B hB) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first
        | exact Or.inl hB
        | exact Or.inr (Or.inl hB)
        | exact Or.inr (Or.inr hB)
        | exact absurd hB h023
        | (exfalso; revert h0 h3; decide)
    rcases hc with h024 | h034
    · rcases hd with h025 | h035
      · exfalso
        rcases hz with h | h | h <;>
          exact false_of_eight hcard (Finset.insert_subset h (Finset.insert_subset h025
            (Finset.insert_subset h024 hsub5))) (by decide)
      · obtain rfl := Finset.eq_of_subset_of_card_le
          (Finset.insert_subset h035 (Finset.insert_subset h024 hsub5)) (by rw [hcard]; decide)
        exact ⟨![1, 0, 2, 3, 4, 5], by decide, Or.inr (by unfold AvoidsL9M2; decide)⟩
    · rcases hd with h025 | h035
      · obtain rfl := Finset.eq_of_subset_of_card_le
          (Finset.insert_subset h025 (Finset.insert_subset h034 hsub5)) (by rw [hcard]; decide)
        exact ⟨![1, 0, 2, 3, 5, 4], by decide, Or.inr (by unfold AvoidsL9M2; decide)⟩
      · exfalso
        rcases hy with h | h | h <;>
          exact false_of_eight hcard (Finset.insert_subset h (Finset.insert_subset h035
            (Finset.insert_subset h034 hsub5))) (by decide)

/-- The image of the index set of a set of labels is the set of labels. -/
theorem image_filter_eq {σ : Fin 6 → Fin 6} (hsurj : Function.Surjective σ)
    (R : Finset (Fin 6)) : Finset.image σ (Finset.univ.filter fun i => σ i ∈ R) = R := by
  ext c
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact hi
  · intro hc
    obtain ⟨i, rfl⟩ := hsurj c
    exact ⟨i, hc, rfl⟩

end RungThirteen

open RungFourteen RungThirteen in
/-- **THIRTEEN TRIPLES WITH NO TIGHT FOUR-SET AND NO PAIR STAR HOLD N10254 OR L9M2.**  A
family of thirteen triples of `Fin 6` has no tight four-set, and each pair of labels has a
third label with the triple outside the family.  Then the family contains an N10254
configuration or an L9M2 configuration.

The proof.  The seven missing triples meet each four-set and cover each pair.  For each label, three
or more missing triples do not contain the label.  The count sum is `21`, and some label `t`
has three and no more (`Gtz.RungFourteen.avoid_ge_three`, `Gtz.RungFourteen.avoid_sum`).  The lemmas
`Gtz.RungFourteen.exists_start` and `Gtz.RungFourteen.third_triple` give labels
`t, x, y, z, u, w` with the three missing triples `z u w`, `y u w`, `x y z` that do not contain `t`.
The pull-back of the missing triples by these labels satisfies the hypotheses of
`Gtz.RungThirteen.index_core`.  An exhaustive count by script (not a kernel fact) finds 540
such families, in three classes. -/
theorem exists_n10254_or_light9M2_of_thirteen (family : Finset (Finset (Fin 6)))
    (hfamily : ∀ T ∈ family, T.card = 3) (hcard : family.card = 13)
    (hT : ∀ w x y z : Fin 6, ¬ IsTightFourSet family w x y z)
    (hS : ∀ p q : Fin 6, p ≠ q →
      ∃ x : Fin 6, x ≠ p ∧ x ≠ q ∧ ({p, q, x} : Finset (Fin 6)) ∉ family) :
    (∃ b₁ b₂ b₃ b₄ b₅ b₆ : Fin 6, IsN10254Configuration family b₁ b₂ b₃ b₄ b₅ b₆) ∨
      (∃ b₁ b₂ b₃ b₄ b₅ b₆ : Fin 6, IsLight9M2Configuration family b₁ b₂ b₃ b₄ b₅ b₆) := by
  have hsub : family ⊆ Finset.powersetCard 3 (Finset.univ : Finset (Fin 6)) :=
    fun T hT => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hfamily T hT⟩
  have hallCard : (Finset.powersetCard 3 (Finset.univ : Finset (Fin 6))).card = 20 := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rfl
  obtain ⟨M, hMdef⟩ : ∃ M : Finset (Finset (Fin 6)),
      M = Finset.powersetCard 3 (Finset.univ : Finset (Fin 6)) \ family := ⟨_, rfl⟩
  have hMcard : M.card = 7 := by
    rw [hMdef, Finset.card_sdiff_of_subset hsub, hallCard, hcard]
  have hM3 : ∀ T ∈ M, T.card = 3 := fun T hT => by
    rw [hMdef] at hT
    exact (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hT).1).2
  have hmem : ∀ T : Finset (Fin 6), T.card = 3 → T ∉ family → T ∈ M := fun T hT hTF => by
    rw [hMdef]
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hT⟩, hTF⟩
  have hin : ∀ T : Finset (Fin 6), T.card = 3 → T ∉ M → T ∈ family := fun T hT hTM => by
    by_contra hTF
    exact hTM (hmem T hT hTF)
  have hcov4 : ∀ t s : Fin 6, s ≠ t → ∃ R ∈ M, t ∉ R ∧ s ∉ R := by
    intro t s hst
    obtain ⟨R, hRc, hRF, htR, hsR⟩ := cover_of_not_tight family hT hst
    exact ⟨R, hmem R hRc hRF, htR, hsR⟩
  have hcov2 : ∀ p q : Fin 6, p ≠ q → ∃ R ∈ M, p ∈ R ∧ q ∈ R := by
    intro p q hpq
    obtain ⟨x, hxp, hxq, hx⟩ := hS p q hpq
    exact ⟨{p, q, x}, hmem _ (Finset.card_eq_three.mpr ⟨p, q, x, hpq, hxp.symm, hxq.symm, rfl⟩) hx,
      by simp, by simp⟩
  -- a label that three missing triples, and no more, do not contain
  have hge := fun t : Fin 6 => avoid_ge_three M hM3 t (hcov4 t)
  obtain ⟨t, hle⟩ : ∃ t : Fin 6, (M.filter fun T => t ∉ T).card ≤ 3 := by
    by_contra hno
    push Not at hno
    have hsum := avoid_sum M hM3
    have hlow : ∑ _t : Fin 6, 4 ≤ ∑ t : Fin 6, (M.filter fun T => t ∉ T).card :=
      Finset.sum_le_sum fun t _ => hno t
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hlow
    omega
  obtain ⟨x, y, z, u, w, hσ, h₁, h₂⟩ := exists_start M hM3 t (hge t)
  obtain ⟨m₃, Av⟩ := third_triple M hσ hM3 hle (hcov4 t) h₁ h₂
  -- the labels as a map
  obtain ⟨σ, hσdef⟩ : ∃ σ : Fin 6 → Fin 6, σ = ![t, x, y, z, u, w] := ⟨_, rfl⟩
  rw [← hσdef] at hσ
  have hsurj : Function.Surjective σ := Finite.injective_iff_surjective.mp hσ
  have himg : ∀ i j k : Fin 6, ({σ i, σ j, σ k} : Finset (Fin 6))
      = Finset.image σ {i, j, k} := by
    intro i j k
    simp [Finset.image_insert, Finset.image_singleton]
  have e0 : σ 0 = t := by rw [hσdef]; rfl
  have e1 : σ 1 = x := by rw [hσdef]; rfl
  have e2 : σ 2 = y := by rw [hσdef]; rfl
  have e3 : σ 3 = z := by rw [hσdef]; rfl
  have e4 : σ 4 = u := by rw [hσdef]; rfl
  have e5 : σ 5 = w := by rw [hσdef]; rfl
  have i345 : ({z, u, w} : Finset (Fin 6)) = Finset.image σ {3, 4, 5} := by
    rw [← himg, e3, e4, e5]
  have i245 : ({y, u, w} : Finset (Fin 6)) = Finset.image σ {2, 4, 5} := by
    rw [← himg, e2, e4, e5]
  have i123 : ({x, y, z} : Finset (Fin 6)) = Finset.image σ {1, 2, 3} := by
    rw [← himg, e1, e2, e3]
  -- the pull-back of the missing triples
  obtain ⟨M0, hM0def⟩ : ∃ M0 : Finset (Finset (Fin 6)), M0
      = (Finset.powersetCard 3 (Finset.univ : Finset (Fin 6))).filter
        (fun B => Finset.image σ B ∈ M) := ⟨_, rfl⟩
  have hM0mem : ∀ B : Finset (Fin 6), B ∈ M0 ↔ B.card = 3 ∧ Finset.image σ B ∈ M := by
    intro B
    rw [hM0def, Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨Finset.subset_univ B, h.1⟩, h.2⟩⟩
  have hpull : ∀ R ∈ M, ∃ B ∈ M0, Finset.image σ B = R ∧ ∀ i, i ∈ B ↔ σ i ∈ R := by
    intro R hR
    have himage := image_filter_eq hsurj R
    refine ⟨Finset.univ.filter fun i => σ i ∈ R, (hM0mem _).mpr ⟨?_, ?_⟩, himage, fun i => ?_⟩
    · rw [← Finset.card_image_of_injective _ hσ, himage]
      exact hM3 R hR
    · rw [himage]
      exact hR
    · simp
  have hM0card : M0.card = 7 := by
    rw [← hMcard]
    refine Finset.card_bij (fun B _ => Finset.image σ B) (fun B hB => ((hM0mem B).mp hB).2)
      (fun B₁ _ B₂ _ h => Finset.image_injective hσ h) fun R hR => ?_
    obtain ⟨B, hB, hBR, -⟩ := hpull R hR
    exact ⟨B, hB, hBR⟩
  have hM03 : ∀ B ∈ M0, B.card = 3 := fun B hB => ((hM0mem B).mp hB).1
  have m345 : ({3, 4, 5} : Finset (Fin 6)) ∈ M0 :=
    (hM0mem _).mpr ⟨by decide, by rw [← i345]; exact h₁⟩
  have m245 : ({2, 4, 5} : Finset (Fin 6)) ∈ M0 :=
    (hM0mem _).mpr ⟨by decide, by rw [← i245]; exact h₂⟩
  have m123 : ({1, 2, 3} : Finset (Fin 6)) ∈ M0 :=
    (hM0mem _).mpr ⟨by decide, by rw [← i123]; exact m₃⟩
  have hav : ∀ B ∈ M0, (0 : Fin 6) ∉ B → B = {3, 4, 5} ∨ B = {2, 4, 5} ∨ B = {1, 2, 3} := by
    intro B hB h0
    have hBM := ((hM0mem B).mp hB).2
    have ht : t ∉ Finset.image σ B := by
      intro htB
      obtain ⟨i, hi, hit⟩ := Finset.mem_image.mp htB
      rw [← e0] at hit
      exact h0 (hσ hit ▸ hi)
    rcases Av _ hBM ht with h | h | h
    · exact Or.inl (Finset.image_injective hσ (h.trans i345))
    · exact Or.inr (Or.inl (Finset.image_injective hσ (h.trans i245)))
    · exact Or.inr (Or.inr (Finset.image_injective hσ (h.trans i123)))
  have hpair : ∀ p q : Fin 6, p ≠ q → ∃ B ∈ M0, p ∈ B ∧ q ∈ B := by
    intro p q hpq
    obtain ⟨R, hR, hpR, hqR⟩ := hcov2 (σ p) (σ q) (hσ.ne hpq)
    obtain ⟨B, hB, -, hiff⟩ := hpull R hR
    exact ⟨B, hB, (hiff p).mpr hpR, (hiff q).mpr hqR⟩
  have hfour : ∀ p q : Fin 6, p ≠ q → ∃ B ∈ M0, p ∉ B ∧ q ∉ B := by
    intro p q hpq
    obtain ⟨R, hR, hpR, hqR⟩ := hcov4 (σ p) (σ q) (hσ.ne hpq.symm)
    obtain ⟨B, hB, -, hiff⟩ := hpull R hR
    exact ⟨B, hB, fun h => hpR ((hiff p).mp h), fun h => hqR ((hiff q).mp h)⟩
  obtain ⟨b, hb, hpat⟩ := index_core M0 hM03 hM0card m345 m245 m123 hav hpair hfour
  -- the pattern in the family
  have hinj : Function.Injective (![σ (b 0), σ (b 1), σ (b 2), σ (b 3), σ (b 4), σ (b 5)] :
      Fin 6 → Fin 6) := by
    have e : (![σ (b 0), σ (b 1), σ (b 2), σ (b 3), σ (b 4), σ (b 5)] : Fin 6 → Fin 6)
        = σ ∘ b := by
      funext i
      fin_cases i <;> rfl
    rw [e]
    exact hσ.comp hb
  have mem : ∀ i j k : Fin 6, i ≠ j → i ≠ k → j ≠ k →
      ({b i, b j, b k} : Finset (Fin 6)) ∉ M0 →
      ({σ (b i), σ (b j), σ (b k)} : Finset (Fin 6)) ∈ family := by
    intro i j k hij hik hjk hnot
    have hc3 : ({b i, b j, b k} : Finset (Fin 6)).card = 3 :=
      Finset.card_eq_three.mpr ⟨b i, b j, b k, hb.ne hij, hb.ne hik, hb.ne hjk, rfl⟩
    rw [himg]
    refine hin _ (by rw [Finset.card_image_of_injective _ hσ, hc3]) fun hM => ?_
    exact hnot ((hM0mem _).mpr ⟨hc3, hM⟩)
  rcases hpat with hN | hL
  · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := hN
    exact Or.inl ⟨σ (b 0), σ (b 1), σ (b 2), σ (b 3), σ (b 4), σ (b 5), hinj,
      mem 0 1 2 (by decide) (by decide) (by decide) a1,
      mem 0 1 3 (by decide) (by decide) (by decide) a2,
      mem 0 1 5 (by decide) (by decide) (by decide) a3,
      mem 0 3 4 (by decide) (by decide) (by decide) a4,
      mem 0 3 5 (by decide) (by decide) (by decide) a5,
      mem 0 4 5 (by decide) (by decide) (by decide) a6,
      mem 1 2 3 (by decide) (by decide) (by decide) a7,
      mem 1 2 5 (by decide) (by decide) (by decide) a8,
      mem 1 3 4 (by decide) (by decide) (by decide) a9,
      mem 2 3 4 (by decide) (by decide) (by decide) a10⟩
  · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := hL
    exact Or.inr ⟨σ (b 0), σ (b 1), σ (b 2), σ (b 3), σ (b 4), σ (b 5), hinj,
      mem 0 1 2 (by decide) (by decide) (by decide) a1,
      mem 0 1 3 (by decide) (by decide) (by decide) a2,
      mem 1 2 3 (by decide) (by decide) (by decide) a3,
      mem 0 2 4 (by decide) (by decide) (by decide) a4,
      mem 0 3 4 (by decide) (by decide) (by decide) a5,
      mem 2 3 4 (by decide) (by decide) (by decide) a6,
      mem 0 2 5 (by decide) (by decide) (by decide) a7,
      mem 0 3 5 (by decide) (by decide) (by decide) a8,
      mem 2 3 5 (by decide) (by decide) (by decide) a9,
      mem 1 2 5 (by decide) (by decide) (by decide) a10,
      mem 1 3 4 (by decide) (by decide) (by decide) a11⟩

/-- **THIRTEEN TRIPLES HOLD A TIGHT FOUR-SET, A PAIR STAR, AN N10254 CONFIGURATION OR AN L9M2
CONFIGURATION.**  Each family of thirteen or more triples of `Fin 6` contains one of these
four patterns.  A family of fourteen or more triples holds a tight four-set or an N10254
configuration (`Gtz.exists_tightFourSet_or_n10254_of_fourteen_le_card`).  A family of
thirteen triples with no tight four-set and no pair star is the case of
`Gtz.exists_n10254_or_light9M2_of_thirteen`. -/
theorem exists_pattern_of_thirteen_le_card (family : Finset (Finset (Fin 6)))
    (hfamily : ∀ T ∈ family, T.card = 3) (hcard : 13 ≤ family.card) :
    (∃ w x y z : Fin 6, IsTightFourSet family w x y z) ∨
      (∃ p q : Fin 6, p ≠ q ∧
        ∀ x : Fin 6, x ≠ p → x ≠ q → ({p, q, x} : Finset (Fin 6)) ∈ family) ∨
      (∃ b₁ b₂ b₃ b₄ b₅ b₆ : Fin 6, IsN10254Configuration family b₁ b₂ b₃ b₄ b₅ b₆) ∨
      (∃ b₁ b₂ b₃ b₄ b₅ b₆ : Fin 6, IsLight9M2Configuration family b₁ b₂ b₃ b₄ b₅ b₆) := by
  by_cases hT : ∃ w x y z : Fin 6, IsTightFourSet family w x y z
  · exact Or.inl hT
  by_cases hS : ∃ p q : Fin 6, p ≠ q ∧
      ∀ x : Fin 6, x ≠ p → x ≠ q → ({p, q, x} : Finset (Fin 6)) ∈ family
  · exact Or.inr (Or.inl hS)
  right
  right
  push Not at hT hS
  rcases Nat.lt_or_ge family.card 14 with h13 | h14
  · exact exists_n10254_or_light9M2_of_thirteen family hfamily (by omega) hT hS
  · rcases exists_tightFourSet_or_n10254_of_fourteen_le_card family hfamily h14 with
      ⟨w, x, y, z, h⟩ | h
    · exact absurd h (hT w x y z)
    · exact Or.inl h

/-! ## The rung thirteen -/

/-- **A MAXIMUM OF TWELVE ACTIVE BLOCKS AT A CRUX.**  A crux with thirteen or more argmax
triples holds a tight four-set, a pair star, an N10254 configuration or an L9M2 configuration
in its argmax family (`Gtz.exists_pattern_of_thirteen_le_card`).  No crux holds one
(`Gtz.SixThreeCrux.false_of_isTightFourSet`,
`Gtz.SixThreeCrux.false_of_forall_pairStar_mem_chartArgmaxFamily`,
`Gtz.SixThreeCrux.false_of_n10254_mem_chartArgmaxFamily`,
`Gtz.SixThreeCrux.false_of_light9M2_mem_chartArgmaxFamily`).  Real-only. -/
theorem SixThreeCrux.card_chartArgmaxFamily_le_twelve (crux : SixThreeCrux) :
    (chartArgmaxFamily (chartPointOfDesign crux.design)).card ≤ 12 := by
  by_contra hmany
  have hfamily : ∀ T ∈ chartArgmaxFamily (chartPointOfDesign crux.design), T.card = 3 :=
    fun T hT => ((mem_chartArgmaxFamily_iff _ T).mp hT).1
  rcases exists_pattern_of_thirteen_le_card _ hfamily (by omega) with
    ⟨w, x, y, z, h⟩ | ⟨p, q, hpq, hstar⟩ | ⟨b₁, b₂, b₃, b₄, b₅, b₆, h⟩ |
    ⟨b₁, b₂, b₃, b₄, b₅, b₆, h⟩
  · exact crux.false_of_isTightFourSet h
  · exact crux.false_of_forall_pairStar_mem_chartArgmaxFamily hpq hstar
  · exact crux.false_of_n10254_mem_chartArgmaxFamily h
  · exact crux.false_of_light9M2_mem_chartArgmaxFamily h

/-- **THE RUNGS THIRTEEN TO TWENTY OF THE INDEX LADDER.**  No `(6,3)` counterexample has
thirteen or more active blocks.  With `Gtz.SixThreeCrux.six_le_card_chartArgmaxFamily` the remaining
counts of the ladder are `6` to `12`.
Real-only. -/
theorem isSixThreeActiveCountExcluded_of_thirteen_le (count : ℕ) (hcount : 13 ≤ count) :
    IsSixThreeActiveCountExcluded count := by
  intro crux hequal
  have hceiling := crux.card_chartArgmaxFamily_le_twelve
  omega

end Gtz
