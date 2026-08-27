/-
Copyright (c) 2026 Grigory Evko. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Gtz.Wave.PrimitiveTieSharpTransport
import Gtz.Wave.NaimarkDualExistence
import Gtz.Wave.KOneAnchor
import Gtz.Wave.EscapeFamilyCensus

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

/-!
# The anchored `(5,3)` question is a rank-two question

`Gtz.Wave.EscapeFamilyCensus` reduces the one-zero stratum of the closed
anchored packages to one question: can a `(5,3)` tie carry a pair anchor — a
unit `w` with `(M_y + M_z) w = w` on two of its atoms?  This module transports
that question DOWN to rank two, exactly, through the sharp Naimark duality.

## The bridge

The sharp design of a `(5,3)` design is a `(5,2)` design on the same weights
(`Gtz.naimarkSharpDesign`), and a tie passes to it
(`Gtz.isTie_naimarkSharpDesign_of_isTie`).  The new content is the DETERMINANT
BRIDGE: for every design `D`, every Naimark dual `N` of corank two and every
sharp frame `F`, and every label pair `{y, z}`,

  `(1 - t_y)(1 - t_z) · det(S'_{{y,z}ᶜ} - 1) = det(whiten)² · t_y t_z · q_yz`

where `S'` is the subset sum of the SHARP design and
`q_yz = (ℓ_y - 1)(ℓ_z - 1) - ⟨g_y, g_z⟩²` is the pair gap minor of `D`
(`Gtz.naimarkSharp_complPair_gap_det`).  The three positive factors never
vanish, so the pair minor of `D` VANISHES exactly when the complementary
triple of the sharp design has a SINGULAR gap.  An anchored pair sits on the
discriminant (`Gtz.pairAnchor_wedge_eq`), so an anchored `(5,3)` tie forces
its sharp `(5,2)` tie to carry a triple whose `2 × 2` gap determinant is zero
— a triple whose unweighted frame operator has eigenvalue exactly one.

The same identity holds one rank up
(`Gtz.naimarkSharp_complPair_gap_det_sixThree`): at `(6,3)` every pair gap
minor of the selector reads, up to positive factors, as the gap determinant of
the complementary FOUR-SET of the sharp design, and the two signs agree
(`Gtz.pairGapMinor_pos_iff_sharp_complGap_det_pos`).

## The reduced target, and the wiring

`Gtz.FiveTwoTieTripleGapRegular` names the rank-two statement: at every
`(5,2)` tie, every triple of atoms has a nonsingular gap,
`det(S_T - 1) ≠ 0`.  CLOSED: `Gtz.fiveTwoTieTripleGapRegular_holds` in
`Gtz.Ties.RankTwoTieStructure` proves it, so each conditional theorem below
has an unconditional successor there
(`Gtz.no_pairAnchor_of_isTie_fiveThree_unconditional`,
`Gtz.closedPackage_zero_pattern`).  Under it:

* `Gtz.no_pairAnchor_of_isTie_fiveThree` — NO `(5,3)` tie carries a pair
  anchor.  This was the named conjecture of the census, with the corank-one
  template one corank up: at `(4,3)` the tie factor `(k-1)² = 4` collides with
  the anchor factor one (`Gtz.corankOne_isTie_no_pair_anchor`); at `(5,3)` no
  fixed factor exists, and the collision moves to the rank-two dual.
* `Gtz.closedPackage_liveWeight_eq_zero_of_zero_weight` — the one-zero
  stratum CLOSES: a closed anchored package with a zero weight anywhere has a
  zero weight ON THE LIVE PAIR.  The proof pins the support `(5,3)` design as
  a tie (weak dominator from `Gtz.gtzWeighted_corank_two`, refusals from the
  package) and feeds the package's own anchor to the kill.
* `Gtz.closedPackage_zero_pattern_of_regular` — the combined census: under
  the rank-two statement, every closed anchored package has all weights
  positive or a live weight at zero.  With
  `Gtz.anchoredPackageEmpty_of_liveWeightVanishes`, the anchored emptiness
  reduces to the packages with FULL support.

## The measured evidence for the rank-two statement, and what refuted the witness

[MEASURED 2026-08-28, `scratchpad/margin2/b53*.jl`, Julia `BigFloat` at 256
bits throughout.  The `(5,2)` ties admit the three-parallel-class normal form
(the hand classification of 2026-08-21: classes `X` with totals `T_X`, class
leverage `L_X = (1 + 1/T_X)/(2 T_X) · T_X`, three directions resolving `I₂`
with masses `(T_X + 1)/2`).  On that family the anchor pulls back to ONE
equation: for a same-class pair, `L_X · d_Xᵀ (G - 1)⁻¹ d_X = 1/2` with
`G = Σ n_X L_X d_X d_Xᵀ`; for a cross-class pair, the corresponding cross
residual vanishes.  A 200 × 200 scan of the mass simplex per size pattern
finds NO interior solution of either branch:

  sizes (2,2,1): same-class residual in [-0.162, -3.1e-6], cross residuals
                 in [+7.1e-6, +0.331] — no zero;
  sizes (3,1,1): same-class residual on the size-3 class EXACTLY -1/6 at
                 every point of the family; singleton-pair cross residual in
                 [-0.987, -0.0033] — no zero.

The residuals approach zero only at degenerate corners where a class total
vanishes — the weight-collapse escape of the certificate lane, outside every
tie.  A direct 256-bit search over the raw `(5,2)` chart (48 restarts of 6000
steps, weight floors 0.02 and 0.005) drives the joint objective — tie
violation plus the smallest `|det(S_T - 1)|` — only to `4.6e-2` and `2.4e-2`:
the search reaches singular triples easily (`|det| = 2e-28`) but every such
point carries one to three strictly DOMINATING PAIRS, so the singular triple
and the tie exclude each other in every basin found.

The primal measurement agrees.  Minimising the `(5,3)` margin
`max_T (λ_min(S_T) - 1)` over the exact anchored chart (axis `e3`, the pair
anchored by construction, Parseval by Cholesky, leverage cap 60, 48 restarts
of 6000 steps) gives `5.04e-3` at weight floor `1e-2` and `8.81e-4` at weight
floor `1e-3` — at the second floor the minimiser puts one LIVE weight exactly
at the floor, so the anchored margin scales like the smallest weight and the
tie is approached only through a vanishing live weight, the same escape shape
as the `(6,3)` lane one level up.  The binding triples at both minimisers are
the census shape: one live atom with two outside atoms, and the all-outside
triple, at a common value.  An earlier candidate WITNESS
built through the plain complement dual (`P ↦ 1 - P`) produced a `(5,3)`
design with strictly dominating triples: the plain complement does NOT
transport ties — only the sharp design does — and that dead end is why the
bridge above is stated in sharp vocabulary.]

## The constrained margin measurement (Task 1 of the wave)

[MEASURED 2026-08-28, `scratchpad/margin2/k1c.jl`, Julia `BigFloat` at 256
bits; the chart, class, objective, restart protocol and minor certification
of the measurement recorded in `Gtz.Design.KOneLivePairFloor` (64 restarts of
2500 steps per wave here); `Σ t·ℓ = 3` verified to `4e-77` at every reported
point; margins certified two-sided by leading principal minors.  Three
constraint sets on top of the live-pair-floored heavy capped class:

  A = the five-set share law `min_{c≠p} t_c ≤ 1 - s_p` at every label — a
      THEOREM at primitive (6,3) ties
      (`Gtz.weightFloor_lt_one_sub_atomShare_of_isPrimitiveDesign_of_isTie`);
  B = the anchored odds law `(s_y - t_y)(s_z - t_z) ≤ (1-s_y)(1-s_z)` at the
      live pair — a THEOREM at primitive ties with a vanished live minor
      (`Gtz.shareGap_product_lt_shareDefect_product_of_pairGapMinor_eq_zero`);
  C = the share-weight law `s_c + t_c ≤ 1` at every label — the CONJECTURE
      `Gtz.ShareWeightLawSixThree`, run separately and labeled so.

Cap 50 minima (upper bounds on the class minimum), tau = 1e-1 / 1e-2 / 1e-3 /
1e-4 / 1e-10:

  base : 1.02e-2  4.35e-3  4.54e-4  4.71e-5  3.96e-8
  +A   : identical points to base at every tau
  +A+B : identical points to base at every tau
  +A+B+C: 9.50e-3  3.00e-3  2.26e-3  2.2578e-3  2.2280e-3

THE FINDING.  The deepest escape of this chart (margin ≈ 0.45·tau, live
weights at the floor, found at every tau below 1e-2) satisfies the five-set
law with slack ≥ 0.14 and the odds law with slack ≥ 0.11: THE TWO NEW
TIE-LEGAL LAWS DO NOT BITE — constraints A and B leave the minimiser
untouched at every measured tau and both caps.  The conjectured law C
excludes the collapse outright: the escape carries `s + t = 1.11` and `1.43`
at its two heavy outside labels, and under A+B+C the minimum becomes
TAU-INDEPENDENT at `≈ 2.23e-3` (cap 50) across eight decades of tau, with
neither A nor B nor C active at the constrained minimiser — the active
constraints are the leverage cap (`ℓ = 49.95`) and the ERASED weight at zero
(`t_x = 1.8e-7`).  Cap 200: base 4.56e-4 / 2.79e-3 / 1.06e-3 / 1.00e-4 /
3.99e-8 (upper bounds, non-monotone across tau because the warm-start chain
changes basin; the control is again the collapse, with A slack ≥ 0.18, B
slack ≈ 1.0, and C violated at TWO outside labels, `s + t - 1 = 0.27` and
`0.10`; +A and +A+B again find points identical to base at every tau),
under A+B+C 5.05e-3 / 6.90e-4 / 5.42e-4 / 5.23e-4 / 5.15e-4 — again a
tau-independent floor, falling roughly like the reciprocal of the cap
(2.23e-3 at cap 50 against 5.2e-4 at cap 200), with `ℓ_max = 196.8`, the
erased weight at `2.4e-5`, and the C slack at the second live label down to
`0.012`.  So C converts the tau-linear collapse into a cap-limited floor:
under C the margin law would need no live floor at all, but C is itself
real-only and unproved — at the transported complex witness
`s + t = 1 + 1/25` at the spike label.  The prior escape (which pressed the
five-set boundary at ratio ~1) is NOT the minimiser of this class: the
deeper escape found here satisfies A strictly at every measured cap and
tau.]
-/

namespace Gtz

open Matrix Finset

variable {m k r : ℕ}

/-! ## Part 1 — the rank-one pair update determinants -/

/-- **THE PAIR UPDATE DETERMINANT AT RANK TWO.**  The determinant of the
identity minus two scaled rank-one atoms, in the six scalars of the two
vectors.  The bracket is the sharp-side face of the pair gap minor. -/
theorem det_one_sub_pair_smul_atomMatrix_two (alpha beta : ℝ) (u v : Fin 2 → ℝ) :
    ((1 : Matrix (Fin 2) (Fin 2) ℝ) - alpha • atomMatrix u - beta • atomMatrix v).det
      = (1 - alpha * leverageOf u) * (1 - beta * leverageOf v)
        - alpha * beta * (u ⬝ᵥ v) ^ 2 := by
  simp only [Matrix.det_fin_two, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    atomMatrix, Matrix.vecMulVec_apply, leverageOf, dotProduct, Fin.sum_univ_two,
    smul_eq_mul]
  norm_num [Fin.ext_iff]
  ring

/-- **THE PAIR UPDATE DETERMINANT AT RANK THREE.**  The same bracket: the
two-atom update determinant does not see the ambient rank. -/
theorem det_one_sub_pair_smul_atomMatrix_three (alpha beta : ℝ) (u v : Fin 3 → ℝ) :
    ((1 : Matrix (Fin 3) (Fin 3) ℝ) - alpha • atomMatrix u - beta • atomMatrix v).det
      = (1 - alpha * leverageOf u) * (1 - beta * leverageOf v)
        - alpha * beta * (u ⬝ᵥ v) ^ 2 := by
  simp only [Matrix.det_fin_three, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    atomMatrix, Matrix.vecMulVec_apply, leverageOf, dotProduct, Fin.sum_univ_three,
    smul_eq_mul]
  norm_num [Fin.ext_iff]
  ring

/-! ## Part 2 — the complementary gap of the sharp design -/

/-- **THE COMPLEMENTARY GAP, CONJUGATED.**  The gap of the sharp design on the
complement of a pair is the whitening conjugate of the identity minus the two
sharp-scaled dual atoms of the pair.  The whole complement collapses to the
PAIR through the sharp target: this is where `F.spec` is spent. -/
theorem naimarkSharp_complPair_gap {D : WeightedDesign m k}
    (N : NaimarkDual D r) (F : SharpFrame N) (hm : 2 ≤ m) {y z : Fin m} (hyz : y ≠ z) :
    subsetSum (naimarkSharpDesign F hm) (({y, z} : Finset (Fin m))ᶜ) - 1
      = F.whitenᵀ *
          ((1 : Matrix (Fin r) (Fin r) ℝ)
            - (D.weight y / (1 - D.weight y)) • atomMatrix (N.co y)
            - (D.weight z / (1 - D.weight z)) • atomMatrix (N.co z)) * F.whiten := by
  have hsum : subsetSum (naimarkSharpDesign F hm) (({y, z} : Finset (Fin m))ᶜ)
      = F.whitenᵀ * (∑ c ∈ (({y, z} : Finset (Fin m))ᶜ),
          (D.weight c / (1 - D.weight c)) • atomMatrix (N.co c)) * F.whiten := by
    rw [subsetSum, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun c _ => by
      rw [naimarkSharpDesign_atom, atomMatrix_naimarkSharpAtom F hm c]
  have hpair : ∑ c ∈ ({y, z} : Finset (Fin m)),
        (D.weight c / (1 - D.weight c)) • atomMatrix (N.co c)
      = (D.weight y / (1 - D.weight y)) • atomMatrix (N.co y)
        + (D.weight z / (1 - D.weight z)) • atomMatrix (N.co z) :=
    Finset.sum_pair hyz
  have hsplit : ∑ c ∈ (({y, z} : Finset (Fin m))ᶜ),
        (D.weight c / (1 - D.weight c)) • atomMatrix (N.co c)
      = naimarkOmega N
        - ((D.weight y / (1 - D.weight y)) • atomMatrix (N.co y)
          + (D.weight z / (1 - D.weight z)) • atomMatrix (N.co z)) := by
    have hall := Finset.sum_add_sum_compl ({y, z} : Finset (Fin m))
      (fun c => (D.weight c / (1 - D.weight c)) • atomMatrix (N.co c))
    rw [hpair] at hall
    rw [naimarkOmega]
    exact eq_sub_of_add_eq' hall
  have hspec : (1 : Matrix (Fin r) (Fin r) ℝ)
      = F.whitenᵀ * (naimarkOmega N - 1) * F.whiten := by
    have h := F.spec
    rw [naimarkSharpTarget] at h
    exact h.symm
  rw [hsum, hsplit]
  conv_lhs => rw [hspec]
  rw [← Matrix.sub_mul, ← Matrix.mul_sub]
  congr 2
  abel

/-- **THE DETERMINANT BRIDGE AT CORANK TWO.**  For a design of corank two,
the gap determinant of the sharp design on the complement of a pair reads the
PAIR GAP MINOR of the design itself, against three factors that never vanish:

  `(1 - t_y)(1 - t_z) · det(S'_{{y,z}ᶜ} - 1)`
    `= det(whiten)² · t_y t_z · ((ℓ_y - 1)(ℓ_z - 1) - ⟨g_y, g_z⟩²)` .

So the pair minor of the design and the complementary triple gap determinant
of its sharp `(m, 2)` design vanish TOGETHER. -/
theorem naimarkSharp_complPair_gap_det {D : WeightedDesign m k}
    (N : NaimarkDual D 2) (F : SharpFrame N) (hm : 2 ≤ m) {y z : Fin m} (hyz : y ≠ z) :
    (1 - D.weight y) * (1 - D.weight z)
        * (subsetSum (naimarkSharpDesign F hm) (({y, z} : Finset (Fin m))ᶜ) - 1).det
      = F.whiten.det ^ 2 * (D.weight y * D.weight z)
          * ((leverageOf (D.atom y) - 1) * (leverageOf (D.atom z) - 1)
            - (D.atom y ⬝ᵥ D.atom z) ^ 2) := by
  have hty := D.weight_pos y
  have htz := D.weight_pos z
  have h1y : (0 : ℝ) < 1 - D.weight y := by linarith [weight_lt_one D hm y]
  have h1z : (0 : ℝ) < 1 - D.weight z := by linarith [weight_lt_one D hm z]
  rw [naimarkSharp_complPair_gap N F hm hyz, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, det_one_sub_pair_smul_atomMatrix_two,
    naimark_coLeverage N y, naimark_coLeverage N z, naimark_dot_eq_neg N hyz]
  field_simp
  ring

/-- **THE DETERMINANT BRIDGE AT CORANK THREE.**  The same identity one corank
up: the sharp design has rank three, and the complement of a pair reads the
pair gap minor through a `3 × 3` determinant. -/
theorem naimarkSharp_complPair_gap_det_rankThree {D : WeightedDesign m k}
    (N : NaimarkDual D 3) (F : SharpFrame N) (hm : 2 ≤ m) {y z : Fin m} (hyz : y ≠ z) :
    (1 - D.weight y) * (1 - D.weight z)
        * (subsetSum (naimarkSharpDesign F hm) (({y, z} : Finset (Fin m))ᶜ) - 1).det
      = F.whiten.det ^ 2 * (D.weight y * D.weight z)
          * ((leverageOf (D.atom y) - 1) * (leverageOf (D.atom z) - 1)
            - (D.atom y ⬝ᵥ D.atom z) ^ 2) := by
  have hty := D.weight_pos y
  have htz := D.weight_pos z
  have h1y : (0 : ℝ) < 1 - D.weight y := by linarith [weight_lt_one D hm y]
  have h1z : (0 : ℝ) < 1 - D.weight z := by linarith [weight_lt_one D hm z]
  rw [naimarkSharp_complPair_gap N F hm hyz, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, det_one_sub_pair_smul_atomMatrix_three,
    naimark_coLeverage N y, naimark_coLeverage N z, naimark_dot_eq_neg N hyz]
  field_simp
  ring

/-- The corank-two bridge at `(5,3)`, in pair-minor vocabulary. -/
theorem naimarkSharp_complPair_gap_det_fiveThree (D : WeightedDesign 5 3)
    (N : NaimarkDual D 2) (F : SharpFrame N) (hm : 2 ≤ 5) {y z : Fin 5} (hyz : y ≠ z) :
    (1 - D.weight y) * (1 - D.weight z)
        * (subsetSum (naimarkSharpDesign F hm) (({y, z} : Finset (Fin 5))ᶜ) - 1).det
      = F.whiten.det ^ 2 * (D.weight y * D.weight z)
          * pairGapMinor (D.atom y) (D.atom z) := by
  rw [pairGapMinor]
  exact naimarkSharp_complPair_gap_det N F hm hyz

/-- The corank-three bridge at `(6,3)`, in pair-minor vocabulary: every pair
gap minor of the selector lane reads as the gap determinant of the
complementary FOUR-SET of the sharp design. -/
theorem naimarkSharp_complPair_gap_det_sixThree (D : WeightedDesign 6 3)
    (N : NaimarkDual D 3) (F : SharpFrame N) (hm : 2 ≤ 6) {y z : Fin 6} (hyz : y ≠ z) :
    (1 - D.weight y) * (1 - D.weight z)
        * (subsetSum (naimarkSharpDesign F hm) (({y, z} : Finset (Fin 6))ᶜ) - 1).det
      = F.whiten.det ^ 2 * (D.weight y * D.weight z)
          * pairGapMinor (D.atom y) (D.atom z) := by
  rw [pairGapMinor]
  exact naimarkSharp_complPair_gap_det_rankThree N F hm hyz

/-- **THE SELECTOR SIGN, TRANSPORTED.**  At `(6,3)` the pair gap minor and the
complementary four-set gap determinant of the sharp design have the SAME
sign: the selector statement — every pair minor of a primitive tie strictly
positive — is equivalent to positivity of the ten complementary sharp gap
determinants. -/
theorem pairGapMinor_pos_iff_sharp_complGap_det_pos (D : WeightedDesign 6 3)
    (N : NaimarkDual D 3) (F : SharpFrame N) (hm : 2 ≤ 6) {y z : Fin 6} (hyz : y ≠ z) :
    0 < pairGapMinor (D.atom y) (D.atom z)
      ↔ 0 < (subsetSum (naimarkSharpDesign F hm) (({y, z} : Finset (Fin 6))ᶜ) - 1).det := by
  have hbridge := naimarkSharp_complPair_gap_det_sixThree D N F hm hyz
  have hty := D.weight_pos y
  have htz := D.weight_pos z
  have h1y : (0 : ℝ) < 1 - D.weight y := by linarith [weight_lt_one D hm y]
  have h1z : (0 : ℝ) < 1 - D.weight z := by linarith [weight_lt_one D hm z]
  have hdetW : F.whiten.det ≠ 0 := by
    intro hzero
    exact absurd (hzero ▸ F.unit) (by simp)
  have hWsq : (0 : ℝ) < F.whiten.det ^ 2 := by positivity
  constructor
  · intro hpos
    nlinarith [hbridge, mul_pos h1y h1z, mul_pos hty htz,
      mul_pos hWsq (mul_pos (mul_pos hty htz) hpos)]
  · intro hpos
    by_contra hq
    rw [not_lt] at hq
    have hL : 0 < (1 - D.weight y) * (1 - D.weight z)
        * (subsetSum (naimarkSharpDesign F hm) (({y, z} : Finset (Fin 6))ᶜ) - 1).det :=
      mul_pos (mul_pos h1y h1z) hpos
    have hprod : 0 < F.whiten.det ^ 2 * (D.weight y * D.weight z) :=
      mul_pos hWsq (mul_pos hty htz)
    have hR : F.whiten.det ^ 2 * (D.weight y * D.weight z)
        * pairGapMinor (D.atom y) (D.atom z) ≤ 0 :=
      mul_nonpos_iff.mpr (Or.inl ⟨hprod.le, hq⟩)
    linarith [hbridge]

/-! ## Part 3 — the reduced target and the anchored kill -/

/-- **THE RANK-TWO REGULARITY TARGET, NAMED.**  At every `(5,2)` tie, every
triple of atoms has a nonsingular gap: `det(S_T - 1) ≠ 0` — no triple's
unweighted frame operator carries eigenvalue exactly one.

CLOSED: `Gtz.fiveTwoTieTripleGapRegular_holds` in
`Gtz.Ties.RankTwoTieStructure` proves this Prop.  Measured support: on the
three-parallel-class normal form of the `(5,2)` ties the quantity
`det(S_T - 1)` is bounded away
from zero on every size pattern and both anchor branches, with an exact value
on one stratum (the size-3 class carries `L·κ = 1/3`, so its same-class pair
determinant is pinned at a fixed multiple of the weights), and the direct
256-bit search over the raw chart finds no tie approaching a singular triple
away from the weight-collapse boundary.  The landed proof route is the
rank-two structure lane: the three-class law of
`Gtz.Wave.PivotFourDominatingTriples` plus the per-atom leverage law
`Gtz.leverage_mul_classWeight_of_isTie_rankTwo`. -/
def FiveTwoTieTripleGapRegular : Prop :=
  ∀ D₂ : WeightedDesign 5 2, IsTie D₂ →
    ∀ T : Finset (Fin 5), T.card = 3 → (subsetSum D₂ T - 1).det ≠ 0

/-- **THE ANCHORED `(5,3)` KILL, UNDER THE RANK-TWO TARGET.**  No `(5,3)` tie
carries a pair anchor: the anchor puts the pair on the discriminant
(`Gtz.pairAnchor_wedge_eq`), the determinant bridge carries the vanished pair
minor to a singular complementary triple of the sharp `(5,2)` design, the tie
passes to the sharp design, and the rank-two target refuses the singular
triple.  The target is a theorem (`Gtz.fiveTwoTieTripleGapRegular_holds`), and
`Gtz.no_pairAnchor_of_isTie_fiveThree_unconditional` in
`Gtz.Ties.RankTwoTieStructure` is the unconditional form. -/
theorem no_pairAnchor_of_isTie_fiveThree (hreg : FiveTwoTieTripleGapRegular)
    (D : WeightedDesign 5 3) (htie : IsTie D) {y z : Fin 5} (hyz : y ≠ z)
    {w : Fin 3 → ℝ} (hunit : w ⬝ᵥ w = 1) :
    (atomMatrix (D.atom y) + atomMatrix (D.atom z)) *ᵥ w ≠ w := by
  intro hanchor
  obtain ⟨N⟩ : Nonempty (NaimarkDual D 2) := exists_naimarkDual D (by norm_num)
  obtain ⟨F⟩ : Nonempty (SharpFrame N) := exists_sharpFrame N (by norm_num)
  have hm : (2 : ℕ) ≤ 5 := by norm_num
  have hminor := pairAnchor_wedge_eq hanchor hunit
  have hdet := naimarkSharp_complPair_gap_det_fiveThree D N F hm hyz
  rw [pairGapMinor] at hdet
  rw [hminor, mul_zero] at hdet
  have h1y : (0 : ℝ) < 1 - D.weight y := by linarith [weight_lt_one D hm y]
  have h1z : (0 : ℝ) < 1 - D.weight z := by linarith [weight_lt_one D hm z]
  have hzero : (subsetSum (naimarkSharpDesign F hm)
      (({y, z} : Finset (Fin 5))ᶜ) - 1).det = 0 := by
    rcases mul_eq_zero.mp hdet with h' | h'
    · rcases mul_eq_zero.mp h' with h'' | h''
      · exact absurd h'' h1y.ne'
      · exact absurd h'' h1z.ne'
    · exact h'
  have hcard : ((({y, z} : Finset (Fin 5))ᶜ)).card = 3 := by
    rw [Finset.card_compl, Finset.card_pair hyz, Fintype.card_fin]
  exact hreg _ (isTie_naimarkSharpDesign_of_isTie F hm htie) _ hcard hzero

/-! ## Part 4 — the one-zero stratum of the closed anchored packages -/

/-- The complement of one label in `Fin 6` has five elements. -/
theorem card_compl_singleton_six (e : Fin 6) : ({e} : Finset (Fin 6))ᶜ.card = 5 := by
  rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin]

/-- A sum over a picked subset is the sum over the subset. -/
private theorem sum_subsetPick' {β : Type*} [AddCommMonoid β] {size rank : ℕ}
    (C : Finset (Fin size)) (hcard : C.card = rank) (f : Fin size → β) :
    ∑ i : Fin rank, f (subsetPick C hcard i) = ∑ c ∈ C, f c := by
  refine Finset.sum_bij (fun i _ => subsetPick C hcard i)
    (fun i _ => subsetPick_mem C hcard i)
    (fun i _ j _ hij => subsetPick_injective C hcard hij)
    (fun c hc => ?_) (fun i _ => rfl)
  obtain ⟨i, hi⟩ := subsetPick_surjOn C hcard hc
  exact ⟨i, Finset.mem_univ i, hi⟩

/-- **THE SUPPORT DESIGN OF A ONE-ZERO PACKAGE.**  When exactly one weight of
a closed anchored package vanishes, the five positive atoms are a `(5,3)`
weighted design. -/
noncomputable def pickedFiveDesign (P : ClosedAnchoredPackageSixThree) {e : Fin 6}
    (hzero : P.weight e = 0) (hpos : ∀ c, c ≠ e → 0 < P.weight c) :
    WeightedDesign 5 3 where
  atom i := P.atom (subsetPick ({e} : Finset (Fin 6))ᶜ (card_compl_singleton_six e) i)
  weight i := P.weight (subsetPick ({e} : Finset (Fin 6))ᶜ (card_compl_singleton_six e) i)
  weight_pos i := by
    refine hpos _ ?_
    have hmem := subsetPick_mem ({e} : Finset (Fin 6))ᶜ (card_compl_singleton_six e) i
    rw [Finset.mem_compl, Finset.mem_singleton] at hmem
    exact hmem
  weight_sum_one := by
    rw [sum_subsetPick' ({e} : Finset (Fin 6))ᶜ (card_compl_singleton_six e) P.weight]
    have hall := Finset.sum_add_sum_compl ({e} : Finset (Fin 6)) P.weight
    rw [Finset.sum_singleton, hzero, zero_add] at hall
    rw [hall]
    exact P.weight_sum_one
  isParseval := by
    rw [show (∑ i : Fin 5, P.weight (subsetPick ({e} : Finset (Fin 6))ᶜ
          (card_compl_singleton_six e) i)
          • atomMatrix (P.atom (subsetPick ({e} : Finset (Fin 6))ᶜ
            (card_compl_singleton_six e) i)))
        = ∑ c ∈ (({e} : Finset (Fin 6))ᶜ), P.weight c • atomMatrix (P.atom c) from
      sum_subsetPick' ({e} : Finset (Fin 6))ᶜ (card_compl_singleton_six e)
        fun c => P.weight c • atomMatrix (P.atom c)]
    have hall := Finset.sum_add_sum_compl ({e} : Finset (Fin 6))
      (fun c => P.weight c • atomMatrix (P.atom c))
    rw [Finset.sum_singleton, hzero, zero_smul, zero_add] at hall
    rw [hall]
    exact P.isParseval

/-- **THE ONE-ZERO STRATUM CLOSES UNDER THE RANK-TWO TARGET.**  A closed
anchored package with a zero weight anywhere has a zero weight on the LIVE
PAIR.  Zero at a live label is immediate; two zeros fall to the landed census
(`Gtz.closedAnchoredPackageSixThree_liveWeight_eq_zero_of_two_zeros`); the
genuine one-zero case pins the five-atom support as a `(5,3)` tie — weak
dominator from `Gtz.gtzWeighted_corank_two`, refusals from the package — and
the package's own anchor then dies on
`Gtz.no_pairAnchor_of_isTie_fiveThree`. -/
theorem closedPackage_liveWeight_eq_zero_of_zero_weight
    (hreg : FiveTwoTieTripleGapRegular) (P : ClosedAnchoredPackageSixThree)
    {e : Fin 6} (he : P.weight e = 0) :
    P.weight P.liveFirst = 0 ∨ P.weight P.liveSecond = 0 := by
  classical
  by_cases hfirst : e = P.liveFirst
  · exact Or.inl (hfirst ▸ he)
  by_cases hsecond : e = P.liveSecond
  · exact Or.inr (hsecond ▸ he)
  by_cases htwo : ∃ f, f ≠ e ∧ P.weight f = 0
  · obtain ⟨f, hfe, hf⟩ := htwo
    exact closedAnchoredPackageSixThree_liveWeight_eq_zero_of_two_zeros P
      (Ne.symm hfe) he hf
  · push Not at htwo
    have hpos : ∀ c, c ≠ e → 0 < P.weight c := fun c hc =>
      lt_of_le_of_ne (P.weight_nonneg c) (Ne.symm (htwo c hc))
    exfalso
    set S : Finset (Fin 6) := ({e} : Finset (Fin 6))ᶜ with hSdef
    have hS : S.card = 5 := card_compl_singleton_six e
    set D5 := pickedFiveDesign P he hpos with hD5
    have hinj : Function.Injective (subsetPick S hS) := subsetPick_injective S hS
    -- the weak dominator, from corank two
    have hgtz : GtzWeighted 5 3 := by
      have h := gtzWeighted_corank_two 3 (by norm_num)
      simpa using h
    obtain ⟨C, hC, hdom⟩ := hgtz D5
    -- the refusals, transported from the package
    have hnostrict : ∀ T : Finset (Fin 5), T.card = 3 →
        ¬ (subsetSum D5 T - 1).PosDef := by
      intro T hT hPD
      have himg : (T.image (subsetPick S hS)).card = 3 := by
        rw [Finset.card_image_of_injective T hinj, hT]
      refine P.noStrictDominator _ himg ?_
      have hsum : (∑ c ∈ T.image (subsetPick S hS), atomMatrix (P.atom c))
          = subsetSum D5 T := by
        rw [Finset.sum_image fun i _ j _ h => hinj h, subsetSum]
        rfl
      rw [hsum]
      exact hPD
    have htie5 : IsTie D5 := ⟨⟨C, hC, hdom⟩, hnostrict⟩
    -- the live pair sits in the support
    have hyS : P.liveFirst ∈ S := by
      rw [hSdef, Finset.mem_compl, Finset.mem_singleton]
      exact fun h => hfirst h.symm
    have hzS : P.liveSecond ∈ S := by
      rw [hSdef, Finset.mem_compl, Finset.mem_singleton]
      exact fun h => hsecond h.symm
    obtain ⟨i1, hi1⟩ := subsetPick_surjOn S hS hyS
    obtain ⟨i2, hi2⟩ := subsetPick_surjOn S hS hzS
    have hi12 : i1 ≠ i2 := fun h => P.live_ne (by rw [← hi1, ← hi2, h])
    have h1 : D5.atom i1 = P.atom P.liveFirst := by
      rw [show D5.atom i1 = P.atom (subsetPick S hS i1) from rfl, hi1]
    have h2 : D5.atom i2 = P.atom P.liveSecond := by
      rw [show D5.atom i2 = P.atom (subsetPick S hS i2) from rfl, hi2]
    refine no_pairAnchor_of_isTie_fiveThree hreg D5 htie5 hi12 P.axis_unit ?_
    rw [h1, h2]
    exact P.anchor

/-- **THE COMBINED ZERO CENSUS, CONDITIONAL.**  Under the rank-two target,
every closed anchored package has all weights positive, or a live weight at
zero.  The zero set of the anchored escape is pinned to the live pair, which
is exactly the shape `Gtz.anchoredPackageEmpty_of_liveWeightVanishes`
consumes: the anchored emptiness reduces to the packages with FULL support.
CLOSED unconditionally as `Gtz.closedPackage_zero_pattern` in
`Gtz.Ties.RankTwoTieStructure`. -/
theorem closedPackage_zero_pattern_of_regular
    (hreg : FiveTwoTieTripleGapRegular) (P : ClosedAnchoredPackageSixThree) :
    (∀ c, 0 < P.weight c)
      ∨ P.weight P.liveFirst = 0 ∨ P.weight P.liveSecond = 0 := by
  by_cases hall : ∀ c, 0 < P.weight c
  · exact Or.inl hall
  · push Not at hall
    obtain ⟨e, hene⟩ := hall
    have he : P.weight e = 0 := le_antisymm hene (P.weight_nonneg e)
    exact Or.inr (closedPackage_liveWeight_eq_zero_of_zero_weight hreg P he)

end Gtz
