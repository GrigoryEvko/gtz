/-
Copyright (c) 2026 Grigory Evko. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
# The parametric multiplier law of the escape family — the collar chart

`Gtz.Wave.CornerBoundaryPerturbation` proves the neighborhood theorem at ONE
boundary point, `Gtz.cornerFloorAtom`.  Its engine is a multiplier form
`W = diag(6,6,18)`, four null directions, four curvature remainders, and one
Parseval trace.  The measured escape family is POSITIVE-dimensional: a rigid
`(4,3)` tie base with three moduli, a blind marking, and a four-parameter live
fiber.  This module mechanizes the multiplier engine PARAMETRICALLY, at every
`(4,3)` tie base at once, in closed form.

## The closed forms

A `(4,3)` tie enters through four atoms `g c`, weights `t c` with sum one, and
normalizer scalars `ν c` with `ν c ^ 2 * (1 - t c) = 3 * t c`.  The tie facts
consumed are the pair Gram law `(g c ⬝ᵥ g d) * (ν c * ν d) = -1`, the leverage
law `(g c ⬝ᵥ g c) * (t c * ν c ^ 2) = ν c ^ 2 - t c`, and the dependency
`∑ c, ((1 - t c) * ν c) • g c = 0`.  In the kernel chart with unit vector `s`
and `t c = 1 - 3 s c ^ 2`, the scalar `ν c` is `√(t c) / s c`; the hypotheses
are exactly what `Gtz.isTie_iff_leverage_identity` gives a corank-one tie.

Everything the corner module built by hand is then a CLOSED FORM:

* the spine `m = ∑ ν c • g c`, and the null vector of the triple that drops
  the label `e` is `n e = m - ν e • g e`  (`Gtz.collarNull_isNull`)
* the alpha weights of the master identity are THE BASE WEIGHTS `t e`
* the multiplier form is `W = ∑ (t c * ν c ^ 2) • g c g cᵀ - m mᵀ`, with
  `W g c = -ν c • n c`, trace `3`, and every support reading `3`
* the curvature form at `c` is `K c = (1 - t c) • W - t c • n c n cᵀ`; it
  kills `g c` and is positive semidefinite, by one weighted Cauchy–Schwarz
  (`Gtz.collarCurvature_reading_nonneg`) — PSD is a THEOREM of the chart, not
  a hypothesis
* the trace normalization `∑ t e * |n e|² = 3` closes the constant.

`Gtz.collar_master_identity` is the parametric master identity: at EVERY
Parseval configuration of four moved support atoms and two live atoms, the
`t`-weighted sum of the four null readings equals the live-weight prices plus
the nonnegative curvature drifts plus the weight-drift products.  The corner
identity `Gtz.cornerBoundary_master_identity` is the instance at the corner
data, at scale ten: `Gtz.cornerBoundary_master_identity_of_collar` states the
bridge, with `ν = (√3, √15/5, √15/5, √15/5)`.

## The collar target, and what the measurements say

`Gtz.EscapeCollarSixThree` names the uniform-constants collar statement.
`Gtz.collar_reading_floor` lands the reduction from the master identity to the
linear reading floor, with the member's live-atom prices and one Lipschitz
constant as hypotheses.  The remaining gap to the collar is honest and named
in the docstring of `Gtz.EscapeCollarSixThree`.

## Measured

[MEASURED 2026-08-27, ALL arithmetic in Julia `BigFloat`: every exactness
claim at 256 bits, the annealed hunts at 128 to 192 bits
(`scratchpad/collar/{chart,members,hunt,locus,cap,dual,pairres,slice,slice2}.jl`).

THE CLOSED FORMS.  At the corner data the parametric objects reproduce the
fence exactly: `W = diag(6,6,18)/10`, `K c = cornerCurvature/10`, prices
`2514/1250` and `2136/1250`, residuals below `4e-77`.  At 40 random chart
points every closed form above holds with residual at most `5.5e-75`.

THE MASTER IDENTITY.  At 34 full escape members — random base, random blind
label, random legal fiber, all twenty refusals checked — the identity holds at
kicked Parseval configurations with residual at most `8.2e-72`.  All four
curvature forms are PSD at every member, and both live prices are positive at
every member, window `[0.31, 2.82]`.

THE DEGENERACY LOCUS OF THE CERTIFICATE.  The live price `3 - yᵀWy` is NOT
uniformly floored on the closed family: annealed hunts drive the minimum
legal price to `1.1e-7` at the corner base and to `≈ 0.54 t_min` at
near-boundary bases.  Control: with the twenty refusals switched off the
price reaches `-1951`, so THE REFUSALS CARRY THE WHOLE FLOOR.  The measured
cap law behind it: under the six pair-refusals alone, `max vᵀWv = 3` EXACTLY,
attained with two mixed pair triples simultaneously tied.  So the price term
of THIS certificate vanishes exactly on the cap surface `{vᵀWv = 3}`, which
the support atoms inhabit (`g cᵀ W g c = 3` is this module's support-reading
law).

THE COLLAR ITSELF DOES NOT VISIBLY PINCH THERE (`slice2.jl`).  Directed
annealing of the kick direction at radius `1e-3`, WITH the weight-closeness
clause enforced, floors `F / livemass` at `0.57` at the corner member and at
`1.06` at a member with price `1.1e-7` — the cap member is no softer.  The
load the price term drops is carried by the curvature quadratics.  Dropping
the weight-closeness clause changes everything: the weight chart `t = H⁻¹l`
is near-singular at cap members, and atom motions of `1e-3` reach designs
with live mass `0.4998` and `F = +2.3e-6` — a marginal strict dominator and
all weights positive.  `F` stayed nonnegative at every sampled all-positive
design, twenty triples each.

Two more measured laws are recorded for a follow-on lane: the multiplier
resolves against the pair gaps as
`W = 3 ∑_{c<d} (1 - t c - t d) • (g c g cᵀ + g d g dᵀ - 1)⁻¹`
(`dual.jl`, `pairres.jl`), and every pair gap has
`det (g c g cᵀ + g d g dᵀ - 1) = -3 (g c ⬝ᵥ g d)^2`, residuals below `7e-76`
at twelve bases.  The exact cofactor ledger of the corner bridge is
`scratchpad/collar/cof.py` and `cof2.py`.

RATES AT THE FAMILY BOUNDARY.  As a base weight `t → 0`: `λ_min(W) ≈ 4.5 t`,
`λ₂(K) → 0` linearly, atom entries grow as `t^{-1/2}`, while the base-gap
second eigenvalue stays above `1.77`.  So the uniform constants of any collar
close linearly in `t_min`, and the collar statement must carry `t_min` (or a
compact carve-out) among its named constants.]
-/
import Gtz.Wave.CornerBoundaryPerturbation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3200000

namespace Gtz

open Matrix Finset

/-! ## Part 0 — private helpers -/

private theorem collar_atom_mulVec (v y : Fin 3 → ℝ) :
    atomMatrix v *ᵥ y = (v ⬝ᵥ y) • v :=
  vecMulVec_mulVec_eq v v y

private theorem collar_atom_transpose (v : Fin 3 → ℝ) :
    (atomMatrix v)ᵀ = atomMatrix v := by
  rw [atomMatrix, Matrix.transpose_vecMulVec]

private theorem collar_trace_atom (v : Fin 3 → ℝ) :
    Matrix.trace (atomMatrix v) = v ⬝ᵥ v := by
  simp [Matrix.trace, Matrix.diag, atomMatrix, Matrix.vecMulVec_apply, dotProduct]

private theorem collar_sum_smul_dot (a : Fin 4 → ℝ) (g : Fin 4 → (Fin 3 → ℝ))
    (x : Fin 3 → ℝ) :
    (∑ c, a c • g c) ⬝ᵥ x = ∑ c, a c * (g c ⬝ᵥ x) := by
  rw [dotProduct_comm, dotProduct_sum]
  exact Finset.sum_congr rfl fun c _ => by
    rw [dotProduct_smul, smul_eq_mul, dotProduct_comm]

/-! ## Part 1 — the chart data -/

/-- The dependency spine of the chart: the `ν`-weighted atom sum. -/
noncomputable def collarSpine (g : Fin 4 → (Fin 3 → ℝ)) (ν : Fin 4 → ℝ) : Fin 3 → ℝ :=
  ∑ c, ν c • g c

/-- The null direction of the support triple that DROPS the label `e`. -/
noncomputable def collarNull (g : Fin 4 → (Fin 3 → ℝ)) (ν : Fin 4 → ℝ) (e : Fin 4) :
    Fin 3 → ℝ :=
  collarSpine g ν - ν e • g e

/-- **THE PARAMETRIC MULTIPLIER FORM** of the chart.  At the corner data it is
`diag(6,6,18)/10`. -/
noncomputable def collarMultiplier (g : Fin 4 → (Fin 3 → ℝ)) (t ν : Fin 4 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  (∑ c, (t c * ν c ^ 2) • atomMatrix (g c)) - atomMatrix (collarSpine g ν)

/-- **THE PARAMETRIC CURVATURE FORM** at the support label `c`.  At the corner
data it is `cornerCurvature/10`. -/
noncomputable def collarCurvature (g : Fin 4 → (Fin 3 → ℝ)) (t ν : Fin 4 → ℝ) (c : Fin 4) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  (1 - t c) • collarMultiplier g t ν - t c • atomMatrix (collarNull g ν c)

/-- The tie relation and a nonzero normalizer force the weight strictly between
zero and one. -/
theorem collar_t_pos {t ν : Fin 4 → ℝ}
    (htie : ∀ c, ν c ^ 2 * (1 - t c) = 3 * t c) (hν : ∀ c, ν c ≠ 0) (c : Fin 4) :
    0 < t c := by
  have h2 : ν c ^ 2 ≠ 0 := pow_ne_zero 2 (hν c)
  have h3 : 0 < ν c ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm h2)
  by_contra hcon
  push Not at hcon
  nlinarith [htie c, mul_nonneg h3.le (by linarith : (0:ℝ) ≤ -t c)]

/-- The weight of the chart is under one. -/
theorem collar_t_lt_one {t ν : Fin 4 → ℝ}
    (htie : ∀ c, ν c ^ 2 * (1 - t c) = 3 * t c) (hν : ∀ c, ν c ≠ 0) (c : Fin 4) :
    t c < 1 := by
  have h2 : ν c ^ 2 ≠ 0 := pow_ne_zero 2 (hν c)
  have h3 : 0 < ν c ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm h2)
  by_contra hcon
  push Not at hcon
  nlinarith [htie c, collar_t_pos htie hν c,
    mul_nonneg h3.le (by linarith : (0:ℝ) ≤ t c - 1)]

/-! ## Part 2 — the readings of the spine and the null vectors -/

/-- The spine reading of a support atom: `(m ⬝ᵥ g c) ν c = ν c ² - 1`. -/
theorem collar_spine_atom {g : Fin 4 → (Fin 3 → ℝ)} {t ν : Fin 4 → ℝ}
    (hgram : ∀ c d, c ≠ d → (g c ⬝ᵥ g d) * (ν c * ν d) = -1)
    (hlev : ∀ c, (g c ⬝ᵥ g c) * (t c * ν c ^ 2) = ν c ^ 2 - t c)
    (htie : ∀ c, ν c ^ 2 * (1 - t c) = 3 * t c) (hν : ∀ c, ν c ≠ 0) (c : Fin 4) :
    (collarSpine g ν ⬝ᵥ g c) * ν c = ν c ^ 2 - 1 := by
  have ht0 : t c ≠ 0 := ne_of_gt (collar_t_pos htie hν c)
  have hsum3 : (∑ d ∈ Finset.univ.erase c, ν d * (g d ⬝ᵥ g c)) * ν c = -3 := by
    rw [Finset.sum_mul]
    rw [Finset.sum_congr rfl (fun d hd => show ν d * (g d ⬝ᵥ g c) * ν c = -1 by
      linear_combination hgram d c (Finset.ne_of_mem_erase hd))]
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ,
      Fintype.card_fin]
    norm_num
  have e1 : (collarSpine g ν ⬝ᵥ g c) * ν c = -3 + ν c ^ 2 * (g c ⬝ᵥ g c) := by
    rw [collarSpine, collar_sum_smul_dot,
      ← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ c), add_mul, hsum3]
    ring
  refine mul_left_cancel₀ ht0 ?_
  linear_combination t c * e1 + hlev c + htie c

/-- The null vector reads every KEPT support atom at its own normalizer:
`g d ⬝ᵥ n e = ν d` for `d ≠ e`. -/
theorem collar_null_atom {g : Fin 4 → (Fin 3 → ℝ)} {t ν : Fin 4 → ℝ}
    (hgram : ∀ c d, c ≠ d → (g c ⬝ᵥ g d) * (ν c * ν d) = -1)
    (hlev : ∀ c, (g c ⬝ᵥ g c) * (t c * ν c ^ 2) = ν c ^ 2 - t c)
    (htie : ∀ c, ν c ^ 2 * (1 - t c) = 3 * t c) (hν : ∀ c, ν c ≠ 0)
    {d e : Fin 4} (hde : d ≠ e) :
    g d ⬝ᵥ collarNull g ν e = ν d := by
  have hexp : g d ⬝ᵥ collarNull g ν e
      = (collarSpine g ν ⬝ᵥ g d) - ν e * (g d ⬝ᵥ g e) := by
    rw [collarNull, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      dotProduct_comm (g d) (collarSpine g ν)]
  refine mul_right_cancel₀ (hν d) ?_
  rw [hexp]
  linear_combination collar_spine_atom hgram hlev htie hν d - hgram d e hde

/-- The null vector reads its own DROPPED atom at `-3/ν e`, in multiplied form. -/
theorem collar_null_self {g : Fin 4 → (Fin 3 → ℝ)} {t ν : Fin 4 → ℝ}
    (hgram : ∀ c d, c ≠ d → (g c ⬝ᵥ g d) * (ν c * ν d) = -1)
    (hlev : ∀ c, (g c ⬝ᵥ g c) * (t c * ν c ^ 2) = ν c ^ 2 - t c)
    (htie : ∀ c, ν c ^ 2 * (1 - t c) = 3 * t c) (hν : ∀ c, ν c ≠ 0) (e : Fin 4) :
    (g e ⬝ᵥ collarNull g ν e) * ν e = -3 := by
  have ht0 : t e ≠ 0 := ne_of_gt (collar_t_pos htie hν e)
  have hexp : g e ⬝ᵥ collarNull g ν e
      = (collarSpine g ν ⬝ᵥ g e) - ν e * (g e ⬝ᵥ g e) := by
    rw [collarNull, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      dotProduct_comm (g e) (collarSpine g ν)]
  refine mul_left_cancel₀ ht0 ?_
  rw [hexp]
  linear_combination t e * collar_spine_atom hgram hlev htie hν e - hlev e - htie e

/-- **THE NULL PROPERTY.**  The gap of the support triple that drops `e` kills
`collarNull e`.  The corank-one structure makes the null vector explicit. -/
theorem collarNull_isNull {g : Fin 4 → (Fin 3 → ℝ)} {t ν : Fin 4 → ℝ}
    (hgram : ∀ c d, c ≠ d → (g c ⬝ᵥ g d) * (ν c * ν d) = -1)
    (hlev : ∀ c, (g c ⬝ᵥ g c) * (t c * ν c ^ 2) = ν c ^ 2 - t c)
    (htie : ∀ c, ν c ^ 2 * (1 - t c) = 3 * t c) (hν : ∀ c, ν c ≠ 0) (e : Fin 4) :
    ((∑ d ∈ Finset.univ.erase e, atomMatrix (g d)) - 1) *ᵥ collarNull g ν e = 0 := by
  have hgap : (∑ d ∈ Finset.univ.erase e, atomMatrix (g d)) *ᵥ collarNull g ν e
      = ∑ d ∈ Finset.univ.erase e, ν d • g d := by
    rw [Matrix.sum_mulVec]
    exact Finset.sum_congr rfl fun d hd => by
      rw [collar_atom_mulVec, collar_null_atom hgram hlev htie hν (Finset.ne_of_mem_erase hd)]
  have hspan : ∑ d ∈ Finset.univ.erase e, ν d • g d = collarNull g ν e := by
    have h := Finset.sum_erase_add Finset.univ (fun d => ν d • g d) (Finset.mem_univ e)
    rw [collarNull, collarSpine]
    exact eq_sub_of_add_eq h
  rw [Matrix.sub_mulVec, hgap, hspan, Matrix.one_mulVec, sub_self]

/-! ## Part 3 — the multiplier form -/

/-- The multiplier reading in the `J - q²` shape. -/
theorem collarMultiplier_reading (g : Fin 4 → (Fin 3 → ℝ)) (t ν : Fin 4 → ℝ)
    (x : Fin 3 → ℝ) :
    x ⬝ᵥ (collarMultiplier g t ν *ᵥ x)
      = (∑ c, t c * (ν c * (g c ⬝ᵥ x)) ^ 2) - (collarSpine g ν ⬝ᵥ x) ^ 2 := by
  rw [collarMultiplier, Matrix.sub_mulVec, dotProduct_sub, Matrix.sum_mulVec, dotProduct_sum,
    dotProduct_atomMatrix_mulVec]
  congr 1
  exact Finset.sum_congr rfl fun c _ => by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_atomMatrix_mulVec]
    ring

/-- The dependency turns the spine reading into the `t`-weighted reading. -/
theorem collar_q {g : Fin 4 → (Fin 3 → ℝ)} {t ν : Fin 4 → ℝ}
    (hdep : ∑ c, ((1 - t c) * ν c) • g c = 0) (x : Fin 3 → ℝ) :
    ∑ c, t c * (ν c * (g c ⬝ᵥ x)) = collarSpine g ν ⬝ᵥ x := by
  have h0 := congrArg (fun v : Fin 3 → ℝ => v ⬝ᵥ x) hdep
  rw [collar_sum_smul_dot, zero_dotProduct] at h0
  rw [collarSpine, collar_sum_smul_dot]
  have hsplit : ∀ c : Fin 4, (1 - t c) * ν c * (g c ⬝ᵥ x)
      = ν c * (g c ⬝ᵥ x) - t c * (ν c * (g c ⬝ᵥ x)) := fun c => by ring
  rw [Finset.sum_congr rfl fun c _ => hsplit c, Finset.sum_sub_distrib] at h0
  linarith [h0]

/-- The multiplier reading in the CENTERED shape: a `t`-weighted sum of squares.
The multiplier form is positive semidefinite by inspection of this shape. -/
theorem collarMultiplier_reading_centered {g : Fin 4 → (Fin 3 → ℝ)} {t ν : Fin 4 → ℝ}
    (hsum : ∑ c, t c = 1) (hdep : ∑ c, ((1 - t c) * ν c) • g c = 0) (x : Fin 3 → ℝ) :
    x ⬝ᵥ (collarMultiplier g t ν *ᵥ x)
      = ∑ e, t e * (ν e * (g e ⬝ᵥ x) - collarSpine g ν ⬝ᵥ x) ^ 2 := by
  have hq := collar_q hdep x
  rw [collarMultiplier_reading]
  rw [Fin.sum_univ_four] at hq hsum
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  linear_combination (-(collarSpine g ν ⬝ᵥ x) ^ 2) * hsum
    + (2 * (collarSpine g ν ⬝ᵥ x)) * hq

/-- The multiplier form is positive semidefinite on the whole chart. -/
theorem collarMultiplier_reading_nonneg {g : Fin 4 → (Fin 3 → ℝ)} {t ν : Fin 4 → ℝ}
    (hsum : ∑ c, t c = 1) (htie : ∀ c, ν c ^ 2 * (1 - t c) = 3 * t c)
    (hν : ∀ c, ν c ≠ 0) (hdep : ∑ c, ((1 - t c) * ν c) • g c = 0) (x : Fin 3 → ℝ) :
    0 ≤ x ⬝ᵥ (collarMultiplier g t ν *ᵥ x) := by
  rw [collarMultiplier_reading_centered hsum hdep]
  exact Finset.sum_nonneg fun e _ =>
    mul_nonneg (collar_t_pos htie hν e).le (sq_nonneg _)

/-- **THE MULTIPLIER SENDS EACH SUPPORT ATOM TO ITS OWN NULL DIRECTION**:
`W g c = -ν c • n c`. -/
theorem collarMultiplier_mulVec_atom {g : Fin 4 → (Fin 3 → ℝ)} {t ν : Fin 4 → ℝ}
    (hgram : ∀ c d, c ≠ d → (g c ⬝ᵥ g d) * (ν c * ν d) = -1)
    (hlev : ∀ c, (g c ⬝ᵥ g c) * (t c * ν c ^ 2) = ν c ^ 2 - t c)
    (htie : ∀ c, ν c ^ 2 * (1 - t c) = 3 * t c) (hν : ∀ c, ν c ≠ 0)
    (hdep : ∑ c, ((1 - t c) * ν c) • g c = 0) (c : Fin 4) :
    collarMultiplier g t ν *ᵥ g c = (-(ν c)) • collarNull g ν c := by
  have hTν : ∑ d, (t d * ν d) • g d = collarSpine g ν := by
    have hsplit : ∀ d : Fin 4, ((1 - t d) * ν d) • g d
        = ν d • g d - (t d * ν d) • g d := fun d => by
      rw [← sub_smul]; ring_nf
    have h0 := hdep
    rw [Finset.sum_congr rfl fun d _ => hsplit d, Finset.sum_sub_distrib,
      sub_eq_zero] at h0
    rw [collarSpine, ← h0]
  have hE : ∑ d ∈ Finset.univ.erase c, (t d * ν d) • g d
      = collarSpine g ν - (t c * ν c) • g c := by
    have h := Finset.sum_erase_add Finset.univ (fun d => (t d * ν d) • g d)
      (Finset.mem_univ c)
    rw [hTν] at h
    exact eq_sub_of_add_eq h
  have e1 : collarMultiplier g t ν *ᵥ g c
      = (∑ d, ((t d * ν d ^ 2) * (g d ⬝ᵥ g c)) • g d)
        - (collarSpine g ν ⬝ᵥ g c) • collarSpine g ν := by
    rw [collarMultiplier, Matrix.sub_mulVec, Matrix.sum_mulVec, collar_atom_mulVec]
    congr 1
    exact Finset.sum_congr rfl fun d _ => by
      rw [Matrix.smul_mulVec, collar_atom_mulVec, smul_smul]
  have hcoefd : ∀ d ∈ Finset.univ.erase c,
      (ν c * ((t d * ν d ^ 2) * (g d ⬝ᵥ g c))) • g d = (-(t d * ν d)) • g d := by
    intro d hd
    have hcd : ν c * ((t d * ν d ^ 2) * (g d ⬝ᵥ g c)) = -(t d * ν d) := by
      linear_combination (t d * ν d) * hgram d c (Finset.ne_of_mem_erase hd)
    rw [hcd]
  have hneg : ∑ d ∈ Finset.univ.erase c, (-(t d * ν d)) • g d
      = -(collarSpine g ν - (t c * ν c) • g c) := by
    rw [← hE, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun d _ => by rw [neg_smul]
  have key : ν c • (collarMultiplier g t ν *ᵥ g c)
      = ν c • ((-(ν c)) • collarNull g ν c) := by
    rw [e1, smul_sub, Finset.smul_sum, smul_smul]
    rw [Finset.sum_congr rfl fun d (_ : d ∈ Finset.univ) =>
      smul_smul (ν c) ((t d * ν d ^ 2) * (g d ⬝ᵥ g c)) (g d)]
    rw [← Finset.sum_erase_add Finset.univ
      (fun d => (ν c * ((t d * ν d ^ 2) * (g d ⬝ᵥ g c))) • g d) (Finset.mem_univ c)]
    rw [Finset.sum_congr rfl hcoefd, hneg]
    rw [show ν c * ((t c * ν c ^ 2) * (g c ⬝ᵥ g c)) = ν c * (ν c ^ 2 - t c) from by
      linear_combination ν c * hlev c]
    rw [show ν c * (collarSpine g ν ⬝ᵥ g c) = ν c ^ 2 - 1 from by
      linear_combination collar_spine_atom hgram hlev htie hν c]
    rw [collarNull]
    module
  exact smul_right_injective (Fin 3 → ℝ) (hν c) key

/-- Every support atom reads the multiplier form at `3` — the trace. -/
theorem collarMultiplier_atom_reading {g : Fin 4 → (Fin 3 → ℝ)} {t ν : Fin 4 → ℝ}
    (hgram : ∀ c d, c ≠ d → (g c ⬝ᵥ g d) * (ν c * ν d) = -1)
    (hlev : ∀ c, (g c ⬝ᵥ g c) * (t c * ν c ^ 2) = ν c ^ 2 - t c)
    (htie : ∀ c, ν c ^ 2 * (1 - t c) = 3 * t c) (hν : ∀ c, ν c ≠ 0)
    (hdep : ∑ c, ((1 - t c) * ν c) • g c = 0) (c : Fin 4) :
    g c ⬝ᵥ (collarMultiplier g t ν *ᵥ g c) = 3 := by
  rw [collarMultiplier_mulVec_atom hgram hlev htie hν hdep c, dotProduct_smul, smul_eq_mul]
  linear_combination -(collar_null_self hgram hlev htie hν c)

/-- The trace of the multiplier form is `3`. -/
theorem collarMultiplier_trace {g : Fin 4 → (Fin 3 → ℝ)} {t ν : Fin 4 → ℝ}
    (hsum : ∑ c, t c = 1)
    (hgram : ∀ c d, c ≠ d → (g c ⬝ᵥ g d) * (ν c * ν d) = -1)
    (hlev : ∀ c, (g c ⬝ᵥ g c) * (t c * ν c ^ 2) = ν c ^ 2 - t c)
    (htie : ∀ c, ν c ^ 2 * (1 - t c) = 3 * t c) (hν : ∀ c, ν c ≠ 0) :
    Matrix.trace (collarMultiplier g t ν) = 3 := by
  have hself : collarSpine g ν ⬝ᵥ collarSpine g ν
      = ∑ d, ν d * (g d ⬝ᵥ collarSpine g ν) := by
    rw [collarSpine, collar_sum_smul_dot]
  have hterm : ∀ d : Fin 4, ν d * (g d ⬝ᵥ collarSpine g ν) = ν d ^ 2 - 1 := by
    intro d
    rw [dotProduct_comm]
    linear_combination collar_spine_atom hgram hlev htie hν d
  have htermW : ∀ c : Fin 4,
      Matrix.trace ((t c * ν c ^ 2) • atomMatrix (g c)) = ν c ^ 2 - t c := by
    intro c
    rw [Matrix.trace_smul, collar_trace_atom, smul_eq_mul]
    linear_combination hlev c
  rw [collarMultiplier, Matrix.trace_sub, Matrix.trace_sum, collar_trace_atom, hself,
    Finset.sum_congr rfl fun d _ => hterm d, Finset.sum_congr rfl fun c _ => htermW c]
  rw [Fin.sum_univ_four] at hsum
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  linarith [hsum]

/-! ## Part 4 — the curvature forms -/

/-- The curvature reading, split against the multiplier and the null square. -/
theorem collarCurvature_reading (g : Fin 4 → (Fin 3 → ℝ)) (t ν : Fin 4 → ℝ)
    (c : Fin 4) (x : Fin 3 → ℝ) :
    x ⬝ᵥ (collarCurvature g t ν c *ᵥ x)
      = (1 - t c) * (x ⬝ᵥ (collarMultiplier g t ν *ᵥ x))
        - t c * (collarNull g ν c ⬝ᵥ x) ^ 2 := by
  rw [collarCurvature, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
    Matrix.smul_mulVec, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    dotProduct_atomMatrix_mulVec]

/-- The curvature form kills its own support atom. -/
theorem collarCurvature_mulVec_atom {g : Fin 4 → (Fin 3 → ℝ)} {t ν : Fin 4 → ℝ}
    (hgram : ∀ c d, c ≠ d → (g c ⬝ᵥ g d) * (ν c * ν d) = -1)
    (hlev : ∀ c, (g c ⬝ᵥ g c) * (t c * ν c ^ 2) = ν c ^ 2 - t c)
    (htie : ∀ c, ν c ^ 2 * (1 - t c) = 3 * t c) (hν : ∀ c, ν c ≠ 0)
    (hdep : ∑ c, ((1 - t c) * ν c) • g c = 0) (c : Fin 4) :
    collarCurvature g t ν c *ᵥ g c = 0 := by
  rw [collarCurvature, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    collarMultiplier_mulVec_atom hgram hlev htie hν hdep c, collar_atom_mulVec]
  rw [smul_smul, smul_smul, ← sub_smul]
  have hzero : (1 - t c) * -ν c - t c * (collarNull g ν c ⬝ᵥ g c) = 0 := by
    have hself := collar_null_self hgram hlev htie hν c
    rw [dotProduct_comm] at hself
    refine mul_left_cancel₀ (hν c) ?_
    rw [mul_zero]
    linear_combination -htie c - t c * hself
  rw [hzero, zero_smul]

/-- The multiplier form is symmetric. -/
theorem collarMultiplier_transpose (g : Fin 4 → (Fin 3 → ℝ)) (t ν : Fin 4 → ℝ) :
    (collarMultiplier g t ν)ᵀ = collarMultiplier g t ν := by
  rw [collarMultiplier, Matrix.transpose_sub, Matrix.transpose_sum, collar_atom_transpose]
  congr 1
  exact Finset.sum_congr rfl fun d _ => by
    rw [Matrix.transpose_smul, collar_atom_transpose]

/-- The curvature form is symmetric. -/
theorem collarCurvature_transpose (g : Fin 4 → (Fin 3 → ℝ)) (t ν : Fin 4 → ℝ) (c : Fin 4) :
    (collarCurvature g t ν c)ᵀ = collarCurvature g t ν c := by
  rw [collarCurvature, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_smul,
    collar_atom_transpose, collarMultiplier_transpose]

/-- The curvature reading depends only on the DRIFT from the support atom. -/
theorem collarCurvature_reading_drift {g : Fin 4 → (Fin 3 → ℝ)} {t ν : Fin 4 → ℝ}
    (hgram : ∀ c d, c ≠ d → (g c ⬝ᵥ g d) * (ν c * ν d) = -1)
    (hlev : ∀ c, (g c ⬝ᵥ g c) * (t c * ν c ^ 2) = ν c ^ 2 - t c)
    (htie : ∀ c, ν c ^ 2 * (1 - t c) = 3 * t c) (hν : ∀ c, ν c ≠ 0)
    (hdep : ∑ c, ((1 - t c) * ν c) • g c = 0) (c : Fin 4) (x : Fin 3 → ℝ) :
    x ⬝ᵥ (collarCurvature g t ν c *ᵥ x)
      = (x - g c) ⬝ᵥ (collarCurvature g t ν c *ᵥ (x - g c)) := by
  have hker := collarCurvature_mulVec_atom hgram hlev htie hν hdep c
  have hsym := collarCurvature_transpose g t ν c
  have hgx : g c ⬝ᵥ (collarCurvature g t ν c *ᵥ x)
      = (collarCurvature g t ν c *ᵥ g c) ⬝ᵥ x := dotProduct_mulVec_symm hsym _ _
  rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, hker,
    dotProduct_zero, dotProduct_zero, hgx, hker, zero_dotProduct]
  ring

/-- **THE PARAMETRIC PSD CERTIFICATE.**  Every curvature reading is nonnegative,
at every chart point, by one weighted Cauchy–Schwarz against the dependency.
The corner module proved this form by form with explicit squares; here it is a
LAW of the chart. -/
theorem collarCurvature_reading_nonneg {g : Fin 4 → (Fin 3 → ℝ)} {t ν : Fin 4 → ℝ}
    (hsum : ∑ c, t c = 1) (htie : ∀ c, ν c ^ 2 * (1 - t c) = 3 * t c)
    (hν : ∀ c, ν c ≠ 0) (hdep : ∑ c, ((1 - t c) * ν c) • g c = 0)
    (c : Fin 4) (x : Fin 3 → ℝ) :
    0 ≤ x ⬝ᵥ (collarCurvature g t ν c *ᵥ x) := by
  have htP : ∀ e, (0:ℝ) ≤ t e := fun e => (collar_t_pos htie hν e).le
  have hq := collar_q hdep x
  rw [collarCurvature_reading, collarMultiplier_reading_centered hsum hdep]
  have hn : collarNull g ν c ⬝ᵥ x
      = collarSpine g ν ⬝ᵥ x - ν c * (g c ⬝ᵥ x) := by
    rw [collarNull, sub_dotProduct, smul_dotProduct, smul_eq_mul]
  rw [hn]
  have hzero : ∑ e, t e * (ν e * (g e ⬝ᵥ x) - collarSpine g ν ⬝ᵥ x) = 0 := by
    have hexp : ∀ e : Fin 4, t e * (ν e * (g e ⬝ᵥ x) - collarSpine g ν ⬝ᵥ x)
        = t e * (ν e * (g e ⬝ᵥ x)) - t e * (collarSpine g ν ⬝ᵥ x) := fun e => by ring
    rw [Finset.sum_congr rfl fun e _ => hexp e, Finset.sum_sub_distrib, hq,
      ← Finset.sum_mul, hsum, one_mul, sub_self]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.erase c)
    (fun e => Real.sqrt (t e))
    (fun e => Real.sqrt (t e) * (ν e * (g e ⬝ᵥ x) - collarSpine g ν ⬝ᵥ x))
  have hcs1 : ∀ e ∈ Finset.univ.erase c, Real.sqrt (t e)
      * (Real.sqrt (t e) * (ν e * (g e ⬝ᵥ x) - collarSpine g ν ⬝ᵥ x))
      = t e * (ν e * (g e ⬝ᵥ x) - collarSpine g ν ⬝ᵥ x) := fun e _ => by
    rw [← mul_assoc, Real.mul_self_sqrt (htP e)]
  have hcs2 : ∀ e ∈ Finset.univ.erase c, Real.sqrt (t e) ^ 2 = t e := fun e _ =>
    Real.sq_sqrt (htP e)
  have hcs3 : ∀ e ∈ Finset.univ.erase c,
      (Real.sqrt (t e) * (ν e * (g e ⬝ᵥ x) - collarSpine g ν ⬝ᵥ x)) ^ 2
      = t e * (ν e * (g e ⬝ᵥ x) - collarSpine g ν ⬝ᵥ x) ^ 2 := fun e _ => by
    rw [mul_pow, Real.sq_sqrt (htP e)]
  rw [Finset.sum_congr rfl hcs1, Finset.sum_congr rfl hcs2,
    Finset.sum_congr rfl hcs3] at hcs
  have h1 := Finset.sum_erase_add Finset.univ
    (fun e => t e * (ν e * (g e ⬝ᵥ x) - collarSpine g ν ⬝ᵥ x)) (Finset.mem_univ c)
  have h2 := Finset.sum_erase_add Finset.univ (fun e => t e) (Finset.mem_univ c)
  have h3 := Finset.sum_erase_add Finset.univ
    (fun e => t e * (ν e * (g e ⬝ᵥ x) - collarSpine g ν ⬝ᵥ x) ^ 2) (Finset.mem_univ c)
  rw [hzero] at h1
  rw [hsum] at h2
  have hE1 : ∑ e ∈ Finset.univ.erase c,
      t e * (ν e * (g e ⬝ᵥ x) - collarSpine g ν ⬝ᵥ x)
      = -(t c * (ν c * (g c ⬝ᵥ x) - collarSpine g ν ⬝ᵥ x)) := by linarith [h1]
  have hE1sq : (∑ e ∈ Finset.univ.erase c,
      t e * (ν e * (g e ⬝ᵥ x) - collarSpine g ν ⬝ᵥ x)) ^ 2
      = t c ^ 2 * (ν c * (g c ⬝ᵥ x) - collarSpine g ν ⬝ᵥ x) ^ 2 := by
    rw [hE1]; ring
  have hfloor : t c ^ 2 * (ν c * (g c ⬝ᵥ x) - collarSpine g ν ⬝ᵥ x) ^ 2
      ≤ (∑ e ∈ Finset.univ.erase c, t e)
        * ∑ e ∈ Finset.univ.erase c,
            t e * (ν e * (g e ⬝ᵥ x) - collarSpine g ν ⬝ᵥ x) ^ 2 := by
    linarith [hcs, hE1sq]
  have e2 : ∑ e ∈ Finset.univ.erase c, t e = 1 - t c := by linarith [h2]
  have e3 : ∑ e ∈ Finset.univ.erase c,
      t e * (ν e * (g e ⬝ᵥ x) - collarSpine g ν ⬝ᵥ x) ^ 2
      = (∑ e, t e * (ν e * (g e ⬝ᵥ x) - collarSpine g ν ⬝ᵥ x) ^ 2)
        - t c * (ν c * (g c ⬝ᵥ x) - collarSpine g ν ⬝ᵥ x) ^ 2 := by linarith [h3]
  rw [e2, e3] at hfloor
  nlinarith [hfloor]

/-! ## Part 5 — the splitting and the trace normalization -/

/-- The `t`-weighted square sum of ALL FOUR null readings is the multiplier
reading — the label-free core of the splitting. -/
theorem collar_null_sq_sum {g : Fin 4 → (Fin 3 → ℝ)} {t ν : Fin 4 → ℝ}
    (hsum : ∑ c, t c = 1) (hdep : ∑ c, ((1 - t c) * ν c) • g c = 0) (x : Fin 3 → ℝ) :
    ∑ e, t e * (collarNull g ν e ⬝ᵥ x) ^ 2
      = x ⬝ᵥ (collarMultiplier g t ν *ᵥ x) := by
  rw [collarMultiplier_reading_centered hsum hdep]
  exact Finset.sum_congr rfl fun e _ => by
    rw [collarNull, sub_dotProduct, smul_dotProduct, smul_eq_mul]
    ring

/-- **THE PARAMETRIC SPLITTING.**  At every support label `c`, the `t`-weighted
squared null readings of the three triples KEEPING `c` split into the base
weight times the multiplier reading plus the curvature reading. -/
theorem collar_split {g : Fin 4 → (Fin 3 → ℝ)} {t ν : Fin 4 → ℝ}
    (hsum : ∑ c, t c = 1) (hdep : ∑ c, ((1 - t c) * ν c) • g c = 0)
    (c : Fin 4) (x : Fin 3 → ℝ) :
    ∑ e ∈ Finset.univ.erase c, t e * (collarNull g ν e ⬝ᵥ x) ^ 2
      = t c * (x ⬝ᵥ (collarMultiplier g t ν *ᵥ x))
        + x ⬝ᵥ (collarCurvature g t ν c *ᵥ x) := by
  have hall := collar_null_sq_sum hsum hdep x
  have hK := collarCurvature_reading g t ν c x
  have hsplit := Finset.sum_erase_add Finset.univ
    (fun e => t e * (collarNull g ν e ⬝ᵥ x) ^ 2) (Finset.mem_univ c)
  linarith [hall, hK, hsplit]

/-- **THE TRACE NORMALIZATION.**  The `t`-weighted null norms total `3`, the
trace of the multiplier form.  This is the identity that cancels the constant
in the master identity. -/
theorem collar_null_normSq_sum {g : Fin 4 → (Fin 3 → ℝ)} {t ν : Fin 4 → ℝ}
    (hsum : ∑ c, t c = 1)
    (hgram : ∀ c d, c ≠ d → (g c ⬝ᵥ g d) * (ν c * ν d) = -1)
    (hlev : ∀ c, (g c ⬝ᵥ g c) * (t c * ν c ^ 2) = ν c ^ 2 - t c)
    (htie : ∀ c, ν c ^ 2 * (1 - t c) = 3 * t c) (hν : ∀ c, ν c ≠ 0) :
    ∑ e, t e * (collarNull g ν e ⬝ᵥ collarNull g ν e) = 3 := by
  have hnorm : ∀ e : Fin 4, collarNull g ν e ⬝ᵥ collarNull g ν e
      = ∑ d ∈ Finset.univ.erase e, ν d ^ 2 := by
    intro e
    have hexp : collarNull g ν e ⬝ᵥ collarNull g ν e
        = (∑ d, ν d * (g d ⬝ᵥ collarNull g ν e))
          - ν e * (g e ⬝ᵥ collarNull g ν e) := by
      nth_rewrite 1 [collarNull]
      rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, collarSpine,
        collar_sum_smul_dot]
    rw [hexp, ← Finset.sum_erase_add Finset.univ
      (fun d => ν d * (g d ⬝ᵥ collarNull g ν e)) (Finset.mem_univ e)]
    rw [show (∑ d ∈ Finset.univ.erase e, ν d * (g d ⬝ᵥ collarNull g ν e))
        = ∑ d ∈ Finset.univ.erase e, ν d ^ 2 from Finset.sum_congr rfl fun d hd => by
      rw [collar_null_atom hgram hlev htie hν (Finset.ne_of_mem_erase hd), ← pow_two]]
    ring
  rw [Finset.sum_congr rfl fun e _ => by rw [hnorm e]]
  have h0 := htie 0
  have h1 := htie 1
  have h2 := htie 2
  have h3 := htie 3
  rw [Fin.sum_univ_four] at hsum
  rw [Fin.sum_univ_four]
  rw [show (Finset.univ.erase (0 : Fin 4)) = {1, 2, 3} from by decide,
    show (Finset.univ.erase (1 : Fin 4)) = {0, 2, 3} from by decide,
    show (Finset.univ.erase (2 : Fin 4)) = {0, 1, 3} from by decide,
    show (Finset.univ.erase (3 : Fin 4)) = {0, 1, 2} from by decide]
  rw [show ∑ d ∈ ({1, 2, 3} : Finset (Fin 4)), ν d ^ 2 = ν 1 ^ 2 + ν 2 ^ 2 + ν 3 ^ 2 from by
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_singleton]; ring,
    show ∑ d ∈ ({0, 2, 3} : Finset (Fin 4)), ν d ^ 2 = ν 0 ^ 2 + ν 2 ^ 2 + ν 3 ^ 2 from by
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_singleton]; ring,
    show ∑ d ∈ ({0, 1, 3} : Finset (Fin 4)), ν d ^ 2 = ν 0 ^ 2 + ν 1 ^ 2 + ν 3 ^ 2 from by
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_singleton]; ring,
    show ∑ d ∈ ({0, 1, 2} : Finset (Fin 4)), ν d ^ 2 = ν 0 ^ 2 + ν 1 ^ 2 + ν 2 ^ 2 from by
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_singleton]; ring]
  linear_combination h0 + h1 + h2 + h3
    + (ν 0 ^ 2 + ν 1 ^ 2 + ν 2 ^ 2 + ν 3 ^ 2 + 3) * hsum

/-! ## Part 6 — Parseval prices any form at its trace -/

/-- **THE TRACE PAIRING.**  A Parseval family of four support atoms and two live
atoms prices ANY quadratic form at its trace.  This generalizes the fence's
`Gtz.sum_weight_mul_multReading` from `diag(6,6,18)` to every form at once. -/
theorem parseval_reading_sum_trace (W : Matrix (Fin 3) (Fin 3) ℝ)
    (h : Fin 4 → (Fin 3 → ℝ)) (hy hz : Fin 3 → ℝ) (s : Fin 4 → ℝ) (sy sz : ℝ)
    (hpar : (∑ c, s c • atomMatrix (h c)) + sy • atomMatrix hy + sz • atomMatrix hz
      = (1 : Matrix (Fin 3) (Fin 3) ℝ)) :
    (∑ c, s c * (h c ⬝ᵥ (W *ᵥ h c))) + sy * (hy ⬝ᵥ (W *ᵥ hy)) + sz * (hz ⬝ᵥ (W *ᵥ hz))
      = Matrix.trace W := by
  have hentry : ∀ i j : Fin 3,
      (∑ c, s c * (h c i * h c j)) + sy * (hy i * hy j) + sz * (hz i * hz j)
        = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
    intro i j
    have hread := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i j) hpar
    simpa [Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, atomMatrix,
      Matrix.vecMulVec_apply, smul_eq_mul] using hread
  have hquad : ∀ v : Fin 3 → ℝ, v ⬝ᵥ (W *ᵥ v)
      = W 0 0 * (v 0 * v 0) + W 0 1 * (v 0 * v 1) + W 0 2 * (v 0 * v 2)
        + W 1 0 * (v 1 * v 0) + W 1 1 * (v 1 * v 1) + W 1 2 * (v 1 * v 2)
        + W 2 0 * (v 2 * v 0) + W 2 1 * (v 2 * v 1) + W 2 2 * (v 2 * v 2) := by
    intro v
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three]
    ring
  have htr : Matrix.trace W = W 0 0 + W 1 1 + W 2 2 := by
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three]
  have h00 := hentry 0 0
  have h01 := hentry 0 1
  have h02 := hentry 0 2
  have h10 := hentry 1 0
  have h11 := hentry 1 1
  have h12 := hentry 1 2
  have h20 := hentry 2 0
  have h21 := hentry 2 1
  have h22 := hentry 2 2
  rw [Matrix.one_apply_eq] at h00 h11 h22
  rw [Matrix.one_apply_ne (by decide)] at h01 h02 h10 h12 h20 h21
  rw [Finset.sum_congr rfl fun c (_ : c ∈ Finset.univ) => by rw [hquad (h c)], hquad hy,
    hquad hz, htr]
  rw [Fin.sum_univ_four] at *
  linear_combination (W 0 0) * h00 + (W 0 1) * h01 + (W 0 2) * h02 + (W 1 0) * h10
    + (W 1 1) * h11 + (W 1 2) * h12 + (W 2 0) * h20 + (W 2 1) * h21 + (W 2 2) * h22

/-! ## Part 7 — THE PARAMETRIC MASTER IDENTITY -/

/-- **THE PARAMETRIC MASTER IDENTITY OF THE ESCAPE FAMILY.**  At every `(4,3)`
tie base and every Parseval configuration of four moved support atoms `h` and
two live atoms `hy, hz` with weight sum one, the `t`-weighted sum of the four
null readings splits EXACTLY into

* the live weights times their prices `3 - R_W`, where `R_W` is the reading of
  the parametric multiplier form
* the four nonnegative curvature readings of the support drifts
* the four weight-drift products `(t c - s c)(R_W(h c) - 3)`.

The alpha weights of the corner module are the BASE WEIGHTS `t e`, at scale
ten.  At the exact member (`h = g`, `s = t`, live weights zero) every term
vanishes.  No positivity, no tie, no refusal is consumed: this is one exact
identity of the chart. -/
theorem collar_master_identity {g : Fin 4 → (Fin 3 → ℝ)} {t ν : Fin 4 → ℝ}
    (hsum : ∑ c, t c = 1)
    (hgram : ∀ c d, c ≠ d → (g c ⬝ᵥ g d) * (ν c * ν d) = -1)
    (hlev : ∀ c, (g c ⬝ᵥ g c) * (t c * ν c ^ 2) = ν c ^ 2 - t c)
    (htie : ∀ c, ν c ^ 2 * (1 - t c) = 3 * t c) (hν : ∀ c, ν c ≠ 0)
    (hdep : ∑ c, ((1 - t c) * ν c) • g c = 0)
    (h : Fin 4 → (Fin 3 → ℝ)) (hy hz : Fin 3 → ℝ) (s : Fin 4 → ℝ) (sy sz : ℝ)
    (hpar : (∑ c, s c • atomMatrix (h c)) + sy • atomMatrix hy + sz • atomMatrix hz
      = (1 : Matrix (Fin 3) (Fin 3) ℝ))
    (hw : (∑ c, s c) + sy + sz = 1) :
    ∑ e, t e * (collarNull g ν e ⬝ᵥ
        (((∑ d ∈ Finset.univ.erase e, atomMatrix (h d)) - 1) *ᵥ collarNull g ν e))
      = (∑ c, (t c - s c) * ((h c ⬝ᵥ (collarMultiplier g t ν *ᵥ h c)) - 3))
        + (∑ c, (h c - g c) ⬝ᵥ (collarCurvature g t ν c *ᵥ (h c - g c)))
        + sy * (3 - hy ⬝ᵥ (collarMultiplier g t ν *ᵥ hy))
        + sz * (3 - hz ⬝ᵥ (collarMultiplier g t ν *ᵥ hz)) := by
  have hread : ∀ e : Fin 4, collarNull g ν e ⬝ᵥ
      (((∑ d ∈ Finset.univ.erase e, atomMatrix (h d)) - 1) *ᵥ collarNull g ν e)
      = (∑ d ∈ Finset.univ.erase e, (collarNull g ν e ⬝ᵥ h d) ^ 2)
        - collarNull g ν e ⬝ᵥ collarNull g ν e := by
    intro e
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.sum_mulVec, dotProduct_sum,
      Matrix.one_mulVec]
    congr 1
    exact Finset.sum_congr rfl fun d _ => by
      rw [dotProduct_atomMatrix_mulVec, dotProduct_comm]
  have hsp : ∀ cIdx : Fin 4,
      ∑ e ∈ Finset.univ.erase cIdx, t e * (collarNull g ν e ⬝ᵥ h cIdx) ^ 2
        = t cIdx * (h cIdx ⬝ᵥ (collarMultiplier g t ν *ᵥ h cIdx))
          + (h cIdx - g cIdx) ⬝ᵥ (collarCurvature g t ν cIdx *ᵥ (h cIdx - g cIdx)) := by
    intro cIdx
    rw [collar_split hsum hdep cIdx (h cIdx),
      collarCurvature_reading_drift hgram hlev htie hν hdep cIdx (h cIdx)]
  have hW := parseval_reading_sum_trace (collarMultiplier g t ν) h hy hz s sy sz hpar
  rw [collarMultiplier_trace hsum hgram hlev htie hν] at hW
  have hnorm := collar_null_normSq_sum hsum hgram hlev htie hν
  have hsp0 := hsp 0
  have hsp1 := hsp 1
  have hsp2 := hsp 2
  have hsp3 := hsp 3
  have he0 : (Finset.univ.erase (0 : Fin 4)) = {1, 2, 3} := by decide
  have he1 : (Finset.univ.erase (1 : Fin 4)) = {0, 2, 3} := by decide
  have he2 : (Finset.univ.erase (2 : Fin 4)) = {0, 1, 3} := by decide
  have he3 : (Finset.univ.erase (3 : Fin 4)) = {0, 1, 2} := by decide
  have hexp : ∀ (f : Fin 4 → ℝ) (a b c : Fin 4) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c),
      ∑ d ∈ ({a, b, c} : Finset (Fin 4)), f d = f a + f b + f c := by
    intro f a b c hab hac hbc
    rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
      Finset.sum_singleton]
    ring
  rw [he0, hexp _ 1 2 3 (by decide) (by decide) (by decide)] at hsp0
  rw [he1, hexp _ 0 2 3 (by decide) (by decide) (by decide)] at hsp1
  rw [he2, hexp _ 0 1 3 (by decide) (by decide) (by decide)] at hsp2
  rw [he3, hexp _ 0 1 2 (by decide) (by decide) (by decide)] at hsp3
  rw [Fin.sum_univ_four] at hnorm hsum hw hW
  rw [Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four]
  rw [hread 0, hread 1, hread 2, hread 3, he0, he1, he2, he3,
    hexp _ 1 2 3 (by decide) (by decide) (by decide),
    hexp _ 0 2 3 (by decide) (by decide) (by decide),
    hexp _ 0 1 3 (by decide) (by decide) (by decide),
    hexp _ 0 1 2 (by decide) (by decide) (by decide)]
  linear_combination hsp0 + hsp1 + hsp2 + hsp3 - hnorm + hW + 3 * hsum - 3 * hw

/-! ## Part 8 — the corner instance: the fence is the chart at scale ten -/

/-- The corner support labels, as chart indices. -/
def cornerSupportLabel : Fin 4 → Fin 6 := ![0, 3, 4, 5]

theorem cornerSupportLabel_zero : cornerSupportLabel 0 = 0 := rfl
theorem cornerSupportLabel_one : cornerSupportLabel 1 = 3 := rfl
theorem cornerSupportLabel_two : cornerSupportLabel 2 = 4 := rfl
theorem cornerSupportLabel_three : cornerSupportLabel 3 = 5 := rfl

/-- The corner support atoms, indexed by the chart. -/
noncomputable def cornerCollarAtom : Fin 4 → (Fin 3 → ℝ) := fun i =>
  cornerFloorAtom (cornerSupportLabel i)

/-- The corner base weights, indexed by the chart. -/
noncomputable def cornerCollarWeight : Fin 4 → ℝ := fun i =>
  cornerFloorWeight (cornerSupportLabel i)

/-- The corner normalizers `√t/s` of the kernel chart. -/
noncomputable def cornerCollarNu : Fin 4 → ℝ :=
  ![rootThree, rootFifteen / 5, rootFifteen / 5, rootFifteen / 5]

theorem cornerCollarAtom_zero : cornerCollarAtom 0 = cornerFloorAtom 0 := rfl
theorem cornerCollarAtom_one : cornerCollarAtom 1 = cornerFloorAtom 3 := rfl
theorem cornerCollarAtom_two : cornerCollarAtom 2 = cornerFloorAtom 4 := rfl
theorem cornerCollarAtom_three : cornerCollarAtom 3 = cornerFloorAtom 5 := rfl

theorem cornerCollarWeight_zero : cornerCollarWeight 0 = 1 / 2 := rfl
theorem cornerCollarWeight_one : cornerCollarWeight 1 = 1 / 6 := rfl
theorem cornerCollarWeight_two : cornerCollarWeight 2 = 1 / 6 := rfl
theorem cornerCollarWeight_three : cornerCollarWeight 3 = 1 / 6 := rfl

/-- The corner base weights sum to one. -/
theorem cornerCollar_sum : ∑ c, cornerCollarWeight c = 1 := by
  rw [Fin.sum_univ_four, cornerCollarWeight_zero, cornerCollarWeight_one,
    cornerCollarWeight_two, cornerCollarWeight_three]
  norm_num

/-- The corner normalizers are nonzero. -/
theorem cornerCollar_nu_ne : ∀ c, cornerCollarNu c ≠ 0 := by
  intro c
  fin_cases c
  · exact ne_of_gt rootThree_pos
  · show rootFifteen / 5 ≠ 0
    exact div_ne_zero (ne_of_gt rootFifteen_pos) (by norm_num)
  · show rootFifteen / 5 ≠ 0
    exact div_ne_zero (ne_of_gt rootFifteen_pos) (by norm_num)
  · show rootFifteen / 5 ≠ 0
    exact div_ne_zero (ne_of_gt rootFifteen_pos) (by norm_num)

/-- The corner tie relation `ν² (1 - t) = 3 t`. -/
theorem cornerCollar_tie : ∀ c, cornerCollarNu c ^ 2 * (1 - cornerCollarWeight c)
    = 3 * cornerCollarWeight c := by
  intro c
  fin_cases c <;>
    simp [cornerCollarNu, cornerCollarWeight, cornerSupportLabel, cornerFloorWeight] <;>
    ring_nf <;>
    first
      | linear_combination (1 / 2 : ℝ) * rootThree_sq_eq
      | linear_combination (1 / 30 : ℝ) * rootFifteen_sq_eq

/-- The corner pair Gram law `(g_c ⬝ᵥ g_d)(ν_c ν_d) = -1`. -/
theorem cornerCollar_gram : ∀ c d, c ≠ d →
    (cornerCollarAtom c ⬝ᵥ cornerCollarAtom d) * (cornerCollarNu c * cornerCollarNu d)
      = -1 := by
  intro c d hcd
  fin_cases c <;> fin_cases d <;>
    first
      | exact absurd rfl hcd
      | (simp [cornerCollarAtom, cornerCollarNu, cornerSupportLabel, cornerFloorAtom,
           dotProduct, Fin.sum_univ_three]
         first
           | linear_combination (-(rootFifteen ^ 2) / 45) * rootThree_sq_eq
               + (-1 / 15 : ℝ) * rootFifteen_sq_eq
           | linear_combination (rootFifteen ^ 2 / 225) * rootThree_sq_eq
               + (-1 / 15 : ℝ) * rootFifteen_sq_eq
           | linear_combination (-(8 * rootFifteen ^ 2) / 225) * rootThree_sq_eq
               + (-1 / 15 : ℝ) * rootFifteen_sq_eq)

/-- The corner leverage law `(g_c ⬝ᵥ g_c)(t_c ν_c²) = ν_c² - t_c`. -/
theorem cornerCollar_lev : ∀ c, (cornerCollarAtom c ⬝ᵥ cornerCollarAtom c)
    * (cornerCollarWeight c * cornerCollarNu c ^ 2)
    = cornerCollarNu c ^ 2 - cornerCollarWeight c := by
  intro c
  fin_cases c <;>
    simp [cornerCollarAtom, cornerCollarNu, cornerCollarWeight, cornerSupportLabel,
      cornerFloorAtom, cornerFloorWeight, dotProduct, Fin.sum_univ_three] <;>
    first
      | linear_combination ((rootFifteen ^ 2 - 18) / 18) * rootThree_sq_eq
          + (1 / 6 : ℝ) * rootFifteen_sq_eq
      | linear_combination (rootFifteen ^ 2 / 1350) * rootThree_sq_eq
          + (-1 / 90 : ℝ) * rootFifteen_sq_eq
      | linear_combination (rootFifteen ^ 2 / 135) * rootThree_sq_eq
          + (-1 / 90 : ℝ) * rootFifteen_sq_eq

/-- The corner dependency `∑ (1 - t_c) ν_c g_c = 0`. -/
theorem cornerCollar_dep : ∑ c, ((1 - cornerCollarWeight c) * cornerCollarNu c)
    • cornerCollarAtom c = 0 := by
  funext i
  rw [Fin.sum_univ_four]
  fin_cases i <;>
    simp [cornerCollarAtom, cornerCollarNu, cornerCollarWeight, cornerSupportLabel,
      cornerFloorAtom, cornerFloorWeight] <;>
    ring

/-- The chart null vector that drops the chart label `0` is the fence null of
`{3, 4, 5}`, at scale `-√3·√15/5`. -/
theorem cornerCollar_null_zero : collarNull cornerCollarAtom cornerCollarNu 0
    = (-(rootThree * rootFifteen) / 5) • cornerNull345 := by
  funext i
  rw [collarNull, collarSpine, Fin.sum_univ_four]
  fin_cases i <;>
    simp [cornerCollarAtom, cornerCollarNu, cornerSupportLabel, cornerFloorAtom,
      cornerNull345] <;>
    ring

/-- The chart null vector that drops the chart label `1` is the fence null of
`{0, 4, 5}`, at scale `-√15/5`. -/
theorem cornerCollar_null_one : collarNull cornerCollarAtom cornerCollarNu 1
    = (-(rootFifteen) / 5) • cornerNull045 := by
  funext i
  rw [collarNull, collarSpine, Fin.sum_univ_four]
  fin_cases i <;>
    simp [cornerCollarAtom, cornerCollarNu, cornerSupportLabel, cornerFloorAtom,
      cornerNull045] <;>
    ring

/-- The chart null vector that drops the chart label `2` is the fence null of
`{0, 3, 5}`, at scale `√15/5`. -/
theorem cornerCollar_null_two : collarNull cornerCollarAtom cornerCollarNu 2
    = (rootFifteen / 5) • cornerNull035 := by
  funext i
  rw [collarNull, collarSpine, Fin.sum_univ_four]
  fin_cases i <;>
    simp [cornerCollarAtom, cornerCollarNu, cornerSupportLabel, cornerFloorAtom,
      cornerNull035] <;>
    ring

/-- The chart null vector that drops the chart label `3` is the fence null of
`{0, 3, 4}`, at scale `√15/5`. -/
theorem cornerCollar_null_three : collarNull cornerCollarAtom cornerCollarNu 3
    = (rootFifteen / 5) • cornerNull034 := by
  funext i
  rw [collarNull, collarSpine, Fin.sum_univ_four]
  fin_cases i <;>
    simp [cornerCollarAtom, cornerCollarNu, cornerSupportLabel, cornerFloorAtom,
      cornerNull034] <;>
    ring

/-- **THE MULTIPLIER BRIDGE.**  At the corner data the parametric multiplier
form reads exactly one tenth of the fence multiplier `diag(6,6,18)`. -/
theorem cornerCollar_multiplier_reading (x : Fin 3 → ℝ) :
    x ⬝ᵥ (collarMultiplier cornerCollarAtom cornerCollarWeight cornerCollarNu *ᵥ x)
      = (1 / 10) * multReading x := by
  rw [collarMultiplier_reading, multReading_expand]
  rw [show collarSpine cornerCollarAtom cornerCollarNu ⬝ᵥ x
      = ∑ c, cornerCollarNu c * (cornerCollarAtom c ⬝ᵥ x) from by
    rw [collarSpine, collar_sum_smul_dot]]
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  simp [cornerCollarAtom, cornerCollarNu, cornerCollarWeight, cornerSupportLabel,
    cornerFloorAtom, cornerFloorWeight, dotProduct, Fin.sum_univ_three]
  ring_nf
  linear_combination (rootFifteen ^ 2 * (x 1 ^ 2 + 3 * x 2 ^ 2) / 75) * rootThree_sq_eq
    + ((x 0 ^ 2 + x 1 ^ 2 + 3 * x 2 ^ 2) / 25) * rootFifteen_sq_eq

/-- **THE CURVATURE BRIDGE AT THE BLIND-CAPABLE LABEL.**  The chart curvature at
index `0` reads one tenth of `cornerCurvature0`, in the fence's drift form. -/
theorem cornerCollar_curvature_zero (x : Fin 3 → ℝ) :
    x ⬝ᵥ (collarCurvature cornerCollarAtom cornerCollarWeight cornerCollarNu 0 *ᵥ x)
      = (1 / 10)
        * ((x - cornerFloorAtom 0) ⬝ᵥ (cornerCurvature0 *ᵥ (x - cornerFloorAtom 0))) := by
  have h1 := collar_split cornerCollar_sum cornerCollar_dep 0 x
  have h2 := cornerSplit_zero x
  rw [show (Finset.univ.erase (0 : Fin 4)) = {1, 2, 3} from by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton] at h1
  rw [cornerCollar_null_one, cornerCollar_null_two, cornerCollar_null_three,
    cornerCollarWeight_zero, cornerCollarWeight_one, cornerCollarWeight_two,
    cornerCollarWeight_three, cornerCollar_multiplier_reading] at h1
  simp only [smul_dotProduct, smul_eq_mul, mul_pow] at h1
  rw [dotProduct_comm x cornerNull034, dotProduct_comm x cornerNull035,
    dotProduct_comm x cornerNull045] at h2
  linear_combination -h1 + (1 / 10) * h2
    + (((cornerNull034 ⬝ᵥ x) ^ 2 + (cornerNull035 ⬝ᵥ x) ^ 2 + (cornerNull045 ⬝ᵥ x) ^ 2)
        / 150) * rootFifteen_sq_eq

/-- The curvature bridge at the chart index `1` (the fence label `3`). -/
theorem cornerCollar_curvature_one (x : Fin 3 → ℝ) :
    x ⬝ᵥ (collarCurvature cornerCollarAtom cornerCollarWeight cornerCollarNu 1 *ᵥ x)
      = (1 / 10)
        * ((x - cornerFloorAtom 3) ⬝ᵥ (cornerCurvature3 *ᵥ (x - cornerFloorAtom 3))) := by
  have h1 := collar_split cornerCollar_sum cornerCollar_dep 1 x
  have h2 := cornerSplit_three x
  rw [show (Finset.univ.erase (1 : Fin 4)) = {0, 2, 3} from by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton] at h1
  rw [cornerCollar_null_zero, cornerCollar_null_two, cornerCollar_null_three,
    cornerCollarWeight_zero, cornerCollarWeight_one, cornerCollarWeight_two,
    cornerCollarWeight_three, cornerCollar_multiplier_reading] at h1
  simp only [smul_dotProduct, smul_eq_mul, mul_pow] at h1
  rw [dotProduct_comm x cornerNull034, dotProduct_comm x cornerNull035,
    dotProduct_comm x cornerNull345] at h2
  linear_combination -h1 + (1 / 10) * h2
    + ((cornerNull345 ⬝ᵥ x) ^ 2 * rootFifteen ^ 2 / 50) * rootThree_sq_eq
    + (3 * (cornerNull345 ⬝ᵥ x) ^ 2 / 50
        + ((cornerNull034 ⬝ᵥ x) ^ 2 + (cornerNull035 ⬝ᵥ x) ^ 2) / 150) * rootFifteen_sq_eq

/-- The curvature bridge at the chart index `2` (the fence label `4`). -/
theorem cornerCollar_curvature_two (x : Fin 3 → ℝ) :
    x ⬝ᵥ (collarCurvature cornerCollarAtom cornerCollarWeight cornerCollarNu 2 *ᵥ x)
      = (1 / 10)
        * ((x - cornerFloorAtom 4) ⬝ᵥ (cornerCurvature4 *ᵥ (x - cornerFloorAtom 4))) := by
  have h1 := collar_split cornerCollar_sum cornerCollar_dep 2 x
  have h2 := cornerSplit_four x
  rw [show (Finset.univ.erase (2 : Fin 4)) = {0, 1, 3} from by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton] at h1
  rw [cornerCollar_null_zero, cornerCollar_null_one, cornerCollar_null_three,
    cornerCollarWeight_zero, cornerCollarWeight_one, cornerCollarWeight_two,
    cornerCollarWeight_three, cornerCollar_multiplier_reading] at h1
  simp only [smul_dotProduct, smul_eq_mul, mul_pow] at h1
  rw [dotProduct_comm x cornerNull034, dotProduct_comm x cornerNull045,
    dotProduct_comm x cornerNull345] at h2
  linear_combination -h1 + (1 / 10) * h2
    + ((cornerNull345 ⬝ᵥ x) ^ 2 * rootFifteen ^ 2 / 50) * rootThree_sq_eq
    + (3 * (cornerNull345 ⬝ᵥ x) ^ 2 / 50
        + ((cornerNull034 ⬝ᵥ x) ^ 2 + (cornerNull045 ⬝ᵥ x) ^ 2) / 150) * rootFifteen_sq_eq

/-- The curvature bridge at the chart index `3` (the fence label `5`). -/
theorem cornerCollar_curvature_three (x : Fin 3 → ℝ) :
    x ⬝ᵥ (collarCurvature cornerCollarAtom cornerCollarWeight cornerCollarNu 3 *ᵥ x)
      = (1 / 10)
        * ((x - cornerFloorAtom 5) ⬝ᵥ (cornerCurvature5 *ᵥ (x - cornerFloorAtom 5))) := by
  have h1 := collar_split cornerCollar_sum cornerCollar_dep 3 x
  have h2 := cornerSplit_five x
  rw [show (Finset.univ.erase (3 : Fin 4)) = {0, 1, 2} from by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton] at h1
  rw [cornerCollar_null_zero, cornerCollar_null_one, cornerCollar_null_two,
    cornerCollarWeight_zero, cornerCollarWeight_one, cornerCollarWeight_two,
    cornerCollarWeight_three, cornerCollar_multiplier_reading] at h1
  simp only [smul_dotProduct, smul_eq_mul, mul_pow] at h1
  rw [dotProduct_comm x cornerNull035, dotProduct_comm x cornerNull045,
    dotProduct_comm x cornerNull345] at h2
  linear_combination -h1 + (1 / 10) * h2
    + ((cornerNull345 ⬝ᵥ x) ^ 2 * rootFifteen ^ 2 / 50) * rootThree_sq_eq
    + (3 * (cornerNull345 ⬝ᵥ x) ^ 2 / 50
        + ((cornerNull035 ⬝ᵥ x) ^ 2 + (cornerNull045 ⬝ᵥ x) ^ 2) / 150) * rootFifteen_sq_eq

/-- **THE FENCE IS THE INSTANCE.**  The corner master identity
`Gtz.cornerBoundary_master_identity` — the exact statement — falls out of the
parametric identity `Gtz.collar_master_identity` at the corner chart data, at
scale ten.  This is the specialization check of the collar lane. -/
theorem cornerBoundary_master_identity_of_collar
    (h : Fin 6 → (Fin 3 → ℝ)) (s : Fin 6 → ℝ)
    (hparseval : ∑ c, s c • atomMatrix (h c) = (1 : Matrix (Fin 3) (Fin 3) ℝ))
    (hsum : ∑ c, s c = 1) :
    nullReading h {0, 3, 4} cornerNull034 + nullReading h {0, 3, 5} cornerNull035
        + nullReading h {0, 4, 5} cornerNull045 + 9 * nullReading h {3, 4, 5} cornerNull345
      = 2514 / 125 * s 1 + 2136 / 125 * s 2
        + ((h 0 - cornerFloorAtom 0) ⬝ᵥ (cornerCurvature0 *ᵥ (h 0 - cornerFloorAtom 0))
            + (h 3 - cornerFloorAtom 3) ⬝ᵥ (cornerCurvature3 *ᵥ (h 3 - cornerFloorAtom 3))
            + (h 4 - cornerFloorAtom 4) ⬝ᵥ (cornerCurvature4 *ᵥ (h 4 - cornerFloorAtom 4))
            + (h 5 - cornerFloorAtom 5) ⬝ᵥ (cornerCurvature5 *ᵥ (h 5 - cornerFloorAtom 5)))
        + ((1 / 2 - s 0) * (multReading (h 0) - 30)
            + (1 / 6 - s 3) * (multReading (h 3) - 30)
            + (1 / 6 - s 4) * (multReading (h 4) - 30)
            + (1 / 6 - s 5) * (multReading (h 5) - 30))
        - s 1 * (multReading (h 1) - 1236 / 125)
        - s 2 * (multReading (h 2) - 1614 / 125) := by
  have hpar' : (∑ c, (fun i => s (cornerSupportLabel i)) c
        • atomMatrix ((fun i => h (cornerSupportLabel i)) c))
      + s 1 • atomMatrix (h 1) + s 2 • atomMatrix (h 2)
      = (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [Fin.sum_univ_four]
    rw [Fin.sum_univ_six] at hparseval
    show s 0 • atomMatrix (h 0) + s 3 • atomMatrix (h 3) + s 4 • atomMatrix (h 4)
        + s 5 • atomMatrix (h 5) + s 1 • atomMatrix (h 1) + s 2 • atomMatrix (h 2) = 1
    rw [← hparseval]
    abel
  have hw' : (∑ c, (fun i => s (cornerSupportLabel i)) c) + s 1 + s 2 = 1 := by
    rw [Fin.sum_univ_four]
    rw [Fin.sum_univ_six] at hsum
    show s 0 + s 3 + s 4 + s 5 + s 1 + s 2 = 1
    linarith [hsum]
  have hinst := collar_master_identity cornerCollar_sum cornerCollar_gram cornerCollar_lev
    cornerCollar_tie cornerCollar_nu_ne cornerCollar_dep
    (fun i => h (cornerSupportLabel i)) (h 1) (h 2)
    (fun i => s (cornerSupportLabel i)) (s 1) (s 2) hpar' hw'
  rw [Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four] at hinst
  simp only [cornerSupportLabel_zero, cornerSupportLabel_one, cornerSupportLabel_two,
    cornerSupportLabel_three] at hinst
  have hgap0 : (∑ d ∈ Finset.univ.erase (0 : Fin 4),
      atomMatrix (h (cornerSupportLabel d)))
      = ∑ c ∈ ({3, 4, 5} : Finset (Fin 6)), atomMatrix (h c) := by
    rw [show (Finset.univ.erase (0 : Fin 4)) = {1, 2, 3} from by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    rfl
  have hgap1 : (∑ d ∈ Finset.univ.erase (1 : Fin 4),
      atomMatrix (h (cornerSupportLabel d)))
      = ∑ c ∈ ({0, 4, 5} : Finset (Fin 6)), atomMatrix (h c) := by
    rw [show (Finset.univ.erase (1 : Fin 4)) = {0, 2, 3} from by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    rfl
  have hgap2 : (∑ d ∈ Finset.univ.erase (2 : Fin 4),
      atomMatrix (h (cornerSupportLabel d)))
      = ∑ c ∈ ({0, 3, 5} : Finset (Fin 6)), atomMatrix (h c) := by
    rw [show (Finset.univ.erase (2 : Fin 4)) = {0, 1, 3} from by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    rfl
  have hgap3 : (∑ d ∈ Finset.univ.erase (3 : Fin 4),
      atomMatrix (h (cornerSupportLabel d)))
      = ∑ c ∈ ({0, 3, 4} : Finset (Fin 6)), atomMatrix (h c) := by
    rw [show (Finset.univ.erase (3 : Fin 4)) = {0, 1, 2} from by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    rfl
  rw [hgap0, hgap1, hgap2, hgap3, cornerCollar_null_zero, cornerCollar_null_one,
    cornerCollar_null_two, cornerCollar_null_three] at hinst
  simp only [smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul] at hinst
  rw [show cornerNull345 ⬝ᵥ (((∑ c ∈ ({3, 4, 5} : Finset (Fin 6)), atomMatrix (h c)) - 1)
        *ᵥ cornerNull345) = nullReading h {3, 4, 5} cornerNull345 from rfl,
    show cornerNull045 ⬝ᵥ (((∑ c ∈ ({0, 4, 5} : Finset (Fin 6)), atomMatrix (h c)) - 1)
        *ᵥ cornerNull045) = nullReading h {0, 4, 5} cornerNull045 from rfl,
    show cornerNull035 ⬝ᵥ (((∑ c ∈ ({0, 3, 5} : Finset (Fin 6)), atomMatrix (h c)) - 1)
        *ᵥ cornerNull035) = nullReading h {0, 3, 5} cornerNull035 from rfl,
    show cornerNull034 ⬝ᵥ (((∑ c ∈ ({0, 3, 4} : Finset (Fin 6)), atomMatrix (h c)) - 1)
        *ᵥ cornerNull034) = nullReading h {0, 3, 4} cornerNull034 from rfl] at hinst
  rw [cornerCollar_multiplier_reading (h 0), cornerCollar_multiplier_reading (h 3),
    cornerCollar_multiplier_reading (h 4), cornerCollar_multiplier_reading (h 5),
    cornerCollar_multiplier_reading (h 1), cornerCollar_multiplier_reading (h 2)] at hinst
  rw [show (h 0 - cornerCollarAtom 0) ⬝ᵥ (collarCurvature cornerCollarAtom
        cornerCollarWeight cornerCollarNu 0 *ᵥ (h 0 - cornerCollarAtom 0))
      = (h 0) ⬝ᵥ (collarCurvature cornerCollarAtom cornerCollarWeight cornerCollarNu 0
        *ᵥ (h 0)) from (collarCurvature_reading_drift cornerCollar_gram cornerCollar_lev
      cornerCollar_tie cornerCollar_nu_ne cornerCollar_dep 0 (h 0)).symm,
    show (h 3 - cornerCollarAtom 1) ⬝ᵥ (collarCurvature cornerCollarAtom
        cornerCollarWeight cornerCollarNu 1 *ᵥ (h 3 - cornerCollarAtom 1))
      = (h 3) ⬝ᵥ (collarCurvature cornerCollarAtom cornerCollarWeight cornerCollarNu 1
        *ᵥ (h 3)) from (collarCurvature_reading_drift cornerCollar_gram cornerCollar_lev
      cornerCollar_tie cornerCollar_nu_ne cornerCollar_dep 1 (h 3)).symm,
    show (h 4 - cornerCollarAtom 2) ⬝ᵥ (collarCurvature cornerCollarAtom
        cornerCollarWeight cornerCollarNu 2 *ᵥ (h 4 - cornerCollarAtom 2))
      = (h 4) ⬝ᵥ (collarCurvature cornerCollarAtom cornerCollarWeight cornerCollarNu 2
        *ᵥ (h 4)) from (collarCurvature_reading_drift cornerCollar_gram cornerCollar_lev
      cornerCollar_tie cornerCollar_nu_ne cornerCollar_dep 2 (h 4)).symm,
    show (h 5 - cornerCollarAtom 3) ⬝ᵥ (collarCurvature cornerCollarAtom
        cornerCollarWeight cornerCollarNu 3 *ᵥ (h 5 - cornerCollarAtom 3))
      = (h 5) ⬝ᵥ (collarCurvature cornerCollarAtom cornerCollarWeight cornerCollarNu 3
        *ᵥ (h 5)) from (collarCurvature_reading_drift cornerCollar_gram cornerCollar_lev
      cornerCollar_tie cornerCollar_nu_ne cornerCollar_dep 3 (h 5)).symm] at hinst
  rw [cornerCollar_curvature_zero (h 0), cornerCollar_curvature_one (h 3),
    cornerCollar_curvature_two (h 4), cornerCollar_curvature_three (h 5),
    cornerCollarWeight_zero, cornerCollarWeight_one, cornerCollarWeight_two,
    cornerCollarWeight_three] at hinst
  linear_combination (10 : ℝ) * hinst
    - (rootFifteen ^ 2 * nullReading h {3, 4, 5} cornerNull345 / 5) * rootThree_sq_eq
    - ((nullReading h {0, 3, 4} cornerNull034 + nullReading h {0, 3, 5} cornerNull035
        + nullReading h {0, 4, 5} cornerNull045) / 15
       + 3 * nullReading h {3, 4, 5} cornerNull345 / 5) * rootFifteen_sq_eq

/-! ## Part 9 — the reading floor and the collar target -/

private theorem collar_neg_prod_le {a b x y : ℝ} (ha : |a| ≤ x) (hb : |b| ≤ y) :
    -(x * y) ≤ a * b := by
  obtain ⟨ha1, ha2⟩ := abs_le.mp ha
  obtain ⟨hb1, hb2⟩ := abs_le.mp hb
  nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ x - a) (by linarith : (0:ℝ) ≤ y - b),
    mul_nonneg (by linarith : (0:ℝ) ≤ x + a) (by linarith : (0:ℝ) ≤ y + b)]

/-- **THE PARAMETRIC READING FLOOR.**  Near ANY escape-family member, the
`t`-weighted null-reading sum is floored by the live mass at the member's price
`p0`, minus one quadratic allowance.  The member enters through its live atoms
`gy, gz` (their prices), one reading-Lipschitz constant `L`, and the weight
closeness; the identity, the PSD certificate and the trace pairing do the rest.
At the corner data with `p0 = 2136/1250` this is the fence's
`Gtz.cornerBoundary_reading_floor`, at scale ten. -/
theorem collar_reading_floor {g : Fin 4 → (Fin 3 → ℝ)} {t ν : Fin 4 → ℝ}
    (hsum : ∑ c, t c = 1)
    (hgram : ∀ c d, c ≠ d → (g c ⬝ᵥ g d) * (ν c * ν d) = -1)
    (hlev : ∀ c, (g c ⬝ᵥ g c) * (t c * ν c ^ 2) = ν c ^ 2 - t c)
    (htie : ∀ c, ν c ^ 2 * (1 - t c) = 3 * t c) (hν : ∀ c, ν c ≠ 0)
    (hdep : ∑ c, ((1 - t c) * ν c) • g c = 0)
    (h : Fin 4 → (Fin 3 → ℝ)) (hy hz gy gz : Fin 3 → ℝ) (s : Fin 4 → ℝ) (sy sz : ℝ)
    (hpar : (∑ c, s c • atomMatrix (h c)) + sy • atomMatrix hy + sz • atomMatrix hz
      = (1 : Matrix (Fin 3) (Fin 3) ℝ))
    (hw : (∑ c, s c) + sy + sz = 1)
    {d p0 L : ℝ}
    (hpy : p0 ≤ 3 - gy ⬝ᵥ (collarMultiplier g t ν *ᵥ gy))
    (hpz : p0 ≤ 3 - gz ⬝ᵥ (collarMultiplier g t ν *ᵥ gz))
    (hlipy : |hy ⬝ᵥ (collarMultiplier g t ν *ᵥ hy)
      - gy ⬝ᵥ (collarMultiplier g t ν *ᵥ gy)| ≤ L * d)
    (hlipz : |hz ⬝ᵥ (collarMultiplier g t ν *ᵥ hz)
      - gz ⬝ᵥ (collarMultiplier g t ν *ᵥ gz)| ≤ L * d)
    (hlipc : ∀ c, |h c ⬝ᵥ (collarMultiplier g t ν *ᵥ h c) - 3| ≤ L * d)
    (hwc : ∀ c, |t c - s c| ≤ d)
    (hsy : 0 ≤ sy) (hsz : 0 ≤ sz) (hsyd : sy ≤ d) (hszd : sz ≤ d) :
    p0 * (sy + sz) - 6 * (L * d ^ 2)
      ≤ ∑ e, t e * (collarNull g ν e ⬝ᵥ
          (((∑ d' ∈ Finset.univ.erase e, atomMatrix (h d')) - 1) *ᵥ collarNull g ν e)) := by
  rw [collar_master_identity hsum hgram hlev htie hν hdep h hy hz s sy sz hpar hw]
  have hcurv : ∀ c, 0 ≤ (h c - g c) ⬝ᵥ (collarCurvature g t ν c *ᵥ (h c - g c)) :=
    fun c => collarCurvature_reading_nonneg hsum htie hν hdep c (h c - g c)
  have hterm : ∀ c : Fin 4, -(L * d ^ 2)
      ≤ (t c - s c) * (h c ⬝ᵥ (collarMultiplier g t ν *ᵥ h c) - 3) := by
    intro c
    have hp := collar_neg_prod_le (hwc c) (hlipc c)
    calc -(L * d ^ 2) = -(d * (L * d)) := by ring
    _ ≤ _ := hp
  have hLd : 0 ≤ L * d := le_trans (abs_nonneg _) hlipy
  have hpricey : sy * p0 - L * d ^ 2
      ≤ sy * (3 - hy ⬝ᵥ (collarMultiplier g t ν *ᵥ hy)) := by
    have h1 : 0 ≤ sy * (3 - gy ⬝ᵥ (collarMultiplier g t ν *ᵥ gy) - p0) :=
      mul_nonneg hsy (by linarith [hpy])
    have h2 := abs_le.mp hlipy
    have h3 : 0 ≤ sy * (L * d - (hy ⬝ᵥ (collarMultiplier g t ν *ᵥ hy)
        - gy ⬝ᵥ (collarMultiplier g t ν *ᵥ gy))) :=
      mul_nonneg hsy (by linarith [h2.2])
    have h4 : 0 ≤ (d - sy) * (L * d) := mul_nonneg (by linarith) hLd
    nlinarith [h1, h3, h4]
  have hpricez : sz * p0 - L * d ^ 2
      ≤ sz * (3 - hz ⬝ᵥ (collarMultiplier g t ν *ᵥ hz)) := by
    have h1 : 0 ≤ sz * (3 - gz ⬝ᵥ (collarMultiplier g t ν *ᵥ gz) - p0) :=
      mul_nonneg hsz (by linarith [hpz])
    have h2 := abs_le.mp hlipz
    have h3 : 0 ≤ sz * (L * d - (hz ⬝ᵥ (collarMultiplier g t ν *ᵥ hz)
        - gz ⬝ᵥ (collarMultiplier g t ν *ᵥ gz))) :=
      mul_nonneg hsz (by linarith [h2.2])
    have h4 : 0 ≤ (d - sz) * (L * d) := mul_nonneg (by linarith) hLd
    nlinarith [h1, h3, h4]
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  linarith [hterm 0, hterm 1, hterm 2, hterm 3, hcurv 0, hcurv 1, hcurv 2, hcurv 3,
    hpricey, hpricez]

/-- A member of the CLOSED ESCAPE FAMILY: a closed anchored package whose two
live weights vanish.  By the census, its four positive atoms are a rigid
`(4,3)` tie, so every member carries the chart data of this module. -/
def IsEscapeMember (P : ClosedAnchoredPackageSixThree) : Prop :=
  P.weight P.liveFirst = 0 ∧ P.weight P.liveSecond = 0

/-- The corner boundary witness inhabits the escape family. -/
theorem cornerFloorPackage_isEscapeMember : IsEscapeMember cornerFloorPackage :=
  cornerFloorPackage_liveWeight_eq_zero

/-- **THE COLLAR TARGET**, with its two constants named: within `d ≤ d0` of any
member of the closed escape family, live mass `c0 d²` refuses every tie.

The pieces this module lands toward it: the parametric master identity, the
parametric PSD certificate, the trace pairing, and the reading floor
`Gtz.collar_reading_floor`.  THE NAMED GAP, measured at 256 bits: (i) the
member price `p0` of the reading floor has NO uniform floor over the family —
the legal live fiber reaches the cap surface `{vᵀWv = 3}` where the price
vanishes — so the LINEAR forcing of this module's certificate cannot serve
every member, and at cap members the curvature quadratics must carry the
load (directed probes keep `F/livemass ≥ 1.06` there, so the statement
itself is not refuted); (ii) as a base weight `t → 0` the entry bounds and
the multiplier floor `λ_min(W) ≈ 4.5 t` degenerate, so a uniform `d0` needs
a weight floor `t_min`; (iii) the weight-closeness clause is LOAD-BEARING:
without it, cap members see designs with live mass `0.4998` at atom distance
`1e-3` and `F = +2.3e-6`.  The corner member itself satisfies the collar
clause with `d0 = 1/90` and `c0 = 11500`:
`Gtz.escapeCollar_at_cornerFloorPackage`. -/
def EscapeCollarSixThree (d0 c0 : ℝ) : Prop :=
  ∀ P : ClosedAnchoredPackageSixThree, IsEscapeMember P →
    ∀ D : WeightedDesign 6 3, ∀ d : ℝ, 0 < d → d ≤ d0 →
      (∀ c i, |D.atom c i - P.atom c i| ≤ d) →
      (∀ c, |D.weight c - P.weight c| ≤ d) →
      c0 * d ^ 2 ≤ D.weight P.liveFirst + D.weight P.liveSecond →
      ¬ IsTie D

/-- **THE COLLAR CLAUSE HOLDS AT THE CORNER MEMBER**, with the fence constants
`d0 = 1/90` and `c0 = 11500`.  This is the fence's neighborhood theorem read
in the collar vocabulary; the parametric identity of this module is the engine
that must extend it to the other members. -/
theorem escapeCollar_at_cornerFloorPackage
    (D : WeightedDesign 6 3) (d : ℝ) (hd0 : 0 < d) (hd90 : d ≤ 1 / 90)
    (hclose : ∀ c i, |D.atom c i - cornerFloorPackage.atom c i| ≤ d)
    (hwclose : ∀ c, |D.weight c - cornerFloorPackage.weight c| ≤ d)
    (hlive : 11500 * d ^ 2 ≤ D.weight cornerFloorPackage.liveFirst
      + D.weight cornerFloorPackage.liveSecond) :
    ¬ IsTie D :=
  not_isTie_near_cornerFloor_of_liveMass D hd0 hd90 hclose hwclose hlive

end Gtz
