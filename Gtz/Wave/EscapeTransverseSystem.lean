/-
Copyright (c) 2026 Grigory Evko. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
# The transversality system of the escape family is a base object

## The system

`Gtz/Wave/ThirdOrderSelector.lean` closes the sliver at the fence member along
analytic arcs.  The engine is a 12 x 12 linear system on the support drift:
four reading rows, two Parseval transversality rows, and the six tangent
directions of the family.  At the fence the system is nonsingular, with exact
determinant `-22957088 sqrt(15) / 2025`.  This module mechanizes the SYSTEM
parametrically, at every `(4,3)` tie base at once:

* `Gtz.collarReadingRow` — the reading row of the triple that drops `e`, the
  linear part of `Gtz.collarNull_reading_drift_expansion`
  (`Gtz.collarReading_eq_row_add_sq` is the exact split)
* `Gtz.SupportTraceless` and `Gtz.collarParsevalRow` — the Parseval
  transversality rows, one for each symmetric form that reads zero on the
  four support atoms
* `Gtz.CollarTangent` — the tie-compatible tangent space, in the inverse-free
  form: the reading rows vanish, and the weighted symmetric drift lies in the
  span of the four support forms with coefficient sum zero.

## The three exact laws of the system

* `Gtz.collarNull_weighted_sum` — the `t`-weighted null vectors sum to ZERO.
  This is the identity that collapses the double sum of the master rows.
* `Gtz.collar_linearized_master` — THE ROW DEPENDENCY IS THE LINEARIZED
  MASTER IDENTITY: `sum_e t_e Lam_e(w) = ds_y p_y + ds_z p_z - 3 sum ds`
  at every Parseval-linearized weight response.  This is the exact reason
  the seven-row constraint block has rank six at every member.
* `Gtz.collarParsevalRow_eq_zero_of_tangent` — the Parseval rows annihilate
  the tangent space.  With `Gtz.collarReadingRow_rotation_eq_zero`,
  `Gtz.collarParsevalRow_rotation_eq_zero` and `Gtz.collarTangent_rotation`
  (the three gauge rotations lie in the tangent space and in every kernel),
  the system can only fail on the two-dimensional transverse complement.

## Fiber independence — the base-only law

The live atoms enter the fence construction only through the weight-response
block.  The clauses `ds_y = ds_z = 0` say: the support form drift lies in the
SPAN of the four support forms.  The span is a base object.  So wherever the
six atom forms are a basis, the whole system is a function of the `(4,3)` TIE
BASE alone — the fiber `(y, z)`, the blind label, and the cap surface never
touch it.  `Gtz.CollarTangent` is stated in the base-only form, and
`Gtz.CollarTransverseRigid` and `Gtz.EscapeFamilyTransverseRigid` quantify
over the base chart alone.

## The record

[EXACT 2026-08-27, `scratchpad/cornerperturb/famsystem.py`, sympy DomainMatrix
over each member's algebraic number field, every claim an assert.
(1) FENCE CONSISTENCY: the collar rows are `kappa_e^2` rescalings of the fence
rows in reversed order, an even permutation, and the parametric determinant at
the fence equals `(243/625)(-22957088 sqrt(15)/2025) = -68871264 sqrt(15)/15625`.
(2) FIBER INDEPENDENCE, exactly: at the fence base the fence fiber and two
xy-plane fibers give the SAME tangent space (same reduced row echelon form)
and the SAME determinant; the base-only builder with no live atoms reproduces
both.  (3) THE ROW DEPENDENCY, exactly, in the six-atom form with prices
`p_y = 1257/625`, `p_z = 1068/625`, and in the base-only form
`t . Lam = tr(W . formrows) - 3 sum ds`.  (4) THE EXACT SLICE
`t = (tau, sig, sig, sig)`: the basis-invariant square of the determinant is
the rational function

  `Delta(tau) = 6^10 (1-tau)^2 (8 tau^3 - 15 tau^2 - 39 tau - 8)^2
      (9 tau^4 + 16 tau^3 + 6 tau^2 - 6 tau + 2) / ((tau+2)^8 (5-2 tau)^2)` ,

interpolated through 26 exact points and re-verified on all of them.  Its only
zero in `(0, 1]` is the boundary `tau = 1`, where three base weights vanish
together.  The cubic and the quartic have no roots in `(0, 1)`.]

[MEASURED 2026-08-27, `scratchpad/cornerperturb/famsweep.jl`, BigFloat 256
bits.  Over 60 random bases of the full three-dimensional moduli the canonical
`|D|` stays inside `[932, 1412]` — no vanishing, row-normalized margin at
least `2.4e-2`, decisive `|det(Pi | K_perp)|` at least `9.9e-2`.  Fiber
independence at 3 random bases times 5 legal fibers: tangent-space distance
below `1.4e-74`.  Gauge invariance under a random rotation: `5e-70`.  The
degeneracy is ONLY at the weight-collapse boundary, with measured exponents:
one base weight to zero — NO degeneration, `|D| -> 1136`; two weights to zero
— `|D| ~ eps^(1/2)`; three weights to zero — `|D| ~ 26937 eps`, which matches
the exact slice coefficient `sqrt(80621568) * (1 - tau)` to four digits.  The
cap surface, where the live price vanishes and the collar certificate
degenerates, lives in the fiber: BY FIBER INDEPENDENCE IT CANNOT PINCH THE
SYSTEM.  The two pinch loci do NOT coincide: the system degenerates only at
base-weight collapse, the price only on the fiber cap.]

## The verdict, and what remains

`Gtz.EscapeFamilyTransverseRigid` names the family-wide nonsingularity: at
every `(4,3)` tie chart the three row families have zero joint kernel on the
transverse complement.  The record above supports it on the whole open moduli
and refutes every interior vanishing; it is CONJECTURE-shaped, exact on the
symmetric slice and at the fence.  Under it, the third-order induction of the
fence record runs at every member, and the sliver empties along analytic arcs
family-wide.  What remains between that and `Gtz.EscapeSliverEmpty` is
exactly the arc-versus-sequence gap: `Gtz.not_isTie_curve_into_escapeMember`
shows the CURVE half is already a consequence of collar plus sliver, and the
landed quadratic caps of `Gtz/Wave/ThirdOrderSelector.lean` cover sequences
at quadratic strength ABOVE the threshold.  The sliver Prop below the
threshold for non-arc sequences is the honest residual.
-/
import Gtz.Wave.ThirdOrderSelector

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

open Matrix Finset

/-! ## Part 0 — private pairing helpers -/

/-- The trace of `F * a bᵀ` reads the form `F` between `b` and `a`. -/
private theorem trace_mul_vecMulVec_pair (F : Matrix (Fin 3) (Fin 3) ℝ)
    (a b : Fin 3 → ℝ) :
    Matrix.trace (F * Matrix.vecMulVec a b) = b ⬝ᵥ (F *ᵥ a) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- A symmetric form gives a symmetric pairing. -/
private theorem dot_symm_pair {q : Matrix (Fin 3) (Fin 3) ℝ} (hq : qᵀ = q)
    (x y : Fin 3 → ℝ) : x ⬝ᵥ (q *ᵥ y) = y ⬝ᵥ (q *ᵥ x) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hq, dotProduct_comm]

/-- A weighted vector sum against a probe, over any index set. -/
private theorem sum_smul_dot_set (s : Finset (Fin 4)) (a : Fin 4 → ℝ)
    (g : Fin 4 → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    (∑ c ∈ s, a c • g c) ⬝ᵥ x = ∑ c ∈ s, a c * (g c ⬝ᵥ x) := by
  rw [dotProduct_comm, dotProduct_sum]
  exact Finset.sum_congr rfl fun c _ => by
    rw [dotProduct_smul, smul_eq_mul, dotProduct_comm]

/-- A probe against a weighted vector sum. -/
private theorem dot_sum_smul (x : Fin 3 → ℝ) (a : Fin 4 → ℝ)
    (v : Fin 4 → (Fin 3 → ℝ)) :
    x ⬝ᵥ (∑ e, a e • v e) = ∑ e, a e * (x ⬝ᵥ v e) := by
  rw [dotProduct_sum]
  exact Finset.sum_congr rfl fun e _ => by rw [dotProduct_smul, smul_eq_mul]

/-- Right matrix action inside a rank-one form. -/
private theorem vecMulVec_probe_right (x y : Fin 3 → ℝ)
    (A : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix.vecMulVec x (A *ᵥ y) = Matrix.vecMulVec x y * Aᵀ := by
  ext i j
  simp only [Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- Left matrix action inside a rank-one form. -/
private theorem vecMulVec_probe_left (x y : Fin 3 → ℝ)
    (A : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix.vecMulVec (A *ᵥ x) y = A * Matrix.vecMulVec x y := by
  ext i j
  simp only [Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

/-! ## Part 1 — the weighted null sum -/

/-- **THE WEIGHTED NULL VECTORS SUM TO ZERO**: `∑ e, t e • n e = 0`.  The
dependency turns the spine into the `t ν`-weighted atom sum, and the null
definition then telescopes.  This identity collapses the double sum of the
reading rows in the linearized master identity. -/
theorem collarNull_weighted_sum {g : Fin 4 → (Fin 3 → ℝ)} {t ν : Fin 4 → ℝ}
    (hsum : ∑ c, t c = 1) (hdep : ∑ c, ((1 - t c) * ν c) • g c = 0) :
    ∑ e, t e • collarNull g ν e = 0 := by
  have hTν : ∑ d, (t d * ν d) • g d = collarSpine g ν := by
    have hsplit : ∀ d : Fin 4, ((1 - t d) * ν d) • g d
        = ν d • g d - (t d * ν d) • g d := fun d => by
      rw [← sub_smul]; ring_nf
    have h0 := hdep
    rw [Finset.sum_congr rfl fun d _ => hsplit d, Finset.sum_sub_distrib,
      sub_eq_zero] at h0
    rw [collarSpine, ← h0]
  calc ∑ e, t e • collarNull g ν e
      = (∑ e, t e • collarSpine g ν) - ∑ e, (t e * ν e) • g e := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun e _ => by
          rw [collarNull, smul_sub, smul_smul]
    _ = collarSpine g ν - collarSpine g ν := by
        rw [← Finset.sum_smul, hsum, one_smul, hTν]
    _ = 0 := sub_self _

/-! ## Part 2 — the reading rows -/

/-- **THE READING ROW** of the support triple that drops `e`: the linear part
of the member-null reading in the drift `w`.  At the fence these four rows are
`kappa_e^2` rescalings of the `mu*` constraint rows. -/
noncomputable def collarReadingRow (g : Fin 4 → (Fin 3 → ℝ)) (ν : Fin 4 → ℝ)
    (e : Fin 4) (w : Fin 4 → (Fin 3 → ℝ)) : ℝ :=
  ∑ d ∈ Finset.univ.erase e, 2 * ν d * (w d ⬝ᵥ collarNull g ν e)

/-- **THE EXACT SPLIT OF THE MEMBER-NULL READING**: reading row plus a sum of
squares, with no remainder.  This is `Gtz.collarNull_reading_drift_expansion`
read through the row.  On the tangent space the reading is a pure sum of
squares. -/
theorem collarReading_eq_row_add_sq {g : Fin 4 → (Fin 3 → ℝ)} {t ν : Fin 4 → ℝ}
    (hgram : ∀ c d, c ≠ d → (g c ⬝ᵥ g d) * (ν c * ν d) = -1)
    (hlev : ∀ c, (g c ⬝ᵥ g c) * (t c * ν c ^ 2) = ν c ^ 2 - t c)
    (htie : ∀ c, ν c ^ 2 * (1 - t c) = 3 * t c) (hν : ∀ c, ν c ≠ 0)
    (e : Fin 4) (h : Fin 4 → (Fin 3 → ℝ)) :
    collarNull g ν e ⬝ᵥ
        (((∑ d ∈ Finset.univ.erase e, atomMatrix (h d)) - 1) *ᵥ collarNull g ν e)
      = collarReadingRow g ν e (fun d => h d - g d)
        + ∑ d ∈ Finset.univ.erase e, ((h d - g d) ⬝ᵥ collarNull g ν e) ^ 2 := by
  rw [collarNull_reading_drift_expansion hgram hlev htie hν e h, collarReadingRow,
    ← Finset.sum_add_distrib]

/-- **THE READING ROWS KILL THE GAUGE ROTATIONS.**  An antisymmetric generator
moves every support atom, and each reading row reads it at zero, because the
kept atoms rebuild the null vector and `n ⬝ᵥ (A n) = 0`. -/
theorem collarReadingRow_rotation_eq_zero {g : Fin 4 → (Fin 3 → ℝ)}
    {ν : Fin 4 → ℝ} {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : Aᵀ = -A) (e : Fin 4) :
    collarReadingRow g ν e (fun c => A *ᵥ g c) = 0 := by
  have hspan : ∑ d ∈ Finset.univ.erase e, ν d • g d = collarNull g ν e := by
    have h := Finset.sum_erase_add Finset.univ (fun d => ν d • g d)
      (Finset.mem_univ e)
    rw [collarNull, collarSpine]
    exact eq_sub_of_add_eq h
  have hAdot : ∀ x : Fin 3 → ℝ, (A *ᵥ x) ⬝ᵥ collarNull g ν e
      = -(x ⬝ᵥ (A *ᵥ collarNull g ν e)) := by
    intro x
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA,
      Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]
  have hzero : collarNull g ν e ⬝ᵥ (A *ᵥ collarNull g ν e) = 0 := by
    have h := hAdot (collarNull g ν e)
    rw [dotProduct_comm] at h
    linarith [h]
  have hterm : ∀ d ∈ Finset.univ.erase e,
      2 * ν d * ((A *ᵥ g d) ⬝ᵥ collarNull g ν e)
        = -2 * (ν d * (g d ⬝ᵥ (A *ᵥ collarNull g ν e))) := fun d _ => by
    rw [hAdot]; ring
  rw [collarReadingRow, Finset.sum_congr rfl hterm, ← Finset.mul_sum,
    ← sum_smul_dot_set, hspan, hzero, mul_zero]

/-! ## Part 3 — the Parseval transversality rows -/

/-- A symmetric form that reads ZERO on the four support atoms.  The space of
these forms has dimension two at every base, and each one gives a Parseval
transversality row. -/
def SupportTraceless (g : Fin 4 → (Fin 3 → ℝ))
    (q : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  qᵀ = q ∧ ∀ c, g c ⬝ᵥ (q *ᵥ g c) = 0

/-- **THE PARSEVAL TRANSVERSALITY ROW** of a support-traceless form `q`: the
`q`-component of the Parseval drift that the weight response cannot absorb. -/
noncomputable def collarParsevalRow (g : Fin 4 → (Fin 3 → ℝ)) (t : Fin 4 → ℝ)
    (q : Matrix (Fin 3) (Fin 3) ℝ) (w : Fin 4 → (Fin 3 → ℝ)) : ℝ :=
  ∑ c, 2 * t c * (g c ⬝ᵥ (q *ᵥ w c))

/-- **THE PARSEVAL ROWS KILL THE GAUGE ROTATIONS.**  Parseval turns the row
into the trace of `q * A`, and a symmetric form against an antisymmetric
generator has trace zero. -/
theorem collarParsevalRow_rotation_eq_zero {g : Fin 4 → (Fin 3 → ℝ)}
    {t : Fin 4 → ℝ} (hpar0 : ∑ c, t c • atomMatrix (g c) = 1)
    {q A : Matrix (Fin 3) (Fin 3) ℝ} (hq : SupportTraceless g q)
    (hA : Aᵀ = -A) :
    collarParsevalRow g t q (fun c => A *ᵥ g c) = 0 := by
  have hterm : ∀ c : Fin 4, 2 * t c * (g c ⬝ᵥ (q *ᵥ (A *ᵥ g c)))
      = 2 * Matrix.trace (q * A * (t c • atomMatrix (g c))) := by
    intro c
    rw [Matrix.mul_smul, Matrix.trace_smul, atomMatrix, trace_mul_vecMulVec_pair,
      smul_eq_mul, Matrix.mulVec_mulVec]
    ring
  rw [collarParsevalRow, Finset.sum_congr rfl fun c _ => hterm c, ← Finset.mul_sum,
    ← Matrix.trace_sum, ← Matrix.mul_sum, hpar0, Matrix.mul_one]
  have htr : Matrix.trace (q * A) = 0 := by
    have h1 : Matrix.trace (q * A) = Matrix.trace ((q * A)ᵀ) :=
      (Matrix.trace_transpose _).symm
    rw [Matrix.transpose_mul, hq.1, hA, Matrix.neg_mul, Matrix.trace_neg,
      Matrix.trace_mul_comm] at h1
    have h2 : Matrix.trace (q * A) = Matrix.trace (A * q) :=
      Matrix.trace_mul_comm q A
    linarith [h1, h2]
  rw [htr, mul_zero]

/-- **THE PARSEVAL ROWS ANNIHILATE EVERY WEIGHT-RESPONDED DRIFT.**  When the
weighted symmetric drift lies in the span of the four support forms, the trace
against a support-traceless `q` reads zero on the span and the row survives as
the whole pairing — so the row is zero.  This is the exact mechanism of the
fiber independence: the live atoms never enter. -/
theorem collarParsevalRow_eq_zero_of_response {g : Fin 4 → (Fin 3 → ℝ)}
    {t : Fin 4 → ℝ} {q : Matrix (Fin 3) (Fin 3) ℝ} (hq : SupportTraceless g q)
    {w : Fin 4 → (Fin 3 → ℝ)} {ds : Fin 4 → ℝ}
    (hlin : (∑ c, ds c • atomMatrix (g c))
      + ∑ c, t c • (Matrix.vecMulVec (g c) (w c) + Matrix.vecMulVec (w c) (g c))
      = 0) :
    collarParsevalRow g t q w = 0 := by
  have hexp : Matrix.trace (q * ((∑ c, ds c • atomMatrix (g c))
      + ∑ c, t c • (Matrix.vecMulVec (g c) (w c)
        + Matrix.vecMulVec (w c) (g c))))
      = collarParsevalRow g t q w := by
    rw [Matrix.mul_add, Matrix.trace_add, Matrix.mul_sum, Matrix.trace_sum,
      Matrix.mul_sum, Matrix.trace_sum]
    have h1 : ∀ c : Fin 4,
        Matrix.trace (q * (ds c • atomMatrix (g c))) = 0 := fun c => by
      rw [Matrix.mul_smul, Matrix.trace_smul, atomMatrix,
        trace_mul_vecMulVec_pair, hq.2 c, smul_zero]
    have h2 : ∀ c : Fin 4, Matrix.trace (q * (t c •
        (Matrix.vecMulVec (g c) (w c) + Matrix.vecMulVec (w c) (g c))))
        = 2 * t c * (g c ⬝ᵥ (q *ᵥ w c)) := fun c => by
      rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_add, Matrix.trace_add,
        trace_mul_vecMulVec_pair, trace_mul_vecMulVec_pair, smul_eq_mul,
        dot_symm_pair hq.1 (w c) (g c)]
      ring
    rw [Finset.sum_congr rfl fun c _ => h1 c, Finset.sum_congr rfl fun c _ => h2 c,
      Finset.sum_const_zero, zero_add, collarParsevalRow]
  rw [← hexp, hlin, Matrix.mul_zero, Matrix.trace_zero]

/-! ## Part 4 — the linearized master identity -/

/-- **THE ROW DEPENDENCY IS THE LINEARIZED MASTER IDENTITY.**  At every
Parseval-linearized response `(w, ds, ds_y, ds_z)` of a chart member with live
atoms `y, z`,

  `∑ e, t e * Lam_e(w) = ds_y p_y + ds_z p_z - 3 (∑ ds + ds_y + ds_z)` ,

with the member prices `p = 3 - v ⬝ᵥ W v`.  The proof: the weighted null sum
collapses the double sum, the multiplier sends each support atom to its own
null direction, and the trace pairing against `W` reads the response through
the support readings at `3`.  This is the exact reason the seven-row
constraint block of the transversality system has rank at most six at EVERY
member of the escape family. -/
theorem collar_linearized_master {g : Fin 4 → (Fin 3 → ℝ)} {t ν : Fin 4 → ℝ}
    (hsum : ∑ c, t c = 1)
    (hgram : ∀ c d, c ≠ d → (g c ⬝ᵥ g d) * (ν c * ν d) = -1)
    (hlev : ∀ c, (g c ⬝ᵥ g c) * (t c * ν c ^ 2) = ν c ^ 2 - t c)
    (htie : ∀ c, ν c ^ 2 * (1 - t c) = 3 * t c) (hν : ∀ c, ν c ≠ 0)
    (hdep : ∑ c, ((1 - t c) * ν c) • g c = 0)
    (y z : Fin 3 → ℝ) (w : Fin 4 → (Fin 3 → ℝ)) (ds : Fin 4 → ℝ)
    (dsy dsz : ℝ)
    (hlin : (∑ c, ds c • atomMatrix (g c)) + dsy • atomMatrix y
      + dsz • atomMatrix z
      + ∑ c, t c • (Matrix.vecMulVec (g c) (w c) + Matrix.vecMulVec (w c) (g c))
      = 0) :
    ∑ e, t e * collarReadingRow g ν e w
      = dsy * (3 - y ⬝ᵥ (collarMultiplier g t ν *ᵥ y))
        + dsz * (3 - z ⬝ᵥ (collarMultiplier g t ν *ᵥ z))
        - 3 * ((∑ c, ds c) + dsy + dsz) := by
  have hnull0 := collarNull_weighted_sum hsum hdep
  have hrow : ∀ e, collarReadingRow g ν e w
      = (∑ d, 2 * ν d * (w d ⬝ᵥ collarNull g ν e))
        - 2 * ν e * (w e ⬝ᵥ collarNull g ν e) := fun e => by
    rw [collarReadingRow, eq_sub_iff_add_eq]
    exact Finset.sum_erase_add Finset.univ _ (Finset.mem_univ e)
  have hfull : ∑ e, t e * (∑ d, 2 * ν d * (w d ⬝ᵥ collarNull g ν e)) = 0 := by
    have h1 : ∀ e : Fin 4, t e * (∑ d, 2 * ν d * (w d ⬝ᵥ collarNull g ν e))
        = ∑ d, 2 * ν d * (t e * (w d ⬝ᵥ collarNull g ν e)) := fun e => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ => by ring
    rw [Finset.sum_congr rfl fun e _ => h1 e, Finset.sum_comm]
    refine Finset.sum_eq_zero fun d _ => ?_
    have h2 : ∑ e, 2 * ν d * (t e * (w d ⬝ᵥ collarNull g ν e))
        = 2 * ν d * (w d ⬝ᵥ (∑ e, t e • collarNull g ν e)) := by
      rw [dot_sum_smul, Finset.mul_sum]
    rw [h2, hnull0, dotProduct_zero, mul_zero]
  have hsplit : ∑ e, t e * collarReadingRow g ν e w
      = (∑ e, t e * (∑ d, 2 * ν d * (w d ⬝ᵥ collarNull g ν e)))
        - ∑ e, t e * (2 * ν e * (w e ⬝ᵥ collarNull g ν e)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun e _ => by rw [hrow e]; ring
  have hdiag : ∑ e, t e * (2 * ν e * (w e ⬝ᵥ collarNull g ν e))
      = -(∑ e, 2 * t e * (w e ⬝ᵥ (collarMultiplier g t ν *ᵥ g e))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [collarMultiplier_mulVec_atom hgram hlev htie hν hdep e, dotProduct_smul,
      smul_eq_mul]
    ring
  have hWt := collarMultiplier_transpose g t ν
  have htr_e : ∀ e : Fin 4,
      2 * t e * (w e ⬝ᵥ (collarMultiplier g t ν *ᵥ g e))
        = Matrix.trace (collarMultiplier g t ν * (t e •
            (Matrix.vecMulVec (g e) (w e) + Matrix.vecMulVec (w e) (g e)))) := by
    intro e
    rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_add, Matrix.trace_add,
      trace_mul_vecMulVec_pair, trace_mul_vecMulVec_pair, smul_eq_mul,
      dot_symm_pair hWt (g e) (w e)]
    ring
  have hsumtr : ∑ e, 2 * t e * (w e ⬝ᵥ (collarMultiplier g t ν *ᵥ g e))
      = Matrix.trace (collarMultiplier g t ν
          * ∑ e, t e • (Matrix.vecMulVec (g e) (w e)
            + Matrix.vecMulVec (w e) (g e))) := by
    rw [Matrix.mul_sum, Matrix.trace_sum]
    exact Finset.sum_congr rfl fun e _ => htr_e e
  have hrest : (∑ e, t e • (Matrix.vecMulVec (g e) (w e)
        + Matrix.vecMulVec (w e) (g e)))
      = -((∑ c, ds c • atomMatrix (g c)) + dsy • atomMatrix y
        + dsz • atomMatrix z) :=
    eq_neg_of_add_eq_zero_right hlin
  have htrneg : Matrix.trace (collarMultiplier g t ν
        * -((∑ c, ds c • atomMatrix (g c)) + dsy • atomMatrix y
          + dsz • atomMatrix z))
      = -((∑ c, ds c * 3) + dsy * (y ⬝ᵥ (collarMultiplier g t ν *ᵥ y))
        + dsz * (z ⬝ᵥ (collarMultiplier g t ν *ᵥ z))) := by
    have hsupp : ∀ c : Fin 4,
        Matrix.trace (collarMultiplier g t ν * (ds c • atomMatrix (g c)))
          = ds c * 3 := fun c => by
      rw [Matrix.mul_smul, Matrix.trace_smul, atomMatrix,
        trace_mul_vecMulVec_pair,
        collarMultiplier_atom_reading hgram hlev htie hν hdep c, smul_eq_mul]
    have hy' : Matrix.trace (collarMultiplier g t ν * (dsy • atomMatrix y))
        = dsy * (y ⬝ᵥ (collarMultiplier g t ν *ᵥ y)) := by
      rw [Matrix.mul_smul, Matrix.trace_smul, atomMatrix,
        trace_mul_vecMulVec_pair, smul_eq_mul]
    have hz' : Matrix.trace (collarMultiplier g t ν * (dsz • atomMatrix z))
        = dsz * (z ⬝ᵥ (collarMultiplier g t ν *ᵥ z)) := by
      rw [Matrix.mul_smul, Matrix.trace_smul, atomMatrix,
        trace_mul_vecMulVec_pair, smul_eq_mul]
    rw [Matrix.mul_neg, Matrix.trace_neg, Matrix.mul_add, Matrix.mul_add,
      Matrix.trace_add, Matrix.trace_add, Matrix.mul_sum, Matrix.trace_sum,
      Finset.sum_congr rfl fun c _ => hsupp c, hy', hz']
  rw [hsplit, hfull, zero_sub, hdiag, neg_neg, hsumtr, hrest, htrneg,
    show (∑ c, ds c * 3) = (∑ c, ds c) * 3 from (Finset.sum_mul ..).symm]
  ring

/-! ## Part 5 — the tangent space and the rigidity Props -/

/-- **THE TIE-COMPATIBLE TANGENT SPACE**, in the inverse-free base-only form:
the four reading rows vanish, and the weighted symmetric drift is absorbed by
a support-form response with coefficient sum zero.  The live atoms do NOT
appear: on the escape family the live weights vanish, so the live clauses
`ds_y = ds_z = 0` say exactly that the response stays in the support span.
Wherever the six atom forms are a basis this equals the fence construction
through the six-form inverse — asserted exactly in the record. -/
def CollarTangent (g : Fin 4 → (Fin 3 → ℝ)) (t ν : Fin 4 → ℝ)
    (w : Fin 4 → (Fin 3 → ℝ)) : Prop :=
  (∀ e, collarReadingRow g ν e w = 0) ∧
  ∃ ds : Fin 4 → ℝ, (∑ c, ds c) = 0 ∧
    (∑ c, ds c • atomMatrix (g c))
      + ∑ c, t c • (Matrix.vecMulVec (g c) (w c) + Matrix.vecMulVec (w c) (g c))
      = 0

/-- **THE PARSEVAL ROWS ANNIHILATE THE TANGENT SPACE.**  Together with the
reading rows, which vanish on it by definition, the transversality system can
only act on the transverse complement of the tangent space.  This is the
consistency law of the 12 x 12 system. -/
theorem collarParsevalRow_eq_zero_of_tangent {g : Fin 4 → (Fin 3 → ℝ)}
    {t ν : Fin 4 → ℝ} {w : Fin 4 → (Fin 3 → ℝ)}
    (htan : CollarTangent g t ν w) {q : Matrix (Fin 3) (Fin 3) ℝ}
    (hq : SupportTraceless g q) :
    collarParsevalRow g t q w = 0 := by
  obtain ⟨-, ds, -, hlin⟩ := htan
  exact collarParsevalRow_eq_zero_of_response hq hlin

/-- **THE GAUGE ROTATIONS LIE IN THE TANGENT SPACE.**  An antisymmetric
generator needs NO weight response: Parseval commutes it away.  With the two
kill theorems above, the three rotations sit inside every kernel of the
system, and the decision happens on the transverse complement alone. -/
theorem collarTangent_rotation {g : Fin 4 → (Fin 3 → ℝ)} {t ν : Fin 4 → ℝ}
    (hpar0 : ∑ c, t c • atomMatrix (g c) = 1)
    {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : Aᵀ = -A) :
    CollarTangent g t ν (fun c => A *ᵥ g c) := by
  refine ⟨fun e => collarReadingRow_rotation_eq_zero hA e, 0, by simp, ?_⟩
  have hzero1 : (∑ c, (0 : Fin 4 → ℝ) c • atomMatrix (g c)) = 0 := by simp
  rw [hzero1, zero_add]
  have hterm : ∀ c : Fin 4, t c • (Matrix.vecMulVec (g c) (A *ᵥ g c)
      + Matrix.vecMulVec (A *ᵥ g c) (g c))
      = t c • (atomMatrix (g c) * Aᵀ + A * atomMatrix (g c)) := fun c => by
    rw [vecMulVec_probe_right, vecMulVec_probe_left, atomMatrix]
  rw [Finset.sum_congr rfl fun c _ => hterm c]
  have hsplit : ∑ c, t c • (atomMatrix (g c) * Aᵀ + A * atomMatrix (g c))
      = (∑ c, t c • atomMatrix (g c)) * Aᵀ
        + A * (∑ c, t c • atomMatrix (g c)) := by
    rw [Finset.sum_mul, Matrix.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ => by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_add]
  rw [hsplit, hpar0, Matrix.one_mul, Matrix.mul_one, hA]
  exact neg_add_cancel A

/-- **THE TRANSVERSE RIGIDITY OF ONE CHART**: a support drift that every
reading row kills, that every Parseval transversality row kills, and that is
orthogonal to the whole tangent space, is ZERO.  This is the invariant form of
the nonsingular 12 x 12 system of the fence record. -/
def CollarTransverseRigid (g : Fin 4 → (Fin 3 → ℝ)) (t ν : Fin 4 → ℝ) : Prop :=
  ∀ w : Fin 4 → (Fin 3 → ℝ),
    (∀ e, collarReadingRow g ν e w = 0) →
    (∀ q, SupportTraceless g q → collarParsevalRow g t q w = 0) →
    (∀ v, CollarTangent g t ν v → (∑ c, v c ⬝ᵥ w c) = 0) →
    w = 0

/-- **THE FAMILY-WIDE NONSINGULARITY**, the finite obstruction that the fence
record names: transverse rigidity at EVERY `(4,3)` tie chart.  The fiber does
not appear — the system is a base object.  A CONJECTURE-shaped Prop.  The
record: exact at the fence (`det = -68871264 sqrt(15)/15625` in the collar
scaling), exact and root-free on the open symmetric slice, no vanishing over
60 random bases at 256 bits, degeneration only at the weight-collapse
boundary, which the chart laws exclude. -/
def EscapeFamilyTransverseRigid : Prop :=
  ∀ (g : Fin 4 → (Fin 3 → ℝ)) (t ν : Fin 4 → ℝ),
    (∑ c, t c = 1) →
    (∀ c d, c ≠ d → (g c ⬝ᵥ g d) * (ν c * ν d) = -1) →
    (∀ c, (g c ⬝ᵥ g c) * (t c * ν c ^ 2) = ν c ^ 2 - t c) →
    (∀ c, ν c ^ 2 * (1 - t c) = 3 * t c) →
    (∀ c, ν c ≠ 0) →
    (∑ c, ((1 - t c) * ν c) • g c = 0) →
    CollarTransverseRigid g t ν

/-! ## Part 6 — the curve half of the sliver -/

/-- **NO TIE CURVE REACHES AN ESCAPE MEMBER, under collar plus sliver.**  A
curve of designs whose data tends to a member of the closed escape family
cannot consist of ties near the member: one point of the curve is close
enough, and the collar-sliver dichotomy refuses it.  Only continuity enters —
no analyticity.  This isolates the honest residual of the third-order lane:
the arc analysis of the fence record produces the SLIVER hypothesis on
analytic arcs, and the gap between `Gtz.EscapeSliverEmpty` and the arc
verdict is exactly the approaches that no curve carries. -/
theorem not_isTie_curve_into_escapeMember {d0 c0 : ℝ}
    (hcollar : EscapeCollarSixThree d0 c0) (hsliver : EscapeSliverEmpty d0 c0)
    (hd0 : 0 < d0)
    (P : ClosedAnchoredPackageSixThree) (hmem : IsEscapeMember P)
    (D : ℝ → WeightedDesign 6 3)
    (hatom : ∀ c i, Filter.Tendsto (fun u => (D u).atom c i)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (P.atom c i)))
    (hweight : ∀ c, Filter.Tendsto (fun u => (D u).weight c)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (P.weight c))) :
    ¬ (∀ᶠ u in nhdsWithin (0 : ℝ) (Set.Ioi 0), IsTie (D u)) := by
  intro htie
  have hball : ∀ L : ℝ, ∀ᶠ x in nhds L, |x - L| ≤ d0 := fun L => by
    filter_upwards [Metric.closedBall_mem_nhds L hd0] with x hx
    simpa [Real.dist_eq] using hx
  have hA : ∀ᶠ u in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ∀ c i, |(D u).atom c i - P.atom c i| ≤ d0 :=
    Filter.eventually_all.mpr fun c => Filter.eventually_all.mpr fun i =>
      (hatom c i).eventually (hball _)
  have hW : ∀ᶠ u in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ∀ c, |(D u).weight c - P.weight c| ≤ d0 :=
    Filter.eventually_all.mpr fun c => (hweight c).eventually (hball _)
  obtain ⟨u, hAc, hWc, htieu⟩ := (hA.and (hW.and htie)).exists
  exact not_isTie_near_escapeFamily hcollar hsliver P hmem (D u) hd0 le_rfl
    hAc hWc htieu

end Gtz
