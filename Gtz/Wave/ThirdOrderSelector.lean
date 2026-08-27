/-
Copyright (c) 2026 Grigory Evko. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
# The third-order selector at the corner fence, and the boundary-exclusion chain

## The reverse-definiteness lemma

`Gtz.posDef_of_null_reading_floor` turns a large null reading into a strict
dominator.  This module lands the contraposition, `Gtz.nullReading_le_of_not_posDef`:
a REFUSED perturbed gap has a null reading with a ceiling.  The ceiling is
`2 * rho / (delta - ebound)`, in the multiplied form `(delta - ebound) * reading <= 2 * rho`.
The constants are the constants of the forward lemma.  This is the new machinery
that the mu* record names: refusal gives a reading ceiling, quadratic in the drift.

## The tie-side reading caps, and the sharpened pinch

At a tie within `d <= 1/90` of the corner data, EACH rigid null reading is at
most `170100/11 * d^2` (`Gtz.isTie_cornerReading_caps`).  The same caps hold at
every closed anchored package (`Gtz.closedAnchoredPackage_cornerReading_caps`).
The caps compose with the landed reading floor `Gtz.cornerBoundary_reading_floor`
and give the sharpened quadratic pinch: the live mass of every tie and of every
closed anchored package near the corner data is BELOW `10912 * d^2`
(`Gtz.isTie_liveMass_lt_near_cornerFloor`,
`Gtz.closedAnchoredPackage_liveMass_sharp_near_cornerFloor`).  The landed
bookkeeping of `Gtz.Wave.CornerBoundaryPerturbation` gave `11500`.  The exact
constant of this chain is `21365625/1958`, which is below `10912`.  The chain:
the ceiling of each cap is `28350 * d^2 / (7/3 - 45*d)`, the denominator is at
least `11/6` on `d <= 1/90`, the alpha weights sum to twelve, and the floor
spends `900 * d^2`.

## The two exact collar bricks of the third-order lane

`Gtz.collarNull_reading_drift_expansion` is EXACT at every drift: the member-null
reading of the support triple that drops `e` equals
`sum_d [2 nu_d (w_d . n_e) + (w_d . n_e)^2]` with `w` the atom drift.  No
remainder.  The linear part is the third-order selector functional of the lane.

`Gtz.collar_support_exact_price` is EXACT and pointwise: when the four support
atoms sit ON a `(4,3)` tie member, Parseval forces
`s_y * price_y + s_z * price_z = 0`.  With positive prices and nonnegative live
weights, the live mass is zero (`Gtz.collar_support_exact_live_vanish`).  This
is the pointwise engine that kills every support-exact approach.

## The composition chain of the boundary exclusion

`Gtz.CornerSliverEmpty` and `Gtz.EscapeSliverEmpty` name the sliver residuals:
no tie in the collar carries live mass below the quadratic threshold.  The
composition theorems assemble the boundary exclusion from the named open pieces:

* `Gtz.not_isTie_near_cornerFloor_of_sliverEmpty` — sliver at the corner member
  plus the landed pinch give: NO tie near the corner data.
* `Gtz.not_isTie_near_escapeFamily` — the collar `Gtz.EscapeCollarSixThree`
  plus the family sliver give: NO tie near any escape member.
* `Gtz.closedPackage_liveZero_near_cornerFloor` — sliver plus the `(5,3)`
  one-zero closure `Gtz.FiveTwoTieTripleGapRegular` give: every closed anchored
  package near the corner data has a LIVE weight at zero.
* `Gtz.closedPackage_liveZero_near_escapeFamily` — the same conclusion in the
  collar of every escape member, from collar plus sliver plus the closure.

Each open piece is one named hypothesis.  The moment the sibling lanes land
them, the exclusion assembles by `exact`.  The regularity piece is landed:
`Gtz.fiveTwoTieTripleGapRegular_holds` in `Gtz.Ties.RankTwoTieStructure`
proves `Gtz.FiveTwoTieTripleGapRegular`, and the two package theorems lose
that hypothesis there
(`Gtz.closedPackage_liveZero_near_cornerFloor_of_sliver`,
`Gtz.closedPackage_liveZero_near_escapeFamily_of_collar_of_sliver`).  The
sliver and collar pieces stay open.

## Where the third-order verdict lives

[EXACT 2026-08-27, `scratchpad/cornerperturb/thirdorder.py`, sympy over
`Q(sqrt2, sqrt3, sqrt5)`, every claim an assert; the derivation record is
`scratchpad/cornerperturb/NOTES-thirdorder.txt`.  Along a tie curve into the
fence, the moved-member null readings expand exactly through
`Gtz.collarNull_reading_drift_expansion`.  The reading ceiling of this module
caps each reading at the SQUARE of the transverse drift.  The master identity
prices the live mass by the same readings.  At order `t^2` and at order `t^3`
the four linear functionals of the expansion are forced to ZERO on the drift:
the third-order coefficient of the live mass VANISHES on every tie curve, and
no escape-base direction is selected by a sign.  The kill is the linear system:
the four reading rows have rank 4, the Parseval transversality rows add rank 2,
and with the six tangent directions the 12 x 12 system is NONSINGULAR —
`det = -22957088 * sqrt(15) / 2025`.  So the tie-compatible transverse drift
vanishes at order `t^2`, and by induction at every order.  The support of a
formal tie curve stays ON the family, and the support-exact price law of this
module then forces the live mass to zero, against the strict positivity of a
design: NO formal tie curve into the fence exists.  The mu* form `N` on the
2-dimensional transverse kernel of the reading rows is INDEFINITE, signature
`(1,1)`: the Parseval rows are LOAD-BEARING, and a sign argument alone can not
close the sliver at fourth order.]
-/
import Gtz.Wave.CollarMultiplierLaw
import Gtz.Ties.FiveThreeAnchoredKill

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3200000

namespace Gtz

open Matrix Finset

/-! ## Part 1 — the reverse-definiteness lemma -/

/-- **THE REVERSE-DEFINITENESS LEMMA.**  A perturbed corank-one gap that is NOT
positive definite has a null reading with a ceiling: the reading times the
margin `delta - ebound` is at most `2 * rho`.  This is the exact contraposition
of `Gtz.posDef_of_null_reading_floor`, with the same constants.  On a drift of
size `d` the constants give `rho` quadratic and `ebound` linear in `d`, so the
ceiling is quadratic in `d`.  Every refusal of a tie becomes a reading cap. -/
theorem nullReading_le_of_not_posDef
    {G0 E : Matrix (Fin 3) (Fin 3) ℝ} {z : Fin 3 → ℝ} {mz delta ebound rho : ℝ}
    (hG0t : G0ᵀ = G0) (hEt : Eᵀ = E)
    (hnull : G0 *ᵥ z = 0)
    (hmz : z ⬝ᵥ z = mz) (hmzpos : 0 < mz)
    (hquad : ∀ w : Fin 3 → ℝ, z ⬝ᵥ w = 0 → delta * (w ⬝ᵥ w) ≤ w ⬝ᵥ (G0 *ᵥ w))
    (hEquad : ∀ w : Fin 3 → ℝ, -(ebound * (w ⬝ᵥ w)) ≤ w ⬝ᵥ (E *ᵥ w))
    (hEz : ∀ w : Fin 3 → ℝ, ((E *ᵥ z) ⬝ᵥ w) ^ 2 ≤ rho * (w ⬝ᵥ w))
    (hrho : 0 ≤ rho) (hde : ebound < delta)
    (hnpd : ¬ (G0 + E).PosDef) :
    (delta - ebound) * (z ⬝ᵥ ((G0 + E) *ᵥ z)) ≤ 2 * rho := by
  by_contra hcon
  push Not at hcon
  have hpos : 0 < delta - ebound := sub_pos.mpr hde
  have hXpos : 0 < z ⬝ᵥ ((G0 + E) *ᵥ z) := by
    by_contra hX
    push Not at hX
    linarith [mul_nonneg hpos.le (neg_nonneg.mpr hX), hcon, hrho]
  have hmargin : ebound * (z ⬝ᵥ ((G0 + E) *ᵥ z)) + 2 * rho
      < delta * (z ⬝ᵥ ((G0 + E) *ᵥ z)) := by linarith [hcon]
  exact hnpd (posDef_of_null_reading_floor hG0t hEt hnull hmz hmzpos hquad hEquad hEz
    hXpos hmargin)

/-! ## Part 2 — the drift bounds, rebuilt for the cap chain

The five helpers below are the drift bookkeeping of
`Gtz.Wave.CornerBoundaryPerturbation`, rebuilt here because that module keeps
them private.  Same statements, same proofs. -/

private theorem sum_fin6_triple {M : Type*} [AddCommMonoid M] (f : Fin 6 → M) (a b c : Fin 6)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∑ l ∈ ({a, b, c} : Finset (Fin 6)), f l = f a + f b + f c := by
  rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
    Finset.sum_singleton]
  exact (add_assoc (f a) (f b) (f c)).symm

private theorem abs_prod_sub_le {x1 x2 y1 y2 d : ℝ} (h1 : |x1 - y1| ≤ d) (h2 : |x2 - y2| ≤ d)
    (hy1 : y1 ^ 2 ≤ 4) (hy2 : y2 ^ 2 ≤ 4) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    |x1 * x2 - y1 * y2| ≤ 5 * d := by
  obtain ⟨h1l, h1r⟩ := abs_le.mp h1
  obtain ⟨h2l, h2r⟩ := abs_le.mp h2
  have hy1le : y1 ≤ 2 := by nlinarith
  have hy1ge : -2 ≤ y1 := by nlinarith
  have hy2le : y2 ≤ 2 := by nlinarith
  have hy2ge : -2 ≤ y2 := by nlinarith
  rw [abs_le]
  constructor
  · nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ d - (x1 - y1)) (by linarith : (0:ℝ) ≤ d - (x2 - y2)),
      mul_nonneg (by linarith : (0:ℝ) ≤ 2 - y1) (by linarith : (0:ℝ) ≤ d - (x2 - y2)),
      mul_nonneg (by linarith : (0:ℝ) ≤ 2 - y2) (by linarith : (0:ℝ) ≤ d - (x1 - y1)),
      mul_nonneg (by linarith : (0:ℝ) ≤ 2 + y1) (by linarith : (0:ℝ) ≤ d + (x2 - y2)),
      mul_nonneg (by linarith : (0:ℝ) ≤ 2 + y2) (by linarith : (0:ℝ) ≤ d + (x1 - y1)),
      mul_nonneg (by linarith : (0:ℝ) ≤ d + (x1 - y1)) (by linarith : (0:ℝ) ≤ d + (x2 - y2))]
  · nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ d - (x1 - y1)) (by linarith : (0:ℝ) ≤ d + (x2 - y2)),
      mul_nonneg (by linarith : (0:ℝ) ≤ 2 - y1) (by linarith : (0:ℝ) ≤ d + (x2 - y2)),
      mul_nonneg (by linarith : (0:ℝ) ≤ 2 + y2) (by linarith : (0:ℝ) ≤ d - (x1 - y1)),
      mul_nonneg (by linarith : (0:ℝ) ≤ 2 + y1) (by linarith : (0:ℝ) ≤ d - (x2 - y2)),
      mul_nonneg (by linarith : (0:ℝ) ≤ 2 - y2) (by linarith : (0:ℝ) ≤ d + (x1 - y1)),
      mul_nonneg (by linarith : (0:ℝ) ≤ d + (x1 - y1)) (by linarith : (0:ℝ) ≤ d - (x2 - y2))]

private theorem entry_drift_bound (h : Fin 6 → (Fin 3 → ℝ)) {d : ℝ}
    (hd0 : 0 < d) (hd1 : d ≤ 1)
    (hclose : ∀ c i, |h c i - cornerFloorAtom c i| ≤ d)
    (a b c : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (i j : Fin 3) :
    |((∑ l ∈ ({a, b, c} : Finset (Fin 6)), atomMatrix (h l))
        - cornerFloorSum {a, b, c}) i j| ≤ 15 * d := by
  have hexp : ((∑ l ∈ ({a, b, c} : Finset (Fin 6)), atomMatrix (h l))
        - cornerFloorSum {a, b, c}) i j
      = (h a i * h a j - cornerFloorAtom a i * cornerFloorAtom a j)
        + (h b i * h b j - cornerFloorAtom b i * cornerFloorAtom b j)
        + (h c i * h c j - cornerFloorAtom c i * cornerFloorAtom c j) := by
    rw [cornerFloorSum, sum_fin6_triple (fun l => atomMatrix (h l)) a b c hab hac hbc,
      sum_fin6_triple (fun l => atomMatrix (cornerFloorAtom l)) a b c hab hac hbc]
    simp [Matrix.sub_apply, Matrix.add_apply, atomMatrix, Matrix.vecMulVec_apply]
    ring
  rw [hexp]
  have ba := abs_prod_sub_le (hclose a i) (hclose a j) (cornerFloorAtom_sq_le_four a i)
    (cornerFloorAtom_sq_le_four a j) hd0.le hd1
  have bb := abs_prod_sub_le (hclose b i) (hclose b j) (cornerFloorAtom_sq_le_four b i)
    (cornerFloorAtom_sq_le_four b j) hd0.le hd1
  have bc := abs_prod_sub_le (hclose c i) (hclose c j) (cornerFloorAtom_sq_le_four c i)
    (cornerFloorAtom_sq_le_four c j) hd0.le hd1
  calc |(h a i * h a j - cornerFloorAtom a i * cornerFloorAtom a j)
        + (h b i * h b j - cornerFloorAtom b i * cornerFloorAtom b j)
        + (h c i * h c j - cornerFloorAtom c i * cornerFloorAtom c j)|
      ≤ |h a i * h a j - cornerFloorAtom a i * cornerFloorAtom a j|
        + |h b i * h b j - cornerFloorAtom b i * cornerFloorAtom b j|
        + |h c i * h c j - cornerFloorAtom c i * cornerFloorAtom c j| :=
        abs_add_three _ _ _
    _ ≤ 15 * d := by linarith

private theorem drift_quad_lower {E : Matrix (Fin 3) (Fin 3) ℝ} {b : ℝ}
    (hE : ∀ i j, |E i j| ≤ b) (w : Fin 3 → ℝ) :
    -(3 * b * (w ⬝ᵥ w)) ≤ w ⬝ᵥ (E *ᵥ w) := by
  obtain ⟨h00l, h00r⟩ := abs_le.mp (hE 0 0)
  obtain ⟨h01l, h01r⟩ := abs_le.mp (hE 0 1)
  obtain ⟨h02l, h02r⟩ := abs_le.mp (hE 0 2)
  obtain ⟨h10l, h10r⟩ := abs_le.mp (hE 1 0)
  obtain ⟨h11l, h11r⟩ := abs_le.mp (hE 1 1)
  obtain ⟨h12l, h12r⟩ := abs_le.mp (hE 1 2)
  obtain ⟨h20l, h20r⟩ := abs_le.mp (hE 2 0)
  obtain ⟨h21l, h21r⟩ := abs_le.mp (hE 2 1)
  obtain ⟨h22l, h22r⟩ := abs_le.mp (hE 2 2)
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three]
  nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ b + E 0 0) (sq_nonneg (w 0)),
    mul_nonneg (by linarith : (0:ℝ) ≤ b + E 1 1) (sq_nonneg (w 1)),
    mul_nonneg (by linarith : (0:ℝ) ≤ b + E 2 2) (sq_nonneg (w 2)),
    mul_nonneg (by linarith : (0:ℝ) ≤ b + E 0 1) (sq_nonneg (w 0 + w 1)),
    mul_nonneg (by linarith : (0:ℝ) ≤ b - E 0 1) (sq_nonneg (w 0 - w 1)),
    mul_nonneg (by linarith : (0:ℝ) ≤ b + E 1 0) (sq_nonneg (w 0 + w 1)),
    mul_nonneg (by linarith : (0:ℝ) ≤ b - E 1 0) (sq_nonneg (w 0 - w 1)),
    mul_nonneg (by linarith : (0:ℝ) ≤ b + E 0 2) (sq_nonneg (w 0 + w 2)),
    mul_nonneg (by linarith : (0:ℝ) ≤ b - E 0 2) (sq_nonneg (w 0 - w 2)),
    mul_nonneg (by linarith : (0:ℝ) ≤ b + E 2 0) (sq_nonneg (w 0 + w 2)),
    mul_nonneg (by linarith : (0:ℝ) ≤ b - E 2 0) (sq_nonneg (w 0 - w 2)),
    mul_nonneg (by linarith : (0:ℝ) ≤ b + E 1 2) (sq_nonneg (w 1 + w 2)),
    mul_nonneg (by linarith : (0:ℝ) ≤ b - E 1 2) (sq_nonneg (w 1 - w 2)),
    mul_nonneg (by linarith : (0:ℝ) ≤ b + E 2 1) (sq_nonneg (w 1 + w 2)),
    mul_nonneg (by linarith : (0:ℝ) ≤ b - E 2 1) (sq_nonneg (w 1 - w 2))]

private theorem drift_row_reading_sq {E : Matrix (Fin 3) (Fin 3) ℝ} {b : ℝ}
    {z : Fin 3 → ℝ} {mzb : ℝ}
    (hE : ∀ i j, |E i j| ≤ b) (hz : z ⬝ᵥ z ≤ mzb) (w : Fin 3 → ℝ) :
    ((E *ᵥ z) ⬝ᵥ w) ^ 2 ≤ 9 * b ^ 2 * mzb * (w ⬝ᵥ w) := by
  have hmzb : 0 ≤ mzb := le_trans (dotProduct_self_nonneg z) hz
  have hrow : ∀ j : Fin 3, ((E *ᵥ z) j) ^ 2 ≤ 3 * b ^ 2 * mzb := by
    intro j
    have hrowvec : (E *ᵥ z) j = (fun i => E j i) ⬝ᵥ z := rfl
    have hcs := sq_dotProduct_le_mul_dotProduct_self (fun i => E j i) z
    have hself : (fun i => E j i) ⬝ᵥ (fun i => E j i) ≤ 3 * b ^ 2 := by
      have e0 := abs_le.mp (hE j 0)
      have e1 := abs_le.mp (hE j 1)
      have e2 := abs_le.mp (hE j 2)
      simp only [dotProduct, Fin.sum_univ_three]
      nlinarith [e0.1, e0.2, e1.1, e1.2, e2.1, e2.2]
    rw [hrowvec]
    calc ((fun i => E j i) ⬝ᵥ z) ^ 2
        ≤ ((fun i => E j i) ⬝ᵥ (fun i => E j i)) * (z ⬝ᵥ z) := hcs
      _ ≤ 3 * b ^ 2 * mzb := by
          nlinarith [dotProduct_self_nonneg z, dotProduct_self_nonneg (fun i => E j i)]
  have hEzself : (E *ᵥ z) ⬝ᵥ (E *ᵥ z) ≤ 9 * b ^ 2 * mzb := by
    have hexp := dotProduct_self_eq_sum_sq (E *ᵥ z)
    rw [hexp, Fin.sum_univ_three]
    linarith [hrow 0, hrow 1, hrow 2]
  calc ((E *ᵥ z) ⬝ᵥ w) ^ 2
      ≤ ((E *ᵥ z) ⬝ᵥ (E *ᵥ z)) * (w ⬝ᵥ w) := sq_dotProduct_le_mul_dotProduct_self _ _
    _ ≤ 9 * b ^ 2 * mzb * (w ⬝ᵥ w) := by
        nlinarith [dotProduct_self_nonneg w, hEzself]

private theorem transpose_sumAtom (f : Fin 6 → (Fin 3 → ℝ)) (T : Finset (Fin 6)) :
    (∑ c ∈ T, atomMatrix (f c))ᵀ = ∑ c ∈ T, atomMatrix (f c) := by
  rw [Matrix.transpose_sum]
  exact Finset.sum_congr rfl fun c _ => by
    rw [atomMatrix, Matrix.transpose_vecMulVec]

/-! ## Part 3 — the per-triple reading cap near the corner data -/

/-- The cap core: a refused triple near the corner data has a null reading of
at most `170100/11 * d^2`.  The reverse-definiteness lemma runs with
`delta = 7/3`, `ebound = 45 * d` and `rho = 14175 * d^2`, and the denominator
`7/3 - 45 * d` is at least `11/6` on `d <= 1/90`. -/
private theorem reading_cap_core (h : Fin 6 → (Fin 3 → ℝ)) {d : ℝ}
    (hd0 : 0 < d) (hd90 : d ≤ 1 / 90)
    (hclose : ∀ c i, |h c i - cornerFloorAtom c i| ≤ d)
    (a b c : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (z : Fin 3 → ℝ) (mz : ℝ)
    (hmz : z ⬝ᵥ z = mz) (hmzpos : 0 < mz) (hmz7 : mz ≤ 7)
    (hnull : cornerFloorGap {a, b, c} *ᵥ z = 0)
    (hquad : ∀ w : Fin 3 → ℝ, z ⬝ᵥ w = 0 →
      7 / 3 * (w ⬝ᵥ w) ≤ w ⬝ᵥ (cornerFloorGap {a, b, c} *ᵥ w))
    (hnpd : ¬ ((∑ l ∈ ({a, b, c} : Finset (Fin 6)), atomMatrix (h l)) - 1).PosDef) :
    nullReading h {a, b, c} z ≤ 170100 / 11 * d ^ 2 := by
  have hd1 : d ≤ 1 := le_trans hd90 (by norm_num)
  set E := (∑ l ∈ ({a, b, c} : Finset (Fin 6)), atomMatrix (h l))
    - cornerFloorSum {a, b, c} with hEdef
  have hsplit : (∑ l ∈ ({a, b, c} : Finset (Fin 6)), atomMatrix (h l)) - 1
      = cornerFloorGap {a, b, c} + E := by
    rw [hEdef, cornerFloorGap]
    abel
  have hEbound : ∀ i j, |E i j| ≤ 15 * d := fun i j =>
    entry_drift_bound h hd0 hd1 hclose a b c hab hac hbc i j
  have hG0t : (cornerFloorGap {a, b, c})ᵀ = cornerFloorGap {a, b, c} := by
    rw [cornerFloorGap, cornerFloorSum, Matrix.transpose_sub, Matrix.transpose_one,
      transpose_sumAtom]
  have hEt : Eᵀ = E := by
    rw [hEdef, cornerFloorSum, Matrix.transpose_sub, transpose_sumAtom, transpose_sumAtom]
  have hEquad : ∀ w : Fin 3 → ℝ, -(45 * d * (w ⬝ᵥ w)) ≤ w ⬝ᵥ (E *ᵥ w) := by
    intro w
    have := drift_quad_lower hEbound w
    calc -(45 * d * (w ⬝ᵥ w)) = -(3 * (15 * d) * (w ⬝ᵥ w)) := by ring
      _ ≤ w ⬝ᵥ (E *ᵥ w) := this
  have hEz : ∀ w : Fin 3 → ℝ, ((E *ᵥ z) ⬝ᵥ w) ^ 2 ≤ 14175 * d ^ 2 * (w ⬝ᵥ w) := by
    intro w
    have hz7 : z ⬝ᵥ z ≤ 7 := by rw [hmz]; exact hmz7
    have := drift_row_reading_sq hEbound hz7 w
    calc ((E *ᵥ z) ⬝ᵥ w) ^ 2 ≤ 9 * (15 * d) ^ 2 * 7 * (w ⬝ᵥ w) := this
      _ = 14175 * d ^ 2 * (w ⬝ᵥ w) := by ring
  have hde : 45 * d < 7 / 3 := by linarith
  have hnpd' : ¬ (cornerFloorGap {a, b, c} + E).PosDef := by
    rw [← hsplit]; exact hnpd
  have hcap := nullReading_le_of_not_posDef hG0t hEt hnull hmz hmzpos hquad hEquad hEz
    (by positivity) hde hnpd'
  have hval : z ⬝ᵥ ((cornerFloorGap {a, b, c} + E) *ᵥ z) = nullReading h {a, b, c} z := by
    rw [← hsplit, nullReading]
  rw [hval] at hcap
  rcases le_or_gt (nullReading h {a, b, c} z) 0 with hneg | hpos
  · have hd2 : (0:ℝ) ≤ d ^ 2 := sq_nonneg d
    linarith
  · have h116 : 11 / 6 * nullReading h {a, b, c} z
        ≤ (7 / 3 - 45 * d) * nullReading h {a, b, c} z :=
      mul_le_mul_of_nonneg_right (by linarith) hpos.le
    linarith

/-- **THE FOUR READING CAPS FROM THE TWENTY REFUSALS.**  A configuration near
the corner data that refuses every strict dominator has each rigid null reading
at most `170100/11 * d^2`.  This is the contraposition of the neighborhood
theorem, read triple by triple. -/
theorem cornerReading_caps_of_noStrictDominator (h : Fin 6 → (Fin 3 → ℝ)) {d : ℝ}
    (hd0 : 0 < d) (hd90 : d ≤ 1 / 90)
    (hclose : ∀ c i, |h c i - cornerFloorAtom c i| ≤ d)
    (hnpd : ∀ T : Finset (Fin 6), T.card = 3 →
      ¬ ((∑ l ∈ T, atomMatrix (h l)) - 1).PosDef) :
    nullReading h {0, 3, 4} cornerNull034 ≤ 170100 / 11 * d ^ 2 ∧
      nullReading h {0, 3, 5} cornerNull035 ≤ 170100 / 11 * d ^ 2 ∧
      nullReading h {0, 4, 5} cornerNull045 ≤ 170100 / 11 * d ^ 2 ∧
      nullReading h {3, 4, 5} cornerNull345 ≤ 170100 / 11 * d ^ 2 :=
  ⟨reading_cap_core h hd0 hd90 hclose 0 3 4 (by decide) (by decide) (by decide)
      cornerNull034 7 cornerNull034_normSq (by norm_num) (by norm_num)
      cornerFloorGap_034_null cornerGapQuadFloor034 (hnpd {0, 3, 4} (by decide)),
    reading_cap_core h hd0 hd90 hclose 0 3 5 (by decide) (by decide) (by decide)
      cornerNull035 7 cornerNull035_normSq (by norm_num) (by norm_num)
      cornerFloorGap_035_null cornerGapQuadFloor035 (hnpd {0, 3, 5} (by decide)),
    reading_cap_core h hd0 hd90 hclose 0 4 5 (by decide) (by decide) (by decide)
      cornerNull045 7 cornerNull045_normSq (by norm_num) (by norm_num)
      cornerFloorGap_045_null cornerGapQuadFloor045 (hnpd {0, 4, 5} (by decide)),
    reading_cap_core h hd0 hd90 hclose 3 4 5 (by decide) (by decide) (by decide)
      cornerNull345 1 cornerNull345_normSq (by norm_num) (by norm_num)
      cornerFloorGap_345_null cornerGapQuadFloor345 (hnpd {3, 4, 5} (by decide))⟩

/-- **THE TIE-SIDE READING CAPS.**  At a tie near the corner data, EACH of the
four rigid null readings is at most `170100/11 * d^2`.  A tie refuses every
strict dominator, and the cap core reads each refusal. -/
theorem isTie_cornerReading_caps (D : WeightedDesign 6 3) (htie : IsTie D)
    {d : ℝ} (hd0 : 0 < d) (hd90 : d ≤ 1 / 90)
    (hclose : ∀ c i, |D.atom c i - cornerFloorAtom c i| ≤ d) :
    nullReading D.atom {0, 3, 4} cornerNull034 ≤ 170100 / 11 * d ^ 2 ∧
      nullReading D.atom {0, 3, 5} cornerNull035 ≤ 170100 / 11 * d ^ 2 ∧
      nullReading D.atom {0, 4, 5} cornerNull045 ≤ 170100 / 11 * d ^ 2 ∧
      nullReading D.atom {3, 4, 5} cornerNull345 ≤ 170100 / 11 * d ^ 2 :=
  cornerReading_caps_of_noStrictDominator D.atom hd0 hd90 hclose fun T hT => by
    have := htie.2 T hT
    simpa [subsetSum] using this

/-- **THE PACKAGE-SIDE READING CAPS.**  The refusal clause of a closed anchored
package feeds the same four caps, with no tie hypothesis. -/
theorem closedAnchoredPackage_cornerReading_caps (P : ClosedAnchoredPackageSixThree)
    {d : ℝ} (hd0 : 0 < d) (hd90 : d ≤ 1 / 90)
    (hclose : ∀ c i, |P.atom c i - cornerFloorAtom c i| ≤ d) :
    nullReading P.atom {0, 3, 4} cornerNull034 ≤ 170100 / 11 * d ^ 2 ∧
      nullReading P.atom {0, 3, 5} cornerNull035 ≤ 170100 / 11 * d ^ 2 ∧
      nullReading P.atom {0, 4, 5} cornerNull045 ≤ 170100 / 11 * d ^ 2 ∧
      nullReading P.atom {3, 4, 5} cornerNull345 ≤ 170100 / 11 * d ^ 2 :=
  cornerReading_caps_of_noStrictDominator P.atom hd0 hd90 hclose fun T hT =>
    P.noStrictDominator T hT

/-! ## Part 4 — the sharpened quadratic pinch -/

/-- **THE SHARPENED PINCH AT A TIE.**  Every tie within `d <= 1/90` of the
corner data has live mass BELOW `10912 * d^2`.  The four caps bound the
alpha-weighted reading sum by `12 * 170100/11 * d^2`, and the landed floor
`Gtz.cornerBoundary_reading_floor` prices the live mass into it at slope
`2136/125` with a `900 * d^2` allowance.  The exact constant is
`21365625/1958`, and the landed bookkeeping gave `11500`. -/
theorem isTie_liveMass_lt_near_cornerFloor (D : WeightedDesign 6 3) (htie : IsTie D)
    {d : ℝ} (hd0 : 0 < d) (hd90 : d ≤ 1 / 90)
    (hclose : ∀ c i, |D.atom c i - cornerFloorAtom c i| ≤ d)
    (hwclose : ∀ c, |D.weight c - cornerFloorWeight c| ≤ d) :
    D.weight 1 + D.weight 2 < 10912 * d ^ 2 := by
  have hd1 : d ≤ 1 := le_trans hd90 (by norm_num)
  have hfloor := cornerBoundary_reading_floor D.atom D.weight D.isParseval D.weight_sum_one
    hd0 hd1 hclose hwclose (D.weight_pos 1).le (D.weight_pos 2).le
  obtain ⟨h034, h035, h045, h345⟩ := isTie_cornerReading_caps D htie hd0 hd90 hclose
  have hd2 : (0:ℝ) < d ^ 2 := by positivity
  linarith

/-- **THE SHARPENED PINCH AT A CLOSED PACKAGE.**  Every closed anchored package
within `d <= 1/90` of the corner data has live mass BELOW `10912 * d^2`.  This
sharpens the landed `Gtz.closedAnchoredPackage_liveMass_lt_near_cornerFloor`
from `11500` to the constant of the cap chain. -/
theorem closedAnchoredPackage_liveMass_sharp_near_cornerFloor
    (P : ClosedAnchoredPackageSixThree)
    {d : ℝ} (hd0 : 0 < d) (hd90 : d ≤ 1 / 90)
    (hclose : ∀ c i, |P.atom c i - cornerFloorAtom c i| ≤ d)
    (hwclose : ∀ c, |P.weight c - cornerFloorWeight c| ≤ d) :
    P.weight 1 + P.weight 2 < 10912 * d ^ 2 := by
  have hd1 : d ≤ 1 := le_trans hd90 (by norm_num)
  have hfloor := cornerBoundary_reading_floor P.atom P.weight P.isParseval P.weight_sum_one
    hd0 hd1 hclose hwclose (P.weight_nonneg 1) (P.weight_nonneg 2)
  obtain ⟨h034, h035, h045, h345⟩ :=
    closedAnchoredPackage_cornerReading_caps P hd0 hd90 hclose
  have hd2 : (0:ℝ) < d ^ 2 := by positivity
  linarith

/-! ## Part 5 — the two exact collar bricks of the third-order lane -/

private theorem sum_smul_dot4 (a : Fin 4 → ℝ) (g : Fin 4 → (Fin 3 → ℝ))
    (x : Fin 3 → ℝ) :
    (∑ c, a c • g c) ⬝ᵥ x = ∑ c, a c * (g c ⬝ᵥ x) := by
  rw [dotProduct_comm, dotProduct_sum]
  exact Finset.sum_congr rfl fun c _ => by
    rw [dotProduct_smul, smul_eq_mul, dotProduct_comm]

/-- **THE EXACT DRIFT EXPANSION OF THE MEMBER-NULL READING.**  At every `(4,3)`
tie member and every atom family `h`, the member-null reading of the support
triple that drops `e` equals the drift form

  `sum_d [ 2 nu_d ((h_d - g_d) . n_e) + ((h_d - g_d) . n_e)^2 ]` .

No remainder: the identity is exact, quadratic in the drift, and its linear
part is the third-order selector functional of the lane.  At zero drift the
reading is zero, which is `Gtz.collarNull_isNull` again. -/
theorem collarNull_reading_drift_expansion {g : Fin 4 → (Fin 3 → ℝ)} {t ν : Fin 4 → ℝ}
    (hgram : ∀ c d, c ≠ d → (g c ⬝ᵥ g d) * (ν c * ν d) = -1)
    (hlev : ∀ c, (g c ⬝ᵥ g c) * (t c * ν c ^ 2) = ν c ^ 2 - t c)
    (htie : ∀ c, ν c ^ 2 * (1 - t c) = 3 * t c) (hν : ∀ c, ν c ≠ 0)
    (e : Fin 4) (h : Fin 4 → (Fin 3 → ℝ)) :
    collarNull g ν e ⬝ᵥ
        (((∑ d ∈ Finset.univ.erase e, atomMatrix (h d)) - 1) *ᵥ collarNull g ν e)
      = ∑ d ∈ Finset.univ.erase e,
          (2 * ν d * ((h d - g d) ⬝ᵥ collarNull g ν e)
            + ((h d - g d) ⬝ᵥ collarNull g ν e) ^ 2) := by
  have hread : collarNull g ν e ⬝ᵥ
      (((∑ d ∈ Finset.univ.erase e, atomMatrix (h d)) - 1) *ᵥ collarNull g ν e)
      = (∑ d ∈ Finset.univ.erase e, (h d ⬝ᵥ collarNull g ν e) ^ 2)
        - collarNull g ν e ⬝ᵥ collarNull g ν e := by
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.sum_mulVec, dotProduct_sum,
      Matrix.one_mulVec]
    congr 1
    exact Finset.sum_congr rfl fun d _ => dotProduct_atomMatrix_mulVec _ _
  have hnorm : collarNull g ν e ⬝ᵥ collarNull g ν e
      = ∑ d ∈ Finset.univ.erase e, ν d ^ 2 := by
    have hexp : collarNull g ν e ⬝ᵥ collarNull g ν e
        = (∑ d, ν d * (g d ⬝ᵥ collarNull g ν e))
          - ν e * (g e ⬝ᵥ collarNull g ν e) := by
      nth_rewrite 1 [collarNull]
      rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, collarSpine, sum_smul_dot4]
    rw [hexp, ← Finset.sum_erase_add Finset.univ
      (fun d => ν d * (g d ⬝ᵥ collarNull g ν e)) (Finset.mem_univ e)]
    rw [show (∑ d ∈ Finset.univ.erase e, ν d * (g d ⬝ᵥ collarNull g ν e))
        = ∑ d ∈ Finset.univ.erase e, ν d ^ 2 from Finset.sum_congr rfl fun d hd => by
      rw [collar_null_atom hgram hlev htie hν (Finset.ne_of_mem_erase hd), ← pow_two]]
    ring
  have hterm : ∀ d ∈ Finset.univ.erase e, (h d ⬝ᵥ collarNull g ν e) ^ 2
      = 2 * ν d * ((h d - g d) ⬝ᵥ collarNull g ν e)
        + ((h d - g d) ⬝ᵥ collarNull g ν e) ^ 2 + ν d ^ 2 := by
    intro d hd
    have hgd := collar_null_atom hgram hlev htie hν (Finset.ne_of_mem_erase hd)
    have hsplitd : h d ⬝ᵥ collarNull g ν e
        = (h d - g d) ⬝ᵥ collarNull g ν e + ν d := by
      rw [sub_dotProduct, hgd]
      ring
    rw [hsplitd]
    ring
  rw [hread, hnorm, Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  ring

/-- **THE SUPPORT-EXACT PRICE LAW.**  When the four support atoms of a Parseval
configuration sit EXACTLY on a `(4,3)` tie member, the two live weights price
to zero:

  `s_y * (3 - R_W(h_y)) + s_z * (3 - R_W(h_z)) = 0` .

The statement is pointwise, with no smallness and no tie clause on the full
configuration.  It is the master identity read at zero support drift. -/
theorem collar_support_exact_price {g : Fin 4 → (Fin 3 → ℝ)} {t ν : Fin 4 → ℝ}
    (hsum : ∑ c, t c = 1)
    (hgram : ∀ c d, c ≠ d → (g c ⬝ᵥ g d) * (ν c * ν d) = -1)
    (hlev : ∀ c, (g c ⬝ᵥ g c) * (t c * ν c ^ 2) = ν c ^ 2 - t c)
    (htie : ∀ c, ν c ^ 2 * (1 - t c) = 3 * t c) (hν : ∀ c, ν c ≠ 0)
    (hdep : ∑ c, ((1 - t c) * ν c) • g c = 0)
    (hy hz : Fin 3 → ℝ) (s : Fin 4 → ℝ) (sy sz : ℝ)
    (hpar : (∑ c, s c • atomMatrix (g c)) + sy • atomMatrix hy + sz • atomMatrix hz
      = (1 : Matrix (Fin 3) (Fin 3) ℝ))
    (hw : (∑ c, s c) + sy + sz = 1) :
    sy * (3 - hy ⬝ᵥ (collarMultiplier g t ν *ᵥ hy))
      + sz * (3 - hz ⬝ᵥ (collarMultiplier g t ν *ᵥ hz)) = 0 := by
  have hid := collar_master_identity hsum hgram hlev htie hν hdep g hy hz s sy sz hpar hw
  have hL : (∑ e, t e * (collarNull g ν e ⬝ᵥ
      (((∑ d ∈ Finset.univ.erase e, atomMatrix (g d)) - 1) *ᵥ collarNull g ν e))) = 0 :=
    Finset.sum_eq_zero fun e _ => by
      rw [collarNull_isNull hgram hlev htie hν e, dotProduct_zero, mul_zero]
  have hC : (∑ c, (t c - s c) * ((g c ⬝ᵥ (collarMultiplier g t ν *ᵥ g c)) - 3)) = 0 :=
    Finset.sum_eq_zero fun c _ => by
      rw [collarMultiplier_atom_reading hgram hlev htie hν hdep c, sub_self, mul_zero]
  have hK : (∑ c, (g c - g c) ⬝ᵥ (collarCurvature g t ν c *ᵥ (g c - g c))) = 0 :=
    Finset.sum_eq_zero fun c _ => by
      rw [sub_self]
      simp
  rw [hL, hC, hK] at hid
  linarith [hid]

/-- **POSITIVE PRICES KILL THE SUPPORT-EXACT LIVE MASS.**  On the support-exact
stratum, positive live prices and nonnegative live weights force the two live
weights to zero.  This is the pointwise engine of the third-order verdict: a
formal tie curve with a vanished transverse drift carries NO live mass. -/
theorem collar_support_exact_live_vanish {g : Fin 4 → (Fin 3 → ℝ)} {t ν : Fin 4 → ℝ}
    (hsum : ∑ c, t c = 1)
    (hgram : ∀ c d, c ≠ d → (g c ⬝ᵥ g d) * (ν c * ν d) = -1)
    (hlev : ∀ c, (g c ⬝ᵥ g c) * (t c * ν c ^ 2) = ν c ^ 2 - t c)
    (htie : ∀ c, ν c ^ 2 * (1 - t c) = 3 * t c) (hν : ∀ c, ν c ≠ 0)
    (hdep : ∑ c, ((1 - t c) * ν c) • g c = 0)
    (hy hz : Fin 3 → ℝ) (s : Fin 4 → ℝ) (sy sz : ℝ)
    (hpar : (∑ c, s c • atomMatrix (g c)) + sy • atomMatrix hy + sz • atomMatrix hz
      = (1 : Matrix (Fin 3) (Fin 3) ℝ))
    (hw : (∑ c, s c) + sy + sz = 1)
    (hpy : 0 < 3 - hy ⬝ᵥ (collarMultiplier g t ν *ᵥ hy))
    (hpz : 0 < 3 - hz ⬝ᵥ (collarMultiplier g t ν *ᵥ hz))
    (hsy : 0 ≤ sy) (hsz : 0 ≤ sz) :
    sy = 0 ∧ sz = 0 := by
  have hprice := collar_support_exact_price hsum hgram hlev htie hν hdep hy hz s sy sz
    hpar hw
  have hy0 : sy * (3 - hy ⬝ᵥ (collarMultiplier g t ν *ᵥ hy)) = 0 := by
    nlinarith [mul_nonneg hsy hpy.le, mul_nonneg hsz hpz.le]
  have hz0 : sz * (3 - hz ⬝ᵥ (collarMultiplier g t ν *ᵥ hz)) = 0 := by
    nlinarith [mul_nonneg hsy hpy.le, mul_nonneg hsz hpz.le]
  exact ⟨(mul_eq_zero.mp hy0).resolve_right (ne_of_gt hpy),
    (mul_eq_zero.mp hz0).resolve_right (ne_of_gt hpz)⟩

/-! ## Part 6 — the sliver residuals, named -/

/-- **THE CORNER SLIVER, NAMED.**  No tie within `d <= d0` of the corner data
carries live mass BELOW `c0 * d^2`.  This is the residual of the third-order
lane at the corner member: the pinch of this module already refuses live mass
ABOVE the quadratic, and the exact verdict of `thirdorder.py` says the region
below it holds no formal tie curve.  A CONJECTURE-shaped Prop. -/
def CornerSliverEmpty (d0 c0 : ℝ) : Prop :=
  ∀ D : WeightedDesign 6 3, IsTie D → ∀ d : ℝ, 0 < d → d ≤ d0 →
    (∀ c i, |D.atom c i - cornerFloorAtom c i| ≤ d) →
    (∀ c, |D.weight c - cornerFloorWeight c| ≤ d) →
    D.weight 1 + D.weight 2 < c0 * d ^ 2 → False

/-- The corner sliver statement is monotone in its two constants. -/
theorem cornerSliverEmpty_mono {d0 d0' c0 c0' : ℝ} (hd : d0' ≤ d0) (hc : c0' ≤ c0)
    (hempty : CornerSliverEmpty d0 c0) : CornerSliverEmpty d0' c0' := by
  intro D htie d hdpos hdle hclose hwclose hlive
  refine hempty D htie d hdpos (le_trans hdle hd) hclose hwclose ?_
  exact lt_of_lt_of_le hlive (mul_le_mul_of_nonneg_right hc (sq_nonneg d))

/-- **THE FAMILY SLIVER, NAMED.**  No tie within `d <= d0` of ANY member of the
closed escape family carries live mass below `c0 * d^2`.  The parametric bricks
of this module and of `Gtz.Wave.CollarMultiplierLaw` are the intended engine. -/
def EscapeSliverEmpty (d0 c0 : ℝ) : Prop :=
  ∀ P : ClosedAnchoredPackageSixThree, IsEscapeMember P →
    ∀ D : WeightedDesign 6 3, IsTie D → ∀ d : ℝ, 0 < d → d ≤ d0 →
      (∀ c i, |D.atom c i - P.atom c i| ≤ d) →
      (∀ c, |D.weight c - P.weight c| ≤ d) →
      D.weight P.liveFirst + D.weight P.liveSecond < c0 * d ^ 2 → False

/-- The family sliver statement is monotone in its two constants. -/
theorem escapeSliverEmpty_mono {d0 d0' c0 c0' : ℝ} (hd : d0' ≤ d0) (hc : c0' ≤ c0)
    (hempty : EscapeSliverEmpty d0 c0) : EscapeSliverEmpty d0' c0' := by
  intro P hmem D htie d hdpos hdle hclose hwclose hlive
  refine hempty P hmem D htie d hdpos (le_trans hdle hd) hclose hwclose ?_
  exact lt_of_lt_of_le hlive (mul_le_mul_of_nonneg_right hc (sq_nonneg d))

/-! ## Part 7 — the composition theorems of the boundary exclusion -/

/-- **NO TIE NEAR THE CORNER MEMBER, UNDER THE SLIVER.**  The sharpened pinch
puts every nearby tie into the sliver, and the sliver hypothesis refuses it.
One open piece: `Gtz.CornerSliverEmpty (1/90) 10912`. -/
theorem not_isTie_near_cornerFloor_of_sliverEmpty
    (hsliver : CornerSliverEmpty (1 / 90) 10912)
    (D : WeightedDesign 6 3) {d : ℝ} (hd0 : 0 < d) (hd90 : d ≤ 1 / 90)
    (hclose : ∀ c i, |D.atom c i - cornerFloorAtom c i| ≤ d)
    (hwclose : ∀ c, |D.weight c - cornerFloorWeight c| ≤ d) :
    ¬ IsTie D := fun htie =>
  hsliver D htie d hd0 hd90 hclose hwclose
    (isTie_liveMass_lt_near_cornerFloor D htie hd0 hd90 hclose hwclose)

/-- **NO TIE NEAR THE ESCAPE FAMILY, UNDER COLLAR PLUS SLIVER.**  The collar
refuses live mass at or above `c0 * d^2`, and the sliver refuses live mass
below it.  Two open pieces: `Gtz.EscapeCollarSixThree d0 c0` and
`Gtz.EscapeSliverEmpty d0 c0`. -/
theorem not_isTie_near_escapeFamily {d0 c0 : ℝ}
    (hcollar : EscapeCollarSixThree d0 c0) (hsliver : EscapeSliverEmpty d0 c0)
    (P : ClosedAnchoredPackageSixThree) (hmem : IsEscapeMember P)
    (D : WeightedDesign 6 3) {d : ℝ} (hd0 : 0 < d) (hdd0 : d ≤ d0)
    (hclose : ∀ c i, |D.atom c i - P.atom c i| ≤ d)
    (hwclose : ∀ c, |D.weight c - P.weight c| ≤ d) :
    ¬ IsTie D := by
  intro htie
  rcases lt_or_ge (D.weight P.liveFirst + D.weight P.liveSecond) (c0 * d ^ 2) with
    hlt | hge
  · exact hsliver P hmem D htie d hd0 hdd0 hclose hwclose hlt
  · exact hcollar P hmem D d hd0 hdd0 hclose hwclose hge htie

/-- **THE BOUNDARY EXCLUSION AT THE CORNER MEMBER.**  Under the corner sliver
and the `(5,3)` one-zero closure, every closed anchored package near the corner
data has a LIVE weight at zero.  A full-support package would be a tie near the
corner data, which the sliver chain refuses.  A package with a zero weight
anywhere falls to `Gtz.closedPackage_liveWeight_eq_zero_of_zero_weight`.  One
open piece: `Gtz.CornerSliverEmpty (1/90) 10912` — the regularity hypothesis
is a theorem (`Gtz.fiveTwoTieTripleGapRegular_holds`), and
`Gtz.closedPackage_liveZero_near_cornerFloor_of_sliver` in
`Gtz.Ties.RankTwoTieStructure` is the successor without it. -/
theorem closedPackage_liveZero_near_cornerFloor
    (hsliver : CornerSliverEmpty (1 / 90) 10912)
    (hreg : FiveTwoTieTripleGapRegular)
    (Q : ClosedAnchoredPackageSixThree) {d : ℝ} (hd0 : 0 < d) (hd90 : d ≤ 1 / 90)
    (hclose : ∀ c i, |Q.atom c i - cornerFloorAtom c i| ≤ d)
    (hwclose : ∀ c, |Q.weight c - cornerFloorWeight c| ≤ d) :
    Q.weight Q.liveFirst = 0 ∨ Q.weight Q.liveSecond = 0 := by
  by_cases hall : ∀ c, 0 < Q.weight c
  · exfalso
    let D : WeightedDesign 6 3 :=
      { atom := Q.atom, weight := Q.weight, weight_pos := hall,
        weight_sum_one := Q.weight_sum_one, isParseval := Q.isParseval }
    have htie : IsTie D :=
      ⟨⟨{Q.blind, Q.liveFirst, Q.liveSecond}, Q.triple_card, Q.dominates⟩,
        fun T hcard => Q.noStrictDominator T hcard⟩
    exact not_isTie_near_cornerFloor_of_sliverEmpty hsliver D hd0 hd90 hclose
      hwclose htie
  · push Not at hall
    obtain ⟨e, he⟩ := hall
    exact closedPackage_liveWeight_eq_zero_of_zero_weight hreg Q
      (le_antisymm he (Q.weight_nonneg e))

/-- **THE BOUNDARY EXCLUSION IN THE COLLAR OF THE FAMILY.**  Under the collar,
the family sliver and the `(5,3)` one-zero closure, every closed anchored
package within `d <= d0` of any escape member has a LIVE weight at zero.  Two
open pieces, the collar and the sliver — the regularity hypothesis is a
theorem (`Gtz.fiveTwoTieTripleGapRegular_holds`), and
`Gtz.closedPackage_liveZero_near_escapeFamily_of_collar_of_sliver` in
`Gtz.Ties.RankTwoTieStructure` is the successor without it.  The moment the
sibling lanes land the two, the two-zero boundary of the closed anchored
system becomes locally absorbing, and the exclusion assembles by `exact`. -/
theorem closedPackage_liveZero_near_escapeFamily {d0 c0 : ℝ}
    (hcollar : EscapeCollarSixThree d0 c0) (hsliver : EscapeSliverEmpty d0 c0)
    (hreg : FiveTwoTieTripleGapRegular)
    (P : ClosedAnchoredPackageSixThree) (hmem : IsEscapeMember P)
    (Q : ClosedAnchoredPackageSixThree) {d : ℝ} (hd0 : 0 < d) (hdd0 : d ≤ d0)
    (hclose : ∀ c i, |Q.atom c i - P.atom c i| ≤ d)
    (hwclose : ∀ c, |Q.weight c - P.weight c| ≤ d) :
    Q.weight Q.liveFirst = 0 ∨ Q.weight Q.liveSecond = 0 := by
  by_cases hall : ∀ c, 0 < Q.weight c
  · exfalso
    let D : WeightedDesign 6 3 :=
      { atom := Q.atom, weight := Q.weight, weight_pos := hall,
        weight_sum_one := Q.weight_sum_one, isParseval := Q.isParseval }
    have htie : IsTie D :=
      ⟨⟨{Q.blind, Q.liveFirst, Q.liveSecond}, Q.triple_card, Q.dominates⟩,
        fun T hcard => Q.noStrictDominator T hcard⟩
    exact not_isTie_near_escapeFamily hcollar hsliver P hmem D hd0 hdd0 hclose
      hwclose htie
  · push Not at hall
    obtain ⟨e, he⟩ := hall
    exact closedPackage_liveWeight_eq_zero_of_zero_weight hreg Q
      (le_antisymm he (Q.weight_nonneg e))

end Gtz
