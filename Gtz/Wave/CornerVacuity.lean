/-
# The inside share of a corner, and the sparse-triple entry

This module lands the producer that `Gtz/Wave/CornerAdmissibleGateway.lean`
asserts in prose and never proves, and it names the exact residual that the
corner-vacuity measurement leaves open.

## 1. The inside share

Write `a_c = t_c * (l_c - 1)` for the weighted leverage excess of an atom.
`Gtz.total_weighted_excess` fixes the total at exactly two at every rank-three
design.  The INSIDE SHARE of a selection is the part of that total which the
selection carries.

At a corner the share is capped by the gap scale alone.  The axis law
`Gtz.corner_leverage_eq` turns each inside excess into a multiple of the squared
axis reading of its atom.  Parseval at the unit axis caps the weighted total of
those readings at one, and every term is nonnegative, so the inside part is at
most one.  The result is `Gtz.corner_insideShare_le`:

  `(1 + lam) * (inside share)  <=  lam` .

`Gtz.corner_insideShare_lt_one` reads the same bound as `share < 1`.  No tie, no
primitivity, no all-heavy hypothesis and no size enter.

The gateway of `Gtz/Wave/GatewayParsevalRow.lean` takes the share as a bare real
parameter.  `Gtz.corner_exists_outside_pairMinor_pos` supplies the parameter at a
corner, so a corner of a `(6,3)` design with three heavy outside atoms carries an
admissible outside pair.

## 2. The sparse-triple entry

MEASURED, 2026-08-26, on the exact corner chart of section 3.  The corner
obstruction at `(6,3)` lives entirely in the TEN triples that meet the corner in
at most one label: the nine triples with one inside atom, and the complement.
The nine triples with two inside atoms are not needed.  With the weight floor at
`0.01` the ten-triple family and the full nineteen-triple family give the same
minimum tie violation, `0.00126926446797` to twelve digits.  No proper subfamily
of the ten reaches it: each of the three four-label sets `{i} u Cᶜ` alone leaves
the violation at `-1.0`, and two of them together also leave it at `-1.0`.

`Gtz.CornerSparseTripleStrictSixThree` states that residual, and
`Gtz.not_hasCornerDominator_of_cornerSparseTripleStrict` turns it into the corner
entry `Gtz.CornerStratumClosedSixThree` feeds on.  The hypothesis is honest: the
measurement supports it and no proof of it exists here.

## 3. The chart the measurement ran on

The chart makes the corner, Parseval and the unit weight sum EXACT by
construction, and leaves only inequalities free.  A corner on `C` pins the inside
Gram at `I + lam * n nᵀ` with `n` a unit vector, which is
`Gtz.corner_inside_gram`.  Take `A` with rows the inside atoms, so `Aᵀ A = I +
lam u uᵀ`.  Put `M = I - Aᵀ diag(t_C) A`.  Then `M` is the outside moment, and
every decomposition of `M` into three positive rank-one terms gives the outside
atoms.  Eleven free parameters remain, which is the dimension of the corner
family.

## 4. What the measurement found

The supremum of the smallest weight over the corner-tie family is ZERO.  Every
capped search reaches it to `4e-15` and every optimum sends TWO INSIDE weights to
zero.  The weight-boundary witness `Gtz.cornerFloor_obstruction` sits at that
supremum.  Below the supremum the tie violation is strictly positive and falls
about linearly with the weight floor.  All-heaviness is INACTIVE at the optimum,
so the obstruction does not consume it.

## 5. Two dead routes

The complement does NOT have to dominate strictly at a corner with positive
weights.  Its smallest gap eigenvalue reaches `-0.99999999998` at every weight
floor from `0.05` down to `0.0002`.  A proof through the complement alone is
excluded.

An escape to infinity buys nothing.  With the weight floor fixed at `0.001` the
minimum tie violation saturates at `0.000196046` once the leverage cap passes
three thousand, and it does not fall as the cap grows.  A double-precision run
without the cap reports a feasible point at leverage `6.7e12`.  At 120 digits
that point has the triple `{1,3,5}` at `+1.93e-5`, so the triple dominates
strictly and the point is not a tie.
-/
import Gtz.Wave.CornerLambdaTwo
import Gtz.Wave.CornerStratumBridge
import Gtz.Wave.GatewayParsevalRow

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

open Matrix

variable {m : ℕ}

/-! ## 1. The inside share of a corner -/

/-- **THE INSIDE SHARE OF A CORNER IS CAPPED BY THE GAP SCALE.**  The weighted
leverage excesses of the atoms of a corner total at most `lam / (1 + lam)`.

The axis law makes each inside excess a multiple of the squared axis reading of
its atom.  Parseval at the unit axis puts the weighted total of all six readings
at one.  Every term is nonnegative, so the three inside terms total at most one.

No tie, no primitivity, no all-heavy hypothesis and no size. -/
theorem corner_insideShare_le (D : WeightedDesign m 3) (C : Finset (Fin m))
    (hcard : C.card = 3) {lam : ℝ} (hlam : 0 ≤ lam) {u : Fin 3 → ℝ} (hu : u ⬝ᵥ u = 1)
    (hgap : subsetSum D C - 1 = lam • atomMatrix u) :
    (1 + lam) * ∑ c ∈ C, D.weight c * (leverageOf (D.atom c) - 1) ≤ lam := by
  classical
  have hsum : (1 + lam) * ∑ c ∈ C, D.weight c * (leverageOf (D.atom c) - 1)
      = lam * ∑ c ∈ C, D.weight c * (D.atom c ⬝ᵥ u) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c hc => ?_
    have h := corner_leverage_eq D C hcard hu hgap hc
    linear_combination D.weight c * h
  have htotal : ∑ c, D.weight c * (D.atom c ⬝ᵥ u) ^ 2 = 1 := by
    rw [parseval_weighted_sum_sq]; exact hu
  have hle : ∑ c ∈ C, D.weight c * (D.atom c ⬝ᵥ u) ^ 2 ≤ 1 := by
    rw [← htotal]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ C)
      (fun c _ _ => mul_nonneg (D.weight_pos c).le (sq_nonneg _))
  have hslack : 0 ≤ lam * (1 - ∑ c ∈ C, D.weight c * (D.atom c ⬝ᵥ u) ^ 2) :=
    mul_nonneg hlam (by linarith)
  linarith [hsum, hslack]

/-- **THE INSIDE SHARE OF A CORNER IS UNDER ONE.**  The total weighted excess of
any rank-three design is two, and a corner leaves more than one of it to the
atoms outside the corner. -/
theorem corner_insideShare_lt_one (D : WeightedDesign m 3) (C : Finset (Fin m))
    (hcard : C.card = 3) {lam : ℝ} (hlam : 0 ≤ lam) {u : Fin 3 → ℝ} (hu : u ⬝ᵥ u = 1)
    (hgap : subsetSum D C - 1 = lam • atomMatrix u) :
    ∑ c ∈ C, D.weight c * (leverageOf (D.atom c) - 1) < 1 := by
  have hbound := corner_insideShare_le D C hcard hlam hu hgap
  nlinarith [hbound, hlam]

/-- **THE INSIDE SHARE, IN DIVIDED FORM.**  The same cap with the gap scale
moved to the right. -/
theorem corner_insideShare_le_div (D : WeightedDesign m 3) (C : Finset (Fin m))
    (hcard : C.card = 3) {lam : ℝ} (hlam : 0 ≤ lam) {u : Fin 3 → ℝ} (hu : u ⬝ᵥ u = 1)
    (hgap : subsetSum D C - 1 = lam • atomMatrix u) :
    ∑ c ∈ C, D.weight c * (leverageOf (D.atom c) - 1) ≤ lam / (1 + lam) := by
  have hbound := corner_insideShare_le D C hcard hlam hu hgap
  rw [le_div_iff₀ (by linarith : (0:ℝ) < 1 + lam)]
  linarith [hbound]

/-! ## 2. The gateway at a corner -/

/-- **A CORNER OF A `(6,3)` DESIGN CARRIES AN ADMISSIBLE OUTSIDE PAIR.**  This
is the corner instance of `Gtz.exists_pairMinor_pos_of_insideShare`, whose share
parameter no producer supplied before this module.

The three outside atoms carry the total excess less the inside share, and the
share is under one, so the outside triple carries more than one unit of excess.
The gateway then gives a pair with a positive pair gap minor. -/
theorem corner_exists_outside_pairMinor_pos (D : WeightedDesign 6 3) (C : Finset (Fin 6))
    (hcard : C.card = 3) {lam : ℝ} (hlam : 0 ≤ lam) {u : Fin 3 → ℝ} (hu : u ⬝ᵥ u = 1)
    (hgap : subsetSum D C - 1 = lam • atomMatrix u)
    {d1 d2 d3 : Fin 6} (h12 : d1 ≠ d2) (h13 : d1 ≠ d3) (h23 : d2 ≠ d3)
    (hCc : (Cᶜ : Finset (Fin 6)) = {d1, d2, d3})
    (hx1 : 1 < leverageOf (D.atom d1)) (hx2 : 1 < leverageOf (D.atom d2))
    (hx3 : 1 < leverageOf (D.atom d3)) :
    0 < pairGapMinor (D.atom d1) (D.atom d2)
      ∨ 0 < pairGapMinor (D.atom d1) (D.atom d3)
      ∨ 0 < pairGapMinor (D.atom d2) (D.atom d3) := by
  classical
  set f : Fin 6 → ℝ := fun c => D.weight c * (leverageOf (D.atom c) - 1) with hf
  have hsplit : (∑ c ∈ C, f c) + ∑ c ∈ Cᶜ, f c = ∑ c, f c :=
    Finset.sum_add_sum_compl C f
  have htot : ∑ c, f c = 2 := total_weighted_excess D
  have houter : ∑ c ∈ Cᶜ, f c = f d1 + f d2 + f d3 := by
    rw [hCc, Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
      Finset.sum_singleton]
    ring
  refine exists_pairMinor_pos_of_insideShare D (by norm_num) h12 h13 h23 hx1 hx2 hx3
    (∑ c ∈ C, f c) (corner_insideShare_lt_one D C hcard hlam hu hgap) ?_
  have := hsplit
  rw [htot, houter] at this
  simp only [hf] at this ⊢
  linarith [this]

/-! ## 3. The sparse-triple residual -/

/-- **THE SPARSE-TRIPLE RESIDUAL.**  At every primitive all-heavy `(6,3)` design
with a corner, some triple that meets the corner in at most one label has a
positive definite gap.

The measurement of section 2 of the module header supports this shape and no
proof of it exists here.  The nine triples with two inside atoms are absent on
purpose: the measurement shows that they carry none of the obstruction. -/
def CornerSparseTripleStrictSixThree : Prop :=
  ∀ D : WeightedDesign 6 3, IsPrimitiveDesign D → AllHeavy D →
    ∀ C : Finset (Fin 6), C.card = 3 → ∀ lam : ℝ, 0 < lam → ∀ u : Fin 3 → ℝ,
      u ⬝ᵥ u = 1 → subsetSum D C - 1 = lam • atomMatrix u →
        ∃ T : Finset (Fin 6), T.card = 3 ∧ (T ∩ C).card ≤ 1
          ∧ (subsetSum D T - 1).PosDef

/-- **THE SPARSE-TRIPLE RESIDUAL CLOSES THE CORNER STRATUM.**  A tie refuses
every strict dominator, and the residual produces one at every corner. -/
theorem not_hasCornerDominator_of_cornerSparseTripleStrict
    (hsparse : CornerSparseTripleStrictSixThree) (D : WeightedDesign 6 3)
    (htie : IsTie D) (hprimitive : IsPrimitiveDesign D) (hheavy : AllHeavy D) :
    ¬ HasCornerDominator D := by
  rintro ⟨C, lam, u, hcard, _hdom, hunit, hlam, hgap⟩
  obtain ⟨T, hTcard, _hmeet, hposDef⟩ :=
    hsparse D hprimitive hheavy C hcard lam hlam u hunit hgap
  exact htie.2 T hTcard hposDef

/-- **THE CORNER ENTRY, FROM THE SPARSE-TRIPLE RESIDUAL.**  The entry
`Gtz.CornerStratumClosedSixThree` that the corner lane feeds. -/
theorem cornerStratumClosedSixThree_of_cornerSparseTripleStrict
    (hsparse : CornerSparseTripleStrictSixThree) : CornerStratumClosedSixThree := by
  intro D htie hprimitive hheavy hcorner
  exact absurd hcorner
    (not_hasCornerDominator_of_cornerSparseTripleStrict hsparse D htie hprimitive hheavy)

end Gtz

