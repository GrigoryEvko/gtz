/-
# A centered split germ forces a finite strict dominator

The local split obstruction is useful only after turning its positive slope
back into a statement at positive scale.  This module performs that last
analytic step.

For a positive-semidefinite block with a simple unit null, a strictly positive
null reading of the limiting direction is incompatible with a sequence of
refused symmetric perturbations at positive scales tending to zero.  Applying
this contrapositive to the adjacent dominator selected by the exact `(5,3)`
split-slope theorem gives a finite strict triple on one of the two split
signs, for every honest first-order realization of the germ.
-/
import Gtz.Wave.FiveThreeSplitSlopeDetection

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix Filter Topology

/-- **A POSITIVE SIMPLE-NULL SLOPE FIRES AT POSITIVE SCALE.**

If every perturbation in the sequence were refused, the landed first-order
limit theorem would make the named null slope nonpositive. -/
theorem exists_posDef_of_positive_nullSlope_firstOrder
    {base limitDirection : Matrix (Fin 3) (Fin 3) ℝ}
    (hbase : base.PosSemidef)
    {nullProbe : Fin 3 → ℝ} (hnullUnit : nullProbe ⬝ᵥ nullProbe = 1)
    (hkernelLine : KernelIsLine base nullProbe)
    (hslope : 0 < nullProbe ⬝ᵥ (limitDirection *ᵥ nullProbe))
    {scale : ℕ → ℝ} (hscalePos : ∀ n, 0 < scale n)
    (hscale : Tendsto scale atTop (nhds 0))
    {direction : ℕ → Matrix (Fin 3) (Fin 3) ℝ}
    (hdirection : Tendsto direction atTop (nhds limitDirection))
    (hsymm : ∀ n, (base + scale n • direction n).IsHermitian) :
    ∃ n, (base + scale n • direction n).PosDef := by
  by_contra hnone
  push Not at hnone
  have hnonpos := nullProbe_slope_nonpos_of_refused_firstOrder
    hbase hnullUnit hkernelLine hscalePos hscale hdirection hsymm hnone
  linarith

/-- **EVERY NONZERO CENTERED `(5,3)` SPLIT GERM FIRES A STRICT TRIPLE.**

The sign is chosen once from the exact adjacent-dominator obstruction.  For
that sign, every symmetric positive-scale realization with the prescribed
first-order limit contains a positive-definite triple gap.  Thus a sequence
of ties cannot realize a nonzero centered split about a primitive `(5,3)`
tie once its matrix expansion has been identified. -/
theorem exists_adjacentDominator_strict_splitGerm_fiveThree
    (D : WeightedDesign 5 3) (htie : IsTie D)
    (hprimitive : IsPrimitiveDesign D) (target : Fin 5)
    (velocity : Fin 3 → ℝ) (hvelocity : velocity ≠ 0)
    (hcenter : D.atom target ⬝ᵥ velocity = 0) :
    ∃ a other : Fin 5, ∃ nullProbe : Fin 3 → ℝ, ∃ sign : ℝ,
      a ≠ target ∧ a ≠ other ∧ target ≠ other
        ∧ Dominates D {a, target, other}
        ∧ nullProbe ⬝ᵥ nullProbe = 1
        ∧ (subsetSum D {a, target, other} - 1) *ᵥ nullProbe = 0
        ∧ KernelIsLine (subsetSum D {a, target, other} - 1) nullProbe
        ∧ D.atom target ⬝ᵥ nullProbe ≠ 0
        ∧ sign ^ 2 = 1
        ∧ 0 < nullProbe ⬝ᵥ
            ((sign • linePairForm (D.atom target) velocity) *ᵥ nullProbe)
        ∧ ∀ (scale : ℕ → ℝ)
            (direction : ℕ → Matrix (Fin 3) (Fin 3) ℝ),
            (∀ n, 0 < scale n) → Tendsto scale atTop (nhds 0) →
            Tendsto direction atTop
                (nhds (sign • linePairForm (D.atom target) velocity)) →
            (∀ n, ((subsetSum D {a, target, other} - 1)
                + scale n • direction n).IsHermitian) →
            ∃ n, ((subsetSum D {a, target, other} - 1)
                + scale n • direction n).PosDef := by
  obtain ⟨a, other, nullProbe, hat, hao, hto, hdom, hunit, hnull,
      hline, hread, hslope⟩ :=
    exists_adjacentDominator_positive_signedSplitSlope_fiveThree
      D htie hprimitive target velocity hvelocity hcenter
  rcases hslope with hplus | hminus
  · refine ⟨a, other, nullProbe, 1, hat, hao, hto, hdom, hunit,
      hnull, hline, hread, by norm_num, ?_, ?_⟩
    · simpa using hplus
    · intro scale direction hscalePos hscale hdirection hsymm
      exact exists_posDef_of_positive_nullSlope_firstOrder hdom hunit hline
        (by simpa using hplus) hscalePos hscale hdirection hsymm
  · refine ⟨a, other, nullProbe, -1, hat, hao, hto, hdom, hunit,
      hnull, hline, hread, by norm_num, ?_, ?_⟩
    · simpa using hminus
    · intro scale direction hscalePos hscale hdirection hsymm
      exact exists_posDef_of_positive_nullSlope_firstOrder hdom hunit hline
        (by simpa using hminus) hscalePos hscale hdirection hsymm

end Gtz
