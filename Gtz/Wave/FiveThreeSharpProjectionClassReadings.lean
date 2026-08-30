/-
# The primal projection from the sharp rank-two total-gap hat

Sharpen a design once to `E`, then sharpen `E` back using the landed exact
involution.  The chart of the twice-sharpened design is the original chart,
while the chart of a sharp design is the complementary total-gap hat.  Hence

```
  projectionOfDesign D = 1 - totalGapHat E.
```

For a `(5,3)` tie this transports the orientation-free class square laws of
the rank-two sharp design directly to the primal rank-three projection.
-/
import Gtz.Wave.FiveThreeSharpHatClassReadings
import Gtz.Wave.ChartSharpDesignGap

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3200000

namespace Gtz

open Matrix

/-- **THE ORIGINAL PROJECTION IS THE COMPLEMENTARY HAT OF ITS SHARP DESIGN.**

The congruence used to build the second sharp frame is chosen internally and
disappears from the statement. -/
theorem projectionOfDesign_eq_one_sub_totalGapHat_naimarkSharpDesign
    {m k r : ℕ} {design : WeightedDesign m k}
    {dual : NaimarkDual design r} (frame : SharpFrame dual) (hm : 2 ≤ m) :
    projectionOfDesign design
      = 1 - totalGapHat (naimarkSharpDesign frame hm) := by
  obtain ⟨congruence, hunit, hcongr⟩ :=
    exists_congruence_to_one (posDef_totalGap design hm)
  let sharp := naimarkSharpDesign frame hm
  let secondDual := sharpNaimarkDual frame hm congruence hcongr
  let secondFrame := secondSharpFrame frame hm congruence hunit hcongr
  have hsecondChart : projectionOfDesign
        (naimarkSharpDesign secondFrame hm)
      = sharpHat sharp secondDual :=
    projectionOfDesign_naimarkSharpDesign secondFrame hm
  have hroundTrip : projectionOfDesign
        (naimarkSharpDesign secondFrame hm) = projectionOfDesign design := by
    ext first second
    rw [projectionOfDesign_apply, projectionOfDesign_apply]
    simp only [secondFrame, naimarkSharpDesign_weight,
      naimarkSharpDesign_atom, naimarkSharpAtom_secondSharpFrame]
  calc
    projectionOfDesign design
        = projectionOfDesign (naimarkSharpDesign secondFrame hm) := hroundTrip.symm
    _ = sharpHat sharp secondDual := hsecondChart
    _ = 1 - totalGapHat sharp :=
      sharpHat_eq_one_sub_totalGapHat (D := sharp) (N := secondDual) hm

/-- **THE PRIMAL `(5,3)` PROJECTION HAS THE THREE CANONICAL CLASS SQUARES.**

The sharp design supplies the positive `(1,2,2)` class coordinates.  Off the
diagonal the preceding complement identity is just `P_ij = -H_ij`, so its
square has exactly the orientation-free formula already proved for `H`. -/
theorem exists_projectionOfDesign_classRepresentative_offdiag_sq_of_sharp
    (design : WeightedDesign 5 3) (htie : IsTie design)
    (dual : NaimarkDual design 2) (frame : SharpFrame dual)
    (relabel : Equiv.Perm (Fin 5))
    (halpha : tieClass (naimarkSharpDesign frame (by norm_num)) (relabel 0)
      = {relabel 0})
    (hbeta : tieClass (naimarkSharpDesign frame (by norm_num)) (relabel 1)
      = {relabel 1, relabel 2})
    (hgamma : tieClass (naimarkSharpDesign frame (by norm_num)) (relabel 3)
      = {relabel 3, relabel 4}) :
    ∃ a b g : ℝ,
      0 < a ∧ 0 < b ∧ 0 < g
        ∧ a^2+b^2+g^2+1 = 4*a^2*b^2*g^2
        ∧ (let alpha := relabel 0
           let beta := relabel 1
           let gamma := relabel 3
           let scale := a^2*(16*b^2*g^2-1)
           (scale * projectionOfDesign design alpha beta)^2
                = (1-design.weight alpha)*(1-design.weight beta)
                    * (a*b*(4*g^2+1))^2
             ∧ (scale * projectionOfDesign design alpha gamma)^2
                = (1-design.weight alpha)*(1-design.weight gamma)
                    * (a*g*(4*b^2+1))^2
             ∧ (scale * projectionOfDesign design beta gamma)^2
                = (1-design.weight beta)*(1-design.weight gamma)
                    * (2*a^2*b*g)^2) := by
  let sharp := naimarkSharpDesign frame (by norm_num : (2 : ℕ) ≤ 5)
  have htieSharp : IsTie sharp :=
    isTie_naimarkSharpDesign_of_isTie frame (by norm_num) htie
  obtain ⟨a, b, g, ha, hb, hg, hchart, hab, hag, hbg⟩ :=
    exists_totalGapHat_classRepresentative_offdiag_sq
      sharp htieSharp relabel halpha hbeta hgamma
  have hsharpWeight : sharp.weight = design.weight := rfl
  rw [hsharpWeight] at hab hag hbg
  have hprojection : projectionOfDesign design = 1 - totalGapHat sharp :=
    projectionOfDesign_eq_one_sub_totalGapHat_naimarkSharpDesign
      frame (by norm_num)
  have h01 : relabel 0 ≠ relabel 1 := relabel.injective.ne (by decide)
  have h03 : relabel 0 ≠ relabel 3 := relabel.injective.ne (by decide)
  have h13 : relabel 1 ≠ relabel 3 := relabel.injective.ne (by decide)
  have hp01 : projectionOfDesign design (relabel 0) (relabel 1)
      = -(totalGapHat sharp (relabel 0) (relabel 1)) := by
    rw [hprojection, Matrix.sub_apply, Matrix.one_apply_ne h01, zero_sub]
  have hp03 : projectionOfDesign design (relabel 0) (relabel 3)
      = -(totalGapHat sharp (relabel 0) (relabel 3)) := by
    rw [hprojection, Matrix.sub_apply, Matrix.one_apply_ne h03, zero_sub]
  have hp13 : projectionOfDesign design (relabel 1) (relabel 3)
      = -(totalGapHat sharp (relabel 1) (relabel 3)) := by
    rw [hprojection, Matrix.sub_apply, Matrix.one_apply_ne h13, zero_sub]
  refine ⟨a, b, g, ha, hb, hg, hchart, ?_, ?_, ?_⟩
  · rw [hp01]
    convert hab using 1 <;> ring
  · rw [hp03]
    convert hag using 1 <;> ring
  · rw [hp13]
    convert hbg using 1 <;> ring

end Gtz
