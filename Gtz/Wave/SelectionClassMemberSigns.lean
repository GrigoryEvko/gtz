/-
# Square-one member signs and fully oriented class splits

Equal atom matrices inside a rank-two tie class mean more than equal norms:
each member is a scalar multiple of the representative, and equality of the
leverages forces the scalar square to be one.  These within-class signs combine
with the between-class signs of `SelectionCanonicalClassData`.

The final theorem transports the primitive split through an additional
square-one class sign, producing the exact oriented readings used by the fixed
selection chart while preserving the nonzero contrast.
-/
import Gtz.Wave.SelectionCanonicalClassData

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

/-- **A MEMBER OF A RANK-TWO TIE CLASS IS A SQUARE-ONE MULTIPLE OF ITS
REPRESENTATIVE.** -/
theorem exists_sq_eq_one_smul_of_mem_tieClass
    {size : ℕ} (design : WeightedDesign size 2) (htie : IsTie design)
    {pivot member : Fin size} (hmember : member ∈ tieClass design pivot) :
    ∃ sign : ℝ, sign^2 = 1 ∧ design.atom member = sign • design.atom pivot := by
  have hheavy := heavy_of_isTie design htie
  have hnostrict := noStrictPair_of_isTie design htie
  have hself := self_mem_tieClass design hheavy pivot
  have hwedge := planeWedge_eq_zero_of_mem_tieClass
    design hheavy hnostrict pivot hself hmember
  obtain ⟨sign, hsign⟩ := exists_smul_of_planeWedge_eq_zero
    (atom_ne_zero_of_heavy design hheavy pivot) hwedge
  have hleverage := leverage_eq_of_mem_tieClass design htie hmember
  have hscaled := congrArg leverageOf hsign
  rw [leverageOf_smul] at hscaled
  have hpivotPositive : 0 < leverageOf (design.atom pivot) := by
    linarith [hheavy pivot]
  have hsignSq : sign^2 = 1 := by
    nlinarith
  exact ⟨sign, hsignSq, hsign⟩

/-- The two canonical pair classes have explicit square-one member signs. -/
theorem exists_selectionPairClass_memberSigns
    (design : WeightedDesign 5 2) (htie : IsTie design)
    (relabel : Equiv.Perm (Fin 5))
    (hbeta : tieClass design (relabel 1) = {relabel 1, relabel 2})
    (hgamma : tieClass design (relabel 3) = {relabel 3, relabel 4}) :
    ∃ betaSign gammaSign : ℝ,
      betaSign^2 = 1 ∧ gammaSign^2 = 1
        ∧ design.atom (relabel 2) = betaSign • design.atom (relabel 1)
        ∧ design.atom (relabel 4) = gammaSign • design.atom (relabel 3) := by
  have hbetaMem : relabel 2 ∈ tieClass design (relabel 1) := by
    rw [hbeta]
    simp
  have hgammaMem : relabel 4 ∈ tieClass design (relabel 3) := by
    rw [hgamma]
    simp
  obtain ⟨betaSign, hbetaSq, hbetaSign⟩ :=
    exists_sq_eq_one_smul_of_mem_tieClass design htie hbetaMem
  obtain ⟨gammaSign, hgammaSq, hgammaSign⟩ :=
    exists_sq_eq_one_smul_of_mem_tieClass design htie hgammaMem
  exact ⟨betaSign, gammaSign, hbetaSq, hgammaSq, hbetaSign, hgammaSign⟩

/-- **THE PRIMITIVE SPLIT SURVIVES THE GLOBAL CLASS ORIENTATION.**

`pairRatio` aligns the first shadow with the second; `classSign` then orients
the whole class against the singleton class.  Multiplying the raw split by the
nonzero square-one class sign preserves both strictness and nonzero contrast. -/
theorem exists_twoWeight_fullyOrientedAxisSplit_of_primitive_shadowClass
    {size : ℕ} (design : WeightedDesign size 3) (frame : AxisFrame)
    (hprimitive : IsPrimitiveDesign design)
    {firstLabel secondLabel : Fin size} (hdistinct : firstLabel ≠ secondLabel)
    (pairRatio classSign total rawMean : ℝ)
    (hclassSign : classSign^2 = 1)
    (hshadow : (frameShadow design frame).atom secondLabel
      = pairRatio • (frameShadow design frame).atom firstLabel)
    (htotal : design.weight firstLabel + design.weight secondLabel = total)
    (hmean : design.weight firstLabel
          * (pairRatio * (design.atom firstLabel ⬝ᵥ frame.axis))
        + design.weight secondLabel * (design.atom secondLabel ⬝ᵥ frame.axis)
          = total*rawMean) :
    ∃ r contrast : ℝ, 0 < r ∧ r < 1 ∧ contrast ≠ 0
      ∧ classSign*pairRatio*(design.atom firstLabel ⬝ᵥ frame.axis)
          = classSign*rawMean + (1-r)*contrast
      ∧ classSign*(design.atom secondLabel ⬝ᵥ frame.axis)
          = classSign*rawMean-r*contrast := by
  obtain ⟨r, rawContrast, hrzero, hrone, hrawNe, hfirst, hsecond⟩ :=
    exists_twoWeight_orientedAxisSplit_of_primitive_shadowClass
      design frame hprimitive hdistinct pairRatio total rawMean hshadow htotal hmean
  have hclassSignNe : classSign ≠ 0 := by
    intro hzero
    rw [hzero] at hclassSign
    norm_num at hclassSign
  refine ⟨r, classSign*rawContrast, hrzero, hrone,
    mul_ne_zero hclassSignNe hrawNe, ?_, ?_⟩
  · calc
      classSign*pairRatio*(design.atom firstLabel ⬝ᵥ frame.axis)
          = classSign*(pairRatio*(design.atom firstLabel ⬝ᵥ frame.axis)) := by ring
      _ = classSign*(rawMean+(1-r)*rawContrast) := by rw [hfirst]
      _ = classSign*rawMean+(1-r)*(classSign*rawContrast) := by ring
  · calc
      classSign*(design.atom secondLabel ⬝ᵥ frame.axis)
          = classSign*(rawMean-r*rawContrast) := by rw [hsecond]
      _ = classSign*rawMean-r*(classSign*rawContrast) := by ring

end Gtz
