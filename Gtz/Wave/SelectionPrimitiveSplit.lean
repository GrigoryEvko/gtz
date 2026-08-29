/-
# Primitive shadow classes have nonzero reading contrasts

The classified boundary supplies two-atom classes whose plane shadows are
proportional.  The strict six-jaw theorem needs the corresponding oriented
axis readings to be distinct.  This is exactly primitivity: if the axis
readings carried the same proportionality as the shadows, orthonormal-frame
resolution would make the full atoms parallel.

The final theorem combines this readback with the positive two-weight split
extractor.  Thus every positive two-atom class of a primitive boundary object
supplies `0<r<1` and a nonzero contrast, precisely the strict hypotheses of
`selectionStratum_sixJaw_amplitude_lt_margin`.
-/
import Gtz.Wave.SelectionSixJawStrict
import Gtz.Wave.SelectionChartExtraction
import Gtz.Wave.TwoPlaneCoplanarStructure

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

/-- **PROPORTIONAL SHADOWS CANNOT HAVE PROPORTIONAL AXIS READINGS IN A
PRIMITIVE DESIGN.** -/
theorem axisReading_ne_smul_of_frameShadow_smul_of_isPrimitiveDesign
    {size : ℕ} (design : WeightedDesign size 3) (frame : AxisFrame)
    (hprimitive : IsPrimitiveDesign design)
    {firstLabel secondLabel : Fin size} (hdistinct : firstLabel ≠ secondLabel)
    (ratio : ℝ)
    (hshadow : (frameShadow design frame).atom secondLabel
      = ratio • (frameShadow design frame).atom firstLabel) :
    design.atom secondLabel ⬝ᵥ frame.axis
      ≠ ratio * (design.atom firstLabel ⬝ᵥ frame.axis) := by
  intro hheight
  have hsecondOne : design.atom secondLabel ⬝ᵥ frame.pOne
      = ratio * (design.atom firstLabel ⬝ᵥ frame.pOne) := by
    have hentry := congrFun hshadow 0
    simpa [frameShadow_atom] using hentry
  have hsecondTwo : design.atom secondLabel ⬝ᵥ frame.pTwo
      = ratio * (design.atom firstLabel ⬝ᵥ frame.pTwo) := by
    have hentry := congrFun hshadow 1
    simpa [frameShadow_atom] using hentry
  have hresolveFirst := orthonormalFrame_resolution frame.oneOne frame.twoTwo
    frame.axisAxis frame.oneTwo frame.oneAxis frame.twoAxis
    (design.atom firstLabel)
  have hresolveSecond := orthonormalFrame_resolution frame.oneOne frame.twoTwo
    frame.axisAxis frame.oneTwo frame.oneAxis frame.twoAxis
    (design.atom secondLabel)
  have hparallel : design.atom secondLabel = ratio • design.atom firstLabel := by
    rw [hresolveSecond, hsecondOne, hsecondTwo, hheight]
    conv_rhs => rw [hresolveFirst]
    module
  exact (hprimitive firstLabel secondLabel ratio hdistinct) hparallel

/-- **A POSITIVE PRIMITIVE TWO-ATOM SHADOW CLASS HAS A STRICT SPLIT AND A
NONZERO ORIENTED CONTRAST.**

The first reading is oriented by `ratio`, so both oriented atoms use the
second atom's shadow representative. -/
theorem exists_twoWeight_orientedAxisSplit_of_primitive_shadowClass
    {size : ℕ} (design : WeightedDesign size 3) (frame : AxisFrame)
    (hprimitive : IsPrimitiveDesign design)
    {firstLabel secondLabel : Fin size} (hdistinct : firstLabel ≠ secondLabel)
    (ratio total mean : ℝ)
    (hshadow : (frameShadow design frame).atom secondLabel
      = ratio • (frameShadow design frame).atom firstLabel)
    (htotal : design.weight firstLabel + design.weight secondLabel = total)
    (hmean : design.weight firstLabel
          * (ratio * (design.atom firstLabel ⬝ᵥ frame.axis))
        + design.weight secondLabel * (design.atom secondLabel ⬝ᵥ frame.axis)
          = total*mean) :
    ∃ r contrast : ℝ, 0 < r ∧ r < 1 ∧ contrast ≠ 0
      ∧ ratio * (design.atom firstLabel ⬝ᵥ frame.axis)
          = mean + (1-r)*contrast
      ∧ design.atom secondLabel ⬝ᵥ frame.axis = mean-r*contrast := by
  have hreadingNe : design.atom secondLabel ⬝ᵥ frame.axis
      ≠ ratio * (design.atom firstLabel ⬝ᵥ frame.axis) :=
    axisReading_ne_smul_of_frameShadow_smul_of_isPrimitiveDesign
      design frame hprimitive hdistinct ratio hshadow
  obtain ⟨r, contrast, hrzero, hrone, hfirst, hsecond⟩ :=
    exists_twoWeight_readingSplit
      (design.weight_pos firstLabel) (design.weight_pos secondLabel)
      htotal hmean
  have hcontrast : contrast ≠ 0 := by
    intro hzero
    apply hreadingNe
    simp [hzero] at hfirst hsecond
    exact hsecond.trans hfirst.symm
  exact ⟨r, contrast, hrzero, hrone, hcontrast, hfirst, hsecond⟩

end Gtz
