/-
# Packaged signed inner-power collision

Each outer Bernstein label now has an independently checked signed power
polynomial. This module packages the 21 statements without performing the
remaining outer coefficient collision.
-/
import Gtz.Wave.FiniteDeflationAsymmetricMiddle0
import Gtz.Wave.FiniteDeflationAsymmetricMiddle1
import Gtz.Wave.FiniteDeflationAsymmetricMiddle2
import Gtz.Wave.FiniteDeflationAsymmetricMiddle3
import Gtz.Wave.FiniteDeflationAsymmetricMiddle4
import Gtz.Wave.FiniteDeflationAsymmetricMiddle5
import Gtz.Wave.FiniteDeflationAsymmetricMiddle6
import Gtz.Wave.FiniteDeflationAsymmetricMiddle7
import Gtz.Wave.FiniteDeflationAsymmetricMiddle8
import Gtz.Wave.FiniteDeflationAsymmetricMiddle9
import Gtz.Wave.FiniteDeflationAsymmetricMiddle10
import Gtz.Wave.FiniteDeflationAsymmetricMiddle11
import Gtz.Wave.FiniteDeflationAsymmetricMiddle12
import Gtz.Wave.FiniteDeflationAsymmetricMiddle13
import Gtz.Wave.FiniteDeflationAsymmetricMiddle14
import Gtz.Wave.FiniteDeflationAsymmetricMiddle15
import Gtz.Wave.FiniteDeflationAsymmetricMiddle16
import Gtz.Wave.FiniteDeflationAsymmetricMiddle17
import Gtz.Wave.FiniteDeflationAsymmetricMiddle18
import Gtz.Wave.FiniteDeflationAsymmetricMiddle19
import Gtz.Wave.FiniteDeflationAsymmetricMiddle20

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

namespace Gtz

@[simp] private theorem finiteCollarFinTwentyOne_pack_0
    {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 : α) :
    finiteCollarFinTwentyOne a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 0 = a0 := by rfl

@[simp] private theorem finiteCollarFinTwentyOne_pack_1
    {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 : α) :
    finiteCollarFinTwentyOne a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 1 = a1 := by rfl

@[simp] private theorem finiteCollarFinTwentyOne_pack_2
    {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 : α) :
    finiteCollarFinTwentyOne a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 2 = a2 := by rfl

@[simp] private theorem finiteCollarFinTwentyOne_pack_3
    {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 : α) :
    finiteCollarFinTwentyOne a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 3 = a3 := by rfl

@[simp] private theorem finiteCollarFinTwentyOne_pack_4
    {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 : α) :
    finiteCollarFinTwentyOne a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 4 = a4 := by rfl

@[simp] private theorem finiteCollarFinTwentyOne_pack_5
    {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 : α) :
    finiteCollarFinTwentyOne a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 5 = a5 := by rfl

@[simp] private theorem finiteCollarFinTwentyOne_pack_6
    {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 : α) :
    finiteCollarFinTwentyOne a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 6 = a6 := by rfl

@[simp] private theorem finiteCollarFinTwentyOne_pack_7
    {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 : α) :
    finiteCollarFinTwentyOne a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 7 = a7 := by rfl

@[simp] private theorem finiteCollarFinTwentyOne_pack_8
    {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 : α) :
    finiteCollarFinTwentyOne a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 8 = a8 := by rfl

@[simp] private theorem finiteCollarFinTwentyOne_pack_9
    {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 : α) :
    finiteCollarFinTwentyOne a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 9 = a9 := by rfl

@[simp] private theorem finiteCollarFinTwentyOne_pack_10
    {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 : α) :
    finiteCollarFinTwentyOne a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 10 = a10 := by rfl

@[simp] private theorem finiteCollarFinTwentyOne_pack_11
    {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 : α) :
    finiteCollarFinTwentyOne a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 11 = a11 := by rfl

@[simp] private theorem finiteCollarFinTwentyOne_pack_12
    {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 : α) :
    finiteCollarFinTwentyOne a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 12 = a12 := by rfl

@[simp] private theorem finiteCollarFinTwentyOne_pack_13
    {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 : α) :
    finiteCollarFinTwentyOne a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 13 = a13 := by rfl

@[simp] private theorem finiteCollarFinTwentyOne_pack_14
    {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 : α) :
    finiteCollarFinTwentyOne a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 14 = a14 := by rfl

@[simp] private theorem finiteCollarFinTwentyOne_pack_15
    {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 : α) :
    finiteCollarFinTwentyOne a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 15 = a15 := by rfl

@[simp] private theorem finiteCollarFinTwentyOne_pack_16
    {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 : α) :
    finiteCollarFinTwentyOne a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 16 = a16 := by rfl

@[simp] private theorem finiteCollarFinTwentyOne_pack_17
    {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 : α) :
    finiteCollarFinTwentyOne a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 17 = a17 := by rfl

@[simp] private theorem finiteCollarFinTwentyOne_pack_18
    {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 : α) :
    finiteCollarFinTwentyOne a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 18 = a18 := by rfl

@[simp] private theorem finiteCollarFinTwentyOne_pack_19
    {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 : α) :
    finiteCollarFinTwentyOne a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 19 = a19 := by rfl

@[simp] private theorem finiteCollarFinTwentyOne_pack_20
    {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 : α) :
    finiteCollarFinTwentyOne a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 20 = a20 := by rfl


noncomputable def asymmetricLargeEndpointMiddleValue
    (i : Fin 21) (ratio alpha beta e : ℝ) : ℝ :=
  finiteCollarFinTwentyOne
      asymmetricLargeEndpointMiddleValue0
      asymmetricLargeEndpointMiddleValue1
      asymmetricLargeEndpointMiddleValue2
      asymmetricLargeEndpointMiddleValue3
      asymmetricLargeEndpointMiddleValue4
      asymmetricLargeEndpointMiddleValue5
      asymmetricLargeEndpointMiddleValue6
      asymmetricLargeEndpointMiddleValue7
      asymmetricLargeEndpointMiddleValue8
      asymmetricLargeEndpointMiddleValue9
      asymmetricLargeEndpointMiddleValue10
      asymmetricLargeEndpointMiddleValue11
      asymmetricLargeEndpointMiddleValue12
      asymmetricLargeEndpointMiddleValue13
      asymmetricLargeEndpointMiddleValue14
      asymmetricLargeEndpointMiddleValue15
      asymmetricLargeEndpointMiddleValue16
      asymmetricLargeEndpointMiddleValue17
      asymmetricLargeEndpointMiddleValue18
      asymmetricLargeEndpointMiddleValue19
      asymmetricLargeEndpointMiddleValue20 i ratio alpha beta e

theorem asymmetricLargeEndpointPowerRatio_eq_middle
    (i : Fin 21) (ratio alpha beta e : ℝ) :
    asymmetricLargeEndpointPowerRatio i ratio alpha beta e =
      asymmetricLargeEndpointMiddleValue i ratio alpha beta e := by
  fin_cases i
  · simpa [asymmetricLargeEndpointMiddleValue] using
      asymmetricLargeEndpointPowerRatio0_eq_middle ratio alpha beta e
  · simpa [asymmetricLargeEndpointMiddleValue] using
      asymmetricLargeEndpointPowerRatio1_eq_middle ratio alpha beta e
  · simpa [asymmetricLargeEndpointMiddleValue] using
      asymmetricLargeEndpointPowerRatio2_eq_middle ratio alpha beta e
  · simpa [asymmetricLargeEndpointMiddleValue] using
      asymmetricLargeEndpointPowerRatio3_eq_middle ratio alpha beta e
  · simpa [asymmetricLargeEndpointMiddleValue] using
      asymmetricLargeEndpointPowerRatio4_eq_middle ratio alpha beta e
  · simpa [asymmetricLargeEndpointMiddleValue] using
      asymmetricLargeEndpointPowerRatio5_eq_middle ratio alpha beta e
  · simpa [asymmetricLargeEndpointMiddleValue] using
      asymmetricLargeEndpointPowerRatio6_eq_middle ratio alpha beta e
  · simpa [asymmetricLargeEndpointMiddleValue] using
      asymmetricLargeEndpointPowerRatio7_eq_middle ratio alpha beta e
  · simpa [asymmetricLargeEndpointMiddleValue] using
      asymmetricLargeEndpointPowerRatio8_eq_middle ratio alpha beta e
  · simpa [asymmetricLargeEndpointMiddleValue] using
      asymmetricLargeEndpointPowerRatio9_eq_middle ratio alpha beta e
  · simpa [asymmetricLargeEndpointMiddleValue] using
      asymmetricLargeEndpointPowerRatio10_eq_middle ratio alpha beta e
  · simpa [asymmetricLargeEndpointMiddleValue] using
      asymmetricLargeEndpointPowerRatio11_eq_middle ratio alpha beta e
  · simpa [asymmetricLargeEndpointMiddleValue] using
      asymmetricLargeEndpointPowerRatio12_eq_middle ratio alpha beta e
  · simpa [asymmetricLargeEndpointMiddleValue] using
      asymmetricLargeEndpointPowerRatio13_eq_middle ratio alpha beta e
  · simpa [asymmetricLargeEndpointMiddleValue] using
      asymmetricLargeEndpointPowerRatio14_eq_middle ratio alpha beta e
  · simpa [asymmetricLargeEndpointMiddleValue] using
      asymmetricLargeEndpointPowerRatio15_eq_middle ratio alpha beta e
  · simpa [asymmetricLargeEndpointMiddleValue] using
      asymmetricLargeEndpointPowerRatio16_eq_middle ratio alpha beta e
  · simpa [asymmetricLargeEndpointMiddleValue] using
      asymmetricLargeEndpointPowerRatio17_eq_middle ratio alpha beta e
  · simpa [asymmetricLargeEndpointMiddleValue] using
      asymmetricLargeEndpointPowerRatio18_eq_middle ratio alpha beta e
  · simpa [asymmetricLargeEndpointMiddleValue] using
      asymmetricLargeEndpointPowerRatio19_eq_middle ratio alpha beta e
  · simpa [asymmetricLargeEndpointMiddleValue] using
      asymmetricLargeEndpointPowerRatio20_eq_middle ratio alpha beta e

end Gtz
