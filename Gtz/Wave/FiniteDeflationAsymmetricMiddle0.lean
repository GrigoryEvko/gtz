/-
# Signed asymmetric power slice 0
-/
import Gtz.Wave.FiniteDeflationAsymmetricPower

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

namespace Gtz

open Polynomial

@[simp] private theorem finiteCollarFinEleven_middle_0
    {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : α) :
    finiteCollarFinEleven a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 0 = a0 := by rfl

@[simp] private theorem finiteCollarFinEleven_middle_1
    {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : α) :
    finiteCollarFinEleven a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 1 = a1 := by rfl

@[simp] private theorem finiteCollarFinEleven_middle_2
    {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : α) :
    finiteCollarFinEleven a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 2 = a2 := by rfl

@[simp] private theorem finiteCollarFinEleven_middle_3
    {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : α) :
    finiteCollarFinEleven a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 3 = a3 := by rfl

@[simp] private theorem finiteCollarFinEleven_middle_4
    {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : α) :
    finiteCollarFinEleven a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 4 = a4 := by rfl

@[simp] private theorem finiteCollarFinEleven_middle_5
    {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : α) :
    finiteCollarFinEleven a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 5 = a5 := by rfl

@[simp] private theorem finiteCollarFinEleven_middle_6
    {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : α) :
    finiteCollarFinEleven a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 6 = a6 := by rfl

@[simp] private theorem finiteCollarFinEleven_middle_7
    {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : α) :
    finiteCollarFinEleven a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 7 = a7 := by rfl

@[simp] private theorem finiteCollarFinEleven_middle_8
    {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : α) :
    finiteCollarFinEleven a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 8 = a8 := by rfl

@[simp] private theorem finiteCollarFinEleven_middle_9
    {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : α) :
    finiteCollarFinEleven a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 9 = a9 := by rfl

@[simp] private theorem finiteCollarFinEleven_middle_10
    {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : α) :
    finiteCollarFinEleven a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 10 = a10 := by rfl

@[simp] private theorem finiteCollarFinTwentyOne_middle_0
    {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 : α) :
    finiteCollarFinTwentyOne a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 0 = a0 := by rfl


def asymmetricLargeEndpointMiddleCoeff0 :
    Fin 11 -> Fin 5 -> Fin 5 -> Fin 7 -> ℚ :=
  fun ratio alpha beta e => finiteCollarFinEleven
    (finiteCollarFinFive
          (finiteCollarFinFive
                  (finiteCollarFinSeven (671088640000000000) (1342177280000000000) (-671088640000000000) (0) (0) (0) (0))
                  (finiteCollarFinSeven (1342177280000000000) (-4026531840000000000) (2684354560000000000) (0) (0) (0) (0))
                  (finiteCollarFinSeven (-671088640000000000) (2684354560000000000) (-2684354560000000000) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))))
    (finiteCollarFinFive
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))))
    (finiteCollarFinFive
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))))
    (finiteCollarFinFive
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))))
    (finiteCollarFinFive
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))))
    (finiteCollarFinFive
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))))
    (finiteCollarFinFive
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))))
    (finiteCollarFinFive
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))))
    (finiteCollarFinFive
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))))
    (finiteCollarFinFive
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))))
    (finiteCollarFinFive
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))) ratio alpha beta e

noncomputable def asymmetricLargeEndpointMiddleValue0
    (ratio alpha beta e : ℝ) : ℝ :=
  ∑ r : Fin 11, ∑ a : Fin 5, ∑ b : Fin 5, ∑ k : Fin 7,
    ((asymmetricLargeEndpointMiddleCoeff0 r a b k : ℚ) : ℝ) *
      ratio^r.val * alpha^a.val * beta^b.val * e^k.val

theorem asymmetricLargeEndpointPowerRatio0_eq_middle
    (ratio alpha beta e : ℝ) :
    asymmetricLargeEndpointPowerRatio 0 ratio alpha beta e =
      asymmetricLargeEndpointMiddleValue0 ratio alpha beta e := by
  rw [asymmetricLargeEndpointPowerRatio,
    asymmetricLargeEndpointMiddleValue0]
  simp_rw [asymmetricLargeEndpointPowerAlpha,
    asymmetricLargeEndpointPowerBeta, asymmetricLargeEndpointPowerE]
  simp_rw [finiteCollar_sum_fin_eleven, finiteCollar_sum_fin_five,
    finiteCollar_sum_fin_seven]
  norm_num (config := { maxSteps := 5000000 }) [
    bernsteinPowerTransformTen, bernsteinPowerTransformFour,
    bernsteinPowerTransformSix,
    asymmetricLargeEndpointBernsteinCoeff,
    asymmetricLargeEndpointBernsteinData,
    asymmetricLargeEndpointBernsteinSlack,
    asymmetricLargeEndpointBernsteinSlice0,
    asymmetricLargeEndpointMiddleCoeff0]
  <;> ring

end Gtz
