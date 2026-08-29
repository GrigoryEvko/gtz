/-
# Exact Bernstein table for the symmetric finite-deflation endpoint

This file is generated from exact rational arithmetic.  It replays the
17 x 9 x 7 Bernstein coefficient tensor of the symmetric large-endpoint
squared-residual core.  Every coefficient is at least 23.
-/
import Gtz.Wave.FiniteDeflationCollarRadical

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

namespace Gtz

open Polynomial

def finiteCollarFinSeven {α : Type} (a0 a1 a2 a3 a4 a5 a6 : α) : Fin 7 -> α :=
  Fin.cases a0 (Fin.cases a1 (Fin.cases a2 (Fin.cases a3
    (Fin.cases a4 (Fin.cases a5 (fun _ => a6))))))

def finiteCollarFinNine {α : Type}
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 : α) : Fin 9 -> α :=
  Fin.cases a0 (Fin.cases a1 (Fin.cases a2 (Fin.cases a3
    (Fin.cases a4 (Fin.cases a5 (Fin.cases a6
      (Fin.cases a7 (fun _ => a8))))))))

def finiteCollarFinSeventeen {α : Type}
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : α) :
    Fin 17 -> α :=
  Fin.cases a0 (Fin.cases a1 (Fin.cases a2 (Fin.cases a3
    (Fin.cases a4 (Fin.cases a5 (Fin.cases a6 (Fin.cases a7
      (Fin.cases a8 (Fin.cases a9 (Fin.cases a10 (Fin.cases a11
        (Fin.cases a12 (Fin.cases a13 (Fin.cases a14
          (Fin.cases a15 (fun _ => a16))))))))))))))))

@[simp] theorem finiteCollarFinSeven_apply_0 {α : Type} (a0 a1 a2 a3 a4 a5 a6 : α) {h : 0 < 7} :
    finiteCollarFinSeven a0 a1 a2 a3 a4 a5 a6 ⟨0, h⟩ = a0 := by rfl

@[simp] theorem finiteCollarFinSeven_numeral_0 {α : Type} (a0 a1 a2 a3 a4 a5 a6 : α) :
    finiteCollarFinSeven a0 a1 a2 a3 a4 a5 a6 0 = a0 := by rfl

@[simp] theorem finiteCollarFinSeven_apply_1 {α : Type} (a0 a1 a2 a3 a4 a5 a6 : α) {h : 1 < 7} :
    finiteCollarFinSeven a0 a1 a2 a3 a4 a5 a6 ⟨1, h⟩ = a1 := by rfl

@[simp] theorem finiteCollarFinSeven_numeral_1 {α : Type} (a0 a1 a2 a3 a4 a5 a6 : α) :
    finiteCollarFinSeven a0 a1 a2 a3 a4 a5 a6 1 = a1 := by rfl

@[simp] theorem finiteCollarFinSeven_apply_2 {α : Type} (a0 a1 a2 a3 a4 a5 a6 : α) {h : 2 < 7} :
    finiteCollarFinSeven a0 a1 a2 a3 a4 a5 a6 ⟨2, h⟩ = a2 := by rfl

@[simp] theorem finiteCollarFinSeven_numeral_2 {α : Type} (a0 a1 a2 a3 a4 a5 a6 : α) :
    finiteCollarFinSeven a0 a1 a2 a3 a4 a5 a6 2 = a2 := by rfl

@[simp] theorem finiteCollarFinSeven_apply_3 {α : Type} (a0 a1 a2 a3 a4 a5 a6 : α) {h : 3 < 7} :
    finiteCollarFinSeven a0 a1 a2 a3 a4 a5 a6 ⟨3, h⟩ = a3 := by rfl

@[simp] theorem finiteCollarFinSeven_numeral_3 {α : Type} (a0 a1 a2 a3 a4 a5 a6 : α) :
    finiteCollarFinSeven a0 a1 a2 a3 a4 a5 a6 3 = a3 := by rfl

@[simp] theorem finiteCollarFinSeven_apply_4 {α : Type} (a0 a1 a2 a3 a4 a5 a6 : α) {h : 4 < 7} :
    finiteCollarFinSeven a0 a1 a2 a3 a4 a5 a6 ⟨4, h⟩ = a4 := by rfl

@[simp] theorem finiteCollarFinSeven_numeral_4 {α : Type} (a0 a1 a2 a3 a4 a5 a6 : α) :
    finiteCollarFinSeven a0 a1 a2 a3 a4 a5 a6 4 = a4 := by rfl

@[simp] theorem finiteCollarFinSeven_apply_5 {α : Type} (a0 a1 a2 a3 a4 a5 a6 : α) {h : 5 < 7} :
    finiteCollarFinSeven a0 a1 a2 a3 a4 a5 a6 ⟨5, h⟩ = a5 := by rfl

@[simp] theorem finiteCollarFinSeven_numeral_5 {α : Type} (a0 a1 a2 a3 a4 a5 a6 : α) :
    finiteCollarFinSeven a0 a1 a2 a3 a4 a5 a6 5 = a5 := by rfl

@[simp] theorem finiteCollarFinSeven_apply_6 {α : Type} (a0 a1 a2 a3 a4 a5 a6 : α) {h : 6 < 7} :
    finiteCollarFinSeven a0 a1 a2 a3 a4 a5 a6 ⟨6, h⟩ = a6 := by rfl

@[simp] theorem finiteCollarFinSeven_numeral_6 {α : Type} (a0 a1 a2 a3 a4 a5 a6 : α) :
    finiteCollarFinSeven a0 a1 a2 a3 a4 a5 a6 6 = a6 := by rfl

@[simp] theorem finiteCollarFinNine_apply_0 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 : α) {h : 0 < 9} :
    finiteCollarFinNine a0 a1 a2 a3 a4 a5 a6 a7 a8 ⟨0, h⟩ = a0 := by rfl

@[simp] theorem finiteCollarFinNine_numeral_0 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 : α) :
    finiteCollarFinNine a0 a1 a2 a3 a4 a5 a6 a7 a8 0 = a0 := by rfl

@[simp] theorem finiteCollarFinNine_apply_1 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 : α) {h : 1 < 9} :
    finiteCollarFinNine a0 a1 a2 a3 a4 a5 a6 a7 a8 ⟨1, h⟩ = a1 := by rfl

@[simp] theorem finiteCollarFinNine_numeral_1 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 : α) :
    finiteCollarFinNine a0 a1 a2 a3 a4 a5 a6 a7 a8 1 = a1 := by rfl

@[simp] theorem finiteCollarFinNine_apply_2 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 : α) {h : 2 < 9} :
    finiteCollarFinNine a0 a1 a2 a3 a4 a5 a6 a7 a8 ⟨2, h⟩ = a2 := by rfl

@[simp] theorem finiteCollarFinNine_numeral_2 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 : α) :
    finiteCollarFinNine a0 a1 a2 a3 a4 a5 a6 a7 a8 2 = a2 := by rfl

@[simp] theorem finiteCollarFinNine_apply_3 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 : α) {h : 3 < 9} :
    finiteCollarFinNine a0 a1 a2 a3 a4 a5 a6 a7 a8 ⟨3, h⟩ = a3 := by rfl

@[simp] theorem finiteCollarFinNine_numeral_3 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 : α) :
    finiteCollarFinNine a0 a1 a2 a3 a4 a5 a6 a7 a8 3 = a3 := by rfl

@[simp] theorem finiteCollarFinNine_apply_4 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 : α) {h : 4 < 9} :
    finiteCollarFinNine a0 a1 a2 a3 a4 a5 a6 a7 a8 ⟨4, h⟩ = a4 := by rfl

@[simp] theorem finiteCollarFinNine_numeral_4 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 : α) :
    finiteCollarFinNine a0 a1 a2 a3 a4 a5 a6 a7 a8 4 = a4 := by rfl

@[simp] theorem finiteCollarFinNine_apply_5 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 : α) {h : 5 < 9} :
    finiteCollarFinNine a0 a1 a2 a3 a4 a5 a6 a7 a8 ⟨5, h⟩ = a5 := by rfl

@[simp] theorem finiteCollarFinNine_numeral_5 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 : α) :
    finiteCollarFinNine a0 a1 a2 a3 a4 a5 a6 a7 a8 5 = a5 := by rfl

@[simp] theorem finiteCollarFinNine_apply_6 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 : α) {h : 6 < 9} :
    finiteCollarFinNine a0 a1 a2 a3 a4 a5 a6 a7 a8 ⟨6, h⟩ = a6 := by rfl

@[simp] theorem finiteCollarFinNine_numeral_6 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 : α) :
    finiteCollarFinNine a0 a1 a2 a3 a4 a5 a6 a7 a8 6 = a6 := by rfl

@[simp] theorem finiteCollarFinNine_apply_7 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 : α) {h : 7 < 9} :
    finiteCollarFinNine a0 a1 a2 a3 a4 a5 a6 a7 a8 ⟨7, h⟩ = a7 := by rfl

@[simp] theorem finiteCollarFinNine_numeral_7 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 : α) :
    finiteCollarFinNine a0 a1 a2 a3 a4 a5 a6 a7 a8 7 = a7 := by rfl

@[simp] theorem finiteCollarFinNine_apply_8 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 : α) {h : 8 < 9} :
    finiteCollarFinNine a0 a1 a2 a3 a4 a5 a6 a7 a8 ⟨8, h⟩ = a8 := by rfl

@[simp] theorem finiteCollarFinNine_numeral_8 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 : α) :
    finiteCollarFinNine a0 a1 a2 a3 a4 a5 a6 a7 a8 8 = a8 := by rfl

@[simp] theorem finiteCollarFinSeventeen_apply_0 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : α) {h : 0 < 17} :
    finiteCollarFinSeventeen a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 ⟨0, h⟩ = a0 := by rfl

@[simp] theorem finiteCollarFinSeventeen_numeral_0 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : α) :
    finiteCollarFinSeventeen a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 0 = a0 := by rfl

@[simp] theorem finiteCollarFinSeventeen_apply_1 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : α) {h : 1 < 17} :
    finiteCollarFinSeventeen a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 ⟨1, h⟩ = a1 := by rfl

@[simp] theorem finiteCollarFinSeventeen_numeral_1 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : α) :
    finiteCollarFinSeventeen a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 1 = a1 := by rfl

@[simp] theorem finiteCollarFinSeventeen_apply_2 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : α) {h : 2 < 17} :
    finiteCollarFinSeventeen a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 ⟨2, h⟩ = a2 := by rfl

@[simp] theorem finiteCollarFinSeventeen_numeral_2 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : α) :
    finiteCollarFinSeventeen a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 2 = a2 := by rfl

@[simp] theorem finiteCollarFinSeventeen_apply_3 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : α) {h : 3 < 17} :
    finiteCollarFinSeventeen a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 ⟨3, h⟩ = a3 := by rfl

@[simp] theorem finiteCollarFinSeventeen_numeral_3 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : α) :
    finiteCollarFinSeventeen a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 3 = a3 := by rfl

@[simp] theorem finiteCollarFinSeventeen_apply_4 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : α) {h : 4 < 17} :
    finiteCollarFinSeventeen a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 ⟨4, h⟩ = a4 := by rfl

@[simp] theorem finiteCollarFinSeventeen_numeral_4 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : α) :
    finiteCollarFinSeventeen a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 4 = a4 := by rfl

@[simp] theorem finiteCollarFinSeventeen_apply_5 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : α) {h : 5 < 17} :
    finiteCollarFinSeventeen a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 ⟨5, h⟩ = a5 := by rfl

@[simp] theorem finiteCollarFinSeventeen_numeral_5 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : α) :
    finiteCollarFinSeventeen a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 5 = a5 := by rfl

@[simp] theorem finiteCollarFinSeventeen_apply_6 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : α) {h : 6 < 17} :
    finiteCollarFinSeventeen a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 ⟨6, h⟩ = a6 := by rfl

@[simp] theorem finiteCollarFinSeventeen_numeral_6 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : α) :
    finiteCollarFinSeventeen a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 6 = a6 := by rfl

@[simp] theorem finiteCollarFinSeventeen_apply_7 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : α) {h : 7 < 17} :
    finiteCollarFinSeventeen a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 ⟨7, h⟩ = a7 := by rfl

@[simp] theorem finiteCollarFinSeventeen_numeral_7 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : α) :
    finiteCollarFinSeventeen a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 7 = a7 := by rfl

@[simp] theorem finiteCollarFinSeventeen_apply_8 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : α) {h : 8 < 17} :
    finiteCollarFinSeventeen a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 ⟨8, h⟩ = a8 := by rfl

@[simp] theorem finiteCollarFinSeventeen_numeral_8 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : α) :
    finiteCollarFinSeventeen a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 8 = a8 := by rfl

@[simp] theorem finiteCollarFinSeventeen_apply_9 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : α) {h : 9 < 17} :
    finiteCollarFinSeventeen a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 ⟨9, h⟩ = a9 := by rfl

@[simp] theorem finiteCollarFinSeventeen_numeral_9 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : α) :
    finiteCollarFinSeventeen a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 9 = a9 := by rfl

@[simp] theorem finiteCollarFinSeventeen_apply_10 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : α) {h : 10 < 17} :
    finiteCollarFinSeventeen a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 ⟨10, h⟩ = a10 := by rfl

@[simp] theorem finiteCollarFinSeventeen_numeral_10 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : α) :
    finiteCollarFinSeventeen a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 10 = a10 := by rfl

@[simp] theorem finiteCollarFinSeventeen_apply_11 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : α) {h : 11 < 17} :
    finiteCollarFinSeventeen a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 ⟨11, h⟩ = a11 := by rfl

@[simp] theorem finiteCollarFinSeventeen_numeral_11 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : α) :
    finiteCollarFinSeventeen a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 11 = a11 := by rfl

@[simp] theorem finiteCollarFinSeventeen_apply_12 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : α) {h : 12 < 17} :
    finiteCollarFinSeventeen a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 ⟨12, h⟩ = a12 := by rfl

@[simp] theorem finiteCollarFinSeventeen_numeral_12 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : α) :
    finiteCollarFinSeventeen a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 12 = a12 := by rfl

@[simp] theorem finiteCollarFinSeventeen_apply_13 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : α) {h : 13 < 17} :
    finiteCollarFinSeventeen a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 ⟨13, h⟩ = a13 := by rfl

@[simp] theorem finiteCollarFinSeventeen_numeral_13 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : α) :
    finiteCollarFinSeventeen a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 13 = a13 := by rfl

@[simp] theorem finiteCollarFinSeventeen_apply_14 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : α) {h : 14 < 17} :
    finiteCollarFinSeventeen a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 ⟨14, h⟩ = a14 := by rfl

@[simp] theorem finiteCollarFinSeventeen_numeral_14 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : α) :
    finiteCollarFinSeventeen a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 14 = a14 := by rfl

@[simp] theorem finiteCollarFinSeventeen_apply_15 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : α) {h : 15 < 17} :
    finiteCollarFinSeventeen a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 ⟨15, h⟩ = a15 := by rfl

@[simp] theorem finiteCollarFinSeventeen_numeral_15 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : α) :
    finiteCollarFinSeventeen a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 15 = a15 := by rfl

@[simp] theorem finiteCollarFinSeventeen_apply_16 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : α) {h : 16 < 17} :
    finiteCollarFinSeventeen a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 ⟨16, h⟩ = a16 := by rfl

@[simp] theorem finiteCollarFinSeventeen_numeral_16 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : α) :
    finiteCollarFinSeventeen a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 16 = a16 := by rfl

def symmetricLargeEndpointBernsteinSlice0 : Fin 9 -> Fin 7 -> ℚ≥0 :=
  fun j k => finiteCollarFinNine (finiteCollarFinSeven (1769) (1769) (1769) (1769) (1769) (1769) (1769)) (finiteCollarFinSeven (1769) (1769) (1769) (1769) (1769) (1769) (1769)) (finiteCollarFinSeven (1769) (1769) (1769) (1769) (1769) (1769) (1769)) (finiteCollarFinSeven (1769) (1769) (1769) (1769) (1769) (1769) (1769)) (finiteCollarFinSeven (1769) (1769) (1769) (1769) (1769) (1769) (1769)) (finiteCollarFinSeven (1769) (1769) (1769) (1769) (1769) (1769) (1769)) (finiteCollarFinSeven (1769) (1769) (1769) (1769) (1769) (1769) (1769)) (finiteCollarFinSeven (1769) (1769) (1769) (1769) (1769) (1769) (1769)) (finiteCollarFinSeven (1769) (1769) (1769) (1769) (1769) (1769) (1769)) j k

def symmetricLargeEndpointBernsteinSlice1 : Fin 9 -> Fin 7 -> ℚ≥0 :=
  fun j k => finiteCollarFinNine (finiteCollarFinSeven (1625) ((4763 / 3)) ((4651 / 3)) (1513) ((4427 / 3)) ((4315 / 3)) (1401)) (finiteCollarFinSeven ((8111 / 5)) ((47539 / 30)) ((23206 / 15)) ((3019 / 2)) ((22079 / 15)) ((43031 / 30)) ((6984 / 5))) (finiteCollarFinSeven ((8097 / 5)) ((7908 / 5)) ((7719 / 5)) (1506) ((7341 / 5)) ((7152 / 5)) ((6963 / 5))) (finiteCollarFinSeven ((8083 / 5)) ((47357 / 30)) ((23108 / 15)) ((3005 / 2)) ((21967 / 15)) ((42793 / 30)) ((6942 / 5))) (finiteCollarFinSeven ((8069 / 5)) ((23633 / 15)) ((23059 / 15)) (1499) ((21911 / 15)) ((21337 / 15)) ((6921 / 5))) (finiteCollarFinSeven (1611) ((3145 / 2)) (1534) ((2991 / 2)) (1457) ((2837 / 2)) (1380)) (finiteCollarFinSeven ((8041 / 5)) ((23542 / 15)) ((22961 / 15)) (1492) ((21799 / 15)) ((21218 / 15)) ((6879 / 5))) (finiteCollarFinSeven ((8027 / 5)) ((46993 / 30)) ((22912 / 15)) ((2977 / 2)) ((21743 / 15)) ((42317 / 30)) ((6858 / 5))) (finiteCollarFinSeven ((8013 / 5)) ((7817 / 5)) ((7621 / 5)) (1485) ((7229 / 5)) ((7033 / 5)) ((6837 / 5))) j k

def symmetricLargeEndpointBernsteinSlice2 : Fin 9 -> Fin 7 -> ℚ≥0 :=
  fun j k => finiteCollarFinNine (finiteCollarFinSeven (1489) ((21319 / 15)) ((101627 / 75)) ((32257 / 25)) ((92027 / 75)) ((17479 / 15)) (1105)) (finiteCollarFinSeven ((22258 / 15)) ((318562 / 225)) ((1517978 / 1125)) ((481618 / 375)) ((1373438 / 1125)) ((260746 / 225)) ((82382 / 75))) (finiteCollarFinSeven ((554528 / 375)) ((7404629 / 5250)) ((11756613 / 8750)) ((16778521 / 13125)) ((15942377 / 13125)) ((403373 / 350)) ((5732341 / 5250))) (finiteCollarFinSeven ((184203 / 125)) ((7376197 / 5250)) ((35120507 / 26250)) ((5566866 / 4375)) ((15861526 / 13125)) ((1203443 / 1050)) ((1899351 / 1750))) (finiteCollarFinSeven ((550693 / 375)) ((11021726 / 7875)) ((52457236 / 39375)) ((16622861 / 13125)) ((47342671 / 39375)) ((359036 / 315)) ((2831938 / 2625))) (finiteCollarFinSeven ((109756 / 75)) ((243983 / 175)) ((3482279 / 2625)) ((3309062 / 2625)) ((1046698 / 875)) ((23803 / 21)) ((562981 / 525))) (finiteCollarFinSeven ((36458 / 25)) ((486081 / 350)) ((2311627 / 1750)) ((1097863 / 875)) ((1041351 / 875)) ((394511 / 350)) ((373057 / 350))) (finiteCollarFinSeven ((544963 / 375)) ((3112711 / 2250)) ((14797001 / 11250)) ((2341538 / 1875)) ((6660118 / 5625)) ((504401 / 450)) ((794573 / 750))) (finiteCollarFinSeven ((543059 / 375)) ((516773 / 375)) ((2455613 / 1875)) ((2330539 / 1875)) ((2208643 / 1875)) ((83597 / 75)) ((394877 / 375))) j k

def symmetricLargeEndpointBernsteinSlice3 : Fin 9 -> Fin 7 -> ℚ≥0 :=
  fun j k => finiteCollarFinNine (finiteCollarFinSeven ((95259 / 70)) ((19034 / 15)) ((49603 / 42)) ((191981 / 175)) ((1067729 / 1050)) ((98752 / 105)) ((12149 / 14))) (finiteCollarFinSeven ((7581293 / 5600)) ((10597829 / 8400)) ((32859387 / 28000)) ((1089429 / 1000)) ((84772943 / 84000)) ((2611797 / 2800)) ((4816531 / 5600))) (finiteCollarFinSeven ((4713743 / 3500)) ((368789489 / 294000)) ((34283537 / 29400)) ((530111271 / 490000)) ((92018242 / 91875)) ((271984913 / 294000)) ((41770181 / 49000))) (finiteCollarFinSeven ((328247817 / 245000)) ((7333256171 / 5880000)) ((5677606667 / 4900000)) ((10528398787 / 9800000)) ((7305582703 / 7350000)) ((1798294949 / 1960000)) ((827961917 / 980000))) (finiteCollarFinSeven ((326538983 / 245000)) ((86796181 / 70000)) ((302220209 / 262500)) ((2613730857 / 2450000)) ((1208333617 / 1225000)) ((1337583157 / 1470000)) ((25642739 / 30625))) (finiteCollarFinSeven ((259868401 / 196000)) ((724865861 / 588000)) ((3363260527 / 2940000)) ((1038179847 / 980000)) ((411126601 / 420000)) ((530604077 / 588000)) ((162644129 / 196000))) (finiteCollarFinSeven ((64627473 / 49000)) ((60054951 / 49000)) ((835436591 / 735000)) ((32215697 / 30625)) ((237990777 / 245000)) ((131550211 / 147000)) ((40296037 / 49000))) (finiteCollarFinSeven ((18368261 / 14000)) ((204705299 / 168000)) ((474331951 / 420000)) ((292474179 / 280000)) ((12651829 / 13125)) ((149092423 / 168000)) ((22819079 / 28000))) (finiteCollarFinSeven ((22839793 / 17500)) ((42398407 / 35000)) ((24546073 / 21875)) ((25929891 / 25000)) ((83697827 / 87500)) ((30801899 / 35000)) ((7066621 / 8750))) j k

def symmetricLargeEndpointBernsteinSlice4 : Fin 9 -> Fin 7 -> ℚ≥0 :=
  fun j k => finiteCollarFinNine (finiteCollarFinSeven ((564358 / 455)) ((616877 / 546)) ((7005139 / 6825)) ((4230657 / 4550)) ((5731616 / 6825)) ((98289 / 130)) ((61731 / 91))) (finiteCollarFinSeven ((89674033 / 72800)) ((81619693 / 72800)) ((222270911 / 218400)) ((67064721 / 72800)) ((907831943 / 1092000)) ((163326127 / 218400)) ((536311 / 800))) (finiteCollarFinSeven ((1558439661 / 1274000)) ((8504221841 / 7644000)) ((4821016121 / 4777500)) ((1661084031 / 1820000)) ((15726860141 / 19110000)) ((5653977677 / 7644000)) ((422005833 / 637000))) (finiteCollarFinSeven ((30952690449 / 25480000)) ((86551169 / 78400)) ((5098790429 / 5096000)) ((115196219001 / 127400000)) ((44479774601 / 54600000)) ((55920795023 / 76440000)) ((16680850769 / 25480000))) (finiteCollarFinSeven ((24013750529 / 19906250)) ((174450373453 / 159250000)) ((169266957053 / 170625000)) ((713276463007 / 796250000)) ((481569838333 / 597187500)) ((4608930449 / 6370000)) ((1471727197 / 2275000))) (finiteCollarFinSeven ((19077200841 / 15925000)) ((2163764958 / 1990625)) ((117477283373 / 119437500)) ((70662430841 / 79625000)) ((9079639421 / 11375000)) ((683735677 / 955500)) ((508990681 / 796250))) (finiteCollarFinSeven ((37888062371 / 31850000)) ((206111406779 / 191100000)) ((116474113619 / 119437500)) ((280007867067 / 318500000)) ((9678584789 / 12250000)) ((216383311 / 305760)) ((2011738667 / 3185000))) (finiteCollarFinSeven ((21498845553 / 18200000)) ((19477174237 / 18200000)) ((87982730181 / 91000000)) ((79252834753 / 91000000)) ((213494599103 / 273000000)) ((1528515791 / 2184000)) ((2271707757 / 3640000))) (finiteCollarFinSeven ((333563844 / 284375)) ((7247077609 / 6825000)) ((16355273621 / 17062500)) ((9813599737 / 11375000)) ((6603516173 / 8531250)) ((134962999 / 195000)) ((140284141 / 227500))) j k

def symmetricLargeEndpointBernsteinSlice5 : Fin 9 -> Fin 7 -> ℚ≥0 :=
  fun j k => finiteCollarFinNine (finiteCollarFinSeven ((307756 / 273)) ((1643015 / 1638)) ((647433 / 728)) ((1319653 / 1680)) ((565927 / 819)) ((440603 / 728)) ((384113 / 728))) (finiteCollarFinSeven ((78105305 / 69888)) ((46286091 / 46592)) ((5490743 / 6240)) ((904377627 / 1164800)) ((275107453 / 403200)) ((19256639 / 32256)) ((90836929 / 174720))) (finiteCollarFinSeven ((6775063927 / 6115200)) ((10314185237 / 10483200)) ((17746339207 / 20384000)) ((31286338709 / 40768000)) ((2376859523 / 3528000)) ((4801308983 / 8153600)) ((6265233847 / 12230400))) (finiteCollarFinSeven ((6888494587 / 6272000)) ((238343850863 / 244608000)) ((3160413006031 / 3669120000)) ((185537514287 / 244608000)) ((116224687567 / 174720000)) ((426215001773 / 733824000)) ((123460660633 / 244608000))) (finiteCollarFinSeven ((5944524713 / 5460000)) ((1475252967857 / 1528800000)) ((488557953757 / 573300000)) ((5730549821461 / 7644000000)) ((470669663621 / 716625000)) ((2627371784731 / 4586400000)) ((47515397291 / 95550000))) (finiteCollarFinSeven ((6599818902059 / 6115200000)) ((3506311583083 / 3669120000)) ((8592813701393 / 10192000000)) ((7551588314659 / 10192000000)) ((8497363883131 / 13104000000)) ((1151696201359 / 2038400000)) ((2996017834687 / 6115200000))) (finiteCollarFinSeven ((467295321461 / 436800000)) ((66774419573 / 70560000)) ((38254216000711 / 45864000000)) ((1281471341 / 1750000)) ((29362691883841 / 45864000000)) ((2555673871819 / 4586400000)) ((1475803981381 / 3057600000))) (finiteCollarFinSeven ((5514296839 / 5200000)) ((27289527817 / 29120000)) ((2703162627509 / 3276000000)) ((1580534812183 / 2184000000)) ((517653207031 / 819000000)) ((240041921263 / 436800000)) ((103848217049 / 218400000))) (finiteCollarFinSeven ((38261031303 / 36400000)) ((233855929 / 252000)) ((21223254849 / 26000000)) ((16270540513 / 22750000)) ((1022085827387 / 1638000000)) ((379366837 / 700000)) ((17050229099 / 36400000))) j k

def symmetricLargeEndpointBernsteinSlice6 : Fin 9 -> Fin 7 -> ℚ≥0 :=
  fun j k => finiteCollarFinNine (finiteCollarFinSeven ((1699803 / 1664)) ((113760445 / 128128)) ((210903703 / 274560)) ((423662573 / 640640)) ((797389 / 1408)) ((185360207 / 384384)) ((52286639 / 128128))) (finiteCollarFinSeven ((5181100623 / 5125120)) ((1927675093 / 2196480)) ((1494927299 / 1971200)) ((16710932393 / 25625600)) ((42879996793 / 76876800)) ((2431133737 / 5125120)) ((2054721219 / 5125120))) (finiteCollarFinSeven ((358906045567 / 358758400)) ((62242328013 / 71751680)) ((4029141136729 / 5381376000)) ((9227748149 / 14350336)) ((2956172378977 / 5381376000)) ((502186479163 / 1076275200)) ((141297312391 / 358758400))) (finiteCollarFinSeven ((177582192197 / 179379200)) ((769007845953 / 896896000)) ((3314730633911 / 4484480000)) ((1421703829097 / 2242240000)) ((7278330025327 / 13453440000)) ((1234880778473 / 2690688000)) ((69401276151 / 179379200))) (finiteCollarFinSeven ((844836326969 / 862400000)) ((57005224166741 / 67267200000)) ((2045184258991 / 2802800000)) ((400516793357 / 640640000)) ((89596005271313 / 168168000000)) ((4337804861699 / 9609600000)) ((2130401448107 / 5605600000))) (finiteCollarFinSeven ((12420302877797 / 12812800000)) ((45072837200063 / 53813760000)) ((74545530654299 / 103488000000)) ((276429631812519 / 448448000000)) ((705846602991241 / 1345344000000)) ((119457638984063 / 269068800000)) ((267852453577 / 717516800))) (finiteCollarFinSeven ((215071214011449 / 224224000000)) ((39773580328423 / 48048000000)) ((1195785514671719 / 1681680000000)) ((52412294679981 / 86240000000)) ((579222573871171 / 1121120000000)) ((470693246517 / 1078000000)) ((790526763843 / 2156000000))) (finiteCollarFinSeven ((8685922196409 / 9152000000)) ((22461664998067 / 27456000000)) ((674497750054321 / 960960000000)) ((191931569710471 / 320320000000)) ((488877083579761 / 960960000000)) ((82528838297821 / 192192000000)) ((23070978081519 / 64064000000))) (finiteCollarFinSeven ((117498240931 / 125125000)) ((9711643614611 / 12012000000)) ((83222864878193 / 120120000000)) ((23652676052813 / 40040000000)) ((30086050004839 / 60060000000)) ((195094972189 / 462000000)) ((2832303749897 / 8008000000))) j k

def symmetricLargeEndpointBernsteinSlice7 : Fin 9 -> Fin 7 -> ℚ≥0 :=
  fun j k => finiteCollarFinNine (finiteCollarFinSeven ((1535421 / 1664)) ((860392571 / 1098240)) ((1815644599 / 2745600)) ((1015347139 / 1830400)) ((317235067 / 686400)) ((419791103 / 1098240)) ((11479355 / 36608))) (finiteCollarFinSeven ((2426916151 / 2662400)) ((1131709819 / 1464320)) ((26016548023 / 39936000)) ((19976734053 / 36608000)) ((199444471439 / 439296000)) ((8235532049 / 21964800)) ((8994602167 / 29286400))) (finiteCollarFinSeven ((83910234901 / 93184000)) ((31259192121 / 41000960)) ((18794344029 / 29286400)) ((2751160902407 / 5125120000)) ((527459703877 / 1182720000)) ((45236307191 / 123002880)) ((5605789913 / 18636800))) (finiteCollarFinSeven ((1139710331141 / 1281280000)) ((23126424825461 / 30750720000)) ((48597843012247 / 76876800000)) ((2460198625523 / 4659200000)) ((5612748358699 / 12812800000)) ((1584584340319 / 4392960000)) ((215672941573 / 732160000))) (finiteCollarFinSeven ((112578636746677 / 128128000000)) ((142574798393581 / 192192000000)) ((398915211844659 / 640640000000)) ((41592307785789 / 80080000000)) ((275645667866029 / 640640000000)) ((22664020976161 / 64064000000)) ((3360002188033 / 11648000000))) (finiteCollarFinSeven ((8553792357681 / 9856000000)) ((3461691132391 / 4730880000)) ((90675003445907 / 147840000000)) ((14385828495979 / 28160000000)) ((162438608492233 / 384384000000)) ((106689410312167 / 307507200000)) ((7238269832847 / 25625600000))) (finiteCollarFinSeven ((1098329417490489 / 1281280000000)) ((17071898748167 / 23654400000)) ((5805159303445193 / 9609600000000)) ((1287575041987599 / 2562560000000)) ((7976771825666909 / 19219200000000)) ((79262645189447 / 232960000000)) ((3407356641483 / 12320000000))) (finiteCollarFinSeven ((774853408106247 / 915200000000)) ((977203823688253 / 1372800000000)) ((2722651574002933 / 4576000000000)) ((1130664286398887 / 2288000000000)) ((508692385473319 / 1248000000000)) ((458029512383837 / 1372800000000)) ((247823400957901 / 915200000000))) (finiteCollarFinSeven ((95659664344737 / 114400000000)) ((963779207262899 / 1372800000000)) ((2011103650021393 / 3432000000000)) ((1111976351172571 / 2288000000000)) ((343445179712587 / 858000000000)) ((40829805523381 / 124800000000)) ((60656117844017 / 228800000000))) j k

def symmetricLargeEndpointBernsteinSlice8 : Fin 9 -> Fin 7 -> ℚ≥0 :=
  fun j k => finiteCollarFinNine (finiteCollarFinSeven ((5183603 / 6240)) ((56750131 / 82368)) ((7009194823 / 12355200)) ((1908745493 / 4118400)) ((257676091 / 686400)) ((8457653 / 28080)) ((196936703 / 823680))) (finiteCollarFinSeven ((1799331671 / 2196480)) ((16761730511 / 24710400)) ((7066276399 / 12672000)) ((74925279179 / 164736000)) ((181764438839 / 494208000)) ((4852910609 / 16473600)) ((7690694647 / 32947200))) (finiteCollarFinSeven ((75273710157 / 93184000)) ((2640287448731 / 3953664000)) ((1944719830331 / 3548160000)) ((20586696449047 / 46126080000)) ((5539925908921 / 15375360000)) ((26846575757 / 93184000)) ((2102172428987 / 9225216000))) (finiteCollarFinSeven ((18370357236487 / 23063040000)) ((252703149253 / 384384000)) ((14335334534929 / 26611200000)) ((50501774083109 / 115315200000)) ((122107663195277 / 345945600000)) ((749752850117 / 2661120000)) ((732858645017 / 3294720000))) (finiteCollarFinSeven ((8233319503369 / 10483200000)) ((3914104697449 / 6048000000)) ((4578905729684107 / 8648640000000)) ((23823346384097 / 55440000000)) ((2990308625496877 / 8648640000000)) ((34039366381223 / 123552000000)) ((125179346413193 / 576576000000))) (finiteCollarFinSeven ((127564705518443 / 164736000000)) ((678112406943493 / 1064448000000)) ((18000021750374809 / 34594560000000)) ((9723773887439543 / 23063040000000)) ((1464520455591617 / 4324320000000)) ((138065511118867 / 512512000000)) ((488687126192437 / 2306304000000))) (finiteCollarFinSeven ((17607603381167567 / 23063040000000)) ((43386317189369741 / 69189120000000)) ((16080973958795119 / 31449600000000)) ((9540094602054923 / 23063040000000)) ((16393543755936767 / 49420800000000)) ((18223821326430053 / 69189120000000)) ((4769053772561203 / 23063040000000))) (finiteCollarFinSeven ((12399225240590291 / 16473600000000)) ((15251533873372627 / 24710400000000)) ((124162230865281733 / 247104000000000)) ((8356633240372159 / 20592000000000)) ((6175337034394753 / 19008000000000)) ((6363153681051221 / 24710400000000)) ((3324052351670123 / 16473600000000))) (finiteCollarFinSeven ((15279440445489731 / 20592000000000)) ((12509269350237919 / 20592000000000)) ((152507909463334081 / 308880000000000)) ((3153067765023787 / 7920000000000)) ((98276705047446661 / 308880000000000)) ((3110308300521569 / 12355200000000)) ((270278724677977 / 1372800000000))) j k

def symmetricLargeEndpointBernsteinSlice9 : Fin 9 -> Fin 7 -> ℚ≥0 :=
  fun j k => finiteCollarFinNine (finiteCollarFinSeven ((119231 / 160)) ((5023531 / 8320)) ((133123841 / 274560)) ((88219643 / 228800)) ((13879787 / 45760)) ((12942817 / 54912)) ((16525413 / 91520))) (finiteCollarFinSeven ((214830125 / 292864)) ((130305613 / 219648)) ((278521984953 / 585728000)) ((221074892827 / 585728000)) ((86789088619 / 292864000)) ((40383589651 / 175718400)) ((143911573 / 819200))) (finiteCollarFinSeven ((740116738267 / 1025024000)) ((28677353710399 / 49201152000)) ((57358929317147 / 123002880000)) ((6059081531861 / 16400384000)) ((508732509931 / 1757184000)) ((3674776628421 / 16400384000)) ((1401360473003 / 8200192000))) (finiteCollarFinSeven ((58277927420217 / 82001920000)) ((93912500902999 / 164003840000)) ((187490451219263 / 410009600000)) ((74131196295861 / 205004800000)) ((31625560547159 / 111820800000)) ((35824698217617 / 164003840000)) ((247831540731 / 1490944000))) (finiteCollarFinSeven ((130359312110487 / 186368000000)) ((1729847246947511 / 3075072000000)) ((1253498992272911 / 2795520000000)) ((453460800117961 / 1281280000000)) ((8495404818082727 / 30750720000000)) ((654782335824433 / 3075072000000)) ((331418463717239 / 2050048000000))) (finiteCollarFinSeven ((102635902428901 / 149094400000)) ((4531446751736991 / 8200192000000)) ((54079114349369429 / 123002880000000)) ((1775140154997579 / 5125120000000)) ((948327673329611 / 3514368000000)) ((1021152954504967 / 4920115200000)) ((1289142032606999 / 8200192000000))) (finiteCollarFinSeven ((27776386148930449 / 41000960000000)) ((1589704434966451 / 2928640000000)) ((37873099305236711 / 87859200000000)) ((34743165209590979 / 102502400000000)) ((377824647891431 / 1433600000000)) ((4146801783934521 / 20500480000000)) ((6267294138354563 / 41000960000000))) (finiteCollarFinSeven ((244049434757543 / 366080000000)) ((187375209273515357 / 351436800000000)) ((123769906428008523 / 292864000000000)) ((194272593877467893 / 585728000000000)) ((113067762882115429 / 439296000000000)) ((69277015766561609 / 351436800000000)) ((1740864937710209 / 11714560000000))) (finiteCollarFinSeven ((2183139127217329 / 3328000000000)) ((115022665331010979 / 219648000000000)) ((11375427177119207 / 27456000000000)) ((118807773567312483 / 366080000000000)) ((138017973073719283 / 549120000000000)) ((42191009966104247 / 219648000000000)) ((105764600326843 / 732160000000))) j k

def symmetricLargeEndpointBernsteinSlice10 : Fin 9 -> Fin 7 -> ℚ≥0 :=
  fun j k => finiteCollarFinNine (finiteCollarFinSeven ((3878405 / 5824)) ((7236611 / 13728)) ((264413189 / 640640)) ((3146645 / 9856)) ((3657596 / 15015)) ((11718177 / 64064)) ((1569025 / 11648))) (finiteCollarFinSeven ((3353597911 / 5125120)) ((1324514869 / 2562560)) ((496733863597 / 1230028800)) ((1404464183 / 4505600)) ((48649215917 / 205004800)) ((4372982113 / 24600576)) ((2140946809 / 16400384))) (finiteCollarFinSeven ((131800898319 / 205004800)) ((5817856465611 / 11480268800)) ((136079788886399 / 344408064000)) ((17468670553121 / 57401344000)) ((39806851409867 / 172204032000)) ((5948946104119 / 34440806400)) ((2904236806851 / 22960537600))) (finiteCollarFinSeven ((7251466547251 / 11480268800)) ((20741088351583 / 41746432000)) ((387909341789 / 1003520000)) ((682131112050203 / 2296053760000)) ((1978175819857 / 8785920000)) ((77065416452201 / 459210752000)) ((7033838759161 / 57401344000))) (finiteCollarFinSeven ((63606158564589 / 102502400000)) ((599103060149291 / 1230028800000)) ((678315739045647 / 1793792000000)) ((8323262603083587 / 28700672000000)) ((4720126830266807 / 21525504000000)) ((3133347292109 / 19219200000)) ((170322664755223 / 1435033600000))) (finiteCollarFinSeven ((636191065222957 / 1043660800000)) ((4385054390959111 / 9184215040000)) ((25479451709013271 / 68881612800000)) ((64992982106684013 / 229605376000000)) ((334296878059481 / 1565491200000)) ((7272010080913999 / 45921075200000)) ((2639060598948419 / 22960537600000))) (finiteCollarFinSeven ((137481685220623911 / 229605376000000)) ((322370494834240003 / 688816128000000)) ((1246114719998036401 / 3444080640000000)) ((317165489296862553 / 1148026880000000)) ((238711208951842131 / 1148026880000000)) ((105939221269281707 / 688816128000000)) ((25551731391210799 / 229605376000000))) (finiteCollarFinSeven ((674507422056473 / 1146880000000)) ((56423288689565657 / 123002880000000)) ((290186551762366937 / 820019200000000)) ((110546075866662881 / 410009600000000)) ((498037259355107341 / 2460057600000000)) ((9185228711057779 / 61501440000000)) ((1606133328743667 / 14909440000000))) (finiteCollarFinSeven ((118415871274224247 / 205004800000000)) ((92165868305860047 / 205004800000000)) ((16629045845441873 / 48048000000000)) ((12258616437650173 / 46592000000000)) ((202023606513817713 / 1025024000000000)) ((29727498923164641 / 205004800000000)) ((117436397378917 / 1126400000000))) j k

def symmetricLargeEndpointBernsteinSlice11 : Fin 9 -> Fin 7 -> ℚ≥0 :=
  fun j k => finiteCollarFinNine (finiteCollarFinSeven ((3451691 / 5824)) ((10678093 / 23296)) ((18334945 / 52416)) ((91888183 / 349440)) ((16969931 / 87360)) ((4207795 / 29952)) ((1727293 / 17472))) (finiteCollarFinSeven ((3250000387 / 5591040)) ((1880646967 / 4193280)) ((229083001103 / 670924800)) ((11452656619 / 44728320)) ((21095094571 / 111820800)) ((702011291 / 5160960)) ((121872965 / 1277952))) (finiteCollarFinSeven ((223114819211 / 391372800)) ((8243170274219 / 18785894400)) ((3478145466919 / 10436608000)) ((7805500389593 / 31309824000)) ((955931383751 / 5218304000)) ((117797018531 / 894566400)) ((575906960491 / 6261964800))) (finiteCollarFinSeven ((17503779971309 / 31309824000)) ((17920838031251 / 41746432000)) ((6266867808373 / 19267584000)) ((405279804210511 / 1669857280000)) ((668256601910231 / 3757178880000)) ((191545666626871 / 1502871552000)) ((11104667739257 / 125239296000))) (finiteCollarFinSeven ((429093118355011 / 782745600000)) ((1577773376454707 / 3757178880000)) ((7453582831990621 / 23482368000000)) ((14794484897374669 / 62619648000000)) ((901029204455351 / 5218304000000)) ((115850788264949 / 939294720000)) ((53514052427327 / 626196480000))) (finiteCollarFinSeven ((2243861242303787 / 4174643200000)) ((30866352579970279 / 75143577600000)) ((38790751475076721 / 125239296000000)) ((3600067921378291 / 15654912000000)) ((7871399734092061 / 46964736000000)) ((51240408817739 / 429391872000)) ((158650004527079 / 1926758400000))) (finiteCollarFinSeven ((515606982826381 / 978432000000)) ((301899603257334301 / 751435776000000)) ((567737689751596061 / 1878589440000000)) ((280303026591618073 / 1252392960000000)) ((30557891555311139 / 187858944000000)) ((4130522336555557 / 35782656000000)) ((9932678321977469 / 125239296000000))) (finiteCollarFinSeven ((7702408148360651 / 14909440000000)) ((843602569285224137 / 2146959360000000)) ((175844482301002363 / 596377600000000)) ((779367210480382177 / 3578265600000000)) ((47068827107012211 / 298188800000000)) ((26631531723608237 / 238551040000000)) ((3903589319110873 / 51118080000000))) (finiteCollarFinSeven ((134828235849019 / 266240000000)) ((515616838695794813 / 1341849600000000)) ((17231278609998359 / 59904000000000)) ((157992887804327963 / 745472000000000)) ((1019396691441523 / 6656000000000)) ((28969202622002197 / 268369920000000)) ((2568444194929 / 34944000000))) j k

def symmetricLargeEndpointBernsteinSlice12 : Fin 9 -> Fin 7 -> ℚ≥0 :=
  fun j k => finiteCollarFinNine (finiteCollarFinSeven ((1529163 / 2912)) ((34666127 / 87360)) ((6608683 / 22400)) ((4822331 / 22400)) ((2683573 / 17472)) ((775109 / 7280)) ((826081 / 11648))) (finiteCollarFinSeven ((1197612823 / 2329600)) ((225640957 / 582400)) ((764833601 / 2662400)) ((19477880601 / 93184000)) ((20778519967 / 139776000)) ((573924493 / 5591040)) ((253521077 / 3727360))) (finiteCollarFinSeven ((13130080189 / 26091520)) ((140981810149 / 372736000)) ((21892673141393 / 78274560000)) ((2647331203381 / 13045760000)) ((375333910463 / 2609152000)) ((154890922103 / 1565491200)) ((3738849799 / 57344000))) (finiteCollarFinSeven ((6425845240019 / 13045760000)) ((16514686822847 / 44728320000)) ((426255750127651 / 1565491200000)) ((411161664931853 / 2087321600000)) ((217885417675067 / 1565491200000)) ((59700311436529 / 626196480000)) ((3259880725629 / 52183040000))) (finiteCollarFinSeven ((39306359395453 / 81536000000)) ((940315300717077 / 2609152000000)) ((319171787437429 / 1204224000000)) ((1995314444608379 / 10436608000000)) ((3512821398701411 / 26091520000000)) ((1797171322979 / 19568640000)) ((11149087005269 / 186368000000))) (finiteCollarFinSeven ((2461810905592743 / 5218304000000)) ((22025762955110731 / 62619648000000)) ((13461686476713081 / 52183040000000)) ((851141058911053 / 4587520000000)) ((13589781673865261 / 104366080000000)) ((2215281762143483 / 25047859200000)) ((170732291749989 / 2981888000000))) (finiteCollarFinSeven ((12044690060370839 / 26091520000000)) ((16534579447786273 / 48168960000000)) ((786064155497042683 / 3130982400000000)) ((187886614225673003 / 1043660800000000)) ((5054170569164541 / 40140800000000)) ((53316208986239677 / 626196480000000)) ((11431870233669287 / 208732160000000))) (finiteCollarFinSeven ((33671093968361303 / 74547200000000)) ((599284153234527769 / 1789132800000000)) ((52035699730486697 / 212992000000000)) ((520811254192825033 / 2981888000000000)) ((13611578855717957 / 111820800000000)) ((29320136076004933 / 357826560000000)) ((15611885361514259 / 298188800000000))) (finiteCollarFinSeven ((82354104141253939 / 186368000000000)) ((3045468600831273 / 9318400000000)) ((2658116148816544139 / 11182080000000000)) ((39469435291354613 / 232960000000000)) ((657822300293488549 / 5591040000000000)) ((14691202337291211 / 186368000000000)) ((5326599965011777 / 106496000000000))) j k

def symmetricLargeEndpointBernsteinSlice13 : Fin 9 -> Fin 7 -> ℚ≥0 :=
  fun j k => finiteCollarFinNine (finiteCollarFinSeven ((74087 / 160)) ((4595071 / 13440)) ((792011 / 3200)) ((980117 / 5600)) ((115369 / 960)) ((1065437 / 13440)) ((220391 / 4480))) (finiteCollarFinSeven ((162158233 / 358400)) ((6394859 / 19200)) ((4135111373 / 17203200)) ((4857304433 / 28672000)) ((4983168467 / 43008000)) ((654002809 / 8601600)) ((268390769 / 5734400))) (finiteCollarFinSeven ((22180365093 / 50176000)) ((781370340701 / 2408448000)) ((58558151261 / 250880000)) ((658111743907 / 4014080000)) ((168113696923 / 1505280000)) ((175558351237 / 2408448000)) ((127564509 / 2867200))) (finiteCollarFinSeven ((346691035023 / 802816000)) ((3805127980247 / 12042240000)) ((18193911001381 / 80281600000)) ((10188787133277 / 64225280000)) ((8640083063981 / 80281600000)) ((6729263695751 / 96337920000)) ((339221190263 / 8028160000))) (finiteCollarFinSeven ((8466198402519 / 20070400000)) ((370564098817379 / 1204224000000)) ((264941610042929 / 1204224000000)) ((308034665853967 / 2007040000000)) ((624276763209263 / 6021120000000)) ((6713888201623 / 100352000000)) ((8046231798221 / 200704000000))) (finiteCollarFinSeven ((330754467371011 / 802816000000)) ((721669592454499 / 2408448000000)) ((5878245892586419 / 27525120000000)) ((38138041150231369 / 256901120000000)) ((6413288754493833 / 64225280000000)) ((2468104708787227 / 38535168000000)) ((97614713416123 / 2569011200000))) (finiteCollarFinSeven ((1615042805720107 / 4014080000000)) ((56211308414819363 / 192675840000000)) ((33279867058197539 / 160563200000000)) ((9220751975838513 / 64225280000000)) ((154371573729087 / 1605632000000)) ((5903780056212977 / 96337920000000)) ((577586025950887 / 16056320000000))) (finiteCollarFinSeven ((2252915428199987 / 5734400000000)) ((78175449993589643 / 275251200000000)) ((138408192216196981 / 688128000000000)) ((127365745382669009 / 917504000000000)) ((254720025700136779 / 2752512000000000)) ((6452142439739477 / 110100480000000)) ((6241660484329027 / 183500800000000))) (finiteCollarFinSeven ((157117967887093 / 409600000000)) ((63413611143014213 / 229376000000000)) ((223823660646272193 / 1146880000000000)) ((615631033150355791 / 4587520000000000)) ((14589030558548793 / 163840000000000)) ((25693049677977169 / 458752000000000)) ((460478051666903 / 14336000000000))) j k

def symmetricLargeEndpointBernsteinSlice14 : Fin 9 -> Fin 7 -> ℚ≥0 :=
  fun j k => finiteCollarFinNine (finiteCollarFinSeven ((779827 / 1920)) ((1687801 / 5760)) ((2971757 / 14400)) ((112889 / 800)) ((2672171 / 28800)) ((331667 / 5760)) ((3881 / 120))) (finiteCollarFinSeven ((1901267 / 4800)) ((65616431 / 230400)) ((1227997213 / 6144000)) ((836329847 / 6144000)) ((820708733 / 9216000)) ((20221579 / 368640)) ((37343303 / 1228800))) (finiteCollarFinSeven ((8305573853 / 21504000)) ((3174112063 / 11468800)) ((332952421003 / 1720320000)) ((112920329387 / 860160000)) ((220474277797 / 2580480000)) ((71866699 / 1376256)) ((3269358367 / 114688000))) (finiteCollarFinSeven ((323907728029 / 860160000)) ((616833823577 / 2293760000)) ((9670739943691 / 51609600000)) ((116135605961 / 917504000)) ((169155719387 / 2064384000)) ((256352275079 / 5160960000)) ((45913242079 / 1720320000))) (finiteCollarFinSeven ((3946986089923 / 10752000000)) ((4494548986807 / 17203200000)) ((468072918694799 / 2580480000000)) ((13993747168483 / 114688000000)) ((28957209858253 / 368640000000)) ((60910914217 / 1290240000)) ((1072383279881 / 43008000000))) (finiteCollarFinSeven ((879354176617 / 2457600000)) ((37422747298723 / 147456000000)) ((1035487174822321 / 5898240000000)) ((1294654263352843 / 11010048000000)) ((3107726691081277 / 41287680000000)) ((370175732913923 / 8257536000000)) ((63972609457409 / 2752512000000))) (finiteCollarFinSeven ((1199801976465551 / 3440640000000)) ((10177206064338347 / 41287680000000)) ((140283087045534967 / 825753600000000)) ((6236743627876889 / 55050240000000)) ((4252192955367047 / 58982400000000)) ((7023578644792841 / 165150720000000)) ((297378046937243 / 13762560000000))) (finiteCollarFinSeven ((34795957044283 / 102400000000)) ((49024170915907 / 204800000000)) ((4308720488387593 / 26214400000000)) ((57211528828111967 / 524288000000000)) ((9046031303160983 / 131072000000000)) ((1056564484619639 / 26214400000000)) ((525103896566989 / 26214400000000))) (finiteCollarFinSeven ((678043251678917 / 2048000000000)) ((3808102000362493 / 16384000000000)) ((52099134491499683 / 327680000000000)) ((68862768262426927 / 655360000000000)) ((21638827588281821 / 327680000000000)) ((312570866243657 / 8192000000000)) ((606524736073019 / 32768000000000))) j k

def symmetricLargeEndpointBernsteinSlice15 : Fin 9 -> Fin 7 -> ℚ≥0 :=
  fun j k => finiteCollarFinNine (finiteCollarFinSeven ((45339 / 128)) ((127825 / 512)) ((218719 / 1280)) ((288327 / 2560)) ((5631 / 80)) ((20645 / 512)) ((4941 / 256))) (finiteCollarFinSeven ((14120709 / 40960)) ((7436069 / 30720)) ((135165019 / 819200)) ((88658189 / 819200)) ((16510633 / 245760)) ((1870025 / 49152)) ((2903241 / 163840))) (finiteCollarFinSeven ((240470623 / 716800)) ((2306743087 / 9830400)) ((18268395657 / 114688000)) ((11923158379 / 114688000)) ((314988169 / 4915200)) ((2466950237 / 68812800)) ((53076737 / 3276800))) (finiteCollarFinSeven ((37435327631 / 114688000)) ((104337365973 / 458752000)) ((2115909165067 / 13762560000)) ((1831935993857 / 18350080000)) ((24022206977 / 393216000)) ((61899694769 / 1835008000)) ((6758294133 / 458752000))) (finiteCollarFinSeven ((910442766941 / 2867200000)) ((15166713322427 / 68812800000)) ((8507566378653 / 57344000000)) ((21981999936123 / 229376000000)) ((625764781403 / 10752000000)) ((109035573917 / 3440640000)) ((152769495903 / 11468800000))) (finiteCollarFinSeven ((2024119545691 / 6553600000)) ((58780963655777 / 275251200000)) ((787947140820323 / 5505024000000)) ((675001659628267 / 7340032000000)) ((305010317859617 / 5505024000000)) ((32722992066437 / 1101004800000)) ((4389829155833 / 367001600000))) (finiteCollarFinSeven ((34448116742593 / 114688000000)) ((379624181010989 / 1835008000000)) ((2533341993943961 / 18350080000000)) ((231242486518357 / 2621440000000)) ((483582165459067 / 9175040000000)) ((14586585737917 / 524288000000)) ((9773865849089 / 917504000000))) (finiteCollarFinSeven ((23925308335523 / 81920000000)) ((26263685939987 / 131072000000)) ((3489856929008887 / 26214400000000)) ((17737951991819387 / 209715200000000)) ((5253166498224643 / 104857600000000)) ((272525545744729 / 10485760000000)) ((98488455302707 / 10485760000000))) (finiteCollarFinSeven ((116298877869931 / 409600000000)) ((1271671914150739 / 6553600000000)) ((1682207127923951 / 13107200000000)) ((21250819903084303 / 262144000000000)) ((6236176931548769 / 131072000000000)) ((254004067410721 / 10485760000000)) ((26801990404367 / 3276800000000))) j k

def symmetricLargeEndpointBernsteinSlice16 : Fin 9 -> Fin 7 -> ℚ≥0 :=
  fun j k => finiteCollarFinNine (finiteCollarFinSeven ((4911 / 16)) ((20285 / 96)) ((134711 / 960)) ((5681 / 64)) ((25019 / 480)) ((213 / 8)) ((591 / 64))) (finiteCollarFinSeven ((763169 / 2560)) ((392339 / 1920)) ((20743967 / 153600)) ((4347367 / 51200)) ((1264333 / 25600)) ((379967 / 15360)) ((81543 / 10240))) (finiteCollarFinSeven ((207505351 / 716800)) ((283241443 / 1433600)) ((5588546171 / 43008000)) ((83131399 / 1024000)) ((335112543 / 7168000)) ((1314381 / 57344)) ((19329943 / 2867200))) (finiteCollarFinSeven ((2014645109 / 7168000)) ((6571227611 / 34406400)) ((35837043373 / 286720000)) ((88977105681 / 1146880000)) ((38026820927 / 860160000)) ((346898509 / 16384000)) ((159649857 / 28672000))) (finiteCollarFinSeven ((2444530329 / 8960000)) ((793857634763 / 4300800000)) ((1723048210567 / 14336000000)) ((2124653421039 / 28672000000)) ((598644372531 / 14336000000)) ((2619582493 / 134400000)) ((3182963583 / 716800000))) (finiteCollarFinSeven ((759186936127 / 2867200000)) ((2045515061453 / 11468800000)) ((2650196633559 / 22937600000)) ((32451883097839 / 458752000000)) ((4518167296539 / 114688000000)) ((204974261897 / 11468800000)) ((11000499467 / 3276800000))) (finiteCollarFinSeven ((1841650822969 / 7168000000)) ((77189231149 / 448000000)) ((36383176895759 / 327680000000)) ((154806818353289 / 2293760000000)) ((42569225475391 / 1146880000000)) ((7484458703287 / 458752000000)) ((66408164749 / 28672000000))) (finiteCollarFinSeven ((10209436121011 / 40960000000)) ((54528383380829 / 327680000000)) ((69904499793103 / 655360000000)) ((421731263415511 / 6553600000000)) ((228861479380861 / 6553600000000)) ((606868435003 / 40960000000)) ((431230026479 / 327680000000))) (finiteCollarFinSeven ((24756365486539 / 102400000000)) ((65814830879773 / 409600000000)) ((839145605578253 / 8192000000000)) ((15697379133907 / 256000000000)) ((268735315379723 / 8192000000000)) ((4382404084319 / 327680000000)) ((2327374627039 / 6553600000000))) j k

def symmetricLargeEndpointBernsteinSlackData : Fin 17 -> Fin 9 -> Fin 7 -> ℚ≥0 :=
  fun i => finiteCollarFinSeventeen (symmetricLargeEndpointBernsteinSlice0) (symmetricLargeEndpointBernsteinSlice1) (symmetricLargeEndpointBernsteinSlice2) (symmetricLargeEndpointBernsteinSlice3) (symmetricLargeEndpointBernsteinSlice4) (symmetricLargeEndpointBernsteinSlice5) (symmetricLargeEndpointBernsteinSlice6) (symmetricLargeEndpointBernsteinSlice7) (symmetricLargeEndpointBernsteinSlice8) (symmetricLargeEndpointBernsteinSlice9) (symmetricLargeEndpointBernsteinSlice10) (symmetricLargeEndpointBernsteinSlice11) (symmetricLargeEndpointBernsteinSlice12) (symmetricLargeEndpointBernsteinSlice13) (symmetricLargeEndpointBernsteinSlice14) (symmetricLargeEndpointBernsteinSlice15) (symmetricLargeEndpointBernsteinSlice16) i

def symmetricLargeEndpointBernsteinData : Fin 17 -> Fin 9 -> Fin 7 -> ℚ :=
  fun i j k => 23 + symmetricLargeEndpointBernsteinSlackData i j k

theorem symmetricLargeEndpointBernsteinData_ge_twentyThree
    (i : Fin 17) (j : Fin 9) (k : Fin 7) :
    (23 : ℚ) <= symmetricLargeEndpointBernsteinData i j k := by
  rw [symmetricLargeEndpointBernsteinData]
  have hnonneg := NNRat.coe_nonneg (symmetricLargeEndpointBernsteinSlackData i j k)
  linarith

noncomputable def symmetricLargeEndpointBernsteinCoeff
    (i j k : ℕ) : ℝ :=
  if hi : i < 17 then
    if hj : j < 9 then
      if hk : k < 7 then
        ((symmetricLargeEndpointBernsteinData
          ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩ : ℚ) : ℝ)
      else 23
    else 23
  else 23

theorem symmetricLargeEndpointBernsteinCoeff_ge_twentyThree
    (i j k : ℕ) :
    (23 : ℝ) <= symmetricLargeEndpointBernsteinCoeff i j k := by
  rw [symmetricLargeEndpointBernsteinCoeff]
  split_ifs with hi hj hk
  · exact_mod_cast symmetricLargeEndpointBernsteinData_ge_twentyThree
      ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩
  all_goals norm_num

noncomputable def symmetricLargeEndpointBernsteinCoeffFin
    (i : Fin 17) (j : Fin 9) (k : Fin 7) : ℝ :=
  ((symmetricLargeEndpointBernsteinData i j k : ℚ) : ℝ)

theorem symmetricLargeEndpointBernsteinCoeffFin_ge_twentyThree
    (i : Fin 17) (j : Fin 9) (k : Fin 7) :
    (23 : ℝ) <= symmetricLargeEndpointBernsteinCoeffFin i j k := by
  rw [symmetricLargeEndpointBernsteinCoeffFin]
  exact_mod_cast symmetricLargeEndpointBernsteinData_ge_twentyThree i j k

theorem bernstein_sum_fin_eval (degree : ℕ) (point : ℝ) :
    ∑ i : Fin (degree + 1),
      (bernsteinPolynomial ℝ degree i.val).eval point = 1 := by
  rw [Finset.sum_fin_eq_sum_range]
  have hsum := bernstein_sum_eval degree point
  calc
    (∑ index ∈ Finset.range (degree + 1),
        if h : index < degree + 1 then
          (bernsteinPolynomial ℝ degree (⟨index, h⟩ : Fin (degree + 1)).val).eval point
        else 0)
      = ∑ index ∈ Finset.range (degree + 1),
          (bernsteinPolynomial ℝ degree index).eval point := by
        refine Finset.sum_congr rfl fun index hindex => ?_
        rw [dif_pos (Finset.mem_range.mp hindex)]
    _ = 1 := hsum

theorem bernstein_coeff_floor_fin (degree : ℕ)
    (coeff : Fin (degree + 1) -> ℝ) {floor : ℝ}
    (hfloor : ∀ i, floor <= coeff i)
    {point : ℝ} (hzero : 0 <= point) (hone : point <= 1) :
    floor <= ∑ i, coeff i * (bernsteinPolynomial ℝ degree i.val).eval point := by
  calc
    floor = ∑ i : Fin (degree + 1),
        floor * (bernsteinPolynomial ℝ degree i.val).eval point := by
      rw [← Finset.mul_sum, bernstein_sum_fin_eval, mul_one]
    _ <= ∑ i, coeff i * (bernsteinPolynomial ℝ degree i.val).eval point := by
      exact Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (hfloor i)
          (bernstein_eval_nonneg degree i.val hzero hone)

noncomputable def symmetricLargeEndpointBernsteinValue
    (x ratio survivingWeight : ℝ) : ℝ :=
  ∑ i : Fin 17,
    ∑ j : Fin 9,
      ∑ k : Fin 7,
        symmetricLargeEndpointBernsteinCoeffFin i j k *
          ((bernsteinPolynomial ℝ 16 i.val).eval x
            * (bernsteinPolynomial ℝ 8 j.val).eval ratio
            * (bernsteinPolynomial ℝ 6 k.val).eval survivingWeight)

theorem twentyThree_le_symmetricLargeEndpointBernsteinValue
    {x ratio survivingWeight : ℝ}
    (hxZero : 0 <= x) (hxOne : x <= 1)
    (hratioZero : 0 <= ratio) (hratioOne : ratio <= 1)
    (hweightZero : 0 <= survivingWeight) (hweightOne : survivingWeight <= 1) :
    (23 : ℝ) <= symmetricLargeEndpointBernsteinValue x ratio survivingWeight := by
  rw [symmetricLargeEndpointBernsteinValue]
  have hinner : ∀ i : Fin 17, ∀ j : Fin 9,
      (23 : ℝ) <= ∑ k : Fin 7,
        symmetricLargeEndpointBernsteinCoeffFin i j k
          * (bernsteinPolynomial ℝ 6 k.val).eval survivingWeight := by
    intro i j
    exact bernstein_coeff_floor_fin 6 _
      (fun k => symmetricLargeEndpointBernsteinCoeffFin_ge_twentyThree i j k)
      hweightZero hweightOne
  have hmiddle : ∀ i : Fin 17,
      (23 : ℝ) <= ∑ j : Fin 9,
        (∑ k : Fin 7, symmetricLargeEndpointBernsteinCoeffFin i j k
          * (bernsteinPolynomial ℝ 6 k.val).eval survivingWeight)
          * (bernsteinPolynomial ℝ 8 j.val).eval ratio := by
    intro i
    exact bernstein_coeff_floor_fin 8 _ (hinner i) hratioZero hratioOne
  have houter := bernstein_coeff_floor_fin 16 _ hmiddle hxZero hxOne
  calc
    (23 : ℝ) <= ∑ i : Fin 17,
        (∑ j : Fin 9,
          (∑ k : Fin 7, symmetricLargeEndpointBernsteinCoeffFin i j k
            * (bernsteinPolynomial ℝ 6 k.val).eval survivingWeight)
            * (bernsteinPolynomial ℝ 8 j.val).eval ratio)
          * (bernsteinPolynomial ℝ 16 i.val).eval x := houter
    _ = ∑ i : Fin 17, ∑ j : Fin 9, ∑ k : Fin 7,
        symmetricLargeEndpointBernsteinCoeffFin i j k *
          ((bernsteinPolynomial ℝ 16 i.val).eval x
            * (bernsteinPolynomial ℝ 8 j.val).eval ratio
            * (bernsteinPolynomial ℝ 6 k.val).eval survivingWeight) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring

theorem symmetricLargeEndpointBernsteinValue_pos
    {x ratio survivingWeight : ℝ}
    (hxZero : 0 <= x) (hxOne : x <= 1)
    (hratioZero : 0 <= ratio) (hratioOne : ratio <= 1)
    (hweightZero : 0 <= survivingWeight) (hweightOne : survivingWeight <= 1) :
    0 < symmetricLargeEndpointBernsteinValue x ratio survivingWeight := by
  linarith [twentyThree_le_symmetricLargeEndpointBernsteinValue
    hxZero hxOne hratioZero hratioOne hweightZero hweightOne]

end Gtz
