/-
# Isolating quadrics read the Parseval weights

At a primitive `(6,3)` tie the six rank-one atom matrices form a basis of
`Sym₃(ℝ)`.  Hence one may prescribe a symmetric quadratic form to read one at
one atom and zero at the other five.  Parseval then identifies the trace of
that isolating form with the isolated atom's weight.

This is the real-only sign input of the disjoint-coexistence boundary: positive
weights are exactly positive traces of the six isolating quadrics.  The result
does not assert the still-open geometric statement that one of those traces is
nonpositive; it removes the weight variable from that statement exactly.
-/
import Gtz.Wave.QuadricPrescription
import Gtz.Wave.SharpFiveSetCriterion

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

variable {m k : ℕ}

/-- **AN ISOLATING QUADRIC HAS TRACE EQUAL TO THE ISOLATED WEIGHT.**
Parseval prices an arbitrary quadratic form by its trace.  If all six readings
vanish except for a unit reading at `isolated`, the weighted reading sum is
exactly that atom's weight. -/
theorem trace_eq_weight_of_isolating_quadric (D : WeightedDesign m k)
    (isolated : Fin m) (form : Matrix (Fin k) (Fin k) ℝ)
    (hread : ∀ label : Fin m,
      D.atom label ⬝ᵥ (form *ᵥ D.atom label) = if label = isolated then 1 else 0) :
    Matrix.trace form = D.weight isolated := by
  rw [← sum_weight_mul_reading_eq_trace_gen D form]
  simp_rw [hread]
  simp

/-- **A NONPOSITIVE-TRACE ISOLATOR REFUTES A WEIGHTED DESIGN.**  This is the
consumer shape for the disjoint boundary: once its geometry constructs an
isolating form of nonpositive trace, positivity of the corresponding Parseval
weight closes the branch. -/
theorem false_of_isolating_quadric_trace_nonpos (D : WeightedDesign m k)
    (isolated : Fin m) (form : Matrix (Fin k) (Fin k) ℝ)
    (hread : ∀ label : Fin m,
      D.atom label ⬝ᵥ (form *ᵥ D.atom label) = if label = isolated then 1 else 0)
    (htrace : Matrix.trace form ≤ 0) : False := by
  have heq := trace_eq_weight_of_isolating_quadric D isolated form hread
  linarith [D.weight_pos isolated]

/-- **THE ISOLATING QUADRIC AT A PRIMITIVE TIE, WITH ITS TRACE.**  The real
six-dimensional prescription theorem supplies the form, and Parseval supplies
its trace. -/
theorem exists_isolatingQuadric_trace_eq_weight_of_isPrimitiveDesign_of_isTie
    (D : WeightedDesign 6 3) (hprimitive : IsPrimitiveDesign D) (htie : IsTie D)
    (isolated : Fin 6) :
    ∃ form : Matrix (Fin 3) (Fin 3) ℝ, formᵀ = form
      ∧ (∀ label : Fin 6,
          D.atom label ⬝ᵥ (form *ᵥ D.atom label)
            = if label = isolated then 1 else 0)
      ∧ Matrix.trace form = D.weight isolated := by
  obtain ⟨form, hsymm, hread⟩ :=
    exists_quadric_with_prescribed_readings_of_isPrimitiveDesign_of_isTie
      D hprimitive htie (fun label => if label = isolated then 1 else 0)
  exact ⟨form, hsymm, hread,
    trace_eq_weight_of_isolating_quadric D isolated form hread⟩

/-- Every isolating quadric produced at a weighted primitive tie has strictly
positive trace.  This is the precise sign that a disjoint-boundary kill must
contradict. -/
theorem exists_isolatingQuadric_trace_pos_of_isPrimitiveDesign_of_isTie
    (D : WeightedDesign 6 3) (hprimitive : IsPrimitiveDesign D) (htie : IsTie D)
    (isolated : Fin 6) :
    ∃ form : Matrix (Fin 3) (Fin 3) ℝ, formᵀ = form
      ∧ (∀ label : Fin 6,
          D.atom label ⬝ᵥ (form *ᵥ D.atom label)
            = if label = isolated then 1 else 0)
      ∧ 0 < Matrix.trace form := by
  obtain ⟨form, hsymm, hread, htrace⟩ :=
    exists_isolatingQuadric_trace_eq_weight_of_isPrimitiveDesign_of_isTie
      D hprimitive htie isolated
  exact ⟨form, hsymm, hread, htrace.symm ▸ D.weight_pos isolated⟩

end Gtz
