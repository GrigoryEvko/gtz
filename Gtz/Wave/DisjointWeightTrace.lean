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
import Gtz.Wave.FourSetPsdLayer

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

variable {m k : ℕ}

/-! ## The dominator-basis trace identity -/

/-- **A HOLLOW BASIS FORM PRICES THE PHYSICAL TRACE AGAINST THE BASIS
DEFECT.**  Let `H` be an invertible basis matrix and put

`Q = Hᵀ F H`,  `K = H⁻¹ (Hᵀ)⁻¹`,  `L = I - K`.

If `Q` is hollow, then `tr F = -tr(Q L)`.  This is the exact coordinate
identity used on a disjoint complementary dominator.  The proof is only
inverse cancellation and cyclicity of trace; no positivity is used. -/
theorem trace_eq_neg_trace_basisCongr_mul_defect
    {n : ℕ} (basis form : Matrix (Fin n) (Fin n) ℝ)
    (hunit : IsUnit basis.det)
    (hdiag : ∀ index : Fin n, (basisᵀ * form * basis) index index = 0) :
    Matrix.trace form
      = -Matrix.trace ((basisᵀ * form * basis)
          * (1 - basis⁻¹ * (basisᵀ)⁻¹)) := by
  set Q : Matrix (Fin n) (Fin n) ℝ := basisᵀ * form * basis with hQ
  have hunitT : IsUnit (basisᵀ).det := by
    rwa [Matrix.det_transpose]
  have hrecover : (basisᵀ)⁻¹ * Q * basis⁻¹ = form := by
    rw [hQ]
    calc
      (basisᵀ)⁻¹ * (basisᵀ * form * basis) * basis⁻¹
          = ((basisᵀ)⁻¹ * basisᵀ) * form * (basis * basis⁻¹) := by
              noncomm_ring
      _ = form := by
        rw [Matrix.nonsing_inv_mul _ hunitT, Matrix.mul_nonsing_inv _ hunit,
          Matrix.one_mul, Matrix.mul_one]
  have htraceQ : Matrix.trace Q = 0 := by
    change (∑ index, Q index index) = 0
    exact Finset.sum_eq_zero fun index _ => hdiag index
  have hcyclic : Matrix.trace ((basisᵀ)⁻¹ * Q * basis⁻¹)
      = Matrix.trace (Q * (basis⁻¹ * (basisᵀ)⁻¹)) := by
    calc
      Matrix.trace ((basisᵀ)⁻¹ * Q * basis⁻¹)
          = Matrix.trace ((basisᵀ)⁻¹ * (Q * basis⁻¹)) := by
              rw [Matrix.mul_assoc]
      _ = Matrix.trace ((Q * basis⁻¹) * (basisᵀ)⁻¹) :=
        Matrix.trace_mul_comm _ _
      _ = Matrix.trace (Q * (basis⁻¹ * (basisᵀ)⁻¹)) := by
        rw [Matrix.mul_assoc]
  calc
    Matrix.trace form
        = Matrix.trace ((basisᵀ)⁻¹ * Q * basis⁻¹) :=
          congrArg Matrix.trace hrecover.symm
    _ = Matrix.trace (Q * (basis⁻¹ * (basisᵀ)⁻¹)) := hcyclic
    _ = -Matrix.trace (Q * (1 - basis⁻¹ * (basisᵀ)⁻¹)) := by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, htraceQ]
      ring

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

/-- **THE ISOLATOR PAIRS WITH EVERY SUBSET GAP BY INCIDENCE.**  Its reading
against `S_C` is one exactly when the isolated label belongs to `C`, and zero
otherwise.  Subtracting the identity gives the exact two-valued currency

`tr(F (S_C - I)) = 1_{isolated ∈ C} - t_isolated`.

No tie, primitivity, cardinality, or domination is used. -/
theorem trace_mul_subsetGap_eq_indicator_sub_weight_of_isolating_quadric
    (D : WeightedDesign m 3) (isolated : Fin m) (C : Finset (Fin m))
    (form : Matrix (Fin 3) (Fin 3) ℝ)
    (hread : ∀ label : Fin m,
      D.atom label ⬝ᵥ (form *ᵥ D.atom label) = if label = isolated then 1 else 0) :
    Matrix.trace (form * (subsetSum D C - 1))
      = (if isolated ∈ C then 1 else 0) - D.weight isolated := by
  have hsum := sum_readings_eq_trace D C form
  have hselected : Matrix.trace (form * subsetSum D C)
      = if isolated ∈ C then 1 else 0 := by
    rw [← hsum]
    simp_rw [hread]
    by_cases hmem : isolated ∈ C
    · simp [hmem]
    · simp [hmem]
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, hselected,
    trace_eq_weight_of_isolating_quadric D isolated form hread]

/-- **THE ISOLATOR PAIRS WITH A DISJOINT SUBSET GAP AS MINUS ITS WEIGHT.**
If `isolated ∉ C`, the incidence term vanishes, so

`tr(F (S_C - I)) = -tr F = -t_isolated`.

This is the coordinate-free form of the basis-defect identity and the exact
sign that the two mixed-refusal families must reverse. -/
theorem trace_mul_subsetGap_eq_neg_weight_of_isolating_quadric
    (D : WeightedDesign m 3) (isolated : Fin m) (C : Finset (Fin m))
    (houtside : isolated ∉ C) (form : Matrix (Fin 3) (Fin 3) ℝ)
    (hread : ∀ label : Fin m,
      D.atom label ⬝ᵥ (form *ᵥ D.atom label) = if label = isolated then 1 else 0) :
    Matrix.trace (form * (subsetSum D C - 1)) = -D.weight isolated := by
  rw [trace_mul_subsetGap_eq_indicator_sub_weight_of_isolating_quadric
    D isolated C form hread]
  simp [houtside]

/-- **THE COORDINATE-FREE DISJOINT SIGN CONSUMER.**  A nonnegative pairing of
an outside atom's isolator with the complementary subset gap contradicts the
strict positivity of that atom's Parseval weight. -/
theorem false_of_isolating_quadric_subsetGap_pairing_nonneg
    (D : WeightedDesign m 3) (isolated : Fin m) (C : Finset (Fin m))
    (houtside : isolated ∉ C) (form : Matrix (Fin 3) (Fin 3) ℝ)
    (hread : ∀ label : Fin m,
      D.atom label ⬝ᵥ (form *ᵥ D.atom label) = if label = isolated then 1 else 0)
    (hpairing : 0 ≤ Matrix.trace (form * (subsetSum D C - 1))) : False := by
  have hidentity := trace_mul_subsetGap_eq_neg_weight_of_isolating_quadric
    D isolated C houtside form hread
  linarith [D.weight_pos isolated]

/-- **THE BASIS-DEFECT SIGN CONSUMER.**  If an isolating quadratic form is
hollow in an invertible basis and pairs nonnegatively with that basis defect,
then its physical trace is nonpositive, contradicting the positive Parseval
weight it isolates. -/
theorem false_of_isolating_quadric_of_basisDefect_pairing_nonneg
    (D : WeightedDesign m k) (isolated : Fin m)
    (basis form : Matrix (Fin k) (Fin k) ℝ)
    (hunit : IsUnit basis.det)
    (hdiag : ∀ index : Fin k, (basisᵀ * form * basis) index index = 0)
    (hread : ∀ label : Fin m,
      D.atom label ⬝ᵥ (form *ᵥ D.atom label) = if label = isolated then 1 else 0)
    (hpairing : 0 ≤ Matrix.trace ((basisᵀ * form * basis)
      * (1 - basis⁻¹ * (basisᵀ)⁻¹))) : False := by
  apply false_of_isolating_quadric_trace_nonpos D isolated form hread
  rw [trace_eq_neg_trace_basisCongr_mul_defect basis form hunit hdiag]
  linarith

/-- **THE COMPLEMENT-BASIS CONSUMER.**  Three independent complement atoms
give the invertible basis automatically.  If an atom outside that basis is
isolated by `form`, the three zero readings make the congruent form hollow;
nonnegativity of its basis-defect pairing is therefore impossible.

This is the exact final interface of the disjoint-coexistence sign argument:
all remaining work is to manufacture `hpairing` from the two mixed-refusal
families. -/
theorem false_of_isolating_quadric_of_complementBasis_pairing_nonneg
    (D : WeightedDesign m 3) (isolated c₁ c₂ c₃ : Fin m)
    (hi₁ : isolated ≠ c₁) (hi₂ : isolated ≠ c₂) (hi₃ : isolated ≠ c₃)
    (hbracket : tripleBracket (D.atom c₁) (D.atom c₂) (D.atom c₃) ≠ 0)
    (form : Matrix (Fin 3) (Fin 3) ℝ)
    (hread : ∀ label : Fin m,
      D.atom label ⬝ᵥ (form *ᵥ D.atom label) = if label = isolated then 1 else 0)
    (hpairing : 0 ≤ Matrix.trace
      (((columnMatrix (D.atom c₁) (D.atom c₂) (D.atom c₃))ᵀ
          * form * columnMatrix (D.atom c₁) (D.atom c₂) (D.atom c₃))
        * (1 - (columnMatrix (D.atom c₁) (D.atom c₂) (D.atom c₃))⁻¹
          * ((columnMatrix (D.atom c₁) (D.atom c₂) (D.atom c₃))ᵀ)⁻¹))) : False := by
  set basis := columnMatrix (D.atom c₁) (D.atom c₂) (D.atom c₃) with hbasis
  have hunit : IsUnit basis.det := by
    rw [hbasis, det_columnMatrix, isUnit_iff_ne_zero]
    exact hbracket
  have hzero₀ : (basisᵀ * form * basis) 0 0 = 0 := by
    rw [hbasis, columnFrame_conj_zero_zero, hread c₁]
    simp [Ne.symm hi₁]
  have hzero₁ : (basisᵀ * form * basis) 1 1 = 0 := by
    rw [hbasis, columnFrame_conj_one_one, hread c₂]
    simp [Ne.symm hi₂]
  have hzero₂ : (basisᵀ * form * basis) 2 2 = 0 := by
    rw [hbasis, columnFrame_conj_two_two, hread c₃]
    simp [Ne.symm hi₃]
  have hdiag : ∀ index : Fin 3, (basisᵀ * form * basis) index index = 0 := by
    intro index
    fin_cases index <;> assumption
  exact false_of_isolating_quadric_of_basisDefect_pairing_nonneg
    D isolated basis form hunit hdiag hread (by simpa [hbasis] using hpairing)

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
