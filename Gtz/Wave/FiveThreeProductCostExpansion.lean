/-
# Class-moment expansion of the five-three product cost

The product endpoint bridge leaves one explicit quadratic form on eight raw
null rows.  Here that form is expanded by the three sharp classes.  Four
moving rows collapse to two opposite-weight class moments and energies; each
fixed pair collapses to one two-point class square.

The final theorem instantiates this scalar identity on every primitive
five-three tie.  It is the exact algebraic interface to the spike product-cost
and four-jaw modules.
-/
import Gtz.Wave.FiveThreeProductEndpointBridge

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 6400000

namespace Gtz

open Matrix Finset

noncomputable section

/-- The eight canonical polynomial null rows, independent of a design. -/
noncomputable def fiveThreeCanonicalProductRow (a b g : ℝ) :
    Fin 8 → Fin 5 → ℝ :=
  ![selectionNull013 a b g, selectionNull014 a b g,
    selectionNull023 a b g, selectionNull024 a b g,
    selectionNull123 a b g, selectionNull124 a b g,
    selectionNull134 a b g, selectionNull234 a b g]

/-- The raw product quadratic before its class-moment collapse. -/
noncomputable def fiveThreeCanonicalProductQuadratic
    (a b g t0 t1 t2 t3 t4 : ℝ) (reading : Fin 5 → ℝ) : ℝ :=
  5 * ∑ active : Fin 8,
    fiveThreeRawProductMultiplier t0 t1 t2 t3 t4 active
      * (fiveThreeCanonicalProductRow a b g active ⬝ᵥ reading)^2

/-- The same quadratic grouped into its three class-pair blocks. -/
noncomputable def fiveThreeCanonicalProductBlockForm
    (a b g t0 t1 t2 t3 t4 : ℝ) (reading : Fin 5 → ℝ) : ℝ :=
  let betaTotal := t1+t2
  let gammaTotal := t3+t4
  let scale := fiveThreeRawEndpointScale t0 betaTotal gammaTotal
  let common := 2*a*b*g*reading 0
  let betaMoment := t2*reading 1+t1*reading 2
  let gammaMoment := t4*reading 3+t3*reading 4
  let betaEnergy := t2*(reading 1)^2+t1*(reading 2)^2
  let gammaEnergy := t4*(reading 3)^2+t3*(reading 4)^2
  5*scale*(
      betaTotal*gammaTotal*common^2
        +2*common*g*gammaTotal*betaMoment
        +2*common*b*betaTotal*gammaMoment
        +g^2*gammaTotal*betaEnergy
        +b^2*betaTotal*gammaEnergy
        +2*b*g*betaMoment*gammaMoment)
    + 5*(
        t4*betaTotal/(5*(t0+betaTotal))
            *(-2*b*g*(reading 1+reading 2)+reading 3)^2
          +t3*betaTotal/(5*(t0+betaTotal))
            *(-2*b*g*(reading 1+reading 2)+reading 4)^2)
    + 5*(
        t2*gammaTotal/(5*(t0+gammaTotal))
            *(reading 1-2*b*g*(reading 3+reading 4))^2
          +t1*gammaTotal/(5*(t0+gammaTotal))
            *(reading 2-2*b*g*(reading 3+reading 4))^2)

/-- **THE EIGHT PRODUCT SUMMANDS COLLAPSE TO THREE CLASS BLOCKS.** -/
theorem fiveThreeCanonicalProductQuadratic_eq_blockForm
    (a b g t0 t1 t2 t3 t4 : ℝ) (reading : Fin 5 → ℝ) :
    fiveThreeCanonicalProductQuadratic a b g t0 t1 t2 t3 t4 reading
      = fiveThreeCanonicalProductBlockForm a b g t0 t1 t2 t3 t4 reading := by
  rw [fiveThreeCanonicalProductQuadratic,
    fiveThreeCanonicalProductBlockForm]
  simp [Fin.sum_univ_eight, fiveThreeRawProductMultiplier,
    fiveThreeCanonicalProductRow, selectionNull013, selectionNull014,
    selectionNull023, selectionNull024, selectionNull123, selectionNull124,
    selectionNull134, selectionNull234, dotProduct, Fin.sum_univ_five]
  ring

namespace FiveThreeOrientedCheckerboardData

/-- The inserted vector's five signed, co-root-descaled chart readings. -/
noncomputable def canonicalInsertedReading {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design)
    (inserted : Fin 3 → ℝ) : Fin 5 → ℝ :=
  let sharp := naimarkSharpDesign data.frame (by norm_num : (2 : ℕ) ≤ 5)
  let z := scaledAtomRows design *ᵥ inserted
  fun slot =>
    selectionClassOrientationFactor data.explicitRows.signBeta
        data.explicitRows.signGamma data.explicitRows.betaMemberSign
        data.explicitRows.gammaMemberSign slot
      * z (data.relabel slot) / coRoot sharp (data.relabel slot)

/-- An actual raw row reads the inserted chart vector exactly as its canonical
polynomial row reads the signed co-root-descaled coordinates. -/
theorem rawRow_dot_scaledAtomRows_eq_canonical
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design)
    (inserted : Fin 3 → ℝ) (active : Fin 8) :
    data.rawRow active ⬝ᵥ (scaledAtomRows design *ᵥ inserted)
      = fiveThreeCanonicalProductRow data.explicitRows.a
          data.explicitRows.b data.explicitRows.g active
          ⬝ᵥ data.canonicalInsertedReading inserted := by
  rw [dotProduct, dotProduct, ← Equiv.sum_comp data.relabel]
  apply Finset.sum_congr rfl
  intro slot _
  simp only [rawRow, fiveThreeExplicitRawRow, fiveThreeCanonicalNullRow,
    fiveThreeCanonicalProductRow, selectionRawTightRow, coRootDescale,
    selectionRelabeledOrientedVector, Equiv.symm_apply_apply,
    canonicalInsertedReading]
  ring

/-- **THE ACTUAL PRODUCT FORM IS THE THREE-BLOCK SCALAR FORM.** -/
theorem rawProductForm_eq_canonicalBlockForm
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design)
    (inserted : Fin 3 → ℝ) :
    data.rawProductForm inserted
      = fiveThreeCanonicalProductBlockForm data.explicitRows.a
          data.explicitRows.b data.explicitRows.g
          (design.weight (data.relabel 0))
          (design.weight (data.relabel 1))
          (design.weight (data.relabel 2))
          (design.weight (data.relabel 3))
          (design.weight (data.relabel 4))
          (data.canonicalInsertedReading inserted) := by
  let z := scaledAtomRows design *ᵥ inserted
  rw [rawProductForm, rawMultiplierForm,
    dotProduct_mulVec_chartMultiplierAssembly]
  rw [← fiveThreeCanonicalProductQuadratic_eq_blockForm]
  rw [fiveThreeCanonicalProductQuadratic]
  congr 1
  apply Finset.sum_congr rfl
  intro active _
  rw [rawRow_dot_scaledAtomRows_eq_canonical data inserted active]

end FiveThreeOrientedCheckerboardData

end

end Gtz
