/-
# Remove normalization from a balanced tight-row assembly

For a nonzero raw row `q`,

```
  atomMatrix (normalizedDirection q) = (q dot q)^-1 • atomMatrix q.
```

Therefore replacing a unit-row multiplier `mu` by
`nu = mu / (q dot q)` leaves the whole chart multiplier assembly unchanged.
Both constant diagonal and Grassmann commutation then transfer verbatim to the
explicit polynomial rows.
-/
import Gtz.Wave.FiveThreeExplicitTightNorms

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3200000

namespace Gtz

open Matrix

/-- The multiplier after absorbing the squared norm of a raw tight row. -/
noncomputable def rescaledTightMultiplier
    {activeIndex : Type*} {size : ℕ}
    (multiplier : activeIndex → ℝ) (raw : activeIndex → Fin size → ℝ) :
    activeIndex → ℝ :=
  fun active => multiplier active / (raw active ⬝ᵥ raw active)

/-- **ONE NORMALIZED RANK-ONE SUMMAND EQUALS ITS RESCALED RAW SUMMAND.** -/
theorem smul_atomMatrix_normalizedDirection_eq
    {size : ℕ} (coefficient : ℝ) (raw : Fin size → ℝ) (hrawNe : raw ≠ 0) :
    coefficient • atomMatrix (normalizedDirection raw)
      = (coefficient / (raw ⬝ᵥ raw)) • atomMatrix raw := by
  have hnormPos : 0 < raw ⬝ᵥ raw := dotProduct_self_pos hrawNe
  have hrootSq : Real.sqrt (raw ⬝ᵥ raw)^2 = raw ⬝ᵥ raw :=
    Real.sq_sqrt hnormPos.le
  rw [normalizedDirection, atomMatrix_smul, inv_pow, hrootSq,
    smul_smul]
  congr 1

/-- **NORMALIZATION CAN BE REMOVED FROM THE WHOLE ASSEMBLY.** -/
theorem chartMultiplierAssembly_normalized_eq_rescaled_raw
    {activeIndex : Type*} [DecidableEq activeIndex]
    {size : ℕ} (activeSet : Finset activeIndex)
    (multiplier : activeIndex → ℝ) (raw : activeIndex → Fin size → ℝ)
    (hrawNe : ∀ active ∈ activeSet, raw active ≠ 0) :
    chartMultiplierAssembly activeSet multiplier
        (fun active => normalizedDirection (raw active))
      = chartMultiplierAssembly activeSet
          (rescaledTightMultiplier multiplier raw) raw := by
  rw [chartMultiplierAssembly, chartMultiplierAssembly]
  refine Finset.sum_congr rfl fun active hactive => ?_
  exact smul_atomMatrix_normalizedDirection_eq
    (multiplier active) (raw active) (hrawNe active hactive)

/-- Rescaling preserves nonnegativity when the unit multiplier is
nonnegative. -/
theorem rescaledTightMultiplier_nonneg
    {activeIndex : Type*} {size : ℕ}
    (multiplier : activeIndex → ℝ) (raw : activeIndex → Fin size → ℝ)
    {active : activeIndex} (hmultiplier : 0 ≤ multiplier active)
    (_hrawNe : raw active ≠ 0) :
    0 ≤ rescaledTightMultiplier multiplier raw active := by
  exact div_nonneg hmultiplier (dotProduct_self_nonneg _)

/-- Rescaling preserves and reflects a zero multiplier. -/
theorem rescaledTightMultiplier_eq_zero_iff
    {activeIndex : Type*} {size : ℕ}
    (multiplier : activeIndex → ℝ) (raw : activeIndex → Fin size → ℝ)
    {active : activeIndex} (hrawNe : raw active ≠ 0) :
    rescaledTightMultiplier multiplier raw active = 0
      ↔ multiplier active = 0 := by
  have hden : raw active ⬝ᵥ raw active ≠ 0 :=
    ne_of_gt (dotProduct_self_pos hrawNe)
  constructor
  · intro hzero
    rcases (div_eq_zero_iff.mp hzero) with hnum | hbad
    · exact hnum
    · exact False.elim (hden hbad)
  · intro hzero
    exact div_eq_zero_iff.mpr (Or.inl hzero)

/-- The constant-diagonal equations transfer to the raw assembly. -/
theorem rawAssembly_diagonal_of_normalized
    {activeIndex : Type*} [DecidableEq activeIndex]
    {size : ℕ} (activeSet : Finset activeIndex)
    (multiplier : activeIndex → ℝ) (raw : activeIndex → Fin size → ℝ)
    (hrawNe : ∀ active ∈ activeSet, raw active ≠ 0)
    (hdiag : ∀ label,
      chartMultiplierAssembly activeSet multiplier
        (fun active => normalizedDirection (raw active)) label label
          = ((size : ℝ))⁻¹) :
    ∀ label, chartMultiplierAssembly activeSet
        (rescaledTightMultiplier multiplier raw) raw label label
          = ((size : ℝ))⁻¹ := by
  intro label
  rw [← chartMultiplierAssembly_normalized_eq_rescaled_raw
    activeSet multiplier raw hrawNe]
  exact hdiag label

/-- The commutator equation transfers to the raw assembly. -/
theorem rawAssembly_commutes_of_normalized
    {activeIndex : Type*} [DecidableEq activeIndex]
    {size : ℕ} (projection : Matrix (Fin size) (Fin size) ℝ)
    (activeSet : Finset activeIndex)
    (multiplier : activeIndex → ℝ) (raw : activeIndex → Fin size → ℝ)
    (hrawNe : ∀ active ∈ activeSet, raw active ≠ 0)
    (hcommutes : projection * chartMultiplierAssembly activeSet multiplier
        (fun active => normalizedDirection (raw active))
      = chartMultiplierAssembly activeSet multiplier
          (fun active => normalizedDirection (raw active)) * projection) :
    projection * chartMultiplierAssembly activeSet
        (rescaledTightMultiplier multiplier raw) raw
      = chartMultiplierAssembly activeSet
          (rescaledTightMultiplier multiplier raw) raw * projection := by
  rwa [← chartMultiplierAssembly_normalized_eq_rescaled_raw
    activeSet multiplier raw hrawNe]

end Gtz
