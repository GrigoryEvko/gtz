import Gtz.Wave.WeakCommutationTraceForm

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

/-!
# The flat pair exists exactly when the off-block diagonal is orthogonal to the direction

`Gtz/Wave/WeakCommutationTraceForm.lean` weakens the Grassmannian condition from the full
commutation `P Ξ = Ξ P`, nine real equations at size six and rank three, to the WEAK form
`WeakChartCommutation`, which asks only that the six diagonal entries of the off-block
`N = P Ξ (1 - P)` vanish and is five independent scalar conditions.  Two of the three consumers
of the commutation in the trace-law chain fall to the weak form there.

The THIRD consumer is the EXISTENCE of a chart flat pair at count six,
`exists_chartFlatPair_of_card_eq_six` (`Gtz/Wave/TightSpillKernels.lean`), which
`Gtz/Wave/SingleAtomTraceForm.lean`, `Gtz/Wave/SingleAtomMassFloor.lean` and
`Gtz/Wave/SlopeGramSpreadFloor.lean` all consume.  This module settles it, and settles it
exactly: the flat pair in the frame direction `h` exists IF AND ONLY IF `Σ_c h_c N_cc = 0`.

## Where the commutation enters, and how little of it the chain needs

A reading of the chain finds a single bottom.

* `exists_chartFlatPair_of_card_eq_six` uses the commutation ONCE, through
  `sum_multiplier_mul_leakRow_eq_zero`.  Its other half, the solvability of the tight-square
  system (`exists_tightRow_eq_of_card_eq_six`), takes no commutation at all.
* `sum_multiplier_mul_leakRow_eq_zero` uses it ONCE, through `sum_multiplier_leakEntry_eq_zero`.
* `sum_multiplier_leakEntry_eq_zero` uses it ONCE, through `sum_multiplier_spillSquare_eq`.
* `sum_multiplier_spillSquare_eq` uses it ONCE, through
  `levelGap_mul_assembly_mul_levelGap_apply`.
* `levelGap_mul_assembly_mul_levelGap_apply` is the bottom.  It reads the diagonal entry
  `(M Ξ M)_cc` with `M = P - diag w` and uses the commutation in exactly two rewrites.

The two rewrites cost very different things.

* The entry `(P Ξ)_cc = (Ξ P)_cc` IS FREE.  The chart and the assembly are symmetric, so
  `(Ξ P)ᵀ = P Ξ`, and a transpose does not move a diagonal entry.  The landed
  `assembly_mul_chart_apply` already gives `(Ξ P)_cc = w_c / 6` from tightness and the balance
  alone, so this half of the bottom lemma needs no Grassmannian hypothesis whatever.
* The entry `(P Ξ P)_cc` costs EXACTLY one number, because `(P Ξ P)_cc = (P Ξ)_cc - N_cc`.

## The defect identities, with no Grassmannian hypothesis at all

From tightness and the balance alone, at every atom `c` and every frame direction `h`:

* `(M Ξ M)_cc = w_c (1 - w_c) / 6 - N_cc`
* `Σ_T μ_T σ²_{T,c} = m_c / 6 - N_cc`, with `m_c = w_c (1 - w_c)` the level pair mass
* `Σ_T μ_T L'[T, c] = N_cc`
* `Σ_T μ_T (L' h)_T = Σ_c h_c N_cc`.

So the WHOLE Grassmannian content of the leak-row chain is the vector `diag N`, and the whole
content at one direction `h` is the single number `⟨h, diag N⟩`.  The landed statements are the
special case `diag N = 0`.

## The characterization, which is an equivalence and not a bound

At count six with the annihilator clause the tight-square matrix is invertible, so the row system
`Y' dt = 2 L' h` has a unique solution, and the multiplier mixture reads its coordinate sum:

  `Σ_c dt_c = 12 Σ_c h_c N_cc`   (`sum_of_tightRow_eq_of_leakRow`, no count hypothesis)

A chart flat pair is exactly a solution of that system with a ZERO coordinate sum.  Hence

  `(∃ dt, IsChartFlatPair crux tightDir h dt)  ↔  Σ_c h_c N_cc = 0`

(`exists_chartFlatPair_iff_of_card_eq_six`).  The forward arrow needs neither the count nor the
annihilator.  The six directions the single-atom trace chain uses are `h = Pi.single a 1`, where
the scalar is `N_aa`, so the trace chain needs the six diagonal entries and nothing else.  The
weak commutation is EXACTLY the right hypothesis for the flat-pair chain: no weaker
condition suffices for all six atoms, and the remaining four of the nine commutation equations
are never spent.

## What this module lands, and what it does not buy

Every conditional theorem here has the same conclusion as a landed theorem and a strictly weaker
hypothesis, so each supersedes its ancestor, and each ancestor follows by
`weakChartCommutation_of_commute`.

The count-six rung takes the trace law as an open HYPOTHESIS, and the crux supplies the full
commutation to it.  Weakening a hypothesis INSIDE an open law makes that law harder to prove, not
easier, so this module does not make the rung cheaper.  What it does is measure the Grassmannian
BUDGET exactly.  A future argument that produces only the weak form — a second-order argument at
a count-six vertex, for instance — still gets its flat pairs.

The measured calibration of the defect identities is
`scratchpad/fakecrux/logs/sh6_defect_check.stdout`.
-/

namespace Gtz

open Matrix

/-! ## 1. The assembly is symmetric with no hypothesis -/

variable {size : ℕ} {activeIndex : Type*}

/-- **THE ASSEMBLY IS SYMMETRIC**, from its definition as a sum of rank-one squares and with no
stationarity hypothesis.  The landed `transpose_chartMultiplierAssembly_of_isChartStationaryData`
proves the same equation from a bundle that is not available at a bare crux. -/
theorem transpose_chartMultiplierAssembly_self (activeSet : Finset activeIndex)
    (activeWeight : activeIndex → ℝ) (tightDir : activeIndex → (Fin size → ℝ)) :
    (chartMultiplierAssembly activeSet activeWeight tightDir)ᵀ
      = chartMultiplierAssembly activeSet activeWeight tightDir := by
  ext rowIndex colIndex
  rw [Matrix.transpose_apply, chartMultiplierAssembly_apply, chartMultiplierAssembly_apply]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-! ## 2. The defect identity at the level-gap diagonal -/

variable (crux : SixThreeCrux)
variable {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)} {multiplier : Finset (Fin 6) → ℝ}

/-- **THE OFF-BLOCK OF A CRUX** `N = P Ξ (1 - P)`, an abbreviation for the crux chart and the
crux assembly.  Its diagonal is the whole Grassmannian content of the leak-row chain. -/
noncomputable def cruxOffBlock (tightDir : Finset (Fin 6) → (Fin 6 → ℝ))
    (multiplier : Finset (Fin 6) → ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  chartCommutatorBlock (chartPointOfDesign crux.design).chart
    (chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
      tightDir)

/-- The off-block has a zero trace, so its diagonal has five independent entries. -/
theorem trace_cruxOffBlock_eq_zero :
    Matrix.trace (cruxOffBlock crux tightDir multiplier) = 0 :=
  trace_chartCommutatorBlock_eq_zero (chartPointOfDesign crux.design).isIdempotent

/-- The off-block vanishes on the diagonal exactly when the weak commutation holds. -/
theorem weakChartCommutation_iff_cruxOffBlock_diag_eq_zero :
    WeakChartCommutation (chartPointOfDesign crux.design).chart
        (chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir)
      ↔ ∀ c : Fin 6, cruxOffBlock crux tightDir multiplier c c = 0 :=
  Iff.rfl

/-- The diagonal reading of the weak commutation at the crux abbreviation. -/
theorem cruxOffBlock_diag_eq_zero_of_weak
    (hweak : WeakChartCommutation (chartPointOfDesign crux.design).chart
      (chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
        tightDir))
    (c : Fin 6) :
    cruxOffBlock crux tightDir multiplier c c = 0 :=
  hweak c

/-- **THE DIAGONAL LAW OF THE CONJUGATED ASSEMBLY, WITH ITS EXACT DEFECT.**
`(M Ξ M)_cc = w_c (1 - w_c) / 6 - N_cc` with `M = P - diag w`, from tightness and the balance
alone.  The landed `levelGap_mul_assembly_mul_levelGap_apply` is the special case `N_cc = 0`,
and it asks for the full commutation, nine equations, to get it. -/
theorem levelGap_mul_assembly_mul_levelGap_apply_sub_defect
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (c : Fin 6) :
    (levelGap crux
        * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir * levelGap crux) c c
      = levelWeight crux c * (1 - levelWeight crux c) * (6 : ℝ)⁻¹
        - cruxOffBlock crux tightDir multiplier c c := by
  have hexpand : levelGap crux
      * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
        tightDir * levelGap crux
      = (chartPointOfDesign crux.design).chart
          * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
            tightDir * (chartPointOfDesign crux.design).chart
        - (chartPointOfDesign crux.design).chart
          * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
            tightDir * Matrix.diagonal (levelWeight crux)
        - Matrix.diagonal (levelWeight crux)
          * (chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
            tightDir * (chartPointOfDesign crux.design).chart)
        + Matrix.diagonal (levelWeight crux)
          * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
            tightDir * Matrix.diagonal (levelWeight crux) := by
    rw [levelGap]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  have hsymChart :
      (chartPointOfDesign crux.design).chartᵀ = (chartPointOfDesign crux.design).chart :=
    (chartPointOfDesign crux.design).isSymmetric
  have hsymAssembly :
      (chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
        tightDir)ᵀ
      = chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
        tightDir :=
    transpose_chartMultiplierAssembly_self _ _ _
  have hone : (chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design))
        multiplier tightDir * (chartPointOfDesign crux.design).chart) c c
      = levelWeight crux c * (6 : ℝ)⁻¹ :=
    assembly_mul_chart_apply crux htight hassembly c
  have htwo : ((chartPointOfDesign crux.design).chart
        * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir) c c
      = levelWeight crux c * (6 : ℝ)⁻¹ := by
    rw [chart_mul_assembly_diag_eq_assembly_mul_chart hsymChart hsymAssembly c]
    exact hone
  have hthree : ((chartPointOfDesign crux.design).chart
        * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir * (chartPointOfDesign crux.design).chart) c c
      = levelWeight crux c * (6 : ℝ)⁻¹ - cruxOffBlock crux tightDir multiplier c c := by
    rw [cruxOffBlock, chartCommutatorBlock_apply, htwo]
    ring
  have hfour : chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design))
      multiplier tightDir c c = (6 : ℝ)⁻¹ :=
    assembly_apply_self crux hassembly c
  rw [hexpand, Matrix.add_apply, Matrix.sub_apply, Matrix.sub_apply]
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
  rw [hone, htwo, hthree, hfour]
  ring

/-- **THE DIAGONAL LAW UNDER THE WEAK COMMUTATION.**  This supersedes
`levelGap_mul_assembly_mul_levelGap_apply`, which asks for the full commutation. -/
theorem levelGap_mul_assembly_mul_levelGap_apply_of_weak
    (hweak : WeakChartCommutation (chartPointOfDesign crux.design).chart
      (chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
        tightDir))
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (c : Fin 6) :
    (levelGap crux
        * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir * levelGap crux) c c
      = levelWeight crux c * (1 - levelWeight crux c) * (6 : ℝ)⁻¹ := by
  rw [levelGap_mul_assembly_mul_levelGap_apply_sub_defect crux htight hassembly c,
    cruxOffBlock_diag_eq_zero_of_weak crux hweak c]
  ring

/-! ## 3. The spill sums and the leak rows with their exact defects -/

/-- **THE MULTIPLIER MIXTURE OF THE SQUARED SPILLS, WITH ITS EXACT DEFECT.** -/
theorem sum_multiplier_spillSquare_eq_sub_defect
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (c : Fin 6) :
    ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      multiplier triple * spillSquare crux tightDir triple c
      = levelPairMass crux c * (6 : ℝ)⁻¹ - cruxOffBlock crux tightDir multiplier c c := by
  have hvalue := levelGap_mul_assembly_mul_levelGap_apply_sub_defect crux htight hassembly c
  have hsum := levelGap_mul_assembly_mul_levelGap_apply_eq_sum crux
    (multiplier := multiplier) (tightDir := tightDir) c
  rw [hsum] at hvalue
  rw [levelPairMass, ← hvalue]
  exact Finset.sum_congr rfl fun triple hmem => by
    rw [spillSquare_eq_levelSpill_sq crux htight hmem c]

/-- **THE MULTIPLIER MIXTURE OF THE SQUARED SPILLS, UNDER THE WEAK COMMUTATION.**  This
supersedes `sum_multiplier_spillSquare_eq`. -/
theorem sum_multiplier_spillSquare_eq_of_weak
    (hweak : WeakChartCommutation (chartPointOfDesign crux.design).chart
      (chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
        tightDir))
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (c : Fin 6) :
    ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      multiplier triple * spillSquare crux tightDir triple c
      = levelPairMass crux c * (6 : ℝ)⁻¹ := by
  rw [sum_multiplier_spillSquare_eq_sub_defect crux htight hassembly c,
    cruxOffBlock_diag_eq_zero_of_weak crux hweak c]
  ring

/-- **THE MULTIPLIER MIXTURE OF EVERY LEAK ENTRY IS THE OFF-BLOCK DIAGONAL.**  With no
Grassmannian hypothesis at all, `Σ_T μ_T L'[T, c] = N_cc`.  The landed
`sum_multiplier_leakEntry_eq_zero` is the special case `N_cc = 0`. -/
theorem sum_multiplier_leakEntry_eq_defect
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (c : Fin 6) :
    ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      multiplier triple * leakEntry crux tightDir triple c
      = cruxOffBlock crux tightDir multiplier c c := by
  have hsplit : ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      multiplier triple * leakEntry crux tightDir triple c
      = levelPairMass crux c * (∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
          multiplier triple * tightSquare tightDir triple c)
        - ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
          multiplier triple * spillSquare crux tightDir triple c := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun triple _ => by rw [leakEntry]; ring
  rw [hsplit, sum_multiplier_tightSquare_eq crux hassembly c,
    sum_multiplier_spillSquare_eq_sub_defect crux htight hassembly c]
  ring

/-- **THE MULTIPLIER MIXTURE OF EVERY LEAK ROW IS THE PAIRING OF THE DIRECTION WITH THE OFF-BLOCK
DIAGONAL.**  With no Grassmannian hypothesis, `Σ_T μ_T (L' h)_T = Σ_c h_c N_cc`.  This is the
whole Grassmannian content of the flat-pair chain. -/
theorem sum_multiplier_mul_leakRow_eq_defect
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (h : Fin 6 → ℝ) :
    ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      multiplier triple * leakRow crux tightDir triple h
      = ∑ c : Fin 6, h c * cruxOffBlock crux tightDir multiplier c c := by
  have hswap : ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * leakRow crux tightDir triple h
      = ∑ c : Fin 6, h c * ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * leakEntry crux tightDir triple c := by
    have hleft : ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * leakRow crux tightDir triple h
        = ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design), ∑ c : Fin 6,
          h c * (multiplier triple * leakEntry crux tightDir triple c) := by
      refine Finset.sum_congr rfl fun triple _ => ?_
      rw [leakRow_eq_sum_leakEntry, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by ring
    rw [hleft, Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => by rw [Finset.mul_sum]
  rw [hswap]
  exact Finset.sum_congr rfl fun c _ => by
    rw [sum_multiplier_leakEntry_eq_defect crux htight hassembly c]

/-- **THE MULTIPLIER MIXTURE ANNIHILATES EVERY LEAK ROW, UNDER THE WEAK COMMUTATION.**  This
supersedes `sum_multiplier_mul_leakRow_eq_zero`. -/
theorem sum_multiplier_mul_leakRow_eq_zero_of_weak
    (hweak : WeakChartCommutation (chartPointOfDesign crux.design).chart
      (chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
        tightDir))
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (h : Fin 6 → ℝ) :
    ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      multiplier triple * leakRow crux tightDir triple h = 0 := by
  rw [sum_multiplier_mul_leakRow_eq_defect crux htight hassembly h]
  exact Finset.sum_eq_zero fun c _ => by
    rw [cruxOffBlock_diag_eq_zero_of_weak crux hweak c, mul_zero]

/-! ## 4. The coordinate sum of a row solution, and the characterization -/

/-- **THE COORDINATE SUM OF EVERY ROW SOLUTION IS TWELVE TIMES THE PAIRING.**  If a weight
direction `dt` solves the tight-square rows `Y' dt = 2 L' h` at every active triple, then
`Σ_c dt_c = 12 Σ_c h_c N_cc`, from tightness and the balance alone.  Neither the count nor the
annihilator clause enters. -/
theorem sum_of_tightRow_eq_of_leakRow
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (h dt : Fin 6 → ℝ)
    (hrows : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      tightRow tightDir triple dt = 2 * leakRow crux tightDir triple h) :
    ∑ c : Fin 6, dt c
      = 12 * ∑ c : Fin 6, h c * cruxOffBlock crux tightDir multiplier c c := by
  have hmix : ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      multiplier triple * tightRow tightDir triple dt = (6 : ℝ)⁻¹ * ∑ c : Fin 6, dt c := by
    have hleft : ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * tightRow tightDir triple dt
        = ∑ c : Fin 6, dt c * ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
          multiplier triple * tightSquare tightDir triple c := by
      have hstep : ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
          multiplier triple * tightRow tightDir triple dt
          = ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design), ∑ c : Fin 6,
            dt c * (multiplier triple * tightSquare tightDir triple c) := by
        refine Finset.sum_congr rfl fun triple _ => ?_
        rw [tightRow, Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ => by ring
      rw [hstep, Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ => by rw [Finset.mul_sum]
    rw [hleft, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by
      rw [sum_multiplier_tightSquare_eq crux hassembly c]; ring
  have hleak : ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      multiplier triple * tightRow tightDir triple dt
      = 2 * ∑ c : Fin 6, h c * cruxOffBlock crux tightDir multiplier c c := by
    rw [Finset.sum_congr rfl fun triple hT => by rw [hrows triple hT],
      show ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
          multiplier triple * (2 * leakRow crux tightDir triple h)
        = 2 * ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
          multiplier triple * leakRow crux tightDir triple h from by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun triple _ => by ring,
      sum_multiplier_mul_leakRow_eq_defect crux htight hassembly h]
  rw [hmix] at hleak
  linarith [hleak]

/-- **THE FLAT PAIR EXISTS IF THE PAIRING VANISHES.**  At count six with the annihilator clause,
the tight-square system is solvable, and its solution has a zero coordinate sum exactly when
`Σ_c h_c N_cc = 0`. -/
theorem exists_chartFlatPair_of_card_eq_six_of_pairing_eq_zero
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hannihilator : ∀ direction : Fin 6 → ℝ, (∑ atomIndex : Fin 6, direction atomIndex = 0) →
      (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        ∑ atomIndex : Fin 6, direction atomIndex * tightDir triple atomIndex ^ 2 = 0) →
      direction = 0)
    (hsix : (chartArgmaxFamily (chartPointOfDesign crux.design)).card = 6)
    (h : Fin 6 → ℝ)
    (hpair : ∑ c : Fin 6, h c * cruxOffBlock crux tightDir multiplier c c = 0) :
    ∃ dt : Fin 6 → ℝ, IsChartFlatPair crux tightDir h dt
      ∧ ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        tightRow tightDir triple dt = 2 * leakRow crux tightDir triple h := by
  obtain ⟨dt, hdt⟩ := exists_tightRow_eq_of_card_eq_six crux hassembly hannihilator hsix
    (fun triple => 2 * leakRow crux tightDir triple h)
  refine ⟨dt, ⟨?_, fun triple hT => (hdt triple hT).symm⟩, hdt⟩
  rw [sum_of_tightRow_eq_of_leakRow crux (multiplier := multiplier) htight hassembly h dt hdt,
    hpair, mul_zero]

/-- **THE PAIRING VANISHES IF A FLAT PAIR EXISTS.**  This arrow needs neither the count nor the
annihilator clause. -/
theorem pairing_eq_zero_of_exists_chartFlatPair
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (h : Fin 6 → ℝ)
    (hexists : ∃ dt : Fin 6 → ℝ, IsChartFlatPair crux tightDir h dt) :
    ∑ c : Fin 6, h c * cruxOffBlock crux tightDir multiplier c c = 0 := by
  obtain ⟨dt, hsum, hrows⟩ := hexists
  have hkey := sum_of_tightRow_eq_of_leakRow crux (multiplier := multiplier) htight hassembly h dt
    (fun triple hT => (hrows triple hT).symm)
  rw [hsum] at hkey
  linarith [hkey]

/-- **THE CHARACTERIZATION.**  At a count-six crux with the annihilator clause, a chart flat pair
in the frame direction `h` exists IF AND ONLY IF the off-block diagonal is orthogonal to `h`. -/
theorem exists_chartFlatPair_iff_of_card_eq_six
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hannihilator : ∀ direction : Fin 6 → ℝ, (∑ atomIndex : Fin 6, direction atomIndex = 0) →
      (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        ∑ atomIndex : Fin 6, direction atomIndex * tightDir triple atomIndex ^ 2 = 0) →
      direction = 0)
    (hsix : (chartArgmaxFamily (chartPointOfDesign crux.design)).card = 6)
    (h : Fin 6 → ℝ) :
    (∃ dt : Fin 6 → ℝ, IsChartFlatPair crux tightDir h dt)
      ↔ ∑ c : Fin 6, h c * cruxOffBlock crux tightDir multiplier c c = 0 := by
  constructor
  · exact pairing_eq_zero_of_exists_chartFlatPair crux htight hassembly h
  · intro hpair
    obtain ⟨dt, hflat, -⟩ := exists_chartFlatPair_of_card_eq_six_of_pairing_eq_zero crux htight
      hassembly hannihilator hsix h hpair
    exact ⟨dt, hflat⟩

/-- **THE ATOM DIRECTIONS READ ONE DIAGONAL ENTRY.**  For `h = Pi.single a 1` the pairing is
`N_aa`, so the flat pair the single-atom trace chain needs at the atom `a` costs exactly the one
scalar `N_aa` and nothing more. -/
theorem pairing_single_eq_diag (atomIndex : Fin 6) :
    ∑ c : Fin 6, (Pi.single atomIndex 1 : Fin 6 → ℝ) c
        * cruxOffBlock crux tightDir multiplier c c
      = cruxOffBlock crux tightDir multiplier atomIndex atomIndex := by
  rw [Finset.sum_eq_single atomIndex]
  · rw [Pi.single_eq_same, one_mul]
  · intro c _ hne
    rw [Pi.single_eq_of_ne hne, zero_mul]
  · intro hmem
    exact absurd (Finset.mem_univ atomIndex) hmem

/-! ## 5. The weak commutation, and the landed statements -/

/-- **EVERY FRAME DIRECTION CARRIES A CHART FLAT PAIR AT COUNT SIX, UNDER THE WEAK COMMUTATION.**
This supersedes `exists_chartFlatPair_of_card_eq_six`, which asks for the full commutation. -/
theorem exists_chartFlatPair_of_card_eq_six_of_weak
    (hweak : WeakChartCommutation (chartPointOfDesign crux.design).chart
      (chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
        tightDir))
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hannihilator : ∀ direction : Fin 6 → ℝ, (∑ atomIndex : Fin 6, direction atomIndex = 0) →
      (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        ∑ atomIndex : Fin 6, direction atomIndex * tightDir triple atomIndex ^ 2 = 0) →
      direction = 0)
    (hsix : (chartArgmaxFamily (chartPointOfDesign crux.design)).card = 6)
    (h : Fin 6 → ℝ) :
    ∃ dt : Fin 6 → ℝ, IsChartFlatPair crux tightDir h dt
      ∧ ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        tightRow tightDir triple dt = 2 * leakRow crux tightDir triple h :=
  exists_chartFlatPair_of_card_eq_six_of_pairing_eq_zero crux htight hassembly hannihilator hsix h
    (Finset.sum_eq_zero fun c _ => by
      rw [cruxOffBlock_diag_eq_zero_of_weak crux hweak c, mul_zero])

/-- **THE CRUX LAW AT COUNT SIX, UNDER THE WEAK COMMUTATION.**  This supersedes
`SixThreeCrux.spillCombo_lt_tightCombo_of_card_eq_six`. -/
theorem SixThreeCrux.spillCombo_lt_tightCombo_of_card_eq_six_of_weak
    (hweak : WeakChartCommutation (chartPointOfDesign crux.design).chart
      (chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
        tightDir))
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hannihilator : ∀ direction : Fin 6 → ℝ, (∑ atomIndex : Fin 6, direction atomIndex = 0) →
      (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        ∑ atomIndex : Fin 6, direction atomIndex * tightDir triple atomIndex ^ 2 = 0) →
      direction = 0)
    (hsix : (chartArgmaxFamily (chartPointOfDesign crux.design)).card = 6)
    (g : Finset (Fin 6) → ℝ)
    (hleak : ∃ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      leakRow crux tightDir triple (fun c => 6 * tightCombo crux tightDir g c) ≠ 0) :
    ∑ c : Fin 6, spillCombo crux tightDir g c * tightCombo crux tightDir g c
      < ∑ c : Fin 6, levelPairMass crux c * tightCombo crux tightDir g c ^ 2 := by
  obtain ⟨dt, hflat, hrows⟩ := exists_chartFlatPair_of_card_eq_six_of_weak crux hweak htight
    hassembly hannihilator hsix (fun c => 6 * tightCombo crux tightDir g c)
  refine crux.spillCombo_lt_tightCombo_of_chartFlatPair htight g dt hflat ?_
  obtain ⟨triple, hT, hne⟩ := hleak
  intro hzero
  refine hne ?_
  have hrow := hrows triple hT
  rw [hzero] at hrow
  rw [tightRow] at hrow
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero] at hrow
  linarith [hrow]

/-- The landed `exists_chartFlatPair_of_card_eq_six` is the weak version at a full commutation. -/
theorem exists_chartFlatPair_of_card_eq_six_of_commute
    (hcommute : (chartPointOfDesign crux.design).chart
        * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir
        = chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir * (chartPointOfDesign crux.design).chart)
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hannihilator : ∀ direction : Fin 6 → ℝ, (∑ atomIndex : Fin 6, direction atomIndex = 0) →
      (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        ∑ atomIndex : Fin 6, direction atomIndex * tightDir triple atomIndex ^ 2 = 0) →
      direction = 0)
    (hsix : (chartArgmaxFamily (chartPointOfDesign crux.design)).card = 6)
    (h : Fin 6 → ℝ) :
    ∃ dt : Fin 6 → ℝ, IsChartFlatPair crux tightDir h dt
      ∧ ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        tightRow tightDir triple dt = 2 * leakRow crux tightDir triple h :=
  exists_chartFlatPair_of_card_eq_six_of_weak crux
    (weakChartCommutation_of_commute (chartPointOfDesign crux.design).isIdempotent hcommute)
    htight hassembly hannihilator hsix h

/-- **THE WEAK COMMUTATION IS NECESSARY AS WELL AS SUFFICIENT.**  If a chart flat pair exists at
every one of the six atom directions, then the off-block diagonal vanishes, which is the weak
commutation.  So the flat-pair chain of the single-atom trace form spends exactly five of the
nine commutation equations and never more. -/
theorem weakChartCommutation_of_forall_exists_chartFlatPair_single
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hflat : ∀ atomIndex : Fin 6,
      ∃ dt : Fin 6 → ℝ, IsChartFlatPair crux tightDir (Pi.single atomIndex 1) dt) :
    WeakChartCommutation (chartPointOfDesign crux.design).chart
      (chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
        tightDir) := by
  intro atomIndex
  show cruxOffBlock crux tightDir multiplier atomIndex atomIndex = 0
  have hpair := pairing_eq_zero_of_exists_chartFlatPair crux (multiplier := multiplier) htight
    hassembly (Pi.single atomIndex 1) (hflat atomIndex)
  rw [pairing_single_eq_diag crux atomIndex] at hpair
  exact hpair

/-! ## 6. The level flip carries the same defect, and closes under the weak form

`Gtz/Wave/LevelFlipSelection.lean` transports the stationary selection through the flip
`P_E = -N M⁻¹ N + D_w`.  Two clauses of the transported package read the bottom lemma of this
module, so both acquire the SAME defect and both close under the weak commutation.

* the flipped balance `Σ_U μ^E_U (y^E_U)_c² = 1/6 - N_cc / m_c`
* the flipped normalization `Σ_U μ^E_U = 1 - Σ_c N_cc / m_c`.

Since `Σ_c N_cc = 0` identically, the second defect is a WEIGHTED sum of the six numbers with
weights `1/m_c`, so it vanishes when the six level pair masses are equal even without the weak
form.  The record's flip package spends the same five conditions and no more. -/

/-- **THE FLIPPED BALANCE, WITH ITS EXACT DEFECT.**  From tightness and the balance alone. -/
theorem flipAssembly_diagonal_sub_defect
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (c : Fin 6) :
    ∑ selected ∈ (chartArgmaxFamily (chartPointOfDesign crux.design)).image (·ᶜ),
        flipMultiplier crux tightDir multiplier selected
          * flipTightDir crux tightDir selected c ^ 2
      = (6 : ℝ)⁻¹ - cruxOffBlock crux tightDir multiplier c c / levelPairMass crux c := by
  have hdiag : chartMultiplierAssembly
      ((chartArgmaxFamily (chartPointOfDesign crux.design)).image (·ᶜ))
      (flipMultiplier crux tightDir multiplier) (flipTightDir crux tightDir) c c
      = ∑ selected ∈ (chartArgmaxFamily (chartPointOfDesign crux.design)).image (·ᶜ),
          flipMultiplier crux tightDir multiplier selected
            * flipTightDir crux tightDir selected c ^ 2 := by
    rw [chartMultiplierAssembly_apply]
    simp only [← sq]
  have hassoc : levelScalingInv crux * levelGap crux
      * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
        tightDir * levelGap crux * levelScalingInv crux
      = levelScalingInv crux * (levelGap crux
        * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir * levelGap crux) * levelScalingInv crux := by
    simp only [Matrix.mul_assoc]
  have hn := mul_pos (levelWeight_pos crux c) (sub_pos.mpr (levelWeight_lt_one crux c))
  have hsq := Real.sq_sqrt hn.le
  rw [← hdiag, flipAssembly_eq crux htight, hassoc, levelScalingInv, Matrix.mul_diagonal,
    Matrix.diagonal_mul,
    levelGap_mul_assembly_mul_levelGap_apply_sub_defect crux htight hassembly c, levelPairMass]
  have hroot : (Real.sqrt (levelWeight crux c * (1 - levelWeight crux c)))⁻¹
      * ((levelWeight crux c * (1 - levelWeight crux c)) * (6 : ℝ)⁻¹
        - cruxOffBlock crux tightDir multiplier c c)
      * (Real.sqrt (levelWeight crux c * (1 - levelWeight crux c)))⁻¹
      = ((levelWeight crux c * (1 - levelWeight crux c)) * (6 : ℝ)⁻¹
          - cruxOffBlock crux tightDir multiplier c c)
        / Real.sqrt (levelWeight crux c * (1 - levelWeight crux c)) ^ 2 := by
    field_simp
  rw [hroot, hsq, sub_div, mul_comm (levelWeight crux c * (1 - levelWeight crux c)) ((6 : ℝ)⁻¹),
    mul_div_assoc, div_self hn.ne', mul_one]

/-- **THE FLIPPED BALANCE UNDER THE WEAK COMMUTATION.**  This supersedes
`flipAssembly_diagonal`, which asks for the full commutation. -/
theorem flipAssembly_diagonal_of_weak
    (hweak : WeakChartCommutation (chartPointOfDesign crux.design).chart
      (chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
        tightDir))
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (c : Fin 6) :
    ∑ selected ∈ (chartArgmaxFamily (chartPointOfDesign crux.design)).image (·ᶜ),
        flipMultiplier crux tightDir multiplier selected
          * flipTightDir crux tightDir selected c ^ 2
      = (6 : ℝ)⁻¹ := by
  rw [flipAssembly_diagonal_sub_defect crux htight hassembly c,
    cruxOffBlock_diag_eq_zero_of_weak crux hweak c, zero_div, sub_zero]

/-- **THE FLIPPED NORMALIZATION, WITH ITS EXACT DEFECT.**  `Σ_U μ^E_U = 1 - Σ_c N_cc / m_c`.
The defect is a weighted sum of the six off-block diagonal entries, whose PLAIN sum vanishes
identically, so equal level pair masses kill it without the weak form. -/
theorem sum_flipMultiplier_eq_sub_defect
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹) :
    ∑ selected ∈ (chartArgmaxFamily (chartPointOfDesign crux.design)).image (·ᶜ),
        flipMultiplier crux tightDir multiplier selected
      = 1 - ∑ c : Fin 6, cruxOffBlock crux tightDir multiplier c c / levelPairMass crux c := by
  rw [Finset.sum_image (fun _ _ _ _ heq => compl_injective heq)]
  simp only [flipMultiplier, compl_compl, spillNorm_sq]
  have hnorm : ∀ triple, scaledSpill crux tightDir triple ⬝ᵥ scaledSpill crux tightDir triple
      = ∑ c, levelSpill crux tightDir triple c ^ 2
          / (levelWeight crux c * (1 - levelWeight crux c)) := by
    intro triple
    rw [dotProduct]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← sq, scaledSpill_apply_sq]
  simp only [hnorm, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hcol : ∀ c : Fin 6, ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      multiplier triple * (levelSpill crux tightDir triple c ^ 2
        / (levelWeight crux c * (1 - levelWeight crux c)))
      = (6 : ℝ)⁻¹ - cruxOffBlock crux tightDir multiplier c c / levelPairMass crux c := by
    intro c
    have hn := mul_pos (levelWeight_pos crux c) (sub_pos.mpr (levelWeight_lt_one crux c))
    have hkey := levelGap_mul_assembly_mul_levelGap_apply_sub_defect crux htight hassembly c
    rw [levelGap_mul_assembly_mul_levelGap_apply_eq_sum] at hkey
    have hstep : ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
          multiplier triple * (levelSpill crux tightDir triple c ^ 2
            / (levelWeight crux c * (1 - levelWeight crux c)))
        = (∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
            multiplier triple * levelSpill crux tightDir triple c ^ 2)
            / (levelWeight crux c * (1 - levelWeight crux c)) := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun triple _ => by ring
    rw [hstep, hkey, levelPairMass, sub_div,
      mul_comm (levelWeight crux c * (1 - levelWeight crux c)) ((6 : ℝ)⁻¹),
      mul_div_assoc, div_self hn.ne', mul_one]
  rw [Finset.sum_congr rfl fun c _ => hcol c, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-- **THE FLIPPED NORMALIZATION UNDER THE WEAK COMMUTATION.**  This supersedes
`sum_flipMultiplier`, which asks for the full commutation. -/
theorem sum_flipMultiplier_of_weak
    (hweak : WeakChartCommutation (chartPointOfDesign crux.design).chart
      (chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
        tightDir))
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹) :
    ∑ selected ∈ (chartArgmaxFamily (chartPointOfDesign crux.design)).image (·ᶜ),
        flipMultiplier crux tightDir multiplier selected = 1 := by
  rw [sum_flipMultiplier_eq_sub_defect crux htight hassembly]
  rw [Finset.sum_eq_zero fun c _ => by
    rw [cruxOffBlock_diag_eq_zero_of_weak crux hweak c, zero_div], sub_zero]

/-! ## 7. The count-six rung restated under the weak commutation

The brief of this module names one open item: until the flat-pair existence is settled under
the weak form, the count-six rung is not restated under it.  Section 5 settles the existence,
and this section carries the restatement through.

WHAT THE RESTATEMENT IS, AND WHAT IT IS NOT.  `SingleAtomTraceLawSixThree` is an OPEN law, and a
crux supplies the FULL commutation to it.  A law with a WEAKER internal hypothesis asserts more,
so `SingleAtomTraceLawSixThreeWeak` is a STRONGER conjecture and is harder to prove, not easier.
The value of the restatement is not a cheaper rung.  It is the BUDGET: the whole chain from the
first-order data to the rung now runs on the five conditions `N_cc = 0`, and section 5 shows
that five is exactly the right number, because the six flat pairs exist if and only if those
five hold.  The four remaining equations of the nine are never spent. -/

/-- The two assemblies of the tree are the same matrix, written with two index conventions. -/
theorem chartAssemblyMatrix_eq_chartMultiplierAssembly_self (family : Finset (Finset (Fin 6)))
    (coeff : Finset (Fin 6) → ℝ) (dir : Finset (Fin 6) → (Fin 6 → ℝ)) :
    chartAssemblyMatrix family coeff dir = chartMultiplierAssembly family coeff dir :=
  rfl

/-- **THE SINGLE-ATOM TRACE LAW, UNDER THE WEAK COMMUTATION.**  The same statement as
`SingleAtomTraceLawSixThree` with the Grassmannian hypothesis weakened from the nine equations
`P Ξ = Ξ P` to the five conditions `(P Ξ (1 - P))_cc = 0`. -/
def SingleAtomTraceLawSixThreeWeak : Prop :=
  ∀ crux : SixThreeCrux, (chartArgmaxFamily (chartPointOfDesign crux.design)).card = 6 →
    ∀ (tightDir : Finset (Fin 6) → (Fin 6 → ℝ)) (multiplier : Finset (Fin 6) → ℝ),
      (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        IsChartTightDirection (chartPointOfDesign crux.design).chart
          (chartPointOfDesign crux.design).weight
          (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple)) →
      (∀ atomIndex : Fin 6,
        ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
          multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹) →
      (∀ direction : Fin 6 → ℝ, (∑ atomIndex : Fin 6, direction atomIndex = 0) →
        (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
          ∑ atomIndex : Fin 6, direction atomIndex * tightDir triple atomIndex ^ 2 = 0) →
        direction = 0) →
      (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design), 0 ≤ multiplier triple) →
      (∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design), multiplier triple = 1) →
      (∑ atomIndex : Fin 6, (chartPointOfDesign crux.design).weight atomIndex = 1) →
      WeakChartCommutation (chartPointOfDesign crux.design).chart
        (chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir) →
      ∀ weightDir : Fin 6 → Fin 6 → ℝ,
        (∀ atomIndex : Fin 6,
          IsChartFlatPair crux tightDir (Pi.single atomIndex 1) (weightDir atomIndex)) →
        ∀ inv : Finset (Fin 6) → Matrix (Fin 6) (Fin 6) ℝ,
          (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
            IsEBRowPseudoInverse (chartShiftedGap (chartPointOfDesign crux.design).chart
              (chartPointOfDesign crux.design).weight
              (chartObjective (chartPointOfDesign crux.design))) triple (tightDir triple)
              (inv triple)) →
          singleAtomTotal (chartPointOfDesign crux.design)
            (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier tightDir inv
            weightDir < 0

/-- The weak law implies the landed law, by `weakChartCommutation_of_commute`. -/
theorem singleAtomTraceLawSixThree_of_weak (hlaw : SingleAtomTraceLawSixThreeWeak) :
    SingleAtomTraceLawSixThree := by
  intro crux hcount tightDir multiplier htight hassembly hannihilator hnonneg hmulSum hweightSum
    hcommute weightDir hflat inv hpi
  exact hlaw crux hcount tightDir multiplier htight hassembly hannihilator hnonneg hmulSum
    hweightSum
    (weakChartCommutation_of_commute (chartPointOfDesign crux.design).isIdempotent hcommute)
    weightDir hflat inv hpi

/-- **THE COUNT-SIX RUNG FROM THE WEAK SINGLE-ATOM TRACE LAW.**  Every step of the chain now
runs on the five conditions: the curvature trace by
`sum_averageCurvature_single_eq_third_sub_of_weak`, the spill sum by
`sum_multiplier_mul_spill_sq_eq_of_weak`, and the six flat pairs by
`exists_chartFlatPair_of_card_eq_six_of_weak` of this module. -/
theorem isSixThreeActiveCountExcluded_six_of_singleAtomTrace_weak
    (hlaw : SingleAtomTraceLawSixThreeWeak) (hdata : PseudoInverseDataSixThree) :
    IsSixThreeActiveCountExcluded 6 :=
  isSixThreeActiveCountExcluded_six_of_singleAtomTrace (singleAtomTraceLawSixThree_of_weak hlaw)
    hdata

/-- **THE MASS FORM OF THE LAW UNDER THE WEAK COMMUTATION.**  This supersedes
`singleAtomTotal_neg_iff`, which asks for the full commutation. -/
theorem singleAtomTotal_neg_iff_of_weak (point : ChartPoint 6 3)
    {family : Finset (Finset (Fin 6))} {multiplier : Finset (Fin 6) → ℝ}
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ family,
      IsChartTightDirection point.chart point.weight (chartObjective point) triple
        (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ family, multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hweak : WeakChartCommutation point.chart
      (chartAssemblyMatrix family multiplier tightDir))
    (inv : Finset (Fin 6) → Matrix (Fin 6) (Fin 6) ℝ) (weightDir : Fin 6 → Fin 6 → ℝ) :
    singleAtomTotal point family multiplier tightDir inv weightDir < 0
      ↔ 1 / 3 - chartObjective point
          < pseudoInverseMass point family multiplier tightDir inv weightDir := by
  rw [singleAtomTotal_eq_third_sub_sub_of_weak point htight hassembly hweak]
  constructor <;> intro h <;> linarith

/-- **THE SAME UNDER THE SINGLE TRACE-DEFECT SCALAR.**  The curvature trace needs only the one
number `Σ_a P_aa N_aa = 0`, so the mass form does too.  The FLAT PAIRS still need the five, by
`exists_chartFlatPair_iff_of_card_eq_six`, so this is not a one-condition rung. -/
theorem singleAtomTotal_neg_iff_of_traceDefect (point : ChartPoint 6 3)
    {family : Finset (Finset (Fin 6))} {multiplier : Finset (Fin 6) → ℝ}
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ family,
      IsChartTightDirection point.chart point.weight (chartObjective point) triple
        (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ family, multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hdefect : chartCommutatorTraceDefect point.chart
      (chartAssemblyMatrix family multiplier tightDir) = 0)
    (inv : Finset (Fin 6) → Matrix (Fin 6) (Fin 6) ℝ) (weightDir : Fin 6 → Fin 6 → ℝ) :
    singleAtomTotal point family multiplier tightDir inv weightDir < 0
      ↔ 1 / 3 - chartObjective point
          < pseudoInverseMass point family multiplier tightDir inv weightDir := by
  rw [singleAtomTotal_eq_third_sub_sub_of_traceDefect point htight hassembly hdefect]
  constructor <;> intro h <;> linarith

/-! ## 8. Which directions are free, and which cost the weak form

The characterization of section 4 makes the admissible directions a HYPERPLANE.  The pairing
`h ↦ Σ_c h_c N_cc` is a linear functional, and its kernel always contains the constants, because
`Σ_c N_cc = tr N = 0` identically.  So at EVERY count-six crux with the annihilator clause, and
with NO Grassmannian hypothesis whatever:

* every CONSTANT direction carries a flat pair, free of charge,
* the direction `e_a - e_b` carries one exactly when `N_aa = N_bb`,
* the six atom directions all carry one exactly under the weak commutation.

The admissible set is a subspace of codimension at most one, and it is the whole space
exactly on the weak set. -/

/-- The pairing is additive in the direction. -/
theorem cruxPairing_add (first second : Fin 6 → ℝ) :
    ∑ c : Fin 6, (first c + second c) * cruxOffBlock crux tightDir multiplier c c
      = (∑ c : Fin 6, first c * cruxOffBlock crux tightDir multiplier c c)
        + ∑ c : Fin 6, second c * cruxOffBlock crux tightDir multiplier c c := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ => by ring

/-- The pairing is homogeneous in the direction. -/
theorem cruxPairing_smul (factor : ℝ) (direction : Fin 6 → ℝ) :
    ∑ c : Fin 6, (factor * direction c) * cruxOffBlock crux tightDir multiplier c c
      = factor * ∑ c : Fin 6, direction c * cruxOffBlock crux tightDir multiplier c c := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => by ring

/-- **THE CONSTANTS ARE IN THE KERNEL OF THE PAIRING**, because the off-block has zero trace. -/
theorem cruxPairing_const_eq_zero (factor : ℝ) :
    ∑ c : Fin 6, factor * cruxOffBlock crux tightDir multiplier c c = 0 := by
  rw [← Finset.mul_sum]
  have htrace : ∑ c : Fin 6, cruxOffBlock crux tightDir multiplier c c = 0 :=
    trace_cruxOffBlock_eq_zero crux
  rw [htrace, mul_zero]

/-- **EVERY CONSTANT DIRECTION CARRIES A FLAT PAIR, WITH NO GRASSMANNIAN HYPOTHESIS.**  The
count and the annihilator clause are all that is needed. -/
theorem exists_chartFlatPair_const_of_card_eq_six
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hannihilator : ∀ direction : Fin 6 → ℝ, (∑ atomIndex : Fin 6, direction atomIndex = 0) →
      (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        ∑ atomIndex : Fin 6, direction atomIndex * tightDir triple atomIndex ^ 2 = 0) →
      direction = 0)
    (hsix : (chartArgmaxFamily (chartPointOfDesign crux.design)).card = 6)
    (factor : ℝ) :
    ∃ dt : Fin 6 → ℝ, IsChartFlatPair crux tightDir (fun _ => factor) dt
      ∧ ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        tightRow tightDir triple dt
          = 2 * leakRow crux tightDir triple (fun _ => factor) :=
  exists_chartFlatPair_of_card_eq_six_of_pairing_eq_zero crux htight hassembly hannihilator hsix
    (fun _ => factor) (cruxPairing_const_eq_zero crux factor)

/-- The pairing of a difference of two atom directions is the difference of two entries. -/
theorem pairing_sub_single_eq_sub (first second : Fin 6) :
    ∑ c : Fin 6, ((Pi.single first 1 : Fin 6 → ℝ) c - (Pi.single second 1 : Fin 6 → ℝ) c)
        * cruxOffBlock crux tightDir multiplier c c
      = cruxOffBlock crux tightDir multiplier first first
        - cruxOffBlock crux tightDir multiplier second second := by
  have hsplit : ∑ c : Fin 6,
        ((Pi.single first 1 : Fin 6 → ℝ) c - (Pi.single second 1 : Fin 6 → ℝ) c)
          * cruxOffBlock crux tightDir multiplier c c
      = (∑ c : Fin 6, (Pi.single first 1 : Fin 6 → ℝ) c
            * cruxOffBlock crux tightDir multiplier c c)
        - ∑ c : Fin 6, (Pi.single second 1 : Fin 6 → ℝ) c
            * cruxOffBlock crux tightDir multiplier c c := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun c _ => by ring
  rw [hsplit, pairing_single_eq_diag crux first, pairing_single_eq_diag crux second]

/-- **THE DIFFERENCE OF TWO ATOM DIRECTIONS CARRIES A FLAT PAIR EXACTLY WHEN THE TWO OFF-BLOCK
ENTRIES AGREE.**  So the whole Grassmannian cost of the atom directions is the SPREAD of the six
numbers `N_cc`, and not their size. -/
theorem exists_chartFlatPair_sub_single_iff_of_card_eq_six
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hannihilator : ∀ direction : Fin 6 → ℝ, (∑ atomIndex : Fin 6, direction atomIndex = 0) →
      (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        ∑ atomIndex : Fin 6, direction atomIndex * tightDir triple atomIndex ^ 2 = 0) →
      direction = 0)
    (hsix : (chartArgmaxFamily (chartPointOfDesign crux.design)).card = 6)
    (first second : Fin 6) :
    (∃ dt : Fin 6 → ℝ, IsChartFlatPair crux tightDir
        (fun c => (Pi.single first 1 : Fin 6 → ℝ) c - (Pi.single second 1 : Fin 6 → ℝ) c) dt)
      ↔ cruxOffBlock crux tightDir multiplier first first
          = cruxOffBlock crux tightDir multiplier second second := by
  rw [exists_chartFlatPair_iff_of_card_eq_six crux (multiplier := multiplier) htight hassembly
    hannihilator hsix, pairing_sub_single_eq_sub crux first second]
  constructor <;> intro h <;> linarith

end Gtz
