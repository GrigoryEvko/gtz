import Gtz.Wave.LeakResolvent

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

/-!
# The tight law and the spill law of an active triple

Two probability distributions sit inside every stationary datum, and every operator form of the
count-six rung throws them away.  This module states them and their exact dictionary against the
unnormalized objects of `Gtz/Wave/AffineSandwich.lean`.

## The two laws

At an active triple `T` with unit tight direction `y_T`:

* the TIGHT LAW `E_T(c) = y_{T,c}²` is a probability on `T`, because `y_T` is a unit vector on its
  triple (`Gtz.sum_tightSquare_eq_one`),
* the SPILL LAW `F_T(c) = σ_{T,c}² / m_T` is a probability on the complement of `T`, with the
  spill mass `m_T = Σ_c σ_{T,c}²` (`Gtz.sum_spillProb_eq_one`).

The two supports never meet.  The mass identity is the row law `L' 1 = 0` of the leak matrix:

    m_T = E_T[n²],   n_c² = w_c (1 - w_c)      (`Gtz.spillMass_eq_tightRow_pairMass`).

It makes the TILTED TIGHT LAW `Ê_T(c) = n_c² E_T(c) / m_T` a probability on `T` as well
(`Gtz.sum_tiltTight_eq_one`), and it puts the leak row in the form

    (L' h)_T = m_T (Ê_T[h] - F_T[h])           (`Gtz.leakRow_eq_spillMass_mul_sub`),

a difference of two probability laws on complementary supports, at total variation distance one.
The flatness of a chart flat pair reads

    2 (E_T[n² h] - E_T[n²] F_T[h]) = E_T[dt]   (`Gtz.isChartFlatPair_iff_prob`).

## The two normalizations

The weight equations say that the multiplier mixture of the tight laws is the uniform law on the
six atoms, `6 Σ_T μ_T E_T = 1` (the hypothesis `hassembly`).  The diagonal law of the conjugated
assembly says that the multiplier mixture of the spill laws is the pair mass,
`6 Σ_T μ_T m_T F_T(c) = n_c²` (`Gtz.sum_multiplier_spillSquare_eq`).  The multipliers are a probability, by the landed
`Gtz.sum_multiplier_eq_one_of_assembly` whose unit clause `Gtz.sum_tightSquare_eq_one` supplies.
The two couplings

    A[T,c] = 6 μ_T m_T Ê_T(c)   on the incidence pattern,
    B[T,c] = 6 μ_T m_T F_T(c)   off it

have the SAME row marginals and the SAME column marginals
(`Gtz.sum_multiplier_spillMass_mul_tiltTight_eq`).

## What the couplings give

Two Hall bounds follow, one for each coupling.  For every set `U` of active triples

    6 Σ_{T ∈ U} μ_T ≤ card (⋃_{T ∈ U} T),
    6 Σ_{T ∈ U} μ_T m_T ≤ Σ_{c ∈ D} n_c²   for every `D` that contains every complement `Tᶜ`,

(`Gtz.six_mul_sum_multiplier_le_card_biUnion`, `Gtz.six_mul_sum_multiplier_mul_spillMass_le`).  At
one triple the first reads `μ_T ≤ 1/2` (`Gtz.multiplier_le_half`).

## The crux law without an inverse

The landed `Gtz.SixThreeCrux.pos_dotProduct_of_chartFlatPair` becomes, at the frame direction
`h_c = 6 Σ_T μ_T f_T E_T(c)` of a family weight `f`, an inequality between two quadratic forms in
the raw squares, with no inverse and no pseudo-inverse:

    Σ_c (Σ_T g_T σ_{T,c}²)(Σ_T g_T y_{T,c}²)  <  Σ_c n_c² (Σ_T g_T y_{T,c}²)²,   g_T = μ_T f_T

(`Gtz.SixThreeCrux.spillCombo_lt_tightCombo_of_chartFlatPair`).  It is the congruence of the landed
`sym(M_L) ⪰ 0` by the tight-square matrix, and the diagonal of the left form vanishes, because the
two supports never meet (`Gtz.sum_spillSquare_mul_tightSquare_eq_zero`).

## Measured

`scratchpad/fakecrux/qtsk.jl`, `logs/qtsk.log`, 88 stationary data of counts five to nine, 256
bits.  Every identity of this module holds, with worst residual `5.0e-71`.  The two Hall bounds
hold at 88 of 88, with least slack `0.097` and `0.0146` at the seventeen count-six data.  The
crux law of section 6 fires at 4 of the 17 count-six data, all inside the kill set of the landed
sandwich, and it is weaker than the sandwich, which fires at 16 of 17.
-/

namespace Gtz

open Matrix

variable (crux : SixThreeCrux) {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
  {multiplier : Finset (Fin 6) → ℝ}

/-! ## 1. The tight law is a probability on its triple -/

/-- The tight square is nonnegative. -/
theorem tightSquare_nonneg (triple : Finset (Fin 6)) (c : Fin 6) :
    0 ≤ tightSquare tightDir triple c :=
  sq_nonneg _

/-- The tight square vanishes off the triple. -/
theorem tightSquare_eq_zero_of_notMem
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    {triple : Finset (Fin 6)} (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    {c : Fin 6} (hc : c ∉ triple) :
    tightSquare tightDir triple c = 0 := by
  rw [tightSquare, (htight triple hmem).hasSupport c hc]
  ring

/-- **THE TIGHT LAW IS A PROBABILITY.**  The tight squares of an active triple sum to one, because
the tight direction is a unit vector supported on the triple. -/
theorem sum_tightSquare_eq_one
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    {triple : Finset (Fin 6)} (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design)) :
    ∑ c, tightSquare tightDir triple c = 1 := by
  have hunit := (htight triple hmem).isUnit
  rw [dotProduct] at hunit
  rw [← hunit]
  exact Finset.sum_congr rfl fun c _ => sq _

/-! ## 2. The spill mass and the spill law -/

/-- The spill mass `m_T = Σ_c σ_{T,c}²` of an active triple. -/
noncomputable def spillMass (crux : SixThreeCrux)
    (tightDir : Finset (Fin 6) → (Fin 6 → ℝ)) (triple : Finset (Fin 6)) : ℝ :=
  ∑ c, spillSquare crux tightDir triple c

/-- The spill square is nonnegative at an active triple. -/
theorem spillSquare_nonneg
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    {triple : Finset (Fin 6)} (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    (c : Fin 6) :
    0 ≤ spillSquare crux tightDir triple c := by
  rw [spillSquare_eq_levelSpill_sq crux htight hmem c]
  exact sq_nonneg _

/-- The spill square vanishes on the triple: the two supports never meet. -/
theorem spillSquare_eq_zero_of_mem
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    {triple : Finset (Fin 6)} (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    {c : Fin 6} (hc : c ∈ triple) :
    spillSquare crux tightDir triple c = 0 := by
  rw [spillSquare_eq_levelSpill_sq crux htight hmem c,
    levelSpill_apply_of_mem crux htight hmem hc]
  ring

/-- **THE MASS IDENTITY.**  The spill mass is the tight expectation of the pair mass,
`m_T = E_T[n²]`.  It is the row law `L' 1 = 0` of the leak matrix. -/
theorem spillMass_eq_tightRow_pairMass
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    {triple : Finset (Fin 6)} (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design)) :
    spillMass crux tightDir triple = tightRow tightDir triple (levelPairMass crux) := by
  have hzero := sum_leakEntry_eq_zero crux htight hmem
  have hsplit : ∑ c, leakEntry crux tightDir triple c
      = tightRow tightDir triple (levelPairMass crux) - spillMass crux tightDir triple := by
    rw [tightRow, spillMass, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun c _ => by rw [leakEntry]
  rw [hsplit] at hzero
  linarith

/-- The spill mass is positive. -/
theorem spillMass_pos
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    {triple : Finset (Fin 6)} (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design)) :
    0 < spillMass crux tightDir triple := by
  have hone := sum_tightSquare_eq_one crux htight hmem
  obtain ⟨c0, -, hc0⟩ : ∃ c ∈ Finset.univ, tightSquare tightDir triple c ≠ 0 :=
    Finset.exists_ne_zero_of_sum_ne_zero (by rw [hone]; norm_num)
  rw [spillMass_eq_tightRow_pairMass crux htight hmem, tightRow]
  refine Finset.sum_pos' (fun c _ => mul_nonneg (levelPairMass_pos crux c).le
    (tightSquare_nonneg triple c)) ⟨c0, Finset.mem_univ _, ?_⟩
  exact mul_pos (levelPairMass_pos crux c0) ((tightSquare_nonneg triple c0).lt_of_ne (Ne.symm hc0))

/-- The spill law `F_T(c) = σ_{T,c}² / m_T`, a probability on the complement of the triple. -/
noncomputable def spillProb (crux : SixThreeCrux)
    (tightDir : Finset (Fin 6) → (Fin 6 → ℝ)) (triple : Finset (Fin 6)) (c : Fin 6) : ℝ :=
  spillSquare crux tightDir triple c / spillMass crux tightDir triple

/-- The tilted tight law `Ê_T(c) = n_c² y_{T,c}² / m_T`, a probability on the triple. -/
noncomputable def tiltTight (crux : SixThreeCrux)
    (tightDir : Finset (Fin 6) → (Fin 6 → ℝ)) (triple : Finset (Fin 6)) (c : Fin 6) : ℝ :=
  levelPairMass crux c * tightSquare tightDir triple c / spillMass crux tightDir triple

/-- **THE SPILL LAW IS A PROBABILITY.** -/
theorem sum_spillProb_eq_one
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    {triple : Finset (Fin 6)} (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design)) :
    ∑ c, spillProb crux tightDir triple c = 1 := by
  have hpos := spillMass_pos crux htight hmem
  simp only [spillProb]
  rw [← Finset.sum_div, ← spillMass]
  exact div_self hpos.ne'

/-- **THE TILTED TIGHT LAW IS A PROBABILITY**, by the mass identity. -/
theorem sum_tiltTight_eq_one
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    {triple : Finset (Fin 6)} (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design)) :
    ∑ c, tiltTight crux tightDir triple c = 1 := by
  have hpos := spillMass_pos crux htight hmem
  have hmass := spillMass_eq_tightRow_pairMass crux htight hmem
  simp only [tiltTight]
  rw [← Finset.sum_div]
  rw [show ∑ c, levelPairMass crux c * tightSquare tightDir triple c
      = spillMass crux tightDir triple from by rw [hmass, tightRow]]
  exact div_self hpos.ne'

/-- The spill law vanishes on the triple, the tilted tight law off it. -/
theorem spillProb_eq_zero_of_mem
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    {triple : Finset (Fin 6)} (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    {c : Fin 6} (hc : c ∈ triple) :
    spillProb crux tightDir triple c = 0 := by
  rw [spillProb, spillSquare_eq_zero_of_mem crux htight hmem hc, zero_div]

/-- The tilted tight law vanishes off the triple. -/
theorem tiltTight_eq_zero_of_notMem
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    {triple : Finset (Fin 6)} (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    {c : Fin 6} (hc : c ∉ triple) :
    tiltTight crux tightDir triple c = 0 := by
  rw [tiltTight, tightSquare_eq_zero_of_notMem crux htight hmem hc, mul_zero, zero_div]

/-! ## 3. The leak row as a difference of two probability laws -/

/-- **THE LEAK ROW IS A SCALED DIFFERENCE OF TWO PROBABILITY LAWS.** -/
theorem leakRow_eq_spillMass_mul_sub
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    {triple : Finset (Fin 6)} (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    (h : Fin 6 → ℝ) :
    leakRow crux tightDir triple h
      = spillMass crux tightDir triple
        * ((∑ c, h c * tiltTight crux tightDir triple c)
          - ∑ c, h c * spillProb crux tightDir triple c) := by
  have hpos := spillMass_pos crux htight hmem
  have ht : ∀ c, spillMass crux tightDir triple * tiltTight crux tightDir triple c
      = levelWeight crux c * (1 - levelWeight crux c) * tightSquare tightDir triple c := fun c => by
    rw [tiltTight, levelPairMass]
    field_simp
  have hs : ∀ c, spillMass crux tightDir triple * spillProb crux tightDir triple c
      = spillSquare crux tightDir triple c := fun c => by
    rw [spillProb]
    field_simp
  rw [leakRow, mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  linear_combination -(h c) * ht c + (h c) * hs c

/-- **THE FLATNESS IDENTITY IN THE PROBABILITY FORM.**  A chart flat pair is a zero-sum weight
direction and a frame direction with `2 (E_T[n² h] - E_T[n²] F_T[h]) = E_T[dt]` at every active
triple. -/
theorem isChartFlatPair_iff_prob
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (h dt : Fin 6 → ℝ) :
    IsChartFlatPair crux tightDir h dt
      ↔ (∑ c, dt c = 0) ∧
        ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
          2 * ((∑ c, levelPairMass crux c * h c * tightSquare tightDir triple c)
              - spillMass crux tightDir triple
                * ∑ c, h c * spillProb crux tightDir triple c)
            = ∑ c, dt c * tightSquare tightDir triple c := by
  refine and_congr_right fun _ => forall_congr' fun triple => ?_
  refine imp_congr_right fun hmem => ?_
  have hkey : leakRow crux tightDir triple h
      = (∑ c, levelPairMass crux c * h c * tightSquare tightDir triple c)
        - spillMass crux tightDir triple * ∑ c, h c * spillProb crux tightDir triple c := by
    have hpos := spillMass_pos crux htight hmem
    have hs : ∀ c, spillMass crux tightDir triple * spillProb crux tightDir triple c
        = spillSquare crux tightDir triple c := fun c => by
      rw [spillProb]
      field_simp
    rw [leakRow, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [levelPairMass]
    linear_combination (h c) * hs c
  rw [hkey, tightRow]

/-! ## 4. The two normalizations -/

/-- The bridge to the weight equations: the multiplier mixture of the tight laws is the uniform
law on the six atoms. -/
theorem sum_multiplier_tightSquare_eq
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (c : Fin 6) :
    ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      multiplier triple * tightSquare tightDir triple c = (6 : ℝ)⁻¹ :=
  hassembly c

/-- **THE SPILL NORMALIZATION.**  The multiplier mixture of the spill squares is the pair mass,
`6 Σ_T μ_T σ_{T,c}² = n_c²`.  It is the diagonal law of the conjugated assembly. -/
theorem sum_multiplier_spillSquare_eq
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
    (c : Fin 6) :
    ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      multiplier triple * spillSquare crux tightDir triple c = levelPairMass crux c * (6 : ℝ)⁻¹ := by
  have hvalue := levelGap_mul_assembly_mul_levelGap_apply crux hcommute htight hassembly c
  have hsum := levelGap_mul_assembly_mul_levelGap_apply_eq_sum crux
    (multiplier := multiplier) (tightDir := tightDir) c
  rw [hsum] at hvalue
  rw [levelPairMass, ← hvalue]
  exact Finset.sum_congr rfl fun triple hmem => by
    rw [spillSquare_eq_levelSpill_sq crux htight hmem c]

/-- The multiplier mixture of the spill masses is the atom sum of the pair mass. -/
theorem sum_multiplier_spillMass_eq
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
        multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹) :
    (6 : ℝ) * ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * spillMass crux tightDir triple
      = ∑ c : Fin 6, levelPairMass crux c := by
  have hswap : ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * spillMass crux tightDir triple
      = ∑ c : Fin 6, ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * spillSquare crux tightDir triple c := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun triple _ => by rw [spillMass, Finset.mul_sum]
  rw [hswap, Finset.sum_congr rfl fun c _ =>
    sum_multiplier_spillSquare_eq crux hcommute htight hassembly c, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => by ring

/-- **THE TWO COUPLINGS HAVE THE SAME MARGINALS.**  The coupling `6 μ_T m_T Ê_T` on the incidence
pattern and the coupling `6 μ_T m_T F_T` off it agree at every atom. -/
theorem sum_multiplier_spillMass_mul_tiltTight_eq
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
    (c : Fin 6) :
    ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * (spillMass crux tightDir triple * tiltTight crux tightDir triple c)
      = ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * (spillMass crux tightDir triple * spillProb crux tightDir triple c) := by
  have hleft : ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      multiplier triple * (spillMass crux tightDir triple * tiltTight crux tightDir triple c)
      = levelPairMass crux c * (6 : ℝ)⁻¹ := by
    rw [← sum_multiplier_tightSquare_eq crux hassembly c, Finset.mul_sum]
    refine Finset.sum_congr rfl fun triple hmem => ?_
    have hpos := spillMass_pos crux htight hmem
    rw [tiltTight]
    field_simp
  have hright : ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      multiplier triple * (spillMass crux tightDir triple * spillProb crux tightDir triple c)
      = levelPairMass crux c * (6 : ℝ)⁻¹ := by
    rw [← sum_multiplier_spillSquare_eq crux hcommute htight hassembly c]
    refine Finset.sum_congr rfl fun triple hmem => ?_
    have hpos := spillMass_pos crux htight hmem
    rw [spillProb]
    field_simp
  rw [hleft, hright]

/-! ## 5. The two Hall bounds of the couplings -/

/-- **THE HALL BOUND OF A COUPLING.**  A nonnegative kernel supported inside an atom set, weighted
by a nonnegative multiplier, has total mass at most the column sum over that set. -/
theorem sum_multiplier_mul_sum_le_of_support
    {family : Finset (Finset (Fin 6))} {mult : Finset (Fin 6) → ℝ}
    (kernel : Finset (Fin 6) → Fin 6 → ℝ) (column : Fin 6 → ℝ)
    (part : Finset (Finset (Fin 6))) (hpart : part ⊆ family)
    (hmult : ∀ triple ∈ family, 0 ≤ mult triple)
    (hkernel : ∀ triple ∈ family, ∀ c : Fin 6, 0 ≤ kernel triple c)
    (atoms : Finset (Fin 6))
    (hsupport : ∀ triple ∈ part, ∀ c : Fin 6, c ∉ atoms → kernel triple c = 0)
    (hcolumn : ∀ c : Fin 6, ∑ triple ∈ family, mult triple * kernel triple c = column c) :
    ∑ triple ∈ part, mult triple * (∑ c : Fin 6, kernel triple c) ≤ ∑ c ∈ atoms, column c := by
  have hswap : ∑ triple ∈ part, mult triple * (∑ c : Fin 6, kernel triple c)
      = ∑ c : Fin 6, ∑ triple ∈ part, mult triple * kernel triple c := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun triple _ => by rw [Finset.mul_sum]
  have hrestrict : ∑ c ∈ atoms, ∑ triple ∈ part, mult triple * kernel triple c
      = ∑ c : Fin 6, ∑ triple ∈ part, mult triple * kernel triple c := by
    refine Finset.sum_subset (Finset.subset_univ atoms) fun c _ hc => ?_
    exact Finset.sum_eq_zero fun triple hmem => by
      rw [hsupport triple hmem c hc, mul_zero]
  rw [hswap, ← hrestrict]
  refine Finset.sum_le_sum fun c _ => ?_
  rw [← hcolumn c]
  refine Finset.sum_le_sum_of_subset_of_nonneg hpart fun triple hmem _ => ?_
  exact mul_nonneg (hmult triple hmem) (hkernel triple hmem c)

/-- **THE TIGHT HALL BOUND.**  Six times the multiplier mass of a set of active triples is at most
the number of atoms that the set covers. -/
theorem six_mul_sum_multiplier_le_card_biUnion
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hnonneg : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      0 ≤ multiplier triple)
    (part : Finset (Finset (Fin 6)))
    (hpart : part ⊆ chartArgmaxFamily (chartPointOfDesign crux.design)) :
    (6 : ℝ) * ∑ triple ∈ part, multiplier triple ≤ ((part.biUnion id).card : ℝ) := by
  have hkey := sum_multiplier_mul_sum_le_of_support (mult := multiplier)
    (family := chartArgmaxFamily (chartPointOfDesign crux.design))
    (tightSquare tightDir) (fun _ => (6 : ℝ)⁻¹) part hpart hnonneg
    (fun triple _ c => tightSquare_nonneg triple c) (part.biUnion id)
    (fun triple hmem c hc => tightSquare_eq_zero_of_notMem crux htight (hpart hmem)
      (fun hin => hc (Finset.mem_biUnion.mpr ⟨triple, hmem, hin⟩)))
    (fun c => sum_multiplier_tightSquare_eq crux hassembly c)
  rw [Finset.sum_const, nsmul_eq_mul] at hkey
  rw [Finset.sum_congr rfl fun triple hmem => by
    rw [sum_tightSquare_eq_one crux htight (hpart hmem), mul_one]] at hkey
  linarith

/-- **THE SPILL HALL BOUND.**  Six times the spill mass of a set of active triples is at most the
pair mass of any atom set that carries every complement. -/
theorem six_mul_sum_multiplier_mul_spillMass_le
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
    (hnonneg : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      0 ≤ multiplier triple)
    (part : Finset (Finset (Fin 6)))
    (hpart : part ⊆ chartArgmaxFamily (chartPointOfDesign crux.design))
    (atoms : Finset (Fin 6)) (hatoms : ∀ triple ∈ part, ∀ c : Fin 6, c ∉ triple → c ∈ atoms) :
    (6 : ℝ) * ∑ triple ∈ part, multiplier triple * spillMass crux tightDir triple
      ≤ ∑ c ∈ atoms, levelPairMass crux c := by
  have hkey := sum_multiplier_mul_sum_le_of_support (mult := multiplier)
    (family := chartArgmaxFamily (chartPointOfDesign crux.design))
    (spillSquare crux tightDir) (fun c => levelPairMass crux c * (6 : ℝ)⁻¹) part hpart hnonneg
    (fun triple hmem c => spillSquare_nonneg crux htight hmem c) atoms
    (fun triple hmem c hc => spillSquare_eq_zero_of_mem crux htight (hpart hmem)
      (by by_contra hin; exact hc (hatoms triple hmem c hin)))
    (fun c => sum_multiplier_spillSquare_eq crux hcommute htight hassembly c)
  rw [Finset.sum_congr rfl fun triple _ => by rw [← spillMass]] at hkey
  rw [show ∑ c ∈ atoms, levelPairMass crux c * (6 : ℝ)⁻¹
      = (∑ c ∈ atoms, levelPairMass crux c) * (6 : ℝ)⁻¹ from by rw [Finset.sum_mul]] at hkey
  linarith

/-- **EVERY MULTIPLIER IS AT MOST ONE HALF**, the tight Hall bound at one active triple. -/
theorem multiplier_le_half
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hnonneg : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      0 ≤ multiplier triple)
    {triple : Finset (Fin 6)} (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design)) :
    multiplier triple ≤ 1 / 2 := by
  have hcard : triple.card = 3 :=
    ((mem_chartArgmaxFamily_iff (chartPointOfDesign crux.design) triple).mp hmem).1
  have hkey := six_mul_sum_multiplier_le_card_biUnion crux htight hassembly hnonneg {triple}
    (Finset.singleton_subset_iff.mpr hmem)
  rw [Finset.sum_singleton] at hkey
  rw [show ({triple} : Finset (Finset (Fin 6))).biUnion id = triple from by
    rw [Finset.singleton_biUnion, id]] at hkey
  rw [hcard] at hkey
  norm_num at hkey
  linarith

/-! ## 6. The complementary supports, and the crux law without an inverse -/

/-- **THE TWO LAWS NEVER SHARE AN ATOM.**  The overlap of the tight square and the spill square of
one active triple vanishes at every atom. -/
theorem sum_spillSquare_mul_tightSquare_eq_zero
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    {triple : Finset (Fin 6)} (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design)) :
    ∑ c : Fin 6, spillSquare crux tightDir triple c * tightSquare tightDir triple c = 0 := by
  refine Finset.sum_eq_zero fun c _ => ?_
  by_cases hc : c ∈ triple
  · rw [spillSquare_eq_zero_of_mem crux htight hmem hc, zero_mul]
  · rw [tightSquare_eq_zero_of_notMem crux htight hmem hc, mul_zero]

/-- The tight combination `u_c = Σ_T g_T y_{T,c}²` of a family weight. -/
noncomputable def tightCombo (crux : SixThreeCrux)
    (tightDir : Finset (Fin 6) → (Fin 6 → ℝ)) (g : Finset (Fin 6) → ℝ) (c : Fin 6) : ℝ :=
  ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
    g triple * tightSquare tightDir triple c

/-- The spill combination `v_c = Σ_T g_T σ_{T,c}²` of a family weight. -/
noncomputable def spillCombo (crux : SixThreeCrux)
    (tightDir : Finset (Fin 6) → (Fin 6 → ℝ)) (g : Finset (Fin 6) → ℝ) (c : Fin 6) : ℝ :=
  ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
    g triple * spillSquare crux tightDir triple c

/-- The family sum of the leak rows, in the two combinations. -/
theorem sum_family_mul_leakRow_eq (g : Finset (Fin 6) → ℝ) (h : Fin 6 → ℝ) :
    ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        g triple * leakRow crux tightDir triple h
      = ∑ c : Fin 6, h c * (levelPairMass crux c * tightCombo crux tightDir g c
          - spillCombo crux tightDir g c) := by
  have hterm : ∀ c : Fin 6, h c * (levelPairMass crux c * tightCombo crux tightDir g c
        - spillCombo crux tightDir g c)
      = ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        g triple * (h c * (levelPairMass crux c * tightSquare tightDir triple c
          - spillSquare crux tightDir triple c)) := by
    intro c
    simp only [tightCombo, spillCombo, mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun triple _ => by ring
  have hleft : ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        g triple * leakRow crux tightDir triple h
      = ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design), ∑ c : Fin 6,
        g triple * (h c * (levelPairMass crux c * tightSquare tightDir triple c
          - spillSquare crux tightDir triple c)) := by
    refine Finset.sum_congr rfl fun triple _ => ?_
    rw [leakRow, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by rw [levelPairMass]
  rw [hleft, Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => (hterm c).symm

/-- **THE CRUX LAW IN THE RAW SQUARES.**  At a crux, a family weight `g` whose frame direction
`h_c = 6 u_c` carries a chart flat pair with a nonzero weight direction obeys

    Σ_c v_c u_c  <  Σ_c n_c² u_c²,   u = tightCombo g,  v = spillCombo g.

It is the landed positivity of the frame pairing, read in the multiplier basis.  No inverse and
no pseudo-inverse appear, and the diagonal of the left form vanishes by the complementary
supports. -/
theorem SixThreeCrux.spillCombo_lt_tightCombo_of_chartFlatPair
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (g : Finset (Fin 6) → ℝ) (dt : Fin 6 → ℝ)
    (hflat : IsChartFlatPair crux tightDir (fun c => 6 * tightCombo crux tightDir g c) dt)
    (hne : dt ≠ 0) :
    ∑ c : Fin 6, spillCombo crux tightDir g c * tightCombo crux tightDir g c
      < ∑ c : Fin 6, levelPairMass crux c * tightCombo crux tightDir g c ^ 2 := by
  have hpos := crux.pos_dotProduct_of_chartFlatPair htight
    (fun c => 6 * tightCombo crux tightDir g c) dt hflat hne
  have hpair : ∑ c : Fin 6, (6 * tightCombo crux tightDir g c) * dt c
      = 6 * ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
          g triple * tightRow tightDir triple dt := by
    rw [Finset.mul_sum]
    have hleft : ∑ c : Fin 6, (6 * tightCombo crux tightDir g c) * dt c
        = ∑ c : Fin 6, ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
          6 * (g triple * (dt c * tightSquare tightDir triple c)) := by
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [tightCombo, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun triple _ => by ring
    rw [hleft, Finset.sum_comm]
    exact Finset.sum_congr rfl fun triple _ => by rw [tightRow, Finset.mul_sum, Finset.mul_sum]
  have hrow : ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        g triple * tightRow tightDir triple dt
      = 2 * ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        g triple * leakRow crux tightDir triple (fun c => 6 * tightCombo crux tightDir g c) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun triple hmem => by rw [← hflat.2 triple hmem]; ring
  have hswap := sum_family_mul_leakRow_eq crux (tightDir := tightDir) g
    (fun c => 6 * tightCombo crux tightDir g c)
  have hfinal : ∑ c : Fin 6, (6 * tightCombo crux tightDir g c) * dt c
      = 72 * ((∑ c : Fin 6, levelPairMass crux c * tightCombo crux tightDir g c ^ 2)
        - ∑ c : Fin 6, spillCombo crux tightDir g c * tightCombo crux tightDir g c) := by
    rw [hpair, hrow, hswap, Finset.mul_sum, Finset.mul_sum, mul_sub, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun c _ => by ring
  rw [hfinal] at hpos
  linarith

/-! ## 7. Every frame direction carries a flat pair at count six -/

/-- The multiplier mixture annihilates the leak matrix, column by column. -/
theorem sum_multiplier_leakEntry_eq_zero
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
    (c : Fin 6) :
    ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      multiplier triple * leakEntry crux tightDir triple c = 0 := by
  have hsplit : ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      multiplier triple * leakEntry crux tightDir triple c
      = levelPairMass crux c * (∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
          multiplier triple * tightSquare tightDir triple c)
        - ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
          multiplier triple * spillSquare crux tightDir triple c := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun triple _ => by rw [leakEntry]; ring
  rw [hsplit, sum_multiplier_tightSquare_eq crux hassembly c,
    sum_multiplier_spillSquare_eq crux hcommute htight hassembly c]
  ring

/-- The multiplier mixture annihilates every leak row. -/
theorem sum_multiplier_mul_leakRow_eq_zero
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
    (h : Fin 6 → ℝ) :
    ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      multiplier triple * leakRow crux tightDir triple h = 0 := by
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
  exact Finset.sum_eq_zero fun c _ => by
    rw [sum_multiplier_leakEntry_eq_zero crux hcommute htight hassembly c, mul_zero]

/-- **THE TIGHT-SQUARE SYSTEM IS SOLVABLE AT COUNT SIX.**  The tight-square matrix is square and
injective there, so every target of the six rows comes from a weight direction. -/
theorem exists_tightRow_eq_of_card_eq_six
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hannihilator : ∀ direction : Fin 6 → ℝ, (∑ atomIndex : Fin 6, direction atomIndex = 0) →
      (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        ∑ atomIndex : Fin 6, direction atomIndex * tightDir triple atomIndex ^ 2 = 0) →
      direction = 0)
    (hsix : (chartArgmaxFamily (chartPointOfDesign crux.design)).card = 6)
    (target : Finset (Fin 6) → ℝ) :
    ∃ dt : Fin 6 → ℝ, ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      tightRow tightDir triple dt = target triple := by
  classical
  set fam := chartArgmaxFamily (chartPointOfDesign crux.design) with hfamdef
  let e : {x // x ∈ fam} ≃ Fin 6 := Finset.equivFinOfCardEq hsix
  let rowSet : Fin 6 → Finset (Fin 6) := fun i => ((e.symm i : {x // x ∈ fam}) : Finset (Fin 6))
  let Y : Matrix (Fin 6) (Fin 6) ℝ := Matrix.of fun i c => tightSquare tightDir (rowSet i) c
  have hmem : ∀ i : Fin 6, rowSet i ∈ fam := fun i => (e.symm i).2
  have hmulVec : ∀ (v : Fin 6 → ℝ) (i : Fin 6), (Y *ᵥ v) i = tightRow tightDir (rowSet i) v := by
    intro v i
    rw [Matrix.mulVec, dotProduct, tightRow]
    exact Finset.sum_congr rfl fun c _ => mul_comm _ _
  have hrowSet : ∀ (triple : Finset (Fin 6)) (hT : triple ∈ fam), rowSet (e ⟨triple, hT⟩) = triple := by
    intro triple hT
    show ((e.symm (e ⟨triple, hT⟩) : {x // x ∈ fam}) : Finset (Fin 6)) = triple
    rw [Equiv.symm_apply_apply]
  have hdet : Y.det ≠ 0 := by
    intro hzero
    obtain ⟨v, hvne, hv⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := Y)).mpr hzero
    refine hvne (tightRow_eq_zero_imp crux hassembly hannihilator v ?_)
    intro triple hT
    have hi := congrFun hv (e ⟨triple, hT⟩)
    rw [hmulVec, hrowSet triple hT] at hi
    exact hi
  refine ⟨Y⁻¹ *ᵥ (fun i => target (rowSet i)), ?_⟩
  intro triple hT
  have hone : Y *ᵥ (Y⁻¹ *ᵥ (fun i => target (rowSet i))) = fun i => target (rowSet i) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Y (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec]
  have hi := congrFun hone (e ⟨triple, hT⟩)
  rw [hmulVec, hrowSet triple hT] at hi
  exact hi

/-- **EVERY FRAME DIRECTION CARRIES A CHART FLAT PAIR AT COUNT SIX.**  The weight direction comes
from the solvable tight-square system, and its zero sum comes from the two normalizations. -/
theorem exists_chartFlatPair_of_card_eq_six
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
        tightRow tightDir triple dt = 2 * leakRow crux tightDir triple h := by
  obtain ⟨dt, hdt⟩ := exists_tightRow_eq_of_card_eq_six crux hassembly hannihilator hsix
    (fun triple => 2 * leakRow crux tightDir triple h)
  refine ⟨dt, ⟨?_, fun triple hT => (hdt triple hT).symm⟩, hdt⟩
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
      multiplier triple * tightRow tightDir triple dt = 0 := by
    rw [Finset.sum_congr rfl fun triple hT => by rw [hdt triple hT],
      show ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
          multiplier triple * (2 * leakRow crux tightDir triple h)
        = 2 * ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
          multiplier triple * leakRow crux tightDir triple h from by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun triple _ => by ring,
      sum_multiplier_mul_leakRow_eq_zero crux hcommute htight hassembly h, mul_zero]
  rw [hleak] at hmix
  have h6 : (6 : ℝ)⁻¹ ≠ 0 := by norm_num
  exact ((mul_eq_zero.mp hmix.symm).resolve_left h6)

/-- **THE CRUX LAW AT COUNT SIX, UNCONDITIONAL.**  At a count-six crux every family weight `g`
whose leak rows do not all vanish obeys the strict inequality of section 6. -/
theorem SixThreeCrux.spillCombo_lt_tightCombo_of_card_eq_six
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
    (g : Finset (Fin 6) → ℝ)
    (hleak : ∃ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      leakRow crux tightDir triple (fun c => 6 * tightCombo crux tightDir g c) ≠ 0) :
    ∑ c : Fin 6, spillCombo crux tightDir g c * tightCombo crux tightDir g c
      < ∑ c : Fin 6, levelPairMass crux c * tightCombo crux tightDir g c ^ 2 := by
  obtain ⟨dt, hflat, hrows⟩ := exists_chartFlatPair_of_card_eq_six crux hcommute htight hassembly
    hannihilator hsix (fun c => 6 * tightCombo crux tightDir g c)
  refine crux.spillCombo_lt_tightCombo_of_chartFlatPair htight g dt hflat ?_
  obtain ⟨triple, hT, hne⟩ := hleak
  intro hzero
  refine hne ?_
  have hrow := hrows triple hT
  rw [hzero] at hrow
  rw [tightRow] at hrow
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero] at hrow
  linarith [hrow]

end Gtz
