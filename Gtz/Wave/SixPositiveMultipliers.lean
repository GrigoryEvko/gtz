import Gtz.Wave.FivePositiveMultipliers

/-!
# The degree law of the positive blocks at a count-six crux

`Gtz.SixThreeCrux.five_le_card_filter_pos_multiplier` gives five positive multipliers at a
count-six crux.  The pattern argument of that floor stops at five.  With five positive blocks
the two spans of an atom meet in a plane, and not in a line.  This module gives a second
necessary condition, a quantitative one.  It gives a limit on the degree `d_c`, the number of
positive blocks that contain the atom `c`.

## The law

The vectors `a_T = Vᵀ y_T` are the tight vectors in the range frame, and
`Ra = Σ_T μ_T a_T a_Tᵀ` is the assembly (`dyadAssembly`).  The leverage of a block is
`θ_T = μ_T a_Tᵀ Ra⁻¹ a_T`, and the leverage of an atom is `Θ_c = Σ_{T ∋ c} θ_T`.  Five facts
give the law:

- `θ_T ≤ 1` (`leverage_le_one`) and `Σ_T θ_T = 3` (`sum_leverage_eq_three`)
- `Σ_c Θ_c = 9`, because every block of the argmax family is a triple
- `Θ_c ≤ 2 + w_c` at every atom, by Cauchy-Schwarz in the `Ra` form on the blocks away from `c`
- `Θ_c = w_c` when `c` lies in exactly one positive block, because `Ra_c` is one dyad there
- `Θ_c ≤ 1 + w_c` when `c` lies in exactly two positive blocks.

The last bound is the two-block relation `(w_c - θ_S)(w_c - θ_T) = Γ` against the dual bound
`Γ ≤ (1 - θ_S)(1 - θ_T)`, with `Γ = μ_S μ_T (a_Sᵀ Ra⁻¹ a_T)²`.  The dual bound
(`dotProduct_inv_mulVec_le_sum_mul_sq`) is one square sum: `Σ_T μ_T (f_T - a_Tᵀ x)² ≥ 0` at
`x = Ra⁻¹ Σ_T μ_T f_T a_T`.  The four atom bounds together with `Σ_c w_c = 1 + 6 v < 1` give
the law:

    2 · #{c : d_c = 1} + #{c : d_c = 2} ≤ 3.

## What the law kills

At four positive blocks the left side of the law is exactly six.  The law gives a second proof
of the landed `Gtz.SixThreeCrux.card_filter_pos_ne_four`
(`SixThreeCrux.card_filter_pos_ne_four_of_degree_law`).  At five positive blocks
`2 n_1 + n_2 = 3 + n_4`, and `n_4 = 0` follows: no atom of a count-six crux lies in four of its
five positive blocks (`SixThreeCrux.positiveDegree_le_three_of_card_filter_pos_eq_five`).  The
degree sequence is `(3,3,3,2,2,2)` or `(3,3,3,3,2,1)`.  The law kills five of the seven
admissible degree sequences.

## What the law does not kill

The two degree sequences that stay are not excluded by the first-order package.  Measured at
`scratchpad/fakecrux/logs/qsix_frame5b.log`.  The matrix `G[S,T] = √(μ_S μ_T) a_Sᵀ Ra⁻¹ a_T` of
the five positive blocks is a projector of rank three, and `1 - G` is a projector of rank two.
A factorization `1 - G = H Hᵀ` gives rows `h_T` in `ℝ²` with `Σ_T h_T h_Tᵀ = 1`.  The row law
makes `1 - w_c` an eigenvalue of `K_c = Σ_{T ∋ c} h_T h_Tᵀ`, and `Σ_c w_c = Σ_c λ_min(K_c)`.
On eight of the eleven admissible five-block families the minimum of `Σ_c λ_min(K_c)` over
tight frames is zero, and `Σ_c w_c < 1` stays possible.  Only three families have the value
one.  A kill at five positive multipliers is not possible with the first-order package alone.
-/

namespace Gtz

open Matrix

/-! ## 1. The dyad assembly and its leverages -/

/-- The dyad assembly `Σ_T μ_T a_T a_Tᵀ` of a family of vectors of `ℝ³`. -/
noncomputable def dyadAssembly (family : Finset (Finset (Fin 6))) (mult : Finset (Fin 6) → ℝ)
    (vec : Finset (Fin 6) → (Fin 3 → ℝ)) : Matrix (Fin 3) (Fin 3) ℝ :=
  ∑ triple ∈ family, mult triple • vecMulVec (vec triple) (vec triple)

variable {family : Finset (Finset (Fin 6))} {mult : Finset (Fin 6) → ℝ}
  {vec : Finset (Fin 6) → (Fin 3 → ℝ)}

/-- The dyad assembly acts through the inner products. -/
theorem dyadAssembly_mulVec (probe : Fin 3 → ℝ) :
    dyadAssembly family mult vec *ᵥ probe
      = ∑ triple ∈ family, (mult triple * (vec triple ⬝ᵥ probe)) • vec triple := by
  rw [dyadAssembly, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun triple _ => ?_
  rw [Matrix.smul_mulVec, vecMulVec_self_mulVec, smul_smul]

/-- The quadratic form of the dyad assembly. -/
theorem dotProduct_dyadAssembly_mulVec (probe : Fin 3 → ℝ) :
    probe ⬝ᵥ (dyadAssembly family mult vec *ᵥ probe)
      = ∑ triple ∈ family, mult triple * (vec triple ⬝ᵥ probe) ^ 2 := by
  rw [dyadAssembly_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun triple _ => ?_
  rw [dotProduct_smul, smul_eq_mul, dotProduct_comm]
  ring

/-- The dyad assembly is self-adjoint for the dot product. -/
theorem dotProduct_dyadAssembly_comm (probe other : Fin 3 → ℝ) :
    other ⬝ᵥ (dyadAssembly family mult vec *ᵥ probe)
      = probe ⬝ᵥ (dyadAssembly family mult vec *ᵥ other) := by
  rw [dyadAssembly_mulVec, dyadAssembly_mulVec, dotProduct_sum, dotProduct_sum]
  refine Finset.sum_congr rfl fun triple _ => ?_
  rw [dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    dotProduct_comm other (vec triple), dotProduct_comm probe (vec triple)]
  ring

/-- **THE LEVERAGE SUM.**  The leverages of a dyad assembly with invertible matrix sum to
three, the dimension. -/
theorem sum_leverage_eq_three (hunit : IsUnit (dyadAssembly family mult vec).det) :
    ∑ triple ∈ family, mult triple
        * (vec triple ⬝ᵥ ((dyadAssembly family mult vec)⁻¹ *ᵥ vec triple)) = 3 := by
  have htrace : ((dyadAssembly family mult vec)⁻¹ * dyadAssembly family mult vec).trace
      = ∑ triple ∈ family, mult triple
        * (vec triple ⬝ᵥ ((dyadAssembly family mult vec)⁻¹ *ᵥ vec triple)) := by
    rw [dyadAssembly, Finset.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun triple _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, trace_mul_vecMulVec, smul_eq_mul]
  rw [← htrace, Matrix.nonsing_inv_mul _ hunit, Matrix.trace_one]
  norm_num

/-- **THE DUAL BOUND.**  For every coefficient vector the `Ra⁻¹` form of the combination
`Σ_T μ_T f_T a_T` is at most the weighted square sum `Σ_T μ_T f_T²`. -/
theorem dotProduct_inv_mulVec_le_sum_mul_sq (hunit : IsUnit (dyadAssembly family mult vec).det)
    (hnonneg : ∀ triple ∈ family, 0 ≤ mult triple) (coeff : Finset (Fin 6) → ℝ) :
    (∑ triple ∈ family, (mult triple * coeff triple) • vec triple) ⬝ᵥ
        ((dyadAssembly family mult vec)⁻¹ *ᵥ
          ∑ triple ∈ family, (mult triple * coeff triple) • vec triple)
      ≤ ∑ triple ∈ family, mult triple * coeff triple ^ 2 := by
  set assembly := dyadAssembly family mult vec with hassembly
  set combo : Fin 3 → ℝ := ∑ triple ∈ family, (mult triple * coeff triple) • vec triple with hcombo
  set probe : Fin 3 → ℝ := assembly⁻¹ *ᵥ combo with hprobe
  have hsolve : assembly *ᵥ probe = combo := by
    rw [hprobe, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  have hpair : combo ⬝ᵥ probe
      = ∑ triple ∈ family, mult triple * coeff triple * (vec triple ⬝ᵥ probe) := by
    rw [hcombo, sum_dotProduct]
    exact Finset.sum_congr rfl fun triple _ => by rw [smul_dotProduct, smul_eq_mul]
  have hquad : ∑ triple ∈ family, mult triple * (vec triple ⬝ᵥ probe) ^ 2 = combo ⬝ᵥ probe := by
    rw [← dotProduct_dyadAssembly_mulVec (family := family) (mult := mult) (vec := vec) probe,
      ← hassembly, hsolve, dotProduct_comm]
  have hsq : 0 ≤ ∑ triple ∈ family,
      mult triple * (coeff triple - (vec triple ⬝ᵥ probe)) ^ 2 :=
    Finset.sum_nonneg fun triple hmem => mul_nonneg (hnonneg triple hmem) (sq_nonneg _)
  have hexpand : ∑ triple ∈ family, mult triple * (coeff triple - (vec triple ⬝ᵥ probe)) ^ 2
      = (∑ triple ∈ family, mult triple * coeff triple ^ 2)
        - 2 * (∑ triple ∈ family, mult triple * coeff triple * (vec triple ⬝ᵥ probe))
        + ∑ triple ∈ family, mult triple * (vec triple ⬝ᵥ probe) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun triple _ => by ring
  rw [hexpand, ← hpair, hquad] at hsq
  linarith

/-- The dyad assembly of nonnegative weights is positive semidefinite. -/
theorem dyadAssembly_posSemidef (hnonneg : ∀ triple ∈ family, 0 ≤ mult triple) :
    (dyadAssembly family mult vec).PosSemidef := by
  rw [dyadAssembly]
  refine Finset.sum_induction _ Matrix.PosSemidef (fun _ _ => Matrix.PosSemidef.add)
    Matrix.PosSemidef.zero fun triple hmem => ?_
  refine Matrix.PosSemidef.smul ?_ (hnonneg triple hmem)
  simpa using Matrix.posSemidef_vecMulVec_self_star (vec triple)

/-- The leverage of a block bounds its own quadratic contribution at every probe. -/
theorem mul_sq_le_leverage_mul (hunit : IsUnit (dyadAssembly family mult vec).det)
    (hnonneg : ∀ triple ∈ family, 0 ≤ mult triple) {triple : Finset (Fin 6)}
    (hmem : triple ∈ family) (probe : Fin 3 → ℝ) :
    mult triple * (vec triple ⬝ᵥ probe) ^ 2
      ≤ (mult triple * (vec triple ⬝ᵥ ((dyadAssembly family mult vec)⁻¹ *ᵥ vec triple)))
        * (probe ⬝ᵥ (dyadAssembly family mult vec *ᵥ probe)) := by
  set assembly := dyadAssembly family mult vec with hassembly
  set root : Fin 3 → ℝ := assembly⁻¹ *ᵥ vec triple with hroot
  have hsolve : assembly *ᵥ root = vec triple := by
    rw [hroot, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  have hdot : vec triple ⬝ᵥ probe = root ⬝ᵥ (assembly *ᵥ probe) := by
    rw [← hsolve, dotProduct_comm (assembly *ᵥ root) probe,
      dotProduct_dyadAssembly_comm (family := family) (mult := mult) (vec := vec) root probe]
  have hself : vec triple ⬝ᵥ root = root ⬝ᵥ (assembly *ᵥ root) := by
    rw [hsolve, dotProduct_comm]
  have hcs := quadForm_sq_le_mul_of_posSemidef
    (dyadAssembly_posSemidef (family := family) (mult := mult) (vec := vec) hnonneg) root probe
  rw [← hassembly] at hcs
  rw [hdot]
  rw [← hself] at hcs
  have hmul := mul_le_mul_of_nonneg_left hcs (hnonneg triple hmem)
  calc mult triple * (root ⬝ᵥ (assembly *ᵥ probe)) ^ 2
      ≤ mult triple * ((probe ⬝ᵥ (assembly *ᵥ probe)) * (vec triple ⬝ᵥ root)) := hmul
    _ = mult triple * (vec triple ⬝ᵥ root) * (probe ⬝ᵥ (assembly *ᵥ probe)) := by ring

/-- **EVERY LEVERAGE IS AT MOST ONE.** -/
theorem leverage_le_one (hunit : IsUnit (dyadAssembly family mult vec).det)
    (hnonneg : ∀ triple ∈ family, 0 ≤ mult triple) {triple : Finset (Fin 6)}
    (hmem : triple ∈ family) (hpos : 0 < mult triple) :
    mult triple * (vec triple ⬝ᵥ ((dyadAssembly family mult vec)⁻¹ *ᵥ vec triple)) ≤ 1 := by
  classical
  set assembly := dyadAssembly family mult vec with hassembly
  set coeff : Finset (Fin 6) → ℝ := fun other => if other = triple then 1 else 0 with hcoeff
  have hcombo : ∑ other ∈ family, (mult other * coeff other) • vec other
      = mult triple • vec triple := by
    rw [Finset.sum_eq_single triple]
    · rw [hcoeff]
      simp
    · intro other _ hne
      rw [hcoeff]
      simp [hne]
    · intro hnot
      exact absurd hmem hnot
  have hrhs : ∑ other ∈ family, mult other * coeff other ^ 2 = mult triple := by
    rw [Finset.sum_eq_single triple]
    · rw [hcoeff]
      simp
    · intro other _ hne
      rw [hcoeff]
      simp [hne]
    · intro hnot
      exact absurd hmem hnot
  have hbound := dotProduct_inv_mulVec_le_sum_mul_sq (family := family) (mult := mult)
    (vec := vec) hunit hnonneg coeff
  rw [hcombo, hrhs, ← hassembly, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul] at hbound
  have hkey : mult triple * (mult triple * (vec triple ⬝ᵥ (assembly⁻¹ *ᵥ vec triple)))
      ≤ mult triple * 1 := by
    rw [mul_one]
    calc mult triple * (mult triple * (vec triple ⬝ᵥ (assembly⁻¹ *ᵥ vec triple)))
        = mult triple * (mult triple * (vec triple ⬝ᵥ (assembly⁻¹ *ᵥ vec triple))) := rfl
      _ ≤ mult triple := hbound
  exact le_of_mul_le_mul_left hkey hpos

/-- Every leverage is nonnegative. -/
theorem leverage_nonneg (hunit : IsUnit (dyadAssembly family mult vec).det)
    (hnonneg : ∀ triple ∈ family, 0 ≤ mult triple) {triple : Finset (Fin 6)}
    (hmem : triple ∈ family) :
    0 ≤ mult triple * (vec triple ⬝ᵥ ((dyadAssembly family mult vec)⁻¹ *ᵥ vec triple)) := by
  set assembly := dyadAssembly family mult vec with hassembly
  set root : Fin 3 → ℝ := assembly⁻¹ *ᵥ vec triple with hroot
  have hsolve : assembly *ᵥ root = vec triple := by
    rw [hroot, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  have hself : vec triple ⬝ᵥ root = root ⬝ᵥ (assembly *ᵥ root) := by
    rw [hsolve, dotProduct_comm]
  rw [hself]
  exact mul_nonneg (hnonneg triple hmem)
    (quadForm_nonneg_of_posSemidef
      (dyadAssembly_posSemidef (family := family) (mult := mult) (vec := vec) hnonneg) root)

/-! ## 2. The degree of an atom in the positive blocks -/

/-- The number of blocks with a positive multiplier that contain the atom. -/
noncomputable def positiveDegree (family : Finset (Finset (Fin 6)))
    (multiplier : Finset (Fin 6) → ℝ)
    (atomIndex : Fin 6) : ℕ :=
  ((family.filter fun triple => 0 < multiplier triple).filter fun triple =>
    atomIndex ∈ triple).card

/-- The degrees of the six atoms sum to three times the number of positive blocks, because
every block of the argmax family is a triple. -/
theorem sum_positiveDegree_eq (family : Finset (Finset (Fin 6))) (multiplier : Finset (Fin 6) → ℝ)
    (hcard3 : ∀ triple ∈ family, triple.card = 3) :
    ∑ atomIndex : Fin 6, positiveDegree family multiplier atomIndex
      = 3 * (family.filter fun triple => 0 < multiplier triple).card := by
  classical
  set pos := family.filter fun triple => 0 < multiplier triple with hpos
  have hstep : ∀ atomIndex : Fin 6, positiveDegree family multiplier atomIndex
      = ∑ triple ∈ pos, if atomIndex ∈ triple then 1 else 0 := by
    intro atomIndex
    rw [positiveDegree, ← hpos, Finset.card_filter]
  have hswap : ∑ atomIndex : Fin 6, positiveDegree family multiplier atomIndex
      = ∑ triple ∈ pos, ∑ atomIndex : Fin 6, if atomIndex ∈ triple then 1 else 0 := by
    rw [Finset.sum_congr rfl fun atomIndex _ => hstep atomIndex, Finset.sum_comm]
  rw [hswap]
  have hinner : ∀ triple ∈ pos, (∑ atomIndex : Fin 6, if atomIndex ∈ triple then 1 else 0) = 3 := by
    intro triple hmem
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact hcard3 triple (Finset.mem_of_mem_filter triple hmem)
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_comm]

/-! ## 3. The degree law at a count-six crux -/

/-- **THE DEGREE LAW.**  At a count-six crux, for the kernel's own tight selection, the atoms of
low degree are scarce: twice the number of atoms in exactly one positive block plus the number
of atoms in exactly two positive blocks is at most three.

The proof pairs four leverage bounds with `Σ_c w_c = 1 + 6 v < 1`. -/
theorem SixThreeCrux.two_mul_card_degree_one_add_card_degree_two_le_three (crux : SixThreeCrux)
    (hsix : (chartArgmaxFamily (chartPointOfDesign crux.design)).card = 6)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)} {multiplier : Finset (Fin 6) → ℝ}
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
    (hnonneg : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      0 ≤ multiplier triple)
    (hmulSum : ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      multiplier triple = 1)
    (hweightSum : ∑ atomIndex : Fin 6, (chartPointOfDesign crux.design).weight atomIndex = 1)
    (hcommute : (chartPointOfDesign crux.design).chart
        * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir
      = chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir * (chartPointOfDesign crux.design).chart) :
    2 * (Finset.univ.filter fun atomIndex : Fin 6 =>
          positiveDegree (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
            atomIndex = 1).card
      + (Finset.univ.filter fun atomIndex : Fin 6 =>
          positiveDegree (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
            atomIndex = 2).card ≤ 3 := by
  classical
  set point := chartPointOfDesign crux.design with hpoint
  set family := chartArgmaxFamily point with hfamily
  set frame := scaledAtomRows crux.design with hframe
  set pos := family.filter fun triple => 0 < multiplier triple with hpos
  set tightVec : Finset (Fin 6) → (Fin 3 → ℝ) := fun triple => frameᵀ *ᵥ tightDir triple
    with htightVec
  set weightAt : Fin 6 → ℝ := fun atomIndex => point.weight atomIndex + chartObjective point
    with hweightAt
  set assembly : Matrix (Fin 3) (Fin 3) ℝ := dyadAssembly family multiplier tightVec
    with hassemblyDef
  have hcommuteBlock : point.chart * chartAssemblyMatrix family multiplier tightDir
      = chartAssemblyMatrix family multiplier tightDir * point.chart := hcommute
  have hfloor : ∀ atomIndex, 0 < weightAt atomIndex :=
    crux.weight_add_value_pos_of_tightDir htight
  have hsumlt : ∑ atomIndex, weightAt atomIndex < 1 := by
    simp only [hweightAt]
    rw [Finset.sum_add_distrib, hweightSum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    have := crux.hasNegativeChartValue
    linarith
  have hlt1 : ∀ atomIndex, weightAt atomIndex < 1 := by
    intro atomIndex
    have hle : weightAt atomIndex ≤ ∑ index, weightAt index :=
      Finset.single_le_sum (fun index _ => (hfloor index).le) (Finset.mem_univ atomIndex)
    linarith
  have hcard3 : ∀ triple ∈ family, triple.card = 3 :=
    fun triple hmem => ((mem_chartArgmaxFamily_iff point triple).mp hmem).1
  have hposSub : pos ⊆ family := Finset.filter_subset _ _
  have hposMem : ∀ triple, triple ∈ pos ↔ triple ∈ family ∧ 0 < multiplier triple :=
    fun triple => Finset.mem_filter
  -- the positive tight vectors span, so the assembly is invertible
  have hspan : ∀ normal : Fin 3 → ℝ, (∀ triple ∈ pos, normal ⬝ᵥ tightVec triple = 0) →
      normal = 0 := by
    intro normal hperp
    refine positiveSpanSixThree crux tightDir multiplier htight hassembly hannihilator hnonneg
      hmulSum hweightSum hcommute hsix normal fun triple hmem hmul => ?_
    exact hperp triple ((hposMem triple).mpr ⟨hmem, hmul⟩)
  have hassembly_inj : ∀ probe : Fin 3 → ℝ, assembly *ᵥ probe = 0 → probe = 0 := by
    intro probe hzero
    have hquad : probe ⬝ᵥ (assembly *ᵥ probe)
        = ∑ triple ∈ family, multiplier triple * (tightVec triple ⬝ᵥ probe) ^ 2 :=
      dotProduct_dyadAssembly_mulVec probe
    rw [hzero, dotProduct_zero] at hquad
    have hterms : ∀ triple ∈ family, multiplier triple * (tightVec triple ⬝ᵥ probe) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun triple hmem =>
        mul_nonneg (hnonneg triple hmem) (sq_nonneg _)).mp hquad.symm
    refine hspan probe fun triple hmem => ?_
    obtain ⟨hfam, hmul⟩ := (hposMem triple).mp hmem
    rcases mul_eq_zero.mp (hterms triple hfam) with hzero' | hzero'
    · exact absurd hzero' hmul.ne'
    · rw [dotProduct_comm]
      exact pow_eq_zero_iff two_ne_zero |>.mp hzero'
  have hunit : IsUnit assembly.det := by
    rw [isUnit_iff_ne_zero]
    intro hdet
    obtain ⟨probe, hne, hzero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    exact hne (hassembly_inj probe hzero)
  -- the atom vectors and the diagonal law
  set atomVec : Fin 6 → (Fin 3 → ℝ) := fun atomIndex => assembly *ᵥ frame atomIndex with hatomVec
  have hrowdot : ∀ triple atomIndex, tightVec triple ⬝ᵥ frame atomIndex
      = (point.chart *ᵥ tightDir triple) atomIndex := by
    intro triple atomIndex
    rw [dotProduct_comm, hpoint, chart_mulVec_eq_row_dotProduct]
  have hdiag : ∀ atomIndex, frame atomIndex ⬝ᵥ atomVec atomIndex
      = weightAt atomIndex * (6 : ℝ)⁻¹ := by
    intro atomIndex
    rw [hatomVec]
    have hexp : frame atomIndex ⬝ᵥ (assembly *ᵥ frame atomIndex)
        = ∑ triple ∈ family, multiplier triple * (tightVec triple ⬝ᵥ frame atomIndex) ^ 2 :=
      dotProduct_dyadAssembly_mulVec _
    rw [hexp, Finset.sum_congr rfl fun triple _ => by rw [hrowdot triple atomIndex]]
    exact sum_mul_chart_mulVec_sq_eq point htight hassembly hcommuteBlock atomIndex
  have hdiagpos : ∀ atomIndex, 0 < frame atomIndex ⬝ᵥ atomVec atomIndex := by
    intro atomIndex
    rw [hdiag atomIndex]
    have := hfloor atomIndex
    positivity
  have hframeNe : ∀ atomIndex, frame atomIndex ≠ 0 := by
    intro atomIndex hzero
    have := hdiagpos atomIndex
    rw [hzero, zero_dotProduct] at this
    exact lt_irrefl 0 this
  -- the row law through an atom, restricted to the positive blocks
  have hrowLaw : ∀ atomIndex, weightAt atomIndex • atomVec atomIndex
      = ∑ triple ∈ pos.filter fun triple => atomIndex ∈ triple,
        (multiplier triple * (tightVec triple ⬝ᵥ frame atomIndex)) • tightVec triple := by
    intro atomIndex
    have hu_eq : atomVec atomIndex = ∑ triple ∈ family, multiplier triple
        • ((point.chart *ᵥ tightDir triple) atomIndex • tightVec triple) := by
      have hunfold : atomVec atomIndex
          = dyadAssembly family multiplier tightVec *ᵥ frame atomIndex := rfl
      rw [hunfold, dyadAssembly_mulVec]
      exact Finset.sum_congr rfl fun triple _ => by
        rw [hrowdot triple atomIndex, smul_smul]
    have hin : weightAt atomIndex • atomVec atomIndex = ∑ triple ∈ family, multiplier triple
        • (if atomIndex ∈ triple then
            (point.chart *ᵥ tightDir triple) atomIndex • tightVec triple else 0) := by
      ext coord
      have hlaw := sum_ite_mem_mul_frame_eq_weight_mul_sum crux.design htight hcommuteBlock
        atomIndex coord
      rw [hu_eq]
      simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      rw [← hlaw]
      refine Finset.sum_congr rfl fun triple _ => ?_
      by_cases hmem : atomIndex ∈ triple
      · simp only [hmem, ↓reduceIte]
        rfl
      · simp only [hmem, ↓reduceIte, Pi.zero_apply, mul_zero]
    rw [hin, sum_smul_ite_eq_sum_filter_pos hnonneg, ← hpos]
    exact Finset.sum_congr rfl fun triple _ => by
      rw [hrowdot triple atomIndex, smul_smul]
  -- the leverages of the blocks and of the atoms
  set leverage : Finset (Fin 6) → ℝ := fun triple =>
    multiplier triple * (tightVec triple ⬝ᵥ (assembly⁻¹ *ᵥ tightVec triple)) with hleverage
  have hleverageZero : ∀ triple ∈ family, ¬ (0 < multiplier triple) → leverage triple = 0 := by
    intro triple hmem hnot
    have hzero : multiplier triple = 0 := le_antisymm (not_lt.mp hnot) (hnonneg triple hmem)
    rw [hleverage]
    simp [hzero]
  have hleverageNonneg : ∀ triple ∈ family, 0 ≤ leverage triple := fun triple hmem =>
    leverage_nonneg hunit hnonneg hmem
  have hleverageLe : ∀ triple ∈ pos, leverage triple ≤ 1 := by
    intro triple hmem
    obtain ⟨hfam, hmul⟩ := (hposMem triple).mp hmem
    exact leverage_le_one hunit hnonneg hfam hmul
  have hleverageSum : ∑ triple ∈ family, leverage triple = 3 :=
    sum_leverage_eq_three (family := family) (mult := multiplier) (vec := tightVec) hunit
  set atomLeverage : Fin 6 → ℝ := fun atomIndex =>
    ∑ triple ∈ family.filter fun triple => atomIndex ∈ triple, leverage triple with hatomLeverage
  have hatomLeveragePos : ∀ atomIndex, atomLeverage atomIndex
      = ∑ triple ∈ pos.filter fun triple => atomIndex ∈ triple, leverage triple := by
    intro atomIndex
    have hsub : (pos.filter fun triple => atomIndex ∈ triple)
        ⊆ family.filter fun triple => atomIndex ∈ triple := by
      intro triple hmem
      rw [Finset.mem_filter] at hmem ⊢
      exact ⟨hposSub hmem.1, hmem.2⟩
    refine (Finset.sum_subset hsub ?_).symm
    intro triple hmem hnot
    rw [Finset.mem_filter] at hmem
    refine hleverageZero triple hmem.1 fun hmul => hnot ?_
    exact Finset.mem_filter.mpr ⟨(hposMem triple).mpr ⟨hmem.1, hmul⟩, hmem.2⟩
  have hatomLeverageSum : ∑ atomIndex : Fin 6, atomLeverage atomIndex = 9 := by
    have hite : ∀ atomIndex : Fin 6, atomLeverage atomIndex
        = ∑ triple ∈ family, if atomIndex ∈ triple then leverage triple else 0 := by
      intro atomIndex
      simp only [hatomLeverage]
      rw [Finset.sum_filter]
    rw [Finset.sum_congr rfl fun atomIndex _ => hite atomIndex, Finset.sum_comm]
    have hinner : ∀ triple ∈ family,
        (∑ atomIndex : Fin 6, if atomIndex ∈ triple then leverage triple else 0)
          = 3 * leverage triple := by
      intro triple hmem
      rw [← Finset.sum_filter, Finset.sum_const, Finset.filter_mem_eq_inter, Finset.univ_inter,
        hcard3 triple hmem, nsmul_eq_mul]
      norm_num
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, hleverageSum]
    norm_num
  have hdegeq : ∀ atomIndex : Fin 6, positiveDegree family multiplier atomIndex
      = (pos.filter fun triple => atomIndex ∈ triple).card := fun _ => rfl
  -- the diagonal split of the row law
  have hsplitFamily : ∀ atomIndex : Fin 6,
      ∑ triple ∈ family, multiplier triple * (tightVec triple ⬝ᵥ frame atomIndex) ^ 2
        = frame atomIndex ⬝ᵥ atomVec atomIndex := fun atomIndex =>
    (dotProduct_dyadAssembly_mulVec (frame atomIndex)).symm
  have hthrough : ∀ atomIndex : Fin 6,
      ∑ triple ∈ family.filter (fun triple => atomIndex ∈ triple),
          multiplier triple * (tightVec triple ⬝ᵥ frame atomIndex) ^ 2
        = weightAt atomIndex * (frame atomIndex ⬝ᵥ atomVec atomIndex) := by
    intro atomIndex
    have hlawdiag := sum_ite_mem_mul_eq_weight_mul_sum point htight hcommuteBlock
      atomIndex atomIndex
    have hL : ∑ triple ∈ family.filter (fun triple => atomIndex ∈ triple),
          multiplier triple * (tightVec triple ⬝ᵥ frame atomIndex) ^ 2
        = ∑ triple ∈ family, multiplier triple
          * (if atomIndex ∈ triple then
              (point.chart *ᵥ tightDir triple) atomIndex
                * (point.chart *ᵥ tightDir triple) atomIndex else 0) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun triple _ => ?_
      by_cases hmem : atomIndex ∈ triple
      · simp only [hmem, ↓reduceIte, hrowdot triple atomIndex]
        ring
      · simp only [hmem, ↓reduceIte, mul_zero]
    have hR : frame atomIndex ⬝ᵥ atomVec atomIndex
        = ∑ triple ∈ family, multiplier triple
          * ((point.chart *ᵥ tightDir triple) atomIndex
            * (point.chart *ᵥ tightDir triple) atomIndex) := by
      rw [← hsplitFamily atomIndex]
      exact Finset.sum_congr rfl fun triple _ => by rw [hrowdot triple atomIndex]; ring
    rw [hL, hlawdiag, ← hR]
  -- bound at every atom: the blocks away from the atom
  have hbound2 : ∀ atomIndex : Fin 6, atomLeverage atomIndex ≤ 2 + weightAt atomIndex := by
    intro atomIndex
    have hsplit := Finset.sum_filter_add_sum_filter_not family
      (fun triple => atomIndex ∈ triple)
      (fun triple => multiplier triple * (tightVec triple ⬝ᵥ frame atomIndex) ^ 2)
    have haway : ∑ triple ∈ family.filter (fun triple => atomIndex ∉ triple),
          multiplier triple * (tightVec triple ⬝ᵥ frame atomIndex) ^ 2
        = (1 - weightAt atomIndex) * (frame atomIndex ⬝ᵥ atomVec atomIndex) := by
      have := hsplitFamily atomIndex
      rw [hthrough atomIndex] at hsplit
      linarith [hsplit, this]
    have hleverageSplit := Finset.sum_filter_add_sum_filter_not family
      (fun triple => atomIndex ∈ triple) leverage
    have hcs : ∑ triple ∈ family.filter (fun triple => atomIndex ∉ triple),
          multiplier triple * (tightVec triple ⬝ᵥ frame atomIndex) ^ 2
        ≤ (∑ triple ∈ family.filter (fun triple => atomIndex ∉ triple), leverage triple)
          * (frame atomIndex ⬝ᵥ atomVec atomIndex) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun triple hmem => ?_
      exact mul_sq_le_leverage_mul hunit hnonneg (Finset.mem_of_mem_filter triple hmem)
        (frame atomIndex)
    rw [haway] at hcs
    have hsumaway : ∑ triple ∈ family.filter (fun triple => atomIndex ∉ triple), leverage triple
        = 3 - atomLeverage atomIndex := by
      simp only [hatomLeverage]
      linarith [hleverageSplit, hleverageSum]
    rw [hsumaway] at hcs
    have hpos' := hdiagpos atomIndex
    nlinarith [hcs, hpos']
  -- an atom in exactly one positive block: its leverage is its level weight
  have hbound1 : ∀ atomIndex : Fin 6, positiveDegree family multiplier atomIndex = 1 →
      atomLeverage atomIndex = weightAt atomIndex := by
    intro atomIndex hdeg
    obtain ⟨block, hblock⟩ := Finset.card_eq_one.mp (by rw [← hdegeq atomIndex]; exact hdeg)
    have hrow := hrowLaw atomIndex
    rw [hblock, Finset.sum_singleton] at hrow
    have hkappaNe : multiplier block * (tightVec block ⬝ᵥ frame atomIndex) ≠ 0 := by
      intro hzero
      rw [hzero, zero_smul] at hrow
      have hAtom : atomVec atomIndex = 0 :=
        (smul_eq_zero.mp hrow).resolve_left (hfloor atomIndex).ne'
      have hcontra := hdiagpos atomIndex
      rw [hAtom, dotProduct_zero] at hcontra
      exact lt_irrefl 0 hcontra
    have hsolve : assembly *ᵥ ((weightAt atomIndex
        / (multiplier block * (tightVec block ⬝ᵥ frame atomIndex))) • frame atomIndex)
          = tightVec block := by
      rw [Matrix.mulVec_smul]
      have hAf : assembly *ᵥ frame atomIndex = atomVec atomIndex := rfl
      rw [hAf, div_eq_inv_mul, ← smul_smul, hrow, smul_smul, inv_mul_cancel₀ hkappaNe, one_smul]
    have hinvsolve : assembly *ᵥ (assembly⁻¹ *ᵥ tightVec block) = tightVec block := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
    have hx : assembly⁻¹ *ᵥ tightVec block
        = (weightAt atomIndex
          / (multiplier block * (tightVec block ⬝ᵥ frame atomIndex))) • frame atomIndex := by
      refine sub_eq_zero.mp (hassembly_inj _ ?_)
      rw [Matrix.mulVec_sub, hinvsolve, hsolve, sub_self]
    have hlev : leverage block = weightAt atomIndex := by
      have hdef : leverage block
          = multiplier block * (tightVec block ⬝ᵥ (assembly⁻¹ *ᵥ tightVec block)) := rfl
      rw [hdef, hx, dotProduct_smul, smul_eq_mul]
      rw [show multiplier block * (weightAt atomIndex
            / (multiplier block * (tightVec block ⬝ᵥ frame atomIndex))
            * (tightVec block ⬝ᵥ frame atomIndex))
          = weightAt atomIndex * ((multiplier block * (tightVec block ⬝ᵥ frame atomIndex))
            / (multiplier block * (tightVec block ⬝ᵥ frame atomIndex))) from by ring]
      rw [div_self hkappaNe, mul_one]
    rw [hatomLeveragePos atomIndex, hblock, Finset.sum_singleton, hlev]
  -- an atom in exactly two positive blocks: the two-block eigenvalue relation
  have hboundTwo : ∀ atomIndex : Fin 6, positiveDegree family multiplier atomIndex = 2 →
      atomLeverage atomIndex ≤ 1 + weightAt atomIndex := by
    intro atomIndex hdeg
    obtain ⟨blockS, blockT, hne, hpair⟩ :=
      Finset.card_eq_two.mp (by rw [← hdegeq atomIndex]; exact hdeg)
    have hmemS : blockS ∈ pos.filter fun triple => atomIndex ∈ triple := by
      rw [hpair]; simp
    have hmemT : blockT ∈ pos.filter fun triple => atomIndex ∈ triple := by
      rw [hpair]; simp
    have hSpos : blockS ∈ pos := Finset.mem_of_mem_filter blockS hmemS
    have hTpos : blockT ∈ pos := Finset.mem_of_mem_filter blockT hmemT
    have hSfam : blockS ∈ family := hposSub hSpos
    have hTfam : blockT ∈ family := hposSub hTpos
    have hSmul : 0 < multiplier blockS := ((hposMem blockS).mp hSpos).2
    have hTmul : 0 < multiplier blockT := ((hposMem blockT).mp hTpos).2
    have hsolveS : assembly *ᵥ (assembly⁻¹ *ᵥ tightVec blockS) = tightVec blockS := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
    have hsolveT : assembly *ᵥ (assembly⁻¹ *ᵥ tightVec blockT) = tightVec blockT := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
    have hgsymm : tightVec blockT ⬝ᵥ (assembly⁻¹ *ᵥ tightVec blockS)
        = tightVec blockS ⬝ᵥ (assembly⁻¹ *ᵥ tightVec blockT) := by
      calc tightVec blockT ⬝ᵥ (assembly⁻¹ *ᵥ tightVec blockS)
          = (assembly *ᵥ (assembly⁻¹ *ᵥ tightVec blockT)) ⬝ᵥ (assembly⁻¹ *ᵥ tightVec blockS) := by
            rw [hsolveT]
        _ = (assembly⁻¹ *ᵥ tightVec blockS) ⬝ᵥ (assembly *ᵥ (assembly⁻¹ *ᵥ tightVec blockT)) :=
            dotProduct_comm _ _
        _ = (assembly⁻¹ *ᵥ tightVec blockT) ⬝ᵥ (assembly *ᵥ (assembly⁻¹ *ᵥ tightVec blockS)) :=
            dotProduct_dyadAssembly_comm (family := family) (mult := multiplier)
              (vec := tightVec) _ _
        _ = (assembly⁻¹ *ᵥ tightVec blockT) ⬝ᵥ tightVec blockS := by rw [hsolveS]
        _ = tightVec blockS ⬝ᵥ (assembly⁻¹ *ᵥ tightVec blockT) := dotProduct_comm _ _
    have hrow := hrowLaw atomIndex
    rw [hpair, Finset.sum_pair hne] at hrow
    have heig : weightAt atomIndex • frame atomIndex
        = (multiplier blockS * (tightVec blockS ⬝ᵥ frame atomIndex))
            • (assembly⁻¹ *ᵥ tightVec blockS)
          + (multiplier blockT * (tightVec blockT ⬝ᵥ frame atomIndex))
            • (assembly⁻¹ *ᵥ tightVec blockT) := by
      refine sub_eq_zero.mp (hassembly_inj _ ?_)
      rw [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        Matrix.mulVec_smul, hsolveS, hsolveT]
      have hAf : assembly *ᵥ frame atomIndex = atomVec atomIndex := rfl
      rw [hAf, hrow, sub_self]
    have hdotS := congrArg (fun probe => tightVec blockS ⬝ᵥ probe) heig
    have hdotT := congrArg (fun probe => tightVec blockT ⬝ᵥ probe) heig
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul] at hdotS hdotT
    have hthetaS : leverage blockS
        = multiplier blockS * (tightVec blockS ⬝ᵥ (assembly⁻¹ *ᵥ tightVec blockS)) := rfl
    have hthetaT : leverage blockT
        = multiplier blockT * (tightVec blockT ⬝ᵥ (assembly⁻¹ *ᵥ tightVec blockT)) := rfl
    have hE1 : weightAt atomIndex * (multiplier blockS * (tightVec blockS ⬝ᵥ frame atomIndex))
        = (multiplier blockS * (tightVec blockS ⬝ᵥ frame atomIndex)) * leverage blockS
          + (multiplier blockT * (tightVec blockT ⬝ᵥ frame atomIndex))
            * (multiplier blockS * (tightVec blockS ⬝ᵥ (assembly⁻¹ *ᵥ tightVec blockT))) := by
      rw [hthetaS]
      linear_combination multiplier blockS * hdotS
    have hE2 : weightAt atomIndex * (multiplier blockT * (tightVec blockT ⬝ᵥ frame atomIndex))
        = (multiplier blockS * (tightVec blockS ⬝ᵥ frame atomIndex))
            * (multiplier blockT * (tightVec blockS ⬝ᵥ (assembly⁻¹ *ᵥ tightVec blockT)))
          + (multiplier blockT * (tightVec blockT ⬝ᵥ frame atomIndex)) * leverage blockT := by
      rw [hthetaT, ← hgsymm]
      linear_combination multiplier blockT * hdotT
    have hnotboth : ¬ ((multiplier blockS * (tightVec blockS ⬝ᵥ frame atomIndex)) = 0
        ∧ (multiplier blockT * (tightVec blockT ⬝ᵥ frame atomIndex)) = 0) := by
      rintro ⟨hS0, hT0⟩
      rw [hS0, hT0, zero_smul, zero_smul, add_zero] at heig
      have hframeZero : frame atomIndex = 0 :=
        (smul_eq_zero.mp heig).resolve_left (hfloor atomIndex).ne'
      exact hframeNe atomIndex hframeZero
    have hprod : (weightAt atomIndex - leverage blockS) * (weightAt atomIndex - leverage blockT)
        = multiplier blockS * multiplier blockT
          * (tightVec blockS ⬝ᵥ (assembly⁻¹ *ᵥ tightVec blockT)) ^ 2 := by
      by_cases hpS : (multiplier blockS * (tightVec blockS ⬝ᵥ frame atomIndex)) = 0
      · have hpT : (multiplier blockT * (tightVec blockT ⬝ᵥ frame atomIndex)) ≠ 0 := fun h =>
          hnotboth ⟨hpS, h⟩
        have hg : tightVec blockS ⬝ᵥ (assembly⁻¹ *ᵥ tightVec blockT) = 0 := by
          have hzero : (multiplier blockT * (tightVec blockT ⬝ᵥ frame atomIndex))
              * (multiplier blockS * (tightVec blockS ⬝ᵥ (assembly⁻¹ *ᵥ tightVec blockT))) = 0 := by
            rw [hpS] at hE1
            linear_combination -hE1
          rcases mul_eq_zero.mp hzero with h | h
          · exact absurd h hpT
          · rcases mul_eq_zero.mp h with h' | h'
            · exact absurd h' hSmul.ne'
            · exact h'
        have hw : weightAt atomIndex = leverage blockT := by
          have hzero : (weightAt atomIndex - leverage blockT)
              * (multiplier blockT * (tightVec blockT ⬝ᵥ frame atomIndex)) = 0 := by
            rw [hpS] at hE2
            linear_combination hE2
          rcases mul_eq_zero.mp hzero with h | h
          · linarith
          · exact absurd h hpT
        rw [hw, hg, sub_self, mul_zero]
        ring
      · by_cases hpT : (multiplier blockT * (tightVec blockT ⬝ᵥ frame atomIndex)) = 0
        · have hg : tightVec blockS ⬝ᵥ (assembly⁻¹ *ᵥ tightVec blockT) = 0 := by
            rw [hpT] at hE2
            have hzero : (multiplier blockS * (tightVec blockS ⬝ᵥ frame atomIndex))
                * (multiplier blockT
                  * (tightVec blockS ⬝ᵥ (assembly⁻¹ *ᵥ tightVec blockT))) = 0 := by
              linarith [hE2]
            rcases mul_eq_zero.mp hzero with h | h
            · exact absurd h hpS
            · rcases mul_eq_zero.mp h with h' | h'
              · exact absurd h' hTmul.ne'
              · exact h'
          have hw : weightAt atomIndex = leverage blockS := by
            have hzero : (weightAt atomIndex - leverage blockS)
                * (multiplier blockS * (tightVec blockS ⬝ᵥ frame atomIndex)) = 0 := by
              rw [hpT] at hE1
              linear_combination hE1
            rcases mul_eq_zero.mp hzero with h | h
            · linarith
            · exact absurd h hpS
          rw [hw, hg, sub_self, zero_mul]
          ring
        · refine mul_right_cancel₀ (mul_ne_zero hpS hpT) ?_
          calc ((weightAt atomIndex - leverage blockS) * (weightAt atomIndex - leverage blockT))
                * ((multiplier blockS * (tightVec blockS ⬝ᵥ frame atomIndex))
                  * (multiplier blockT * (tightVec blockT ⬝ᵥ frame atomIndex)))
              = ((weightAt atomIndex - leverage blockS)
                  * (multiplier blockS * (tightVec blockS ⬝ᵥ frame atomIndex)))
                * ((weightAt atomIndex - leverage blockT)
                  * (multiplier blockT * (tightVec blockT ⬝ᵥ frame atomIndex))) := by ring
            _ = ((multiplier blockT * (tightVec blockT ⬝ᵥ frame atomIndex))
                  * (multiplier blockS
                    * (tightVec blockS ⬝ᵥ (assembly⁻¹ *ᵥ tightVec blockT))))
                * ((multiplier blockS * (tightVec blockS ⬝ᵥ frame atomIndex))
                  * (multiplier blockT
                    * (tightVec blockS ⬝ᵥ (assembly⁻¹ *ᵥ tightVec blockT)))) := by
                  rw [show (weightAt atomIndex - leverage blockS)
                        * (multiplier blockS * (tightVec blockS ⬝ᵥ frame atomIndex))
                      = (multiplier blockT * (tightVec blockT ⬝ᵥ frame atomIndex))
                        * (multiplier blockS
                          * (tightVec blockS ⬝ᵥ (assembly⁻¹ *ᵥ tightVec blockT))) from by
                    linarith [hE1],
                    show (weightAt atomIndex - leverage blockT)
                        * (multiplier blockT * (tightVec blockT ⬝ᵥ frame atomIndex))
                      = (multiplier blockS * (tightVec blockS ⬝ᵥ frame atomIndex))
                        * (multiplier blockT
                          * (tightVec blockS ⬝ᵥ (assembly⁻¹ *ᵥ tightVec blockT))) from by
                    linarith [hE2]]
            _ = (multiplier blockS * multiplier blockT
                  * (tightVec blockS ⬝ᵥ (assembly⁻¹ *ᵥ tightVec blockT)) ^ 2)
                * ((multiplier blockS * (tightVec blockS ⬝ᵥ frame atomIndex))
                  * (multiplier blockT * (tightVec blockT ⬝ᵥ frame atomIndex))) := by ring
    -- the dual bound on the two-block Gram
    have hdisc : multiplier blockS * multiplier blockT
        * (tightVec blockS ⬝ᵥ (assembly⁻¹ *ᵥ tightVec blockT)) ^ 2
          ≤ (1 - leverage blockS) * (1 - leverage blockT) := by
      have hquad : ∀ x : ℝ, 0 ≤ (multiplier blockS * (1 - leverage blockS)) * x ^ 2
          + 2 * x * (-(multiplier blockS * multiplier blockT
            * (tightVec blockS ⬝ᵥ (assembly⁻¹ *ᵥ tightVec blockT))))
          + (multiplier blockT * (1 - leverage blockT)) := by
        intro x
        set y : ℝ := 1 with hy
        have hsubset : ({blockS, blockT} : Finset (Finset (Fin 6))) ⊆ family := by
          intro triple hmem
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl
          · exact hSfam
          · exact hTfam
        have hcombo : ∑ triple ∈ family,
              (multiplier triple * (if triple = blockS then x else if triple = blockT then y
                else 0)) • tightVec triple
            = (multiplier blockS * x) • tightVec blockS
              + (multiplier blockT * y) • tightVec blockT := by
          rw [← Finset.sum_subset hsubset, Finset.sum_pair hne]
          · simp [Ne.symm hne]
          · intro triple _ hnot
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            simp [hnot.1, hnot.2]
        have hrhs : ∑ triple ∈ family, multiplier triple
              * (if triple = blockS then x else if triple = blockT then y else 0) ^ 2
            = multiplier blockS * x ^ 2 + multiplier blockT * y ^ 2 := by
          rw [← Finset.sum_subset hsubset, Finset.sum_pair hne]
          · simp [Ne.symm hne]
          · intro triple _ hnot
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            simp [hnot.1, hnot.2]
        have hbound := dotProduct_inv_mulVec_le_sum_mul_sq (family := family)
          (mult := multiplier) (vec := tightVec) hunit hnonneg
          (fun triple => if triple = blockS then x else if triple = blockT then y else 0)
        rw [hcombo, hrhs] at hbound
        have hexpand : ((multiplier blockS * x) • tightVec blockS
              + (multiplier blockT * y) • tightVec blockT) ⬝ᵥ
            (assembly⁻¹ *ᵥ ((multiplier blockS * x) • tightVec blockS
              + (multiplier blockT * y) • tightVec blockT))
            = multiplier blockS * x ^ 2 * leverage blockS
              + 2 * multiplier blockS * multiplier blockT * x * y
                * (tightVec blockS ⬝ᵥ (assembly⁻¹ *ᵥ tightVec blockT))
              + multiplier blockT * y ^ 2 * leverage blockT := by
          simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
            smul_dotProduct, dotProduct_smul, smul_eq_mul]
          rw [hgsymm, hthetaS, hthetaT]
          ring
        rw [hexpand] at hbound
        nlinarith [hbound]
      have hnonnegA : 0 ≤ multiplier blockS * (1 - leverage blockS) :=
        mul_nonneg hSmul.le (by linarith [hleverageLe blockS hSpos])
      have hkey := discriminant_le_of_quadratic_nonneg hnonnegA hquad
      have hfactor : 0 < multiplier blockS * multiplier blockT := mul_pos hSmul hTmul
      refine le_of_mul_le_mul_left ?_ hfactor
      nlinarith [hkey]
    have hlt := hlt1 atomIndex
    have hone : 0 < 1 - weightAt atomIndex := by linarith
    have hsum : leverage blockS + leverage blockT ≤ 1 + weightAt atomIndex := by
      have hmul : (leverage blockS + leverage blockT) * (1 - weightAt atomIndex)
          ≤ (1 + weightAt atomIndex) * (1 - weightAt atomIndex) := by nlinarith [hprod, hdisc]
      exact le_of_mul_le_mul_right hmul hone
    rw [hatomLeveragePos atomIndex, hpair, Finset.sum_pair hne]
    exact hsum
  -- the four bounds against the level sum
  have hboundAll : ∀ atomIndex : Fin 6, atomLeverage atomIndex
      ≤ weightAt atomIndex
        + (if positiveDegree family multiplier atomIndex = 1 then (0 : ℝ)
            else if positiveDegree family multiplier atomIndex = 2 then 1 else 2) := by
    intro atomIndex
    by_cases hone : positiveDegree family multiplier atomIndex = 1
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hone), add_zero, hbound1 atomIndex hone]
    · by_cases htwo : positiveDegree family multiplier atomIndex = 2
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hone),
          ite_eq_left_of_eq_true _ _ (eq_true htwo)]
        linarith [hboundTwo atomIndex htwo]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hone),
          ite_eq_right_of_eq_false _ _ (eq_false htwo)]
        linarith [hbound2 atomIndex]
  have hnine : (9 : ℝ) ≤ (∑ atomIndex, weightAt atomIndex)
      + ∑ atomIndex : Fin 6, (if positiveDegree family multiplier atomIndex = 1 then (0 : ℝ)
          else if positiveDegree family multiplier atomIndex = 2 then 1 else 2) := by
    rw [← Finset.sum_add_distrib, ← hatomLeverageSum]
    exact Finset.sum_le_sum fun atomIndex _ => hboundAll atomIndex
  have hcount : ∑ atomIndex : Fin 6, (if positiveDegree family multiplier atomIndex = 1 then (0 : ℝ)
      else if positiveDegree family multiplier atomIndex = 2 then 1 else 2)
      = 12 - (2 * ((Finset.univ.filter fun atomIndex : Fin 6 =>
            positiveDegree family multiplier atomIndex = 1).card : ℝ)
        + ((Finset.univ.filter fun atomIndex : Fin 6 =>
            positiveDegree family multiplier atomIndex = 2).card : ℝ)) := by
    have hsplit : ∀ atomIndex : Fin 6,
        (if positiveDegree family multiplier atomIndex = 1 then (0 : ℝ)
          else if positiveDegree family multiplier atomIndex = 2 then 1 else 2)
        = 2 - (if positiveDegree family multiplier atomIndex = 1 then (2 : ℝ) else 0)
          - (if positiveDegree family multiplier atomIndex = 2 then (1 : ℝ) else 0) := by
      intro atomIndex
      by_cases hone : positiveDegree family multiplier atomIndex = 1
      · simp only [hone, ↓reduceIte]
        norm_num
      · by_cases htwo : positiveDegree family multiplier atomIndex = 2
        · simp only [htwo, ↓reduceIte]
          norm_num
        · simp only [hone, htwo, ↓reduceIte]
          norm_num
    rw [Finset.sum_congr rfl fun atomIndex _ => hsplit atomIndex, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const,
      Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      nsmul_eq_mul, nsmul_eq_mul]
    push_cast
    ring
  rw [hcount] at hnine
  have hstrict : 2 * ((Finset.univ.filter fun atomIndex : Fin 6 =>
        positiveDegree family multiplier atomIndex = 1).card : ℝ)
      + ((Finset.univ.filter fun atomIndex : Fin 6 =>
        positiveDegree family multiplier atomIndex = 2).card : ℝ) < 4 := by
    linarith [hsumlt]
  have hcast : ((2 * (Finset.univ.filter fun atomIndex : Fin 6 =>
        positiveDegree family multiplier atomIndex = 1).card
      + (Finset.univ.filter fun atomIndex : Fin 6 =>
        positiveDegree family multiplier atomIndex = 2).card : ℕ) : ℝ) < 4 := by
    push_cast
    linarith [hstrict]
  have hnat : 2 * (Finset.univ.filter fun atomIndex : Fin 6 =>
        positiveDegree family multiplier atomIndex = 1).card
      + (Finset.univ.filter fun atomIndex : Fin 6 =>
        positiveDegree family multiplier atomIndex = 2).card < 4 := by
    exact_mod_cast hcast
  omega

/-! ## 4. The degree sequences that the law kills -/

/-- The six atoms split by degree, and the weighted split adds up to the degree sum. -/
theorem card_degree_split (family : Finset (Finset (Fin 6))) (multiplier : Finset (Fin 6) → ℝ)
    (hone : ∀ atomIndex : Fin 6, 1 ≤ positiveDegree family multiplier atomIndex)
    (hfour : ∀ atomIndex : Fin 6, positiveDegree family multiplier atomIndex ≤ 4) :
    (Finset.univ.filter fun c : Fin 6 => positiveDegree family multiplier c = 1).card
        + (Finset.univ.filter fun c : Fin 6 => positiveDegree family multiplier c = 2).card
        + (Finset.univ.filter fun c : Fin 6 => positiveDegree family multiplier c = 3).card
        + (Finset.univ.filter fun c : Fin 6 => positiveDegree family multiplier c = 4).card = 6
      ∧ (Finset.univ.filter fun c : Fin 6 => positiveDegree family multiplier c = 1).card
        + 2 * (Finset.univ.filter fun c : Fin 6 => positiveDegree family multiplier c = 2).card
        + 3 * (Finset.univ.filter fun c : Fin 6 => positiveDegree family multiplier c = 3).card
        + 4 * (Finset.univ.filter fun c : Fin 6 => positiveDegree family multiplier c = 4).card
        = ∑ c : Fin 6, positiveDegree family multiplier c := by
  classical
  have hcases : ∀ c : Fin 6, positiveDegree family multiplier c = 1
      ∨ positiveDegree family multiplier c = 2 ∨ positiveDegree family multiplier c = 3
      ∨ positiveDegree family multiplier c = 4 := by
    intro c
    have h1 := hone c
    have h4 := hfour c
    omega
  constructor
  · have hstep : ∀ c : Fin 6, (1 : ℕ)
        = (if positiveDegree family multiplier c = 1 then 1 else 0)
          + (if positiveDegree family multiplier c = 2 then 1 else 0)
          + (if positiveDegree family multiplier c = 3 then 1 else 0)
          + (if positiveDegree family multiplier c = 4 then 1 else 0) := by
      intro c
      rcases hcases c with h | h | h | h <;> simp [h]
    have hsum : (∑ _c : Fin 6, (1 : ℕ))
        = ∑ c : Fin 6, ((if positiveDegree family multiplier c = 1 then 1 else 0)
          + (if positiveDegree family multiplier c = 2 then 1 else 0)
          + (if positiveDegree family multiplier c = 3 then 1 else 0)
          + (if positiveDegree family multiplier c = 4 then 1 else 0)) :=
      Finset.sum_congr rfl fun c _ => hstep c
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.card_filter, ← Finset.card_filter, ← Finset.card_filter,
      ← Finset.card_filter] at hsum
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hsum
    omega
  · have hstep : ∀ c : Fin 6, positiveDegree family multiplier c
        = 1 * (if positiveDegree family multiplier c = 1 then 1 else 0)
          + 2 * (if positiveDegree family multiplier c = 2 then 1 else 0)
          + 3 * (if positiveDegree family multiplier c = 3 then 1 else 0)
          + 4 * (if positiveDegree family multiplier c = 4 then 1 else 0) := by
      intro c
      rcases hcases c with h | h | h | h <;> simp [h]
    have hsum : (∑ c : Fin 6, positiveDegree family multiplier c)
        = ∑ c : Fin 6, (1 * (if positiveDegree family multiplier c = 1 then 1 else 0)
          + 2 * (if positiveDegree family multiplier c = 2 then 1 else 0)
          + 3 * (if positiveDegree family multiplier c = 3 then 1 else 0)
          + 4 * (if positiveDegree family multiplier c = 4 then 1 else 0)) :=
      Finset.sum_congr rfl fun c _ => hstep c
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.card_filter, ← Finset.card_filter, ← Finset.card_filter,
      ← Finset.card_filter] at hsum
    omega

/-- Every atom lies in at least one positive block and misses at least one. -/
theorem SixThreeCrux.one_le_positiveDegree (crux : SixThreeCrux)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)} {multiplier : Finset (Fin 6) → ℝ}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hnonneg : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      0 ≤ multiplier triple) (atomIndex : Fin 6) :
    1 ≤ positiveDegree (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
      atomIndex := by
  classical
  obtain ⟨triple, hmem, hmul, hin⟩ := exists_pos_multiplier_mem (chartPointOfDesign crux.design)
    htight hassembly hnonneg atomIndex
  refine Finset.card_pos.mpr ⟨triple, ?_⟩
  rw [Finset.mem_filter]
  exact ⟨Finset.mem_filter.mpr ⟨hmem, hmul⟩, hin⟩

/-- The degree of an atom is less than the number of positive blocks. -/
theorem SixThreeCrux.positiveDegree_lt_card_filter_pos (crux : SixThreeCrux)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)} {multiplier : Finset (Fin 6) → ℝ}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hnonneg : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      0 ≤ multiplier triple)
    (hweightSum : ∑ atomIndex : Fin 6, (chartPointOfDesign crux.design).weight atomIndex = 1)
    (hcommute : (chartPointOfDesign crux.design).chart
        * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir
      = chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir * (chartPointOfDesign crux.design).chart)
    (atomIndex : Fin 6) :
    positiveDegree (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier atomIndex
      < ((chartArgmaxFamily (chartPointOfDesign crux.design)).filter
        fun triple => 0 < multiplier triple).card := by
  classical
  set point := chartPointOfDesign crux.design with hpoint
  have hfloor : ∀ index : Fin 6, 0 < point.weight index + chartObjective point :=
    crux.weight_add_value_pos_of_tightDir htight
  have hsumlt : ∑ index, (point.weight index + chartObjective point) < 1 := by
    rw [Finset.sum_add_distrib, hweightSum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    have := crux.hasNegativeChartValue
    linarith
  have hlt1 : ∀ index : Fin 6, point.weight index + chartObjective point < 1 := by
    intro index
    have hle : point.weight index + chartObjective point
        ≤ ∑ other, (point.weight other + chartObjective point) :=
      Finset.single_le_sum (fun other _ => (hfloor other).le) (Finset.mem_univ index)
    linarith
  obtain ⟨triple, hmem, hmul, hout⟩ := exists_pos_multiplier_not_mem point htight hassembly
    hnonneg hcommute hfloor hlt1 atomIndex
  have hsubset : ((chartArgmaxFamily point).filter fun other => 0 < multiplier other).filter
      (fun other => atomIndex ∈ other)
      ⊆ (chartArgmaxFamily point).filter fun other => 0 < multiplier other :=
    Finset.filter_subset _ _
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsubset).mpr ⟨triple, ?_, ?_⟩)
  · exact Finset.mem_filter.mpr ⟨hmem, hmul⟩
  · intro hcontra
    exact hout (Finset.mem_filter.mp hcontra).2

/-- **NO ATOM OF A COUNT-SIX CRUX LIES IN FOUR OF FIVE POSITIVE BLOCKS.**  At exactly five
positive multipliers the degree law is tight, `2 n_1 + n_2 = 3 + n_4`, so `n_4 = 0` and the
degree sequence is `(3,3,3,2,2,2)` or `(3,3,3,3,2,1)`. -/
theorem SixThreeCrux.positiveDegree_le_three_of_card_filter_pos_eq_five (crux : SixThreeCrux)
    (hsix : (chartArgmaxFamily (chartPointOfDesign crux.design)).card = 6)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)} {multiplier : Finset (Fin 6) → ℝ}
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
    (hnonneg : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      0 ≤ multiplier triple)
    (hmulSum : ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      multiplier triple = 1)
    (hweightSum : ∑ atomIndex : Fin 6, (chartPointOfDesign crux.design).weight atomIndex = 1)
    (hcommute : (chartPointOfDesign crux.design).chart
        * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir
      = chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir * (chartPointOfDesign crux.design).chart)
    (hfive : ((chartArgmaxFamily (chartPointOfDesign crux.design)).filter
      fun triple => 0 < multiplier triple).card = 5)
    (atomIndex : Fin 6) :
    positiveDegree (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
      atomIndex ≤ 3 := by
  classical
  have hcard3 : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design), triple.card = 3 :=
    fun triple hmem => ((mem_chartArgmaxFamily_iff (chartPointOfDesign crux.design) triple).mp hmem).1
  have hone := crux.one_le_positiveDegree htight hassembly hnonneg
  have hlt := crux.positiveDegree_lt_card_filter_pos htight hassembly hnonneg hweightSum hcommute
  have hfourBound : ∀ index : Fin 6,
      positiveDegree (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier index ≤ 4 := by
    intro index
    have := hlt index
    rw [hfive] at this
    omega
  obtain ⟨hsplitCard, hsplitSum⟩ := card_degree_split (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
    hone hfourBound
  have hdegsum : ∑ index : Fin 6, positiveDegree (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier index = 15 := by
    rw [sum_positiveDegree_eq (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier hcard3, hfive]
  have hlaw := crux.two_mul_card_degree_one_add_card_degree_two_le_three hsix htight hassembly
    hannihilator hnonneg hmulSum hweightSum hcommute
  have hnofour : (Finset.univ.filter fun index : Fin 6 =>
      positiveDegree (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier index = 4).card = 0 := by
    rw [hdegsum] at hsplitSum
    omega
  by_contra hcontra
  have hfour : positiveDegree (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier atomIndex = 4 := by
    have := hfourBound atomIndex
    omega
  have hmem : atomIndex ∈ Finset.univ.filter fun index : Fin 6 =>
      positiveDegree (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier index = 4 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ atomIndex, hfour⟩
  rw [Finset.card_eq_zero] at hnofour
  rw [hnofour] at hmem
  exact absurd hmem (Finset.notMem_empty atomIndex)

/-- The degree law implies the landed `Gtz.SixThreeCrux.card_filter_pos_ne_four`: at four
positive blocks `2 n_1 + n_2` is exactly six.  This corollary repeats the content of the landed
theorem, and it stands here only to record that the degree law is strictly stronger. -/
theorem SixThreeCrux.card_filter_pos_ne_four_of_degree_law (crux : SixThreeCrux)
    (hsix : (chartArgmaxFamily (chartPointOfDesign crux.design)).card = 6)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)} {multiplier : Finset (Fin 6) → ℝ}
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
    (hnonneg : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      0 ≤ multiplier triple)
    (hmulSum : ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      multiplier triple = 1)
    (hweightSum : ∑ atomIndex : Fin 6, (chartPointOfDesign crux.design).weight atomIndex = 1)
    (hcommute : (chartPointOfDesign crux.design).chart
        * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir
      = chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir * (chartPointOfDesign crux.design).chart) :
    ((chartArgmaxFamily (chartPointOfDesign crux.design)).filter
      fun triple => 0 < multiplier triple).card ≠ 4 := by
  classical
  intro hfour
  have hcard3 : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design), triple.card = 3 :=
    fun triple hmem => ((mem_chartArgmaxFamily_iff (chartPointOfDesign crux.design) triple).mp hmem).1
  have hone := crux.one_le_positiveDegree htight hassembly hnonneg
  have hlt := crux.positiveDegree_lt_card_filter_pos htight hassembly hnonneg hweightSum hcommute
  have hthreeBound : ∀ index : Fin 6,
      positiveDegree (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier index ≤ 3 := by
    intro index
    have := hlt index
    rw [hfour] at this
    omega
  obtain ⟨hsplitCard, hsplitSum⟩ := card_degree_split (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
    hone fun index => (hthreeBound index).trans (by norm_num)
  have hdegsum : ∑ index : Fin 6, positiveDegree (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier index = 12 := by
    rw [sum_positiveDegree_eq (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier hcard3, hfour]
  have hnofour : (Finset.univ.filter fun index : Fin 6 =>
      positiveDegree (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier index = 4).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro index _
    have := hthreeBound index
    omega
  have hlaw := crux.two_mul_card_degree_one_add_card_degree_two_le_three hsix htight hassembly
    hannihilator hnonneg hmulSum hweightSum hcommute
  rw [hdegsum] at hsplitSum
  omega

end Gtz
