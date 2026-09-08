import Gtz.Wave.SixPositiveMultipliers
import Gtz.Quantitative.WindowPolarity

/-!
# The determinant and the second invariant of the leverage matrix

`Gtz.SixThreeCrux.two_mul_card_degree_one_add_card_degree_two_le_three` reads the leverage
matrix of an atom through its TRACE alone.  A three-by-three matrix has three invariants.
This module lands the other two, and it turns them into an exact formula for the level.

## The objects

With `a_T = Vᵀ y_T` the tight vectors in the range frame, `Ra = Σ_T μ_T a_T a_Tᵀ` the assembly
(`Gtz.dyadAssembly`) and `Ra_c = Σ_{T ∋ c} μ_T a_T a_Tᵀ` its part through the atom `c`
(`atomDyadAssembly`), the leverage matrix of the atom is `X_c = Ra⁻¹ Ra_c`.  The row law makes
the frame row of `c` an eigenvector of `X_c` at the level weight `w_c`.  Write

    Θ_c = trace X_c   (`atomLeverageTrace`),
    δ_c = det X_c = det Ra_c / det Ra   (`atomLeverageDet`),
    δ'_c = det (1 - X_c) = det (Ra - Ra_c) / det Ra   (`coAtomLeverageDet`).

The landed law uses `Θ_c` and no other invariant.

## The four theorems at a crux

* `SixThreeCrux.det_levelWeight_smul_assembly_sub_atom_eq_zero`: the row law in determinant
  form, `det (w_c Ra - Ra_c) = 0`, so `w_c` is a root of the characteristic cubic of `X_c`.
* `SixThreeCrux.atomLeverageTrace_eq`: **the atom identity**

      Θ_c = 1 + w_c + δ_c / w_c - δ'_c / (1 - w_c).

  It comes from the cubic at the two points `w_c` and one, which eliminates the second
  invariant.  It is an identity and not a bound, and it sharpens the atom bounds of the landed
  degree law at once.  `SixThreeCrux.atomLeverageTrace_le_of_card_le_two` reads it at an atom of
  positive degree at most two, where `δ_c = 0`, and
  `SixThreeCrux.atomLeverageTrace_le_two_add` reads it at a general atom, where `δ_c ≤ w_c`.
* `SixThreeCrux.sum_levelWeight_eq_of_card_eq_six`: **the level identity**.  Against the
  leverage count `Σ_c Θ_c = 9` the atom identity gives the level in closed form,

      Σ_c w_c = 3 - Σ_c δ_c / w_c + Σ_c δ'_c / (1 - w_c).

* `SixThreeCrux.two_lt_sum_atomLeverageDet_of_card_eq_six`: **the determinant floor**.  A crux
  has `Σ_c w_c = 1 + 6 v < 1`, so at every count-six crux

      Σ_c δ_c / w_c - Σ_c δ'_c / (1 - w_c) > 2.

  The two determinants carry the whole level.  Without them the right side of the level
  identity is three.  `SixThreeCrux.two_lt_sum_atomLeverageDet_ratio` drops the second sum, and
  `SixThreeCrux.two_lt_sum_atomLeverageDet_ratio_high_degree` puts the floor on the atoms of
  positive degree three or more, which are the only atoms with a nonzero term.

## The window

`SixThreeCrux.det_atomDyadAssembly_le` and `SixThreeCrux.det_coAtomDyadAssembly_le` give
`0 ≤ δ_c ≤ w_c` and `0 ≤ δ'_c ≤ 1 - w_c` at a crux, in the ratio form
`SixThreeCrux.atomLeverageDet_le_levelWeight` and `SixThreeCrux.coAtomLeverageDet_le`.  The
proof uses no eigenvalue and no square root.  It goes through the second compound: the
quadratic form of the adjugate of a dyad assembly is the pair sum

    2 · zᵀ adjugate(Σ_T μ_T a_T a_Tᵀ) z = Σ_S Σ_T μ_S μ_T · det [a_S, a_T, z]²

(`two_mul_dotProduct_adjugate_dyadAssembly`), whose terms are nonnegative.  So the form is
monotone in the family of blocks (`dotProduct_adjugate_dyadAssembly_mono`).

## The Cauchy-Binet form

`det Ra_c` is a geometric quantity that the tight squares and the spill squares cannot express.
At an atom that lies in exactly three blocks with a positive multiplier,
`det_atomDyadAssembly_of_card_eq_three` reads it as

    det Ra_c = μ_{T₁} μ_{T₂} μ_{T₃} · det [a_{T₁}, a_{T₂}, a_{T₃}]²,

three multipliers times the squared Gram determinant of three tight vectors.  At an atom of
positive degree at most two the matrix has rank at most two and the determinant is zero
(`atomLeverageDet_eq_zero_of_card_le_two`).

## Duplicate discipline

The characteristic cubic of a three-by-three matrix is landed:
`Gtz.det_scalar_sub_eq_characteristicCubic` and `Gtz.secondInvariantOfThree`
(`Gtz/Quantitative/WindowPolarity.lean`).  This module imports them and adds only the
shape bridge `smul_one_eq_scalarThree` and `det_smul_one_sub_eq_characteristicCubic`.  A
private copy of the cubic and of the second invariant was written first and then removed.
The name `Gtz.det_smul_one_sub_eq` is taken by `Gtz/Wave/ChartGaleSpectralLaw.lean` and it
means something else.

## What the module does not do

The level identity does not bound `Σ_c w_c`.  Every object of this layer is a function of the
leverage projector `G[S,T] = √(μ_S μ_T) a_Sᵀ Ra⁻¹ a_T` and of the level weights, and that pair
has its own relaxation: `m` vectors `b_T` of three space with `Σ_T b_T b_Tᵀ = 1`, and at every
atom a strictly positive eigenvalue `w_c` of `M_c = Σ_{T ∋ c} b_T b_Tᵀ`.  A search over that
relaxation at 256 bits reaches `Σ_c w_c = 0.89`, inside the crux window `(0.7791, 1)`, at 5 of
the 7 five-block patterns and at 73 of the 74 six-block patterns that survive the landed degree
law and its dual (`scratchpad/fakecrux/logs/qlev_relax.log`).  Every relation of this module
holds at those points to `1e-76`.  The one condition that the layer drops is the tightness of
the block, `Σ_{c ∈ T} (ã_c · a_T) ã_c = a_T`, whose residual at the witness is `0.95`.  The
identities themselves hold at 87 of the 88 census data of counts five to nine, worst residual
`4e-69`, and the one failure is the datum with a singular assembly
(`scratchpad/fakecrux/logs/qlev_ident.log`).
-/

namespace Gtz

open Matrix

/-! ## 1. The characteristic cubic of a three-by-three matrix -/

/-- The scalar multiple of the identity, in the two shapes that the two modules use.  The
landed characteristic cubic `Gtz.det_scalar_sub_eq_characteristicCubic` is stated at
`Matrix.scalar`, and the row law of this module produces the shifted matrix at `• 1`. -/
theorem smul_one_eq_scalarThree (value : ℝ) :
    value • (1 : Matrix (Fin 3) (Fin 3) ℝ) = Matrix.scalar (Fin 3) value := by
  rw [Matrix.smul_one_eq_diagonal, Matrix.scalar_apply]

/-- The landed characteristic cubic, at the shifted matrix that the row law produces. -/
theorem det_smul_one_sub_eq_characteristicCubic (lam : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) :
    (lam • (1 : Matrix (Fin 3) (Fin 3) ℝ) - M).det
      = lam ^ 3 - M.trace * lam ^ 2 + secondInvariantOfThree M * lam - M.det := by
  rw [smul_one_eq_scalarThree]
  exact det_scalar_sub_eq_characteristicCubic M lam

/-- **THE ELIMINATION.**  A cubic with the root `lam` and the value `e` at one has its second
coefficient fixed by its first and its last.  This is the algebra of the atom identity. -/
theorem cubic_elimination {lam theta sigma delta e : ℝ}
    (hroot : lam ^ 3 - theta * lam ^ 2 + sigma * lam - delta = 0)
    (hone : 1 - theta + sigma - delta = e) :
    (1 - lam) * (lam * (1 + lam) - lam * theta + delta) = lam * e := by
  linear_combination (-1 : ℝ) * hroot + lam * hone

/-! ## 2. The leverage matrix of an atom -/

variable {family : Finset (Finset (Fin 6))} {mult : Finset (Fin 6) → ℝ}
  {vec : Finset (Fin 6) → (Fin 3 → ℝ)}

/-- The part of the dyad assembly that runs over the blocks through one atom. -/
noncomputable def atomDyadAssembly (family : Finset (Finset (Fin 6)))
    (mult : Finset (Fin 6) → ℝ) (vec : Finset (Fin 6) → (Fin 3 → ℝ)) (atomIndex : Fin 6) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  dyadAssembly (family.filter fun triple => atomIndex ∈ triple) mult vec

/-- The part of the dyad assembly that runs over the blocks away from one atom. -/
noncomputable def coAtomDyadAssembly (family : Finset (Finset (Fin 6)))
    (mult : Finset (Fin 6) → ℝ) (vec : Finset (Fin 6) → (Fin 3 → ℝ)) (atomIndex : Fin 6) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  dyadAssembly (family.filter fun triple => atomIndex ∉ triple) mult vec

/-- The two parts of the assembly at an atom add up to the assembly. -/
theorem atomDyadAssembly_add_coAtomDyadAssembly (atomIndex : Fin 6) :
    atomDyadAssembly family mult vec atomIndex + coAtomDyadAssembly family mult vec atomIndex
      = dyadAssembly family mult vec := by
  classical
  simpa [atomDyadAssembly, coAtomDyadAssembly, dyadAssembly] using
    Finset.sum_filter_add_sum_filter_not family (fun triple => atomIndex ∈ triple)
      (fun triple => mult triple • vecMulVec (vec triple) (vec triple))

/-- The assembly minus its part at an atom is its part away from the atom. -/
theorem dyadAssembly_sub_atomDyadAssembly (atomIndex : Fin 6) :
    dyadAssembly family mult vec - atomDyadAssembly family mult vec atomIndex
      = coAtomDyadAssembly family mult vec atomIndex := by
  rw [← atomDyadAssembly_add_coAtomDyadAssembly (family := family) (mult := mult) (vec := vec)
    atomIndex]
  abel

/-- Both parts of the assembly are positive semidefinite when the multipliers are. -/
theorem atomDyadAssembly_posSemidef (hnonneg : ∀ triple ∈ family, 0 ≤ mult triple)
    (atomIndex : Fin 6) : (atomDyadAssembly family mult vec atomIndex).PosSemidef :=
  dyadAssembly_posSemidef fun triple hmem => hnonneg triple (Finset.mem_of_mem_filter triple hmem)

theorem coAtomDyadAssembly_posSemidef (hnonneg : ∀ triple ∈ family, 0 ≤ mult triple)
    (atomIndex : Fin 6) : (coAtomDyadAssembly family mult vec atomIndex).PosSemidef :=
  dyadAssembly_posSemidef fun triple hmem => hnonneg triple (Finset.mem_of_mem_filter triple hmem)

/-- **THE ATOM LEVERAGE IS A TRACE.**  The trace of the leverage matrix of an atom is the sum
of the block leverages through it. -/
theorem trace_inv_mul_atomDyadAssembly (atomIndex : Fin 6) :
    ((dyadAssembly family mult vec)⁻¹ * atomDyadAssembly family mult vec atomIndex).trace
      = ∑ triple ∈ family.filter fun triple => atomIndex ∈ triple,
          mult triple * (vec triple ⬝ᵥ ((dyadAssembly family mult vec)⁻¹ *ᵥ vec triple)) := by
  set assembly := dyadAssembly family mult vec with hassembly
  rw [atomDyadAssembly, dyadAssembly, Finset.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun triple _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, trace_mul_vecMulVec, smul_eq_mul]

/-- **THE LEVERAGE COUNT.**  The traces of the six leverage matrices sum to nine, because every
block of the family is a triple. -/
theorem sum_trace_inv_mul_atomDyadAssembly (hunit : IsUnit (dyadAssembly family mult vec).det)
    (hcard3 : ∀ triple ∈ family, triple.card = 3) :
    ∑ atomIndex : Fin 6,
        ((dyadAssembly family mult vec)⁻¹ * atomDyadAssembly family mult vec atomIndex).trace
      = 9 := by
  classical
  set leverage : Finset (Fin 6) → ℝ := fun triple =>
    mult triple * (vec triple ⬝ᵥ ((dyadAssembly family mult vec)⁻¹ *ᵥ vec triple)) with hleverage
  have hstep : ∀ atomIndex : Fin 6,
      ((dyadAssembly family mult vec)⁻¹ * atomDyadAssembly family mult vec atomIndex).trace
        = ∑ triple ∈ family, if atomIndex ∈ triple then leverage triple else 0 := by
    intro atomIndex
    rw [trace_inv_mul_atomDyadAssembly atomIndex, Finset.sum_filter]
  rw [Finset.sum_congr rfl fun atomIndex _ => hstep atomIndex, Finset.sum_comm]
  have hinner : ∀ triple ∈ family,
      (∑ atomIndex : Fin 6, if atomIndex ∈ triple then leverage triple else 0)
        = 3 * leverage triple := by
    intro triple hmem
    rw [← Finset.sum_filter, Finset.sum_const, Finset.filter_mem_eq_inter, Finset.univ_inter,
      hcard3 triple hmem, nsmul_eq_mul]
    norm_num
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum,
    sum_leverage_eq_three (family := family) (mult := mult) (vec := vec) hunit]
  norm_num

/-! ## 3. The determinant of the atom assembly -/

/-- **CAUCHY-BINET AT THREE DYADS.**  The determinant of a sum of three weighted dyads in three
space is the product of the three weights times the squared bracket of the three vectors. -/
theorem det_three_dyads (alpha beta gamma : ℝ) (first second third : Fin 3 → ℝ) :
    (alpha • vecMulVec first first + beta • vecMulVec second second
        + gamma • vecMulVec third third).det
      = alpha * beta * gamma * (Matrix.det (Matrix.of ![first, second, third])) ^ 2 := by
  simp only [Matrix.det_fin_three, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, smul_eq_mul]
  ring

/-- **A DEGREE AT MOST TWO KILLS THE DETERMINANT.**  A sum of at most two dyads in three space
is singular. -/
theorem det_dyadAssembly_eq_zero_of_card_le_two (sub : Finset (Finset (Fin 6)))
    (hcard : sub.card ≤ 2) : (dyadAssembly sub mult vec).det = 0 := by
  classical
  have hcases : sub.card = 0 ∨ sub.card = 1 ∨ sub.card = 2 := by omega
  rcases hcases with hn | hn | hn
  · rw [Finset.card_eq_zero] at hn
    simp [dyadAssembly, hn]
  · obtain ⟨first, hfirst⟩ := Finset.card_eq_one.mp hn
    rw [dyadAssembly, hfirst, Finset.sum_singleton]
    simp only [Matrix.det_fin_three, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    ring
  · obtain ⟨first, second, hne, hpair⟩ := Finset.card_eq_two.mp hn
    rw [dyadAssembly, hpair, Finset.sum_pair hne]
    simp only [Matrix.det_fin_three, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      smul_eq_mul]
    ring

/-! ## 5. The three invariants of the leverage matrix -/

/-- The trace of the leverage matrix `X_c = Ra⁻¹ Ra_c` of an atom. -/
noncomputable def atomLeverageTrace (family : Finset (Finset (Fin 6)))
    (mult : Finset (Fin 6) → ℝ) (vec : Finset (Fin 6) → (Fin 3 → ℝ)) (atomIndex : Fin 6) : ℝ :=
  ((dyadAssembly family mult vec)⁻¹ * atomDyadAssembly family mult vec atomIndex).trace

/-- The determinant of the leverage matrix `X_c` of an atom. -/
noncomputable def atomLeverageDet (family : Finset (Finset (Fin 6)))
    (mult : Finset (Fin 6) → ℝ) (vec : Finset (Fin 6) → (Fin 3 → ℝ)) (atomIndex : Fin 6) : ℝ :=
  (atomDyadAssembly family mult vec atomIndex).det / (dyadAssembly family mult vec).det

/-- The determinant of the complementary leverage matrix `1 - X_c` of an atom. -/
noncomputable def coAtomLeverageDet (family : Finset (Finset (Fin 6)))
    (mult : Finset (Fin 6) → ℝ) (vec : Finset (Fin 6) → (Fin 3 → ℝ)) (atomIndex : Fin 6) : ℝ :=
  (coAtomDyadAssembly family mult vec atomIndex).det / (dyadAssembly family mult vec).det

/-- Both determinants are nonnegative, because both parts of the assembly are positive
semidefinite. -/
theorem atomLeverageDet_nonneg (hnonneg : ∀ triple ∈ family, 0 ≤ mult triple)
    (hpos : 0 < (dyadAssembly family mult vec).det) (atomIndex : Fin 6) :
    0 ≤ atomLeverageDet family mult vec atomIndex :=
  div_nonneg (atomDyadAssembly_posSemidef hnonneg atomIndex).det_nonneg hpos.le

theorem coAtomLeverageDet_nonneg (hnonneg : ∀ triple ∈ family, 0 ≤ mult triple)
    (hpos : 0 < (dyadAssembly family mult vec).det) (atomIndex : Fin 6) :
    0 ≤ coAtomLeverageDet family mult vec atomIndex :=
  div_nonneg (coAtomDyadAssembly_posSemidef hnonneg atomIndex).det_nonneg hpos.le

/-- The leverage traces of the six atoms sum to nine. -/
theorem sum_atomLeverageTrace_eq_nine (hunit : IsUnit (dyadAssembly family mult vec).det)
    (hcard3 : ∀ triple ∈ family, triple.card = 3) :
    ∑ atomIndex : Fin 6, atomLeverageTrace family mult vec atomIndex = 9 :=
  sum_trace_inv_mul_atomDyadAssembly hunit hcard3

/-- The determinant of the leverage matrix is the ratio of the two determinants. -/
theorem det_inv_mul_atomDyadAssembly (atomIndex : Fin 6) :
    ((dyadAssembly family mult vec)⁻¹ * atomDyadAssembly family mult vec atomIndex).det
      = atomLeverageDet family mult vec atomIndex := by
  rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', atomLeverageDet,
    div_eq_inv_mul]

/-- The determinant of the complementary leverage matrix is the complementary ratio. -/
theorem det_one_sub_inv_mul_atomDyadAssembly (hunit : IsUnit (dyadAssembly family mult vec).det)
    (atomIndex : Fin 6) :
    ((1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
        - (dyadAssembly family mult vec)⁻¹ * atomDyadAssembly family mult vec atomIndex).det
      = coAtomLeverageDet family mult vec atomIndex := by
  have hsplit : (1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
      - (dyadAssembly family mult vec)⁻¹ * atomDyadAssembly family mult vec atomIndex
      = (dyadAssembly family mult vec)⁻¹ * coAtomDyadAssembly family mult vec atomIndex := by
    rw [← dyadAssembly_sub_atomDyadAssembly (family := family) (mult := mult) (vec := vec)
      atomIndex, Matrix.mul_sub, ← Matrix.nonsing_inv_mul _ hunit, one_smul]
  rw [hsplit, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', coAtomLeverageDet,
    div_eq_inv_mul]

/-! ## 6. The characteristic identity at a count-six crux -/

/-- **THE DIAGONAL LAW IN THE RANGE FRAME.**  The assembly form at the frame row of an atom is
the level weight over six. -/
theorem SixThreeCrux.frame_dotProduct_dyadAssembly_mulVec (crux : SixThreeCrux)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)} {multiplier : Finset (Fin 6) → ℝ}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hcommute : (chartPointOfDesign crux.design).chart
        * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir
      = chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir * (chartPointOfDesign crux.design).chart)
    (atomIndex : Fin 6) :
    scaledAtomRows crux.design atomIndex ⬝ᵥ
        (dyadAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          (fun triple => (scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple)
          *ᵥ scaledAtomRows crux.design atomIndex)
      = ((chartPointOfDesign crux.design).weight atomIndex
          + chartObjective (chartPointOfDesign crux.design)) * (6 : ℝ)⁻¹ := by
  classical
  set point := chartPointOfDesign crux.design with hpoint
  set family := chartArgmaxFamily point with hfamily
  set frame := scaledAtomRows crux.design with hframe
  set tightVec : Finset (Fin 6) → (Fin 3 → ℝ) := fun triple => frameᵀ *ᵥ tightDir triple
    with htightVec
  have hcommuteBlock : point.chart * chartAssemblyMatrix family multiplier tightDir
      = chartAssemblyMatrix family multiplier tightDir * point.chart := hcommute
  have hrowdot : ∀ triple atomIdx, tightVec triple ⬝ᵥ frame atomIdx
      = (point.chart *ᵥ tightDir triple) atomIdx := by
    intro triple atomIdx
    rw [dotProduct_comm, hpoint, chart_mulVec_eq_row_dotProduct]
  have hexp : frame atomIndex ⬝ᵥ (dyadAssembly family multiplier tightVec *ᵥ frame atomIndex)
      = ∑ triple ∈ family, multiplier triple * (tightVec triple ⬝ᵥ frame atomIndex) ^ 2 :=
    dotProduct_dyadAssembly_mulVec _
  rw [hexp, Finset.sum_congr rfl fun triple _ => by rw [hrowdot triple atomIndex]]
  exact sum_mul_chart_mulVec_sq_eq point htight hassembly hcommuteBlock atomIndex

/-- **THE ROW LAW IN MATRIX FORM.**  The frame row of an atom is an eigenvector of the leverage
matrix at the level weight of the atom. -/
theorem SixThreeCrux.atomDyadAssembly_mulVec_frame (crux : SixThreeCrux)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)} {multiplier : Finset (Fin 6) → ℝ}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hcommute : (chartPointOfDesign crux.design).chart
        * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir
      = chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir * (chartPointOfDesign crux.design).chart)
    (atomIndex : Fin 6) :
    atomDyadAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
        (fun triple => (scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple) atomIndex
        *ᵥ scaledAtomRows crux.design atomIndex
      = ((chartPointOfDesign crux.design).weight atomIndex
          + chartObjective (chartPointOfDesign crux.design))
        • (dyadAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
            (fun triple => (scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple)
            *ᵥ scaledAtomRows crux.design atomIndex) := by
  classical
  set point := chartPointOfDesign crux.design with hpoint
  set family := chartArgmaxFamily point with hfamily
  set frame := scaledAtomRows crux.design with hframe
  set tightVec : Finset (Fin 6) → (Fin 3 → ℝ) := fun triple => frameᵀ *ᵥ tightDir triple
    with htightVec
  set weightAt : ℝ := point.weight atomIndex + chartObjective point with hweightAt
  have hcommuteBlock : point.chart * chartAssemblyMatrix family multiplier tightDir
      = chartAssemblyMatrix family multiplier tightDir * point.chart := hcommute
  have hrowdot : ∀ triple atomIdx, tightVec triple ⬝ᵥ frame atomIdx
      = (point.chart *ᵥ tightDir triple) atomIdx := by
    intro triple atomIdx
    rw [dotProduct_comm, hpoint, chart_mulVec_eq_row_dotProduct]
  ext coord
  have hlaw := sum_ite_mem_mul_frame_eq_weight_mul_sum crux.design htight hcommuteBlock
    atomIndex coord
  have hL : (atomDyadAssembly family multiplier tightVec atomIndex *ᵥ frame atomIndex) coord
      = ∑ triple ∈ family, multiplier triple
        * (if atomIndex ∈ triple then
            (point.chart *ᵥ tightDir triple) atomIndex * tightVec triple coord else 0) := by
    rw [atomDyadAssembly, dyadAssembly_mulVec, Finset.sum_apply, Finset.sum_filter]
    refine Finset.sum_congr rfl fun triple _ => ?_
    by_cases hmem : atomIndex ∈ triple
    · simp only [hmem, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
      rw [hrowdot triple atomIndex]
      ring
    · simp only [hmem, ↓reduceIte, mul_zero]
  have hR : (weightAt • (dyadAssembly family multiplier tightVec *ᵥ frame atomIndex)) coord
      = weightAt * ∑ triple ∈ family, multiplier triple
        * ((point.chart *ᵥ tightDir triple) atomIndex * tightVec triple coord) := by
    rw [Pi.smul_apply, smul_eq_mul, dyadAssembly_mulVec, Finset.sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun triple _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, hrowdot triple atomIndex]
    ring
  rw [hL, hR, hlaw]

/-- **THE FRAME ROW IS NONZERO.** -/
theorem SixThreeCrux.scaledAtomRows_ne_zero (crux : SixThreeCrux)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)} {multiplier : Finset (Fin 6) → ℝ}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hcommute : (chartPointOfDesign crux.design).chart
        * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir
      = chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir * (chartPointOfDesign crux.design).chart)
    (atomIndex : Fin 6) :
    scaledAtomRows crux.design atomIndex ≠ 0 := by
  intro hzero
  have hdiag := crux.frame_dotProduct_dyadAssembly_mulVec htight hassembly hcommute atomIndex
  rw [hzero, zero_dotProduct] at hdiag
  have hfloor : 0 < (chartPointOfDesign crux.design).weight atomIndex
      + chartObjective (chartPointOfDesign crux.design) :=
    crux.weight_add_value_pos_of_tightDir htight atomIndex
  have hpos : (0 : ℝ) < ((chartPointOfDesign crux.design).weight atomIndex
      + chartObjective (chartPointOfDesign crux.design)) * (6 : ℝ)⁻¹ := by positivity
  rw [← hdiag] at hpos
  exact lt_irrefl 0 hpos

/-- **THE ROW LAW IN DETERMINANT FORM.**  At a count-six crux the level weight of an atom is a
root of the characteristic cubic of its leverage matrix: the frame row of the atom is a kernel
vector of `w_c Ra - Ra_c`. -/
theorem SixThreeCrux.det_levelWeight_smul_assembly_sub_atom_eq_zero (crux : SixThreeCrux)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)} {multiplier : Finset (Fin 6) → ℝ}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hcommute : (chartPointOfDesign crux.design).chart
        * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir
      = chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir * (chartPointOfDesign crux.design).chart)
    (atomIndex : Fin 6) :
    (((chartPointOfDesign crux.design).weight atomIndex
          + chartObjective (chartPointOfDesign crux.design))
        • dyadAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
            (fun triple => (scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple)
      - atomDyadAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          (fun triple => (scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple) atomIndex).det = 0 := by
  have hkernel : (((chartPointOfDesign crux.design).weight atomIndex
        + chartObjective (chartPointOfDesign crux.design))
      • dyadAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          (fun triple => (scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple)
      - atomDyadAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          (fun triple => (scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple) atomIndex)
      *ᵥ scaledAtomRows crux.design atomIndex = 0 := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec,
      crux.atomDyadAssembly_mulVec_frame htight hcommute atomIndex, sub_self]
  exact Matrix.exists_mulVec_eq_zero_iff.mp
    ⟨scaledAtomRows crux.design atomIndex,
      crux.scaledAtomRows_ne_zero htight hassembly hcommute atomIndex, hkernel⟩

/-- **THE ASSEMBLY IS INVERTIBLE AT A COUNT-SIX CRUX.**  The positive tight vectors span
(`Gtz.positiveSpanSixThree`), so the dyad assembly of the argmax family is positive definite. -/
theorem SixThreeCrux.isUnit_det_dyadAssembly (crux : SixThreeCrux)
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
    IsUnit (dyadAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
      (fun triple => (scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple)).det := by
  classical
  set point := chartPointOfDesign crux.design with hpoint
  set family := chartArgmaxFamily point with hfamily
  set frame := scaledAtomRows crux.design with hframe
  set tightVec : Finset (Fin 6) → (Fin 3 → ℝ) := fun triple => frameᵀ *ᵥ tightDir triple
    with htightVec
  set assembly : Matrix (Fin 3) (Fin 3) ℝ := dyadAssembly family multiplier tightVec
    with hassemblyDef
  have hposMem : ∀ triple, triple ∈ family.filter (fun triple => 0 < multiplier triple) ↔
      triple ∈ family ∧ 0 < multiplier triple := fun triple => Finset.mem_filter
  have hspan : ∀ normal : Fin 3 → ℝ,
      (∀ triple ∈ family.filter fun triple => 0 < multiplier triple,
        normal ⬝ᵥ tightVec triple = 0) → normal = 0 := by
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
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨probe, hne, hzero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  exact hne (hassembly_inj probe hzero)

/-- **THE DETERMINANT OF THE ASSEMBLY IS POSITIVE AT A COUNT-SIX CRUX.** -/
theorem SixThreeCrux.det_dyadAssembly_pos (crux : SixThreeCrux)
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
    0 < (dyadAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
      (fun triple => (scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple)).det := by
  have hunit := crux.isUnit_det_dyadAssembly hsix htight hassembly hannihilator hnonneg hmulSum
    hweightSum hcommute
  have hnn : (0 : ℝ) ≤ (dyadAssembly (chartArgmaxFamily (chartPointOfDesign crux.design))
      multiplier (fun triple => (scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple)).det :=
    (dyadAssembly_posSemidef hnonneg).det_nonneg
  exact lt_of_le_of_ne hnn (Ne.symm (isUnit_iff_ne_zero.mp hunit))

/-! ## 7. The atom identity and the level identity -/

/-- **THE ATOM IDENTITY.**  At a count-six crux the leverage trace of an atom is fixed by its
level weight and the two determinants:

    Θ_c = 1 + w_c + δ_c / w_c - δ'_c / (1 - w_c).

The proof reads the characteristic cubic of the leverage matrix at the two points `w_c` and
one, which eliminates the second invariant.  With `δ_c ≥ 0` and `δ'_c ≥ 0` the identity gives
back the atom bounds of the landed degree law, and it says exactly how much slack each of them
carries. -/
theorem SixThreeCrux.atomLeverageTrace_eq (crux : SixThreeCrux)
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
    (atomIndex : Fin 6) :
    atomLeverageTrace (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
        (fun triple => (scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple) atomIndex
      = 1 + ((chartPointOfDesign crux.design).weight atomIndex
            + chartObjective (chartPointOfDesign crux.design))
        + atomLeverageDet (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
              (fun triple => (scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple) atomIndex
            / ((chartPointOfDesign crux.design).weight atomIndex
              + chartObjective (chartPointOfDesign crux.design))
        - coAtomLeverageDet (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
              (fun triple => (scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple) atomIndex
            / (1 - ((chartPointOfDesign crux.design).weight atomIndex
              + chartObjective (chartPointOfDesign crux.design))) := by
  classical
  set point := chartPointOfDesign crux.design with hpoint
  set family := chartArgmaxFamily point with hfamily
  set tightVec : Finset (Fin 6) → (Fin 3 → ℝ) :=
    fun triple => (scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple with htightVec
  set weightAt : ℝ := point.weight atomIndex + chartObjective point with hweightAt
  set assembly : Matrix (Fin 3) (Fin 3) ℝ := dyadAssembly family multiplier tightVec
    with hassemblyDef
  set lever : Matrix (Fin 3) (Fin 3) ℝ := assembly⁻¹ * atomDyadAssembly family multiplier tightVec
      atomIndex with hlever
  have hunit : IsUnit assembly.det := crux.isUnit_det_dyadAssembly hsix htight hassembly
    hannihilator hnonneg hmulSum hweightSum hcommute
  have hdetpos : 0 < assembly.det := crux.det_dyadAssembly_pos hsix htight hassembly hannihilator
    hnonneg hmulSum hweightSum hcommute
  -- the level weight sits strictly between zero and one
  have hfloor : ∀ index : Fin 6, 0 < point.weight index + chartObjective point :=
    crux.weight_add_value_pos_of_tightDir htight
  have hsumlt : ∑ index, (point.weight index + chartObjective point) < 1 := by
    rw [Finset.sum_add_distrib, hweightSum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    have := crux.hasNegativeChartValue
    linarith
  have hlt1 : weightAt < 1 := by
    have hle : point.weight atomIndex + chartObjective point
        ≤ ∑ index, (point.weight index + chartObjective point) :=
      Finset.single_le_sum (fun index _ => (hfloor index).le) (Finset.mem_univ atomIndex)
    rw [hweightAt]
    linarith
  have hwpos : 0 < weightAt := hfloor atomIndex
  -- the row law gives the root of the cubic
  have hdet0 : (weightAt • assembly
      - atomDyadAssembly family multiplier tightVec atomIndex).det = 0 :=
    crux.det_levelWeight_smul_assembly_sub_atom_eq_zero htight hassembly hcommute atomIndex
  have hfactor : weightAt • assembly - atomDyadAssembly family multiplier tightVec atomIndex
      = assembly * (weightAt • (1 : Matrix (Fin 3) (Fin 3) ℝ) - lever) := by
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, hlever, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hunit, Matrix.one_mul]
  have hroot : (weightAt • (1 : Matrix (Fin 3) (Fin 3) ℝ) - lever).det = 0 := by
    rw [hfactor, Matrix.det_mul] at hdet0
    exact (mul_eq_zero.mp hdet0).resolve_left hdetpos.ne'
  rw [det_smul_one_sub_eq_characteristicCubic] at hroot
  -- the cubic at one
  have hone : (1 : ℝ) ^ 3 - lever.trace * 1 ^ 2 + secondInvariantOfThree lever * 1 - lever.det
      = coAtomLeverageDet family multiplier tightVec atomIndex := by
    rw [← det_smul_one_sub_eq_characteristicCubic]
    exact det_one_sub_inv_mul_atomDyadAssembly hunit atomIndex
  have hdetlever : lever.det = atomLeverageDet family multiplier tightVec atomIndex :=
    det_inv_mul_atomDyadAssembly atomIndex
  have hkey := cubic_elimination (lam := weightAt) (theta := lever.trace)
    (sigma := secondInvariantOfThree lever) (delta := lever.det)
    (e := coAtomLeverageDet family multiplier tightVec atomIndex) hroot (by linarith [hone])
  rw [hdetlever] at hkey
  have hone_sub : (0 : ℝ) < 1 - weightAt := by linarith
  show lever.trace = _
  field_simp at hkey ⊢
  nlinarith [hkey]

/-- Blocks with a zero multiplier do not change the assembly. -/
theorem dyadAssembly_eq_of_subset {sub : Finset (Finset (Fin 6))} (hsub : sub ⊆ family)
    (hzero : ∀ triple ∈ family, triple ∉ sub → mult triple = 0) :
    dyadAssembly family mult vec = dyadAssembly sub mult vec := by
  refine (Finset.sum_subset hsub fun triple hmem hnot => ?_).symm
  rw [hzero triple hmem hnot, zero_smul]

/-- **A DEGREE AT MOST TWO KILLS THE DETERMINANT OF THE LEVERAGE MATRIX.** -/
theorem atomLeverageDet_eq_zero_of_card_le_two (hnonneg : ∀ triple ∈ family, 0 ≤ mult triple)
    {atomIndex : Fin 6}
    (hcard : ((family.filter fun triple => 0 < mult triple).filter
      fun triple => atomIndex ∈ triple).card ≤ 2) :
    atomLeverageDet family mult vec atomIndex = 0 := by
  classical
  have hsub : ((family.filter fun triple => 0 < mult triple).filter
      fun triple => atomIndex ∈ triple) ⊆ family.filter fun triple => atomIndex ∈ triple := by
    intro triple hmem
    rw [Finset.mem_filter] at hmem ⊢
    exact ⟨Finset.mem_of_mem_filter triple hmem.1, hmem.2⟩
  have hzero : ∀ triple ∈ family.filter fun triple => atomIndex ∈ triple,
      triple ∉ ((family.filter fun triple => 0 < mult triple).filter
        fun triple => atomIndex ∈ triple) → mult triple = 0 := by
    intro triple hmem hnot
    rw [Finset.mem_filter] at hmem
    refine le_antisymm ?_ (hnonneg triple hmem.1)
    by_contra hpos
    exact hnot (Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨hmem.1, not_le.mp hpos⟩, hmem.2⟩)
  rw [atomLeverageDet, atomDyadAssembly,
    dyadAssembly_eq_of_subset (family := family.filter fun triple => atomIndex ∈ triple)
      (mult := mult) (vec := vec) hsub hzero,
    det_dyadAssembly_eq_zero_of_card_le_two (mult := mult) (vec := vec) _ hcard, zero_div]

/-! ## 8. The level identity and the determinant floor -/

/-- **THE LEVEL IDENTITY.**  Against the leverage count `Σ_c Θ_c = 9`, the atom identity gives
the level of a count-six crux in closed form:

    Σ_c w_c = 3 - Σ_c δ_c / w_c + Σ_c δ'_c / (1 - w_c).

The two sums carry the whole level.  Without the determinants the right side is three. -/
theorem SixThreeCrux.sum_levelWeight_eq_of_card_eq_six (crux : SixThreeCrux)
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
    ∑ atomIndex : Fin 6, ((chartPointOfDesign crux.design).weight atomIndex
          + chartObjective (chartPointOfDesign crux.design))
      = 3 - ∑ atomIndex : Fin 6,
            atomLeverageDet (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
                (fun triple => (scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple) atomIndex
              / ((chartPointOfDesign crux.design).weight atomIndex
                + chartObjective (chartPointOfDesign crux.design))
        + ∑ atomIndex : Fin 6,
            coAtomLeverageDet (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
                (fun triple => (scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple) atomIndex
              / (1 - ((chartPointOfDesign crux.design).weight atomIndex
                + chartObjective (chartPointOfDesign crux.design))) := by
  classical
  set point := chartPointOfDesign crux.design with hpoint
  set family := chartArgmaxFamily point with hfamily
  set tightVec : Finset (Fin 6) → (Fin 3 → ℝ) :=
    fun triple => (scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple with htightVec
  have hunit : IsUnit (dyadAssembly family multiplier tightVec).det :=
    crux.isUnit_det_dyadAssembly hsix htight hassembly hannihilator hnonneg hmulSum hweightSum
      hcommute
  have hcard3 : ∀ triple ∈ family, triple.card = 3 :=
    fun triple hmem => ((mem_chartArgmaxFamily_iff point triple).mp hmem).1
  have hnine : ∑ atomIndex : Fin 6, atomLeverageTrace family multiplier tightVec atomIndex = 9 :=
    sum_atomLeverageTrace_eq_nine hunit hcard3
  have hatom : ∀ atomIndex : Fin 6,
      atomLeverageTrace family multiplier tightVec atomIndex
        = 1 + (point.weight atomIndex + chartObjective point)
          + atomLeverageDet family multiplier tightVec atomIndex
              / (point.weight atomIndex + chartObjective point)
          - coAtomLeverageDet family multiplier tightVec atomIndex
              / (1 - (point.weight atomIndex + chartObjective point)) := fun atomIndex =>
    crux.atomLeverageTrace_eq hsix htight hassembly hannihilator hnonneg hmulSum hweightSum
      hcommute atomIndex
  rw [Finset.sum_congr rfl fun atomIndex _ => hatom atomIndex] at hnine
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hnine
  push_cast at hnine
  linarith

/-- **THE DETERMINANT FLOOR.**  A count-six crux has `Σ_c w_c = 1 + 6 v < 1`, so the level
identity forces the determinants of the leverage matrices to be large:

    Σ_c δ_c / w_c - Σ_c δ'_c / (1 - w_c) > 2.

The trace layer alone cannot see this: it is a statement about the two invariants that the
landed leverage count throws away. -/
theorem SixThreeCrux.two_lt_sum_atomLeverageDet_of_card_eq_six (crux : SixThreeCrux)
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
    2 < (∑ atomIndex : Fin 6,
          atomLeverageDet (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
              (fun triple => (scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple) atomIndex
            / ((chartPointOfDesign crux.design).weight atomIndex
              + chartObjective (chartPointOfDesign crux.design)))
        - ∑ atomIndex : Fin 6,
          coAtomLeverageDet (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
              (fun triple => (scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple) atomIndex
            / (1 - ((chartPointOfDesign crux.design).weight atomIndex
              + chartObjective (chartPointOfDesign crux.design))) := by
  have hlevel := crux.sum_levelWeight_eq_of_card_eq_six hsix htight hassembly hannihilator
    hnonneg hmulSum hweightSum hcommute
  have hsumlt : ∑ index : Fin 6, ((chartPointOfDesign crux.design).weight index
      + chartObjective (chartPointOfDesign crux.design)) < 1 := by
    rw [Finset.sum_add_distrib, hweightSum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    have := crux.hasNegativeChartValue
    linarith
  linarith

/-! ## 9. The Cauchy-Binet form of the determinant -/

/-- **CAUCHY-BINET AT AN ATOM OF DEGREE THREE.**  At an atom that lies in exactly three blocks
with a positive multiplier, the determinant of its part of the assembly is the product of the
three multipliers times the squared bracket of the three tight vectors.  This is the geometric
quantity that the tight squares and the spill squares of the combinatorial layer cannot
express. -/
theorem det_atomDyadAssembly_of_card_eq_three (hnonneg : ∀ triple ∈ family, 0 ≤ mult triple)
    {atomIndex : Fin 6} {first second third : Finset (Fin 6)}
    (hne12 : first ≠ second) (hne13 : first ≠ third) (hne23 : second ≠ third)
    (heq : ((family.filter fun triple => 0 < mult triple).filter
        fun triple => atomIndex ∈ triple) = {first, second, third}) :
    (atomDyadAssembly family mult vec atomIndex).det
      = mult first * mult second * mult third
        * (Matrix.det (Matrix.of ![vec first, vec second, vec third])) ^ 2 := by
  classical
  have hsub : ((family.filter fun triple => 0 < mult triple).filter
      fun triple => atomIndex ∈ triple) ⊆ family.filter fun triple => atomIndex ∈ triple := by
    intro triple hmem
    rw [Finset.mem_filter] at hmem ⊢
    exact ⟨Finset.mem_of_mem_filter triple hmem.1, hmem.2⟩
  have hzero : ∀ triple ∈ family.filter fun triple => atomIndex ∈ triple,
      triple ∉ ((family.filter fun triple => 0 < mult triple).filter
        fun triple => atomIndex ∈ triple) → mult triple = 0 := by
    intro triple hmem hnot
    rw [Finset.mem_filter] at hmem
    refine le_antisymm ?_ (hnonneg triple hmem.1)
    by_contra hpos
    exact hnot (Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨hmem.1, not_le.mp hpos⟩, hmem.2⟩)
  rw [atomDyadAssembly,
    dyadAssembly_eq_of_subset (family := family.filter fun triple => atomIndex ∈ triple)
      (mult := mult) (vec := vec) hsub hzero, heq, dyadAssembly,
    Finset.sum_insert (by simp [hne12, hne13]), Finset.sum_insert (by simp [hne23]),
    Finset.sum_singleton, ← add_assoc, det_three_dyads]

/-- **THE DEGREE-THREE READING IN THE RATIO FORM.** -/
theorem atomLeverageDet_of_card_eq_three (hnonneg : ∀ triple ∈ family, 0 ≤ mult triple)
    {atomIndex : Fin 6} {first second third : Finset (Fin 6)}
    (hne12 : first ≠ second) (hne13 : first ≠ third) (hne23 : second ≠ third)
    (heq : ((family.filter fun triple => 0 < mult triple).filter
        fun triple => atomIndex ∈ triple) = {first, second, third}) :
    atomLeverageDet family mult vec atomIndex
      = mult first * mult second * mult third
          * (Matrix.det (Matrix.of ![vec first, vec second, vec third])) ^ 2
        / (dyadAssembly family mult vec).det := by
  rw [atomLeverageDet, det_atomDyadAssembly_of_card_eq_three hnonneg hne12 hne13 hne23 heq]

/-! ## 10. The atom bounds that the identity sharpens -/

/-- **THE DEGREE-TWO BOUND, SHARPENED.**  At an atom of a count-six crux that lies in at most
two blocks with a positive multiplier, the leverage trace is at most `1 + w_c`, and the defect
is exactly `δ'_c / (1 - w_c)`.  The landed degree law proves the bound through the two-block
eigenvalue relation.  Here it is one line of the atom identity. -/
theorem SixThreeCrux.atomLeverageTrace_le_of_card_le_two (crux : SixThreeCrux)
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
    {atomIndex : Fin 6}
    (hcard : (((chartArgmaxFamily (chartPointOfDesign crux.design)).filter
        fun triple => 0 < multiplier triple).filter
        fun triple => atomIndex ∈ triple).card ≤ 2) :
    atomLeverageTrace (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
        (fun triple => (scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple) atomIndex
      ≤ 1 + ((chartPointOfDesign crux.design).weight atomIndex
          + chartObjective (chartPointOfDesign crux.design)) := by
  classical
  set point := chartPointOfDesign crux.design with hpoint
  set family := chartArgmaxFamily point with hfamily
  set tightVec : Finset (Fin 6) → (Fin 3 → ℝ) :=
    fun triple => (scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple with htightVec
  have hidentity := crux.atomLeverageTrace_eq hsix htight hassembly hannihilator hnonneg hmulSum
    hweightSum hcommute atomIndex
  have hzero : atomLeverageDet family multiplier tightVec atomIndex = 0 :=
    atomLeverageDet_eq_zero_of_card_le_two hnonneg hcard
  have hdetpos : 0 < (dyadAssembly family multiplier tightVec).det :=
    crux.det_dyadAssembly_pos hsix htight hassembly hannihilator hnonneg hmulSum hweightSum
      hcommute
  have hco : 0 ≤ coAtomLeverageDet family multiplier tightVec atomIndex :=
    coAtomLeverageDet_nonneg hnonneg hdetpos atomIndex
  have hfloor : ∀ index : Fin 6, 0 < point.weight index + chartObjective point :=
    crux.weight_add_value_pos_of_tightDir htight
  have hsumlt : ∑ index, (point.weight index + chartObjective point) < 1 := by
    rw [Finset.sum_add_distrib, hweightSum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    have := crux.hasNegativeChartValue
    linarith
  have hlt1 : point.weight atomIndex + chartObjective point < 1 := by
    have hle : point.weight atomIndex + chartObjective point
        ≤ ∑ index, (point.weight index + chartObjective point) :=
      Finset.single_le_sum (fun index _ => (hfloor index).le) (Finset.mem_univ atomIndex)
    linarith
  rw [hidentity, hzero, zero_div]
  have : 0 ≤ coAtomLeverageDet family multiplier tightVec atomIndex
      / (1 - (point.weight atomIndex + chartObjective point)) := by
    apply div_nonneg hco
    linarith
  linarith

/-! ## 11. The second compound: the adjugate of a dyad assembly -/

/-- The polarization of the adjugate: `adjugate (M + N) = adjugate M + adjugatePolar M N
+ adjugate N`. -/
noncomputable def adjugatePolar (M N : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  M * N + N * M - M.trace • N - N.trace • M
    + (M.trace * N.trace - (M * N).trace) • (1 : Matrix (Fin 3) (Fin 3) ℝ)

/-- The adjugate of a sum, in polarized form. -/
theorem adjugate_add_eq (M N : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix.adjugate (M + N) = Matrix.adjugate M + adjugatePolar M N + Matrix.adjugate N := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.adjugate_fin_three, adjugatePolar, Matrix.trace_fin_three, Matrix.mul_apply,
      Fin.sum_univ_three, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply] <;> ring

/-- The polarization is additive in its second argument. -/
theorem adjugatePolar_add_right (M N P : Matrix (Fin 3) (Fin 3) ℝ) :
    adjugatePolar M (N + P) = adjugatePolar M N + adjugatePolar M P := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [adjugatePolar, Matrix.trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq]
    ring
  · simp [adjugatePolar, Matrix.trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hij]
    ring

/-- The polarization is homogeneous in its second argument. -/
theorem adjugatePolar_smul_right (scalar : ℝ) (M N : Matrix (Fin 3) (Fin 3) ℝ) :
    adjugatePolar M (scalar • N) = scalar • adjugatePolar M N := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [adjugatePolar, Matrix.trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq]
    ring
  · simp [adjugatePolar, Matrix.trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hij]
    ring

/-- The polarization vanishes at a zero second argument. -/
theorem adjugatePolar_zero_right (M : Matrix (Fin 3) (Fin 3) ℝ) :
    adjugatePolar M 0 = 0 := by
  ext i j
  simp [adjugatePolar, Matrix.trace_fin_three]

/-- The polarization is additive over a finite sum in its second argument. -/
theorem adjugatePolar_sum_right {index : Type*} (M : Matrix (Fin 3) (Fin 3) ℝ)
    (s : Finset index) (f : index → Matrix (Fin 3) (Fin 3) ℝ) :
    adjugatePolar M (∑ i ∈ s, f i) = ∑ i ∈ s, adjugatePolar M (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [adjugatePolar_zero_right]
  | insert a s hnot ih => rw [Finset.sum_insert hnot, adjugatePolar_add_right, ih,
      Finset.sum_insert hnot]

/-- The adjugate of a single dyad is zero: a rank-one matrix in three space has no nonzero
two-by-two minor. -/
theorem adjugate_vecMulVec_self (vector : Fin 3 → ℝ) :
    Matrix.adjugate (vecMulVec vector vector) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.adjugate_fin_three, Matrix.vecMulVec_apply] <;> ring

/-- **THE PAIR TERM OF THE SECOND COMPOUND.**  The polarization at two dyads is the squared
bracket of the two vectors with the probe. -/
theorem dotProduct_adjugatePolar_vecMulVec (left right probe : Fin 3 → ℝ) :
    probe ⬝ᵥ (adjugatePolar (vecMulVec left left) (vecMulVec right right) *ᵥ probe)
      = (Matrix.det (Matrix.of ![left, right, probe])) ^ 2 := by
  simp [adjugatePolar, Matrix.det_fin_three, Matrix.trace_fin_three, Matrix.mul_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply, Matrix.vecMulVec_apply, Matrix.of_apply]
  ring


/-- A symmetric function with a zero diagonal has a two-term insertion law for its double
sum. -/
theorem sum_insert_sum_insert_of_symm {index : Type*} [DecidableEq index]
    (s : Finset index) (a : index) (ha : a ∉ s) (g : index → index → ℝ) (hdiag : g a a = 0)
    (hsym : ∀ left : index, g left a = g a left) :
    ∑ left ∈ insert a s, ∑ right ∈ insert a s, g left right
      = 2 * (∑ right ∈ s, g a right) + ∑ left ∈ s, ∑ right ∈ s, g left right := by
  rw [Finset.sum_insert ha, Finset.sum_insert ha,
    Finset.sum_congr rfl fun left _ => Finset.sum_insert ha, Finset.sum_add_distrib,
    Finset.sum_congr rfl fun left _ => hsym left, hdiag]
  ring

/-- **THE SECOND COMPOUND OF A DYAD ASSEMBLY.**  The quadratic form of the adjugate is the sum
over ordered pairs of blocks of the product of the two multipliers times the squared bracket. -/
theorem two_mul_dotProduct_adjugate_dyadAssembly (sub : Finset (Finset (Fin 6)))
    (probe : Fin 3 → ℝ) :
    2 * (probe ⬝ᵥ (Matrix.adjugate (dyadAssembly sub mult vec) *ᵥ probe))
      = ∑ left ∈ sub, ∑ right ∈ sub, mult left * mult right
          * (Matrix.det (Matrix.of ![vec left, vec right, probe])) ^ 2 := by
  classical
  induction sub using Finset.induction_on with
  | empty => simp [dyadAssembly, Matrix.adjugate_zero]
  | insert block sub hnot ih =>
    have hsplit : dyadAssembly (insert block sub) mult vec
        = mult block • vecMulVec (vec block) (vec block) + dyadAssembly sub mult vec := by
      rw [dyadAssembly, Finset.sum_insert hnot, dyadAssembly]
    have hadj : Matrix.adjugate (dyadAssembly (insert block sub) mult vec)
        = adjugatePolar (mult block • vecMulVec (vec block) (vec block))
            (dyadAssembly sub mult vec)
          + Matrix.adjugate (dyadAssembly sub mult vec) := by
      rw [hsplit, adjugate_add_eq, Matrix.adjugate_smul, adjugate_vecMulVec_self, smul_zero,
        zero_add]
    have hpolar : adjugatePolar (mult block • vecMulVec (vec block) (vec block))
        (dyadAssembly sub mult vec)
        = ∑ right ∈ sub, (mult block * mult right)
            • adjugatePolar (vecMulVec (vec block) (vec block))
                (vecMulVec (vec right) (vec right)) := by
      have hsmulLeft : ∀ N : Matrix (Fin 3) (Fin 3) ℝ,
          adjugatePolar (mult block • vecMulVec (vec block) (vec block)) N
            = mult block • adjugatePolar (vecMulVec (vec block) (vec block)) N := by
        intro N
        ext i j
        by_cases hij : i = j
        · subst hij
          simp [adjugatePolar, Matrix.trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three,
            Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
            Matrix.vecMulVec_apply]
          ring
        · simp [adjugatePolar, Matrix.trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three,
            Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hij,
            Matrix.vecMulVec_apply]
          ring
      rw [hsmulLeft, dyadAssembly, adjugatePolar_sum_right, Finset.smul_sum]
      exact Finset.sum_congr rfl fun right _ => by
        rw [adjugatePolar_smul_right, smul_smul]
    have hquad : probe ⬝ᵥ (Matrix.adjugate (dyadAssembly (insert block sub) mult vec) *ᵥ probe)
        = (∑ right ∈ sub, mult block * mult right
            * (Matrix.det (Matrix.of ![vec block, vec right, probe])) ^ 2)
          + probe ⬝ᵥ (Matrix.adjugate (dyadAssembly sub mult vec) *ᵥ probe) := by
      rw [hadj, Matrix.add_mulVec, dotProduct_add, hpolar, Matrix.sum_mulVec, dotProduct_sum]
      congr 1
      exact Finset.sum_congr rfl fun right _ => by
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
          dotProduct_adjugatePolar_vecMulVec]
    have hsym : ∀ left right : Finset (Fin 6),
        (Matrix.det (Matrix.of ![vec left, vec right, probe])) ^ 2
          = (Matrix.det (Matrix.of ![vec right, vec left, probe])) ^ 2 := by
      intro left right
      simp [Matrix.det_fin_three, Matrix.of_apply]
      ring
    have hdiag : mult block * mult block
        * (Matrix.det (Matrix.of ![vec block, vec block, probe])) ^ 2 = 0 := by
      have hrow : (Matrix.det (Matrix.of ![vec block, vec block, probe])) = 0 :=
        Matrix.det_zero_of_row_eq (i := 0) (j := 1) (by decide) rfl
      rw [hrow]
      ring
    have hswap : ∀ left : Finset (Fin 6),
        mult left * mult block * (Matrix.det (Matrix.of ![vec left, vec block, probe])) ^ 2
          = mult block * mult left
            * (Matrix.det (Matrix.of ![vec block, vec left, probe])) ^ 2 := by
      intro left
      rw [hsym left block]
      ring
    rw [hquad, mul_add, ih,
      sum_insert_sum_insert_of_symm sub block hnot
        (fun left right => mult left * mult right
          * (Matrix.det (Matrix.of ![vec left, vec right, probe])) ^ 2) hdiag hswap]

/-- **THE SECOND COMPOUND IS MONOTONE.**  A larger family of blocks with nonnegative multipliers
gives a larger quadratic form of the adjugate. -/
theorem dotProduct_adjugate_dyadAssembly_mono {sub : Finset (Finset (Fin 6))}
    (hsub : sub ⊆ family) (hnonneg : ∀ triple ∈ family, 0 ≤ mult triple) (probe : Fin 3 → ℝ) :
    probe ⬝ᵥ (Matrix.adjugate (dyadAssembly sub mult vec) *ᵥ probe)
      ≤ probe ⬝ᵥ (Matrix.adjugate (dyadAssembly family mult vec) *ᵥ probe) := by
  classical
  have hterm : ∀ left right : Finset (Fin 6), left ∈ family → right ∈ family →
      0 ≤ mult left * mult right
        * (Matrix.det (Matrix.of ![vec left, vec right, probe])) ^ 2 := fun left right hl hr =>
    mul_nonneg (mul_nonneg (hnonneg left hl) (hnonneg right hr)) (sq_nonneg _)
  have hinner : ∀ left ∈ sub, ∑ right ∈ sub, mult left * mult right
        * (Matrix.det (Matrix.of ![vec left, vec right, probe])) ^ 2
      ≤ ∑ right ∈ family, mult left * mult right
        * (Matrix.det (Matrix.of ![vec left, vec right, probe])) ^ 2 := by
    intro left hl
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun right hr _ =>
      hterm left right (hsub hl) hr
  have houter : ∑ left ∈ sub, ∑ right ∈ family, mult left * mult right
        * (Matrix.det (Matrix.of ![vec left, vec right, probe])) ^ 2
      ≤ ∑ left ∈ family, ∑ right ∈ family, mult left * mult right
        * (Matrix.det (Matrix.of ![vec left, vec right, probe])) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun left hl _ =>
      Finset.sum_nonneg fun right hr => hterm left right hl hr
  have hchain : ∑ left ∈ sub, ∑ right ∈ sub, mult left * mult right
        * (Matrix.det (Matrix.of ![vec left, vec right, probe])) ^ 2
      ≤ ∑ left ∈ family, ∑ right ∈ family, mult left * mult right
        * (Matrix.det (Matrix.of ![vec left, vec right, probe])) ^ 2 :=
    le_trans (Finset.sum_le_sum hinner) houter
  rw [← two_mul_dotProduct_adjugate_dyadAssembly (mult := mult) (vec := vec) sub probe,
    ← two_mul_dotProduct_adjugate_dyadAssembly (mult := mult) (vec := vec) family probe] at hchain
  linarith

/-! ## 12. The determinant window -/

/-- **THE DETERMINANT CEILING.**  At a count-six crux the determinant of the leverage matrix of
an atom is at most its level weight, `δ_c ≤ w_c`.

The proof uses no eigenvalue.  With `f` the frame row of the atom and `z = Ra f`, the identity
`adjugate Ra_c · Ra_c = det Ra_c` at `f` and the row law give
`w_c · zᵀ adjugate(Ra_c) z = det Ra_c · (z · f)`, the same identity at `Ra` gives
`zᵀ adjugate(Ra) z = det Ra · (z · f)`, and the second compound is monotone in the family of
blocks because its pair expansion has nonnegative terms. -/
theorem SixThreeCrux.det_atomDyadAssembly_le (crux : SixThreeCrux)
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
    (hcommute : (chartPointOfDesign crux.design).chart
        * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir
      = chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir * (chartPointOfDesign crux.design).chart)
    (atomIndex : Fin 6) :
    (atomDyadAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
        (fun triple => (scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple) atomIndex).det
      ≤ ((chartPointOfDesign crux.design).weight atomIndex
          + chartObjective (chartPointOfDesign crux.design))
        * (dyadAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
            (fun triple => (scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple)).det := by
  classical
  set point := chartPointOfDesign crux.design with hpoint
  set family := chartArgmaxFamily point with hfamily
  set frame := scaledAtomRows crux.design with hframe
  set tightVec : Finset (Fin 6) → (Fin 3 → ℝ) := fun triple => frameᵀ *ᵥ tightDir triple
    with htightVec
  set weightAt : ℝ := point.weight atomIndex + chartObjective point with hweightAt
  set assembly : Matrix (Fin 3) (Fin 3) ℝ := dyadAssembly family multiplier tightVec
    with hassemblyDef
  set atomPart : Matrix (Fin 3) (Fin 3) ℝ := atomDyadAssembly family multiplier tightVec atomIndex
    with hatomPart
  set probe : Fin 3 → ℝ := assembly *ᵥ frame atomIndex with hprobe
  have hrow : atomPart *ᵥ frame atomIndex = weightAt • probe :=
    crux.atomDyadAssembly_mulVec_frame htight hcommute atomIndex
  have hdiag : frame atomIndex ⬝ᵥ probe = weightAt * (6 : ℝ)⁻¹ :=
    crux.frame_dotProduct_dyadAssembly_mulVec htight hassembly hcommute atomIndex
  have hzf : probe ⬝ᵥ frame atomIndex = weightAt * (6 : ℝ)⁻¹ := by
    rw [dotProduct_comm]; exact hdiag
  have hwpos : 0 < weightAt := crux.weight_add_value_pos_of_tightDir htight atomIndex
  have hscale : (0 : ℝ) < weightAt * (6 : ℝ)⁻¹ := by positivity
  -- the adjugate identity at the atom part
  have hadjAtom : Matrix.adjugate atomPart *ᵥ (atomPart *ᵥ frame atomIndex)
      = atomPart.det • frame atomIndex := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hA : weightAt * (probe ⬝ᵥ (Matrix.adjugate atomPart *ᵥ probe))
      = atomPart.det * (probe ⬝ᵥ frame atomIndex) := by
    have hdot := congrArg (fun u => probe ⬝ᵥ u) hadjAtom
    simp only [hrow, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul] at hdot
    exact hdot
  -- the adjugate identity at the whole assembly
  have hadjAll : Matrix.adjugate assembly *ᵥ probe = assembly.det • frame atomIndex := by
    rw [hprobe, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hB : probe ⬝ᵥ (Matrix.adjugate assembly *ᵥ probe)
      = assembly.det * (probe ⬝ᵥ frame atomIndex) := by
    rw [hadjAll, dotProduct_smul, smul_eq_mul]
  -- the second compound is monotone
  have hmono : probe ⬝ᵥ (Matrix.adjugate atomPart *ᵥ probe)
      ≤ probe ⬝ᵥ (Matrix.adjugate assembly *ᵥ probe) :=
    dotProduct_adjugate_dyadAssembly_mono (Finset.filter_subset _ _) hnonneg probe
  rw [hzf] at hA hB
  have hchain : atomPart.det * (weightAt * (6 : ℝ)⁻¹)
      ≤ weightAt * (assembly.det * (weightAt * (6 : ℝ)⁻¹)) := by
    rw [← hA, ← hB]
    exact mul_le_mul_of_nonneg_left hmono hwpos.le
  have hfinal : atomPart.det * (weightAt * (6 : ℝ)⁻¹)
      ≤ (weightAt * assembly.det) * (weightAt * (6 : ℝ)⁻¹) := by
    rw [mul_assoc]
    exact hchain
  exact le_of_mul_le_mul_right hfinal hscale

/-- **THE COMPLEMENTARY DETERMINANT CEILING.**  At a count-six crux the determinant of the
complementary leverage matrix of an atom is at most `1 - w_c` times the determinant of the
assembly. -/
theorem SixThreeCrux.det_coAtomDyadAssembly_le (crux : SixThreeCrux)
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
    (coAtomDyadAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
        (fun triple => (scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple) atomIndex).det
      ≤ (1 - ((chartPointOfDesign crux.design).weight atomIndex
          + chartObjective (chartPointOfDesign crux.design)))
        * (dyadAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
            (fun triple => (scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple)).det := by
  classical
  set point := chartPointOfDesign crux.design with hpoint
  set family := chartArgmaxFamily point with hfamily
  set frame := scaledAtomRows crux.design with hframe
  set tightVec : Finset (Fin 6) → (Fin 3 → ℝ) := fun triple => frameᵀ *ᵥ tightDir triple
    with htightVec
  set weightAt : ℝ := point.weight atomIndex + chartObjective point with hweightAt
  set assembly : Matrix (Fin 3) (Fin 3) ℝ := dyadAssembly family multiplier tightVec
    with hassemblyDef
  set coPart : Matrix (Fin 3) (Fin 3) ℝ :=
    coAtomDyadAssembly family multiplier tightVec atomIndex with hcoPart
  set probe : Fin 3 → ℝ := assembly *ᵥ frame atomIndex with hprobe
  have hrowAtom : atomDyadAssembly family multiplier tightVec atomIndex *ᵥ frame atomIndex
      = weightAt • probe :=
    crux.atomDyadAssembly_mulVec_frame htight hcommute atomIndex
  have hrow : coPart *ᵥ frame atomIndex = (1 - weightAt) • probe := by
    have hsplit : coPart = assembly - atomDyadAssembly family multiplier tightVec atomIndex :=
      (dyadAssembly_sub_atomDyadAssembly (family := family) (mult := multiplier)
        (vec := tightVec) atomIndex).symm
    rw [hsplit, Matrix.sub_mulVec, hrowAtom, ← hprobe, sub_smul, one_smul]
  have hdiag : frame atomIndex ⬝ᵥ probe = weightAt * (6 : ℝ)⁻¹ :=
    crux.frame_dotProduct_dyadAssembly_mulVec htight hassembly hcommute atomIndex
  have hzf : probe ⬝ᵥ frame atomIndex = weightAt * (6 : ℝ)⁻¹ := by
    rw [dotProduct_comm]; exact hdiag
  have hwpos : 0 < weightAt := crux.weight_add_value_pos_of_tightDir htight atomIndex
  have hscale : (0 : ℝ) < weightAt * (6 : ℝ)⁻¹ := by positivity
  have hfloor : ∀ index : Fin 6, 0 < point.weight index + chartObjective point :=
    crux.weight_add_value_pos_of_tightDir htight
  have hsumlt : ∑ index, (point.weight index + chartObjective point) < 1 := by
    rw [Finset.sum_add_distrib, hweightSum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    have := crux.hasNegativeChartValue
    linarith
  have hlt1 : 0 < 1 - weightAt := by
    have hle : point.weight atomIndex + chartObjective point
        ≤ ∑ index, (point.weight index + chartObjective point) :=
      Finset.single_le_sum (fun index _ => (hfloor index).le) (Finset.mem_univ atomIndex)
    rw [hweightAt]
    linarith
  have hadjCo : Matrix.adjugate coPart *ᵥ (coPart *ᵥ frame atomIndex)
      = coPart.det • frame atomIndex := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hA : (1 - weightAt) * (probe ⬝ᵥ (Matrix.adjugate coPart *ᵥ probe))
      = coPart.det * (probe ⬝ᵥ frame atomIndex) := by
    have hdot := congrArg (fun u => probe ⬝ᵥ u) hadjCo
    simp only [hrow, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul] at hdot
    exact hdot
  have hadjAll : Matrix.adjugate assembly *ᵥ probe = assembly.det • frame atomIndex := by
    rw [hprobe, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hB : probe ⬝ᵥ (Matrix.adjugate assembly *ᵥ probe)
      = assembly.det * (probe ⬝ᵥ frame atomIndex) := by
    rw [hadjAll, dotProduct_smul, smul_eq_mul]
  have hmono : probe ⬝ᵥ (Matrix.adjugate coPart *ᵥ probe)
      ≤ probe ⬝ᵥ (Matrix.adjugate assembly *ᵥ probe) :=
    dotProduct_adjugate_dyadAssembly_mono (Finset.filter_subset _ _) hnonneg probe
  rw [hzf] at hA hB
  have hchain : coPart.det * (weightAt * (6 : ℝ)⁻¹)
      ≤ (1 - weightAt) * (assembly.det * (weightAt * (6 : ℝ)⁻¹)) := by
    rw [← hA, ← hB]
    exact mul_le_mul_of_nonneg_left hmono hlt1.le
  have hfinal : coPart.det * (weightAt * (6 : ℝ)⁻¹)
      ≤ ((1 - weightAt) * assembly.det) * (weightAt * (6 : ℝ)⁻¹) := by
    rw [mul_assoc]
    exact hchain
  exact le_of_mul_le_mul_right hfinal hscale

/-! ## 13. The window in ratio form, and the sharpened atom bound -/

/-- **THE WINDOW.**  At a count-six crux, `0 ≤ δ_c ≤ w_c`. -/
theorem SixThreeCrux.atomLeverageDet_le_levelWeight (crux : SixThreeCrux)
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
          tightDir * (chartPointOfDesign crux.design).chart) (atomIndex : Fin 6) :
    atomLeverageDet (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
        (fun triple => (scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple) atomIndex
      ≤ (chartPointOfDesign crux.design).weight atomIndex
        + chartObjective (chartPointOfDesign crux.design) := by
  have hdetpos := crux.det_dyadAssembly_pos hsix htight hassembly hannihilator hnonneg hmulSum
    hweightSum hcommute (tightDir := tightDir) (multiplier := multiplier)
  rw [atomLeverageDet, div_le_iff₀ hdetpos]
  exact crux.det_atomDyadAssembly_le htight hassembly hnonneg hcommute atomIndex

/-- **THE COMPLEMENTARY WINDOW.**  At a count-six crux, `0 ≤ δ'_c ≤ 1 - w_c`. -/
theorem SixThreeCrux.coAtomLeverageDet_le (crux : SixThreeCrux)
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
          tightDir * (chartPointOfDesign crux.design).chart) (atomIndex : Fin 6) :
    coAtomLeverageDet (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
        (fun triple => (scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple) atomIndex
      ≤ 1 - ((chartPointOfDesign crux.design).weight atomIndex
        + chartObjective (chartPointOfDesign crux.design)) := by
  have hdetpos := crux.det_dyadAssembly_pos hsix htight hassembly hannihilator hnonneg hmulSum
    hweightSum hcommute (tightDir := tightDir) (multiplier := multiplier)
  rw [coAtomLeverageDet, div_le_iff₀ hdetpos]
  exact crux.det_coAtomDyadAssembly_le htight hassembly hnonneg hweightSum hcommute atomIndex

/-- **THE LANDED ATOM BOUND, FROM THE IDENTITY.**  `Θ_c ≤ 2 + w_c` follows from the atom
identity together with the two halves of the window, and the defect is exact:
`2 + w_c - Θ_c = 1 - δ_c / w_c + δ'_c / (1 - w_c)`.  The landed degree law proves the same
bound by Cauchy-Schwarz on the blocks away from the atom. -/
theorem SixThreeCrux.atomLeverageTrace_le_two_add (crux : SixThreeCrux)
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
          tightDir * (chartPointOfDesign crux.design).chart) (atomIndex : Fin 6) :
    atomLeverageTrace (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
        (fun triple => (scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple) atomIndex
      ≤ 2 + ((chartPointOfDesign crux.design).weight atomIndex
        + chartObjective (chartPointOfDesign crux.design)) := by
  classical
  set point := chartPointOfDesign crux.design with hpoint
  set family := chartArgmaxFamily point with hfamily
  set tightVec : Finset (Fin 6) → (Fin 3 → ℝ) :=
    fun triple => (scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple with htightVec
  have hidentity := crux.atomLeverageTrace_eq hsix htight hassembly hannihilator hnonneg hmulSum
    hweightSum hcommute atomIndex
  have hdetpos := crux.det_dyadAssembly_pos hsix htight hassembly hannihilator hnonneg hmulSum
    hweightSum hcommute (tightDir := tightDir) (multiplier := multiplier)
  have hceil := crux.atomLeverageDet_le_levelWeight hsix htight hassembly hannihilator hnonneg
    hmulSum hweightSum hcommute atomIndex
  have hco : 0 ≤ coAtomLeverageDet family multiplier tightVec atomIndex :=
    coAtomLeverageDet_nonneg hnonneg hdetpos atomIndex
  have hwpos : 0 < point.weight atomIndex + chartObjective point :=
    crux.weight_add_value_pos_of_tightDir htight atomIndex
  have hfloor : ∀ index : Fin 6, 0 < point.weight index + chartObjective point :=
    crux.weight_add_value_pos_of_tightDir htight
  have hsumlt : ∑ index, (point.weight index + chartObjective point) < 1 := by
    rw [Finset.sum_add_distrib, hweightSum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    have := crux.hasNegativeChartValue
    linarith
  have hlt1 : point.weight atomIndex + chartObjective point < 1 := by
    have hle : point.weight atomIndex + chartObjective point
        ≤ ∑ index, (point.weight index + chartObjective point) :=
      Finset.single_le_sum (fun index _ => (hfloor index).le) (Finset.mem_univ atomIndex)
    linarith
  have hratio : atomLeverageDet family multiplier tightVec atomIndex
      / (point.weight atomIndex + chartObjective point) ≤ 1 :=
    (div_le_one hwpos).mpr hceil
  have hcoratio : 0 ≤ coAtomLeverageDet family multiplier tightVec atomIndex
      / (1 - (point.weight atomIndex + chartObjective point)) := by
    apply div_nonneg hco
    linarith
  rw [hidentity]
  linarith

/-! ## 14. The determinant floor in its sharpest form -/

/-- **THE DETERMINANT FLOOR.**  At a count-six crux the six normalized determinants of the
leverage matrices sum to more than two, while each of them is at most one:

    2 < Σ_c δ_c / w_c ≤ 6.

At an atom of positive degree at most two the term is zero
(`atomLeverageDet_eq_zero_of_card_le_two`), so at least three atoms lie in three or more blocks
of positive multiplier, and those atoms carry the whole level. -/
theorem SixThreeCrux.two_lt_sum_atomLeverageDet_ratio (crux : SixThreeCrux)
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
    2 < ∑ atomIndex : Fin 6,
      atomLeverageDet (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          (fun triple => (scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple) atomIndex
        / ((chartPointOfDesign crux.design).weight atomIndex
          + chartObjective (chartPointOfDesign crux.design)) := by
  classical
  set point := chartPointOfDesign crux.design with hpoint
  set family := chartArgmaxFamily point with hfamily
  set tightVec : Finset (Fin 6) → (Fin 3 → ℝ) :=
    fun triple => (scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple with htightVec
  have hfloor := crux.two_lt_sum_atomLeverageDet_of_card_eq_six hsix htight hassembly
    hannihilator hnonneg hmulSum hweightSum hcommute
  have hdetpos := crux.det_dyadAssembly_pos hsix htight hassembly hannihilator hnonneg hmulSum
    hweightSum hcommute (tightDir := tightDir) (multiplier := multiplier)
  have hpos : ∀ index : Fin 6, 0 < point.weight index + chartObjective point :=
    crux.weight_add_value_pos_of_tightDir htight
  have hsumlt : ∑ index, (point.weight index + chartObjective point) < 1 := by
    rw [Finset.sum_add_distrib, hweightSum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    have := crux.hasNegativeChartValue
    linarith
  have hconn : ∀ index : Fin 6, 0 ≤ coAtomLeverageDet family multiplier tightVec index
      / (1 - (point.weight index + chartObjective point)) := by
    intro index
    have hle : point.weight index + chartObjective point
        ≤ ∑ other, (point.weight other + chartObjective point) :=
      Finset.single_le_sum (fun other _ => (hpos other).le) (Finset.mem_univ index)
    apply div_nonneg (coAtomLeverageDet_nonneg hnonneg hdetpos index)
    linarith
  have hcosum : 0 ≤ ∑ index : Fin 6, coAtomLeverageDet family multiplier tightVec index
      / (1 - (point.weight index + chartObjective point)) :=
    Finset.sum_nonneg fun index _ => hconn index
  linarith

/-- **THE RATIO CEILING.**  Every term of the determinant floor is at most one. -/
theorem SixThreeCrux.sum_atomLeverageDet_ratio_le_six (crux : SixThreeCrux)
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
    (∑ atomIndex : Fin 6,
      atomLeverageDet (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          (fun triple => (scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple) atomIndex
        / ((chartPointOfDesign crux.design).weight atomIndex
          + chartObjective (chartPointOfDesign crux.design))) ≤ 6 := by
  classical
  have hterm : ∀ atomIndex : Fin 6,
      atomLeverageDet (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          (fun triple => (scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple) atomIndex
        / ((chartPointOfDesign crux.design).weight atomIndex
          + chartObjective (chartPointOfDesign crux.design)) ≤ 1 := by
    intro atomIndex
    exact (div_le_one (crux.weight_add_value_pos_of_tightDir htight atomIndex)).mpr
      (crux.atomLeverageDet_le_levelWeight hsix htight hassembly hannihilator hnonneg hmulSum
        hweightSum hcommute atomIndex)
  calc (∑ atomIndex : Fin 6,
        atomLeverageDet (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
            (fun triple => (scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple) atomIndex
          / ((chartPointOfDesign crux.design).weight atomIndex
            + chartObjective (chartPointOfDesign crux.design)))
      ≤ ∑ _atomIndex : Fin 6, (1 : ℝ) := Finset.sum_le_sum fun atomIndex _ => hterm atomIndex
    _ = 6 := by simp

/-- **THE FLOOR SITS ON THE HIGH-DEGREE ATOMS.**  At an atom of positive degree at most two the
normalized determinant is zero, so the whole floor of the previous theorem is carried by the
atoms that lie in three or more blocks of positive multiplier.  Since each term is at most one,
at least three atoms have positive degree three or more.  The landed degree law
`Gtz.SixThreeCrux.two_mul_card_degree_one_add_card_degree_two_le_three` gives that count by a
different route.  What is new here is the quantity: those atoms carry more than two. -/
theorem SixThreeCrux.two_lt_sum_atomLeverageDet_ratio_high_degree (crux : SixThreeCrux)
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
    2 < ∑ atomIndex ∈ Finset.univ.filter (fun index : Fin 6 =>
          3 ≤ positiveDegree (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
            index),
      atomLeverageDet (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          (fun triple => (scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple) atomIndex
        / ((chartPointOfDesign crux.design).weight atomIndex
          + chartObjective (chartPointOfDesign crux.design)) := by
  classical
  set point := chartPointOfDesign crux.design with hpoint
  set family := chartArgmaxFamily point with hfamily
  set tightVec : Finset (Fin 6) → (Fin 3 → ℝ) :=
    fun triple => (scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple with htightVec
  set ratio : Fin 6 → ℝ := fun index =>
    atomLeverageDet family multiplier tightVec index
      / (point.weight index + chartObjective point) with hratio
  have hlow : ∀ index ∈ Finset.univ.filter (fun index : Fin 6 =>
      ¬ 3 ≤ positiveDegree family multiplier index), ratio index = 0 := by
    intro index hmem
    rw [Finset.mem_filter] at hmem
    have hcard : ((family.filter fun triple => 0 < multiplier triple).filter
        fun triple => index ∈ triple).card ≤ 2 := by
      have := hmem.2
      unfold positiveDegree at this
      omega
    rw [hratio]
    simp only
    rw [atomLeverageDet_eq_zero_of_card_le_two hnonneg hcard, zero_div]
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun index : Fin 6 => 3 ≤ positiveDegree family multiplier index) ratio
  rw [Finset.sum_congr rfl hlow, Finset.sum_const_zero, add_zero] at hsplit
  have hall := crux.two_lt_sum_atomLeverageDet_ratio hsix htight hassembly hannihilator hnonneg
    hmulSum hweightSum hcommute
  rw [← hsplit] at hall
  exact hall

end Gtz
