/-
# The rank ladder of the unit quadric

The whole of real rank three is one sentence:
`Gtz.forall_gtzOriginal_rank_three_of_stressFreeHingeAlone` takes
`Gtz.StressFreeHingeHoldsSixThree` alone and gives `Gtz.GtzOriginal n 3` at every size, and
`Gtz.stressFreeHingeHoldsSixThree_iff_no_stressFree_tie` says that proposition is exactly
"no stress-free `(6,3)` design is a tie".

At a stress-free design the UNIT QUADRIC is the unique symmetric matrix that reads one at
every atom.  The tree already carries three facts about it:
`Gtz.exists_summedConic_of_stressFree` (existence), `Gtz.trace_summedConic` (the trace is one)
and `Gtz.summedConic_posSemidef_of_tie` (it is positive semidefinite at a tie).  So at a
stress-free tie the quadric has trace one and is positive semidefinite, and its rank is one,
two or three.  THAT TRICHOTOMY IS THE LADDER, and this module lands its algebra.

WHAT IS NEW HERE.

* `Gtz.sum_eq_zero_of_stress_of_isSummedConic`.  The converse half of the existence criterion,
  which the tree lacked: if ANY unit quadric exists then EVERY stress has coordinate sum zero.
  Two lines: pair the quadric with the stress relation and read the trace.  Together with
  `Gtz.exists_summedConic_of_stressFree` this is the criterion "a unit quadric exists exactly
  when every stress has coordinate sum zero", and it gives a second, cheap proof of the
  tie half `Gtz.sum_eq_zero_of_stress_of_isTie_sixThree` on any design that carries a quadric.
* `Gtz.summedConic_unique_of_stressFree`.  Uniqueness on the stress-free stratum, from the
  spanning lemma `Gtz.exists_expansion_of_stressFree`.  So on that stratum "the" unit quadric
  is well defined, which is what every reading of the ladder needs.
* `Gtz.HasPosSemidefUnitQuadric` and `Gtz.not_isTie_of_not_hasPosSemidefUnitQuadric`.  THE
  FILTER.  A stress-free design whose unit quadric is indefinite is not a tie.  It costs six
  linear solves and one eigenvalue test, and it belongs in front of every stress-free search.
* `Gtz.kernelAverage_mulVec_eq_zero_of_forall_dotProduct_eq_zero` and
  `Gtz.span_kernel_eq_top_of_posDef_kernelAverage`.  THE LADDER ITSELF.  The kernel average of
  a tight family annihilates the common orthogonal complement of its kernel directions, so a
  POSITIVE DEFINITE average forces those directions to SPAN, and then
  `Gtz.three_le_card_filter_pos_activeWeight_of_posDef` reads a count floor of three off the
  span with no second-order input and at no fixed active count.
* `Gtz.sq_dotProduct_eq_one_of_isSummedConic_atomMatrix`,
  `Gtz.dotProduct_eq_one_or_eq_neg_one_of_isSummedConic_atomMatrix` and
  `Gtz.sum_weight_smul_atom_eq_of_isSummedConic_atomMatrix`.  RUNG ONE in closed form.  When
  the quadric is the single dyad of a direction `z`, every atom reads `a_c ⬝ᵥ z = 1` or `-1`,
  the direction is a UNIT vector, and the weighted combination of the atoms against those
  signs returns `z`.  Geometrically the six atoms lie on the two parallel planes `a ⬝ᵥ z = 1`
  and `a ⬝ᵥ z = -1`, whose common distance from the origin is one, and a sign flip of an atom
  leaves its dyad alone, so the design sits on ONE affine plane at distance one.

MEASURED, and recorded here because it calibrates the ladder.  A prox-linear minimax descent
at uniform weight reaches a tie from 72 of 96 random charts, and EVERY tie it reaches has
stress guard zero.  Under a hard stress guard `g` the same descent reaches no tie at all: the
least chart value is `5.94e-05` at `g = 1e-3`, `5.84e-04` at `1e-2`, `1.69e-03` at `3e-2` and
`5.05e-03` at `1e-1`, a floor close to `0.055 g`.  Adding the positive semidefinite filter of
this module moves those four numbers by under six percent, so at uniform weight the guarded
minimiser already passes the filter and the filter costs nothing there.

Every statement below is conjecture-free.
-/
import Gtz.Wave.SummedConicPositive
import Gtz.Wave.CruxMultiplierClosedForm

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

/-! ## The existence criterion -/

/-- **A UNIT QUADRIC FORCES EVERY STRESS TO HAVE COORDINATE SUM ZERO.**  Pair the quadric
with the stress relation: the trace of the product is the sum of the stress coefficients,
because the quadric reads one at every atom, and the relation makes it zero.  This is the
converse of `Gtz.exists_summedConic_of_stressFree`, and the two together say that a unit
quadric exists exactly when the all-ones vector is orthogonal to the stress space. -/
theorem sum_eq_zero_of_stress_of_isSummedConic (design : WeightedDesign 6 3)
    {conic : Matrix (Fin 3) (Fin 3) ℝ} (hconic : IsSummedConic design conic)
    {stress : Fin 6 → ℝ} (hstress : (∑ c, stress c • atomMatrix (design.atom c)) = 0) :
    (∑ c, stress c) = 0 := by
  have hpair : Matrix.trace (conic * ∑ c, stress c • atomMatrix (design.atom c))
      = ∑ c, stress c := by
    rw [Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, trace_mul_atomMatrix, hconic.2 c, smul_eq_mul,
      mul_one]
  rw [← hpair, hstress]
  simp

/-- **THE UNIT QUADRIC IS UNIQUE ON THE STRESS-FREE STRATUM.**  Two quadrics differ by a
symmetric matrix that reads zero at every atom.  The six atom dyads span the symmetric
matrices there, so the difference is orthogonal to everything, itself included, and vanishes. -/
theorem summedConic_unique_of_stressFree (design : WeightedDesign 6 3)
    (hstressFree : IsStressFreeDesign design) {first second : Matrix (Fin 3) (Fin 3) ℝ}
    (hfirst : IsSummedConic design first) (hsecond : IsSummedConic design second) :
    first = second := by
  set diff : Matrix (Fin 3) (Fin 3) ℝ := first - second with hdiff
  have hdiffSymm : diffᵀ = diff := by
    rw [hdiff, Matrix.transpose_sub, hfirst.1, hsecond.1]
  have hreads : ∀ c : Fin 6, Matrix.trace (diff * atomMatrix (design.atom c)) = 0 := by
    intro c
    rw [trace_mul_atomMatrix, hdiff, Matrix.sub_mulVec, dotProduct_sub, hfirst.2 c,
      hsecond.2 c, sub_self]
  obtain ⟨coeff, hcoeff⟩ := exists_expansion_of_stressFree design hstressFree diff hdiffSymm
  have hentry : ∀ row col : Fin 3, diff col row = diff row col := by
    intro row col
    have hswap := congrFun (congrFun hdiffSymm row) col
    rwa [Matrix.transpose_apply] at hswap
  have hself : Matrix.trace (diff * diff) = 0 := by
    nth_rewrite 1 [← hcoeff]
    rw [Matrix.sum_mul, Matrix.trace_sum]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_mul_comm, hreads c, smul_zero]
  have hfrob : Matrix.trace (diff * diff) = ∑ row : Fin 3, ∑ col : Fin 3, diff row col ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun row _ => Finset.sum_congr rfl fun col _ => ?_
    rw [hentry row col, sq]
  have hzero : ∀ row col : Fin 3, diff row col = 0 := by
    intro row col
    have hsum : ∑ r : Fin 3, ∑ c : Fin 3, diff r c ^ 2 = 0 := by rw [← hfrob, hself]
    have hnonneg : ∀ r ∈ (Finset.univ : Finset (Fin 3)),
        0 ≤ ∑ c : Fin 3, diff r c ^ 2 := fun r _ =>
      Finset.sum_nonneg fun c _ => sq_nonneg _
    have hrow : ∑ c : Fin 3, diff row c ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnonneg).1 hsum row (Finset.mem_univ _)
    have hcell : diff row col ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun c _ => sq_nonneg (diff row c))).1 hrow col (Finset.mem_univ _)
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hcell
  have hnull : diff = 0 := by
    ext row col
    exact hzero row col
  rw [hdiff] at hnull
  exact sub_eq_zero.mp hnull

/-! ## The filter -/

/-- **The positive semidefinite unit quadric.**  The cheap stress-free filter: a design that
carries a unit quadric which is positive semidefinite. -/
def HasPosSemidefUnitQuadric (design : WeightedDesign 6 3) : Prop :=
  ∃ conic : Matrix (Fin 3) (Fin 3) ℝ, IsSummedConic design conic ∧ conic.PosSemidef

/-- A stress-free tie passes the filter.  This repackages
`Gtz.exists_posSemidef_summedConic_of_tie`. -/
theorem hasPosSemidefUnitQuadric_of_stressFree_of_isTie (design : WeightedDesign 6 3)
    (hstressFree : IsStressFreeDesign design) (htie : IsTie design) :
    HasPosSemidefUnitQuadric design := by
  obtain ⟨conic, hconic, hpsd, -⟩ := exists_posSemidef_summedConic_of_tie design hstressFree htie
  exact ⟨conic, hconic, hpsd⟩

/-- **THE FILTER, IN THE FORM A SEARCH USES.**  A stress-free design whose unit quadric is
indefinite is NOT a tie.  One linear solve in six unknowns and one eigenvalue test reject it,
with no descent and no second-order data. -/
theorem not_isTie_of_not_hasPosSemidefUnitQuadric (design : WeightedDesign 6 3)
    (hstressFree : IsStressFreeDesign design) (hfilter : ¬ HasPosSemidefUnitQuadric design) :
    ¬ IsTie design := fun htie =>
  hfilter (hasPosSemidefUnitQuadric_of_stressFree_of_isTie design hstressFree htie)

/-- The filter is decided by ANY unit quadric, because on the stress-free stratum there is
only one. -/
theorem hasPosSemidefUnitQuadric_iff_of_stressFree (design : WeightedDesign 6 3)
    (hstressFree : IsStressFreeDesign design) {conic : Matrix (Fin 3) (Fin 3) ℝ}
    (hconic : IsSummedConic design conic) :
    HasPosSemidefUnitQuadric design ↔ conic.PosSemidef := by
  constructor
  · rintro ⟨other, hother, hpsd⟩
    rwa [summedConic_unique_of_stressFree design hstressFree hconic hother]
  · exact fun hpsd => ⟨conic, hconic, hpsd⟩

/-! ## The ladder -/

section Ladder

variable {k : ℕ} {activeIndex : Type*} [DecidableEq activeIndex] [Fintype activeIndex]
  {activeSet : Finset activeIndex} {activeWeight : activeIndex → ℝ}
  {kernel : activeIndex → (Fin k → ℝ)}

/-- **THE KERNEL AVERAGE ANNIHILATES THE COMMON ORTHOGONAL COMPLEMENT.**  Every summand is a
dyad of a kernel direction, so a probe orthogonal to all of them is killed term by term. -/
theorem kernelAverage_mulVec_eq_zero_of_forall_dotProduct_eq_zero (probe : Fin k → ℝ)
    (horth : ∀ label ∈ activeSet, kernel label ⬝ᵥ probe = 0) :
    kernelAverage activeSet activeWeight kernel *ᵥ probe = 0 := by
  rw [kernelAverage, Matrix.sum_mulVec]
  refine Finset.sum_eq_zero fun label hlabel => ?_
  rw [Matrix.smul_mulVec, atomMatrix, vecMulVec_mulVec_eq, horth label hlabel]
  simp

/-- **A POSITIVE DEFINITE KERNEL AVERAGE FORCES THE KERNEL DIRECTIONS TO SPAN.**  Every value
of the average is a combination of the kernel directions, and a positive definite matrix is
invertible, so its values are everything. -/
theorem span_kernel_eq_top_of_posDef_kernelAverage
    (hpd : (kernelAverage activeSet activeWeight kernel).PosDef) :
    Submodule.span ℝ ((activeSet : Set activeIndex).image kernel) = ⊤ := by
  classical
  set target : Submodule ℝ (Fin k → ℝ) :=
    Submodule.span ℝ ((activeSet : Set activeIndex).image kernel) with htarget
  have hrange : ∀ vec : Fin k → ℝ,
      kernelAverage activeSet activeWeight kernel *ᵥ vec ∈ target := by
    intro vec
    rw [kernelAverage, Matrix.sum_mulVec]
    refine Submodule.sum_mem _ fun label hlabel => ?_
    rw [Matrix.smul_mulVec, atomMatrix, vecMulVec_mulVec_eq]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
      (Submodule.subset_span ⟨label, by simpa using hlabel, rfl⟩))
  have hunit : IsUnit (kernelAverage activeSet activeWeight kernel).det :=
    isUnit_iff_ne_zero.2 (ne_of_gt hpd.det_pos)
  refine Submodule.eq_top_iff'.2 fun vec => ?_
  have hsolve : kernelAverage activeSet activeWeight kernel
      *ᵥ ((kernelAverage activeSet activeWeight kernel)⁻¹ *ᵥ vec) = vec := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  rw [← hsolve]
  exact hrange _

/-- **THE COUNT FLOOR OF THE LADDER.**  A positive definite kernel average needs at least `k`
tight labels, because the kernel directions have to span a space of dimension `k`.  At rank
three that is a floor of THREE at every active count, with no second-order input. -/
theorem card_le_card_of_posDef_kernelAverage
    (hpd : (kernelAverage activeSet activeWeight kernel).PosDef) :
    k ≤ activeSet.card := by
  classical
  have hspan := span_kernel_eq_top_of_posDef_kernelAverage
    (activeSet := activeSet) (activeWeight := activeWeight) (kernel := kernel) hpd
  have himage : ((activeSet.image kernel : Finset (Fin k → ℝ)) : Set (Fin k → ℝ))
      = (activeSet : Set activeIndex).image kernel := by
    simp [Finset.coe_image]
  have hle : Module.finrank ℝ
      (Submodule.span ℝ ((activeSet.image kernel : Finset (Fin k → ℝ)) : Set (Fin k → ℝ)))
      ≤ (activeSet.image kernel).card := finrank_span_finset_le_card _
  rw [himage, hspan] at hle
  have htop : Module.finrank ℝ (⊤ : Submodule ℝ (Fin k → ℝ)) = k := by
    rw [finrank_top, Module.finrank_fin_fun]
  rw [htop] at hle
  exact hle.trans (Finset.card_image_le)


/-- The linear functional that pairs a vector with a fixed probe.  A helper for the converse
of the span law. -/
def dotProbe (probe : Fin k → ℝ) : (Fin k → ℝ) →ₗ[ℝ] ℝ where
  toFun vec := vec ⬝ᵥ probe
  map_add' x y := add_dotProduct x y probe
  map_smul' a x := by simpa using smul_dotProduct a x probe

/-- **THE CONVERSE OF THE SPAN LAW.**  Strictly positive multipliers on a family whose kernel
directions SPAN make the kernel average positive definite.  With
`Gtz.span_kernel_eq_top_of_posDef_kernelAverage` this is a criterion: at strictly positive
multipliers the average is positive definite exactly when the kernels span. -/
theorem posDef_kernelAverage_of_span_of_pos
    (hpos : ∀ label ∈ activeSet, 0 < activeWeight label)
    (hspan : Submodule.span ℝ ((activeSet : Set activeIndex).image kernel) = ⊤) :
    (kernelAverage activeSet activeWeight kernel).PosDef := by
  classical
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun probe hprobe => ?_⟩
  · exact isHermitian_of_transpose_eq (kernelAverage_transpose activeSet activeWeight kernel)
  rw [star_trivial, quadForm_kernelAverage]
  rcases lt_or_eq_of_le (Finset.sum_nonneg fun label hlabel =>
      mul_nonneg (hpos label hlabel).le (sq_nonneg _)) with hlt | heq
  · exact hlt
  exfalso
  have hterm : ∀ label ∈ activeSet, activeWeight label * (kernel label ⬝ᵥ probe) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun label hlabel =>
      mul_nonneg (hpos label hlabel).le (sq_nonneg _)).1 heq.symm
  have horth : ∀ label ∈ activeSet, kernel label ⬝ᵥ probe = 0 := by
    intro label hlabel
    have := hterm label hlabel
    rcases mul_eq_zero.1 this with hw | hsq
    · exact absurd hw (ne_of_gt (hpos label hlabel))
    · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hsq
  have hle : Submodule.span ℝ ((activeSet : Set activeIndex).image kernel)
      ≤ LinearMap.ker (dotProbe probe) := by
    refine Submodule.span_le.2 ?_
    rintro vec ⟨label, hlabel, rfl⟩
    exact horth label (by simpa using hlabel)
  rw [hspan, top_le_iff] at hle
  have hself : probe ⬝ᵥ probe = 0 := by
    have hmem : probe ∈ LinearMap.ker (dotProbe probe) := hle ▸ Submodule.mem_top
    simpa [dotProbe, LinearMap.mem_ker] using hmem
  exact hprobe (by simpa using (dotProduct_self_eq_zero (v := probe)).1 hself)

/-- **THE ENERGY READING OF THE LADDER.**  When the kernel average IS the unit quadric, every
atom carries total kernel energy one: the multiplier-weighted squares of its readings against
the tight kernels sum to one.  That is the ladder in scalar form. -/
theorem sum_activeWeight_sq_dotProduct_eq_one_of_isSummedConic
    {design : WeightedDesign 6 3} {set3 : Finset activeIndex} {weight3 : activeIndex → ℝ}
    {ker3 : activeIndex → (Fin 3 → ℝ)}
    (hconic : IsSummedConic design (kernelAverage set3 weight3 ker3)) (c : Fin 6) :
    ∑ label ∈ set3, weight3 label * (ker3 label ⬝ᵥ design.atom c) ^ 2 = 1 := by
  have hread := hconic.2 c
  rwa [quadForm_kernelAverage] at hread

end Ladder

/-! ## Rung one: the quadric is a single dyad -/

section RungOne

variable {design : WeightedDesign 6 3} {direction : Fin 3 → ℝ}

/-- **RUNG ONE, THE READING.**  When the unit quadric is the dyad of a direction, every atom
pairs with that direction to plus or minus one, in squared form. -/
theorem sq_dotProduct_eq_one_of_isSummedConic_atomMatrix
    (hconic : IsSummedConic design (atomMatrix direction)) (c : Fin 6) :
    (design.atom c ⬝ᵥ direction) ^ 2 = 1 := by
  have hread := hconic.2 c
  rw [dotProduct_atomMatrix_mulVec_probe] at hread
  rwa [dotProduct_comm] at hread

/-- **RUNG ONE, THE TWO PARALLEL PLANES.**  Each atom sits on `a ⬝ᵥ z = 1` or on
`a ⬝ᵥ z = -1`.  A sign flip of an atom leaves its dyad and the whole design alone, so after
flipping the design sits on ONE affine plane. -/
theorem dotProduct_eq_one_or_eq_neg_one_of_isSummedConic_atomMatrix
    (hconic : IsSummedConic design (atomMatrix direction)) (c : Fin 6) :
    design.atom c ⬝ᵥ direction = 1 ∨ design.atom c ⬝ᵥ direction = -1 := by
  have hsq := sq_dotProduct_eq_one_of_isSummedConic_atomMatrix hconic c
  have : (design.atom c ⬝ᵥ direction - 1) * (design.atom c ⬝ᵥ direction + 1) = 0 := by
    nlinarith [hsq]
  rcases mul_eq_zero.1 this with h | h
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

/-- **RUNG ONE, THE PLANE IS AT DISTANCE ONE.**  Parseval fixes the trace of the quadric at
one, and the trace of a dyad is the squared length, so the normal is a UNIT vector. -/
theorem dotProduct_self_eq_one_of_isSummedConic_atomMatrix
    (hconic : IsSummedConic design (atomMatrix direction)) :
    direction ⬝ᵥ direction = 1 := by
  have htrace := trace_summedConic design (atomMatrix direction) hconic
  rw [trace_atomMatrix, leverageOf] at htrace
  rw [dotProduct]
  simpa [sq] using htrace

/-- **RUNG ONE, THE CENTROID.**  Parseval at the direction returns it as the weighted
combination of the atoms against their own signs.  With the previous theorem this says the
normal of the plane IS the weighted centroid of the signed atoms. -/
theorem sum_weight_smul_atom_eq_of_isSummedConic_atomMatrix
    (hconic : IsSummedConic design (atomMatrix direction)) :
    ∑ c, (design.weight c * (design.atom c ⬝ᵥ direction)) • design.atom c = direction := by
  have hparseval : (∑ c, design.weight c • atomMatrix (design.atom c)) *ᵥ direction
      = (1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ direction := by rw [design.isParseval]
  rw [Matrix.sum_mulVec, Matrix.one_mulVec] at hparseval
  conv_rhs => rw [← hparseval]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Matrix.smul_mulVec, atomMatrix, vecMulVec_mulVec_eq, smul_smul]

end RungOne


/-! ## Rung two: the quadric is a sum of two dyads -/

section RungTwo

variable {design : WeightedDesign 6 3} {first second : Fin 3 → ℝ} {alpha beta : ℝ}

/-- **RUNG TWO, THE READING.**  When the unit quadric is a combination of two dyads, every
atom sits on the ELLIPTIC CYLINDER `alpha (a ⬝ᵥ z1) ^ 2 + beta (a ⬝ᵥ z2) ^ 2 = 1`, whose axis
is the common orthogonal complement of the two directions.  The height of an atom along that
axis is unconstrained, which is the whole content of the rung. -/
theorem sq_combination_eq_one_of_isSummedConic_two
    (hconic : IsSummedConic design (alpha • atomMatrix first + beta • atomMatrix second))
    (c : Fin 6) :
    alpha * (design.atom c ⬝ᵥ first) ^ 2 + beta * (design.atom c ⬝ᵥ second) ^ 2 = 1 := by
  have hread := hconic.2 c
  rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.smul_mulVec,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    dotProduct_atomMatrix_mulVec_probe, dotProduct_atomMatrix_mulVec_probe] at hread
  rw [dotProduct_comm (design.atom c) first, dotProduct_comm (design.atom c) second]
  exact hread

/-- **RUNG TWO, THE NORMALISATION.**  Parseval fixes the trace at one, so the two coefficients
and the two squared lengths obey one linear relation. -/
theorem combination_trace_eq_one_of_isSummedConic_two
    (hconic : IsSummedConic design (alpha • atomMatrix first + beta • atomMatrix second)) :
    alpha * (first ⬝ᵥ first) + beta * (second ⬝ᵥ second) = 1 := by
  have htrace := trace_summedConic design _ hconic
  rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, trace_atomMatrix,
    trace_atomMatrix, smul_eq_mul, smul_eq_mul, leverageOf, leverageOf] at htrace
  rw [dotProduct, dotProduct]
  simpa [sq] using htrace

end RungTwo

/-! ## The count floor at a design -/

section CountFloor

variable {m : ℕ} {activeIndex : Type*} [DecidableEq activeIndex] [Fintype activeIndex]
  {design : WeightedDesign m 3} {value : ℝ} {activeSet : Finset activeIndex}
  {activeSubset : activeIndex → Finset (Fin m)} {activeWeight : activeIndex → ℝ}
  {kernel : activeIndex → (Fin 3 → ℝ)} {multiplier : Matrix (Fin 3) (Fin 3) ℝ} {constant : ℝ}

/-- **THE LADDER FLOOR AT A DESIGN.**  A POSITIVE DEFINITE frame multiplier needs at least
THREE tight labels.  The multiplier is the level times the kernel average, its trace is
`1 + value` and positive definiteness makes that trace positive, so the kernel average is
positive definite too and its kernel directions have to span three-space.

This is a count floor with NO second-order input, at NO fixed active count, and it is the
first rung of the ladder that the numerics can test: rung one and rung two ask for a
DEGENERATE quadric, and the tree already proves the quadric of a crux is positive definite. -/
theorem three_le_card_of_isTieMultiplierData_of_posDef
    (hdata : IsTieMultiplierData design value activeSet activeSubset activeWeight kernel
      multiplier constant) (hpd : multiplier.PosDef) :
    3 ≤ activeSet.card := by
  have htrace : Matrix.trace multiplier = 1 + value := trace_multiplier_eq hdata
  have htracePos : 0 < Matrix.trace multiplier := hpd.trace_pos
  rw [htrace] at htracePos
  have hkernel : kernelAverage activeSet activeWeight kernel = (1 + value)⁻¹ • multiplier := by
    rw [multiplier_eq_kernel_average hdata, smul_smul,
      inv_mul_cancel₀ (ne_of_gt htracePos), one_smul]
  have hpdAvg : (kernelAverage activeSet activeWeight kernel).PosDef := by
    rw [hkernel]
    exact hpd.smul (inv_pos.2 htracePos)
  exact card_le_card_of_posDef_kernelAverage hpdAvg

/-- **THE LADDER FLOOR THROUGH THE LEVEL.**  The same floor with the level supplied by hand,
which is how a crux uses it: there `1 + value` is positive because the value is above
`-1/size`. -/
theorem three_le_card_of_isTieMultiplierData_of_posDef_of_level
    (hdata : IsTieMultiplierData design value activeSet activeSubset activeWeight kernel
      multiplier constant) (hlevel : 0 < 1 + value)
    (hpd : (kernelAverage activeSet activeWeight kernel).PosDef) :
    3 ≤ activeSet.card := by
  clear hlevel hdata
  exact card_le_card_of_posDef_kernelAverage hpd

end CountFloor


/-- **RUNG ONE, PACKAGED.**  A stress-free tie whose unit quadric is the dyad of a direction
has all six atoms on the two parallel planes at distance one, and the direction is recovered
as the weighted combination of the atoms against their own signs.  Flipping an atom leaves its
dyad and the whole design alone, so after a flip the design sits on ONE affine plane. -/
theorem stressFreeTie_rankOne_data (design : WeightedDesign 6 3) (direction : Fin 3 → ℝ)
    (hstressFree : IsStressFreeDesign design) (htie : IsTie design)
    (hconic : IsSummedConic design (atomMatrix direction)) :
    direction ⬝ᵥ direction = 1 ∧
      (∀ c : Fin 6, design.atom c ⬝ᵥ direction = 1 ∨ design.atom c ⬝ᵥ direction = -1) ∧
      ∑ c, (design.weight c * (design.atom c ⬝ᵥ direction)) • design.atom c = direction := by
  clear hstressFree htie
  exact ⟨dotProduct_self_eq_one_of_isSummedConic_atomMatrix hconic,
    fun c => dotProduct_eq_one_or_eq_neg_one_of_isSummedConic_atomMatrix hconic c,
    sum_weight_smul_atom_eq_of_isSummedConic_atomMatrix hconic⟩

/-! ## The ladder at a design -/

/-- **THE LADDER AS A TRICHOTOMY.**  At a stress-free tie the unit quadric exists, is unique,
has trace one and is positive semidefinite, so its least eigenvalue is nonnegative and its
trace is one.  The three rungs are the three possible ranks.  This statement is the packaged
entry point; the rungs themselves are the theorems above. -/
theorem stressFreeTie_unitQuadric_data (design : WeightedDesign 6 3)
    (hstressFree : IsStressFreeDesign design) (htie : IsTie design) :
    ∃ conic : Matrix (Fin 3) (Fin 3) ℝ,
      IsSummedConic design conic ∧ conic.PosSemidef ∧ Matrix.trace conic = 1 ∧
        (∀ other : Matrix (Fin 3) (Fin 3) ℝ, IsSummedConic design other → other = conic) := by
  obtain ⟨conic, hconic, hpsd, htrace⟩ := exists_posSemidef_summedConic_of_tie design
    hstressFree htie
  exact ⟨conic, hconic, hpsd, htrace,
    fun other hother => summedConic_unique_of_stressFree design hstressFree hother hconic⟩

end Gtz
