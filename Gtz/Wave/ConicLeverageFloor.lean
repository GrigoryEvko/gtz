/-
# The leverage floor from the summed conic

## The statement

A stress-free `(6,3)` design carries one SUMMED CONIC `N`: the symmetric matrix that
reads one at every atom, `g_cᵀ N g_c = 1`, with trace one. This module reads three
consequences of that conic when it is positive semidefinite.

* **The floor.** Every atom of the design has leverage at least one.
* **The equality case.** One atom of leverage exactly one forces `N` to be the rank-one
  conic of that atom, and then every atom reads `±1` against that atom.
* **The strict floor at a crux, a second proof.** Every atom of a `SixThreeCrux` has
  leverage more than one. This is not a new fact. The crux structure carries the field
  `SixThreeCrux.isAllHeavy : AllHeavy design`, and `AllHeavy` says exactly that every atom
  has leverage strictly more than one. The producer of the field is
  `exists_allHeavy_minimiser_sixThree`. The two theorems here read the same field from the
  positive definite conic.

The live content of this module is the equality case. It is consumed at a stress-free tie
by `Gtz/Wave/StrictAllHeavyTie.lean`.

## The proof

The floor is the shipped trace bound `quadForm_le_trace_mul_dotProduct` at the atom. The
conic reads one there and its trace is one, so `1 ≤ |g_c|²`.

The equality case rests on one elementary identity for a symmetric `3 × 3` form `N` and a
probe `x`:

  `tr N · (x ⬝ᵥ x) - x ⬝ᵥ (N *ᵥ x) = y₁ᵀ N y₁ + y₂ᵀ N y₂ + y₃ᵀ N y₃`

with the three COMPANION probes

  `y₁ = (x₁, -x₀, 0)`,  `y₂ = (x₂, 0, -x₀)`,  `y₃ = (0, x₂, -x₁)`.

The companions are the cross products of `x` with the standard basis, up to sign. Each is
orthogonal to `x`. At leverage one the left side vanishes, so a positive semidefinite `N`
has all three readings zero. A positive semidefinite form kills its own null probes, so
`N` kills the three companions. The companions span the plane orthogonal to a unit `x`, so
`N` kills that plane. The vector `N *ᵥ x - x` lies in the plane and has zero length, so
`N *ᵥ x = x` and `N` is the rank-one conic `x xᵀ`.

The second proof of the crux field follows. The summed conic of a crux is positive
definite, by `SixThreeCrux.summedConic_posDef`. A rank-one conic reads zero at a companion
of its own axis, and the companion is nonzero. Equality is impossible, so the floor is
strict. The same conclusion is the field `SixThreeCrux.isAllHeavy`.

## Dependence

The floor takes a positive semidefinite summed conic. Two producers exist. A stress-free
tie gives one, by `exists_posSemidef_summedConic_of_tie`. A crux gives a positive definite
one, by `SixThreeCrux.summedConic_posDef`.

The floor at a tie is a second, shorter proof of the landed
`leverage_one_le_of_isTie_sixThree` of `Gtz.Design.StratumEmptinessLedger`. That proof goes
through the deflation of the heavy atom and consumes the smaller conjecture
`GtzWeighted 5 3`. This proof consumes no smaller case, and it carries the stress-free
hypothesis in exchange. The reading of the trace bound is the reading of
`one_le_leverageOf_of_chartValueZero`, at a different producer. That producer is the chart
quadric multiplier and it needs a stationary datum at value zero. The conic needs neither.
-/

import Gtz.Wave.CruxUnitNormalForm

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

/-! ### The three companion probes -/

/-- The first companion probe `y₁ = (x₁, -x₀, 0)`. -/
def companionOne (probe : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![probe 1, -probe 0, 0]

/-- The second companion probe `y₂ = (x₂, 0, -x₀)`. -/
def companionTwo (probe : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![probe 2, 0, -probe 0]

/-- The third companion probe `y₃ = (0, x₂, -x₁)`. -/
def companionThree (probe : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![0, probe 2, -probe 1]

/-- The first companion is orthogonal to the probe. -/
theorem dotProduct_companionOne_eq_zero (probe : Fin 3 → ℝ) :
    probe ⬝ᵥ companionOne probe = 0 := by
  simp [companionOne, dotProduct, Fin.sum_univ_three]
  ring

/-- The third companion is orthogonal to the probe. -/
theorem dotProduct_companionThree_eq_zero (probe : Fin 3 → ℝ) :
    probe ⬝ᵥ companionThree probe = 0 := by
  simp [companionThree, dotProduct, Fin.sum_univ_three]
  ring

/-- A nonzero probe has a nonzero first or third companion. -/
theorem companion_ne_zero_of_ne_zero {probe : Fin 3 → ℝ} (hne : probe ≠ 0) :
    companionOne probe ≠ 0 ∨ companionThree probe ≠ 0 := by
  obtain ⟨coord, hcoord⟩ := Function.ne_iff.mp hne
  simp only [Pi.zero_apply] at hcoord
  fin_cases coord
  · refine Or.inl fun hzero => hcoord ?_
    have hentry := congrFun hzero 1
    simp only [companionOne, Pi.zero_apply] at hentry
    simpa using neg_eq_zero.mp (by simpa using hentry)
  · refine Or.inl fun hzero => hcoord ?_
    have hentry := congrFun hzero 0
    simpa [companionOne] using hentry
  · refine Or.inr fun hzero => hcoord ?_
    have hentry := congrFun hzero 1
    simpa [companionThree] using hentry

/-- **THE COMPANION IDENTITY.** For a symmetric `3 × 3` form the trace times the dot
square, minus the reading at the probe, is the sum of the readings at the three
companions. -/
theorem trace_mul_dotProduct_sub_quadForm (form : Matrix (Fin 3) (Fin 3) ℝ)
    (hsymm : formᵀ = form) (probe : Fin 3 → ℝ) :
    Matrix.trace form * (probe ⬝ᵥ probe) - probe ⬝ᵥ (form *ᵥ probe)
      = companionOne probe ⬝ᵥ (form *ᵥ companionOne probe)
        + companionTwo probe ⬝ᵥ (form *ᵥ companionTwo probe)
        + companionThree probe ⬝ᵥ (form *ᵥ companionThree probe) := by
  have hten : form 1 0 = form 0 1 := by
    have hentry := congrFun (congrFun hsymm 0) 1
    simpa [Matrix.transpose_apply] using hentry
  have htwenty : form 2 0 = form 0 2 := by
    have hentry := congrFun (congrFun hsymm 0) 2
    simpa [Matrix.transpose_apply] using hentry
  have htwentyone : form 2 1 = form 1 2 := by
    have hentry := congrFun (congrFun hsymm 1) 2
    simpa [Matrix.transpose_apply] using hentry
  simp only [companionOne, companionTwo, companionThree]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Matrix.trace_fin_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons, hten, htwenty, htwentyone]
  ring

/-! ### The kernel of a positive semidefinite form -/

/-- A symmetric form reads the same across a swap of the two probes. -/
theorem dotProduct_mulVec_comm {rank : ℕ} {form : Matrix (Fin rank) (Fin rank) ℝ}
    (hsymm : formᵀ = form) (left right : Fin rank → ℝ) :
    left ⬝ᵥ (form *ᵥ right) = right ⬝ᵥ (form *ᵥ left) := by
  calc left ⬝ᵥ (form *ᵥ right) = (left ᵥ* form) ⬝ᵥ right := Matrix.dotProduct_mulVec _ _ _
    _ = (left ᵥ* formᵀ) ⬝ᵥ right := by rw [hsymm]
    _ = (form *ᵥ left) ⬝ᵥ right := by rw [Matrix.vecMul_transpose]
    _ = right ⬝ᵥ (form *ᵥ left) := dotProduct_comm _ _

/-- The reading of a positive definite form at one nonzero probe is positive. -/
theorem quadForm_pos_of_posDef_probe {rank : ℕ} {form : Matrix (Fin rank) (Fin rank) ℝ}
    (hpd : form.PosDef) {probe : Fin rank → ℝ} (hne : probe ≠ 0) :
    0 < probe ⬝ᵥ (form *ᵥ probe) := by
  have hgt := (Matrix.posDef_iff_dotProduct_mulVec.mp hpd).2 hne
  rw [star_trivial] at hgt
  exact hgt

/-- **THE PLANE IS IN THE KERNEL.** A positive semidefinite form that reads its own trace
at a unit probe kills every direction orthogonal to that probe. -/
theorem mulVec_eq_zero_of_orthogonal (form : Matrix (Fin 3) (Fin 3) ℝ) (hsymm : formᵀ = form)
    (hpsd : form.PosSemidef) {probe : Fin 3 → ℝ} (hunit : probe ⬝ᵥ probe = 1)
    (hsharp : probe ⬝ᵥ (form *ᵥ probe) = Matrix.trace form) {direction : Fin 3 → ℝ}
    (horth : probe ⬝ᵥ direction = 0) : form *ᵥ direction = 0 := by
  have hidentity := trace_mul_dotProduct_sub_quadForm form hsymm probe
  rw [hunit, hsharp, mul_one, sub_self] at hidentity
  have hone := quadForm_nonneg_of_posSemidef hpsd (companionOne probe)
  have htwo := quadForm_nonneg_of_posSemidef hpsd (companionTwo probe)
  have hthree := quadForm_nonneg_of_posSemidef hpsd (companionThree probe)
  have hkillOne : form *ᵥ companionOne probe = 0 :=
    mulVec_eq_zero_of_quadForm_eq_zero hsymm hpsd (by linarith)
  have hkillTwo : form *ᵥ companionTwo probe = 0 :=
    mulVec_eq_zero_of_quadForm_eq_zero hsymm hpsd (by linarith)
  have hkillThree : form *ᵥ companionThree probe = 0 :=
    mulVec_eq_zero_of_quadForm_eq_zero hsymm hpsd (by linarith)
  have hunitSum : probe 0 ^ 2 + probe 1 ^ 2 + probe 2 ^ 2 = 1 := by
    have hread := hunit
    simp only [dotProduct, Fin.sum_univ_three] at hread
    nlinarith [hread]
  have horthSum : probe 0 * direction 0 + probe 1 * direction 1 + probe 2 * direction 2 = 0 := by
    have hread := horth
    simpa [dotProduct, Fin.sum_univ_three] using hread
  have hcompZero : direction 0
      = (direction 0 * probe 1 - direction 1 * probe 0) * probe 1
        + -(direction 2 * probe 0 - direction 0 * probe 2) * probe 2
        + (direction 1 * probe 2 - direction 2 * probe 1) * 0 := by
    linear_combination (-(direction 0)) * hunitSum + probe 0 * horthSum
  have hcompOne : direction 1
      = (direction 0 * probe 1 - direction 1 * probe 0) * (-probe 0)
        + -(direction 2 * probe 0 - direction 0 * probe 2) * 0
        + (direction 1 * probe 2 - direction 2 * probe 1) * probe 2 := by
    linear_combination (-(direction 1)) * hunitSum + probe 1 * horthSum
  have hcompTwo : direction 2
      = (direction 0 * probe 1 - direction 1 * probe 0) * 0
        + -(direction 2 * probe 0 - direction 0 * probe 2) * (-probe 0)
        + (direction 1 * probe 2 - direction 2 * probe 1) * (-probe 1) := by
    linear_combination (-(direction 2)) * hunitSum + probe 2 * horthSum
  have hspan : direction
      = (direction 0 * probe 1 - direction 1 * probe 0) • companionOne probe
        + (-(direction 2 * probe 0 - direction 0 * probe 2)) • companionTwo probe
        + (direction 1 * probe 2 - direction 2 * probe 1) • companionThree probe := by
    funext coord
    fin_cases coord
    · simpa [companionOne, companionTwo, companionThree] using hcompZero
    · simpa [companionOne, companionTwo, companionThree] using hcompOne
    · simpa [companionOne, companionTwo, companionThree] using hcompTwo
  rw [hspan]
  simp [Matrix.mulVec_add, Matrix.mulVec_smul, hkillOne, hkillTwo, hkillThree]

/-! ### The floor -/

/-- **THE LEVERAGE FLOOR FROM THE CONIC.** A positive semidefinite summed conic puts every
leverage of the design at one or more. -/
theorem one_le_leverage_of_summedConic_posSemidef (design : WeightedDesign 6 3)
    (conic : Matrix (Fin 3) (Fin 3) ℝ) (hconic : IsSummedConic design conic)
    (hpsd : conic.PosSemidef) (atomIndex : Fin 6) :
    1 ≤ leverageOf (design.atom atomIndex) := by
  have hbound := quadForm_le_trace_mul_dotProduct hpsd (design.atom atomIndex)
  rw [hconic.2 atomIndex, trace_summedConic design conic hconic, one_mul,
    dotProduct_self_eq_leverageOf] at hbound
  exact hbound

/-- **THE FLOOR AT A STRESS-FREE TIE.** This is a second, shorter proof of the landed
`leverage_one_le_of_isTie_sixThree`, through the conic instead of the deflation. The
deflation proof consumes the smaller conjecture `GtzWeighted 5 3`. This proof consumes no
smaller case, and it carries the stress-free hypothesis in exchange. -/
theorem one_le_leverage_of_isTie_conic (design : WeightedDesign 6 3)
    (hstressFree : IsStressFreeDesign design) (htie : IsTie design) (atomIndex : Fin 6) :
    1 ≤ leverageOf (design.atom atomIndex) := by
  obtain ⟨conic, hconic, hpsd, _⟩ := exists_posSemidef_summedConic_of_tie design hstressFree htie
  exact one_le_leverage_of_summedConic_posSemidef design conic hconic hpsd atomIndex

/-- An atom of a design that carries a summed conic is nonzero. The conic reads one there,
and it reads zero at the zero vector. -/
theorem atom_ne_zero_of_summedConic (design : WeightedDesign 6 3)
    (conic : Matrix (Fin 3) (Fin 3) ℝ) (hconic : IsSummedConic design conic)
    (atomIndex : Fin 6) : design.atom atomIndex ≠ 0 := by
  intro hzero
  have hread := hconic.2 atomIndex
  rw [hzero] at hread
  simp at hread

/-! ### The equality case -/

/-- **THE EQUALITY CASE.** One atom of leverage exactly one forces the summed conic to be
the rank-one conic of that atom. -/
theorem summedConic_eq_atomMatrix_of_leverage_eq_one (design : WeightedDesign 6 3)
    (conic : Matrix (Fin 3) (Fin 3) ℝ) (hconic : IsSummedConic design conic)
    (hpsd : conic.PosSemidef) (atomIndex : Fin 6)
    (hunit : leverageOf (design.atom atomIndex) = 1) :
    conic = atomMatrix (design.atom atomIndex) := by
  have hdot : design.atom atomIndex ⬝ᵥ design.atom atomIndex = 1 := by
    rw [dotProduct_self_eq_leverageOf]; exact hunit
  have htrace := trace_summedConic design conic hconic
  have hsharp : design.atom atomIndex ⬝ᵥ (conic *ᵥ design.atom atomIndex)
      = Matrix.trace conic := by rw [hconic.2 atomIndex, htrace]
  have hkill : ∀ direction : Fin 3 → ℝ, design.atom atomIndex ⬝ᵥ direction = 0 →
      conic *ᵥ direction = 0 :=
    fun direction horth => mulVec_eq_zero_of_orthogonal conic hconic.1 hpsd hdot hsharp horth
  have hfix : conic *ᵥ design.atom atomIndex = design.atom atomIndex := by
    have horth : design.atom atomIndex ⬝ᵥ
        (conic *ᵥ design.atom atomIndex - design.atom atomIndex) = 0 := by
      rw [dotProduct_sub, hconic.2 atomIndex, hdot, sub_self]
    have hzero := hkill _ horth
    have hleft : (conic *ᵥ design.atom atomIndex - design.atom atomIndex)
        ⬝ᵥ (conic *ᵥ design.atom atomIndex) = 0 := by
      rw [dotProduct_mulVec_comm hconic.1, hzero, dotProduct_zero]
    have hright : (conic *ᵥ design.atom atomIndex - design.atom atomIndex)
        ⬝ᵥ design.atom atomIndex = 0 := by
      rw [dotProduct_comm]; exact horth
    have hself : (conic *ᵥ design.atom atomIndex - design.atom atomIndex)
        ⬝ᵥ (conic *ᵥ design.atom atomIndex - design.atom atomIndex) = 0 := by
      rw [dotProduct_sub, hleft, hright, sub_zero]
    exact sub_eq_zero.mp (eq_zero_of_dotProduct_self_eq_zero hself)
  have hcolumn : ∀ target : Fin 3 → ℝ,
      conic *ᵥ target = (design.atom atomIndex ⬝ᵥ target) • design.atom atomIndex := by
    intro target
    have horth : design.atom atomIndex ⬝ᵥ
        (target - (design.atom atomIndex ⬝ᵥ target) • design.atom atomIndex) = 0 := by
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, hdot, mul_one, sub_self]
    have hzero := hkill _ horth
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hfix] at hzero
    exact sub_eq_zero.mp hzero
  refine Matrix.ext_iff_mulVec.mpr fun target => ?_
  rw [hcolumn target]
  funext coord
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, atomMatrix, Matrix.vecMulVec_apply,
    dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun idx _ => by ring

/-- **THE TWO PLANES.** At a design with a positive semidefinite summed conic and one atom
of leverage exactly one, every atom reads `±1` against that atom. All six atoms lie on the
two parallel planes `x ⬝ᵥ g = ±1`. -/
theorem sq_inner_eq_one_of_leverage_eq_one (design : WeightedDesign 6 3)
    (conic : Matrix (Fin 3) (Fin 3) ℝ) (hconic : IsSummedConic design conic)
    (hpsd : conic.PosSemidef) (atomIndex : Fin 6)
    (hunit : leverageOf (design.atom atomIndex) = 1) (other : Fin 6) :
    (design.atom atomIndex ⬝ᵥ design.atom other) ^ 2 = 1 := by
  have hrank := summedConic_eq_atomMatrix_of_leverage_eq_one design conic hconic hpsd
    atomIndex hunit
  have hread := hconic.2 other
  rw [hrank, dotProduct_atomMatrix_mulVec_probe] at hread
  exact hread

/-- **THE PACKAGED EQUALITY CASE.** One atom of leverage exactly one gives a unit vector
whose rank-one conic is the summed conic, and every atom reads `±1` against it.

No consumer at this time. The consumers of the equality case use the two ingredients
`summedConic_eq_atomMatrix_of_leverage_eq_one` and `sq_inner_eq_one_of_leverage_eq_one`
directly. -/
theorem exists_unit_rankOne_summedConic_of_leverage_eq_one (design : WeightedDesign 6 3)
    (conic : Matrix (Fin 3) (Fin 3) ℝ) (hconic : IsSummedConic design conic)
    (hpsd : conic.PosSemidef) (atomIndex : Fin 6)
    (hunit : leverageOf (design.atom atomIndex) = 1) :
    ∃ axis : Fin 3 → ℝ, axis ⬝ᵥ axis = 1 ∧ conic = Matrix.vecMulVec axis axis
      ∧ ∀ other : Fin 6, (axis ⬝ᵥ design.atom other) ^ 2 = 1 := by
  refine ⟨design.atom atomIndex, ?_, ?_, ?_⟩
  · rw [dotProduct_self_eq_leverageOf]; exact hunit
  · rw [summedConic_eq_atomMatrix_of_leverage_eq_one design conic hconic hpsd atomIndex hunit]
    rfl
  · exact sq_inner_eq_one_of_leverage_eq_one design conic hconic hpsd atomIndex hunit

/-! ### The strict floor at a crux -/

/-- **THE CRUX FIELD `isAllHeavy`, READ FROM THE CONIC.** Every atom of a crux has
leverage more than one. This is the crux field `SixThreeCrux.isAllHeavy`, and this theorem
is a second proof of it. The summed conic of a crux is positive definite. Equality would
make it the rank-one conic of the atom, and a rank-one conic reads zero at a companion of
its own axis. -/
theorem SixThreeCrux.one_lt_leverage (crux : SixThreeCrux)
    (conic : Matrix (Fin 3) (Fin 3) ℝ) (hconic : IsSummedConic crux.design conic)
    (atomIndex : Fin 6) : 1 < leverageOf (crux.design.atom atomIndex) := by
  have hpd := crux.summedConic_posDef conic hconic
  have hfloor := one_le_leverage_of_summedConic_posSemidef crux.design conic hconic
    hpd.posSemidef atomIndex
  rcases lt_or_eq_of_le hfloor with hstrict | hequal
  · exact hstrict
  · exfalso
    have hrank := summedConic_eq_atomMatrix_of_leverage_eq_one crux.design conic hconic
      hpd.posSemidef atomIndex hequal.symm
    have hne := atom_ne_zero_of_summedConic crux.design conic hconic atomIndex
    rcases companion_ne_zero_of_ne_zero hne with hcase | hcase
    · have hpos := quadForm_pos_of_posDef_probe hpd hcase
      rw [hrank, dotProduct_atomMatrix_mulVec_probe,
        dotProduct_companionOne_eq_zero] at hpos
      simp at hpos
    · have hpos := quadForm_pos_of_posDef_probe hpd hcase
      rw [hrank, dotProduct_atomMatrix_mulVec_probe,
        dotProduct_companionThree_eq_zero] at hpos
      simp at hpos

/-- **THE CRUX FIELD `isAllHeavy`, WITH NO CONIC IN THE STATEMENT.** A crux is
stress-free, so it carries a summed conic, and the strict floor holds at every atom. The
statement is the field `SixThreeCrux.isAllHeavy` at one atom, proved a second time. -/
theorem SixThreeCrux.one_lt_leverage_atom (crux : SixThreeCrux) (atomIndex : Fin 6) :
    1 < leverageOf (crux.design.atom atomIndex) := by
  obtain ⟨conic, hconic⟩ := exists_summedConic_of_stressFree crux.design crux.isStressFreeDesign
  exact crux.one_lt_leverage conic hconic atomIndex

end Gtz
