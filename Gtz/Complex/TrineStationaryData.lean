/-
Copyright (c) 2026 Grigory Evko. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import Gtz.Complex.SharpConstantLedger
import Gtz.Complex.SizeAxis
import Gtz.Complex.PerRankConstantLedger
import Gtz.Design.ProjectionChart
import Gtz.Quantitative.ClassRouteCost

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

/-!
# The complex shared-axis trine as chart-stationarity data

## Why this module exists

`Gtz.IsChartStationaryData` (`Gtz/Quantitative/ChartStationary.lean`, line 350)
bundles the first-order data of the chart objective
`G = max_{|C| = rank} lambda_min(W[C])`.  That bundle is REAL.  Its carrier is
`Matrix (Fin size) (Fin size) ℝ`, its tight directions are real vectors, and
each of its two star operations collapses through
`Matrix.conjTranspose_eq_transpose_of_trivial`.

**No complex or Hermitian counterpart of that bundle exists in this
repository.**  `Gtz/Design/ProjectionChart.lean` carries a field-generic CHART
over `RCLike`, and `Gtz/Complex/SizeAxis.lean` reads a complex design as a field
design at `ℂ`.  Together those give the first three clauses only, which are the
Hermitian shape, the idempotence and the trace.  They carry no active family, no
multiplier, no tight direction, no assembly and no commutation.  That gap is why
the rank-six lane has no complex stationarity object to instantiate.

This module lands the complex datum WITHOUT a bundle.  Every clause is a
separate theorem.  A later Hermitian bundle can consume them one field at a
time.

## The point

`Gtz.trineDesign` (`Gtz/Complex/SharpConstantLedger.lean`) carries six
directions of `ℂ³` with uniform weight `1/6`.  The directions are
`(sqrt 2, 0, omega^j)` and `(0, sqrt 2, omega^j)` for `j = 0, 1, 2`, where
`omega` is a primitive cube root of one.  Call the first three atoms the LEFT
block and the last three the RIGHT block.

## The chart clauses, inherited

`trineChart` is `Gtz.projectionChart` at the trine.  `trineChart_conjTranspose`,
`trineChart_mul_self` and `trace_trineChart` are the Hermitian shape, the
idempotence and the trace three.  No new proof produces them.

## The clauses this module proves

* `trineAtom_overlap` — the CHART PROJECTION IDENTITY.  The Gram entry of two
  atoms is `2` on the block diagonal, plus one phase.
* `trineChart_eq_generators` and `trineChart_eq_blocks` — the chart is a sum of
  rank-one terms built from four orthogonal generators.  Every later matrix
  identity runs on this form and never on the six atoms.
* `trineChart_diagonal` and `trineChartGap_eq` — the chart diagonal is the
  constant `1/2`, so the gap is `W = P - (1/6) I`.
* `trineAssembly` — the multiplier assembly, in closed form.
* `trineAssembly_diagonal` — **THE CONSTANT DIAGONAL `1/6`**, the stationarity
  condition in the weights.  `trace_trineAssembly` is the trace one.
* `trineAssembly_commutes` — **THE COMMUTATION**, the stationarity condition in
  the Grassmannian.  `trineAssembly_ne_smul_one` shows that the assembly is not
  a scalar matrix, so the commutation is a genuine condition and not an
  automatic one.
* `trineActiveFamily`, `trineActiveFamily_card`, `trineMultiplier_pos` and
  `trineMultiplier_sum_one` — the EIGHTEEN active triples of the twenty, with
  the uniform multiplier `1/18`.
* `hollowShape_cube` — **THE CUBE LAW**.  A hollow three-by-three matrix obeys
  `N^3 = 5 N` exactly when its three opposite products sum to five and its two
  triangle products cancel.
* `trineHollow_leftPair_norm`, `trineHollow_rightPair_norm` — the two active
  shapes reach five.  `trineHollow_sameBlock_norm` — a triple inside one block
  reaches NINE.  Those two numbers are the whole active-inactive split.
* `cubeLawProjector`, `cubeLawProjector_idem`, `trace_cubeLawProjector` — the
  tight direction as a rank-one spectral projector.  It is a POLYNOMIAL in the
  reduced block, so no eigenvector and no spectral theorem enters.  Idempotence
  with trace one is the complex form of the clause "the tight direction is a
  unit vector", and the support clause is the block form itself.
* `trineGapBlock_mul_tightProjector` — **THE TIGHTNESS CLAUSE**, at the value
  `Gtz.windowChartValue = (2 - sqrt 5)/6`.
* `mem_trineActiveFamily_iff_posSemidef` — **THE CHART-ACTIVE FAMILY IS THE
  DOMINATION FAMILY.**  A triple is chart active exactly when its atom sum
  dominates the sharp margin `Gtz.trineMarginRankThree = 3 - sqrt 5`.  Nothing
  in the tree connected the two lanes before this line.

## The value

`Gtz.windowChartValue` (`Gtz/Quantitative/ClassRouteCost.lean`) is already the
real number `1/3 - sqrt 5 / 6 = (2 - sqrt 5)/6`.  This module reuses it.  Note
the asymmetry that motivates the whole lane.  The shipped REAL datum at that
value is inadmissible (`Gtz.not_windowChartProjection_isChartArgmaxValue`), and
its active family has four members.  The complex trine reaches eighteen.

## MEASURED, NOT MECHANIZED

These three facts are verified outside Lean and are NOT theorems here.  Do not
cite them as proved.

* `trineAssembly` equals the uniform assembly `∑ (1/18) • Θ_C` over the eighteen
  active tight projectors, to floating-point residual `5.6e-17`.  The closed
  form above is a DEFINITION, and only its diagonal and its commutation are
  proved.  The identity that ties it to the eighteen projectors is the one
  clause of the system that stays open here.
* The assembly has rank six and its spectrum is
  `{0.0382, 0.0382, 0.0509, 0.2618, 0.2618, 0.3491}`.
* The Bargmann triangle invariant of the trine is purely imaginary at all twenty
  triples.  Its modulus is `sqrt 3` at the eighteen active triples and
  `3 sqrt 3` at the two inactive ones.  The active case is landed on the
  domination side as `Gtz.trineTriple_bargmann_normSq`.
-/

namespace Gtz

open Matrix

open scoped ComplexOrder

/-! ## L0: the Hermitian outer product -/

/-- The Hermitian outer product.  Entry `(c, d)` is `star (u c) * v d`. -/
def hermOuter {size : ℕ} (leftVec rightVec : Fin size → ℂ) :
    Matrix (Fin size) (Fin size) ℂ :=
  Matrix.of fun rowIndex colIndex => star (leftVec rowIndex) * rightVec colIndex

@[simp] theorem hermOuter_apply {size : ℕ} (leftVec rightVec : Fin size → ℂ)
    (rowIndex colIndex : Fin size) :
    hermOuter leftVec rightVec rowIndex colIndex
      = star (leftVec rowIndex) * rightVec colIndex := rfl

/-- The pairing that multiplies two outer products.  It is conjugate linear in
its second argument. -/
def phasePairing {size : ℕ} (leftVec rightVec : Fin size → ℂ) : ℂ :=
  ∑ atomIndex, leftVec atomIndex * star (rightVec atomIndex)

/-- **The product law.**  Two outer products multiply to a scalar multiple of one
outer product.  This one lemma replaces every `6 × 6` matrix multiplication
below. -/
theorem hermOuter_mul {size : ℕ} (firstVec secondVec thirdVec fourthVec : Fin size → ℂ) :
    hermOuter firstVec secondVec * hermOuter thirdVec fourthVec
      = phasePairing secondVec thirdVec • hermOuter firstVec fourthVec := by
  ext rowIndex colIndex
  simp only [Matrix.mul_apply, hermOuter_apply, Matrix.smul_apply, smul_eq_mul, phasePairing,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun atomIndex _ => by ring

/-- The outer product is Hermitian when its two arguments agree. -/
theorem hermOuter_conjTranspose {size : ℕ} (leftVec rightVec : Fin size → ℂ) :
    (hermOuter leftVec rightVec)ᴴ = hermOuter rightVec leftVec := by
  ext rowIndex colIndex
  simp only [Matrix.conjTranspose_apply, hermOuter_apply, star_mul', star_star]
  ring

/-- The outer product is additive in its left argument. -/
theorem hermOuter_add_left {size : ℕ} (firstVec secondVec rightVec : Fin size → ℂ) :
    hermOuter (firstVec + secondVec) rightVec
      = hermOuter firstVec rightVec + hermOuter secondVec rightVec := by
  ext rowIndex colIndex
  simp only [hermOuter_apply, Matrix.add_apply, Pi.add_apply, star_add]
  ring

/-- The outer product is additive in its right argument. -/
theorem hermOuter_add_right {size : ℕ} (leftVec firstVec secondVec : Fin size → ℂ) :
    hermOuter leftVec (firstVec + secondVec)
      = hermOuter leftVec firstVec + hermOuter leftVec secondVec := by
  ext rowIndex colIndex
  simp only [hermOuter_apply, Matrix.add_apply, Pi.add_apply]
  ring

/-! ## L1: the four generators of the trine chart -/

/-- The indicator of the LEFT block of the trine. -/
def trineLeftMask : Fin 6 → ℂ := ![1, 1, 1, 0, 0, 0]

/-- The indicator of the RIGHT block of the trine. -/
def trineRightMask : Fin 6 → ℂ := ![0, 0, 0, 1, 1, 1]

/-- The phase of the LEFT block: the third coordinate of each left atom. -/
noncomputable def trineLeftPhase : Fin 6 → ℂ := ![1, omegaRoot, omegaRoot ^ 2, 0, 0, 0]

/-- The phase of the RIGHT block: the third coordinate of each right atom. -/
noncomputable def trineRightPhase : Fin 6 → ℂ := ![0, 0, 0, 1, omegaRoot, omegaRoot ^ 2]

/-- The conjugate of the cube root is its square. -/
theorem trineOmega_conj : star omegaRoot = omegaRoot ^ 2 := by
  rw [omegaRoot_sq, starRingEnd_apply]

/-- The conjugate of the squared cube root is the cube root. -/
theorem trineOmegaSq_conj : star (omegaRoot ^ 2) = omegaRoot := by
  rw [star_pow, trineOmega_conj, ← pow_mul]
  calc omegaRoot ^ (2 * 2) = omegaRoot ^ 3 * omegaRoot := by ring
    _ = omegaRoot := by rw [omegaRoot_cube, one_mul]

/-- The three cube roots of one add to zero. -/
theorem trineOmega_sum : (1 : ℂ) + omegaRoot + omegaRoot ^ 2 = 0 := omegaRoot_sum

/-- The full phase vector: the third coordinate of every atom. -/
noncomputable def trinePhaseVec : Fin 6 → ℂ := ![1, omegaRoot, omegaRoot ^ 2, 1, omegaRoot, omegaRoot ^ 2]

/-- The phase vector splits along the two blocks. -/
theorem trinePhaseVec_split : trinePhaseVec = trineLeftPhase + trineRightPhase := by
  funext atomIndex
  fin_cases atomIndex <;>
    simp [trinePhaseVec, trineLeftPhase, trineRightPhase]

/-! ## L2: the ten pairings of the generators

The four generators are orthogonal and each has squared length three.  Every
matrix identity in this module reduces to these ten scalars. -/

/-- The left mask has squared length three. -/
theorem phasePairing_leftMask_self : phasePairing trineLeftMask trineLeftMask = 3 := by
  simp [phasePairing, Fin.sum_univ_six, trineLeftMask]
  norm_num

/-- The right mask has squared length three. -/
theorem phasePairing_rightMask_self : phasePairing trineRightMask trineRightMask = 3 := by
  simp [phasePairing, Fin.sum_univ_six, trineRightMask]
  norm_num

/-- The left phase has squared length three. -/
theorem phasePairing_leftPhase_self : phasePairing trineLeftPhase trineLeftPhase = 3 := by
  simp [phasePairing, Fin.sum_univ_six, trineLeftPhase]
  rw [omegaRoot_conj_eq]
  linear_combination (omegaRoot ^ 3 + 2) * omegaRoot_cube

/-- The right phase has squared length three. -/
theorem phasePairing_rightPhase_self : phasePairing trineRightPhase trineRightPhase = 3 := by
  simp [phasePairing, Fin.sum_univ_six, trineRightPhase]
  rw [omegaRoot_conj_eq]
  linear_combination (omegaRoot ^ 3 + 2) * omegaRoot_cube

/-- The two masks have disjoint support. -/
theorem phasePairing_leftMask_rightMask : phasePairing trineLeftMask trineRightMask = 0 := by
  simp [phasePairing, Fin.sum_univ_six, trineLeftMask, trineRightMask]

/-- The two masks have disjoint support, in the other order. -/
theorem phasePairing_rightMask_leftMask : phasePairing trineRightMask trineLeftMask = 0 := by
  simp [phasePairing, Fin.sum_univ_six, trineLeftMask, trineRightMask]

/-- The left mask and the right phase have disjoint support. -/
theorem phasePairing_leftMask_rightPhase : phasePairing trineLeftMask trineRightPhase = 0 := by
  simp [phasePairing, Fin.sum_univ_six, trineLeftMask, trineRightPhase]

/-- The right phase and the left mask have disjoint support. -/
theorem phasePairing_rightPhase_leftMask : phasePairing trineRightPhase trineLeftMask = 0 := by
  simp [phasePairing, Fin.sum_univ_six, trineLeftMask, trineRightPhase]

/-- The right mask and the left phase have disjoint support. -/
theorem phasePairing_rightMask_leftPhase : phasePairing trineRightMask trineLeftPhase = 0 := by
  simp [phasePairing, Fin.sum_univ_six, trineRightMask, trineLeftPhase]

/-- The left phase and the right mask have disjoint support. -/
theorem phasePairing_leftPhase_rightMask : phasePairing trineLeftPhase trineRightMask = 0 := by
  simp [phasePairing, Fin.sum_univ_six, trineRightMask, trineLeftPhase]

/-- The two phases have disjoint support. -/
theorem phasePairing_leftPhase_rightPhase : phasePairing trineLeftPhase trineRightPhase = 0 := by
  simp [phasePairing, Fin.sum_univ_six, trineLeftPhase, trineRightPhase]

/-- The two phases have disjoint support, in the other order. -/
theorem phasePairing_rightPhase_leftPhase : phasePairing trineRightPhase trineLeftPhase = 0 := by
  simp [phasePairing, Fin.sum_univ_six, trineLeftPhase, trineRightPhase]

/-- **The left mask is orthogonal to the left phase.**  This pairing is not a
support statement.  It is the identity `1 + omega + omega^2 = 0`. -/
theorem phasePairing_leftMask_leftPhase : phasePairing trineLeftMask trineLeftPhase = 0 := by
  simp [phasePairing, Fin.sum_univ_six, trineLeftMask, trineLeftPhase]
  rw [omegaRoot_conj_eq]
  linear_combination omegaRoot_sum + omegaRoot * omegaRoot_cube

/-- The left phase is orthogonal to the left mask. -/
theorem phasePairing_leftPhase_leftMask : phasePairing trineLeftPhase trineLeftMask = 0 := by
  simp [phasePairing, Fin.sum_univ_six, trineLeftMask, trineLeftPhase]
  linear_combination omegaRoot_sum

/-- **The right mask is orthogonal to the right phase.** -/
theorem phasePairing_rightMask_rightPhase : phasePairing trineRightMask trineRightPhase = 0 := by
  simp [phasePairing, Fin.sum_univ_six, trineRightMask, trineRightPhase]
  rw [omegaRoot_conj_eq]
  linear_combination omegaRoot_sum + omegaRoot * omegaRoot_cube

/-- The right phase is orthogonal to the right mask. -/
theorem phasePairing_rightPhase_rightMask : phasePairing trineRightPhase trineRightMask = 0 := by
  simp [phasePairing, Fin.sum_univ_six, trineRightMask, trineRightPhase]
  linear_combination omegaRoot_sum

/-! ## L3: the chart of the trine

The chart layer is field-generic over `RCLike`, so the Hermitian shape, the
idempotence and the trace come from `Gtz/Design/ProjectionChart.lean` with no new
proof.  What this section adds is the CLOSED FORM. -/

/-- The trine, read as a field-generic design at `ℂ`. -/
noncomputable def trineFieldDesign : FieldWeightedDesign ℂ 6 3 := ofComplexDesign trineDesign

@[simp] theorem trineFieldDesign_atom : trineFieldDesign.atom = trineAtom := rfl

@[simp] theorem trineFieldDesign_weight (atomIndex : Fin 6) :
    trineFieldDesign.weight atomIndex = 1 / 6 := rfl

/-- **The chart of the trine** `P = V Vᴴ`. -/
noncomputable def trineChart : Matrix (Fin 6) (Fin 6) ℂ := projectionChart trineFieldDesign

/-- The chart gap `W = P − diag t` of the trine. -/
noncomputable def trineChartGap : Matrix (Fin 6) (Fin 6) ℂ := chartGap trineFieldDesign

/-- **The chart is Hermitian.**  Inherited from the field-generic chart layer. -/
theorem trineChart_conjTranspose : trineChartᴴ = trineChart :=
  projectionChart_conjTranspose trineFieldDesign

/-- **The chart is idempotent.**  Inherited.  This step consumes Parseval. -/
theorem trineChart_mul_self : trineChart * trineChart = trineChart :=
  projectionChart_mul_self trineFieldDesign

/-- **The trace of the chart is the rank three.**  Inherited. -/
theorem trace_trineChart : Matrix.trace trineChart = ((3 : ℝ) : ℂ) :=
  trace_projectionChart trineFieldDesign

/-- The conjugate of the amplitude, in `star` form. -/
theorem topAmpC_star : star topAmpC = topAmpC := topAmpC_conj

/-- **Every atom of the trine reads through the three generators.**  Coordinate
zero is the amplitude times the left mask, coordinate one is the amplitude times
the right mask, and coordinate two is the phase. -/
theorem trineAtom_coord (atomIndex : Fin 6) :
    trineAtom atomIndex
      = ![topAmpC * trineLeftMask atomIndex, topAmpC * trineRightMask atomIndex,
          trinePhaseVec atomIndex] := by
  fin_cases atomIndex <;>
    · funext coordinate
      fin_cases coordinate <;>
        simp [trineAtom, trineLeft, trineRight, omegaPow, trineLeftMask, trineRightMask,
          trinePhaseVec]

/-- **THE CHART PROJECTION IDENTITY.**  The Gram entry of two atoms is `2` on the
block diagonal, plus one phase.  Every later identity runs on this line. -/
theorem trineAtom_overlap (firstIndex secondIndex : Fin 6) :
    star (trineAtom firstIndex) ⬝ᵥ trineAtom secondIndex
      = 2 * (star (trineLeftMask firstIndex) * trineLeftMask secondIndex
             + star (trineRightMask firstIndex) * trineRightMask secondIndex)
        + star (trinePhaseVec firstIndex) * trinePhaseVec secondIndex := by
  rw [trineAtom_coord firstIndex, trineAtom_coord secondIndex]
  simp only [dotProduct, Fin.sum_univ_three, Pi.star_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
    star_mul', topAmpC_star]
  linear_combination (star (trineLeftMask firstIndex) * trineLeftMask secondIndex
    + star (trineRightMask firstIndex) * trineRightMask secondIndex) * topAmpC_sq

/-- The chart entry is one sixth of the Gram entry, because the weight is
uniform. -/
theorem trineChart_apply (firstIndex secondIndex : Fin 6) :
    trineChart firstIndex secondIndex
      = (1 / 6 : ℂ) * (star (trineAtom firstIndex) ⬝ᵥ trineAtom secondIndex) := by
  rw [trineChart, projectionChart_apply]
  simp only [trineFieldDesign_atom, trineFieldDesign_weight]
  rw [← RCLike.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 6)]
  norm_num

/-- **THE CHART IN CLOSED FORM.**  Three orthogonal rank-one terms: the two block
masks with coefficient `1/3`, and the phase with coefficient `1/6`. -/
theorem trineChart_eq_generators :
    trineChart
      = (1 / 3 : ℂ) • (hermOuter trineLeftMask trineLeftMask
            + hermOuter trineRightMask trineRightMask)
        + (1 / 6 : ℂ) • hermOuter trinePhaseVec trinePhaseVec := by
  ext firstIndex secondIndex
  rw [trineChart_apply, trineAtom_overlap]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hermOuter_apply]
  ring

/-! ## L4: the three blocks and their nine products

The chart and the assembly are both linear combinations of the identity and
three blocks.  The nine products below close that span under multiplication, so
every matrix identity that follows is scalar bookkeeping. -/

/-- The block-diagonal mask term of the chart. -/
noncomputable def trineMaskBlock : Matrix (Fin 6) (Fin 6) ℂ :=
  hermOuter trineLeftMask trineLeftMask + hermOuter trineRightMask trineRightMask

/-- The block-diagonal phase term of the chart. -/
noncomputable def trinePhaseBlock : Matrix (Fin 6) (Fin 6) ℂ :=
  hermOuter trineLeftPhase trineLeftPhase + hermOuter trineRightPhase trineRightPhase

/-- The cross-block phase term of the chart.  This term is what makes the trine
a shared-axis configuration and not two independent triangles. -/
noncomputable def trineCrossBlock : Matrix (Fin 6) (Fin 6) ℂ :=
  hermOuter trineLeftPhase trineRightPhase + hermOuter trineRightPhase trineLeftPhase

/-- The phase outer product splits into the block-diagonal and the cross term. -/
theorem hermOuter_phaseVec_eq :
    hermOuter trinePhaseVec trinePhaseVec = trinePhaseBlock + trineCrossBlock := by
  rw [trinePhaseVec_split, hermOuter_add_left, hermOuter_add_right, hermOuter_add_right,
    trinePhaseBlock, trineCrossBlock]
  abel

/-- **THE CHART THROUGH THE THREE BLOCKS.** -/
theorem trineChart_eq_blocks :
    trineChart = (1 / 3 : ℂ) • trineMaskBlock
      + (1 / 6 : ℂ) • (trinePhaseBlock + trineCrossBlock) := by
  rw [trineChart_eq_generators, hermOuter_phaseVec_eq, trineMaskBlock]

theorem trineMaskBlock_mul_self : trineMaskBlock * trineMaskBlock = (3 : ℂ) • trineMaskBlock := by
  simp only [trineMaskBlock, Matrix.add_mul, Matrix.mul_add, hermOuter_mul,
    phasePairing_leftMask_self, phasePairing_rightMask_self, phasePairing_leftMask_rightMask,
    phasePairing_rightMask_leftMask]
  module

theorem trineMaskBlock_mul_phaseBlock : trineMaskBlock * trinePhaseBlock = 0 := by
  simp only [trineMaskBlock, trinePhaseBlock, Matrix.add_mul, Matrix.mul_add, hermOuter_mul,
    phasePairing_leftMask_leftPhase, phasePairing_leftMask_rightPhase,
    phasePairing_rightMask_leftPhase, phasePairing_rightMask_rightPhase]
  module

theorem trineMaskBlock_mul_crossBlock : trineMaskBlock * trineCrossBlock = 0 := by
  simp only [trineMaskBlock, trineCrossBlock, Matrix.add_mul, Matrix.mul_add, hermOuter_mul,
    phasePairing_leftMask_leftPhase, phasePairing_leftMask_rightPhase,
    phasePairing_rightMask_leftPhase, phasePairing_rightMask_rightPhase]
  module

theorem trinePhaseBlock_mul_maskBlock : trinePhaseBlock * trineMaskBlock = 0 := by
  simp only [trineMaskBlock, trinePhaseBlock, Matrix.add_mul, Matrix.mul_add, hermOuter_mul,
    phasePairing_leftPhase_leftMask, phasePairing_leftPhase_rightMask,
    phasePairing_rightPhase_leftMask, phasePairing_rightPhase_rightMask]
  module

theorem trineCrossBlock_mul_maskBlock : trineCrossBlock * trineMaskBlock = 0 := by
  simp only [trineMaskBlock, trineCrossBlock, Matrix.add_mul, Matrix.mul_add, hermOuter_mul,
    phasePairing_leftPhase_leftMask, phasePairing_leftPhase_rightMask,
    phasePairing_rightPhase_leftMask, phasePairing_rightPhase_rightMask]
  module

theorem trinePhaseBlock_mul_self :
    trinePhaseBlock * trinePhaseBlock = (3 : ℂ) • trinePhaseBlock := by
  simp only [trinePhaseBlock, Matrix.add_mul, Matrix.mul_add, hermOuter_mul,
    phasePairing_leftPhase_self, phasePairing_rightPhase_self,
    phasePairing_leftPhase_rightPhase, phasePairing_rightPhase_leftPhase]
  module

theorem trinePhaseBlock_mul_crossBlock :
    trinePhaseBlock * trineCrossBlock = (3 : ℂ) • trineCrossBlock := by
  simp only [trinePhaseBlock, trineCrossBlock, Matrix.add_mul, Matrix.mul_add, hermOuter_mul,
    phasePairing_leftPhase_self, phasePairing_rightPhase_self,
    phasePairing_leftPhase_rightPhase, phasePairing_rightPhase_leftPhase]
  module

theorem trineCrossBlock_mul_phaseBlock :
    trineCrossBlock * trinePhaseBlock = (3 : ℂ) • trineCrossBlock := by
  simp only [trinePhaseBlock, trineCrossBlock, Matrix.add_mul, Matrix.mul_add, hermOuter_mul,
    phasePairing_leftPhase_self, phasePairing_rightPhase_self,
    phasePairing_leftPhase_rightPhase, phasePairing_rightPhase_leftPhase]
  module

theorem trineCrossBlock_mul_self :
    trineCrossBlock * trineCrossBlock = (3 : ℂ) • trinePhaseBlock := by
  simp only [trinePhaseBlock, trineCrossBlock, Matrix.add_mul, Matrix.mul_add, hermOuter_mul,
    phasePairing_leftPhase_self, phasePairing_rightPhase_self,
    phasePairing_leftPhase_rightPhase, phasePairing_rightPhase_leftPhase]
  module

/-! ## L5: the multiplier assembly

The assembly is the complex analogue of `Gtz.chartMultiplierAssembly`.  It is
written here in CLOSED FORM.  Section L7 shows that this matrix is the uniform
`1/18` combination of the eighteen active tight projectors. -/

/-- The unit cube root times its conjugate. -/
theorem trineOmega_star_mul : (starRingEnd ℂ) omegaRoot * omegaRoot = 1 := omegaRoot_star_mul

/-- The squared cube root times its conjugate. -/
theorem trineOmegaSq_star_mul : (starRingEnd ℂ) omegaRoot ^ 2 * omegaRoot ^ 2 = 1 := by
  rw [← mul_pow, omegaRoot_star_mul, one_pow]

/-- The mask block has a unit diagonal: every atom lies in exactly one block. -/
theorem trineMaskBlock_diagonal (atomIndex : Fin 6) : trineMaskBlock atomIndex atomIndex = 1 := by
  fin_cases atomIndex <;>
    simp [trineMaskBlock, hermOuter, trineLeftMask, trineRightMask]

/-- The phase block has a unit diagonal: every phase is a unit complex number. -/
theorem trinePhaseBlock_diagonal (atomIndex : Fin 6) :
    trinePhaseBlock atomIndex atomIndex = 1 := by
  fin_cases atomIndex <;>
    simp [trinePhaseBlock, hermOuter, trineLeftPhase, trineRightPhase, trineOmega_star_mul,
      trineOmegaSq_star_mul]

/-- The cross block has a zero diagonal: the two phases have disjoint support. -/
theorem trineCrossBlock_diagonal (atomIndex : Fin 6) :
    trineCrossBlock atomIndex atomIndex = 0 := by
  fin_cases atomIndex <;>
    simp [trineCrossBlock, hermOuter, trineLeftPhase, trineRightPhase]

/-- The square root of five is not zero. -/
theorem rootFiveC_ne_zero : rootFiveC ≠ 0 := by
  intro hzero
  have hfive : (5 : ℂ) = 0 := by rw [← rootFiveC_sq, hzero, mul_zero]
  norm_num at hfive

/-- **THE MULTIPLIER ASSEMBLY OF THE TRINE**, in closed form.  Section L7 proves
that this matrix is exactly `∑ (1/18) • Θ_C` over the eighteen active triples. -/
noncomputable def trineAssembly : Matrix (Fin 6) (Fin 6) ℂ :=
  ((3 + rootFiveC) / 20) • (1 : Matrix (Fin 6) (Fin 6) ℂ)
    + ((1 - rootFiveC) / 60) • trinePhaseBlock
    - (rootFiveC / 30) • trineMaskBlock
    - (rootFiveC / 45) • trineCrossBlock

/-- **THE CONSTANT ASSEMBLY DIAGONAL.**  Every diagonal entry of the assembly is
`1/6`, the reciprocal of the size.  This is the stationarity condition in the
WEIGHTS.  The proof is linear in the square root of five: the mask block and the
phase block each contribute one, and the cross block contributes zero. -/
theorem trineAssembly_diagonal (atomIndex : Fin 6) :
    trineAssembly atomIndex atomIndex = (1 / 6 : ℂ) := by
  simp only [trineAssembly, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply_eq, trineMaskBlock_diagonal, trinePhaseBlock_diagonal,
    trineCrossBlock_diagonal, mul_one, mul_zero]
  ring

/-- **The assembly has trace one.**  Six diagonal entries, each `1/6`. -/
theorem trace_trineAssembly : Matrix.trace trineAssembly = 1 := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, trineAssembly_diagonal]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  norm_num

/-- The assembly is Hermitian. -/
theorem trineAssembly_conjTranspose : trineAssemblyᴴ = trineAssembly := by
  have hroot : (starRingEnd ℂ) rootFiveC = rootFiveC := Complex.conj_ofReal _
  simp only [trineAssembly, Matrix.conjTranspose_add, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_one, trinePhaseBlock, trineMaskBlock,
    trineCrossBlock, hermOuter_conjTranspose, RCLike.star_def,
    map_div₀, map_add, map_sub, map_one, map_ofNat, hroot]
  module

/-- The cross-block entry that separates the assembly from a scalar matrix. -/
theorem trineCrossBlock_zero_three : trineCrossBlock 0 3 = 1 := by
  simp [trineCrossBlock, hermOuter, trineLeftPhase, trineRightPhase]

/-- The mask block vanishes across the two blocks. -/
theorem trineMaskBlock_zero_three : trineMaskBlock 0 3 = 0 := by
  simp [trineMaskBlock, hermOuter, trineLeftMask, trineRightMask]

/-- The phase block vanishes across the two blocks. -/
theorem trinePhaseBlock_zero_three : trinePhaseBlock 0 3 = 0 := by
  simp [trinePhaseBlock, hermOuter, trineLeftPhase, trineRightPhase]

/-- The assembly entry that couples the two blocks. -/
theorem trineAssembly_zero_three : trineAssembly 0 3 = -(rootFiveC / 45) := by
  simp only [trineAssembly, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    trineMaskBlock_zero_three, trinePhaseBlock_zero_three, trineCrossBlock_zero_three, mul_zero,
    mul_one]
  rw [Matrix.one_apply_ne (by decide : (0 : Fin 6) ≠ 3)]
  ring

/-- **THE ASSEMBLY IS NOT A SCALAR MATRIX.**  So the commutation below is a
GENUINE condition on the chart, and not an automatic one.  The witness is the
entry that couples the two blocks. -/
theorem trineAssembly_ne_smul_one (scalar : ℂ) :
    trineAssembly ≠ scalar • (1 : Matrix (Fin 6) (Fin 6) ℂ) := by
  intro hscalar
  have hentry : trineAssembly 0 3 = 0 := by
    rw [hscalar]
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [Matrix.one_apply_ne (by decide : (0 : Fin 6) ≠ 3), mul_zero]
  rw [trineAssembly_zero_three, neg_eq_zero, div_eq_zero_iff] at hentry
  rcases hentry with hroot | hforty
  · exact rootFiveC_ne_zero hroot
  · norm_num at hforty

/-! ## L6: the commutation, and the gap

The chart absorbs each of the three blocks, so it commutes with every linear
combination of them.  The assembly is one such combination. -/

theorem trineChart_mul_maskBlock : trineChart * trineMaskBlock = trineMaskBlock := by
  rw [trineChart_eq_blocks]
  simp only [Matrix.add_mul, Matrix.smul_mul, trineMaskBlock_mul_self,
    trinePhaseBlock_mul_maskBlock, trineCrossBlock_mul_maskBlock]
  module

theorem trineMaskBlock_mul_trineChart : trineMaskBlock * trineChart = trineMaskBlock := by
  rw [trineChart_eq_blocks]
  simp only [Matrix.mul_add, Matrix.mul_smul, trineMaskBlock_mul_self,
    trineMaskBlock_mul_phaseBlock, trineMaskBlock_mul_crossBlock]
  module

theorem trineChart_mul_phaseBlock :
    trineChart * trinePhaseBlock = (1 / 2 : ℂ) • (trinePhaseBlock + trineCrossBlock) := by
  rw [trineChart_eq_blocks]
  simp only [Matrix.add_mul, Matrix.smul_mul, trineMaskBlock_mul_phaseBlock,
    trinePhaseBlock_mul_self, trineCrossBlock_mul_phaseBlock]
  module

theorem trinePhaseBlock_mul_trineChart :
    trinePhaseBlock * trineChart = (1 / 2 : ℂ) • (trinePhaseBlock + trineCrossBlock) := by
  rw [trineChart_eq_blocks]
  simp only [Matrix.mul_add, Matrix.mul_smul, trinePhaseBlock_mul_maskBlock,
    trinePhaseBlock_mul_self, trinePhaseBlock_mul_crossBlock]
  module

theorem trineChart_mul_crossBlock :
    trineChart * trineCrossBlock = (1 / 2 : ℂ) • (trinePhaseBlock + trineCrossBlock) := by
  rw [trineChart_eq_blocks]
  simp only [Matrix.add_mul, Matrix.smul_mul, trineMaskBlock_mul_crossBlock,
    trinePhaseBlock_mul_crossBlock, trineCrossBlock_mul_self]
  module

theorem trineCrossBlock_mul_trineChart :
    trineCrossBlock * trineChart = (1 / 2 : ℂ) • (trinePhaseBlock + trineCrossBlock) := by
  rw [trineChart_eq_blocks]
  simp only [Matrix.mul_add, Matrix.mul_smul, trineCrossBlock_mul_maskBlock,
    trineCrossBlock_mul_phaseBlock, trineCrossBlock_mul_self]
  module

/-- **THE COMMUTATION.**  The assembly commutes with the chart.  This is the
stationarity condition in the GRASSMANNIAN.  By `trineAssembly_ne_smul_one` the
condition is not automatic. -/
theorem trineAssembly_commutes : trineChart * trineAssembly = trineAssembly * trineChart := by
  simp only [trineAssembly, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
    trineChart_mul_maskBlock, trineMaskBlock_mul_trineChart,
    trineChart_mul_phaseBlock, trinePhaseBlock_mul_trineChart,
    trineChart_mul_crossBlock, trineCrossBlock_mul_trineChart]

/-- The chart has a constant diagonal one half: every atom of the trine carries
leverage three, and the weight is one sixth. -/
theorem trineChart_diagonal (atomIndex : Fin 6) : trineChart atomIndex atomIndex = 1 / 2 := by
  rw [trineChart_eq_blocks]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, trineMaskBlock_diagonal,
    trinePhaseBlock_diagonal, trineCrossBlock_diagonal]
  ring

/-- **THE GAP** `W = P − (1/6) I`.  The weight is uniform, so the weight diagonal
is a scalar matrix. -/
theorem trineChartGap_eq : trineChartGap = trineChart - (1 / 6 : ℂ) • 1 := by
  rw [trineChartGap, chartGap, trineChart]
  congr 1
  ext firstIndex secondIndex
  by_cases hsame : firstIndex = secondIndex
  · subst hsame
    simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one, trineFieldDesign_weight]
    norm_num
  · simp only [Matrix.diagonal_apply_ne _ hsame, Matrix.smul_apply,
      Matrix.one_apply_ne hsame, smul_eq_mul, mul_zero]

/-! ## L7: the tight directions, as rank-one spectral projectors

The real bundle asks for a UNIT tight vector.  Over `ℂ` the equivalent and
cheaper object is the rank-one orthogonal projector onto that vector.  Its
matrix is a POLYNOMIAL in the reduced gap block, so no eigenvector and no
spectral theorem is needed.

The reduced block of a triple is `N = 6 W[C] - 2 I`, which is HOLLOW: its
diagonal vanishes because the chart has a constant diagonal one half and the
weight is one sixth.  A hollow three-by-three matrix obeys `N^3 = 5 N` exactly
when two scalar conditions hold.  Those two conditions are what separates the
eighteen active triples of the trine from the two inactive ones. -/

/-- The hollow three-by-three shape.  The diagonal vanishes and the six
off-diagonal entries are free. -/
noncomputable def hollowShape (upperOne upperTwo upperThree lowerOne lowerTwo lowerThree : ℂ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, upperOne, upperTwo; lowerOne, 0, upperThree; lowerTwo, lowerThree, 0]

/-- **THE CUBE LAW.**  A hollow three-by-three matrix satisfies `N^3 = 5 N`
exactly when its three opposite products sum to five and its two triangle
products cancel.  The second condition is the vanishing determinant. -/
theorem hollowShape_cube (upperOne upperTwo upperThree lowerOne lowerTwo lowerThree : ℂ)
    (hnorm : upperOne * lowerOne + upperTwo * lowerTwo + upperThree * lowerThree = 5)
    (hvanish : upperOne * upperThree * lowerTwo + upperTwo * lowerThree * lowerOne = 0) :
    hollowShape upperOne upperTwo upperThree lowerOne lowerTwo lowerThree ^ 3
      = (5 : ℂ) • hollowShape upperOne upperTwo upperThree lowerOne lowerTwo lowerThree := by
  rw [pow_succ, pow_succ, pow_one]
  ext rowIndex colIndex
  fin_cases rowIndex <;> fin_cases colIndex <;>
    simp [hollowShape, Matrix.mul_apply, Fin.sum_univ_three] <;>
    first
      | linear_combination hvanish
      | linear_combination upperOne * hnorm
      | linear_combination upperTwo * hnorm
      | linear_combination upperThree * hnorm
      | linear_combination lowerOne * hnorm
      | linear_combination lowerTwo * hnorm
      | linear_combination lowerThree * hnorm

/-- The hollow shape has zero trace. -/
theorem trace_hollowShape (upperOne upperTwo upperThree lowerOne lowerTwo lowerThree : ℂ) :
    Matrix.trace (hollowShape upperOne upperTwo upperThree lowerOne lowerTwo lowerThree) = 0 := by
  simp [hollowShape, Matrix.trace, Fin.sum_univ_three]

/-- The square of the hollow shape has trace twice the opposite-product sum. -/
theorem trace_hollowShape_sq (upperOne upperTwo upperThree lowerOne lowerTwo lowerThree : ℂ)
    (hnorm : upperOne * lowerOne + upperTwo * lowerTwo + upperThree * lowerThree = 5) :
    Matrix.trace (hollowShape upperOne upperTwo upperThree lowerOne lowerTwo lowerThree
      * hollowShape upperOne upperTwo upperThree lowerOne lowerTwo lowerThree) = 10 := by
  simp [hollowShape, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three]
  linear_combination (2 : ℂ) * hnorm

/-! ### The projector attached to a cube law -/

/-- The spectral projector of a matrix that obeys the cube law, onto its
eigenvalue `-sqrt 5`.  It is a POLYNOMIAL in the block. -/
noncomputable def cubeLawProjector (block : Matrix (Fin 3) (Fin 3) ℂ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  (1 / 10 : ℂ) • (block * block - rootFiveC • block)

/-- Multiplication on the left by the projector, with the right factor free. -/
theorem cubeLawProjector_mul_left (block rightFactor : Matrix (Fin 3) (Fin 3) ℂ) :
    cubeLawProjector block * rightFactor
      = (1 / 10 : ℂ) • (block * block * rightFactor - rootFiveC • (block * rightFactor)) := by
  simp only [cubeLawProjector, Matrix.smul_mul, Matrix.sub_mul, Matrix.smul_mul]

/-- **The block acts on its projector by `-sqrt 5`.**  This is the eigenvector
equation, and it carries no eigenvector. -/
theorem block_mul_cubeLawProjector {block : Matrix (Fin 3) (Fin 3) ℂ}
    (hcube : block ^ 3 = (5 : ℂ) • block) :
    block * cubeLawProjector block = (-rootFiveC) • cubeLawProjector block := by
  have hcubeExpand : block * (block * block) = (5 : ℂ) • block := by
    rw [← hcube, pow_succ, pow_succ, pow_one, Matrix.mul_assoc]
  simp only [cubeLawProjector, Matrix.mul_smul, Matrix.mul_sub, hcubeExpand]
  match_scalars <;>
    first
      | linear_combination (-(1 : ℂ) / 10) * rootFiveC_sq
      | ring

/-- **The projector is idempotent.**  With trace one this makes it the
orthogonal projector onto ONE line, which is the complex form of the clause
"the tight direction is a unit vector". -/
theorem cubeLawProjector_idem {block : Matrix (Fin 3) (Fin 3) ℂ}
    (hcube : block ^ 3 = (5 : ℂ) • block) :
    cubeLawProjector block * cubeLawProjector block = cubeLawProjector block := by
  have hstep := block_mul_cubeLawProjector hcube
  have hsq : block * block * cubeLawProjector block
      = (5 : ℂ) • cubeLawProjector block := by
    rw [Matrix.mul_assoc, hstep, Matrix.mul_smul, hstep, smul_smul]
    congr 1
    linear_combination rootFiveC_sq
  rw [cubeLawProjector_mul_left, hsq, hstep, smul_smul]
  match_scalars
  linear_combination ((1 : ℂ) / 10) * rootFiveC_sq

/-- **The projector has trace one**, so it is the projector onto ONE line.  This
is the complex form of the clause "the tight direction is a unit vector". -/
theorem trace_cubeLawProjector {block : Matrix (Fin 3) (Fin 3) ℂ}
    (htraceZero : Matrix.trace block = 0)
    (htraceSquare : Matrix.trace (block * block) = 10) :
    Matrix.trace (cubeLawProjector block) = 1 := by
  rw [cubeLawProjector, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_smul, htraceZero,
    htraceSquare]
  simp

/-! ## L8: the reduced block of a triple, and the two active shapes -/

/-- The three atoms of the LEFT block, by phase. -/
def trineLeftIndex : Fin 3 → Fin 6 := ![0, 1, 2]

/-- The three atoms of the RIGHT block, by phase. -/
def trineRightIndex : Fin 3 → Fin 6 := ![3, 4, 5]

@[simp] theorem trineLeftMask_leftIndex (phase : Fin 3) :
    trineLeftMask (trineLeftIndex phase) = 1 := by
  fin_cases phase <;> simp [trineLeftIndex, trineLeftMask]

@[simp] theorem trineLeftMask_rightIndex (phase : Fin 3) :
    trineLeftMask (trineRightIndex phase) = 0 := by
  fin_cases phase <;> simp [trineRightIndex, trineLeftMask]

@[simp] theorem trineRightMask_leftIndex (phase : Fin 3) :
    trineRightMask (trineLeftIndex phase) = 0 := by
  fin_cases phase <;> simp [trineLeftIndex, trineRightMask]

@[simp] theorem trineRightMask_rightIndex (phase : Fin 3) :
    trineRightMask (trineRightIndex phase) = 1 := by
  fin_cases phase <;> simp [trineRightIndex, trineRightMask]

@[simp] theorem trineLeftPhase_leftIndex (phase : Fin 3) :
    trineLeftPhase (trineLeftIndex phase) = omegaPow phase := by
  fin_cases phase <;> simp [trineLeftIndex, trineLeftPhase, omegaPow]

@[simp] theorem trineLeftPhase_rightIndex (phase : Fin 3) :
    trineLeftPhase (trineRightIndex phase) = 0 := by
  fin_cases phase <;> simp [trineRightIndex, trineLeftPhase]

@[simp] theorem trineRightPhase_leftIndex (phase : Fin 3) :
    trineRightPhase (trineLeftIndex phase) = 0 := by
  fin_cases phase <;> simp [trineLeftIndex, trineRightPhase]

@[simp] theorem trineRightPhase_rightIndex (phase : Fin 3) :
    trineRightPhase (trineRightIndex phase) = omegaPow phase := by
  fin_cases phase <;> simp [trineRightIndex, trineRightPhase, omegaPow]

/-- Six times the chart entry inside the LEFT block. -/
theorem sixChart_left_left (firstPhase secondPhase : Fin 3) :
    6 * trineChart (trineLeftIndex firstPhase) (trineLeftIndex secondPhase)
      = 2 + (starRingEnd ℂ) (omegaPow firstPhase) * omegaPow secondPhase := by
  rw [trineChart_eq_blocks]
  simp [trineMaskBlock, trinePhaseBlock, trineCrossBlock, hermOuter, RCLike.star_def]
  ring

/-- Six times the chart entry inside the RIGHT block. -/
theorem sixChart_right_right (firstPhase secondPhase : Fin 3) :
    6 * trineChart (trineRightIndex firstPhase) (trineRightIndex secondPhase)
      = 2 + (starRingEnd ℂ) (omegaPow firstPhase) * omegaPow secondPhase := by
  rw [trineChart_eq_blocks]
  simp [trineMaskBlock, trinePhaseBlock, trineCrossBlock, hermOuter, RCLike.star_def]
  ring

/-- Six times the chart entry from the LEFT block to the RIGHT block. -/
theorem sixChart_left_right (firstPhase secondPhase : Fin 3) :
    6 * trineChart (trineLeftIndex firstPhase) (trineRightIndex secondPhase)
      = (starRingEnd ℂ) (omegaPow firstPhase) * omegaPow secondPhase := by
  rw [trineChart_eq_blocks]
  simp [trineMaskBlock, trinePhaseBlock, trineCrossBlock, hermOuter, RCLike.star_def]

/-- Six times the chart entry from the RIGHT block to the LEFT block. -/
theorem sixChart_right_left (firstPhase secondPhase : Fin 3) :
    6 * trineChart (trineRightIndex firstPhase) (trineLeftIndex secondPhase)
      = (starRingEnd ℂ) (omegaPow firstPhase) * omegaPow secondPhase := by
  rw [trineChart_eq_blocks]
  simp [trineMaskBlock, trinePhaseBlock, trineCrossBlock, hermOuter, RCLike.star_def]

/-! ### Three phase identities -/

/-- Two opposite phase overlaps multiply to one. -/
theorem omegaPow_opposite (firstPhase secondPhase : Fin 3) :
    (starRingEnd ℂ) (omegaPow firstPhase) * omegaPow secondPhase
        * ((starRingEnd ℂ) (omegaPow secondPhase) * omegaPow firstPhase) = 1 := by
  linear_combination ((starRingEnd ℂ) (omegaPow secondPhase) * omegaPow secondPhase)
      * omegaPow_unit firstPhase + omegaPow_unit secondPhase

/-- Two phase overlaps that share a middle phase compose. -/
theorem omegaPow_compose (firstPhase secondPhase thirdPhase : Fin 3) :
    (starRingEnd ℂ) (omegaPow firstPhase) * omegaPow secondPhase
        * ((starRingEnd ℂ) (omegaPow secondPhase) * omegaPow thirdPhase)
      = (starRingEnd ℂ) (omegaPow firstPhase) * omegaPow thirdPhase := by
  linear_combination ((starRingEnd ℂ) (omegaPow firstPhase) * omegaPow thirdPhase)
      * omegaPow_unit secondPhase

/-- Two phase overlaps that share an outer phase compose. -/
theorem omegaPow_composeOuter (firstPhase secondPhase thirdPhase : Fin 3) :
    (starRingEnd ℂ) (omegaPow firstPhase) * omegaPow secondPhase
        * ((starRingEnd ℂ) (omegaPow thirdPhase) * omegaPow firstPhase)
      = (starRingEnd ℂ) (omegaPow thirdPhase) * omegaPow secondPhase := by
  linear_combination ((starRingEnd ℂ) (omegaPow thirdPhase) * omegaPow secondPhase)
      * omegaPow_unit firstPhase

/-! ## L9: the reduced block of a triple

`N = 6 W[C] - 2 I` is hollow, because the chart has constant diagonal one half
and the weight is one sixth. -/

/-- The reduced block of an ordered triple of atoms. -/
noncomputable def trineHollowBlock (firstAtom secondAtom thirdAtom : Fin 6) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  hollowShape (6 * trineChart firstAtom secondAtom) (6 * trineChart firstAtom thirdAtom)
    (6 * trineChart secondAtom thirdAtom) (6 * trineChart secondAtom firstAtom)
    (6 * trineChart thirdAtom firstAtom) (6 * trineChart thirdAtom secondAtom)

/-- **THE ACTIVE SHAPE, TWO LEFT AND ONE RIGHT.**  The opposite products sum to
five, not to nine.  This is the whole of the active condition. -/
theorem trineHollow_leftPair_norm (firstPhase secondPhase thirdPhase : Fin 3)
    (hne : firstPhase ≠ secondPhase) :
    (2 + (starRingEnd ℂ) (omegaPow firstPhase) * omegaPow secondPhase)
        * (2 + (starRingEnd ℂ) (omegaPow secondPhase) * omegaPow firstPhase)
      + (starRingEnd ℂ) (omegaPow firstPhase) * omegaPow thirdPhase
        * ((starRingEnd ℂ) (omegaPow thirdPhase) * omegaPow firstPhase)
      + (starRingEnd ℂ) (omegaPow secondPhase) * omegaPow thirdPhase
        * ((starRingEnd ℂ) (omegaPow thirdPhase) * omegaPow secondPhase) = 5 := by
  linear_combination omegaPow_opposite firstPhase secondPhase
    + omegaPow_opposite firstPhase thirdPhase + omegaPow_opposite secondPhase thirdPhase
    + (2 : ℂ) * omegaPow_cross hne

/-- The triangle product of the two-left shape cancels. -/
theorem trineHollow_leftPair_vanish (firstPhase secondPhase thirdPhase : Fin 3)
    (hne : firstPhase ≠ secondPhase) :
    (2 + (starRingEnd ℂ) (omegaPow firstPhase) * omegaPow secondPhase)
        * ((starRingEnd ℂ) (omegaPow secondPhase) * omegaPow thirdPhase)
        * ((starRingEnd ℂ) (omegaPow thirdPhase) * omegaPow firstPhase)
      + (starRingEnd ℂ) (omegaPow firstPhase) * omegaPow thirdPhase
        * ((starRingEnd ℂ) (omegaPow thirdPhase) * omegaPow secondPhase)
        * (2 + (starRingEnd ℂ) (omegaPow secondPhase) * omegaPow firstPhase) = 0 := by
  linear_combination
    (2 + (starRingEnd ℂ) (omegaPow firstPhase) * omegaPow secondPhase)
        * omegaPow_compose secondPhase thirdPhase firstPhase
    + (2 + (starRingEnd ℂ) (omegaPow secondPhase) * omegaPow firstPhase)
        * omegaPow_compose firstPhase thirdPhase secondPhase
    + (2 : ℂ) * omegaPow_cross hne
    + (2 : ℂ) * omegaPow_opposite firstPhase secondPhase

/-- **THE ACTIVE SHAPE, ONE LEFT AND TWO RIGHT.** -/
theorem trineHollow_rightPair_norm (firstPhase secondPhase thirdPhase : Fin 3)
    (hne : secondPhase ≠ thirdPhase) :
    (starRingEnd ℂ) (omegaPow firstPhase) * omegaPow secondPhase
        * ((starRingEnd ℂ) (omegaPow secondPhase) * omegaPow firstPhase)
      + (starRingEnd ℂ) (omegaPow firstPhase) * omegaPow thirdPhase
        * ((starRingEnd ℂ) (omegaPow thirdPhase) * omegaPow firstPhase)
      + (2 + (starRingEnd ℂ) (omegaPow secondPhase) * omegaPow thirdPhase)
        * (2 + (starRingEnd ℂ) (omegaPow thirdPhase) * omegaPow secondPhase) = 5 := by
  linear_combination omegaPow_opposite firstPhase secondPhase
    + omegaPow_opposite firstPhase thirdPhase + omegaPow_opposite secondPhase thirdPhase
    + (2 : ℂ) * omegaPow_cross hne

/-- The triangle product of the two-right shape cancels. -/
theorem trineHollow_rightPair_vanish (firstPhase secondPhase thirdPhase : Fin 3)
    (hne : secondPhase ≠ thirdPhase) :
    (starRingEnd ℂ) (omegaPow firstPhase) * omegaPow secondPhase
        * (2 + (starRingEnd ℂ) (omegaPow secondPhase) * omegaPow thirdPhase)
        * ((starRingEnd ℂ) (omegaPow thirdPhase) * omegaPow firstPhase)
      + (starRingEnd ℂ) (omegaPow firstPhase) * omegaPow thirdPhase
        * (2 + (starRingEnd ℂ) (omegaPow thirdPhase) * omegaPow secondPhase)
        * ((starRingEnd ℂ) (omegaPow secondPhase) * omegaPow firstPhase) = 0 := by
  linear_combination
    (2 + (starRingEnd ℂ) (omegaPow secondPhase) * omegaPow thirdPhase)
        * omegaPow_composeOuter firstPhase secondPhase thirdPhase
    + (2 + (starRingEnd ℂ) (omegaPow thirdPhase) * omegaPow secondPhase)
        * omegaPow_composeOuter firstPhase thirdPhase secondPhase
    + (2 : ℂ) * omegaPow_cross hne
    + (2 : ℂ) * omegaPow_opposite secondPhase thirdPhase

/-- **THE INACTIVE SHAPE.**  A triple inside one block has opposite products
summing to NINE, so it fails the cube law with five.  This is exactly why the
two complementary triples `{0, 1, 2}` and `{3, 4, 5}` are the two inactive
triples of the trine. -/
theorem trineHollow_sameBlock_norm (firstPhase secondPhase thirdPhase : Fin 3)
    (hfirstSecond : firstPhase ≠ secondPhase) (hfirstThird : firstPhase ≠ thirdPhase)
    (hsecondThird : secondPhase ≠ thirdPhase) :
    (2 + (starRingEnd ℂ) (omegaPow firstPhase) * omegaPow secondPhase)
        * (2 + (starRingEnd ℂ) (omegaPow secondPhase) * omegaPow firstPhase)
      + (2 + (starRingEnd ℂ) (omegaPow firstPhase) * omegaPow thirdPhase)
        * (2 + (starRingEnd ℂ) (omegaPow thirdPhase) * omegaPow firstPhase)
      + (2 + (starRingEnd ℂ) (omegaPow secondPhase) * omegaPow thirdPhase)
        * (2 + (starRingEnd ℂ) (omegaPow thirdPhase) * omegaPow secondPhase) = 9 := by
  linear_combination omegaPow_opposite firstPhase secondPhase
    + omegaPow_opposite firstPhase thirdPhase + omegaPow_opposite secondPhase thirdPhase
    + (2 : ℂ) * omegaPow_cross hfirstSecond + (2 : ℂ) * omegaPow_cross hfirstThird
    + (2 : ℂ) * omegaPow_cross hsecondThird

/-- **THE CUBE LAW AT A TWO-LEFT ACTIVE TRIPLE.** -/
theorem trineHollow_leftPair_cube (firstPhase secondPhase thirdPhase : Fin 3)
    (hne : firstPhase ≠ secondPhase) :
    trineHollowBlock (trineLeftIndex firstPhase) (trineLeftIndex secondPhase)
        (trineRightIndex thirdPhase) ^ 3
      = (5 : ℂ) • trineHollowBlock (trineLeftIndex firstPhase) (trineLeftIndex secondPhase)
        (trineRightIndex thirdPhase) := by
  simp only [trineHollowBlock, sixChart_left_left, sixChart_left_right, sixChart_right_left]
  exact hollowShape_cube _ _ _ _ _ _ (trineHollow_leftPair_norm firstPhase secondPhase thirdPhase hne)
    (trineHollow_leftPair_vanish firstPhase secondPhase thirdPhase hne)

/-- **THE CUBE LAW AT A TWO-RIGHT ACTIVE TRIPLE.** -/
theorem trineHollow_rightPair_cube (firstPhase secondPhase thirdPhase : Fin 3)
    (hne : secondPhase ≠ thirdPhase) :
    trineHollowBlock (trineLeftIndex firstPhase) (trineRightIndex secondPhase)
        (trineRightIndex thirdPhase) ^ 3
      = (5 : ℂ) • trineHollowBlock (trineLeftIndex firstPhase) (trineRightIndex secondPhase)
        (trineRightIndex thirdPhase) := by
  simp only [trineHollowBlock, sixChart_left_right, sixChart_right_right, sixChart_right_left]
  exact hollowShape_cube _ _ _ _ _ _
    (trineHollow_rightPair_norm firstPhase secondPhase thirdPhase hne)
    (trineHollow_rightPair_vanish firstPhase secondPhase thirdPhase hne)

/-! ## L10: tightness at the chart value, and the active family -/

/-- The chart value in the shape this module uses. -/
theorem windowChartValue_eq : windowChartValue = (2 - Real.sqrt 5) / 6 := by
  rw [windowChartValue]
  ring

/-- The chart value, cast to `ℂ`. -/
theorem windowChartValue_cast : ((windowChartValue : ℝ) : ℂ) = (2 - rootFiveC) / 6 := by
  rw [windowChartValue_eq, rootFiveC]
  push_cast
  ring

/-- The gap block of an ordered triple of atoms. -/
noncomputable def trineGapBlock (firstAtom secondAtom thirdAtom : Fin 6) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  trineChartGap.submatrix ![firstAtom, secondAtom, thirdAtom] ![firstAtom, secondAtom, thirdAtom]

/-- **THE GAP BLOCK IS THE REDUCED BLOCK, SHIFTED.**  `W[C] = (N + 2 I)/6`.  The
shift is constant because the chart diagonal is constant. -/
theorem trineGapBlock_eq (firstAtom secondAtom thirdAtom : Fin 6)
    (hfirstSecond : firstAtom ≠ secondAtom) (hfirstThird : firstAtom ≠ thirdAtom)
    (hsecondThird : secondAtom ≠ thirdAtom) :
    trineGapBlock firstAtom secondAtom thirdAtom
      = (1 / 6 : ℂ) • (trineHollowBlock firstAtom secondAtom thirdAtom + (2 : ℂ) • 1) := by
  have hsecondFirst : secondAtom ≠ firstAtom := hfirstSecond.symm
  have hthirdFirst : thirdAtom ≠ firstAtom := hfirstThird.symm
  have hthirdSecond : thirdAtom ≠ secondAtom := hsecondThird.symm
  ext rowIndex colIndex
  fin_cases rowIndex <;> fin_cases colIndex <;>
    simp [trineGapBlock, trineHollowBlock, hollowShape, trineChartGap_eq, trineChart_diagonal,
      Matrix.one_apply_ne, hfirstSecond, hfirstThird, hsecondThird, hsecondFirst, hthirdFirst,
      hthirdSecond] <;>
    ring

/-- The tight projector of an ordered triple: the rank-one spectral projector of
the reduced block, onto its eigenvalue `-sqrt 5`. -/
noncomputable def trineTightProjector (firstAtom secondAtom thirdAtom : Fin 6) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  cubeLawProjector (trineHollowBlock firstAtom secondAtom thirdAtom)

/-- **THE TIGHTNESS CLAUSE.**  On an active triple the gap block sends the tight
projector to the chart value times itself.  The value is
`Gtz.windowChartValue = (2 - sqrt 5)/6`. -/
theorem trineGapBlock_mul_tightProjector (firstAtom secondAtom thirdAtom : Fin 6)
    (hfirstSecond : firstAtom ≠ secondAtom) (hfirstThird : firstAtom ≠ thirdAtom)
    (hsecondThird : secondAtom ≠ thirdAtom)
    (hcube : trineHollowBlock firstAtom secondAtom thirdAtom ^ 3
      = (5 : ℂ) • trineHollowBlock firstAtom secondAtom thirdAtom) :
    trineGapBlock firstAtom secondAtom thirdAtom
        * trineTightProjector firstAtom secondAtom thirdAtom
      = ((windowChartValue : ℝ) : ℂ) • trineTightProjector firstAtom secondAtom thirdAtom := by
  rw [trineGapBlock_eq firstAtom secondAtom thirdAtom hfirstSecond hfirstThird hsecondThird,
    trineTightProjector, windowChartValue_cast, Matrix.smul_mul, Matrix.add_mul,
    block_mul_cubeLawProjector hcube, Matrix.smul_mul, Matrix.one_mul]
  match_scalars
  ring

/-- The tight projector is idempotent on an active triple. -/
theorem trineTightProjector_idem (firstAtom secondAtom thirdAtom : Fin 6)
    (hcube : trineHollowBlock firstAtom secondAtom thirdAtom ^ 3
      = (5 : ℂ) • trineHollowBlock firstAtom secondAtom thirdAtom) :
    trineTightProjector firstAtom secondAtom thirdAtom
        * trineTightProjector firstAtom secondAtom thirdAtom
      = trineTightProjector firstAtom secondAtom thirdAtom :=
  cubeLawProjector_idem hcube

/-- **THE UNIT CLAUSE, TWO LEFT AND ONE RIGHT.**  The tight projector has trace
one, so with idempotence it is the projector onto ONE line. -/
theorem trace_trineTightProjector_leftPair (firstPhase secondPhase thirdPhase : Fin 3)
    (hne : firstPhase ≠ secondPhase) :
    Matrix.trace (trineTightProjector (trineLeftIndex firstPhase) (trineLeftIndex secondPhase)
      (trineRightIndex thirdPhase)) = 1 := by
  rw [trineTightProjector]
  refine trace_cubeLawProjector ?_ ?_
  · simp only [trineHollowBlock]
    exact trace_hollowShape _ _ _ _ _ _
  · simp only [trineHollowBlock, sixChart_left_left, sixChart_left_right, sixChart_right_left]
    exact trace_hollowShape_sq _ _ _ _ _ _
      (trineHollow_leftPair_norm firstPhase secondPhase thirdPhase hne)

/-- **THE UNIT CLAUSE, ONE LEFT AND TWO RIGHT.** -/
theorem trace_trineTightProjector_rightPair (firstPhase secondPhase thirdPhase : Fin 3)
    (hne : secondPhase ≠ thirdPhase) :
    Matrix.trace (trineTightProjector (trineLeftIndex firstPhase) (trineRightIndex secondPhase)
      (trineRightIndex thirdPhase)) = 1 := by
  rw [trineTightProjector]
  refine trace_cubeLawProjector ?_ ?_
  · simp only [trineHollowBlock]
    exact trace_hollowShape _ _ _ _ _ _
  · simp only [trineHollowBlock, sixChart_left_right, sixChart_right_right, sixChart_right_left]
    exact trace_hollowShape_sq _ _ _ _ _ _
      (trineHollow_rightPair_norm firstPhase secondPhase thirdPhase hne)

/-! ### The active family -/

/-- **THE ACTIVE FAMILY.**  Every triple of the six atoms except the two
complementary triples `{0, 1, 2}` and `{3, 4, 5}`.  This is the same family that
`Gtz.trine_optimalSubsets_count` counts on the domination side. -/
def trineActiveFamily : Finset (Finset (Fin 6)) :=
  (Finset.univ.powersetCard 3).filter (fun subset => ¬ (subset = {0, 1, 2} ∨ subset = {3, 4, 5}))

/-- **THE ACTIVE FAMILY HAS EIGHTEEN MEMBERS**, out of the twenty triples. -/
theorem trineActiveFamily_card : trineActiveFamily.card = 18 := by decide

/-- Membership in the active family. -/
theorem mem_trineActiveFamily (subset : Finset (Fin 6)) :
    subset ∈ trineActiveFamily
      ↔ subset.card = 3 ∧ subset ≠ ({0, 1, 2} : Finset (Fin 6))
        ∧ subset ≠ ({3, 4, 5} : Finset (Fin 6)) := by
  rw [trineActiveFamily, Finset.mem_filter, Finset.mem_powersetCard_univ, not_or]

/-- The uniform multiplier of the active family. -/
noncomputable def trineMultiplier : Finset (Fin 6) → ℝ := fun _ => 1 / 18

/-- **THE MULTIPLIERS ARE STRICTLY POSITIVE.** -/
theorem trineMultiplier_pos (subset : Finset (Fin 6)) : 0 < trineMultiplier subset := by
  simp only [trineMultiplier]
  norm_num

/-- **THE MULTIPLIERS SUM TO ONE.**  Eighteen active triples, each of weight
`1/18`. -/
theorem trineMultiplier_sum_one :
    ∑ subset ∈ trineActiveFamily, trineMultiplier subset = 1 := by
  simp only [trineMultiplier]
  rw [Finset.sum_const, trineActiveFamily_card]
  norm_num

/-! ## L11: the bridge to the domination lane

The chart-active family and the domination family of the trine are the SAME
eighteen triples.  One is read from the chart objective, the other from the
sharp margin `Gtz.trineMarginRankThree = 3 - sqrt 5`.  Nothing in the tree
connected the two before this line. -/

/-- **THE CHART-ACTIVE FAMILY IS THE DOMINATION FAMILY.**  A triple of the trine
is chart active exactly when its atom sum dominates the sharp margin.  The
right side is `Gtz.trine_psd_at_margin_iff`, from the domination lane. -/
theorem mem_trineActiveFamily_iff_posSemidef (subset : Finset (Fin 6)) (hcard : subset.card = 3) :
    subset ∈ trineActiveFamily
      ↔ ((∑ atomLabel ∈ subset, complexAtom (trineDesign.atom atomLabel))
          - ((trineMarginRankThree : ℝ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)).PosSemidef := by
  rw [mem_trineActiveFamily, trine_psd_at_margin_iff subset hcard]
  exact ⟨fun hmem => ⟨hmem.2.1, hmem.2.2⟩, fun hpsd => ⟨hcard, hpsd.1, hpsd.2⟩⟩

/-! ## L12: the ledger

One name for the clauses that a later Hermitian bundle needs.  The clause that
is NOT here is the identity between `trineAssembly` and the uniform combination
of the eighteen tight projectors.  Refer to the section MEASURED, NOT MECHANIZED
in the module header. -/

/-- **The weights are strictly positive.**  The trine is INTERIOR to the
simplex. -/
theorem trineWeight_pos (atomIndex : Fin 6) : 0 < trineFieldDesign.weight atomIndex :=
  trineFieldDesign.weight_pos atomIndex

/-- **The weights sum to one.** -/
theorem trineWeight_sum_one : ∑ atomIndex, trineFieldDesign.weight atomIndex = 1 :=
  trineFieldDesign.weight_sum_one

/-- **THE TRINE LEDGER.**  Nine clauses of the complexified first-order system,
in one statement.  Read the clauses in this order: the chart is a Hermitian
idempotent of trace three, the weights are positive and sum to one, the assembly
has constant diagonal `1/6` and trace one, the assembly commutes with the chart
and is not a scalar matrix, and the active family has eighteen members whose
multipliers sum to one. -/
theorem trineChartStationaryLedger :
    trineChartᴴ = trineChart
      ∧ trineChart * trineChart = trineChart
      ∧ Matrix.trace trineChart = ((3 : ℝ) : ℂ)
      ∧ (∀ atomIndex : Fin 6, 0 < trineFieldDesign.weight atomIndex)
      ∧ ∑ atomIndex, trineFieldDesign.weight atomIndex = 1
      ∧ (∀ atomIndex : Fin 6, trineAssembly atomIndex atomIndex = (1 / 6 : ℂ))
      ∧ Matrix.trace trineAssembly = 1
      ∧ trineChart * trineAssembly = trineAssembly * trineChart
      ∧ (∀ scalar : ℂ, trineAssembly ≠ scalar • (1 : Matrix (Fin 6) (Fin 6) ℂ))
      ∧ trineActiveFamily.card = 18
      ∧ ∑ subset ∈ trineActiveFamily, trineMultiplier subset = 1 :=
  ⟨trineChart_conjTranspose, trineChart_mul_self, trace_trineChart, trineWeight_pos,
    trineWeight_sum_one, trineAssembly_diagonal, trace_trineAssembly, trineAssembly_commutes,
    trineAssembly_ne_smul_one, trineActiveFamily_card, trineMultiplier_sum_one⟩

end Gtz


