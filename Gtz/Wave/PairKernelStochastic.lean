import Gtz.Wave.SixPositiveMultipliers
import Gtz.Wave.AffineSandwich

/-!
# The pair kernel of the tight squares

At a chart point with a tight selection the tight squares `Y'[T,c] = y_{T,c}²` make a
ROW-STOCHASTIC matrix, because every tight direction is a unit vector on its triple.  The weight
equations of the multiplier read `Σ_T μ_T y_{T,c}² = 1/6` at every atom.  The two facts combine
into one object, the **pair kernel**

    K[c,d] = 6 Σ_T μ_T y_{T,c}² y_{T,d}²,        `K = 6 (Y')ᵀ D_μ Y'`.

`K` is symmetric, its entries are nonnegative, it is positive semidefinite as a Gram matrix with
nonnegative weights, and EVERY ROW SUM IS ONE.  So `K` is a symmetric doubly stochastic positive
semidefinite matrix on the six atoms.  It is the transition matrix of the walk atom → block → atom
that picks a block `T` through `c` with probability `6 μ_T y_{T,c}²`, and then an atom `d` with
probability `y_{T,d}²`.  The walk is reversible for the uniform measure, and that reversibility is
the symmetry of `K`.

## What the module lands

* `pairKernel`, `pairKernel_transpose`, `pairKernel_apply_nonneg`, `sum_pairKernel_row`,
  `pairKernel_apply_le_one` — the doubly stochastic structure.
* `dotProduct_pairKernel_mulVec` — the quadratic form is `6 Σ_T μ_T (Σ_c y_{T,c}² x_c)²`.
* `posSemidef_pairKernel` and `posSemidef_one_sub_pairKernel` — the spectrum of `K` sits between
  zero and one.  The upper half rests on `dotProduct_one_sub_pairKernel_mulVec`, the **Dirichlet
  identity** `xᵀ(1 - K)x = 6 Σ_T μ_T Var_T(x)`, with `Var_T` the variance of `x` for the
  probability `y_{T,·}²` on the block.
* `atomMultiplier`, `sum_atomMultiplier_eq_three`, `inv_six_le_atomMultiplier` — the atom
  multiplier `μ(c) = Σ_{T ∋ c} μ_T` sums to three over the atoms, and it is at least `1/6`.
* `one_le_six_mul_atomMultiplier_mul_pairKernel_diag` — **the diagonal floor**
  `K[c,c] ≥ 1 / (6 μ(c))`, by Cauchy-Schwarz on the tight distribution.
* `two_le_sum_pairKernel_diag` and `two_le_trace_pairKernel` — **the trace floor** `tr K ≥ 2`, from
  `Σ_c y_{T,c}⁴ ≥ 1/3` on a triple.  The floor is exact at a balanced selection, where every tight
  square on a block equals `1/3`.
* `six_mul_multiplier_mul_tightSquare_le_one` and
  `six_mul_multiplier_mul_sum_tightSquare_sq_le_one` — the block side of the same walk:
  `6 μ_T y_{T,c}² ≤ 1` at every atom, and `6 μ_T Σ_c y_{T,c}⁴ ≤ 1` at every block.  The second one
  is sharper than the landed cap `Gtz.SixThreeCrux.activeWeight_le_half_of_isChartStationaryData`,
  because `Σ_c y_{T,c}⁴ ≥ 1/3`.
* `SixThreeCrux.exists_pairKernel` — the whole package at a crux, for the kernel's own selection.
* `spillPairKernel` and `SixThreeCrux.exists_spillPairKernel` — **the spill twin**.  The flipped
  selection of `Gtz.levelFlipCrux_selection` carries the same package, so the spill squares
  `σ_{T,c}² / (w_c (1 - w_c) ρ_T²)` build a second symmetric doubly stochastic positive
  semidefinite matrix, with the dual multipliers `μ_T ρ_T²`.

## Measured

`scratchpad/fakecrux/qpairkernel.jl`, `logs/qpairkernel.log`, 88 stationary data of counts five to
nine at 256 bits.  Every identity of this module holds to `5e-70` or better: the row sums of the
tight squares, the weight equations, the row sums of `K`, the symmetry of `K`, the row sums of the
dual tight squares, the spill identity `Σ_T μ_T σ_{T,c}² = w_c (1 - w_c)/6`, the row sums of the
spill kernel, the dual multiplier sum, `Σ_c μ(c) = 3`, and the Dirichlet identity.  Every
inequality holds, with a worst residual of `1.5e-73`.  The trace floor is exact at one datum, the
count-five orbit at `(2 - √5)/6` with four positive multipliers, where `tr K = 2` and the rank of
`K` is three.  At count six the trace runs from `2.1239` to `2.7230`.  The spill kernel is a
relabeling of the pair kernel at 56 of the 88 data, and at all 17 count-six data, which is the
self-duality of section 7z-c read through this object.

## The honest limit

The package does not exclude a count-six crux.  Every law above is a statement about the pair
`(Y', μ)` alone.  Two exact witnesses show the package saturated
(`scratchpad/fakecrux/qpairkernel_floor.jl`, `logs/qpairkernel_floor.log`).

* The BALANCED POINT: `y_{T,c}² = 1/3` on every block of the cyclic covering six-family, with every
  atom in three blocks and with `μ_T = 1/6`.  The tight squares are row-stochastic, `6 μᵀ Y' = 1ᵀ`,
  `μ(c) = 1/2`, `K[c,c] = 1/3` meets the diagonal floor with EQUALITY, and `tr K = 2` meets the
  trace floor with EQUALITY.
* FIVE POSITIVE MULTIPLIERS on the open degree sequence `(3,3,3,3,2,1)` of section 7z-h: the blocks
  `(1,2,3), (1,2,4), (1,3,4), (2,3,5), (4,5,6)` with `μ_T = 1/5` and the tight squares
  `(1/2, 1/4, 1/4)`, `(1/6, 11/24, 3/8)`, `(1/6, 11/24, 3/8)`, `(1/8, 1/8, 3/4)`,
  `(1/12, 1/12, 5/6)`.  Every law holds, `tr K = 2.9208`, the diagonal floor is exact at the
  degree-one atom, and the landed degree law `2 n_1 + n_2 ≤ 3` holds with equality.

The level never enters, because `Σ_T μ_T (Y' w)_T = μᵀ Y' w = (Σ_c w_c)/6` is an identity of the
weight equations and not a constraint.  THE LEVEL DOES NOT ENTER THE PAIR KERNEL, and both witnesses are
feasible at every weight sum, exactly as the uniform point of section 7z-f is feasible for the
scalar program.  The icosahedral floor point of the fake-crux scoreboard carries no tight family at
all, so the package cannot be evaluated there.  What the module supplies is a set of necessary
conditions at a crux, and a new instrument that consumes the two structures section 7z-d flagged as
unused.
-/

namespace Gtz

open Matrix

/-! ## 1. The atom multiplier and the pair kernel -/

/-- The atom multiplier `μ(c) = Σ_{T ∋ c} μ_T`. -/
noncomputable def atomMultiplier (family : Finset (Finset (Fin 6)))
    (multiplier : Finset (Fin 6) → ℝ) (atomIndex : Fin 6) : ℝ :=
  ∑ triple ∈ family, if atomIndex ∈ triple then multiplier triple else 0

/-- **THE PAIR KERNEL** `K[c,d] = 6 Σ_T μ_T y_{T,c}² y_{T,d}²`. -/
noncomputable def pairKernel (family : Finset (Finset (Fin 6)))
    (multiplier : Finset (Fin 6) → ℝ) (tightDir : Finset (Fin 6) → (Fin 6 → ℝ)) :
    Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun rowIndex colIndex => 6 * ∑ triple ∈ family, multiplier triple
    * (tightSquare tightDir triple rowIndex * tightSquare tightDir triple colIndex)

variable {family : Finset (Finset (Fin 6))} {multiplier : Finset (Fin 6) → ℝ}
  {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}

/-- The entry of the pair kernel. -/
theorem pairKernel_apply (rowIndex colIndex : Fin 6) :
    pairKernel family multiplier tightDir rowIndex colIndex
      = 6 * ∑ triple ∈ family, multiplier triple
        * (tightSquare tightDir triple rowIndex * tightSquare tightDir triple colIndex) :=
  rfl

/-- The pair kernel is symmetric. -/
theorem pairKernel_transpose :
    (pairKernel family multiplier tightDir)ᵀ = pairKernel family multiplier tightDir := by
  ext rowIndex colIndex
  simp only [Matrix.transpose_apply, pairKernel_apply]
  exact congrArg _ (Finset.sum_congr rfl fun triple _ => by ring)

/-- The squares of a unit vector sum to one. -/
theorem sum_sq_eq_one_of_dotProduct_self {tightVec : Fin 6 → ℝ}
    (hunit : tightVec ⬝ᵥ tightVec = 1) : ∑ atomIndex : Fin 6, tightVec atomIndex ^ 2 = 1 := by
  rw [← dotProduct_self_eq_sum_sq, hunit]

/-- A single coordinate square of a unit vector is at most one. -/
theorem sq_le_one_of_sum_sq_eq_one {tightVec : Fin 6 → ℝ}
    (hunit : ∑ atomIndex : Fin 6, tightVec atomIndex ^ 2 = 1) (atomIndex : Fin 6) :
    tightVec atomIndex ^ 2 ≤ 1 := by
  rw [← hunit]
  exact Finset.single_le_sum (fun index _ => sq_nonneg (tightVec index))
    (Finset.mem_univ atomIndex)

/-- The entries of the pair kernel are nonnegative. -/
theorem pairKernel_apply_nonneg (hnonneg : ∀ triple ∈ family, 0 ≤ multiplier triple)
    (rowIndex colIndex : Fin 6) :
    0 ≤ pairKernel family multiplier tightDir rowIndex colIndex := by
  rw [pairKernel_apply]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun triple hmem => ?_)
  exact mul_nonneg (hnonneg triple hmem)
    (mul_nonneg (sq_nonneg (tightDir triple rowIndex)) (sq_nonneg (tightDir triple colIndex)))

/-- **EVERY ROW SUM OF THE PAIR KERNEL IS ONE.**  The tight squares of a block sum to one, and the
weight equations turn the remaining block sum into `1/6`. -/
theorem sum_pairKernel_row
    (hunit : ∀ triple ∈ family, tightDir triple ⬝ᵥ tightDir triple = 1)
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ family, multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (rowIndex : Fin 6) :
    ∑ colIndex : Fin 6, pairKernel family multiplier tightDir rowIndex colIndex = 1 := by
  have hinner : ∑ colIndex : Fin 6, ∑ triple ∈ family, multiplier triple
        * (tightSquare tightDir triple rowIndex * tightSquare tightDir triple colIndex)
      = ∑ triple ∈ family, multiplier triple * tightDir triple rowIndex ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun triple hmem => ?_
    calc ∑ colIndex : Fin 6, multiplier triple
          * (tightSquare tightDir triple rowIndex * tightSquare tightDir triple colIndex)
        = (multiplier triple * tightSquare tightDir triple rowIndex)
            * ∑ colIndex : Fin 6, tightDir triple colIndex ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun colIndex _ => by simp only [tightSquare]; ring
      _ = multiplier triple * tightDir triple rowIndex ^ 2 := by
          rw [sum_sq_eq_one_of_dotProduct_self (hunit triple hmem), mul_one, tightSquare]
  simp only [pairKernel_apply]
  rw [← Finset.mul_sum, hinner, hassembly rowIndex]
  norm_num

/-- Every entry of the pair kernel is at most one. -/
theorem pairKernel_apply_le_one
    (hunit : ∀ triple ∈ family, tightDir triple ⬝ᵥ tightDir triple = 1)
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ family, multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hnonneg : ∀ triple ∈ family, 0 ≤ multiplier triple) (rowIndex colIndex : Fin 6) :
    pairKernel family multiplier tightDir rowIndex colIndex ≤ 1 := by
  rw [← sum_pairKernel_row hunit hassembly rowIndex]
  exact Finset.single_le_sum
    (fun index _ => pairKernel_apply_nonneg hnonneg rowIndex index) (Finset.mem_univ colIndex)

/-! ## 2. The quadratic form, the spectrum and the Dirichlet identity -/

/-- The quadratic form of the pair kernel is `6 Σ_T μ_T (Σ_c y_{T,c}² x_c)²`. -/
theorem dotProduct_pairKernel_mulVec (probe : Fin 6 → ℝ) :
    probe ⬝ᵥ (pairKernel family multiplier tightDir *ᵥ probe)
      = 6 * ∑ triple ∈ family, multiplier triple
        * (∑ atomIndex : Fin 6, tightSquare tightDir triple atomIndex * probe atomIndex) ^ 2 := by
  have hleft : probe ⬝ᵥ (pairKernel family multiplier tightDir *ᵥ probe)
      = ∑ rowIndex : Fin 6, ∑ colIndex : Fin 6, ∑ triple ∈ family,
          6 * (multiplier triple * ((tightSquare tightDir triple rowIndex * probe rowIndex)
            * (tightSquare tightDir triple colIndex * probe colIndex))) := by
    rw [dotProduct]
    refine Finset.sum_congr rfl fun rowIndex _ => ?_
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun colIndex _ => ?_
    rw [pairKernel_apply, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun triple _ => by ring
  have hswap : ∀ rowIndex : Fin 6,
      ∑ colIndex : Fin 6, ∑ triple ∈ family,
          6 * (multiplier triple * ((tightSquare tightDir triple rowIndex * probe rowIndex)
            * (tightSquare tightDir triple colIndex * probe colIndex)))
        = ∑ triple ∈ family, ∑ colIndex : Fin 6,
          6 * (multiplier triple * ((tightSquare tightDir triple rowIndex * probe rowIndex)
            * (tightSquare tightDir triple colIndex * probe colIndex))) :=
    fun _ => Finset.sum_comm
  have hkey : ∀ triple : Finset (Fin 6),
      ∑ rowIndex : Fin 6, ∑ colIndex : Fin 6,
          6 * (multiplier triple * ((tightSquare tightDir triple rowIndex * probe rowIndex)
            * (tightSquare tightDir triple colIndex * probe colIndex)))
        = 6 * (multiplier triple
          * (∑ atomIndex : Fin 6, tightSquare tightDir triple atomIndex * probe atomIndex) ^ 2) := by
    intro triple
    rw [pow_two, Finset.sum_mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun rowIndex _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
  rw [hleft, Finset.sum_congr rfl fun rowIndex _ => hswap rowIndex, Finset.sum_comm,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun triple _ => hkey triple

/-- **THE PAIR KERNEL IS POSITIVE SEMIDEFINITE.**  It is a Gram matrix with nonnegative weights. -/
theorem posSemidef_pairKernel (hnonneg : ∀ triple ∈ family, 0 ≤ multiplier triple) :
    (pairKernel family multiplier tightDir).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨isHermitian_of_transpose_eq pairKernel_transpose, fun probe => ?_⟩
  rw [star_trivial, dotProduct_pairKernel_mulVec]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun triple hmem => ?_)
  exact mul_nonneg (hnonneg triple hmem) (sq_nonneg _)

/-- **THE DIRICHLET IDENTITY** `xᵀ(1 - K)x = 6 Σ_T μ_T Var_T(x)`, with `Var_T` the variance of `x`
for the probability `y_{T,·}²` on the block. -/
theorem dotProduct_one_sub_pairKernel_mulVec
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ family, multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (probe : Fin 6 → ℝ) :
    probe ⬝ᵥ ((1 - pairKernel family multiplier tightDir) *ᵥ probe)
      = 6 * ∑ triple ∈ family, multiplier triple
        * ((∑ atomIndex : Fin 6, tightSquare tightDir triple atomIndex * probe atomIndex ^ 2)
          - (∑ atomIndex : Fin 6,
              tightSquare tightDir triple atomIndex * probe atomIndex) ^ 2) := by
  have hself : probe ⬝ᵥ probe
      = 6 * ∑ triple ∈ family, multiplier triple
        * ∑ atomIndex : Fin 6, tightSquare tightDir triple atomIndex * probe atomIndex ^ 2 := by
    have hsplit : ∑ triple ∈ family, multiplier triple
          * ∑ atomIndex : Fin 6, tightSquare tightDir triple atomIndex * probe atomIndex ^ 2
        = ∑ triple ∈ family, ∑ atomIndex : Fin 6, multiplier triple
            * (tightSquare tightDir triple atomIndex * probe atomIndex ^ 2) :=
      Finset.sum_congr rfl fun triple _ => Finset.mul_sum _ _ _
    rw [hsplit, Finset.sum_comm, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun atomIndex _ => ?_
    calc probe atomIndex * probe atomIndex
        = 6 * ((∑ triple ∈ family, multiplier triple * tightDir triple atomIndex ^ 2)
            * probe atomIndex ^ 2) := by rw [hassembly atomIndex]; ring
      _ = 6 * ∑ triple ∈ family, multiplier triple
            * (tightSquare tightDir triple atomIndex * probe atomIndex ^ 2) := by
          rw [Finset.sum_mul]
          exact congrArg _ (Finset.sum_congr rfl fun triple _ => by rw [tightSquare]; ring)
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec, hself,
    dotProduct_pairKernel_mulVec, ← mul_sub]
  refine congrArg _ ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun triple _ => by ring

/-- Cauchy-Schwarz for a weight that is a square: `(Σ y² x)² ≤ (Σ y²)(Σ y² x²)`. -/
theorem sq_sum_tightSquare_mul_le (tightVec probe : Fin 6 → ℝ) :
    (∑ atomIndex : Fin 6, tightVec atomIndex ^ 2 * probe atomIndex) ^ 2
      ≤ (∑ atomIndex : Fin 6, tightVec atomIndex ^ 2)
        * ∑ atomIndex : Fin 6, tightVec atomIndex ^ 2 * probe atomIndex ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 6))
    (fun atomIndex => |tightVec atomIndex|)
    (fun atomIndex => |tightVec atomIndex| * probe atomIndex)
  have hone : ∑ atomIndex : Fin 6,
        |tightVec atomIndex| * (|tightVec atomIndex| * probe atomIndex)
      = ∑ atomIndex : Fin 6, tightVec atomIndex ^ 2 * probe atomIndex :=
    Finset.sum_congr rfl fun atomIndex _ => by
      rw [← mul_assoc, abs_mul_abs_self, ← pow_two]
  have htwo : ∑ atomIndex : Fin 6, |tightVec atomIndex| ^ 2
      = ∑ atomIndex : Fin 6, tightVec atomIndex ^ 2 :=
    Finset.sum_congr rfl fun atomIndex _ => sq_abs (tightVec atomIndex)
  have hthree : ∑ atomIndex : Fin 6, (|tightVec atomIndex| * probe atomIndex) ^ 2
      = ∑ atomIndex : Fin 6, tightVec atomIndex ^ 2 * probe atomIndex ^ 2 :=
    Finset.sum_congr rfl fun atomIndex _ => by rw [mul_pow, sq_abs]
  rw [hone, htwo, hthree] at hcs
  exact hcs

/-- **THE PAIR KERNEL IS A CONTRACTION**: `1 - K` is positive semidefinite, so the spectrum of `K`
sits between zero and one. -/
theorem posSemidef_one_sub_pairKernel
    (hunit : ∀ triple ∈ family, tightDir triple ⬝ᵥ tightDir triple = 1)
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ family, multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hnonneg : ∀ triple ∈ family, 0 ≤ multiplier triple) :
    (1 - pairKernel family multiplier tightDir).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun probe => ?_⟩
  · refine isHermitian_of_transpose_eq ?_
    rw [Matrix.transpose_sub, Matrix.transpose_one, pairKernel_transpose]
  · rw [star_trivial, dotProduct_one_sub_pairKernel_mulVec hassembly]
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun triple hmem => ?_)
    refine mul_nonneg (hnonneg triple hmem) (sub_nonneg.mpr ?_)
    have hcs := sq_sum_tightSquare_mul_le (tightDir triple) probe
    rw [sum_sq_eq_one_of_dotProduct_self (hunit triple hmem), one_mul] at hcs
    simpa only [tightSquare] using hcs

/-! ## 3. The block side, the atom multiplier and the two floors -/

/-- The transition probability of the walk is at most one: `6 μ_T y_{T,c}² ≤ 1`. -/
theorem six_mul_multiplier_mul_tightSquare_le_one
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ family, multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hnonneg : ∀ triple ∈ family, 0 ≤ multiplier triple)
    {triple : Finset (Fin 6)} (hmem : triple ∈ family) (atomIndex : Fin 6) :
    6 * (multiplier triple * tightDir triple atomIndex ^ 2) ≤ 1 := by
  have hle : multiplier triple * tightDir triple atomIndex ^ 2
      ≤ ∑ block ∈ family, multiplier block * tightDir block atomIndex ^ 2 :=
    Finset.single_le_sum
      (f := fun block => multiplier block * tightDir block atomIndex ^ 2)
      (fun block hblock => mul_nonneg (hnonneg block hblock) (sq_nonneg _)) hmem
  rw [hassembly atomIndex] at hle
  linarith

/-- **THE BLOCK CEILING** `6 μ_T Σ_c y_{T,c}⁴ ≤ 1`.  It is the diagonal entry of the block side of
the same walk, and it is sharper than the landed cap `μ_T ≤ 1/2`. -/
theorem six_mul_multiplier_mul_sum_tightSquare_sq_le_one
    (hunit : ∀ triple ∈ family, tightDir triple ⬝ᵥ tightDir triple = 1)
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ family, multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hnonneg : ∀ triple ∈ family, 0 ≤ multiplier triple)
    {triple : Finset (Fin 6)} (hmem : triple ∈ family) :
    6 * (multiplier triple * ∑ atomIndex : Fin 6, (tightDir triple atomIndex ^ 2) ^ 2) ≤ 1 := by
  have hstep : ∀ atomIndex : Fin 6,
      6 * (multiplier triple * (tightDir triple atomIndex ^ 2) ^ 2)
        ≤ tightDir triple atomIndex ^ 2 := by
    intro atomIndex
    have hbound := six_mul_multiplier_mul_tightSquare_le_one hassembly hnonneg hmem atomIndex
    nlinarith [hbound, sq_nonneg (tightDir triple atomIndex)]
  calc 6 * (multiplier triple * ∑ atomIndex : Fin 6, (tightDir triple atomIndex ^ 2) ^ 2)
      = ∑ atomIndex : Fin 6, 6 * (multiplier triple * (tightDir triple atomIndex ^ 2) ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum]
    _ ≤ ∑ atomIndex : Fin 6, tightDir triple atomIndex ^ 2 :=
        Finset.sum_le_sum fun atomIndex _ => hstep atomIndex
    _ = 1 := sum_sq_eq_one_of_dotProduct_self (hunit triple hmem)

/-- **THE ATOM MULTIPLIERS SUM TO THREE**, because every block is a triple. -/
theorem sum_atomMultiplier_eq_three (hcard : ∀ triple ∈ family, triple.card = 3)
    (hsumMul : ∑ triple ∈ family, multiplier triple = 1) :
    ∑ atomIndex : Fin 6, atomMultiplier family multiplier atomIndex = 3 := by
  simp only [atomMultiplier]
  rw [Finset.sum_comm]
  have hrow : ∀ triple ∈ family,
      ∑ atomIndex : Fin 6, (if atomIndex ∈ triple then multiplier triple else 0)
        = 3 * multiplier triple := by
    intro triple hmem
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, hcard triple hmem, nsmul_eq_mul]
    norm_num
  rw [Finset.sum_congr rfl hrow, ← Finset.mul_sum, hsumMul, mul_one]

/-- The atom multiplier is at least `1/6`. -/
theorem inv_six_le_atomMultiplier
    (hunit : ∀ triple ∈ family, tightDir triple ⬝ᵥ tightDir triple = 1)
    (hsupport : ∀ triple ∈ family, ∀ atomIndex : Fin 6, atomIndex ∉ triple →
      tightDir triple atomIndex = 0)
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ family, multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hnonneg : ∀ triple ∈ family, 0 ≤ multiplier triple) (atomIndex : Fin 6) :
    (6 : ℝ)⁻¹ ≤ atomMultiplier family multiplier atomIndex := by
  rw [← hassembly atomIndex, atomMultiplier]
  refine Finset.sum_le_sum fun triple hmem => ?_
  by_cases hin : atomIndex ∈ triple
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hin)]
    have hle := sq_le_one_of_sum_sq_eq_one (sum_sq_eq_one_of_dotProduct_self (hunit triple hmem)) atomIndex
    nlinarith [hnonneg triple hmem, sq_nonneg (tightDir triple atomIndex), hle]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hin), hsupport triple hmem atomIndex hin]
    norm_num

/-- **THE DIAGONAL FLOOR** `K[c,c] ≥ 1 / (6 μ(c))`, by Cauchy-Schwarz on the tight distribution. -/
theorem one_le_six_mul_atomMultiplier_mul_pairKernel_diag
    (hsupport : ∀ triple ∈ family, ∀ atomIndex : Fin 6, atomIndex ∉ triple →
      tightDir triple atomIndex = 0)
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ family, multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hnonneg : ∀ triple ∈ family, 0 ≤ multiplier triple) (atomIndex : Fin 6) :
    1 ≤ 6 * atomMultiplier family multiplier atomIndex
      * pairKernel family multiplier tightDir atomIndex atomIndex := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq family
    (fun triple => Real.sqrt (multiplier triple) * (if atomIndex ∈ triple then 1 else 0))
    (fun triple => Real.sqrt (multiplier triple) * tightDir triple atomIndex ^ 2)
  have hprod : ∑ triple ∈ family,
        (Real.sqrt (multiplier triple) * (if atomIndex ∈ triple then 1 else 0))
          * (Real.sqrt (multiplier triple) * tightDir triple atomIndex ^ 2)
      = ∑ triple ∈ family, multiplier triple * tightDir triple atomIndex ^ 2 := by
    refine Finset.sum_congr rfl fun triple hmem => ?_
    have hsqrt : Real.sqrt (multiplier triple) * Real.sqrt (multiplier triple)
        = multiplier triple := Real.mul_self_sqrt (hnonneg triple hmem)
    by_cases hin : atomIndex ∈ triple
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hin)]
      calc (Real.sqrt (multiplier triple) * 1)
            * (Real.sqrt (multiplier triple) * tightDir triple atomIndex ^ 2)
          = (Real.sqrt (multiplier triple) * Real.sqrt (multiplier triple))
              * tightDir triple atomIndex ^ 2 := by ring
        _ = multiplier triple * tightDir triple atomIndex ^ 2 := by rw [hsqrt]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hin), hsupport triple hmem atomIndex hin]
      ring
  have hleft : ∑ triple ∈ family,
        (Real.sqrt (multiplier triple) * (if atomIndex ∈ triple then 1 else 0)) ^ 2
      = atomMultiplier family multiplier atomIndex := by
    rw [atomMultiplier]
    refine Finset.sum_congr rfl fun triple hmem => ?_
    have hsqrt : Real.sqrt (multiplier triple) * Real.sqrt (multiplier triple)
        = multiplier triple := Real.mul_self_sqrt (hnonneg triple hmem)
    by_cases hin : atomIndex ∈ triple
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hin), ite_eq_left_of_eq_true _ _ (eq_true hin),
        mul_one, pow_two, hsqrt]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hin),
        ite_eq_right_of_eq_false _ _ (eq_false hin)]
      ring
  have hright : ∑ triple ∈ family,
        (Real.sqrt (multiplier triple) * tightDir triple atomIndex ^ 2) ^ 2
      = ∑ triple ∈ family, multiplier triple * (tightDir triple atomIndex ^ 2) ^ 2 := by
    refine Finset.sum_congr rfl fun triple hmem => ?_
    have hsqrt : Real.sqrt (multiplier triple) * Real.sqrt (multiplier triple)
        = multiplier triple := Real.mul_self_sqrt (hnonneg triple hmem)
    calc (Real.sqrt (multiplier triple) * tightDir triple atomIndex ^ 2) ^ 2
        = (Real.sqrt (multiplier triple) * Real.sqrt (multiplier triple))
            * (tightDir triple atomIndex ^ 2) ^ 2 := by ring
      _ = multiplier triple * (tightDir triple atomIndex ^ 2) ^ 2 := by rw [hsqrt]
  rw [hprod, hassembly atomIndex, hleft, hright] at hcs
  have hdiag : pairKernel family multiplier tightDir atomIndex atomIndex
      = 6 * ∑ triple ∈ family, multiplier triple * (tightDir triple atomIndex ^ 2) ^ 2 := by
    rw [pairKernel_apply]
    exact congrArg _ (Finset.sum_congr rfl fun triple _ => by rw [tightSquare]; ring)
  rw [hdiag]
  nlinarith [hcs]

/-- On a triple the fourth power sum of a unit direction is at least `1/3`. -/
theorem one_le_three_mul_sum_tightSquare_sq {triple : Finset (Fin 6)} {tightVec : Fin 6 → ℝ}
    (hcard : triple.card = 3)
    (hsupport : ∀ atomIndex : Fin 6, atomIndex ∉ triple → tightVec atomIndex = 0)
    (hunit : ∑ atomIndex : Fin 6, tightVec atomIndex ^ 2 = 1) :
    1 ≤ 3 * ∑ atomIndex : Fin 6, (tightVec atomIndex ^ 2) ^ 2 := by
  have hsub : ∑ atomIndex ∈ triple, tightVec atomIndex ^ 2
      = ∑ atomIndex : Fin 6, tightVec atomIndex ^ 2 :=
    Finset.sum_subset (Finset.subset_univ triple)
      (fun atomIndex _ hout => by rw [hsupport atomIndex hout]; ring)
  have hsubFour : ∑ atomIndex ∈ triple, (tightVec atomIndex ^ 2) ^ 2
      = ∑ atomIndex : Fin 6, (tightVec atomIndex ^ 2) ^ 2 :=
    Finset.sum_subset (Finset.subset_univ triple)
      (fun atomIndex _ hout => by rw [hsupport atomIndex hout]; ring)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq triple (fun _ => (1 : ℝ))
    (fun atomIndex => tightVec atomIndex ^ 2)
  have hone : ∑ atomIndex ∈ triple, (1 : ℝ) * tightVec atomIndex ^ 2 = 1 := by
    rw [Finset.sum_congr rfl fun atomIndex _ => one_mul (tightVec atomIndex ^ 2), hsub, hunit]
  have hthree : ∑ _atomIndex ∈ triple, (1 : ℝ) ^ 2 = 3 := by
    rw [Finset.sum_const, hcard]
    norm_num
  rw [hone, hthree, hsubFour] at hcs
  simp only [one_pow] at hcs
  linarith

/-- **THE TRACE FLOOR** `tr K ≥ 2`, in the sum form. -/
theorem two_le_sum_pairKernel_diag
    (hunit : ∀ triple ∈ family, tightDir triple ⬝ᵥ tightDir triple = 1)
    (hsupport : ∀ triple ∈ family, ∀ atomIndex : Fin 6, atomIndex ∉ triple →
      tightDir triple atomIndex = 0)
    (hcard : ∀ triple ∈ family, triple.card = 3)
    (hnonneg : ∀ triple ∈ family, 0 ≤ multiplier triple)
    (hsumMul : ∑ triple ∈ family, multiplier triple = 1) :
    2 ≤ ∑ atomIndex : Fin 6, pairKernel family multiplier tightDir atomIndex atomIndex := by
  have hswap : ∑ atomIndex : Fin 6, ∑ triple ∈ family, multiplier triple
        * (tightSquare tightDir triple atomIndex * tightSquare tightDir triple atomIndex)
      = ∑ triple ∈ family, ∑ atomIndex : Fin 6, multiplier triple
        * (tightDir triple atomIndex ^ 2) ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun triple _ =>
      Finset.sum_congr rfl fun atomIndex _ => by rw [tightSquare]; ring
  have hdiag : ∑ atomIndex : Fin 6, pairKernel family multiplier tightDir atomIndex atomIndex
      = ∑ triple ∈ family, 6 * (multiplier triple
        * ∑ atomIndex : Fin 6, (tightDir triple atomIndex ^ 2) ^ 2) := by
    calc ∑ atomIndex : Fin 6, pairKernel family multiplier tightDir atomIndex atomIndex
        = ∑ atomIndex : Fin 6, 6 * ∑ triple ∈ family, multiplier triple
            * (tightSquare tightDir triple atomIndex * tightSquare tightDir triple atomIndex) :=
          Finset.sum_congr rfl fun atomIndex _ => pairKernel_apply atomIndex atomIndex
      _ = 6 * ∑ atomIndex : Fin 6, ∑ triple ∈ family, multiplier triple
            * (tightSquare tightDir triple atomIndex * tightSquare tightDir triple atomIndex) := by
          rw [Finset.mul_sum]
      _ = 6 * ∑ triple ∈ family, ∑ atomIndex : Fin 6, multiplier triple
            * (tightDir triple atomIndex ^ 2) ^ 2 := by rw [hswap]
      _ = ∑ triple ∈ family, 6 * (multiplier triple
            * ∑ atomIndex : Fin 6, (tightDir triple atomIndex ^ 2) ^ 2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun triple _ => ?_
          rw [show multiplier triple * ∑ atomIndex : Fin 6, (tightDir triple atomIndex ^ 2) ^ 2
                = ∑ atomIndex : Fin 6, multiplier triple * (tightDir triple atomIndex ^ 2) ^ 2 from
              Finset.mul_sum _ _ _]
  rw [hdiag]
  have hstep : ∀ triple ∈ family, 2 * multiplier triple
      ≤ 6 * (multiplier triple * ∑ atomIndex : Fin 6, (tightDir triple atomIndex ^ 2) ^ 2) := by
    intro triple hmem
    have hfourth := one_le_three_mul_sum_tightSquare_sq (hcard triple hmem)
      (fun atomIndex hout => hsupport triple hmem atomIndex hout)
      (sum_sq_eq_one_of_dotProduct_self (hunit triple hmem))
    nlinarith [hnonneg triple hmem, hfourth]
  calc (2 : ℝ) = ∑ triple ∈ family, 2 * multiplier triple := by
        rw [← Finset.mul_sum, hsumMul]; ring
    _ ≤ _ := Finset.sum_le_sum hstep

/-- **THE TRACE FLOOR** `tr K ≥ 2`. -/
theorem two_le_trace_pairKernel
    (hunit : ∀ triple ∈ family, tightDir triple ⬝ᵥ tightDir triple = 1)
    (hsupport : ∀ triple ∈ family, ∀ atomIndex : Fin 6, atomIndex ∉ triple →
      tightDir triple atomIndex = 0)
    (hcard : ∀ triple ∈ family, triple.card = 3)
    (hnonneg : ∀ triple ∈ family, 0 ≤ multiplier triple)
    (hsumMul : ∑ triple ∈ family, multiplier triple = 1) :
    2 ≤ Matrix.trace (pairKernel family multiplier tightDir) := by
  rw [Matrix.trace]
  simpa only [Matrix.diag_apply] using
    two_le_sum_pairKernel_diag hunit hsupport hcard hnonneg hsumMul

/-! ## 4. The package at a crux -/

/-- **THE PAIR KERNEL AT A CRUX.**  The crux carries a tight selection whose pair kernel is
symmetric, entrywise nonnegative, doubly stochastic, positive semidefinite and a contraction, with
the diagonal floor and the trace floor. -/
theorem SixThreeCrux.exists_pairKernel (crux : SixThreeCrux) :
    ∃ (tightDir : Finset (Fin 6) → (Fin 6 → ℝ)) (multiplier : Finset (Fin 6) → ℝ),
      (pairKernel (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier tightDir)ᵀ
          = pairKernel (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier tightDir
      ∧ (∀ rowIndex colIndex : Fin 6, 0 ≤ pairKernel
          (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier tightDir
          rowIndex colIndex)
      ∧ (∀ rowIndex : Fin 6, ∑ colIndex : Fin 6, pairKernel
          (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier tightDir
          rowIndex colIndex = 1)
      ∧ (pairKernel (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir).PosSemidef
      ∧ (1 - pairKernel (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir).PosSemidef
      ∧ (∀ atomIndex : Fin 6, 1 ≤ 6
          * atomMultiplier (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier atomIndex
          * pairKernel (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier tightDir
            atomIndex atomIndex)
      ∧ (∑ atomIndex : Fin 6,
          atomMultiplier (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier atomIndex
          = 3)
      ∧ 2 ≤ Matrix.trace (pairKernel (chartArgmaxFamily (chartPointOfDesign crux.design))
          multiplier tightDir) := by
  obtain ⟨tightDir, multiplier, htight, hassembly, -, hnonneg, hsumMul, -, -⟩ :=
    crux.exists_tightSelection_assembly_annihilator
  have hunit : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      tightDir triple ⬝ᵥ tightDir triple = 1 := fun triple hmem => (htight triple hmem).isUnit
  have hsupport : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      ∀ atomIndex : Fin 6, atomIndex ∉ triple → tightDir triple atomIndex = 0 :=
    fun triple hmem atomIndex hout => (htight triple hmem).hasSupport atomIndex hout
  have hcard : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design), triple.card = 3 :=
    fun triple hmem =>
      ((mem_chartArgmaxFamily_iff (chartPointOfDesign crux.design) triple).mp hmem).1
  exact ⟨tightDir, multiplier, pairKernel_transpose,
    fun rowIndex colIndex => pairKernel_apply_nonneg hnonneg rowIndex colIndex,
    sum_pairKernel_row hunit hassembly, posSemidef_pairKernel hnonneg,
    posSemidef_one_sub_pairKernel hunit hassembly hnonneg,
    one_le_six_mul_atomMultiplier_mul_pairKernel_diag hsupport hassembly hnonneg,
    sum_atomMultiplier_eq_three hcard hsumMul,
    two_le_trace_pairKernel hunit hsupport hcard hnonneg hsumMul⟩

/-- **THE SPILL KERNEL**: the pair kernel of the flipped crux.  Its tight squares are the scaled
spill squares `σ_{T,c}² / (w_c (1 - w_c) ρ_T²)` and its multipliers are `μ_T ρ_T²`. -/
noncomputable def spillPairKernel (crux : SixThreeCrux)
    (tightDir : Finset (Fin 6) → (Fin 6 → ℝ)) (multiplier : Finset (Fin 6) → ℝ) :
    Matrix (Fin 6) (Fin 6) ℝ :=
  pairKernel (chartArgmaxFamily (chartPointOfDesign (levelFlipCrux crux).design))
    (flipMultiplier crux tightDir multiplier) (flipTightDir crux tightDir)

/-- **THE SPILL KERNEL AT A CRUX.**  The flipped selection carries the same package, so the spill
squares build a second symmetric doubly stochastic positive semidefinite matrix. -/
theorem SixThreeCrux.exists_spillPairKernel (crux : SixThreeCrux) :
    ∃ (tightDir : Finset (Fin 6) → (Fin 6 → ℝ)) (multiplier : Finset (Fin 6) → ℝ),
      (spillPairKernel crux tightDir multiplier)ᵀ = spillPairKernel crux tightDir multiplier
      ∧ (∀ rowIndex colIndex : Fin 6,
          0 ≤ spillPairKernel crux tightDir multiplier rowIndex colIndex)
      ∧ (∀ rowIndex : Fin 6,
          ∑ colIndex : Fin 6, spillPairKernel crux tightDir multiplier rowIndex colIndex = 1)
      ∧ (spillPairKernel crux tightDir multiplier).PosSemidef
      ∧ (1 - spillPairKernel crux tightDir multiplier).PosSemidef
      ∧ (∀ atomIndex : Fin 6, 1 ≤ 6
          * atomMultiplier (chartArgmaxFamily (chartPointOfDesign (levelFlipCrux crux).design))
            (flipMultiplier crux tightDir multiplier) atomIndex
          * spillPairKernel crux tightDir multiplier atomIndex atomIndex)
      ∧ 2 ≤ Matrix.trace (spillPairKernel crux tightDir multiplier) := by
  obtain ⟨tightDir, multiplier, htight, hassembly, -, hnonneg, -, -, hcommute⟩ :=
    crux.exists_tightSelection_assembly_annihilator
  obtain ⟨htightFlip, hassemblyFlip, -, hnonnegFlip, hsumFlip, -, -⟩ :=
    levelFlipCrux_selection crux hcommute htight hassembly hnonneg
  have hunit : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign (levelFlipCrux crux).design),
      flipTightDir crux tightDir triple ⬝ᵥ flipTightDir crux tightDir triple = 1 :=
    fun triple hmem => (htightFlip triple hmem).isUnit
  have hsupport : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign (levelFlipCrux crux).design),
      ∀ atomIndex : Fin 6, atomIndex ∉ triple → flipTightDir crux tightDir triple atomIndex = 0 :=
    fun triple hmem atomIndex hout => (htightFlip triple hmem).hasSupport atomIndex hout
  have hcard : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign (levelFlipCrux crux).design),
      triple.card = 3 := fun triple hmem =>
    ((mem_chartArgmaxFamily_iff (chartPointOfDesign (levelFlipCrux crux).design) triple).mp hmem).1
  exact ⟨tightDir, multiplier, pairKernel_transpose,
    fun rowIndex colIndex => pairKernel_apply_nonneg hnonnegFlip rowIndex colIndex,
    sum_pairKernel_row hunit hassemblyFlip, posSemidef_pairKernel hnonnegFlip,
    posSemidef_one_sub_pairKernel hunit hassemblyFlip hnonnegFlip,
    one_le_six_mul_atomMultiplier_mul_pairKernel_diag hsupport hassemblyFlip hnonnegFlip,
    two_le_trace_pairKernel hunit hsupport hcard hnonnegFlip hsumFlip⟩

end Gtz
