/-
# The even floor of the sign law, and why averaging cannot close it

At the uniform weight a `(6,3)` design is a rank-three projector `P` on `ℝ^6`, and the sign
law `Gtz.UniformDominatorOfNonpositiveDeterminants` (W) fires only when every triple
determinant `D_C = det (P[C] - (1/6) 1)` is nonpositive.  This module measures that
hypothesis region with ONE scalar for each triple, and it shows that the scalar admits no
averaging argument.

## The pair weight

Put `e_c = P_cc - 1/2`.  The PAIR WEIGHT of a pair is

    `p_cd = P_cd ^ 2 - e_c e_d`,

zero on the diagonal, and the EVEN PART of a triple is the sum of its three pair weights,

    `π_C = p_ab + p_ac + p_bc`.

`Gtz.uniformTripleEven` writes that as half of the double sum over the triple, which is the
symmetric form and needs no enumeration of the pairs.

## What is proved

* `Gtz.uniformTripleEven_eq_trace_sub_secondInvariant` — the bridge.  `π_C` is the trace of
  the block less its second invariant less `3/4`.  This turns the landed complement law
  `Gtz.uniformTripleDet_add_compl` into the pair vocabulary.
* `Gtz.uniformTripleDet_add_compl_eq_uniformTripleEven` — the complement law in that
  vocabulary: `D_C + D_{Cᶜ} = 2/27 - (2/3) π_C`.  The even part is EXACTLY the complementary
  pair sum, up to the affine change.
* `Gtz.sum_uniformPairWeight` — the fifteen pair weights total `3/4`, that is `3/2` over the
  ordered pairs.  The only inputs are `P P = P` and `tr P = 3`.
* `Gtz.sum_uniformTripleEven` — the twenty even parts total `3`, so their mean is `3/20`.
* `Gtz.ninth_le_uniformTripleEven_of_forall_nonpos` — **THE EVEN FLOOR.**  If every triple
  determinant is nonpositive, then `1/9 ≤ π_C` at EVERY ONE of the twenty triples.
* `Gtz.uniformTripleEven_eq_ninth_iff` — the floor is attained exactly on the complementary
  pairs with `D_C + D_{Cᶜ} = 0`, so it is SHARP wherever such a pair exists.
* `Gtz.exists_uniformTripleEven_le_three_twentieths` — the total forces a triple at most the
  mean `3/20`.
* `Gtz.uniformTripleEven_floor_lt_mean` — `1/9 < 3/20`.
* `Gtz.sum_sq_row_projectionOfDesign` — the squared entries of one chart row total that row's
  share.
* `Gtz.five_mul_sq_le_quarter_of_pairing_floor` — **THE PAIRING GUARD CEILING.**  A uniform
  floor `g` on the fifteen pairing moduli forces `5 g ^ 2 ≤ 1/4`, that is `|g| ≤ 1/(2 sqrt 5)`.
  SHARP at the pentagonal chart.

## Scope

Every statement reads only the CHART `Gtz.projectionOfDesign`, so every one of them holds at
EVERY `Gtz.WeightedDesign 6 3` and needs no weight hypothesis.  The uniform weight is what
makes `Gtz.uniformTripleDet` the domination gap, and only the reading of the results, not the
proofs, uses it.

## The dead form this records

The floor and the mean do not contradict each other, because `1/9 = 0.1111` is strictly below
the mean `3/20 = 0.15`.  SO NO AVERAGING ARGUMENT ON THE EVEN PART ALONE CAN PROVE W.  A proof
must read the ODD part, `x_C = tr(N_C)/9 + det N_C` with `N_C = P[C] - (1/2) 1`, and the odd
part is where the field sits: over `ℝ` the triangle term is `± 2 sqrt(q_ab q_ac q_bc)` and
over `ℂ` it is `2 Re(P_ab P_bc P_ca)`, which can vanish.

## What the pairing guard is worth, measured

Over `ℝ`, the least `max_C D_C` subject to a uniform pairing floor `g` is EXACTLY zero for
`g ≤ 1/9`, attained at split ties B and D whose least pairing modulus is `1/9`.  It turns
strictly positive at `g = 0.1112` and rises to `sqrt 5 / 100 - 7/540 = 0.0093977` at
`g ≥ 0.15`, where the minimiser is the pentagonal chart.  At `g = 0.23`, above the ceiling
`1/(2 sqrt 5) = 0.2236068`, the guard is infeasible, as the ceiling says.  Reproduction:
`JULIA_NO_SLOT=1 julia --project=. -t 1 scratchpad/fakecrux/sh3_real.jl 48`.

## Measurement, and where the floor is attained

At the three real `W`-boundary split ties the least `π_C` is EXACTLY `1/9`, and at the complex
trine it is `5/36`, which clears the floor by `1/36`.  At split tie C, which is interior to
`W`, it is `1/12`, below the floor.  Reproduction:
`JULIA_NO_SLOT=1 julia --project=. -t 8 scratchpad/fakecrux/sh3_pair.jl`.

## What is NOT here

The mean bound `max_C D_C ≥ -7/540` is `Gtz.exists_uniformTripleDet_mean_bound`
(`Gtz/Quantitative/JohnsonMinorForm.lean`).  It follows again from
`Gtz.exists_uniformTripleEven_le_three_twentieths` and the complement law, and this module
does not restate it.
-/
import Mathlib
import Gtz.Reduction.UniformTopTwoChain
import Gtz.Wave.TrueSecondCoefficient

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
-- The six atom cases share one simp set, and different atoms leave different members idle.
set_option linter.unusedSimpArgs false

namespace Gtz

open Matrix

/-! ## 1. The pair weight and the even part of a triple -/

/-- **THE PAIR WEIGHT.**  `p_cd = P_cd ^ 2 - (P_cc - 1/2)(P_dd - 1/2)`, and zero on the
diagonal.  It reads the squared pairing and the two share excesses, and no sign enters it. -/
noncomputable def uniformPairWeight (D : WeightedDesign 6 3) (c d : Fin 6) : ℝ :=
  if c = d then 0
  else projectionOfDesign D c d ^ 2
      - (projectionOfDesign D c c - 1 / 2) * (projectionOfDesign D d d - 1 / 2)

/-- The pair weight vanishes on the diagonal. -/
@[simp] theorem uniformPairWeight_self (D : WeightedDesign 6 3) (c : Fin 6) :
    uniformPairWeight D c c = 0 := by
  simp [uniformPairWeight]

/-- The pair weight off the diagonal, with no branch left. -/
theorem uniformPairWeight_of_ne (D : WeightedDesign 6 3) {c d : Fin 6} (h : c ≠ d) :
    uniformPairWeight D c d
      = projectionOfDesign D c d ^ 2
        - (projectionOfDesign D c c - 1 / 2) * (projectionOfDesign D d d - 1 / 2) := by
  simp [uniformPairWeight, h]

/-- The pair weight is symmetric. -/
theorem uniformPairWeight_comm (D : WeightedDesign 6 3) (c d : Fin 6) :
    uniformPairWeight D c d = uniformPairWeight D d c := by
  have hsym : projectionOfDesign D d c = projectionOfDesign D c d := by
    conv_lhs => rw [← projectionOfDesign_transpose D]
    rfl
  by_cases h : c = d
  · simp [uniformPairWeight, h]
  · rw [uniformPairWeight_of_ne D h, uniformPairWeight_of_ne D (Ne.symm h), hsym]
    ring

/-- **THE EVEN PART OF A TRIPLE.**  Half of the double sum of the pair weights over the
triple, which is the sum of its three pair weights.  No enumeration of the pairs is needed. -/
noncomputable def uniformTripleEven (D : WeightedDesign 6 3) (C : Finset (Fin 6)) : ℝ :=
  (∑ c ∈ C, ∑ d ∈ C, uniformPairWeight D c d) / 2

/-! ## 2. The bridge to the block invariants -/

/-- A double sum over a triple, read along its order embedding. -/
theorem sum_sum_orderEmbOfFin_eq {C : Finset (Fin 6)} (hC : C.card = 3) (f : Fin 6 → Fin 6 → ℝ) :
    ∑ c ∈ C, ∑ d ∈ C, f c d
      = ∑ i : Fin 3, ∑ j : Fin 3, f (C.orderEmbOfFin hC i) (C.orderEmbOfFin hC j) := by
  rw [← sum_orderEmbOfFin_eq_sum_triple hC (fun c => ∑ d ∈ C, f c d)]
  exact Finset.sum_congr rfl fun i _ =>
    (sum_orderEmbOfFin_eq_sum_triple hC (f (C.orderEmbOfFin hC i))).symm

/-- **THE BRIDGE.**  The even part of a triple is the trace of its chart block, less the
second invariant of that block, less `3/4`.  The only input is symmetry of the chart. -/
theorem uniformTripleEven_eq_trace_sub_secondInvariant (D : WeightedDesign 6 3)
    {C : Finset (Fin 6)} (hC : C.card = 3) :
    uniformTripleEven D C
      = ((projectionOfDesign D).submatrix (C.orderEmbOfFin hC) (C.orderEmbOfFin hC)).trace
        - secondInvariantOfThree ((projectionOfDesign D).submatrix (C.orderEmbOfFin hC)
            (C.orderEmbOfFin hC)) - 3 / 4 := by
  have hsym : ∀ a b : Fin 6, projectionOfDesign D b a = projectionOfDesign D a b := by
    intro a b
    conv_lhs => rw [← projectionOfDesign_transpose D]
    rfl
  have hinj : ∀ i j : Fin 3, i ≠ j →
      C.orderEmbOfFin hC i ≠ C.orderEmbOfFin hC j := fun i j hij hcontra =>
    hij ((C.orderEmbOfFin hC).injective hcontra)
  have h01 := hinj 0 1 (by decide)
  have h02 := hinj 0 2 (by decide)
  have h12 := hinj 1 2 (by decide)
  rw [uniformTripleEven, sum_sum_orderEmbOfFin_eq hC]
  simp only [Fin.sum_univ_three, uniformPairWeight_self,
    uniformPairWeight_of_ne D h01, uniformPairWeight_of_ne D h02,
    uniformPairWeight_of_ne D h12, uniformPairWeight_of_ne D (Ne.symm h01),
    uniformPairWeight_of_ne D (Ne.symm h02), uniformPairWeight_of_ne D (Ne.symm h12),
    Matrix.trace_fin_three, secondInvariantOfThree, Matrix.submatrix_apply,
    hsym (C.orderEmbOfFin hC 0) (C.orderEmbOfFin hC 1),
    hsym (C.orderEmbOfFin hC 0) (C.orderEmbOfFin hC 2),
    hsym (C.orderEmbOfFin hC 1) (C.orderEmbOfFin hC 2)]
  ring

/-- **THE COMPLEMENT LAW IN THE PAIR VOCABULARY.**  `D_C + D_{Cᶜ} = 2/27 - (2/3) π_C` at every
triple of every uniform `(6,3)` design.  The even part of a triple IS its complementary pair
sum, up to an affine change of scale. -/
theorem uniformTripleDet_add_compl_eq_uniformTripleEven (D : WeightedDesign 6 3)
    {C : Finset (Fin 6)} (hC : C.card = 3) :
    uniformTripleDet D C + uniformTripleDet D Cᶜ = 2 / 27 - 2 / 3 * uniformTripleEven D C := by
  rw [uniformTripleDet_add_compl D hC, uniformTripleEven_eq_trace_sub_secondInvariant D hC]
  ring

/-! ## 3. The two totals -/

/-- The chart diagonal sums to the rank. -/
theorem sum_diag_projectionOfDesign (D : WeightedDesign 6 3) :
    ∑ c : Fin 6, projectionOfDesign D c c = 3 := by
  have h := trace_projectionOfDesign D
  rw [Matrix.trace] at h
  simpa using h

/-- The share excesses sum to zero, because the trace of the chart is the rank. -/
theorem sum_share_excess (D : WeightedDesign 6 3) :
    ∑ c : Fin 6, (projectionOfDesign D c c - 1 / 2) = 0 := by
  have h := sum_diag_projectionOfDesign D
  rw [Finset.sum_sub_distrib, h]
  norm_num

/-- The squared entries of the chart total the rank, because the chart is idempotent and
symmetric. -/
theorem sum_sum_sq_projectionOfDesign (D : WeightedDesign 6 3) :
    ∑ c : Fin 6, ∑ d : Fin 6, projectionOfDesign D c d ^ 2 = 3 := by
  have hsym : ∀ a b : Fin 6, projectionOfDesign D b a = projectionOfDesign D a b := by
    intro a b
    conv_lhs => rw [← projectionOfDesign_transpose D]
    rfl
  have h := trace_projectionOfDesign D
  have h2 : Matrix.trace (projectionOfDesign D * projectionOfDesign D) = (3 : ℝ) := by
    rw [projectionOfDesign_mul_self D]
    simpa using h
  rw [Matrix.trace] at h2
  simp only [Matrix.diag_apply, Matrix.mul_apply] at h2
  rw [← h2]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by
    rw [hsym d c]; ring

/-- **THE PAIR TOTAL.**  The fifteen pair weights of a uniform `(6,3)` design total `3/4`,
that is `3/2` over the ordered pairs.  The only inputs are `P P = P` and `tr P = 3`, so the
statement is design blind. -/
theorem sum_uniformPairWeight (D : WeightedDesign 6 3) :
    ∑ c : Fin 6, ∑ d : Fin 6, uniformPairWeight D c d = 3 / 2 := by
  have hsq := sum_sum_sq_projectionOfDesign D
  have hex := sum_share_excess D
  have htr := sum_diag_projectionOfDesign D
  have hsplit : ∀ c : Fin 6, ∑ d : Fin 6, uniformPairWeight D c d
      = (∑ d : Fin 6, (projectionOfDesign D c d ^ 2
            - (projectionOfDesign D c c - 1 / 2) * (projectionOfDesign D d d - 1 / 2)))
        - (projectionOfDesign D c c ^ 2
            - (projectionOfDesign D c c - 1 / 2) * (projectionOfDesign D c c - 1 / 2)) := by
    intro c
    have hterm : ∀ d : Fin 6, uniformPairWeight D c d
        = (projectionOfDesign D c d ^ 2
            - (projectionOfDesign D c c - 1 / 2) * (projectionOfDesign D d d - 1 / 2))
          - (if c = d then (projectionOfDesign D c c ^ 2
              - (projectionOfDesign D c c - 1 / 2) * (projectionOfDesign D c c - 1 / 2))
            else 0) := by
      intro d
      by_cases h : c = d
      · subst h; simp [uniformPairWeight]
      · simp [uniformPairWeight, h]
    rw [Finset.sum_congr rfl fun d _ => hterm d, Finset.sum_sub_distrib]
    congr 1
    simp
  rw [Finset.sum_congr rfl fun c _ => hsplit c, Finset.sum_sub_distrib]
  have hdouble : ∑ c : Fin 6, ∑ d : Fin 6,
      (projectionOfDesign D c d ^ 2
        - (projectionOfDesign D c c - 1 / 2) * (projectionOfDesign D d d - 1 / 2)) = 3 := by
    have hinner : ∀ c : Fin 6, ∑ d : Fin 6,
        (projectionOfDesign D c d ^ 2
          - (projectionOfDesign D c c - 1 / 2) * (projectionOfDesign D d d - 1 / 2))
        = (∑ d : Fin 6, projectionOfDesign D c d ^ 2)
          - (projectionOfDesign D c c - 1 / 2)
              * (∑ d : Fin 6, (projectionOfDesign D d d - 1 / 2)) := by
      intro c
      rw [Finset.sum_sub_distrib, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun c _ => hinner c, Finset.sum_sub_distrib, hsq, hex]
    simp
  have hdiag : ∑ c : Fin 6, (projectionOfDesign D c c ^ 2
      - (projectionOfDesign D c c - 1 / 2) * (projectionOfDesign D c c - 1 / 2)) = 3 / 2 := by
    have hterm : ∀ c : Fin 6, projectionOfDesign D c c ^ 2
        - (projectionOfDesign D c c - 1 / 2) * (projectionOfDesign D c c - 1 / 2)
        = projectionOfDesign D c c - 1 / 4 := by
      intro c; ring
    rw [Finset.sum_congr rfl fun c _ => hterm c, Finset.sum_sub_distrib, htr]
    norm_num
  rw [hdouble, hdiag]
  norm_num

/-- The complement is a bijection of the twenty triples. -/
private theorem image_compl_uniformTriples :
    uniformTriples.image (fun C : Finset (Fin 6) => Cᶜ) = uniformTriples := by decide

/-- **THE EVEN TOTAL.**  The twenty even parts of a uniform `(6,3)` design total `3`, so their
mean is `3/20`.  The proof runs through the complement law and the landed determinant total,
and it needs no count of the triples that hold a given pair. -/
theorem sum_uniformTripleEven (D : WeightedDesign 6 3) :
    ∑ C ∈ uniformTriples, uniformTripleEven D C = 3 := by
  have hinjc : ∀ x ∈ uniformTriples, ∀ y ∈ uniformTriples,
      (fun C : Finset (Fin 6) => Cᶜ) x = (fun C : Finset (Fin 6) => Cᶜ) y → x = y := by
    intro x _ y _ h
    simp only at h
    rw [← compl_compl x, h, compl_compl]
  have hcompl : ∑ C ∈ uniformTriples, uniformTripleDet D Cᶜ
      = ∑ C ∈ uniformTriples, uniformTripleDet D C := by
    rw [← Finset.sum_image hinjc, image_compl_uniformTriples]
  have hpair : ∑ C ∈ uniformTriples, (uniformTripleDet D C + uniformTripleDet D Cᶜ)
      = -(14 / 27 : ℝ) := by
    rw [Finset.sum_add_distrib, hcompl, sum_uniformTripleDet D]
    norm_num
  have hform : ∑ C ∈ uniformTriples, (uniformTripleDet D C + uniformTripleDet D Cᶜ)
      = ∑ C ∈ uniformTriples, (2 / 27 - 2 / 3 * uniformTripleEven D C) :=
    Finset.sum_congr rfl fun C hC =>
      uniformTripleDet_add_compl_eq_uniformTripleEven D (mem_uniformTriples.mp hC)
  have hcard : uniformTriples.card = 20 := by decide
  rw [hform, Finset.sum_sub_distrib, Finset.sum_const, hcard, nsmul_eq_mul,
    ← Finset.mul_sum] at hpair
  linarith

/-- **THE ROW LAW.**  The squared entries of one row of the chart total that row's share.  The
only input is `P P = P` together with symmetry. -/
theorem sum_sq_row_projectionOfDesign (D : WeightedDesign 6 3) (c : Fin 6) :
    ∑ d : Fin 6, projectionOfDesign D c d ^ 2 = projectionOfDesign D c c := by
  have hsym : ∀ a b : Fin 6, projectionOfDesign D b a = projectionOfDesign D a b := by
    intro a b
    conv_lhs => rw [← projectionOfDesign_transpose D]
    rfl
  have h := congrFun (congrFun (projectionOfDesign_mul_self D) c) c
  rw [Matrix.mul_apply] at h
  rw [← h]
  exact Finset.sum_congr rfl fun d _ => by rw [hsym d c]; ring

/-- **THE PAIRING GUARD CEILING.**  A uniform floor `g` on the fifteen pairing moduli forces
`5 g ^ 2 ≤ 1/4`, that is `|g| ≤ 1/(2 sqrt 5) = 0.2236068`.  The closure reduction
`Gtz.gtzWeighted_of_nonvanishing_branch` lets a proof assume every pairing nonzero, and this
says exactly how much such a guard can ever be worth.  The bound is SHARP: the pentagonal chart
`(1 + C / sqrt 5) / 2` built on the order-six conference matrix `C` attains it, with every share
`1/2` and every pairing modulus `1/(2 sqrt 5)`. -/
theorem five_mul_sq_le_quarter_of_pairing_floor (D : WeightedDesign 6 3) (g : ℝ) (c : Fin 6)
    (hfloor : ∀ d : Fin 6, d ≠ c → g ^ 2 ≤ projectionOfDesign D c d ^ 2) :
    5 * g ^ 2 ≤ 1 / 4 := by
  have hrow := sum_sq_row_projectionOfDesign D c
  have hsplit := Finset.sum_erase_add (Finset.univ : Finset (Fin 6))
    (fun d => projectionOfDesign D c d ^ 2) (Finset.mem_univ c)
  have hcard : ((Finset.univ : Finset (Fin 6)).erase c).card = 5 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ c)]
    simp
  have hlow : (5 : ℝ) * g ^ 2
      ≤ ∑ d ∈ (Finset.univ : Finset (Fin 6)).erase c, projectionOfDesign D c d ^ 2 := by
    have hbound := Finset.card_nsmul_le_sum ((Finset.univ : Finset (Fin 6)).erase c)
      (fun d => projectionOfDesign D c d ^ 2) (g ^ 2)
      (fun d hd => hfloor d (Finset.ne_of_mem_erase hd))
    rwa [hcard, nsmul_eq_mul, Nat.cast_ofNat] at hbound
  nlinarith [sq_nonneg (projectionOfDesign D c c - 1 / 2)]

/-! ## 4. The even floor, and the averaging obstruction -/

/-- **THE EVEN FLOOR.**  If every triple determinant of a uniform `(6,3)` design is
nonpositive, then the even part of EVERY ONE of the twenty triples is at least `1/9`.  This is
a necessary condition on the whole hypothesis region of the sign law, and it reads only the
squared pairings and the share excesses, so it is sign free. -/
theorem ninth_le_uniformTripleEven_of_forall_nonpos (D : WeightedDesign 6 3)
    (hall : ∀ T ∈ uniformTriples, uniformTripleDet D T ≤ 0)
    {C : Finset (Fin 6)} (hC : C ∈ uniformTriples) :
    (1 / 9 : ℝ) ≤ uniformTripleEven D C := by
  have hcard := mem_uniformTriples.mp hC
  have h1 := hall C hC
  have h2 := hall Cᶜ (compl_mem_uniformTriples hC)
  have hsum := uniformTripleDet_add_compl_eq_uniformTripleEven D hcard
  linarith

/-- **THE FLOOR IS ATTAINED EXACTLY ON THE VANISHING COMPLEMENTARY PAIRS.**  So at a design
that carries a triple with `D_C = D_{Cᶜ} = 0`, the constant `1/9` admits no increase. -/
theorem uniformTripleEven_eq_ninth_iff (D : WeightedDesign 6 3) {C : Finset (Fin 6)}
    (hC : C.card = 3) :
    uniformTripleEven D C = 1 / 9 ↔ uniformTripleDet D C + uniformTripleDet D Cᶜ = 0 := by
  rw [uniformTripleDet_add_compl_eq_uniformTripleEven D hC]
  constructor
  · intro h; rw [h]; norm_num
  · intro h; linarith

/-- **THE MEAN.**  Some triple has even part at most `3/20`. -/
theorem exists_uniformTripleEven_le_three_twentieths (D : WeightedDesign 6 3) :
    ∃ C ∈ uniformTriples, uniformTripleEven D C ≤ 3 / 20 := by
  by_contra hbad
  simp only [not_exists, not_and, not_le] at hbad
  have hlt : ∑ _C ∈ uniformTriples, (3 / 20 : ℝ)
      < ∑ C ∈ uniformTriples, uniformTripleEven D C :=
    Finset.sum_lt_sum_of_nonempty uniformTriples_nonempty fun C hC => hbad C hC
  have hcard : uniformTriples.card = 20 := by decide
  rw [sum_uniformTripleEven D, Finset.sum_const, hcard, nsmul_eq_mul] at hlt
  norm_num at hlt

/-- **THE AVERAGING OBSTRUCTION.**  The floor that a failure of the sign law forces is
STRICTLY BELOW the mean that the total supplies.  So the two statements are compatible, and no
averaging argument on the even part alone can prove the sign law.  A proof must read the odd
part, which is where the field enters. -/
theorem uniformTripleEven_floor_lt_mean : (1 / 9 : ℝ) < 3 / 20 := by norm_num

/-- **THE MEAN BOUND, AGAIN, THROUGH THE EVEN PART.**  Some complementary pair has
`D_C + D_{Cᶜ} ≥ -7/270`.  This is the landed `Gtz.exists_uniformTripleDet_mean_bound` seen from
the pair vocabulary, and it shows the even total carries exactly the mean and nothing more. -/
theorem exists_uniformTripleDet_add_compl_ge (D : WeightedDesign 6 3) :
    ∃ C ∈ uniformTriples, -(7 / 270 : ℝ) ≤ uniformTripleDet D C + uniformTripleDet D Cᶜ := by
  obtain ⟨C, hC, hle⟩ := exists_uniformTripleEven_le_three_twentieths D
  refine ⟨C, hC, ?_⟩
  rw [uniformTripleDet_add_compl_eq_uniformTripleEven D (mem_uniformTriples.mp hC)]
  linarith


/-! ## 5. The atom law: the ten triple determinants at one atom

`Gtz.principalThreeSum` is the sum of the twenty three-element principal minors of a `6 x 6`
matrix, written out.  `Gtz.puncturedChart` zeroes one row and one column, which kills exactly
the ten minors that hold that atom.  So the difference of the two is the ATOM SUM, and the
section proves that it is an AFFINE function of that atom's share alone:

    R_c = s_c / 6 - 23 / 108 .

The engine is Newton for the third elementary symmetric function, which `ring` closes at this
size, together with `Gtz.uniformGap_mul_self` and the trace of the chart. -/

/-- **THE TWENTY THREE-ELEMENT PRINCIPAL MINORS**, written out. -/
def principalThreeSum (A : Matrix (Fin 6) (Fin 6) ℝ) : ℝ :=
      (A 0 0 * (A 1 1 * A 2 2 - A 1 2 * A 2 1) - A 0 1 * (A 1 0 * A 2 2 - A 1 2 * A 2 0) + A 0 2 * (A 1 0 * A 2 1 - A 1 1 * A 2 0))
    +       (A 0 0 * (A 1 1 * A 3 3 - A 1 3 * A 3 1) - A 0 1 * (A 1 0 * A 3 3 - A 1 3 * A 3 0) + A 0 3 * (A 1 0 * A 3 1 - A 1 1 * A 3 0))
    +       (A 0 0 * (A 1 1 * A 4 4 - A 1 4 * A 4 1) - A 0 1 * (A 1 0 * A 4 4 - A 1 4 * A 4 0) + A 0 4 * (A 1 0 * A 4 1 - A 1 1 * A 4 0))
    +       (A 0 0 * (A 1 1 * A 5 5 - A 1 5 * A 5 1) - A 0 1 * (A 1 0 * A 5 5 - A 1 5 * A 5 0) + A 0 5 * (A 1 0 * A 5 1 - A 1 1 * A 5 0))
    +       (A 0 0 * (A 2 2 * A 3 3 - A 2 3 * A 3 2) - A 0 2 * (A 2 0 * A 3 3 - A 2 3 * A 3 0) + A 0 3 * (A 2 0 * A 3 2 - A 2 2 * A 3 0))
    +       (A 0 0 * (A 2 2 * A 4 4 - A 2 4 * A 4 2) - A 0 2 * (A 2 0 * A 4 4 - A 2 4 * A 4 0) + A 0 4 * (A 2 0 * A 4 2 - A 2 2 * A 4 0))
    +       (A 0 0 * (A 2 2 * A 5 5 - A 2 5 * A 5 2) - A 0 2 * (A 2 0 * A 5 5 - A 2 5 * A 5 0) + A 0 5 * (A 2 0 * A 5 2 - A 2 2 * A 5 0))
    +       (A 0 0 * (A 3 3 * A 4 4 - A 3 4 * A 4 3) - A 0 3 * (A 3 0 * A 4 4 - A 3 4 * A 4 0) + A 0 4 * (A 3 0 * A 4 3 - A 3 3 * A 4 0))
    +       (A 0 0 * (A 3 3 * A 5 5 - A 3 5 * A 5 3) - A 0 3 * (A 3 0 * A 5 5 - A 3 5 * A 5 0) + A 0 5 * (A 3 0 * A 5 3 - A 3 3 * A 5 0))
    +       (A 0 0 * (A 4 4 * A 5 5 - A 4 5 * A 5 4) - A 0 4 * (A 4 0 * A 5 5 - A 4 5 * A 5 0) + A 0 5 * (A 4 0 * A 5 4 - A 4 4 * A 5 0))
    +       (A 1 1 * (A 2 2 * A 3 3 - A 2 3 * A 3 2) - A 1 2 * (A 2 1 * A 3 3 - A 2 3 * A 3 1) + A 1 3 * (A 2 1 * A 3 2 - A 2 2 * A 3 1))
    +       (A 1 1 * (A 2 2 * A 4 4 - A 2 4 * A 4 2) - A 1 2 * (A 2 1 * A 4 4 - A 2 4 * A 4 1) + A 1 4 * (A 2 1 * A 4 2 - A 2 2 * A 4 1))
    +       (A 1 1 * (A 2 2 * A 5 5 - A 2 5 * A 5 2) - A 1 2 * (A 2 1 * A 5 5 - A 2 5 * A 5 1) + A 1 5 * (A 2 1 * A 5 2 - A 2 2 * A 5 1))
    +       (A 1 1 * (A 3 3 * A 4 4 - A 3 4 * A 4 3) - A 1 3 * (A 3 1 * A 4 4 - A 3 4 * A 4 1) + A 1 4 * (A 3 1 * A 4 3 - A 3 3 * A 4 1))
    +       (A 1 1 * (A 3 3 * A 5 5 - A 3 5 * A 5 3) - A 1 3 * (A 3 1 * A 5 5 - A 3 5 * A 5 1) + A 1 5 * (A 3 1 * A 5 3 - A 3 3 * A 5 1))
    +       (A 1 1 * (A 4 4 * A 5 5 - A 4 5 * A 5 4) - A 1 4 * (A 4 1 * A 5 5 - A 4 5 * A 5 1) + A 1 5 * (A 4 1 * A 5 4 - A 4 4 * A 5 1))
    +       (A 2 2 * (A 3 3 * A 4 4 - A 3 4 * A 4 3) - A 2 3 * (A 3 2 * A 4 4 - A 3 4 * A 4 2) + A 2 4 * (A 3 2 * A 4 3 - A 3 3 * A 4 2))
    +       (A 2 2 * (A 3 3 * A 5 5 - A 3 5 * A 5 3) - A 2 3 * (A 3 2 * A 5 5 - A 3 5 * A 5 2) + A 2 5 * (A 3 2 * A 5 3 - A 3 3 * A 5 2))
    +       (A 2 2 * (A 4 4 * A 5 5 - A 4 5 * A 5 4) - A 2 4 * (A 4 2 * A 5 5 - A 4 5 * A 5 2) + A 2 5 * (A 4 2 * A 5 4 - A 4 4 * A 5 2))
    +       (A 3 3 * (A 4 4 * A 5 5 - A 4 5 * A 5 4) - A 3 4 * (A 4 3 * A 5 5 - A 4 5 * A 5 3) + A 3 5 * (A 4 3 * A 5 4 - A 4 4 * A 5 3))

/-- **NEWTON FOR THE THIRD ELEMENTARY SYMMETRIC FUNCTION.**  The sum of the twenty
three-element principal minors of a `6 x 6` matrix is `(p1 ^ 3 - 3 p1 p2 + 2 p3) / 6` with
`p_i = tr(A ^ i)`.  No hypothesis on `A`. -/
theorem principalThreeSum_eq_trace (A : Matrix (Fin 6) (Fin 6) ℝ) :
    principalThreeSum A
      = (A.trace ^ 3 - 3 * A.trace * (A * A).trace + 2 * (A * A * A).trace) / 6 := by
  simp only [principalThreeSum, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Fin.sum_univ_six]
  ring

/-- **THE PUNCTURED CHART.**  One row and one column set to zero. -/
def puncturedChart (A : Matrix (Fin 6) (Fin 6) ℝ) (c : Fin 6) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j => if i = c then 0 else if j = c then 0 else A i j

theorem trace_puncturedChart (A : Matrix (Fin 6) (Fin 6) ℝ) (c : Fin 6) :
    (puncturedChart A c).trace = A.trace - A c c := by
  fin_cases c <;>
    simp [puncturedChart, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_six] <;> ring

theorem trace_sq_puncturedChart (A : Matrix (Fin 6) (Fin 6) ℝ) (c : Fin 6) :
    (puncturedChart A c * puncturedChart A c).trace
      = (A * A).trace - 2 * (A * A) c c + A c c ^ 2 := by
  fin_cases c <;>
    simp [puncturedChart, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Fin.sum_univ_six] <;> ring

theorem trace_cube_puncturedChart (A : Matrix (Fin 6) (Fin 6) ℝ) (c : Fin 6) :
    (puncturedChart A c * puncturedChart A c * puncturedChart A c).trace
      = (A * A * A).trace - 3 * (A * A * A) c c + 3 * A c c * (A * A) c c - A c c ^ 3 := by
  fin_cases c <;>
    simp [puncturedChart, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Fin.sum_univ_six] <;> ring


/-! ### The chart identities the atom law needs -/

/-- The diagonal of the uniform gap.  `Gtz.uniformGap_diag` is taken in
`Gtz/Reduction/UniformTwoLowBricks.lean`, which this module does not import, so the name here
carries the value. -/
theorem uniformGap_diag_eq_share_sub_sixth (D : WeightedDesign 6 3) (c : Fin 6) :
    uniformGap D c c = projectionOfDesign D c c - 1 / 6 := by
  simp [uniformGap, Matrix.one_apply_eq]

/-- **THE CUBIC LAW.**  `K K K = (7/12) K + (5/54) 1`, from the landed quadratic. -/
theorem uniformGap_cube (D : WeightedDesign 6 3) :
    uniformGap D * uniformGap D * uniformGap D
      = (7 / 12 : ℝ) • uniformGap D + (5 / 54 : ℝ) • 1 := by
  have h := uniformGap_mul_self D
  calc uniformGap D * uniformGap D * uniformGap D
      = ((2 / 3 : ℝ) • uniformGap D + (5 / 36 : ℝ) • 1) * uniformGap D := by rw [h]
    _ = (2 / 3 : ℝ) • (uniformGap D * uniformGap D) + (5 / 36 : ℝ) • uniformGap D := by
        rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul]
    _ = (2 / 3 : ℝ) • ((2 / 3 : ℝ) • uniformGap D + (5 / 36 : ℝ) • 1)
          + (5 / 36 : ℝ) • uniformGap D := by rw [h]
    _ = (7 / 12 : ℝ) • uniformGap D + (5 / 54 : ℝ) • 1 := by module

theorem trace_sq_uniformGap (D : WeightedDesign 6 3) :
    (uniformGap D * uniformGap D).trace = 13 / 6 := by
  rw [uniformGap_mul_self D, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_one, trace_uniformGap D]
  norm_num

theorem trace_cube_uniformGap (D : WeightedDesign 6 3) :
    (uniformGap D * uniformGap D * uniformGap D).trace = 31 / 18 := by
  rw [uniformGap_cube D, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_one, trace_uniformGap D]
  norm_num

theorem entry_sq_uniformGap (D : WeightedDesign 6 3) (c : Fin 6) :
    (uniformGap D * uniformGap D) c c = 2 / 3 * uniformGap D c c + 5 / 36 := by
  rw [uniformGap_mul_self D]
  simp [Matrix.one_apply_eq]

theorem entry_cube_uniformGap (D : WeightedDesign 6 3) (c : Fin 6) :
    (uniformGap D * uniformGap D * uniformGap D) c c
      = 7 / 12 * uniformGap D c c + 5 / 54 := by
  rw [uniformGap_cube D]
  simp [Matrix.one_apply_eq]

/-! ### The atom law -/

/-- **THE TOTAL, THROUGH THE TRACES.**  The twenty three-element principal minors of the
uniform gap total `-7/27`.  This is the landed `Gtz.sum_uniformTripleDet` read through Newton,
and the two agree, which is a check on the whole section. -/
theorem principalThreeSum_uniformGap (D : WeightedDesign 6 3) :
    principalThreeSum (uniformGap D) = -(7 / 27) := by
  rw [principalThreeSum_eq_trace, trace_uniformGap D, trace_sq_uniformGap D,
    trace_cube_uniformGap D]
  norm_num

/-- **THE ATOM LAW.**  Puncturing the chart at atom `c` kills exactly the ten three-element
principal minors that hold `c`, so the difference of the two totals is the ATOM SUM.  It is an
AFFINE function of that atom's share alone:

    `R_c = s_c / 6 - 23 / 108` .

Design blind, and the proof reads only `Gtz.uniformGap_mul_self` and the trace of the chart.
The same computation over `ℂ` gives the same answer, so the law is field blind too.

The measurement agrees to `2e-77` over 600 Haar charts in each field.  Reproduction:
`JULIA_NO_SLOT=1 julia --project=. -t 1 scratchpad/fakecrux/sh3_atomsum.jl`. -/
theorem principalThreeSum_sub_punctured (D : WeightedDesign 6 3) (c : Fin 6) :
    principalThreeSum (uniformGap D) - principalThreeSum (puncturedChart (uniformGap D) c)
      = projectionOfDesign D c c / 6 - 23 / 108 := by
  rw [principalThreeSum_eq_trace, principalThreeSum_eq_trace,
    trace_puncturedChart, trace_sq_puncturedChart, trace_cube_puncturedChart,
    trace_uniformGap D, trace_sq_uniformGap D, trace_cube_uniformGap D,
    entry_sq_uniformGap D c, entry_cube_uniformGap D c, uniformGap_diag_eq_share_sub_sixth D c]
  ring

/-- **THE PUNCTURED TOTAL.**  The ten three-element principal minors that AVOID atom `c` total
`-5/108 - s_c/6`.  It is the atom law read the other way. -/
theorem principalThreeSum_punctured (D : WeightedDesign 6 3) (c : Fin 6) :
    principalThreeSum (puncturedChart (uniformGap D) c)
      = -(5 / 108) - projectionOfDesign D c c / 6 := by
  have h := principalThreeSum_sub_punctured D c
  rw [principalThreeSum_uniformGap D] at h
  linarith


/-! ### The enumeration bridge

`Gtz.principalThreeSum` is an explicit twenty-term expression.  This part identifies it with the
finset sum of `Gtz.uniformTripleDet` over `Gtz.uniformTriples`, so the atom law can be stated in
the vocabulary the tree already uses. -/

/-- The triple determinant at `{0, 1, 2}`, in chart entries. -/
theorem uniformTripleDet_explicit_012 (D : WeightedDesign 6 3) :
    uniformTripleDet D {0, 1, 2}
      = uniformGap D 0 0 * (uniformGap D 1 1 * uniformGap D 2 2 - uniformGap D 1 2 * uniformGap D 2 1)
        - uniformGap D 0 1 * (uniformGap D 1 0 * uniformGap D 2 2 - uniformGap D 1 2 * uniformGap D 2 0)
        + uniformGap D 0 2 * (uniformGap D 1 0 * uniformGap D 2 1 - uniformGap D 1 1 * uniformGap D 2 0) := by
  have h : ({0, 1, 2} : Finset (Fin 6)).card = 3 := by decide
  have key : ⇑(({0, 1, 2} : Finset (Fin 6)).orderEmbOfFin h) = ![(0 : Fin 6), 1, 2] :=
    (Finset.orderEmbOfFin_unique h (by decide) (by decide)).symm
  rw [uniformTripleDet_eq_det_gapBlock D h, Matrix.det_fin_three]
  simp only [gapBlock, Matrix.submatrix_apply, key, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  ring

/-- The triple determinant at `{0, 1, 3}`, in chart entries. -/
theorem uniformTripleDet_explicit_013 (D : WeightedDesign 6 3) :
    uniformTripleDet D {0, 1, 3}
      = uniformGap D 0 0 * (uniformGap D 1 1 * uniformGap D 3 3 - uniformGap D 1 3 * uniformGap D 3 1)
        - uniformGap D 0 1 * (uniformGap D 1 0 * uniformGap D 3 3 - uniformGap D 1 3 * uniformGap D 3 0)
        + uniformGap D 0 3 * (uniformGap D 1 0 * uniformGap D 3 1 - uniformGap D 1 1 * uniformGap D 3 0) := by
  have h : ({0, 1, 3} : Finset (Fin 6)).card = 3 := by decide
  have key : ⇑(({0, 1, 3} : Finset (Fin 6)).orderEmbOfFin h) = ![(0 : Fin 6), 1, 3] :=
    (Finset.orderEmbOfFin_unique h (by decide) (by decide)).symm
  rw [uniformTripleDet_eq_det_gapBlock D h, Matrix.det_fin_three]
  simp only [gapBlock, Matrix.submatrix_apply, key, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  ring

/-- The triple determinant at `{0, 1, 4}`, in chart entries. -/
theorem uniformTripleDet_explicit_014 (D : WeightedDesign 6 3) :
    uniformTripleDet D {0, 1, 4}
      = uniformGap D 0 0 * (uniformGap D 1 1 * uniformGap D 4 4 - uniformGap D 1 4 * uniformGap D 4 1)
        - uniformGap D 0 1 * (uniformGap D 1 0 * uniformGap D 4 4 - uniformGap D 1 4 * uniformGap D 4 0)
        + uniformGap D 0 4 * (uniformGap D 1 0 * uniformGap D 4 1 - uniformGap D 1 1 * uniformGap D 4 0) := by
  have h : ({0, 1, 4} : Finset (Fin 6)).card = 3 := by decide
  have key : ⇑(({0, 1, 4} : Finset (Fin 6)).orderEmbOfFin h) = ![(0 : Fin 6), 1, 4] :=
    (Finset.orderEmbOfFin_unique h (by decide) (by decide)).symm
  rw [uniformTripleDet_eq_det_gapBlock D h, Matrix.det_fin_three]
  simp only [gapBlock, Matrix.submatrix_apply, key, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  ring

/-- The triple determinant at `{0, 1, 5}`, in chart entries. -/
theorem uniformTripleDet_explicit_015 (D : WeightedDesign 6 3) :
    uniformTripleDet D {0, 1, 5}
      = uniformGap D 0 0 * (uniformGap D 1 1 * uniformGap D 5 5 - uniformGap D 1 5 * uniformGap D 5 1)
        - uniformGap D 0 1 * (uniformGap D 1 0 * uniformGap D 5 5 - uniformGap D 1 5 * uniformGap D 5 0)
        + uniformGap D 0 5 * (uniformGap D 1 0 * uniformGap D 5 1 - uniformGap D 1 1 * uniformGap D 5 0) := by
  have h : ({0, 1, 5} : Finset (Fin 6)).card = 3 := by decide
  have key : ⇑(({0, 1, 5} : Finset (Fin 6)).orderEmbOfFin h) = ![(0 : Fin 6), 1, 5] :=
    (Finset.orderEmbOfFin_unique h (by decide) (by decide)).symm
  rw [uniformTripleDet_eq_det_gapBlock D h, Matrix.det_fin_three]
  simp only [gapBlock, Matrix.submatrix_apply, key, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  ring

/-- The triple determinant at `{0, 2, 3}`, in chart entries. -/
theorem uniformTripleDet_explicit_023 (D : WeightedDesign 6 3) :
    uniformTripleDet D {0, 2, 3}
      = uniformGap D 0 0 * (uniformGap D 2 2 * uniformGap D 3 3 - uniformGap D 2 3 * uniformGap D 3 2)
        - uniformGap D 0 2 * (uniformGap D 2 0 * uniformGap D 3 3 - uniformGap D 2 3 * uniformGap D 3 0)
        + uniformGap D 0 3 * (uniformGap D 2 0 * uniformGap D 3 2 - uniformGap D 2 2 * uniformGap D 3 0) := by
  have h : ({0, 2, 3} : Finset (Fin 6)).card = 3 := by decide
  have key : ⇑(({0, 2, 3} : Finset (Fin 6)).orderEmbOfFin h) = ![(0 : Fin 6), 2, 3] :=
    (Finset.orderEmbOfFin_unique h (by decide) (by decide)).symm
  rw [uniformTripleDet_eq_det_gapBlock D h, Matrix.det_fin_three]
  simp only [gapBlock, Matrix.submatrix_apply, key, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  ring

/-- The triple determinant at `{0, 2, 4}`, in chart entries. -/
theorem uniformTripleDet_explicit_024 (D : WeightedDesign 6 3) :
    uniformTripleDet D {0, 2, 4}
      = uniformGap D 0 0 * (uniformGap D 2 2 * uniformGap D 4 4 - uniformGap D 2 4 * uniformGap D 4 2)
        - uniformGap D 0 2 * (uniformGap D 2 0 * uniformGap D 4 4 - uniformGap D 2 4 * uniformGap D 4 0)
        + uniformGap D 0 4 * (uniformGap D 2 0 * uniformGap D 4 2 - uniformGap D 2 2 * uniformGap D 4 0) := by
  have h : ({0, 2, 4} : Finset (Fin 6)).card = 3 := by decide
  have key : ⇑(({0, 2, 4} : Finset (Fin 6)).orderEmbOfFin h) = ![(0 : Fin 6), 2, 4] :=
    (Finset.orderEmbOfFin_unique h (by decide) (by decide)).symm
  rw [uniformTripleDet_eq_det_gapBlock D h, Matrix.det_fin_three]
  simp only [gapBlock, Matrix.submatrix_apply, key, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  ring

/-- The triple determinant at `{0, 2, 5}`, in chart entries. -/
theorem uniformTripleDet_explicit_025 (D : WeightedDesign 6 3) :
    uniformTripleDet D {0, 2, 5}
      = uniformGap D 0 0 * (uniformGap D 2 2 * uniformGap D 5 5 - uniformGap D 2 5 * uniformGap D 5 2)
        - uniformGap D 0 2 * (uniformGap D 2 0 * uniformGap D 5 5 - uniformGap D 2 5 * uniformGap D 5 0)
        + uniformGap D 0 5 * (uniformGap D 2 0 * uniformGap D 5 2 - uniformGap D 2 2 * uniformGap D 5 0) := by
  have h : ({0, 2, 5} : Finset (Fin 6)).card = 3 := by decide
  have key : ⇑(({0, 2, 5} : Finset (Fin 6)).orderEmbOfFin h) = ![(0 : Fin 6), 2, 5] :=
    (Finset.orderEmbOfFin_unique h (by decide) (by decide)).symm
  rw [uniformTripleDet_eq_det_gapBlock D h, Matrix.det_fin_three]
  simp only [gapBlock, Matrix.submatrix_apply, key, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  ring

/-- The triple determinant at `{0, 3, 4}`, in chart entries. -/
theorem uniformTripleDet_explicit_034 (D : WeightedDesign 6 3) :
    uniformTripleDet D {0, 3, 4}
      = uniformGap D 0 0 * (uniformGap D 3 3 * uniformGap D 4 4 - uniformGap D 3 4 * uniformGap D 4 3)
        - uniformGap D 0 3 * (uniformGap D 3 0 * uniformGap D 4 4 - uniformGap D 3 4 * uniformGap D 4 0)
        + uniformGap D 0 4 * (uniformGap D 3 0 * uniformGap D 4 3 - uniformGap D 3 3 * uniformGap D 4 0) := by
  have h : ({0, 3, 4} : Finset (Fin 6)).card = 3 := by decide
  have key : ⇑(({0, 3, 4} : Finset (Fin 6)).orderEmbOfFin h) = ![(0 : Fin 6), 3, 4] :=
    (Finset.orderEmbOfFin_unique h (by decide) (by decide)).symm
  rw [uniformTripleDet_eq_det_gapBlock D h, Matrix.det_fin_three]
  simp only [gapBlock, Matrix.submatrix_apply, key, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  ring

/-- The triple determinant at `{0, 3, 5}`, in chart entries. -/
theorem uniformTripleDet_explicit_035 (D : WeightedDesign 6 3) :
    uniformTripleDet D {0, 3, 5}
      = uniformGap D 0 0 * (uniformGap D 3 3 * uniformGap D 5 5 - uniformGap D 3 5 * uniformGap D 5 3)
        - uniformGap D 0 3 * (uniformGap D 3 0 * uniformGap D 5 5 - uniformGap D 3 5 * uniformGap D 5 0)
        + uniformGap D 0 5 * (uniformGap D 3 0 * uniformGap D 5 3 - uniformGap D 3 3 * uniformGap D 5 0) := by
  have h : ({0, 3, 5} : Finset (Fin 6)).card = 3 := by decide
  have key : ⇑(({0, 3, 5} : Finset (Fin 6)).orderEmbOfFin h) = ![(0 : Fin 6), 3, 5] :=
    (Finset.orderEmbOfFin_unique h (by decide) (by decide)).symm
  rw [uniformTripleDet_eq_det_gapBlock D h, Matrix.det_fin_three]
  simp only [gapBlock, Matrix.submatrix_apply, key, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  ring

/-- The triple determinant at `{0, 4, 5}`, in chart entries. -/
theorem uniformTripleDet_explicit_045 (D : WeightedDesign 6 3) :
    uniformTripleDet D {0, 4, 5}
      = uniformGap D 0 0 * (uniformGap D 4 4 * uniformGap D 5 5 - uniformGap D 4 5 * uniformGap D 5 4)
        - uniformGap D 0 4 * (uniformGap D 4 0 * uniformGap D 5 5 - uniformGap D 4 5 * uniformGap D 5 0)
        + uniformGap D 0 5 * (uniformGap D 4 0 * uniformGap D 5 4 - uniformGap D 4 4 * uniformGap D 5 0) := by
  have h : ({0, 4, 5} : Finset (Fin 6)).card = 3 := by decide
  have key : ⇑(({0, 4, 5} : Finset (Fin 6)).orderEmbOfFin h) = ![(0 : Fin 6), 4, 5] :=
    (Finset.orderEmbOfFin_unique h (by decide) (by decide)).symm
  rw [uniformTripleDet_eq_det_gapBlock D h, Matrix.det_fin_three]
  simp only [gapBlock, Matrix.submatrix_apply, key, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  ring

/-- The triple determinant at `{1, 2, 3}`, in chart entries. -/
theorem uniformTripleDet_explicit_123 (D : WeightedDesign 6 3) :
    uniformTripleDet D {1, 2, 3}
      = uniformGap D 1 1 * (uniformGap D 2 2 * uniformGap D 3 3 - uniformGap D 2 3 * uniformGap D 3 2)
        - uniformGap D 1 2 * (uniformGap D 2 1 * uniformGap D 3 3 - uniformGap D 2 3 * uniformGap D 3 1)
        + uniformGap D 1 3 * (uniformGap D 2 1 * uniformGap D 3 2 - uniformGap D 2 2 * uniformGap D 3 1) := by
  have h : ({1, 2, 3} : Finset (Fin 6)).card = 3 := by decide
  have key : ⇑(({1, 2, 3} : Finset (Fin 6)).orderEmbOfFin h) = ![(1 : Fin 6), 2, 3] :=
    (Finset.orderEmbOfFin_unique h (by decide) (by decide)).symm
  rw [uniformTripleDet_eq_det_gapBlock D h, Matrix.det_fin_three]
  simp only [gapBlock, Matrix.submatrix_apply, key, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  ring

/-- The triple determinant at `{1, 2, 4}`, in chart entries. -/
theorem uniformTripleDet_explicit_124 (D : WeightedDesign 6 3) :
    uniformTripleDet D {1, 2, 4}
      = uniformGap D 1 1 * (uniformGap D 2 2 * uniformGap D 4 4 - uniformGap D 2 4 * uniformGap D 4 2)
        - uniformGap D 1 2 * (uniformGap D 2 1 * uniformGap D 4 4 - uniformGap D 2 4 * uniformGap D 4 1)
        + uniformGap D 1 4 * (uniformGap D 2 1 * uniformGap D 4 2 - uniformGap D 2 2 * uniformGap D 4 1) := by
  have h : ({1, 2, 4} : Finset (Fin 6)).card = 3 := by decide
  have key : ⇑(({1, 2, 4} : Finset (Fin 6)).orderEmbOfFin h) = ![(1 : Fin 6), 2, 4] :=
    (Finset.orderEmbOfFin_unique h (by decide) (by decide)).symm
  rw [uniformTripleDet_eq_det_gapBlock D h, Matrix.det_fin_three]
  simp only [gapBlock, Matrix.submatrix_apply, key, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  ring

/-- The triple determinant at `{1, 2, 5}`, in chart entries. -/
theorem uniformTripleDet_explicit_125 (D : WeightedDesign 6 3) :
    uniformTripleDet D {1, 2, 5}
      = uniformGap D 1 1 * (uniformGap D 2 2 * uniformGap D 5 5 - uniformGap D 2 5 * uniformGap D 5 2)
        - uniformGap D 1 2 * (uniformGap D 2 1 * uniformGap D 5 5 - uniformGap D 2 5 * uniformGap D 5 1)
        + uniformGap D 1 5 * (uniformGap D 2 1 * uniformGap D 5 2 - uniformGap D 2 2 * uniformGap D 5 1) := by
  have h : ({1, 2, 5} : Finset (Fin 6)).card = 3 := by decide
  have key : ⇑(({1, 2, 5} : Finset (Fin 6)).orderEmbOfFin h) = ![(1 : Fin 6), 2, 5] :=
    (Finset.orderEmbOfFin_unique h (by decide) (by decide)).symm
  rw [uniformTripleDet_eq_det_gapBlock D h, Matrix.det_fin_three]
  simp only [gapBlock, Matrix.submatrix_apply, key, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  ring

/-- The triple determinant at `{1, 3, 4}`, in chart entries. -/
theorem uniformTripleDet_explicit_134 (D : WeightedDesign 6 3) :
    uniformTripleDet D {1, 3, 4}
      = uniformGap D 1 1 * (uniformGap D 3 3 * uniformGap D 4 4 - uniformGap D 3 4 * uniformGap D 4 3)
        - uniformGap D 1 3 * (uniformGap D 3 1 * uniformGap D 4 4 - uniformGap D 3 4 * uniformGap D 4 1)
        + uniformGap D 1 4 * (uniformGap D 3 1 * uniformGap D 4 3 - uniformGap D 3 3 * uniformGap D 4 1) := by
  have h : ({1, 3, 4} : Finset (Fin 6)).card = 3 := by decide
  have key : ⇑(({1, 3, 4} : Finset (Fin 6)).orderEmbOfFin h) = ![(1 : Fin 6), 3, 4] :=
    (Finset.orderEmbOfFin_unique h (by decide) (by decide)).symm
  rw [uniformTripleDet_eq_det_gapBlock D h, Matrix.det_fin_three]
  simp only [gapBlock, Matrix.submatrix_apply, key, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  ring

/-- The triple determinant at `{1, 3, 5}`, in chart entries. -/
theorem uniformTripleDet_explicit_135 (D : WeightedDesign 6 3) :
    uniformTripleDet D {1, 3, 5}
      = uniformGap D 1 1 * (uniformGap D 3 3 * uniformGap D 5 5 - uniformGap D 3 5 * uniformGap D 5 3)
        - uniformGap D 1 3 * (uniformGap D 3 1 * uniformGap D 5 5 - uniformGap D 3 5 * uniformGap D 5 1)
        + uniformGap D 1 5 * (uniformGap D 3 1 * uniformGap D 5 3 - uniformGap D 3 3 * uniformGap D 5 1) := by
  have h : ({1, 3, 5} : Finset (Fin 6)).card = 3 := by decide
  have key : ⇑(({1, 3, 5} : Finset (Fin 6)).orderEmbOfFin h) = ![(1 : Fin 6), 3, 5] :=
    (Finset.orderEmbOfFin_unique h (by decide) (by decide)).symm
  rw [uniformTripleDet_eq_det_gapBlock D h, Matrix.det_fin_three]
  simp only [gapBlock, Matrix.submatrix_apply, key, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  ring

/-- The triple determinant at `{1, 4, 5}`, in chart entries. -/
theorem uniformTripleDet_explicit_145 (D : WeightedDesign 6 3) :
    uniformTripleDet D {1, 4, 5}
      = uniformGap D 1 1 * (uniformGap D 4 4 * uniformGap D 5 5 - uniformGap D 4 5 * uniformGap D 5 4)
        - uniformGap D 1 4 * (uniformGap D 4 1 * uniformGap D 5 5 - uniformGap D 4 5 * uniformGap D 5 1)
        + uniformGap D 1 5 * (uniformGap D 4 1 * uniformGap D 5 4 - uniformGap D 4 4 * uniformGap D 5 1) := by
  have h : ({1, 4, 5} : Finset (Fin 6)).card = 3 := by decide
  have key : ⇑(({1, 4, 5} : Finset (Fin 6)).orderEmbOfFin h) = ![(1 : Fin 6), 4, 5] :=
    (Finset.orderEmbOfFin_unique h (by decide) (by decide)).symm
  rw [uniformTripleDet_eq_det_gapBlock D h, Matrix.det_fin_three]
  simp only [gapBlock, Matrix.submatrix_apply, key, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  ring

/-- The triple determinant at `{2, 3, 4}`, in chart entries. -/
theorem uniformTripleDet_explicit_234 (D : WeightedDesign 6 3) :
    uniformTripleDet D {2, 3, 4}
      = uniformGap D 2 2 * (uniformGap D 3 3 * uniformGap D 4 4 - uniformGap D 3 4 * uniformGap D 4 3)
        - uniformGap D 2 3 * (uniformGap D 3 2 * uniformGap D 4 4 - uniformGap D 3 4 * uniformGap D 4 2)
        + uniformGap D 2 4 * (uniformGap D 3 2 * uniformGap D 4 3 - uniformGap D 3 3 * uniformGap D 4 2) := by
  have h : ({2, 3, 4} : Finset (Fin 6)).card = 3 := by decide
  have key : ⇑(({2, 3, 4} : Finset (Fin 6)).orderEmbOfFin h) = ![(2 : Fin 6), 3, 4] :=
    (Finset.orderEmbOfFin_unique h (by decide) (by decide)).symm
  rw [uniformTripleDet_eq_det_gapBlock D h, Matrix.det_fin_three]
  simp only [gapBlock, Matrix.submatrix_apply, key, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  ring

/-- The triple determinant at `{2, 3, 5}`, in chart entries. -/
theorem uniformTripleDet_explicit_235 (D : WeightedDesign 6 3) :
    uniformTripleDet D {2, 3, 5}
      = uniformGap D 2 2 * (uniformGap D 3 3 * uniformGap D 5 5 - uniformGap D 3 5 * uniformGap D 5 3)
        - uniformGap D 2 3 * (uniformGap D 3 2 * uniformGap D 5 5 - uniformGap D 3 5 * uniformGap D 5 2)
        + uniformGap D 2 5 * (uniformGap D 3 2 * uniformGap D 5 3 - uniformGap D 3 3 * uniformGap D 5 2) := by
  have h : ({2, 3, 5} : Finset (Fin 6)).card = 3 := by decide
  have key : ⇑(({2, 3, 5} : Finset (Fin 6)).orderEmbOfFin h) = ![(2 : Fin 6), 3, 5] :=
    (Finset.orderEmbOfFin_unique h (by decide) (by decide)).symm
  rw [uniformTripleDet_eq_det_gapBlock D h, Matrix.det_fin_three]
  simp only [gapBlock, Matrix.submatrix_apply, key, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  ring

/-- The triple determinant at `{2, 4, 5}`, in chart entries. -/
theorem uniformTripleDet_explicit_245 (D : WeightedDesign 6 3) :
    uniformTripleDet D {2, 4, 5}
      = uniformGap D 2 2 * (uniformGap D 4 4 * uniformGap D 5 5 - uniformGap D 4 5 * uniformGap D 5 4)
        - uniformGap D 2 4 * (uniformGap D 4 2 * uniformGap D 5 5 - uniformGap D 4 5 * uniformGap D 5 2)
        + uniformGap D 2 5 * (uniformGap D 4 2 * uniformGap D 5 4 - uniformGap D 4 4 * uniformGap D 5 2) := by
  have h : ({2, 4, 5} : Finset (Fin 6)).card = 3 := by decide
  have key : ⇑(({2, 4, 5} : Finset (Fin 6)).orderEmbOfFin h) = ![(2 : Fin 6), 4, 5] :=
    (Finset.orderEmbOfFin_unique h (by decide) (by decide)).symm
  rw [uniformTripleDet_eq_det_gapBlock D h, Matrix.det_fin_three]
  simp only [gapBlock, Matrix.submatrix_apply, key, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  ring

/-- The triple determinant at `{3, 4, 5}`, in chart entries. -/
theorem uniformTripleDet_explicit_345 (D : WeightedDesign 6 3) :
    uniformTripleDet D {3, 4, 5}
      = uniformGap D 3 3 * (uniformGap D 4 4 * uniformGap D 5 5 - uniformGap D 4 5 * uniformGap D 5 4)
        - uniformGap D 3 4 * (uniformGap D 4 3 * uniformGap D 5 5 - uniformGap D 4 5 * uniformGap D 5 3)
        + uniformGap D 3 5 * (uniformGap D 4 3 * uniformGap D 5 4 - uniformGap D 4 4 * uniformGap D 5 3) := by
  have h : ({3, 4, 5} : Finset (Fin 6)).card = 3 := by decide
  have key : ⇑(({3, 4, 5} : Finset (Fin 6)).orderEmbOfFin h) = ![(3 : Fin 6), 4, 5] :=
    (Finset.orderEmbOfFin_unique h (by decide) (by decide)).symm
  rw [uniformTripleDet_eq_det_gapBlock D h, Matrix.det_fin_three]
  simp only [gapBlock, Matrix.submatrix_apply, key, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  ring

/-- The twenty triples, enumerated. -/
private theorem uniformTriples_eq_explicit :
    uniformTriples = {{0, 1, 2}, {0, 1, 3}, {0, 1, 4}, {0, 1, 5}, {0, 2, 3}, {0, 2, 4}, {0, 2, 5}, {0, 3, 4}, {0, 3, 5}, {0, 4, 5}, {1, 2, 3}, {1, 2, 4}, {1, 2, 5}, {1, 3, 4}, {1, 3, 5}, {1, 4, 5}, {2, 3, 4}, {2, 3, 5}, {2, 4, 5}, {3, 4, 5}} := by decide

/-- **THE BRIDGE.**  The explicit twenty-term sum IS the finset sum of the triple
determinants. -/
theorem principalThreeSum_uniformGap_eq_sum (D : WeightedDesign 6 3) :
    principalThreeSum (uniformGap D) = ∑ C ∈ uniformTriples, uniformTripleDet D C := by
  rw [uniformTriples_eq_explicit]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  simp only [uniformTripleDet_explicit_012, uniformTripleDet_explicit_013, uniformTripleDet_explicit_014, uniformTripleDet_explicit_015, uniformTripleDet_explicit_023, uniformTripleDet_explicit_024, uniformTripleDet_explicit_025, uniformTripleDet_explicit_034, uniformTripleDet_explicit_035, uniformTripleDet_explicit_045, uniformTripleDet_explicit_123, uniformTripleDet_explicit_124, uniformTripleDet_explicit_125, uniformTripleDet_explicit_134, uniformTripleDet_explicit_135, uniformTripleDet_explicit_145, uniformTripleDet_explicit_234, uniformTripleDet_explicit_235, uniformTripleDet_explicit_245, uniformTripleDet_explicit_345, principalThreeSum]
  ring


/-! ### The atom law in the vocabulary of the tree -/

/-- The punctured difference at atom 0, in entries.  No hypothesis on `A`. -/
theorem principalThreeSum_sub_punctured_entries_0 (A : Matrix (Fin 6) (Fin 6) ℝ) :
    principalThreeSum A - principalThreeSum (puncturedChart A 0)
      = (A 0 0 * (A 1 1 * A 2 2 - A 1 2 * A 2 1) - A 0 1 * (A 1 0 * A 2 2 - A 1 2 * A 2 0) + A 0 2 * (A 1 0 * A 2 1 - A 1 1 * A 2 0))
      + (A 0 0 * (A 1 1 * A 3 3 - A 1 3 * A 3 1) - A 0 1 * (A 1 0 * A 3 3 - A 1 3 * A 3 0) + A 0 3 * (A 1 0 * A 3 1 - A 1 1 * A 3 0))
      + (A 0 0 * (A 1 1 * A 4 4 - A 1 4 * A 4 1) - A 0 1 * (A 1 0 * A 4 4 - A 1 4 * A 4 0) + A 0 4 * (A 1 0 * A 4 1 - A 1 1 * A 4 0))
      + (A 0 0 * (A 1 1 * A 5 5 - A 1 5 * A 5 1) - A 0 1 * (A 1 0 * A 5 5 - A 1 5 * A 5 0) + A 0 5 * (A 1 0 * A 5 1 - A 1 1 * A 5 0))
      + (A 0 0 * (A 2 2 * A 3 3 - A 2 3 * A 3 2) - A 0 2 * (A 2 0 * A 3 3 - A 2 3 * A 3 0) + A 0 3 * (A 2 0 * A 3 2 - A 2 2 * A 3 0))
      + (A 0 0 * (A 2 2 * A 4 4 - A 2 4 * A 4 2) - A 0 2 * (A 2 0 * A 4 4 - A 2 4 * A 4 0) + A 0 4 * (A 2 0 * A 4 2 - A 2 2 * A 4 0))
      + (A 0 0 * (A 2 2 * A 5 5 - A 2 5 * A 5 2) - A 0 2 * (A 2 0 * A 5 5 - A 2 5 * A 5 0) + A 0 5 * (A 2 0 * A 5 2 - A 2 2 * A 5 0))
      + (A 0 0 * (A 3 3 * A 4 4 - A 3 4 * A 4 3) - A 0 3 * (A 3 0 * A 4 4 - A 3 4 * A 4 0) + A 0 4 * (A 3 0 * A 4 3 - A 3 3 * A 4 0))
      + (A 0 0 * (A 3 3 * A 5 5 - A 3 5 * A 5 3) - A 0 3 * (A 3 0 * A 5 5 - A 3 5 * A 5 0) + A 0 5 * (A 3 0 * A 5 3 - A 3 3 * A 5 0))
      + (A 0 0 * (A 4 4 * A 5 5 - A 4 5 * A 5 4) - A 0 4 * (A 4 0 * A 5 5 - A 4 5 * A 5 0) + A 0 5 * (A 4 0 * A 5 4 - A 4 4 * A 5 0)) := by
  simp +decide only [principalThreeSum, puncturedChart, Matrix.of_apply, reduceIte,
    ite_false, zero_mul, mul_zero, sub_zero, add_zero, zero_add]
  ring

/-- The punctured difference at atom 1, in entries.  No hypothesis on `A`. -/
theorem principalThreeSum_sub_punctured_entries_1 (A : Matrix (Fin 6) (Fin 6) ℝ) :
    principalThreeSum A - principalThreeSum (puncturedChart A 1)
      = (A 0 0 * (A 1 1 * A 2 2 - A 1 2 * A 2 1) - A 0 1 * (A 1 0 * A 2 2 - A 1 2 * A 2 0) + A 0 2 * (A 1 0 * A 2 1 - A 1 1 * A 2 0))
      + (A 0 0 * (A 1 1 * A 3 3 - A 1 3 * A 3 1) - A 0 1 * (A 1 0 * A 3 3 - A 1 3 * A 3 0) + A 0 3 * (A 1 0 * A 3 1 - A 1 1 * A 3 0))
      + (A 0 0 * (A 1 1 * A 4 4 - A 1 4 * A 4 1) - A 0 1 * (A 1 0 * A 4 4 - A 1 4 * A 4 0) + A 0 4 * (A 1 0 * A 4 1 - A 1 1 * A 4 0))
      + (A 0 0 * (A 1 1 * A 5 5 - A 1 5 * A 5 1) - A 0 1 * (A 1 0 * A 5 5 - A 1 5 * A 5 0) + A 0 5 * (A 1 0 * A 5 1 - A 1 1 * A 5 0))
      + (A 1 1 * (A 2 2 * A 3 3 - A 2 3 * A 3 2) - A 1 2 * (A 2 1 * A 3 3 - A 2 3 * A 3 1) + A 1 3 * (A 2 1 * A 3 2 - A 2 2 * A 3 1))
      + (A 1 1 * (A 2 2 * A 4 4 - A 2 4 * A 4 2) - A 1 2 * (A 2 1 * A 4 4 - A 2 4 * A 4 1) + A 1 4 * (A 2 1 * A 4 2 - A 2 2 * A 4 1))
      + (A 1 1 * (A 2 2 * A 5 5 - A 2 5 * A 5 2) - A 1 2 * (A 2 1 * A 5 5 - A 2 5 * A 5 1) + A 1 5 * (A 2 1 * A 5 2 - A 2 2 * A 5 1))
      + (A 1 1 * (A 3 3 * A 4 4 - A 3 4 * A 4 3) - A 1 3 * (A 3 1 * A 4 4 - A 3 4 * A 4 1) + A 1 4 * (A 3 1 * A 4 3 - A 3 3 * A 4 1))
      + (A 1 1 * (A 3 3 * A 5 5 - A 3 5 * A 5 3) - A 1 3 * (A 3 1 * A 5 5 - A 3 5 * A 5 1) + A 1 5 * (A 3 1 * A 5 3 - A 3 3 * A 5 1))
      + (A 1 1 * (A 4 4 * A 5 5 - A 4 5 * A 5 4) - A 1 4 * (A 4 1 * A 5 5 - A 4 5 * A 5 1) + A 1 5 * (A 4 1 * A 5 4 - A 4 4 * A 5 1)) := by
  simp +decide only [principalThreeSum, puncturedChart, Matrix.of_apply, reduceIte,
    ite_false, zero_mul, mul_zero, sub_zero, add_zero, zero_add]
  ring

/-- The punctured difference at atom 2, in entries.  No hypothesis on `A`. -/
theorem principalThreeSum_sub_punctured_entries_2 (A : Matrix (Fin 6) (Fin 6) ℝ) :
    principalThreeSum A - principalThreeSum (puncturedChart A 2)
      = (A 0 0 * (A 1 1 * A 2 2 - A 1 2 * A 2 1) - A 0 1 * (A 1 0 * A 2 2 - A 1 2 * A 2 0) + A 0 2 * (A 1 0 * A 2 1 - A 1 1 * A 2 0))
      + (A 0 0 * (A 2 2 * A 3 3 - A 2 3 * A 3 2) - A 0 2 * (A 2 0 * A 3 3 - A 2 3 * A 3 0) + A 0 3 * (A 2 0 * A 3 2 - A 2 2 * A 3 0))
      + (A 0 0 * (A 2 2 * A 4 4 - A 2 4 * A 4 2) - A 0 2 * (A 2 0 * A 4 4 - A 2 4 * A 4 0) + A 0 4 * (A 2 0 * A 4 2 - A 2 2 * A 4 0))
      + (A 0 0 * (A 2 2 * A 5 5 - A 2 5 * A 5 2) - A 0 2 * (A 2 0 * A 5 5 - A 2 5 * A 5 0) + A 0 5 * (A 2 0 * A 5 2 - A 2 2 * A 5 0))
      + (A 1 1 * (A 2 2 * A 3 3 - A 2 3 * A 3 2) - A 1 2 * (A 2 1 * A 3 3 - A 2 3 * A 3 1) + A 1 3 * (A 2 1 * A 3 2 - A 2 2 * A 3 1))
      + (A 1 1 * (A 2 2 * A 4 4 - A 2 4 * A 4 2) - A 1 2 * (A 2 1 * A 4 4 - A 2 4 * A 4 1) + A 1 4 * (A 2 1 * A 4 2 - A 2 2 * A 4 1))
      + (A 1 1 * (A 2 2 * A 5 5 - A 2 5 * A 5 2) - A 1 2 * (A 2 1 * A 5 5 - A 2 5 * A 5 1) + A 1 5 * (A 2 1 * A 5 2 - A 2 2 * A 5 1))
      + (A 2 2 * (A 3 3 * A 4 4 - A 3 4 * A 4 3) - A 2 3 * (A 3 2 * A 4 4 - A 3 4 * A 4 2) + A 2 4 * (A 3 2 * A 4 3 - A 3 3 * A 4 2))
      + (A 2 2 * (A 3 3 * A 5 5 - A 3 5 * A 5 3) - A 2 3 * (A 3 2 * A 5 5 - A 3 5 * A 5 2) + A 2 5 * (A 3 2 * A 5 3 - A 3 3 * A 5 2))
      + (A 2 2 * (A 4 4 * A 5 5 - A 4 5 * A 5 4) - A 2 4 * (A 4 2 * A 5 5 - A 4 5 * A 5 2) + A 2 5 * (A 4 2 * A 5 4 - A 4 4 * A 5 2)) := by
  simp +decide only [principalThreeSum, puncturedChart, Matrix.of_apply, reduceIte,
    ite_false, zero_mul, mul_zero, sub_zero, add_zero, zero_add]
  ring

/-- The punctured difference at atom 3, in entries.  No hypothesis on `A`. -/
theorem principalThreeSum_sub_punctured_entries_3 (A : Matrix (Fin 6) (Fin 6) ℝ) :
    principalThreeSum A - principalThreeSum (puncturedChart A 3)
      = (A 0 0 * (A 1 1 * A 3 3 - A 1 3 * A 3 1) - A 0 1 * (A 1 0 * A 3 3 - A 1 3 * A 3 0) + A 0 3 * (A 1 0 * A 3 1 - A 1 1 * A 3 0))
      + (A 0 0 * (A 2 2 * A 3 3 - A 2 3 * A 3 2) - A 0 2 * (A 2 0 * A 3 3 - A 2 3 * A 3 0) + A 0 3 * (A 2 0 * A 3 2 - A 2 2 * A 3 0))
      + (A 0 0 * (A 3 3 * A 4 4 - A 3 4 * A 4 3) - A 0 3 * (A 3 0 * A 4 4 - A 3 4 * A 4 0) + A 0 4 * (A 3 0 * A 4 3 - A 3 3 * A 4 0))
      + (A 0 0 * (A 3 3 * A 5 5 - A 3 5 * A 5 3) - A 0 3 * (A 3 0 * A 5 5 - A 3 5 * A 5 0) + A 0 5 * (A 3 0 * A 5 3 - A 3 3 * A 5 0))
      + (A 1 1 * (A 2 2 * A 3 3 - A 2 3 * A 3 2) - A 1 2 * (A 2 1 * A 3 3 - A 2 3 * A 3 1) + A 1 3 * (A 2 1 * A 3 2 - A 2 2 * A 3 1))
      + (A 1 1 * (A 3 3 * A 4 4 - A 3 4 * A 4 3) - A 1 3 * (A 3 1 * A 4 4 - A 3 4 * A 4 1) + A 1 4 * (A 3 1 * A 4 3 - A 3 3 * A 4 1))
      + (A 1 1 * (A 3 3 * A 5 5 - A 3 5 * A 5 3) - A 1 3 * (A 3 1 * A 5 5 - A 3 5 * A 5 1) + A 1 5 * (A 3 1 * A 5 3 - A 3 3 * A 5 1))
      + (A 2 2 * (A 3 3 * A 4 4 - A 3 4 * A 4 3) - A 2 3 * (A 3 2 * A 4 4 - A 3 4 * A 4 2) + A 2 4 * (A 3 2 * A 4 3 - A 3 3 * A 4 2))
      + (A 2 2 * (A 3 3 * A 5 5 - A 3 5 * A 5 3) - A 2 3 * (A 3 2 * A 5 5 - A 3 5 * A 5 2) + A 2 5 * (A 3 2 * A 5 3 - A 3 3 * A 5 2))
      + (A 3 3 * (A 4 4 * A 5 5 - A 4 5 * A 5 4) - A 3 4 * (A 4 3 * A 5 5 - A 4 5 * A 5 3) + A 3 5 * (A 4 3 * A 5 4 - A 4 4 * A 5 3)) := by
  simp +decide only [principalThreeSum, puncturedChart, Matrix.of_apply, reduceIte,
    ite_false, zero_mul, mul_zero, sub_zero, add_zero, zero_add]
  ring

/-- The punctured difference at atom 4, in entries.  No hypothesis on `A`. -/
theorem principalThreeSum_sub_punctured_entries_4 (A : Matrix (Fin 6) (Fin 6) ℝ) :
    principalThreeSum A - principalThreeSum (puncturedChart A 4)
      = (A 0 0 * (A 1 1 * A 4 4 - A 1 4 * A 4 1) - A 0 1 * (A 1 0 * A 4 4 - A 1 4 * A 4 0) + A 0 4 * (A 1 0 * A 4 1 - A 1 1 * A 4 0))
      + (A 0 0 * (A 2 2 * A 4 4 - A 2 4 * A 4 2) - A 0 2 * (A 2 0 * A 4 4 - A 2 4 * A 4 0) + A 0 4 * (A 2 0 * A 4 2 - A 2 2 * A 4 0))
      + (A 0 0 * (A 3 3 * A 4 4 - A 3 4 * A 4 3) - A 0 3 * (A 3 0 * A 4 4 - A 3 4 * A 4 0) + A 0 4 * (A 3 0 * A 4 3 - A 3 3 * A 4 0))
      + (A 0 0 * (A 4 4 * A 5 5 - A 4 5 * A 5 4) - A 0 4 * (A 4 0 * A 5 5 - A 4 5 * A 5 0) + A 0 5 * (A 4 0 * A 5 4 - A 4 4 * A 5 0))
      + (A 1 1 * (A 2 2 * A 4 4 - A 2 4 * A 4 2) - A 1 2 * (A 2 1 * A 4 4 - A 2 4 * A 4 1) + A 1 4 * (A 2 1 * A 4 2 - A 2 2 * A 4 1))
      + (A 1 1 * (A 3 3 * A 4 4 - A 3 4 * A 4 3) - A 1 3 * (A 3 1 * A 4 4 - A 3 4 * A 4 1) + A 1 4 * (A 3 1 * A 4 3 - A 3 3 * A 4 1))
      + (A 1 1 * (A 4 4 * A 5 5 - A 4 5 * A 5 4) - A 1 4 * (A 4 1 * A 5 5 - A 4 5 * A 5 1) + A 1 5 * (A 4 1 * A 5 4 - A 4 4 * A 5 1))
      + (A 2 2 * (A 3 3 * A 4 4 - A 3 4 * A 4 3) - A 2 3 * (A 3 2 * A 4 4 - A 3 4 * A 4 2) + A 2 4 * (A 3 2 * A 4 3 - A 3 3 * A 4 2))
      + (A 2 2 * (A 4 4 * A 5 5 - A 4 5 * A 5 4) - A 2 4 * (A 4 2 * A 5 5 - A 4 5 * A 5 2) + A 2 5 * (A 4 2 * A 5 4 - A 4 4 * A 5 2))
      + (A 3 3 * (A 4 4 * A 5 5 - A 4 5 * A 5 4) - A 3 4 * (A 4 3 * A 5 5 - A 4 5 * A 5 3) + A 3 5 * (A 4 3 * A 5 4 - A 4 4 * A 5 3)) := by
  simp +decide only [principalThreeSum, puncturedChart, Matrix.of_apply, reduceIte,
    ite_false, zero_mul, mul_zero, sub_zero, add_zero, zero_add]
  ring

/-- The punctured difference at atom 5, in entries.  No hypothesis on `A`. -/
theorem principalThreeSum_sub_punctured_entries_5 (A : Matrix (Fin 6) (Fin 6) ℝ) :
    principalThreeSum A - principalThreeSum (puncturedChart A 5)
      = (A 0 0 * (A 1 1 * A 5 5 - A 1 5 * A 5 1) - A 0 1 * (A 1 0 * A 5 5 - A 1 5 * A 5 0) + A 0 5 * (A 1 0 * A 5 1 - A 1 1 * A 5 0))
      + (A 0 0 * (A 2 2 * A 5 5 - A 2 5 * A 5 2) - A 0 2 * (A 2 0 * A 5 5 - A 2 5 * A 5 0) + A 0 5 * (A 2 0 * A 5 2 - A 2 2 * A 5 0))
      + (A 0 0 * (A 3 3 * A 5 5 - A 3 5 * A 5 3) - A 0 3 * (A 3 0 * A 5 5 - A 3 5 * A 5 0) + A 0 5 * (A 3 0 * A 5 3 - A 3 3 * A 5 0))
      + (A 0 0 * (A 4 4 * A 5 5 - A 4 5 * A 5 4) - A 0 4 * (A 4 0 * A 5 5 - A 4 5 * A 5 0) + A 0 5 * (A 4 0 * A 5 4 - A 4 4 * A 5 0))
      + (A 1 1 * (A 2 2 * A 5 5 - A 2 5 * A 5 2) - A 1 2 * (A 2 1 * A 5 5 - A 2 5 * A 5 1) + A 1 5 * (A 2 1 * A 5 2 - A 2 2 * A 5 1))
      + (A 1 1 * (A 3 3 * A 5 5 - A 3 5 * A 5 3) - A 1 3 * (A 3 1 * A 5 5 - A 3 5 * A 5 1) + A 1 5 * (A 3 1 * A 5 3 - A 3 3 * A 5 1))
      + (A 1 1 * (A 4 4 * A 5 5 - A 4 5 * A 5 4) - A 1 4 * (A 4 1 * A 5 5 - A 4 5 * A 5 1) + A 1 5 * (A 4 1 * A 5 4 - A 4 4 * A 5 1))
      + (A 2 2 * (A 3 3 * A 5 5 - A 3 5 * A 5 3) - A 2 3 * (A 3 2 * A 5 5 - A 3 5 * A 5 2) + A 2 5 * (A 3 2 * A 5 3 - A 3 3 * A 5 2))
      + (A 2 2 * (A 4 4 * A 5 5 - A 4 5 * A 5 4) - A 2 4 * (A 4 2 * A 5 5 - A 4 5 * A 5 2) + A 2 5 * (A 4 2 * A 5 4 - A 4 4 * A 5 2))
      + (A 3 3 * (A 4 4 * A 5 5 - A 4 5 * A 5 4) - A 3 4 * (A 4 3 * A 5 5 - A 4 5 * A 5 3) + A 3 5 * (A 4 3 * A 5 4 - A 4 4 * A 5 3)) := by
  simp +decide only [principalThreeSum, puncturedChart, Matrix.of_apply, reduceIte,
    ite_false, zero_mul, mul_zero, sub_zero, add_zero, zero_add]
  ring


/-- The ten triples that hold a given atom. -/
def atomTriples (c : Fin 6) : Finset (Finset (Fin 6)) :=
  uniformTriples.filter (fun C => c ∈ C)

/-- The sum of the ten triple determinants that hold a given atom. -/
noncomputable def uniformAtomDetSum (D : WeightedDesign 6 3) (c : Fin 6) : ℝ :=
  ∑ C ∈ atomTriples c, uniformTripleDet D C

theorem card_atomTriples (c : Fin 6) : (atomTriples c).card = 10 := by
  fin_cases c <;> decide

theorem atomTriples_subset (c : Fin 6) : atomTriples c ⊆ uniformTriples :=
  Finset.filter_subset _ _

theorem uniformAtomDetSum_eq_0 (D : WeightedDesign 6 3) :
    uniformAtomDetSum D 0 = projectionOfDesign D 0 0 / 6 - 23 / 108 := by
  have henum : atomTriples 0 = {{0, 1, 2}, {0, 1, 3}, {0, 1, 4}, {0, 1, 5}, {0, 2, 3}, {0, 2, 4}, {0, 2, 5}, {0, 3, 4}, {0, 3, 5}, {0, 4, 5}} := by decide
  have hsum : uniformAtomDetSum D 0
      = (uniformGap D 0 0 * (uniformGap D 1 1 * uniformGap D 2 2 - uniformGap D 1 2 * uniformGap D 2 1) - uniformGap D 0 1 * (uniformGap D 1 0 * uniformGap D 2 2 - uniformGap D 1 2 * uniformGap D 2 0) + uniformGap D 0 2 * (uniformGap D 1 0 * uniformGap D 2 1 - uniformGap D 1 1 * uniformGap D 2 0))
          + (uniformGap D 0 0 * (uniformGap D 1 1 * uniformGap D 3 3 - uniformGap D 1 3 * uniformGap D 3 1) - uniformGap D 0 1 * (uniformGap D 1 0 * uniformGap D 3 3 - uniformGap D 1 3 * uniformGap D 3 0) + uniformGap D 0 3 * (uniformGap D 1 0 * uniformGap D 3 1 - uniformGap D 1 1 * uniformGap D 3 0))
          + (uniformGap D 0 0 * (uniformGap D 1 1 * uniformGap D 4 4 - uniformGap D 1 4 * uniformGap D 4 1) - uniformGap D 0 1 * (uniformGap D 1 0 * uniformGap D 4 4 - uniformGap D 1 4 * uniformGap D 4 0) + uniformGap D 0 4 * (uniformGap D 1 0 * uniformGap D 4 1 - uniformGap D 1 1 * uniformGap D 4 0))
          + (uniformGap D 0 0 * (uniformGap D 1 1 * uniformGap D 5 5 - uniformGap D 1 5 * uniformGap D 5 1) - uniformGap D 0 1 * (uniformGap D 1 0 * uniformGap D 5 5 - uniformGap D 1 5 * uniformGap D 5 0) + uniformGap D 0 5 * (uniformGap D 1 0 * uniformGap D 5 1 - uniformGap D 1 1 * uniformGap D 5 0))
          + (uniformGap D 0 0 * (uniformGap D 2 2 * uniformGap D 3 3 - uniformGap D 2 3 * uniformGap D 3 2) - uniformGap D 0 2 * (uniformGap D 2 0 * uniformGap D 3 3 - uniformGap D 2 3 * uniformGap D 3 0) + uniformGap D 0 3 * (uniformGap D 2 0 * uniformGap D 3 2 - uniformGap D 2 2 * uniformGap D 3 0))
          + (uniformGap D 0 0 * (uniformGap D 2 2 * uniformGap D 4 4 - uniformGap D 2 4 * uniformGap D 4 2) - uniformGap D 0 2 * (uniformGap D 2 0 * uniformGap D 4 4 - uniformGap D 2 4 * uniformGap D 4 0) + uniformGap D 0 4 * (uniformGap D 2 0 * uniformGap D 4 2 - uniformGap D 2 2 * uniformGap D 4 0))
          + (uniformGap D 0 0 * (uniformGap D 2 2 * uniformGap D 5 5 - uniformGap D 2 5 * uniformGap D 5 2) - uniformGap D 0 2 * (uniformGap D 2 0 * uniformGap D 5 5 - uniformGap D 2 5 * uniformGap D 5 0) + uniformGap D 0 5 * (uniformGap D 2 0 * uniformGap D 5 2 - uniformGap D 2 2 * uniformGap D 5 0))
          + (uniformGap D 0 0 * (uniformGap D 3 3 * uniformGap D 4 4 - uniformGap D 3 4 * uniformGap D 4 3) - uniformGap D 0 3 * (uniformGap D 3 0 * uniformGap D 4 4 - uniformGap D 3 4 * uniformGap D 4 0) + uniformGap D 0 4 * (uniformGap D 3 0 * uniformGap D 4 3 - uniformGap D 3 3 * uniformGap D 4 0))
          + (uniformGap D 0 0 * (uniformGap D 3 3 * uniformGap D 5 5 - uniformGap D 3 5 * uniformGap D 5 3) - uniformGap D 0 3 * (uniformGap D 3 0 * uniformGap D 5 5 - uniformGap D 3 5 * uniformGap D 5 0) + uniformGap D 0 5 * (uniformGap D 3 0 * uniformGap D 5 3 - uniformGap D 3 3 * uniformGap D 5 0))
          + (uniformGap D 0 0 * (uniformGap D 4 4 * uniformGap D 5 5 - uniformGap D 4 5 * uniformGap D 5 4) - uniformGap D 0 4 * (uniformGap D 4 0 * uniformGap D 5 5 - uniformGap D 4 5 * uniformGap D 5 0) + uniformGap D 0 5 * (uniformGap D 4 0 * uniformGap D 5 4 - uniformGap D 4 4 * uniformGap D 5 0)) := by
    rw [uniformAtomDetSum, henum]
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]
    simp only [uniformTripleDet_explicit_012, uniformTripleDet_explicit_013, uniformTripleDet_explicit_014, uniformTripleDet_explicit_015, uniformTripleDet_explicit_023, uniformTripleDet_explicit_024, uniformTripleDet_explicit_025, uniformTripleDet_explicit_034, uniformTripleDet_explicit_035, uniformTripleDet_explicit_045]
    ring
  rw [hsum, ← principalThreeSum_sub_punctured_entries_0 (uniformGap D),
    principalThreeSum_sub_punctured D 0]

theorem uniformAtomDetSum_eq_1 (D : WeightedDesign 6 3) :
    uniformAtomDetSum D 1 = projectionOfDesign D 1 1 / 6 - 23 / 108 := by
  have henum : atomTriples 1 = {{0, 1, 2}, {0, 1, 3}, {0, 1, 4}, {0, 1, 5}, {1, 2, 3}, {1, 2, 4}, {1, 2, 5}, {1, 3, 4}, {1, 3, 5}, {1, 4, 5}} := by decide
  have hsum : uniformAtomDetSum D 1
      = (uniformGap D 0 0 * (uniformGap D 1 1 * uniformGap D 2 2 - uniformGap D 1 2 * uniformGap D 2 1) - uniformGap D 0 1 * (uniformGap D 1 0 * uniformGap D 2 2 - uniformGap D 1 2 * uniformGap D 2 0) + uniformGap D 0 2 * (uniformGap D 1 0 * uniformGap D 2 1 - uniformGap D 1 1 * uniformGap D 2 0))
          + (uniformGap D 0 0 * (uniformGap D 1 1 * uniformGap D 3 3 - uniformGap D 1 3 * uniformGap D 3 1) - uniformGap D 0 1 * (uniformGap D 1 0 * uniformGap D 3 3 - uniformGap D 1 3 * uniformGap D 3 0) + uniformGap D 0 3 * (uniformGap D 1 0 * uniformGap D 3 1 - uniformGap D 1 1 * uniformGap D 3 0))
          + (uniformGap D 0 0 * (uniformGap D 1 1 * uniformGap D 4 4 - uniformGap D 1 4 * uniformGap D 4 1) - uniformGap D 0 1 * (uniformGap D 1 0 * uniformGap D 4 4 - uniformGap D 1 4 * uniformGap D 4 0) + uniformGap D 0 4 * (uniformGap D 1 0 * uniformGap D 4 1 - uniformGap D 1 1 * uniformGap D 4 0))
          + (uniformGap D 0 0 * (uniformGap D 1 1 * uniformGap D 5 5 - uniformGap D 1 5 * uniformGap D 5 1) - uniformGap D 0 1 * (uniformGap D 1 0 * uniformGap D 5 5 - uniformGap D 1 5 * uniformGap D 5 0) + uniformGap D 0 5 * (uniformGap D 1 0 * uniformGap D 5 1 - uniformGap D 1 1 * uniformGap D 5 0))
          + (uniformGap D 1 1 * (uniformGap D 2 2 * uniformGap D 3 3 - uniformGap D 2 3 * uniformGap D 3 2) - uniformGap D 1 2 * (uniformGap D 2 1 * uniformGap D 3 3 - uniformGap D 2 3 * uniformGap D 3 1) + uniformGap D 1 3 * (uniformGap D 2 1 * uniformGap D 3 2 - uniformGap D 2 2 * uniformGap D 3 1))
          + (uniformGap D 1 1 * (uniformGap D 2 2 * uniformGap D 4 4 - uniformGap D 2 4 * uniformGap D 4 2) - uniformGap D 1 2 * (uniformGap D 2 1 * uniformGap D 4 4 - uniformGap D 2 4 * uniformGap D 4 1) + uniformGap D 1 4 * (uniformGap D 2 1 * uniformGap D 4 2 - uniformGap D 2 2 * uniformGap D 4 1))
          + (uniformGap D 1 1 * (uniformGap D 2 2 * uniformGap D 5 5 - uniformGap D 2 5 * uniformGap D 5 2) - uniformGap D 1 2 * (uniformGap D 2 1 * uniformGap D 5 5 - uniformGap D 2 5 * uniformGap D 5 1) + uniformGap D 1 5 * (uniformGap D 2 1 * uniformGap D 5 2 - uniformGap D 2 2 * uniformGap D 5 1))
          + (uniformGap D 1 1 * (uniformGap D 3 3 * uniformGap D 4 4 - uniformGap D 3 4 * uniformGap D 4 3) - uniformGap D 1 3 * (uniformGap D 3 1 * uniformGap D 4 4 - uniformGap D 3 4 * uniformGap D 4 1) + uniformGap D 1 4 * (uniformGap D 3 1 * uniformGap D 4 3 - uniformGap D 3 3 * uniformGap D 4 1))
          + (uniformGap D 1 1 * (uniformGap D 3 3 * uniformGap D 5 5 - uniformGap D 3 5 * uniformGap D 5 3) - uniformGap D 1 3 * (uniformGap D 3 1 * uniformGap D 5 5 - uniformGap D 3 5 * uniformGap D 5 1) + uniformGap D 1 5 * (uniformGap D 3 1 * uniformGap D 5 3 - uniformGap D 3 3 * uniformGap D 5 1))
          + (uniformGap D 1 1 * (uniformGap D 4 4 * uniformGap D 5 5 - uniformGap D 4 5 * uniformGap D 5 4) - uniformGap D 1 4 * (uniformGap D 4 1 * uniformGap D 5 5 - uniformGap D 4 5 * uniformGap D 5 1) + uniformGap D 1 5 * (uniformGap D 4 1 * uniformGap D 5 4 - uniformGap D 4 4 * uniformGap D 5 1)) := by
    rw [uniformAtomDetSum, henum]
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]
    simp only [uniformTripleDet_explicit_012, uniformTripleDet_explicit_013, uniformTripleDet_explicit_014, uniformTripleDet_explicit_015, uniformTripleDet_explicit_123, uniformTripleDet_explicit_124, uniformTripleDet_explicit_125, uniformTripleDet_explicit_134, uniformTripleDet_explicit_135, uniformTripleDet_explicit_145]
    ring
  rw [hsum, ← principalThreeSum_sub_punctured_entries_1 (uniformGap D),
    principalThreeSum_sub_punctured D 1]

theorem uniformAtomDetSum_eq_2 (D : WeightedDesign 6 3) :
    uniformAtomDetSum D 2 = projectionOfDesign D 2 2 / 6 - 23 / 108 := by
  have henum : atomTriples 2 = {{0, 1, 2}, {0, 2, 3}, {0, 2, 4}, {0, 2, 5}, {1, 2, 3}, {1, 2, 4}, {1, 2, 5}, {2, 3, 4}, {2, 3, 5}, {2, 4, 5}} := by decide
  have hsum : uniformAtomDetSum D 2
      = (uniformGap D 0 0 * (uniformGap D 1 1 * uniformGap D 2 2 - uniformGap D 1 2 * uniformGap D 2 1) - uniformGap D 0 1 * (uniformGap D 1 0 * uniformGap D 2 2 - uniformGap D 1 2 * uniformGap D 2 0) + uniformGap D 0 2 * (uniformGap D 1 0 * uniformGap D 2 1 - uniformGap D 1 1 * uniformGap D 2 0))
          + (uniformGap D 0 0 * (uniformGap D 2 2 * uniformGap D 3 3 - uniformGap D 2 3 * uniformGap D 3 2) - uniformGap D 0 2 * (uniformGap D 2 0 * uniformGap D 3 3 - uniformGap D 2 3 * uniformGap D 3 0) + uniformGap D 0 3 * (uniformGap D 2 0 * uniformGap D 3 2 - uniformGap D 2 2 * uniformGap D 3 0))
          + (uniformGap D 0 0 * (uniformGap D 2 2 * uniformGap D 4 4 - uniformGap D 2 4 * uniformGap D 4 2) - uniformGap D 0 2 * (uniformGap D 2 0 * uniformGap D 4 4 - uniformGap D 2 4 * uniformGap D 4 0) + uniformGap D 0 4 * (uniformGap D 2 0 * uniformGap D 4 2 - uniformGap D 2 2 * uniformGap D 4 0))
          + (uniformGap D 0 0 * (uniformGap D 2 2 * uniformGap D 5 5 - uniformGap D 2 5 * uniformGap D 5 2) - uniformGap D 0 2 * (uniformGap D 2 0 * uniformGap D 5 5 - uniformGap D 2 5 * uniformGap D 5 0) + uniformGap D 0 5 * (uniformGap D 2 0 * uniformGap D 5 2 - uniformGap D 2 2 * uniformGap D 5 0))
          + (uniformGap D 1 1 * (uniformGap D 2 2 * uniformGap D 3 3 - uniformGap D 2 3 * uniformGap D 3 2) - uniformGap D 1 2 * (uniformGap D 2 1 * uniformGap D 3 3 - uniformGap D 2 3 * uniformGap D 3 1) + uniformGap D 1 3 * (uniformGap D 2 1 * uniformGap D 3 2 - uniformGap D 2 2 * uniformGap D 3 1))
          + (uniformGap D 1 1 * (uniformGap D 2 2 * uniformGap D 4 4 - uniformGap D 2 4 * uniformGap D 4 2) - uniformGap D 1 2 * (uniformGap D 2 1 * uniformGap D 4 4 - uniformGap D 2 4 * uniformGap D 4 1) + uniformGap D 1 4 * (uniformGap D 2 1 * uniformGap D 4 2 - uniformGap D 2 2 * uniformGap D 4 1))
          + (uniformGap D 1 1 * (uniformGap D 2 2 * uniformGap D 5 5 - uniformGap D 2 5 * uniformGap D 5 2) - uniformGap D 1 2 * (uniformGap D 2 1 * uniformGap D 5 5 - uniformGap D 2 5 * uniformGap D 5 1) + uniformGap D 1 5 * (uniformGap D 2 1 * uniformGap D 5 2 - uniformGap D 2 2 * uniformGap D 5 1))
          + (uniformGap D 2 2 * (uniformGap D 3 3 * uniformGap D 4 4 - uniformGap D 3 4 * uniformGap D 4 3) - uniformGap D 2 3 * (uniformGap D 3 2 * uniformGap D 4 4 - uniformGap D 3 4 * uniformGap D 4 2) + uniformGap D 2 4 * (uniformGap D 3 2 * uniformGap D 4 3 - uniformGap D 3 3 * uniformGap D 4 2))
          + (uniformGap D 2 2 * (uniformGap D 3 3 * uniformGap D 5 5 - uniformGap D 3 5 * uniformGap D 5 3) - uniformGap D 2 3 * (uniformGap D 3 2 * uniformGap D 5 5 - uniformGap D 3 5 * uniformGap D 5 2) + uniformGap D 2 5 * (uniformGap D 3 2 * uniformGap D 5 3 - uniformGap D 3 3 * uniformGap D 5 2))
          + (uniformGap D 2 2 * (uniformGap D 4 4 * uniformGap D 5 5 - uniformGap D 4 5 * uniformGap D 5 4) - uniformGap D 2 4 * (uniformGap D 4 2 * uniformGap D 5 5 - uniformGap D 4 5 * uniformGap D 5 2) + uniformGap D 2 5 * (uniformGap D 4 2 * uniformGap D 5 4 - uniformGap D 4 4 * uniformGap D 5 2)) := by
    rw [uniformAtomDetSum, henum]
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]
    simp only [uniformTripleDet_explicit_012, uniformTripleDet_explicit_023, uniformTripleDet_explicit_024, uniformTripleDet_explicit_025, uniformTripleDet_explicit_123, uniformTripleDet_explicit_124, uniformTripleDet_explicit_125, uniformTripleDet_explicit_234, uniformTripleDet_explicit_235, uniformTripleDet_explicit_245]
    ring
  rw [hsum, ← principalThreeSum_sub_punctured_entries_2 (uniformGap D),
    principalThreeSum_sub_punctured D 2]

theorem uniformAtomDetSum_eq_3 (D : WeightedDesign 6 3) :
    uniformAtomDetSum D 3 = projectionOfDesign D 3 3 / 6 - 23 / 108 := by
  have henum : atomTriples 3 = {{0, 1, 3}, {0, 2, 3}, {0, 3, 4}, {0, 3, 5}, {1, 2, 3}, {1, 3, 4}, {1, 3, 5}, {2, 3, 4}, {2, 3, 5}, {3, 4, 5}} := by decide
  have hsum : uniformAtomDetSum D 3
      = (uniformGap D 0 0 * (uniformGap D 1 1 * uniformGap D 3 3 - uniformGap D 1 3 * uniformGap D 3 1) - uniformGap D 0 1 * (uniformGap D 1 0 * uniformGap D 3 3 - uniformGap D 1 3 * uniformGap D 3 0) + uniformGap D 0 3 * (uniformGap D 1 0 * uniformGap D 3 1 - uniformGap D 1 1 * uniformGap D 3 0))
          + (uniformGap D 0 0 * (uniformGap D 2 2 * uniformGap D 3 3 - uniformGap D 2 3 * uniformGap D 3 2) - uniformGap D 0 2 * (uniformGap D 2 0 * uniformGap D 3 3 - uniformGap D 2 3 * uniformGap D 3 0) + uniformGap D 0 3 * (uniformGap D 2 0 * uniformGap D 3 2 - uniformGap D 2 2 * uniformGap D 3 0))
          + (uniformGap D 0 0 * (uniformGap D 3 3 * uniformGap D 4 4 - uniformGap D 3 4 * uniformGap D 4 3) - uniformGap D 0 3 * (uniformGap D 3 0 * uniformGap D 4 4 - uniformGap D 3 4 * uniformGap D 4 0) + uniformGap D 0 4 * (uniformGap D 3 0 * uniformGap D 4 3 - uniformGap D 3 3 * uniformGap D 4 0))
          + (uniformGap D 0 0 * (uniformGap D 3 3 * uniformGap D 5 5 - uniformGap D 3 5 * uniformGap D 5 3) - uniformGap D 0 3 * (uniformGap D 3 0 * uniformGap D 5 5 - uniformGap D 3 5 * uniformGap D 5 0) + uniformGap D 0 5 * (uniformGap D 3 0 * uniformGap D 5 3 - uniformGap D 3 3 * uniformGap D 5 0))
          + (uniformGap D 1 1 * (uniformGap D 2 2 * uniformGap D 3 3 - uniformGap D 2 3 * uniformGap D 3 2) - uniformGap D 1 2 * (uniformGap D 2 1 * uniformGap D 3 3 - uniformGap D 2 3 * uniformGap D 3 1) + uniformGap D 1 3 * (uniformGap D 2 1 * uniformGap D 3 2 - uniformGap D 2 2 * uniformGap D 3 1))
          + (uniformGap D 1 1 * (uniformGap D 3 3 * uniformGap D 4 4 - uniformGap D 3 4 * uniformGap D 4 3) - uniformGap D 1 3 * (uniformGap D 3 1 * uniformGap D 4 4 - uniformGap D 3 4 * uniformGap D 4 1) + uniformGap D 1 4 * (uniformGap D 3 1 * uniformGap D 4 3 - uniformGap D 3 3 * uniformGap D 4 1))
          + (uniformGap D 1 1 * (uniformGap D 3 3 * uniformGap D 5 5 - uniformGap D 3 5 * uniformGap D 5 3) - uniformGap D 1 3 * (uniformGap D 3 1 * uniformGap D 5 5 - uniformGap D 3 5 * uniformGap D 5 1) + uniformGap D 1 5 * (uniformGap D 3 1 * uniformGap D 5 3 - uniformGap D 3 3 * uniformGap D 5 1))
          + (uniformGap D 2 2 * (uniformGap D 3 3 * uniformGap D 4 4 - uniformGap D 3 4 * uniformGap D 4 3) - uniformGap D 2 3 * (uniformGap D 3 2 * uniformGap D 4 4 - uniformGap D 3 4 * uniformGap D 4 2) + uniformGap D 2 4 * (uniformGap D 3 2 * uniformGap D 4 3 - uniformGap D 3 3 * uniformGap D 4 2))
          + (uniformGap D 2 2 * (uniformGap D 3 3 * uniformGap D 5 5 - uniformGap D 3 5 * uniformGap D 5 3) - uniformGap D 2 3 * (uniformGap D 3 2 * uniformGap D 5 5 - uniformGap D 3 5 * uniformGap D 5 2) + uniformGap D 2 5 * (uniformGap D 3 2 * uniformGap D 5 3 - uniformGap D 3 3 * uniformGap D 5 2))
          + (uniformGap D 3 3 * (uniformGap D 4 4 * uniformGap D 5 5 - uniformGap D 4 5 * uniformGap D 5 4) - uniformGap D 3 4 * (uniformGap D 4 3 * uniformGap D 5 5 - uniformGap D 4 5 * uniformGap D 5 3) + uniformGap D 3 5 * (uniformGap D 4 3 * uniformGap D 5 4 - uniformGap D 4 4 * uniformGap D 5 3)) := by
    rw [uniformAtomDetSum, henum]
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]
    simp only [uniformTripleDet_explicit_013, uniformTripleDet_explicit_023, uniformTripleDet_explicit_034, uniformTripleDet_explicit_035, uniformTripleDet_explicit_123, uniformTripleDet_explicit_134, uniformTripleDet_explicit_135, uniformTripleDet_explicit_234, uniformTripleDet_explicit_235, uniformTripleDet_explicit_345]
    ring
  rw [hsum, ← principalThreeSum_sub_punctured_entries_3 (uniformGap D),
    principalThreeSum_sub_punctured D 3]

theorem uniformAtomDetSum_eq_4 (D : WeightedDesign 6 3) :
    uniformAtomDetSum D 4 = projectionOfDesign D 4 4 / 6 - 23 / 108 := by
  have henum : atomTriples 4 = {{0, 1, 4}, {0, 2, 4}, {0, 3, 4}, {0, 4, 5}, {1, 2, 4}, {1, 3, 4}, {1, 4, 5}, {2, 3, 4}, {2, 4, 5}, {3, 4, 5}} := by decide
  have hsum : uniformAtomDetSum D 4
      = (uniformGap D 0 0 * (uniformGap D 1 1 * uniformGap D 4 4 - uniformGap D 1 4 * uniformGap D 4 1) - uniformGap D 0 1 * (uniformGap D 1 0 * uniformGap D 4 4 - uniformGap D 1 4 * uniformGap D 4 0) + uniformGap D 0 4 * (uniformGap D 1 0 * uniformGap D 4 1 - uniformGap D 1 1 * uniformGap D 4 0))
          + (uniformGap D 0 0 * (uniformGap D 2 2 * uniformGap D 4 4 - uniformGap D 2 4 * uniformGap D 4 2) - uniformGap D 0 2 * (uniformGap D 2 0 * uniformGap D 4 4 - uniformGap D 2 4 * uniformGap D 4 0) + uniformGap D 0 4 * (uniformGap D 2 0 * uniformGap D 4 2 - uniformGap D 2 2 * uniformGap D 4 0))
          + (uniformGap D 0 0 * (uniformGap D 3 3 * uniformGap D 4 4 - uniformGap D 3 4 * uniformGap D 4 3) - uniformGap D 0 3 * (uniformGap D 3 0 * uniformGap D 4 4 - uniformGap D 3 4 * uniformGap D 4 0) + uniformGap D 0 4 * (uniformGap D 3 0 * uniformGap D 4 3 - uniformGap D 3 3 * uniformGap D 4 0))
          + (uniformGap D 0 0 * (uniformGap D 4 4 * uniformGap D 5 5 - uniformGap D 4 5 * uniformGap D 5 4) - uniformGap D 0 4 * (uniformGap D 4 0 * uniformGap D 5 5 - uniformGap D 4 5 * uniformGap D 5 0) + uniformGap D 0 5 * (uniformGap D 4 0 * uniformGap D 5 4 - uniformGap D 4 4 * uniformGap D 5 0))
          + (uniformGap D 1 1 * (uniformGap D 2 2 * uniformGap D 4 4 - uniformGap D 2 4 * uniformGap D 4 2) - uniformGap D 1 2 * (uniformGap D 2 1 * uniformGap D 4 4 - uniformGap D 2 4 * uniformGap D 4 1) + uniformGap D 1 4 * (uniformGap D 2 1 * uniformGap D 4 2 - uniformGap D 2 2 * uniformGap D 4 1))
          + (uniformGap D 1 1 * (uniformGap D 3 3 * uniformGap D 4 4 - uniformGap D 3 4 * uniformGap D 4 3) - uniformGap D 1 3 * (uniformGap D 3 1 * uniformGap D 4 4 - uniformGap D 3 4 * uniformGap D 4 1) + uniformGap D 1 4 * (uniformGap D 3 1 * uniformGap D 4 3 - uniformGap D 3 3 * uniformGap D 4 1))
          + (uniformGap D 1 1 * (uniformGap D 4 4 * uniformGap D 5 5 - uniformGap D 4 5 * uniformGap D 5 4) - uniformGap D 1 4 * (uniformGap D 4 1 * uniformGap D 5 5 - uniformGap D 4 5 * uniformGap D 5 1) + uniformGap D 1 5 * (uniformGap D 4 1 * uniformGap D 5 4 - uniformGap D 4 4 * uniformGap D 5 1))
          + (uniformGap D 2 2 * (uniformGap D 3 3 * uniformGap D 4 4 - uniformGap D 3 4 * uniformGap D 4 3) - uniformGap D 2 3 * (uniformGap D 3 2 * uniformGap D 4 4 - uniformGap D 3 4 * uniformGap D 4 2) + uniformGap D 2 4 * (uniformGap D 3 2 * uniformGap D 4 3 - uniformGap D 3 3 * uniformGap D 4 2))
          + (uniformGap D 2 2 * (uniformGap D 4 4 * uniformGap D 5 5 - uniformGap D 4 5 * uniformGap D 5 4) - uniformGap D 2 4 * (uniformGap D 4 2 * uniformGap D 5 5 - uniformGap D 4 5 * uniformGap D 5 2) + uniformGap D 2 5 * (uniformGap D 4 2 * uniformGap D 5 4 - uniformGap D 4 4 * uniformGap D 5 2))
          + (uniformGap D 3 3 * (uniformGap D 4 4 * uniformGap D 5 5 - uniformGap D 4 5 * uniformGap D 5 4) - uniformGap D 3 4 * (uniformGap D 4 3 * uniformGap D 5 5 - uniformGap D 4 5 * uniformGap D 5 3) + uniformGap D 3 5 * (uniformGap D 4 3 * uniformGap D 5 4 - uniformGap D 4 4 * uniformGap D 5 3)) := by
    rw [uniformAtomDetSum, henum]
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]
    simp only [uniformTripleDet_explicit_014, uniformTripleDet_explicit_024, uniformTripleDet_explicit_034, uniformTripleDet_explicit_045, uniformTripleDet_explicit_124, uniformTripleDet_explicit_134, uniformTripleDet_explicit_145, uniformTripleDet_explicit_234, uniformTripleDet_explicit_245, uniformTripleDet_explicit_345]
    ring
  rw [hsum, ← principalThreeSum_sub_punctured_entries_4 (uniformGap D),
    principalThreeSum_sub_punctured D 4]

theorem uniformAtomDetSum_eq_5 (D : WeightedDesign 6 3) :
    uniformAtomDetSum D 5 = projectionOfDesign D 5 5 / 6 - 23 / 108 := by
  have henum : atomTriples 5 = {{0, 1, 5}, {0, 2, 5}, {0, 3, 5}, {0, 4, 5}, {1, 2, 5}, {1, 3, 5}, {1, 4, 5}, {2, 3, 5}, {2, 4, 5}, {3, 4, 5}} := by decide
  have hsum : uniformAtomDetSum D 5
      = (uniformGap D 0 0 * (uniformGap D 1 1 * uniformGap D 5 5 - uniformGap D 1 5 * uniformGap D 5 1) - uniformGap D 0 1 * (uniformGap D 1 0 * uniformGap D 5 5 - uniformGap D 1 5 * uniformGap D 5 0) + uniformGap D 0 5 * (uniformGap D 1 0 * uniformGap D 5 1 - uniformGap D 1 1 * uniformGap D 5 0))
          + (uniformGap D 0 0 * (uniformGap D 2 2 * uniformGap D 5 5 - uniformGap D 2 5 * uniformGap D 5 2) - uniformGap D 0 2 * (uniformGap D 2 0 * uniformGap D 5 5 - uniformGap D 2 5 * uniformGap D 5 0) + uniformGap D 0 5 * (uniformGap D 2 0 * uniformGap D 5 2 - uniformGap D 2 2 * uniformGap D 5 0))
          + (uniformGap D 0 0 * (uniformGap D 3 3 * uniformGap D 5 5 - uniformGap D 3 5 * uniformGap D 5 3) - uniformGap D 0 3 * (uniformGap D 3 0 * uniformGap D 5 5 - uniformGap D 3 5 * uniformGap D 5 0) + uniformGap D 0 5 * (uniformGap D 3 0 * uniformGap D 5 3 - uniformGap D 3 3 * uniformGap D 5 0))
          + (uniformGap D 0 0 * (uniformGap D 4 4 * uniformGap D 5 5 - uniformGap D 4 5 * uniformGap D 5 4) - uniformGap D 0 4 * (uniformGap D 4 0 * uniformGap D 5 5 - uniformGap D 4 5 * uniformGap D 5 0) + uniformGap D 0 5 * (uniformGap D 4 0 * uniformGap D 5 4 - uniformGap D 4 4 * uniformGap D 5 0))
          + (uniformGap D 1 1 * (uniformGap D 2 2 * uniformGap D 5 5 - uniformGap D 2 5 * uniformGap D 5 2) - uniformGap D 1 2 * (uniformGap D 2 1 * uniformGap D 5 5 - uniformGap D 2 5 * uniformGap D 5 1) + uniformGap D 1 5 * (uniformGap D 2 1 * uniformGap D 5 2 - uniformGap D 2 2 * uniformGap D 5 1))
          + (uniformGap D 1 1 * (uniformGap D 3 3 * uniformGap D 5 5 - uniformGap D 3 5 * uniformGap D 5 3) - uniformGap D 1 3 * (uniformGap D 3 1 * uniformGap D 5 5 - uniformGap D 3 5 * uniformGap D 5 1) + uniformGap D 1 5 * (uniformGap D 3 1 * uniformGap D 5 3 - uniformGap D 3 3 * uniformGap D 5 1))
          + (uniformGap D 1 1 * (uniformGap D 4 4 * uniformGap D 5 5 - uniformGap D 4 5 * uniformGap D 5 4) - uniformGap D 1 4 * (uniformGap D 4 1 * uniformGap D 5 5 - uniformGap D 4 5 * uniformGap D 5 1) + uniformGap D 1 5 * (uniformGap D 4 1 * uniformGap D 5 4 - uniformGap D 4 4 * uniformGap D 5 1))
          + (uniformGap D 2 2 * (uniformGap D 3 3 * uniformGap D 5 5 - uniformGap D 3 5 * uniformGap D 5 3) - uniformGap D 2 3 * (uniformGap D 3 2 * uniformGap D 5 5 - uniformGap D 3 5 * uniformGap D 5 2) + uniformGap D 2 5 * (uniformGap D 3 2 * uniformGap D 5 3 - uniformGap D 3 3 * uniformGap D 5 2))
          + (uniformGap D 2 2 * (uniformGap D 4 4 * uniformGap D 5 5 - uniformGap D 4 5 * uniformGap D 5 4) - uniformGap D 2 4 * (uniformGap D 4 2 * uniformGap D 5 5 - uniformGap D 4 5 * uniformGap D 5 2) + uniformGap D 2 5 * (uniformGap D 4 2 * uniformGap D 5 4 - uniformGap D 4 4 * uniformGap D 5 2))
          + (uniformGap D 3 3 * (uniformGap D 4 4 * uniformGap D 5 5 - uniformGap D 4 5 * uniformGap D 5 4) - uniformGap D 3 4 * (uniformGap D 4 3 * uniformGap D 5 5 - uniformGap D 4 5 * uniformGap D 5 3) + uniformGap D 3 5 * (uniformGap D 4 3 * uniformGap D 5 4 - uniformGap D 4 4 * uniformGap D 5 3)) := by
    rw [uniformAtomDetSum, henum]
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]
    simp only [uniformTripleDet_explicit_015, uniformTripleDet_explicit_025, uniformTripleDet_explicit_035, uniformTripleDet_explicit_045, uniformTripleDet_explicit_125, uniformTripleDet_explicit_135, uniformTripleDet_explicit_145, uniformTripleDet_explicit_235, uniformTripleDet_explicit_245, uniformTripleDet_explicit_345]
    ring
  rw [hsum, ← principalThreeSum_sub_punctured_entries_5 (uniformGap D),
    principalThreeSum_sub_punctured D 5]

/-- **THE ATOM LAW.**  The ten triple determinants that hold atom `c` total
`s_c / 6 - 23 / 108`, an AFFINE function of that atom's share alone.  Design blind, and the
proof reads only `Gtz.uniformGap_mul_self` and the trace of the chart.  The same computation
over `ℂ` gives the same answer, so the law is field blind too.

The measurement agrees to `2e-77` over 600 Haar charts in each field.  Reproduction:
`JULIA_NO_SLOT=1 julia --project=. -t 1 scratchpad/fakecrux/sh3_atomsum.jl`. -/
theorem uniformAtomDetSum_eq (D : WeightedDesign 6 3) (c : Fin 6) :
    uniformAtomDetSum D c = projectionOfDesign D c c / 6 - 23 / 108 := by
  fin_cases c
  · exact uniformAtomDetSum_eq_0 D
  · exact uniformAtomDetSum_eq_1 D
  · exact uniformAtomDetSum_eq_2 D
  · exact uniformAtomDetSum_eq_3 D
  · exact uniformAtomDetSum_eq_4 D
  · exact uniformAtomDetSum_eq_5 D

/-- **THE SHARPENED MEAN BOUND.**  Some triple has determinant at least `s_c/60 - 23/1080`, at
EVERY atom `c`.  At equal shares this is exactly the landed mean bound `-7/540`, and at every
other chart the largest share makes it STRICTLY better.  At split tie A it reads `-2/189` and
at split ties B, C and D it reads `-1/108`, against the mean bound `-7/540`. -/
theorem exists_uniformTripleDet_ge_share_bound (D : WeightedDesign 6 3) (c : Fin 6) :
    ∃ C ∈ uniformTriples, projectionOfDesign D c c / 60 - 23 / 1080 ≤ uniformTripleDet D C := by
  by_contra hbad
  simp only [not_exists, not_and, not_le] at hbad
  have hne : (atomTriples c).Nonempty := by
    rw [← Finset.card_pos, card_atomTriples c]; norm_num
  have hlt : ∑ C ∈ atomTriples c, uniformTripleDet D C
      < ∑ _C ∈ atomTriples c, (projectionOfDesign D c c / 60 - 23 / 1080) :=
    Finset.sum_lt_sum_of_nonempty hne fun C hC => hbad C (atomTriples_subset c hC)
  rw [← uniformAtomDetSum, uniformAtomDetSum_eq D c, Finset.sum_const, card_atomTriples c,
    nsmul_eq_mul] at hlt
  norm_num at hlt
  linarith


/-- The ten triples that AVOID a given atom. -/
def coAtomTriples (c : Fin 6) : Finset (Finset (Fin 6)) :=
  uniformTriples.filter (fun C => ¬ c ∈ C)

theorem card_coAtomTriples (c : Fin 6) : (coAtomTriples c).card = 10 := by
  fin_cases c <;> decide

theorem coAtomTriples_subset (c : Fin 6) : coAtomTriples c ⊆ uniformTriples :=
  Finset.filter_subset _ _

/-- **THE AVOIDING ATOM SUM.**  The ten triple determinants that AVOID atom `c` total
`-5/108 - s_c/6`.  It is the atom law read the other way, and it needs only the landed total
`Gtz.sum_uniformTripleDet` on top of the atom law. -/
theorem coAtomDetSum_eq (D : WeightedDesign 6 3) (c : Fin 6) :
    ∑ C ∈ coAtomTriples c, uniformTripleDet D C
      = -(5 / 108) - projectionOfDesign D c c / 6 := by
  have h := Finset.sum_filter_add_sum_filter_not uniformTriples (fun C => c ∈ C)
    (uniformTripleDet D)
  rw [sum_uniformTripleDet D] at h
  rw [coAtomTriples]
  have hatom : ∑ C ∈ uniformTriples.filter (fun C => c ∈ C), uniformTripleDet D C
      = projectionOfDesign D c c / 6 - 23 / 108 := by
    rw [← atomTriples, ← uniformAtomDetSum, uniformAtomDetSum_eq D c]
  rw [hatom] at h
  linarith

/-- **THE SECOND SHARPENED MEAN BOUND.**  Some triple has determinant at least
`-1/216 - s_c/60`, at EVERY atom `c`.  At equal shares this is again exactly `-7/540`, and the
SMALLEST share makes it strictly better.  Together with
`Gtz.exists_uniformTripleDet_ge_share_bound` it reads `-1/108` at split ties B, C and D and
`-2/189` at split tie A, against the landed mean bound `-7/540`. -/
theorem exists_uniformTripleDet_ge_coshare_bound (D : WeightedDesign 6 3) (c : Fin 6) :
    ∃ C ∈ uniformTriples, -(1 / 216) - projectionOfDesign D c c / 60 ≤ uniformTripleDet D C := by
  by_contra hbad
  simp only [not_exists, not_and, not_le] at hbad
  have hne : (coAtomTriples c).Nonempty := by
    rw [← Finset.card_pos, card_coAtomTriples c]; norm_num
  have hlt : ∑ C ∈ coAtomTriples c, uniformTripleDet D C
      < ∑ _C ∈ coAtomTriples c, (-(1 / 216) - projectionOfDesign D c c / 60) :=
    Finset.sum_lt_sum_of_nonempty hne fun C hC => hbad C (coAtomTriples_subset c hC)
  rw [coAtomDetSum_eq D c, Finset.sum_const, card_coAtomTriples c, nsmul_eq_mul] at hlt
  norm_num at hlt
  linarith

end Gtz
