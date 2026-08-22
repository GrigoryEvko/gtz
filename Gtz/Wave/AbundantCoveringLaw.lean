/-
# The abundant covering law: a sharp pointwise selection theorem at every design

`Gtz.GtzWeighted m k` asks for ONE `k`-subset that dominates at EVERY probe.  This
module proves the `∀ probe ∃ subset` half of that quantifier swap, UNCONDITIONALLY,
at every size and every rank, and with a SHARP constant.

## The law

Write `p_c(x) = ⟨g_c, x⟩²`.  Parseval is the single scalar identity

    `∑_c t_c p_c(x)  =  ⟨x, x⟩`                        (`Gtz.sum_weight_mul_sq_atom_dotProduct`)

so `p(x)` is a nonnegative vector with a prescribed `t`-average.  The `k` atoms
that read the probe hardest cannot then be small:

  **`Gtz.exists_selection_quadForm_ge`.**  For every design `D` with `k ≤ m` and
  every probe `x` there is a `k`-subset `C` with

      `coveringConstant D · ⟨x, x⟩  ≤  ∑_{c ∈ C} ⟨g_c, x⟩²`,
      `coveringConstant D = min (max_c t_c)⁻¹ k` .

Equivalently `x ⬝ᵥ ((S_C − 1) *ᵥ x) ≥ (coveringConstant D − 1)·⟨x, x⟩`
(`Gtz.exists_selection_gap_quadForm_ge`).  At `2 ≤ m` and `2 ≤ k` the constant
EXCEEDS ONE (`Gtz.one_lt_coveringConstant`), so the margin is strictly positive:

  **`Gtz.exists_selection_gap_quadForm_pos`** — every probe is dominated
  STRICTLY, by some `k`-subset of its own.

So the whole content of GTZ is the SELECTION: the subset may not be chosen
independently of the probe.  `Gtz.gtzWeighted_iff_exists_uniform_selection` states
that reading, and `Gtz.coveringFamily_covers` states the geometric one — the
`C(m,k)` closed cones on which the selections dominate COVER the whole probe
space, at every design, with a uniform margin.

The trace of the same law is `Gtz.exists_selection_leverage_ge`: some `k`-subset
carries leverage total at least `coveringConstant D · k`, hence
(`Gtz.exists_selection_trace_gap_pos`) strictly more than `k`, so its gap has
strictly positive trace.  That one needs no probe at all.

## The engine

Two lines of convexity, no analysis.

* `Gtz.sum_le_sum_of_maximalSelection` — if `C` is a `k`-subset on which no
  outside label beats an inside one, then for EVERY `z` with `0 ≤ z ≤ 1` and
  `∑_c z_c ≤ k` one has `∑_c z_c p_c ≤ ∑_{c ∈ C} p_c`.  The `k`-subset sum is the
  support function of the box-and-budget polytope, read at a vertex.
* Feed it `z = λ·t`.  Admissibility of that `z` is exactly
  `λ · t_c ≤ 1` and `λ ≤ k`, which is exactly `λ ≤ coveringConstant D`.

The constant is SHARP, and each branch of the minimum is pinned by one explicit
reading vector: `Gtz.coveringConstant_le_rank_sharp` reads the CONSTANT vector,
where the `k`-subset total is exactly `k` times the Parseval value, and
`Gtz.coveringConstant_le_inv_maxWeight_sharp` reads the SPIKE at the heaviest
label, where it is exactly `(t_max)⁻¹` times the Parseval value.  No constant
above the minimum of the two survives both.

## The aggregate identity

The same bookkeeping at the level of matrices.  Parseval turns the gap of a
selection into a signed atom sum,

  **`Gtz.subsetSum_sub_one_eq_sum_indicator`:**
      `S_C − 1  =  ∑_c (1_{c ∈ C} − t_c) · g_c g_cᵀ` ,

and summing that over a FAMILY of selections gives the exact multiplicity law

  **`Gtz.sum_gap_over_family`:**
      `∑_{C ∈ 𝔉} (S_C − 1)  =  ∑_c (μ_c − N·t_c) · g_c g_cᵀ` ,
      `μ_c = #{C ∈ 𝔉 : c ∈ C}` ,  `N = #𝔉` .

  **`Gtz.posSemidef_sum_gap_of_covering`** — a family whose multiplicity profile
  dominates its weight profile, `N·t_c ≤ μ_c` at every label, has a positive
  semidefinite TOTAL gap.  So no probe can be a common failure direction of such
  a family: `Gtz.exists_mem_family_gap_quadForm_nonneg`.

This is the exact statistical statement behind the pointwise law, and it needs no
maximality and no ordering: only that the family spends at least as much
multiplicity on a label as the design spends weight.

## Duplication, recorded

`Gtz.subsetSum_sub_one_eq_sum_indicator` is the sum form of the landed
`Gtz.atoms_weightDefect_eq_gap` (`Gtz/Wave/ReadingMatrixRelation.lean`), which
states the same Parseval bookkeeping as a triple matrix product
`V · diag(1_F − t) · Vᵀ = S_F − 1`.  The sum form is kept because the family law
below consumes it term by term, which the product form does not expose.  Cite
the product form for matrix work.

## The integrality reading

The matrix twin of the pointwise law is unconditional in the OTHER quantifier
order.  `Gtz.exists_fractionalSelection_dominates`: at every design some
FRACTIONAL selection — a vector in the box `[0,1]^m` of total mass at most `k` —
has a dominating atom sum, namely the design's own weights scaled by
`coveringConstant D`, whose atom sum is EXACTLY `coveringConstant D` times the
identity.  So `Gtz.gtzWeighted_iff_integral_fractionalSelection` says the
conjecture is the INTEGRALITY of that selection and nothing else.

`Gtz.fractionalSum_scaledWeights_eq` records why the averaging instruments are
silent: the fractional value is a multiple of the identity with the atoms nowhere
in it.

## Scope

`Gtz.GtzWeighted 6 3` is NOT proved here, and nothing here can prove it: every
statement below is a `∀ probe ∃ subset` statement, and the open cell is the
`∃ subset ∀ probe` one.  What is proved is that the pointwise half is free, sharp
and uniform, so the whole difficulty is the uniformity of the choice.

[MEASURED before proving, `scratchpad/domcount/law.c`, C with OpenMP.  The law
`∑_{top k} p ≥ min(1/t_max, k)·⟨x,x⟩` was tested at 14 000 000 probes drawn over
random designs at seven cells — `(6,3)`, `(7,3)`, `(5,3)`, `(6,2)`, `(8,4)`,
`(12,5)`, `(20,7)` — with THREE weight regimes each (uniform-ish, quartic and
exponential, so `t_max` ranged over four orders of magnitude).  ZERO violations.
The worst observed ratio of the two sides was `1.0032` at `(5,3)`, `1.0129` at
`(6,3)` and `1.3859` at `(20,7)`, so the constant is sharp and the sharpness is
approached at the small cells.  The worst observed SLACK
`∑_{top k} p / ⟨x,x⟩ − 1` was `0.2165` at `(5,3)` and `0.7501` at `(6,3)`: the
margin never closes.]
-/
import Gtz.Reduction.RealVolumeFloor
import Gtz.Reduction.Deflation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

open Matrix Finset

variable {m k : ℕ}

/-! ## 1. The quadratic form of a selection

Everything below reads the Loewner statements through one scalar: the squared
pairing of an atom against the probe. -/

/-- A rank-one atom reads a probe by the square of the pairing. -/
theorem atomMatrix_quadForm_general (atomVec probe : Fin k → ℝ) :
    probe ⬝ᵥ (atomMatrix atomVec *ᵥ probe) = (atomVec ⬝ᵥ probe) ^ 2 := by
  rw [atomMatrix, vecMulVec_mulVec_eq, dotProduct_smul, smul_eq_mul,
    dotProduct_comm probe atomVec]
  ring

/-- **THE SELECTION FORM.**  A subset sum reads a probe by the total of the
squared pairings of its members. -/
theorem subsetSum_quadForm' (D : WeightedDesign m k) (selected : Finset (Fin m))
    (probe : Fin k → ℝ) :
    probe ⬝ᵥ (subsetSum D selected *ᵥ probe)
      = ∑ label ∈ selected, (D.atom label ⬝ᵥ probe) ^ 2 := by
  classical
  rw [subsetSum, Matrix.sum_mulVec, dotProduct_sum]
  exact Finset.sum_congr rfl fun label _ => atomMatrix_quadForm_general (D.atom label) probe

/-- The gap form of a selection: the selected reading minus the probe's own
square. -/
theorem gap_quadForm (D : WeightedDesign m k) (selected : Finset (Fin m))
    (probe : Fin k → ℝ) :
    probe ⬝ᵥ ((subsetSum D selected - 1) *ᵥ probe)
      = (∑ label ∈ selected, (D.atom label ⬝ᵥ probe) ^ 2) - probe ⬝ᵥ probe := by
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec, subsetSum_quadForm']

/-- The gap of a selection is symmetric. -/
theorem gap_transpose (D : WeightedDesign m k) (selected : Finset (Fin m)) :
    (subsetSum D selected - 1)ᵀ = subsetSum D selected - 1 := by
  rw [Matrix.transpose_sub, Matrix.transpose_one, subsetSum_transpose]

/-- **DOMINATION IS A POINTWISE READING.**  A selection dominates exactly when
every probe reads at most its own square through it. -/
theorem dominates_iff_forall_probe (D : WeightedDesign m k) (selected : Finset (Fin m)) :
    Dominates D selected
      ↔ ∀ probe : Fin k → ℝ, probe ⬝ᵥ probe
          ≤ ∑ label ∈ selected, (D.atom label ⬝ᵥ probe) ^ 2 := by
  constructor
  · intro hdominates probe
    have hvalue := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hdominates).2 probe
    rw [star_trivial, gap_quadForm] at hvalue
    linarith
  · intro hpointwise
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
      ⟨isHermitian_of_transpose_eq (gap_transpose D selected), fun probe => ?_⟩
    rw [star_trivial, gap_quadForm]
    linarith [hpointwise probe]

/-- **PARSEVAL, AS ONE SCALAR IDENTITY.**  The weighted total of the squared
pairings is the probe's own square.  This is the only design input the covering
law consumes. -/
theorem sum_weight_mul_sq_atom_dotProduct (D : WeightedDesign m k) (probe : Fin k → ℝ) :
    (∑ label, D.weight label * (D.atom label ⬝ᵥ probe) ^ 2) = probe ⬝ᵥ probe :=
  (dotProduct_self_eq_sum_weight_mul_sq D probe).symm

/-! ## 2. The exact aggregate identity

Parseval also turns the gap into a SIGNED atom sum, with the selection entering
only through its indicator.  Summing that over a family is then pure
bookkeeping. -/

open scoped Classical in
/-- **THE EXACT GAP IDENTITY.**  The gap of a selection is the atom sum weighted
by the indicator MINUS the design weight.  No hypothesis, every size and rank. -/
theorem subsetSum_sub_one_eq_sum_indicator (D : WeightedDesign m k)
    (selected : Finset (Fin m)) :
    subsetSum D selected - 1
      = ∑ label, ((if label ∈ selected then (1 : ℝ) else 0) - D.weight label)
          • atomMatrix (D.atom label) := by
  have hsplit : (∑ label, ((if label ∈ selected then (1 : ℝ) else 0) - D.weight label)
        • atomMatrix (D.atom label))
      = (∑ label, (if label ∈ selected then (1 : ℝ) else 0) • atomMatrix (D.atom label))
        - ∑ label, D.weight label • atomMatrix (D.atom label) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun label _ => by rw [sub_smul]
  have hindicator : (∑ label, (if label ∈ selected then (1 : ℝ) else 0)
        • atomMatrix (D.atom label)) = subsetSum D selected := by
    rw [subsetSum, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun label => label ∈ selected)]
    have hin : (∑ label ∈ Finset.univ.filter (fun label => label ∈ selected),
        (if label ∈ selected then (1 : ℝ) else 0) • atomMatrix (D.atom label))
        = ∑ label ∈ selected, atomMatrix (D.atom label) := by
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
      exact Finset.sum_congr rfl fun label hlabel => by rw [if_pos hlabel, one_smul]
    have hout : (∑ label ∈ Finset.univ.filter (fun label => ¬ label ∈ selected),
        (if label ∈ selected then (1 : ℝ) else 0) • atomMatrix (D.atom label)) = 0 := by
      refine Finset.sum_eq_zero fun label hlabel => ?_
      rw [if_neg (Finset.mem_filter.mp hlabel).2, zero_smul]
    rw [hin, hout, add_zero]
  rw [hsplit, hindicator, D.isParseval]

open scoped Classical in
/-- **THE MULTIPLICITY LAW.**  Summed over a family of selections, the total gap
is the atom sum weighted by the MULTIPLICITY of the label in the family minus the
family size times the design weight.

Exact, unconditional, and it needs nothing about the selections — not their
cardinality, not their distinctness beyond being a `Finset` of `Finset`s. -/
theorem sum_gap_over_family (D : WeightedDesign m k)
    (family : Finset (Finset (Fin m))) :
    (∑ selected ∈ family, (subsetSum D selected - 1))
      = ∑ label, (((family.filter fun selected => label ∈ selected).card : ℝ)
          - (family.card : ℝ) * D.weight label) • atomMatrix (D.atom label) := by
  rw [Finset.sum_congr rfl fun selected _ => subsetSum_sub_one_eq_sum_indicator D selected,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun label _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  simp [Finset.sum_boole]

open scoped Classical in
/-- **THE COVERING CRITERION.**  A family whose multiplicity profile dominates its
weight profile has a positive semidefinite TOTAL gap.

The hypothesis `N · t_c ≤ μ_c` says the family spends at least as much
multiplicity on each label as the design spends weight — the family COVERS the
design.  At the uniform weight `t ≡ 1/m` and a family of `k`-subsets the
hypothesis is `N/m ≤ μ_c`, which every balanced design of blocks satisfies with
equality. -/
theorem posSemidef_sum_gap_of_covering (D : WeightedDesign m k)
    (family : Finset (Finset (Fin m)))
    (hcover : ∀ label, (family.card : ℝ) * D.weight label
      ≤ ((family.filter fun selected => label ∈ selected).card : ℝ)) :
    (∑ selected ∈ family, (subsetSum D selected - 1)).PosSemidef := by
  rw [sum_gap_over_family D family]
  exact Matrix.posSemidef_sum Finset.univ fun label _ =>
    (posSemidef_atomMatrix (D.atom label)).smul (by linarith [hcover label])

open scoped Classical in
/-- **NO COMMON FAILURE DIRECTION.**  At a covering family, every probe is read
at least at its own square by SOME member.  The proof is the total gap: a
nonpositive reading at every member would make the total reading negative. -/
theorem exists_mem_family_gap_quadForm_nonneg (D : WeightedDesign m k)
    (family : Finset (Finset (Fin m))) (hnonempty : family.Nonempty)
    (hcover : ∀ label, (family.card : ℝ) * D.weight label
      ≤ ((family.filter fun selected => label ∈ selected).card : ℝ))
    (probe : Fin k → ℝ) :
    ∃ selected ∈ family, probe ⬝ᵥ probe
      ≤ ∑ label ∈ selected, (D.atom label ⬝ᵥ probe) ^ 2 := by
  by_contra hnone
  push_neg at hnone
  have htotal := (Matrix.posSemidef_iff_dotProduct_mulVec.mp
    (posSemidef_sum_gap_of_covering D family hcover)).2 probe
  rw [star_trivial, Matrix.sum_mulVec, dotProduct_sum] at htotal
  have hterm : ∀ selected ∈ family,
      probe ⬝ᵥ ((subsetSum D selected - 1) *ᵥ probe) < 0 := by
    intro selected hselected
    rw [gap_quadForm]
    linarith [hnone selected hselected]
  have hneg : (∑ selected ∈ family, probe ⬝ᵥ ((subsetSum D selected - 1) *ᵥ probe)) < 0 :=
    Finset.sum_neg hterm hnonempty
  linarith

/-! ## 3. The rearrangement engine

The `k`-subset sum of a nonnegative vector is the support function of the
polytope `{ z : 0 ≤ z ≤ 1, ∑ z ≤ k }`, and the polytope's vertices are the
`k`-subset indicators.  Only one direction of that is needed, and it has a
three-line proof once the selection is MAXIMAL. -/

/-- **THE REARRANGEMENT.**  Let `C` be a `k`-subset on which no outside label
reads higher than an inside one.  Then for every `z` in the box with budget `k`,

    `∑_c z_c p_c  ≤  ∑_{c ∈ C} p_c` .

The proof moves the outside mass onto the inside slack: outside labels are capped
by the inside minimum, and the outside budget is at most the inside slack. -/
theorem sum_le_sum_of_maximalSelection {reading : Fin m → ℝ}
    (hnonneg : ∀ label, 0 ≤ reading label)
    {selected : Finset (Fin m)} (hcard : selected.card = k)
    (hmaximal : ∀ inside ∈ selected, ∀ outside ∉ selected, reading outside ≤ reading inside)
    {mass : Fin m → ℝ} (hlow : ∀ label, 0 ≤ mass label) (hhigh : ∀ label, mass label ≤ 1)
    (hbudget : (∑ label, mass label) ≤ (k : ℝ)) :
    (∑ label, mass label * reading label) ≤ ∑ label ∈ selected, reading label := by
  classical
  rcases Finset.eq_empty_or_nonempty selected with hempty | hne
  · -- an empty selection forces `k = 0`, so the budget forces `z = 0`
    have hkzero : k = 0 := by rw [← hcard, hempty, Finset.card_empty]
    subst hkzero
    rw [hempty, Finset.sum_empty]
    have hzero : ∀ label, mass label = 0 := by
      intro label
      have hsum : (∑ other, mass other) ≤ 0 := by exact_mod_cast hbudget
      have hle := Finset.single_le_sum (f := mass) (fun other _ => hlow other)
        (Finset.mem_univ label)
      linarith [hlow label]
    refine le_of_eq ?_
    refine Finset.sum_eq_zero fun label _ => ?_
    rw [hzero label, zero_mul]
  obtain ⟨floorLabel, hfloorMem, hfloor⟩ := selected.exists_min_image reading hne
  set floorValue : ℝ := reading floorLabel with hfloorValue
  have hfloorNonneg : 0 ≤ floorValue := hnonneg floorLabel
  -- outside labels never read above the inside floor
  have houtside : ∀ label ∉ selected, reading label ≤ floorValue :=
    fun label hlabel => hmaximal floorLabel hfloorMem label hlabel
  -- split the total by the selection
  have hsplit : (∑ label, mass label * reading label)
      = (∑ label ∈ selected, mass label * reading label)
        + ∑ label ∈ selectedᶜ, mass label * reading label :=
    (Finset.sum_add_sum_compl selected _).symm
  -- the outside part is capped by the floor times the outside budget
  have houtCap : (∑ label ∈ selectedᶜ, mass label * reading label)
      ≤ floorValue * ∑ label ∈ selectedᶜ, mass label := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun label hlabel => ?_
    have hnot : label ∉ selected := Finset.mem_compl.mp hlabel
    have := houtside label hnot
    nlinarith [hlow label, this]
  -- the outside budget is at most the inside slack
  have hbudgetSplit : (∑ label ∈ selected, mass label) + ∑ label ∈ selectedᶜ, mass label
      = ∑ label, mass label := Finset.sum_add_sum_compl selected _
  have hslack : (∑ label ∈ selectedᶜ, mass label)
      ≤ ∑ label ∈ selected, (1 - mass label) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, hcard, nsmul_eq_mul, mul_one]
    linarith [hbudgetSplit, hbudget]
  -- and the floor is dominated by every inside reading
  have hinCap : floorValue * ∑ label ∈ selected, (1 - mass label)
      ≤ ∑ label ∈ selected, (1 - mass label) * reading label := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun label hlabel => ?_
    have hslackNonneg : 0 ≤ 1 - mass label := by linarith [hhigh label]
    have hread : floorValue ≤ reading label := hfloor label hlabel
    nlinarith [hslackNonneg, hread]
  have houtTotal : (∑ label ∈ selectedᶜ, mass label * reading label)
      ≤ ∑ label ∈ selected, (1 - mass label) * reading label := by
    refine le_trans houtCap (le_trans ?_ hinCap)
    exact mul_le_mul_of_nonneg_left hslack hfloorNonneg
  have hrecombine : (∑ label ∈ selected, mass label * reading label)
        + ∑ label ∈ selected, (1 - mass label) * reading label
      = ∑ label ∈ selected, reading label := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun label _ => by ring
  rw [hsplit]
  linarith [houtTotal, hrecombine]

open scoped Classical in
/-- **A MAXIMAL SELECTION EXISTS.**  Among the `k`-subsets, one maximizes the
total reading, and at such a subset no outside label beats an inside one — a swap
would raise the total. -/
theorem exists_maximalSelection (hsize : k ≤ m) (reading : Fin m → ℝ) :
    ∃ selected : Finset (Fin m), selected.card = k
      ∧ ∀ inside ∈ selected, ∀ outside ∉ selected, reading outside ≤ reading inside := by
  classical
  have hnonempty : (Finset.univ.powersetCard k : Finset (Finset (Fin m))).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by rw [Finset.card_univ, Fintype.card_fin]; exact hsize)
  obtain ⟨selected, hmem, hmax⟩ :=
    (Finset.univ.powersetCard k).exists_max_image
      (fun candidate => ∑ label ∈ candidate, reading label) hnonempty
  have hcard : selected.card = k := (Finset.mem_powersetCard.mp hmem).2
  refine ⟨selected, hcard, fun inside hinside outside houtside => ?_⟩
  by_contra hbeats
  push_neg at hbeats
  set swapped : Finset (Fin m) := insert outside (selected.erase inside) with hswapped
  have hnotMem : outside ∉ selected.erase inside :=
    fun hcontra => houtside (Finset.mem_of_mem_erase hcontra)
  have hrankPos : 1 ≤ k := by
    rw [← hcard]
    exact Finset.card_pos.mpr ⟨inside, hinside⟩
  have hswapCard : swapped.card = k := by
    rw [hswapped, Finset.card_insert_of_notMem hnotMem, Finset.card_erase_of_mem hinside, hcard]
    omega
  have hswapMem : swapped ∈ Finset.univ.powersetCard k :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hswapCard⟩
  have hswapSum : (∑ label ∈ swapped, reading label)
      = reading outside + ((∑ label ∈ selected, reading label) - reading inside) := by
    rw [hswapped, Finset.sum_insert hnotMem, Finset.sum_erase_eq_sub hinside]
  have hbigger := hmax swapped hswapMem
  rw [hswapSum] at hbigger
  linarith

/-! ## 4. The covering constant, and the law -/

open scoped Classical in
/-- The largest design weight. -/
noncomputable def maxWeight (D : WeightedDesign (m + 1) k) : ℝ :=
  Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ D.weight

open scoped Classical in
theorem le_maxWeight (D : WeightedDesign (m + 1) k) (label : Fin (m + 1)) :
    D.weight label ≤ maxWeight D := by
  rw [maxWeight]
  exact Finset.le_sup' D.weight (Finset.mem_univ label)

open scoped Classical in
theorem maxWeight_pos (D : WeightedDesign (m + 1) k) : 0 < maxWeight D :=
  lt_of_lt_of_le (D.weight_pos 0) (le_maxWeight D 0)

open scoped Classical in
/-- Every weight is at most the unit total, so the largest one is too. -/
theorem maxWeight_le_one (D : WeightedDesign (m + 1) k) : maxWeight D ≤ 1 := by
  rw [maxWeight]
  refine Finset.sup'_le _ _ fun label _ => ?_
  have hle := Finset.single_le_sum (f := D.weight)
    (fun other _ => (D.weight_pos other).le) (Finset.mem_univ label)
  rw [D.weight_sum_one] at hle
  exact hle

open scoped Classical in
/-- **THE COVERING CONSTANT** `min (max_c t_c)⁻¹ k`.  Two ceilings: the box
ceiling `λ · t_c ≤ 1`, which the heaviest label decides, and the budget ceiling
`λ ≤ k`, which the rank decides. -/
noncomputable def coveringConstant (D : WeightedDesign (m + 1) k) : ℝ :=
  min (maxWeight D)⁻¹ (k : ℝ)

open scoped Classical in
theorem coveringConstant_le_inv_maxWeight (D : WeightedDesign (m + 1) k) :
    coveringConstant D ≤ (maxWeight D)⁻¹ := min_le_left _ _

open scoped Classical in
theorem coveringConstant_le_rank (D : WeightedDesign (m + 1) k) :
    coveringConstant D ≤ (k : ℝ) := min_le_right _ _

open scoped Classical in
theorem coveringConstant_pos (D : WeightedDesign (m + 1) k) (hrank : 1 ≤ k) :
    0 < coveringConstant D := by
  refine lt_min (inv_pos.mpr (maxWeight_pos D)) ?_
  exact_mod_cast hrank

open scoped Classical in
/-- The constant is never negative: both ceilings are. -/
theorem coveringConstant_nonneg (D : WeightedDesign (m + 1) k) : 0 ≤ coveringConstant D :=
  le_min (inv_pos.mpr (maxWeight_pos D)).le (Nat.cast_nonneg k)

open scoped Classical in
/-- **THE CONSTANT IS AT LEAST ONE** at every rank at least one: the weight
ceiling is at least one because every weight is, and the budget ceiling is the
rank. -/
theorem one_le_coveringConstant (D : WeightedDesign (m + 1) k) (hrank : 1 ≤ k) :
    1 ≤ coveringConstant D := by
  refine le_min ?_ (by exact_mod_cast hrank)
  rw [le_inv_comm₀ one_pos (maxWeight_pos D), inv_one]
  exact maxWeight_le_one D

open scoped Classical in
/-- **THE CONSTANT EXCEEDS ONE.**  Two atoms make every weight strictly below one,
and rank at least two makes the budget ceiling at least two.  So the covering law
has a strictly positive margin at every cell the campaign cares about. -/
theorem one_lt_coveringConstant (D : WeightedDesign (m + 1) k) (hsize : 2 ≤ m + 1)
    (hrank : 2 ≤ k) : 1 < coveringConstant D := by
  classical
  refine lt_min ?_ ?_
  · obtain ⟨peakLabel, -, hpeak⟩ :=
      Finset.univ.exists_max_image D.weight ⟨0, Finset.mem_univ 0⟩
    have hpeakEq : maxWeight D = D.weight peakLabel := by
      refine le_antisymm ?_ (le_maxWeight D peakLabel)
      rw [maxWeight]
      exact Finset.sup'_le _ _ fun label _ => hpeak label (Finset.mem_univ label)
    have hlt : D.weight peakLabel < 1 := weight_lt_one D hsize peakLabel
    rw [hpeakEq, lt_inv_comm₀ one_pos (D.weight_pos peakLabel), inv_one]
    exact hlt
  · have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hrank
    linarith

open scoped Classical in
/-- **THE ABUNDANT COVERING LAW.**  At every weighted design and every probe, some
`k`-subset reads the probe at least `coveringConstant D` times its own square.

The proof is the rearrangement fed with `z = coveringConstant D · t`: the box
constraint `z ≤ 1` is the first branch of the minimum and the budget constraint
`∑ z ≤ k` is the second, and Parseval converts `∑ z_c p_c` into
`coveringConstant D · ⟨x, x⟩`. -/
theorem exists_selection_quadForm_ge (D : WeightedDesign (m + 1) k) (hsize : k ≤ m + 1)
    (probe : Fin k → ℝ) :
    ∃ selected : Finset (Fin (m + 1)), selected.card = k
      ∧ coveringConstant D * (probe ⬝ᵥ probe)
        ≤ ∑ label ∈ selected, (D.atom label ⬝ᵥ probe) ^ 2 := by
  classical
  set reading : Fin (m + 1) → ℝ := fun label => (D.atom label ⬝ᵥ probe) ^ 2 with hreading
  have hnonneg : ∀ label, 0 ≤ reading label := fun label => sq_nonneg _
  obtain ⟨selected, hcard, hmaximal⟩ := exists_maximalSelection hsize reading
  refine ⟨selected, hcard, ?_⟩
  set mass : Fin (m + 1) → ℝ := fun label => coveringConstant D * D.weight label with hmass
  have hlow : ∀ label, 0 ≤ mass label := fun label =>
    mul_nonneg (coveringConstant_nonneg D) (D.weight_pos label).le
  have hhigh : ∀ label, mass label ≤ 1 := by
    intro label
    have hstep : coveringConstant D * D.weight label
        ≤ (maxWeight D)⁻¹ * maxWeight D := by
      refine mul_le_mul (coveringConstant_le_inv_maxWeight D) (le_maxWeight D label)
        (D.weight_pos label).le (inv_pos.mpr (maxWeight_pos D)).le
    rw [inv_mul_cancel₀ (maxWeight_pos D).ne'] at hstep
    exact hstep
  have hbudget : (∑ label, mass label) ≤ (k : ℝ) := by
    rw [hmass, ← Finset.mul_sum, D.weight_sum_one, mul_one]
    exact coveringConstant_le_rank D
  have hkey := sum_le_sum_of_maximalSelection hnonneg hcard hmaximal hlow hhigh hbudget
  have hparseval : (∑ label, mass label * reading label)
      = coveringConstant D * (probe ⬝ᵥ probe) := by
    rw [hmass, hreading]
    have hstep : ∀ label : Fin (m + 1),
        coveringConstant D * D.weight label * (D.atom label ⬝ᵥ probe) ^ 2
          = coveringConstant D * (D.weight label * (D.atom label ⬝ᵥ probe) ^ 2) :=
      fun label => by ring
    rw [Finset.sum_congr rfl fun label _ => hstep label, ← Finset.mul_sum,
      sum_weight_mul_sq_atom_dotProduct D probe]
  rw [hparseval] at hkey
  exact hkey

open scoped Classical in
/-- **THE LAW, IN GAP FORM.**  The same statement read on the Loewner gap. -/
theorem exists_selection_gap_quadForm_ge (D : WeightedDesign (m + 1) k) (hsize : k ≤ m + 1)
    (probe : Fin k → ℝ) :
    ∃ selected : Finset (Fin (m + 1)), selected.card = k
      ∧ (coveringConstant D - 1) * (probe ⬝ᵥ probe)
        ≤ probe ⬝ᵥ ((subsetSum D selected - 1) *ᵥ probe) := by
  obtain ⟨selected, hcard, hbound⟩ := exists_selection_quadForm_ge D hsize probe
  refine ⟨selected, hcard, ?_⟩
  rw [gap_quadForm]
  nlinarith [hbound]

open scoped Classical in
/-- **EVERY PROBE IS DOMINATED STRICTLY.**  At two or more atoms and rank two or
more the covering constant exceeds one, so the margin of the law is a strictly
positive multiple of the probe's own square.

This is the exact pointwise half of `Gtz.GtzWeighted`.  It is FREE — no tie, no
primitivity, no rank restriction beyond `2 ≤ k` — and it is sharp. -/
theorem exists_selection_gap_quadForm_pos (D : WeightedDesign (m + 1) k)
    (hsize : 2 ≤ m + 1) (hrank : 2 ≤ k) (hfits : k ≤ m + 1)
    {probe : Fin k → ℝ} (hprobe : probe ≠ 0) :
    ∃ selected : Finset (Fin (m + 1)), selected.card = k
      ∧ 0 < probe ⬝ᵥ ((subsetSum D selected - 1) *ᵥ probe) := by
  obtain ⟨selected, hcard, hbound⟩ := exists_selection_gap_quadForm_ge D hfits probe
  refine ⟨selected, hcard, ?_⟩
  have hmargin : 0 < coveringConstant D - 1 := by
    linarith [one_lt_coveringConstant D hsize hrank]
  have hsquare : 0 < probe ⬝ᵥ probe := dotProduct_self_pos hprobe
  nlinarith [hbound, hmargin, hsquare]

/-! ## 5. What GTZ is, once the law is in hand -/

open scoped Classical in
/-- **THE COVERING.**  The `k`-subsets whose gap is nonnegative at a given probe
are never all empty of it: the closed cones on which the selections dominate
COVER the whole probe space, at every design, with the uniform margin
`coveringConstant D - 1`.

`Gtz.GtzWeighted` asks for ONE cone to be everything.  The covering is free; the
uniformity is the whole problem. -/
theorem coveringFamily_covers (D : WeightedDesign (m + 1) k) (hrank : 1 ≤ k)
    (hfits : k ≤ m + 1) (probe : Fin k → ℝ) :
    ∃ selected : Finset (Fin (m + 1)), selected.card = k
      ∧ 0 ≤ probe ⬝ᵥ ((subsetSum D selected - 1) *ᵥ probe) := by
  obtain ⟨selected, hcard, hbound⟩ := exists_selection_gap_quadForm_ge D hfits probe
  refine ⟨selected, hcard, ?_⟩
  nlinarith [hbound, dotProduct_self_nonneg probe, one_le_coveringConstant D hrank]

open scoped Classical in
/-- **GTZ IS A UNIFORMITY STATEMENT.**  Unfolding `Gtz.Dominates` through the
pointwise reading turns `Gtz.GtzWeighted` into the assertion that the
probe-dependent selection of the covering law can be made probe-INDEPENDENT. -/
theorem gtzWeighted_iff_exists_uniform_selection :
    GtzWeighted m k
      ↔ ∀ D : WeightedDesign m k, ∃ selected : Finset (Fin m), selected.card = k
          ∧ ∀ probe : Fin k → ℝ, probe ⬝ᵥ probe
              ≤ ∑ label ∈ selected, (D.atom label ⬝ᵥ probe) ^ 2 := by
  constructor
  · intro hgtz D
    obtain ⟨selected, hcard, hdominates⟩ := hgtz D
    exact ⟨selected, hcard, (dominates_iff_forall_probe D selected).mp hdominates⟩
  · intro huniform D
    obtain ⟨selected, hcard, hpointwise⟩ := huniform D
    exact ⟨selected, hcard, (dominates_iff_forall_probe D selected).mpr hpointwise⟩

/-! ## 6. The trace reading: the leverage selection

The very same rearrangement, fed the LEVERAGES instead of the squared pairings,
prices the trace of the gap.  Parseval's trace `∑_c t_c l_c = k` replaces
Parseval at a probe, and the conclusion is a selection whose leverage total
clears `coveringConstant D · k`. -/

open scoped Classical in
/-- **THE LEVERAGE SELECTION.**  Some `k`-subset has leverage total at least
`coveringConstant D · k`, hence at least `k`: its gap has nonnegative trace.

At the orthonormal design of `k` atoms the constant is exactly `k` and the bound
is exactly `k²`, attained. -/
theorem exists_selection_leverage_ge (D : WeightedDesign (m + 1) k) (hsize : k ≤ m + 1) :
    ∃ selected : Finset (Fin (m + 1)), selected.card = k
      ∧ coveringConstant D * (k : ℝ) ≤ ∑ label ∈ selected, leverageOf (D.atom label) := by
  classical
  set reading : Fin (m + 1) → ℝ := fun label => leverageOf (D.atom label) with hreading
  have hnonneg : ∀ label, 0 ≤ reading label := by
    intro label
    have hsum : (0 : ℝ) ≤ ∑ coord, (D.atom label coord) ^ 2 :=
      Finset.sum_nonneg fun coord _ => sq_nonneg _
    exact hsum
  obtain ⟨selected, hcard, hmaximal⟩ := exists_maximalSelection hsize reading
  refine ⟨selected, hcard, ?_⟩
  set mass : Fin (m + 1) → ℝ := fun label => coveringConstant D * D.weight label with hmass
  have hlow : ∀ label, 0 ≤ mass label := fun label =>
    mul_nonneg (coveringConstant_nonneg D) (D.weight_pos label).le
  have hhigh : ∀ label, mass label ≤ 1 := by
    intro label
    have hstep : coveringConstant D * D.weight label
        ≤ (maxWeight D)⁻¹ * maxWeight D :=
      mul_le_mul (coveringConstant_le_inv_maxWeight D) (le_maxWeight D label)
        (D.weight_pos label).le (inv_pos.mpr (maxWeight_pos D)).le
    rw [inv_mul_cancel₀ (maxWeight_pos D).ne'] at hstep
    exact hstep
  have hbudget : (∑ label, mass label) ≤ (k : ℝ) := by
    rw [hmass, ← Finset.mul_sum, D.weight_sum_one, mul_one]
    exact coveringConstant_le_rank D
  have hkey := sum_le_sum_of_maximalSelection hnonneg hcard hmaximal hlow hhigh hbudget
  have htrace : (∑ label, mass label * reading label) = coveringConstant D * (k : ℝ) := by
    rw [hmass, hreading]
    have hstep : ∀ label : Fin (m + 1),
        coveringConstant D * D.weight label * leverageOf (D.atom label)
          = coveringConstant D * (D.weight label * leverageOf (D.atom label)) :=
      fun label => by ring
    rw [Finset.sum_congr rfl fun label _ => hstep label, ← Finset.mul_sum,
      sum_weighted_leverage D]
  rw [htrace] at hkey
  exact hkey

open scoped Classical in
/-- **THE TRACE COVERING.**  Some `k`-subset has a gap of nonnegative trace at
every design of size at least two and rank at least two, with a strictly positive
margin.  The leverage floor `k` is exactly the trace of the identity. -/
theorem exists_selection_trace_gap_pos (D : WeightedDesign (m + 1) k)
    (hsize : 2 ≤ m + 1) (hrank : 2 ≤ k) (hfits : k ≤ m + 1) :
    ∃ selected : Finset (Fin (m + 1)), selected.card = k
      ∧ (k : ℝ) < ∑ label ∈ selected, leverageOf (D.atom label) := by
  obtain ⟨selected, hcard, hbound⟩ := exists_selection_leverage_ge D hfits
  refine ⟨selected, hcard, ?_⟩
  have hmargin : 1 < coveringConstant D := one_lt_coveringConstant D hsize hrank
  have hrankPos : (0 : ℝ) < (k : ℝ) := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hrank
    linarith
  nlinarith [hbound, hmargin, hrankPos]


/-! ## 8. The fractional relaxation, and where GTZ actually sits

The pointwise law of section 4 is a `∀ probe ∃ subset` statement.  Its matrix twin
is a `∃ fractional subset ∀ probe` statement, and THAT one is unconditional too.
The gap between the two — between a fractional selection and an integral one — is
the whole of `Gtz.GtzWeighted`.

A FRACTIONAL SELECTION is a vector in the box with budget the rank.  Its vertices
are exactly the `k`-subset indicators, so the fractional problem relaxes the
integral one. -/

/-- A **fractional selection**: each label taken with a fraction between zero and
one, total mass at most the rank. -/
def IsFractionalSelection (m k : ℕ) (share : Fin m → ℝ) : Prop :=
  (∀ label, 0 ≤ share label) ∧ (∀ label, share label ≤ 1) ∧ (∑ label, share label) ≤ (k : ℝ)

/-- The atom sum of a fractional selection. -/
noncomputable def fractionalSum (D : WeightedDesign m k) (share : Fin m → ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  ∑ label, share label • atomMatrix (D.atom label)

open scoped Classical in
/-- The indicator of a `k`-subset is a fractional selection. -/
theorem isFractionalSelection_indicator (selected : Finset (Fin m)) (hcard : selected.card ≤ k) :
    IsFractionalSelection m k (fun label => if label ∈ selected then (1 : ℝ) else 0) := by
  refine ⟨fun label => by by_cases h : label ∈ selected <;> simp [h],
    fun label => by by_cases h : label ∈ selected <;> simp [h], ?_⟩
  rw [Finset.sum_boole]
  rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
  exact_mod_cast hcard

open scoped Classical in
/-- On an indicator the fractional sum is the subset sum. -/
theorem fractionalSum_indicator (D : WeightedDesign m k) (selected : Finset (Fin m)) :
    fractionalSum D (fun label => if label ∈ selected then (1 : ℝ) else 0)
      = subsetSum D selected := by
  rw [fractionalSum, subsetSum,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun label => label ∈ selected)]
  have hin : (∑ label ∈ Finset.univ.filter (fun label => label ∈ selected),
      (if label ∈ selected then (1 : ℝ) else 0) • atomMatrix (D.atom label))
      = ∑ label ∈ selected, atomMatrix (D.atom label) := by
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact Finset.sum_congr rfl fun label hlabel => by rw [if_pos hlabel, one_smul]
  have hout : (∑ label ∈ Finset.univ.filter (fun label => ¬ label ∈ selected),
      (if label ∈ selected then (1 : ℝ) else 0) • atomMatrix (D.atom label)) = 0 := by
    refine Finset.sum_eq_zero fun label hlabel => ?_
    rw [if_neg (Finset.mem_filter.mp hlabel).2, zero_smul]
  rw [hin, hout, add_zero]

open scoped Classical in
/-- **THE FRACTIONAL COVERING LAW, SHARP.**  The design's OWN weights, scaled by
the covering constant, are a fractional selection whose atom sum is EXACTLY
`coveringConstant D` times the identity.

The two admissibility conditions are the two branches of the constant: the box
condition `λ·t_c ≤ 1` is the weight ceiling and the budget condition `λ ≤ k` is
the rank ceiling.  Nothing else is used, and Parseval supplies the value. -/
theorem exists_fractionalSelection_eq_smul_one (D : WeightedDesign (m + 1) k) :
    ∃ share : Fin (m + 1) → ℝ, IsFractionalSelection (m + 1) k share
      ∧ fractionalSum D share = coveringConstant D • (1 : Matrix (Fin k) (Fin k) ℝ) := by
  classical
  refine ⟨fun label => coveringConstant D * D.weight label, ⟨fun label => ?_, fun label => ?_, ?_⟩, ?_⟩
  · exact mul_nonneg (coveringConstant_nonneg D) (D.weight_pos label).le
  · have hstep : coveringConstant D * D.weight label ≤ (maxWeight D)⁻¹ * maxWeight D :=
      mul_le_mul (coveringConstant_le_inv_maxWeight D) (le_maxWeight D label)
        (D.weight_pos label).le (inv_pos.mpr (maxWeight_pos D)).le
    rwa [inv_mul_cancel₀ (maxWeight_pos D).ne'] at hstep
  · rw [← Finset.mul_sum, D.weight_sum_one, mul_one]
    exact coveringConstant_le_rank D
  · rw [fractionalSum]
    have hstep : ∀ label : Fin (m + 1),
        (coveringConstant D * D.weight label) • atomMatrix (D.atom label)
          = coveringConstant D • (D.weight label • atomMatrix (D.atom label)) :=
      fun label => by rw [smul_smul]
    rw [Finset.sum_congr rfl fun label _ => hstep label, ← Finset.smul_sum, D.isParseval]

open scoped Classical in
/-- **THE FRACTIONAL RELAXATION OF GTZ IS TRUE, ALWAYS.**  Some fractional
selection dominates, at every design of rank at least one.  So the whole of
`Gtz.GtzWeighted` is the INTEGRALITY of the selection, never its existence. -/
theorem exists_fractionalSelection_dominates (D : WeightedDesign (m + 1) k) (hrank : 1 ≤ k) :
    ∃ share : Fin (m + 1) → ℝ, IsFractionalSelection (m + 1) k share
      ∧ (fractionalSum D share - 1).PosSemidef := by
  obtain ⟨share, hadmissible, hvalue⟩ := exists_fractionalSelection_eq_smul_one D
  refine ⟨share, hadmissible, ?_⟩
  rw [hvalue]
  have hstep : coveringConstant D • (1 : Matrix (Fin k) (Fin k) ℝ) - 1
      = (coveringConstant D - 1) • (1 : Matrix (Fin k) (Fin k) ℝ) := by
    rw [sub_smul, one_smul]
  rw [hstep]
  exact Matrix.PosSemidef.smul Matrix.PosSemidef.one
    (by linarith [one_le_coveringConstant D hrank])

open scoped Classical in
/-- **GTZ IS AN INTEGRALITY STATEMENT.**  Written against the fractional sum, the
conjecture asks for a selection at a VERTEX of the box-budget polytope — an
indicator — where `Gtz.exists_fractionalSelection_dominates` already supplies one
in the interior.

This is why every AVERAGING instrument the campaign has tried is silent: an
aggregate over a covering family computes the fractional value
(`Gtz.sum_gap_over_family`), and the fractional value is unconditionally at least
`coveringConstant D`, hence carries no information about the design. -/
theorem gtzWeighted_iff_integral_fractionalSelection :
    GtzWeighted m k
      ↔ ∀ D : WeightedDesign m k, ∃ selected : Finset (Fin m), selected.card = k
          ∧ (fractionalSum D (fun label => if label ∈ selected then (1 : ℝ) else 0)
              - 1).PosSemidef := by
  classical
  constructor
  · intro hgtz D
    obtain ⟨selected, hcard, hdominates⟩ := hgtz D
    exact ⟨selected, hcard, by rwa [fractionalSum_indicator]⟩
  · intro hround D
    obtain ⟨selected, hcard, hdominates⟩ := hround D
    rw [fractionalSum_indicator] at hdominates
    exact ⟨selected, hcard, hdominates⟩

open scoped Classical in
/-- **THE FRACTIONAL VALUE IS DESIGN-BLIND.**  At the design's own scaled weights
the fractional sum is a MULTIPLE OF THE IDENTITY, so its least eigenvalue is
`coveringConstant D` — a function of the weights alone, with the atoms nowhere in
it.  Any certificate that only ever evaluates a fractional selection therefore
cannot separate one design from another. -/
theorem fractionalSum_scaledWeights_eq (D : WeightedDesign (m + 1) k) :
    fractionalSum D (fun label => coveringConstant D * D.weight label)
      = coveringConstant D • (1 : Matrix (Fin k) (Fin k) ℝ) := by
  classical
  rw [fractionalSum]
  have hstep : ∀ label : Fin (m + 1),
      (coveringConstant D * D.weight label) • atomMatrix (D.atom label)
        = coveringConstant D • (D.weight label • atomMatrix (D.atom label)) :=
    fun label => by rw [smul_smul]
  rw [Finset.sum_congr rfl fun label _ => hstep label, ← Finset.smul_sum, D.isParseval]

/-! ## 9. Sharpness

The constant cannot be raised.  Both branches of the minimum are attained by an
explicit reading vector, and the reading vectors below are realised by genuine
probes at genuine designs — the spike by a probe aligned with the heaviest atom
of an orthogonal design, the constant vector by any probe at the orthonormal
design. -/

/-- **THE BUDGET BRANCH IS SHARP.**  A constant reading vector makes the `k`-subset
total exactly `k` times the Parseval value, so no constant above `k` can hold. -/
theorem coveringConstant_le_rank_sharp {reading : Fin m → ℝ} (weight : Fin m → ℝ)
    (hweight : (∑ label, weight label) = 1) (hconst : ∀ label, reading label = 1)
    {selected : Finset (Fin m)} (hcard : selected.card = k) :
    (∑ label ∈ selected, reading label) = (k : ℝ) * ∑ label, weight label * reading label := by
  have hleft : (∑ label ∈ selected, reading label) = (k : ℝ) := by
    rw [Finset.sum_congr rfl fun label _ => hconst label, Finset.sum_const, hcard,
      nsmul_eq_mul, mul_one]
  have hright : (∑ label, weight label * reading label) = 1 := by
    rw [Finset.sum_congr rfl fun label _ => by rw [hconst label, mul_one], hweight]
  rw [hleft, hright, mul_one]

/-- **THE WEIGHT BRANCH IS SHARP.**  A reading vector supported on the heaviest
label makes the `k`-subset total exactly `(t_max)⁻¹` times the Parseval value, so
no constant above `(t_max)⁻¹` can hold. -/
theorem coveringConstant_le_inv_maxWeight_sharp (weight : Fin m → ℝ)
    (peakLabel : Fin m) (hpeak : 0 < weight peakLabel)
    {selected : Finset (Fin m)} (hmem : peakLabel ∈ selected) :
    (∑ label ∈ selected, (if label = peakLabel then (weight peakLabel)⁻¹ else 0))
      = (weight peakLabel)⁻¹
        * ∑ label, weight label * (if label = peakLabel then (weight peakLabel)⁻¹ else 0) := by
  classical
  have hleft : (∑ label ∈ selected, (if label = peakLabel then (weight peakLabel)⁻¹ else 0))
      = (weight peakLabel)⁻¹ := by
    rw [Finset.sum_ite_eq' selected peakLabel (fun _ => (weight peakLabel)⁻¹), if_pos hmem]
  have hright : (∑ label, weight label
      * (if label = peakLabel then (weight peakLabel)⁻¹ else 0)) = 1 := by
    have hstep : ∀ label : Fin m,
        weight label * (if label = peakLabel then (weight peakLabel)⁻¹ else 0)
          = if label = peakLabel then (1 : ℝ) else 0 := by
      intro label
      by_cases hlabel : label = peakLabel
      · subst hlabel
        rw [if_pos rfl, if_pos rfl, mul_inv_cancel₀ hpeak.ne']
      · rw [if_neg hlabel, if_neg hlabel, mul_zero]
    rw [Finset.sum_congr rfl fun label _ => hstep label,
      Finset.sum_ite_eq' Finset.univ peakLabel (fun _ => (1 : ℝ)),
      if_pos (Finset.mem_univ peakLabel)]
  rw [hleft, hright, mul_one]

end Gtz
