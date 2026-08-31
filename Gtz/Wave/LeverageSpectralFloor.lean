/-
# The leverage spectral floor of the pair family

This module reads the pair family `Gtz.PairMinorNonnegSixThree` as ONE
inequality on the spectrum of the unweighted frame operator, and turns that
inequality into a numeric floor on the leverage total of a primitive `(6,3)`
tie.

## The unweighted frame operator

The unweighted frame operator of a design is the sum of the atom matrices with
no weights.  This module carries it entry by entry as
`Gtz.unweightedFrameEntry`.  Two readings of it are exact at every design of
rank three and every size:

* the leverage total is its trace (`Gtz.leverageTotal_eq_trace_unweightedFrame`)
* the pairing total is its squared Frobenius norm
  (`Gtz.pairingTotal_eq_sq_unweightedFrame_total`).

Cauchy-Schwarz on the three diagonal entries gives the spectral inequality
`L^2 <= 3 P` (`Gtz.sq_leverageTotal_le_three_mul_pairingTotal`), with `L` the
leverage total and `P` the pairing total.

## The two pair-minor totals at size six

Two exact totals close the fifteen pair minors of a `(6,3)` design:

* unweighted: `sum over ordered distinct pairs of m_ab = (L - 6)^2 + 2 L - 6 - P`
  (`Gtz.sum_offDiag_pairGapMinor_sixThree`)
* weighted: `sum over ordered distinct pairs of m_ab (t_a + t_b) = 2 L - 14`
  (`Gtz.sum_offDiag_weighted_pairGapMinor_sixThree`).

The weighted total is a corollary of the landed ordered pair budget
`Gtz.sum_ordered_pairBudget_sixThree`.  The unweighted total is new here.

## The floor

At a primitive tie the pair family makes all fifteen minors nonnegative.  The
unweighted total then reads `P <= (L - 6)^2 + 2 L - 6`, and the spectral
inequality reads `L^2 <= 3 P`.  Together they give `L^2 - 15 L + 45 >= 0`.
The all-heavy law gives `L > 6`, which excludes the lower root of that
quadratic.  The leverage total of a primitive `(6,3)` tie that satisfies the
pair family is at least `(15 + 3 sqrt 5) / 2`, a number larger than `10.85`.

The weighted total gives the weaker floor `L >= 7` with no spectral input.

## Two structural corollaries

`Gtz.gapDet_nonpos_of_pairMinorNonneg`: under the pair family EVERY one of the
twenty gap determinants of a primitive `(6,3)` tie is nonpositive.  The landed
trichotomy leaf `Gtz.secondInvariant_neg_or_det_nonpos_of_isTie_sixThree` gives
a negative second invariant or a nonpositive determinant, and the pair family
kills the first branch through the landed pair-minor bridge.

`Gtz.exists_dependent_triple_of_coMinorNonneg`: the co-minor family ALONE
forces a dependent triple at a primitive `(6,3)` tie.  This retires the pair
hypothesis of the landed
`Gtz.exists_dependent_of_pairMinorNonneg_of_coMinorNonneg`.
-/
import Gtz.Wave.WeightedDetCapture
import Gtz.Wave.SupportLawChain
import Gtz.Wave.PairMinorTarget

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

open Finset

/-! ## 1. The unweighted frame operator, entry by entry -/

/-- The `(i, j)` entry of the UNWEIGHTED frame operator of a design of rank
three.  The weighted version of this operator is the identity, by the Parseval
axiom.  The unweighted version carries the whole leverage profile. -/
noncomputable def unweightedFrameEntry {m : ℕ} (D : WeightedDesign m 3)
    (i j : Fin 3) : ℝ :=
  ∑ a, D.atom a i * D.atom a j

/-- **THE LEVERAGE TOTAL IS THE TRACE.**  Exact at every size. -/
theorem leverageTotal_eq_trace_unweightedFrame {m : ℕ} (D : WeightedDesign m 3) :
    ∑ c, leverageOf (D.atom c) = ∑ i, unweightedFrameEntry D i i := by
  classical
  simp only [leverageOf, unweightedFrameEntry]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun a _ => sq (D.atom a i)

/-- **THE PAIRING TOTAL IS THE SQUARED FROBENIUS NORM.**  The double sum of
squared pairings over all ordered pairs of atoms equals the sum of the squares
of the nine frame entries.  Exact at every size. -/
theorem pairingTotal_eq_sq_unweightedFrame_total {m : ℕ} (D : WeightedDesign m 3) :
    ∑ a, ∑ b, (D.atom a ⬝ᵥ D.atom b) ^ 2
      = ∑ i, ∑ j, unweightedFrameEntry D i j ^ 2 := by
  classical
  have key : ∀ i j : Fin 3,
      unweightedFrameEntry D i j ^ 2
        = ∑ a, ∑ b, D.atom a i * D.atom a j * (D.atom b i * D.atom b j) := by
    intro i j
    rw [unweightedFrameEntry, sq, Finset.sum_mul_sum]
  simp only [Fin.sum_univ_three, key, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [dotProduct, Fin.sum_univ_three]
  ring

/-- **THE SPECTRAL INEQUALITY.**  The squared leverage total is at most three
times the pairing total.  This is Cauchy-Schwarz on the three diagonal entries
of the unweighted frame operator, widened by the six off-diagonal squares.
Exact at every size, with no tie hypothesis and no weight hypothesis. -/
theorem sq_leverageTotal_le_three_mul_pairingTotal {m : ℕ} (D : WeightedDesign m 3) :
    (∑ c, leverageOf (D.atom c)) ^ 2 ≤ 3 * ∑ a, ∑ b, (D.atom a ⬝ᵥ D.atom b) ^ 2 := by
  rw [leverageTotal_eq_trace_unweightedFrame D, pairingTotal_eq_sq_unweightedFrame_total D]
  simp only [Fin.sum_univ_three]
  nlinarith [sq_nonneg (unweightedFrameEntry D 0 0 - unweightedFrameEntry D 1 1),
    sq_nonneg (unweightedFrameEntry D 0 0 - unweightedFrameEntry D 2 2),
    sq_nonneg (unweightedFrameEntry D 1 1 - unweightedFrameEntry D 2 2),
    sq_nonneg (unweightedFrameEntry D 0 1), sq_nonneg (unweightedFrameEntry D 0 2),
    sq_nonneg (unweightedFrameEntry D 1 0), sq_nonneg (unweightedFrameEntry D 1 2),
    sq_nonneg (unweightedFrameEntry D 2 0), sq_nonneg (unweightedFrameEntry D 2 1)]

/-! ## 2. The two pair-minor totals at size six -/

/-- The leverage excess total of a `(6,3)` design. -/
theorem sum_leverage_sub_one_sixThree (D : WeightedDesign 6 3) :
    ∑ c, (leverageOf (D.atom c) - 1) = (∑ c, leverageOf (D.atom c)) - 6 := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  norm_num

/-- **THE UNWEIGHTED PAIR-MINOR TOTAL.**  Over ordered distinct pairs the
fifteen doubled pair minors total `(L - 6)^2 + 2 L - 6 - P`, with `L` the
leverage total and `P` the pairing total.  Exact, with no tie hypothesis and
no sign hypothesis. -/
theorem sum_offDiag_pairGapMinor_sixThree (D : WeightedDesign 6 3) :
    ∑ a, ∑ b ∈ Finset.univ.erase a, pairGapMinor (D.atom a) (D.atom b)
      = ((∑ c, leverageOf (D.atom c)) - 6) ^ 2
        + 2 * (∑ c, leverageOf (D.atom c)) - 6
        - ∑ a, ∑ b, (D.atom a ⬝ᵥ D.atom b) ^ 2 := by
  classical
  have herase : ∀ a : Fin 6,
      ∑ b ∈ Finset.univ.erase a, pairGapMinor (D.atom a) (D.atom b)
        = (∑ b, pairGapMinor (D.atom a) (D.atom b))
          - pairGapMinor (D.atom a) (D.atom a) :=
    fun a => Finset.sum_erase_eq_sub (Finset.mem_univ a)
  have hstep : ∀ a : Fin 6, ∑ b, pairGapMinor (D.atom a) (D.atom b)
      = (leverageOf (D.atom a) - 1) * ((∑ c, leverageOf (D.atom c)) - 6)
        - ∑ b, (D.atom a ⬝ᵥ D.atom b) ^ 2 := by
    intro a
    simp only [pairGapMinor]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_leverage_sub_one_sixThree]
  have hfull : ∑ a, ∑ b, pairGapMinor (D.atom a) (D.atom b)
      = ((∑ c, leverageOf (D.atom c)) - 6) ^ 2
        - ∑ a, ∑ b, (D.atom a ⬝ᵥ D.atom b) ^ 2 := by
    rw [Finset.sum_congr rfl fun a _ => hstep a, Finset.sum_sub_distrib,
      ← Finset.sum_mul, sum_leverage_sub_one_sixThree, sq]
  have hself : ∀ a : Fin 6, pairGapMinor (D.atom a) (D.atom a)
      = 1 - 2 * leverageOf (D.atom a) := by
    intro a
    simp only [pairGapMinor, leverageOf, dotProduct, Fin.sum_univ_three]
    ring
  have hdiag : ∑ a, pairGapMinor (D.atom a) (D.atom a)
      = 6 - 2 * ∑ c, leverageOf (D.atom c) := by
    rw [Finset.sum_congr rfl fun a _ => hself a, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum]
    norm_num
  rw [Finset.sum_congr rfl fun a _ => herase a, Finset.sum_sub_distrib, hfull, hdiag]
  ring

/-- **THE WEIGHTED PAIR-MINOR TOTAL.**  Over ordered distinct pairs the fifteen
doubled pair minors, each carrying the weight of its own pair, total `2 L - 14`.
Exact, with no tie hypothesis and no sign hypothesis.  The landed ordered pair
budget supplies the identity, and the two leverage rows close in closed form. -/
theorem sum_offDiag_weighted_pairGapMinor_sixThree (D : WeightedDesign 6 3) :
    ∑ a, ∑ b ∈ Finset.univ.erase a,
        pairGapMinor (D.atom a) (D.atom b) * (D.weight a + D.weight b)
      = 2 * (∑ c, leverageOf (D.atom c)) - 14 := by
  classical
  have hone : ∑ c, D.weight c = 1 := D.weight_sum_one
  have hlev : ∑ c, D.weight c * leverageOf (D.atom c) = 3 := sum_weighted_leverage D
  have hweightRow : ∀ a : Fin 6, ∑ b ∈ Finset.univ.erase a, (1 - D.weight b)
      = 4 + D.weight a := by
    intro a
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ a), Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hone]
    push_cast
    ring
  have hlevRow : ∀ a : Fin 6, ∑ b ∈ Finset.univ.erase a, (leverageOf (D.atom b) - 1)
      = (∑ c, leverageOf (D.atom c)) - 5 - leverageOf (D.atom a) := by
    intro a
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ a), sum_leverage_sub_one_sixThree]
    ring
  have hrow : ∀ a : Fin 6,
      ∑ b ∈ Finset.univ.erase a,
        (2 * pairGapMinor (D.atom a) (D.atom b) * (D.weight a + D.weight b)
          - (leverageOf (D.atom a) - 1) * (1 - D.weight b)
          - (leverageOf (D.atom b) - 1) * (1 - D.weight a))
      = 2 * (∑ b ∈ Finset.univ.erase a,
              pairGapMinor (D.atom a) (D.atom b) * (D.weight a + D.weight b))
        - (leverageOf (D.atom a) - 1) * (4 + D.weight a)
        - ((∑ c, leverageOf (D.atom c)) - 5 - leverageOf (D.atom a))
            * (1 - D.weight a) := by
    intro a
    have hpoint : ∀ b : Fin 6,
        (2 * pairGapMinor (D.atom a) (D.atom b) * (D.weight a + D.weight b)
          - (leverageOf (D.atom a) - 1) * (1 - D.weight b)
          - (leverageOf (D.atom b) - 1) * (1 - D.weight a))
        = 2 * (pairGapMinor (D.atom a) (D.atom b) * (D.weight a + D.weight b))
          - (leverageOf (D.atom a) - 1) * (1 - D.weight b)
          - (leverageOf (D.atom b) - 1) * (1 - D.weight a) := fun b => by ring
    rw [Finset.sum_congr rfl fun b _ => hpoint b, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul,
      hweightRow a, hlevRow a]
  have hleft : ∑ a, (leverageOf (D.atom a) - 1) * (4 + D.weight a)
      = 4 * (∑ c, leverageOf (D.atom c)) - 22 := by
    have hexpand : ∀ a : Fin 6, (leverageOf (D.atom a) - 1) * (4 + D.weight a)
        = 4 * (leverageOf (D.atom a) - 1)
          + (D.weight a * leverageOf (D.atom a) - D.weight a) := by
      intro a; ring
    rw [Finset.sum_congr rfl fun a _ => hexpand a, Finset.sum_add_distrib,
      ← Finset.mul_sum, sum_leverage_sub_one_sixThree, Finset.sum_sub_distrib,
      hlev, hone]
    ring
  have hright : ∑ a, ((∑ c, leverageOf (D.atom c)) - 5 - leverageOf (D.atom a))
        * (1 - D.weight a)
      = 4 * (∑ c, leverageOf (D.atom c)) - 22 := by
    have hexpand : ∀ a : Fin 6,
        ((∑ c, leverageOf (D.atom c)) - 5 - leverageOf (D.atom a)) * (1 - D.weight a)
          = ((∑ c, leverageOf (D.atom c)) - 5)
            - ((∑ c, leverageOf (D.atom c)) - 5) * D.weight a
            - leverageOf (D.atom a)
            + D.weight a * leverageOf (D.atom a) := fun a => by ring
    rw [Finset.sum_congr rfl fun a _ => hexpand a, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hone, hlev,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have hbudget := sum_ordered_pairBudget_sixThree D
  rw [Finset.sum_congr rfl fun a _ => hrow a, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, hleft, hright] at hbudget
  linarith

/-! ## 3. The all-heavy leverage floor -/

/-- The leverage total of a primitive `(6,3)` tie is more than six. -/
theorem six_lt_leverageTotal_of_isTie (D : WeightedDesign 6 3) (htie : IsTie D)
    (hprimitive : IsPrimitiveDesign D) : (6 : ℝ) < ∑ c, leverageOf (D.atom c) := by
  have hheavy := allHeavy_of_isPrimitiveDesign_of_isTie_sixThree D hprimitive htie
  have hlt : ∑ _c : Fin 6, (1 : ℝ) < ∑ c, leverageOf (D.atom c) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun c _ => hheavy c
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
  push_cast at hlt
  linarith

/-! ## 4. The floor from the pair family -/

/-- **THE QUADRATIC.**  At a primitive `(6,3)` tie the pair family forces
`L^2 - 15 L + 45 >= 0` on the leverage total.  The unweighted pair-minor total
caps the pairing total, and the spectral inequality floors it. -/
theorem leverageTotal_quadratic_of_pairMinorNonneg (hpair : PairMinorNonnegSixThree)
    (D : WeightedDesign 6 3) (htie : IsTie D) (hprimitive : IsPrimitiveDesign D) :
    0 ≤ (∑ c, leverageOf (D.atom c)) ^ 2 - 15 * (∑ c, leverageOf (D.atom c)) + 45 := by
  classical
  have hnonneg : 0 ≤ ∑ a, ∑ b ∈ Finset.univ.erase a,
      pairGapMinor (D.atom a) (D.atom b) :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b hb =>
      hpair D htie hprimitive a b (Finset.ne_of_mem_erase hb).symm
  rw [sum_offDiag_pairGapMinor_sixThree D] at hnonneg
  have hspectral := sq_leverageTotal_le_three_mul_pairingTotal D
  linarith

/-- **THE RATIONAL FLOOR.**  At a primitive `(6,3)` tie the pair family forces
a leverage total of at least `10.85`.  The quadratic is strictly negative on
the whole interval from six to `10.85`, and the all-heavy law puts the total
above six. -/
theorem leverageTotal_ge_of_pairMinorNonneg (hpair : PairMinorNonnegSixThree)
    (D : WeightedDesign 6 3) (htie : IsTie D) (hprimitive : IsPrimitiveDesign D) :
    (1085 : ℝ) / 100 ≤ ∑ c, leverageOf (D.atom c) := by
  by_contra hlt
  push Not at hlt
  have hquad := leverageTotal_quadratic_of_pairMinorNonneg hpair D htie hprimitive
  have hsix := six_lt_leverageTotal_of_isTie D htie hprimitive
  nlinarith [mul_pos (sub_pos.mpr hsix)
    (sub_pos.mpr hlt)]

/-- **THE EXACT FLOOR.**  At a primitive `(6,3)` tie the pair family forces
`2 L >= 15 + 3 sqrt 5`, the larger root of the quadratic.  The rational floor
puts the total on the increasing branch, where the quadratic inequality
transports through the square. -/
theorem two_mul_leverageTotal_ge_of_pairMinorNonneg (hpair : PairMinorNonnegSixThree)
    (D : WeightedDesign 6 3) (htie : IsTie D) (hprimitive : IsPrimitiveDesign D) :
    15 + 3 * Real.sqrt 5 ≤ 2 * ∑ c, leverageOf (D.atom c) := by
  have hquad := leverageTotal_quadratic_of_pairMinorNonneg hpair D htie hprimitive
  have hrat := leverageTotal_ge_of_pairMinorNonneg hpair D htie hprimitive
  have hroot : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  by_contra hlt
  push Not at hlt
  have hgap : 0 < 3 * Real.sqrt 5 - (2 * (∑ c, leverageOf (D.atom c)) - 15) := by
    linarith
  have hsum : 0 < 3 * Real.sqrt 5 + (2 * (∑ c, leverageOf (D.atom c)) - 15) := by
    linarith
  nlinarith [mul_pos hgap hsum]

/-! ## 5. Two structural corollaries -/

/-- **EVERY GAP DETERMINANT IS NONPOSITIVE UNDER THE PAIR FAMILY.**  At a
primitive `(6,3)` tie the pair family makes the second invariant of every
triple gap nonnegative, through the landed pair-minor bridge.  The landed
trichotomy leaf then leaves only the determinant branch. -/
theorem gapDet_nonpos_of_pairMinorNonneg (hpair : PairMinorNonnegSixThree)
    (D : WeightedDesign 6 3) (htie : IsTie D) (hprimitive : IsPrimitiveDesign D)
    {x y z : Fin 6} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (subsetSum D ({x, y, z} : Finset (Fin 6)) - 1).det ≤ 0 := by
  classical
  have hcard : ({x, y, z} : Finset (Fin 6)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]),
      Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton]
  rcases secondInvariant_neg_or_det_nonpos_of_isTie_sixThree D htie hcard with hneg | hdet
  · exfalso
    rw [secondInvariantThree_eq_secondInvariantOfThree,
      secondInvariantOfThree_gap_eq_pairGapMinor_sum D hxy hxz hyz] at hneg
    have h1 := hpair D htie hprimitive x y hxy
    have h2 := hpair D htie hprimitive x z hxz
    have h3 := hpair D htie hprimitive y z hyz
    linarith
  · exact hdet

/-- **THE CO-MINOR FAMILY ALONE FORCES A DEPENDENT TRIPLE.**  At a primitive
`(6,3)` tie some triple has a vanishing bracket.  If every bracket were
nonzero, the co-minor family would make all twenty gap determinants
nonnegative, the landed twenty-determinant identity would read `L <= 4`, and
the all-heavy law gives `L > 6`.  This retires the pair hypothesis of the
landed `Gtz.exists_dependent_of_pairMinorNonneg_of_coMinorNonneg`. -/
theorem exists_dependent_triple_of_coMinorNonneg (hco : CoMinorNonnegSixThree)
    (D : WeightedDesign 6 3) (htie : IsTie D) (hprimitive : IsPrimitiveDesign D) :
    ∃ x y z : Fin 6, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      tripleBracket (D.atom x) (D.atom y) (D.atom z) = 0 := by
  classical
  by_contra hcon
  push Not at hcon
  have hnonneg : ∀ T ∈ (Finset.univ : Finset (Fin 6)).powersetCard 3,
      0 ≤ (∑ c ∈ T, D.weight c) * (subsetSum D T - 1).det := by
    intro T hT
    obtain ⟨-, hcard⟩ := Finset.mem_powersetCard.mp hT
    obtain ⟨x, y, z, hxy, hxz, hyz, hTeq⟩ := Finset.card_eq_three.mp hcard
    subst hTeq
    refine mul_nonneg (Finset.sum_nonneg fun c _ => (D.weight_pos c).le) ?_
    exact hco D htie hprimitive x y z hxy hxz hyz (hcon x y z hxy hxz hyz)
  have hsum := Finset.sum_nonneg hnonneg
  rw [sum_tripleWeight_mul_gapDet_sixThree D] at hsum
  have hsix := six_lt_leverageTotal_of_isTie D htie hprimitive
  linarith

end Gtz
