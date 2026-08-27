/-
Copyright (c) 2026 Grigory Evko. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
# The four-set floor is a resolvent cap, and the support law closes the loop

`Gtz.pairMinorNonnegSixThree_iff_fourSetComplGapNonneg` converts the pair
family into a four-set determinant floor at the SAME primitive-tie class.
This module rewrites that floor three more times, each time into a landed
vocabulary, and then closes a loop that makes the support law equivalent to
the two weak minor families.

## 1. The floor is fifteen whitened `2 × 2` minors

The rank-two downdate bridge `Gtz.det_totalGap_mul_coPairMinor` reads each
complement-of-pair four-set determinant as `det (totalGap) · coPairMinor`,
and the total gap determinant is positive.  So the four-set family IS
`Gtz.CoPairMinorNonnegSixThree`: at a primitive `(6,3)` tie every co-pair
minor `(1 − ρ_c)(1 − ρ_d) − ρ_cd²` is nonnegative, with `ρ` the readings of
the atoms in the inverse total gap.  The same scalar is the second Sylvester
minor of `1 − Π` of the resolvent chart
(`Gtz.resolventPairMinor_eq_coPairMinor`), so the two lanes that named it
independently are now one lane.

## 2. The floor is a five-set resolvent cap

`Gtz.gap_erase_eq_totalGap_sub` and the Sherman–Morrison downdate
`Gtz.downdate_reading` open the reading of an atom in an ERASED five-set gap:

  `g_c ⬝ (S_{−d} − 1)⁻¹ g_c  =  ρ_c + ρ_cd² / (1 − ρ_d)` .

Under the landed five-set clause (`ρ_d < 1` at every label of a primitive
tie) the co-pair minor is nonnegative EXACTLY when that reading is at most
one (`Gtz.erase_gap_reading_le_one_iff_coPairMinor_nonneg`), and the two
completions of a four-set give one verdict
(`Gtz.erase_gap_reading_cap_symm`).  The four-set floor is therefore the cap
`≤ 1` on the erased-five-set resolvent reading — one level below the landed
six-set clause, with the SAME shape.  At a primitive tie the determinant
floor even upgrades itself to weak domination: the four-set gap is a
positive definite five-set gap less one atom, so `det ≥ 0`, `PSD`, the block
form and the reading cap are all one statement
(`Gtz.dominates_compl_pair_iff_coPairMinor_nonneg`,
`Gtz.fourSetComplGapNonnegSixThree_iff_forall_dominates_compl_pair`,
`Gtz.fourSetComplGapNonnegSixThree_iff_eraseReadingCap`).

## 3. The Cauchy–Schwarz relaxation is refuted, exactly

Cauchy–Schwarz in the inverse total gap gives `ρ_cd² ≤ ρ_c ρ_d` free
(`Gtz.sq_coPairing_le_mul_totalGapReading`), hence the free floor
`1 − ρ_c − ρ_d ≤ coPairMinor` and the pairwise criterion: a pair whose
readings sum to at most one has a nonnegative minor
(`Gtz.coPairMinor_nonneg_of_totalGapReading_add_le_one`).  That criterion can
NEVER decide all fifteen pairs: the reading total is `3 + tr (totalGap)⁻¹`
(`Gtz.sum_totalGapReading`), the inverse trace is positive, and the two
largest readings already sum to at least `1 + tr (totalGap)⁻¹ / 3`
(`Gtz.exists_pair_totalGapReading_add_ge`).  So EVERY `(6,3)` design carries
a pair with reading sum above one
(`Gtz.not_forall_totalGapReading_add_le_one`), and the proposed core
`ρ_c + ρ_d ≤ 1` of the wave brief is FALSE at every design — the honest
endpoint is the whitened minor itself.

## 4. The support law implies both families: the loop closes

At a primitive tie no four atoms are coplanar
(`Gtz.not_fourCoplanar_of_isPrimitiveDesign_of_isTie`), so every four-set
contains an independent triple.  The support law dominates that triple, and
one more atom keeps positive semidefiniteness
(`Gtz.dominates_insert_of_dominates`).  Hence the law forces every four-set
of a primitive tie to dominate (`Gtz.dominates_fourSet_of_supportLawAt`),
which is the four-set family, which is the pair family
(`Gtz.pairMinorNonnegSixThree_of_supportLaw`).  The law also dominates every
independent triple outright, which is the co-minor family
(`Gtz.coMinorNonnegSixThree_of_supportLaw`).  With the landed Theorem D the
loop closes:

  **`Gtz.supportLawSixThree_iff_pairMinorNonneg_and_coMinorNonneg` — the
  `(6,3)` support law IS the conjunction of the two weak minor families.**

The strict target already follows from the law
(`Gtz.pairMinorPositiveSixThree_of_supportLaw`), so the two weak families,
the support law, the four-set floor, the reading cap and the fifteen-block
condition now form ONE equivalence class of open statements, and any member
decides the `(6,3)` cell through the landed selector chain.

## 5. The signature split of `1 − Π`

`1 − Π` is not a definite matrix: it fixes every atom dependency
(`Gtz.one_sub_resolventMatrix_mulVec_of_dependency` — the Gale space carries
eigenvalue `+1`) and reads every design row negatively
(`Gtz.one_sub_resolventMatrix_mulVec_atomPairing` — the design space carries
`−G⁻¹`).  The entrywise split `Gtz.resolventReading_split` writes
`1 − Π = P_Gale − Sink` with `Sink = Hᵀ G⁻¹ S⁻¹ H`, from the scalar identity
`G⁻¹ = S⁻¹ + G⁻¹ S⁻¹` (`Gtz.totalGap_inv_sub_subsetSum_univ_inv`).  The
family pits the `2 × 2` Gale block against the `2 × 2` sink block at every
pair.  At a primitive tie the difference has positive diagonal, so
nonnegativity of its determinant is exactly positive semidefiniteness
(`Gtz.posSemidef_fin_two_of_transpose_eq_of_diag_nonneg_of_det_nonneg`,
`Gtz.coPairMinor_nonneg_iff_posSemidef_one_sub_resolventBlock`): the family
says the sink block sits BELOW the Gale block in the Loewner order at every
pair.

[MEASURED 2026-08-27, exact sympy, every identity of this module verified at
seven fixtures before proving.  Readings `ρ`, minors `χ = coPairMinor`, pair
sums, the SM downdate, the bridge `det W · χ = det(S_F − 1)` and the split
`1 − Π = P_Gale − Sink` all EXACT.  Diamond `(5,3)`: `det W = 64`,
`tr W⁻¹ = 3/4`, `ρ = (1/2, 13/16⁴)`; `χ = 0` at the eight
independent-complement pairs, `χ = −5/32` at the two dependent complements
(`64 · (−5/32) = −10`, the recorded dependent determinant); ALL ten pair
sums exceed one, so the Cauchy–Schwarz floor decides nothing there.  Parent
`(5,3)`: `det W = 250/3`, `ρ = (1/2, 4/5⁴)`, `χ ∈ {0, −3/25}`, same
pattern.  Uniform `(6,3)` tie (`G = 5·1` exactly, `ρ = ℓ/5`): `χ = 1/3` at
the doubled pair — where parallelism makes Cauchy–Schwarz EXACT and the free
floor tight — and `χ = −11/75 < 0` at the two rim crossings `{2,4}`, `{3,5}`,
whose Gale blocks are SINGULAR (`det A = 0`); fourteen of fifteen pair sums
exceed one.  Split tetrahedron `(1/8, 1/12)`: `χ = −1/5` at the doubled-pair
complement; six pairs have reading sum `34/35 < 1` and are decided FREE by
the Cauchy–Schwarz criterion; sink rates `{1/30, 1/12, 1/56}` =
`1/(λ(1+λ))` at `λ ∈ {5, 3, 7}`.  `cornerFloorAtom` (readings are
weight-free, so the boundary witness is admissible here): `det W = 78`,
`Σρ = 23/6`; the three NEGATIVE minors sit at the pairs `(0,3)`:
`χ = −9/65 − 16√3/195` (four-set `{1,2,4,5}`, determinant
`−(54 + 32√3)/5`), and `(0,4)`, `(0,5)`: `χ = 8√3/195 − 8/65` (determinant
`(16√3 − 48)/5`); three EXACT ZEROS at `(3,4)`, `(3,5)`, `(4,5)` — the
boundary of the rigid `(4,3)` sub-tie; at all three negative pairs the
Gale-sink difference is INDEFINITE with `det A > 0`.  Complex corner tie:
all fifteen Hermitian minors NONNEGATIVE (`det W = 1863/16`), with exact
zeros at the three outside pairs — the four-set family is NOT refuted
there.  Complex hinge six: SIX negative Hermitian minors — `χ = −17/803` at
the coplanar pair `{2,3}` (both readings below one) and at every spike pair,
with `ρ_5 = 25/24 > 1` — so the word-for-word complex transport of the
four-set family is FALSE, and the family carries realness, as the pair
family it equals must.]
-/
import Gtz.Ties.FiveThreeRankTwoDescent
import Gtz.Wave.SupportLawChain
import Gtz.Wave.ComplementGapChain
import Gtz.Wave.ResolventBudgetLadder
import Gtz.Wave.TotalGapSpectralFloor
import Gtz.LinAlg.DepthTwoDowndate

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

open Matrix Finset

variable {m k : ℕ}

/-! ## Part 1 — the four-set floor is fifteen whitened minors -/

/-- **THE TWO NAMES OF THE SECOND SYLVESTER MINOR.**  The resolvent chart's
pair currency and the co-reading chart's pair minor are one scalar.  The two
modules that own them never cite each other; this equation merges the lanes. -/
theorem resolventPairMinor_eq_coPairMinor (D : WeightedDesign m k) (a b : Fin m) :
    resolventPairMinor D a b = coPairMinor D a b := rfl

/-- **THE SIGN OF THE FOUR-SET IS THE SIGN OF THE MINOR.**  The nonneg reading
of the landed rank-two downdate bridge: the total gap determinant is positive,
so it carries no sign. -/
theorem coPairMinor_nonneg_iff_det_fourSet_nonneg (D : WeightedDesign m k)
    (hm : 2 ≤ m) {c d : Fin m} (hcd : c ≠ d) :
    0 ≤ coPairMinor D c d
      ↔ 0 ≤ (subsetSum D (({c, d} : Finset (Fin m))ᶜ) - 1).det := by
  rw [← det_totalGap_mul_coPairMinor D hm hcd]
  have hdet : 0 < (totalGap D).det := (posDef_totalGap D hm).det_pos
  constructor
  · intro h
    exact mul_nonneg hdet.le h
  · intro h
    nlinarith [h, hdet]

/-- **THE CO-PAIR MINOR FAMILY AT `(6,3)`.**  At a primitive `(6,3)` tie every
one of the fifteen co-pair minors is nonnegative.  The whitened form of the
four-set family: no determinant of a `3 × 3` appears, only readings in the
inverse total gap. -/
def CoPairMinorNonnegSixThree : Prop :=
  ∀ D : WeightedDesign 6 3, IsTie D → IsPrimitiveDesign D →
    ∀ c d : Fin 6, c ≠ d → 0 ≤ coPairMinor D c d

/-- **THE FOUR-SET FAMILY IS THE CO-PAIR MINOR FAMILY.** -/
theorem fourSetComplGapNonnegSixThree_iff_coPairMinorNonneg :
    FourSetComplGapNonnegSixThree ↔ CoPairMinorNonnegSixThree := by
  constructor
  · intro h D htie hprim c d hcd
    exact (coPairMinor_nonneg_iff_det_fourSet_nonneg D (by norm_num) hcd).mpr
      (h D htie hprim c d hcd)
  · intro h D htie hprim c d hcd
    exact (coPairMinor_nonneg_iff_det_fourSet_nonneg D (by norm_num) hcd).mp
      (h D htie hprim c d hcd)

/-- **THE PAIR FAMILY IS THE CO-PAIR MINOR FAMILY.**  Composition with the
landed sharp-involution exchange. -/
theorem pairMinorNonnegSixThree_iff_coPairMinorNonneg :
    PairMinorNonnegSixThree ↔ CoPairMinorNonnegSixThree :=
  pairMinorNonnegSixThree_iff_fourSetComplGapNonneg.trans
    fourSetComplGapNonnegSixThree_iff_coPairMinorNonneg

/-! ## Part 2 — the floor is a five-set resolvent cap -/

/-- **THE ERASED READING OPENS.**  The reading of an atom in the gap of the
five-set that erases another label is the six-set reading plus the
Sherman–Morrison spill of the erased label.  The landed
`Gtz.downdate_reading` at the total gap. -/
theorem erase_gap_reading_eq (D : WeightedDesign m k) (hm : 2 ≤ m) {c d : Fin m}
    (hne : totalGapReading D d ≠ 1) :
    D.atom c ⬝ᵥ ((subsetSum D (Finset.univ.erase d) - 1)⁻¹ *ᵥ D.atom c)
      = totalGapReading D c
        + (1 - totalGapReading D d)⁻¹ * coPairing D d c ^ 2 := by
  have hne' : D.atom d ⬝ᵥ ((totalGap D)⁻¹ *ᵥ D.atom d) ≠ 1 := hne
  rw [gap_erase_eq_totalGap_sub D d]
  show D.atom c ⬝ᵥ ((totalGap D
      - Matrix.vecMulVec (D.atom d) (D.atom d))⁻¹ *ᵥ D.atom c) = _
  rw [downdate_reading (totalGap D) (posDef_totalGap D hm) (D.atom d)
    (D.atom c) hne']
  rfl

/-- **THE CAP READS THE MINOR.**  Below the landed five-set clause, the erased
reading is at most one exactly when the co-pair minor is nonnegative.  The
four-set floor is a RESOLVENT READING CAP one level below the six-set
clause. -/
theorem erase_gap_reading_le_one_iff_coPairMinor_nonneg (D : WeightedDesign m k)
    (hm : 2 ≤ m) {c d : Fin m} (hlt : totalGapReading D d < 1) :
    D.atom c ⬝ᵥ ((subsetSum D (Finset.univ.erase d) - 1)⁻¹ *ᵥ D.atom c) ≤ 1
      ↔ 0 ≤ coPairMinor D c d := by
  rw [erase_gap_reading_eq D hm (ne_of_lt hlt)]
  have hpos : (0 : ℝ) < 1 - totalGapReading D d := by linarith
  rw [inv_mul_eq_div, coPairMinor, coPairing_comm D c d]
  constructor
  · intro h
    have hdiv : coPairing D d c ^ 2 / (1 - totalGapReading D d)
        ≤ 1 - totalGapReading D c := by linarith
    have hmul := (div_le_iff₀ hpos).mp hdiv
    nlinarith [hmul]
  · intro h
    have hsq : coPairing D d c ^ 2
        ≤ (1 - totalGapReading D c) * (1 - totalGapReading D d) := by
      nlinarith [h]
    have hdiv := (div_le_iff₀ hpos).mpr hsq
    linarith

/-- **THE TWO COMPLETIONS AGREE.**  A four-set is a five-set less either of the
two missing labels, and the two erased readings give one verdict: both caps
read the SAME symmetric co-pair minor. -/
theorem erase_gap_reading_cap_symm (D : WeightedDesign m k) (hm : 2 ≤ m)
    {c d : Fin m} (hc : totalGapReading D c < 1) (hd : totalGapReading D d < 1) :
    (D.atom c ⬝ᵥ ((subsetSum D (Finset.univ.erase d) - 1)⁻¹ *ᵥ D.atom c) ≤ 1
      ↔ D.atom d ⬝ᵥ ((subsetSum D (Finset.univ.erase c) - 1)⁻¹ *ᵥ D.atom d) ≤ 1) := by
  rw [erase_gap_reading_le_one_iff_coPairMinor_nonneg D hm hd,
    erase_gap_reading_le_one_iff_coPairMinor_nonneg D hm hc,
    coPairMinor_comm D c d]

/-- **THE FOUR-SET FAMILY IS THE ERASED READING CAP.**  At every primitive
`(6,3)` tie, every atom reads every erased five-set gap at most one.  The
landed five-set clause supplies the strict diagonal, and the cap is the exact
reformulation of the four-set floor. -/
theorem fourSetComplGapNonnegSixThree_iff_eraseReadingCap :
    FourSetComplGapNonnegSixThree
      ↔ ∀ D : WeightedDesign 6 3, IsTie D → IsPrimitiveDesign D →
          ∀ c d : Fin 6, c ≠ d →
            D.atom c ⬝ᵥ ((subsetSum D (Finset.univ.erase d) - 1)⁻¹ *ᵥ D.atom c) ≤ 1 := by
  rw [fourSetComplGapNonnegSixThree_iff_coPairMinorNonneg]
  constructor
  · intro h D htie hprim c d hcd
    exact (erase_gap_reading_le_one_iff_coPairMinor_nonneg D (by norm_num)
      (totalGapReading_lt_one_of_isPrimitiveDesign_of_isTie_sixThree D hprim htie d)).mpr
      (h D htie hprim c d hcd)
  · intro h D htie hprim c d hcd
    exact (erase_gap_reading_le_one_iff_coPairMinor_nonneg D (by norm_num)
      (totalGapReading_lt_one_of_isPrimitiveDesign_of_isTie_sixThree D hprim htie d)).mp
      (h D htie hprim c d hcd)

/-- Inserting the missing label converts the four-set gap into the erased
five-set downdate.  Pure set algebra, no hypothesis beyond distinctness. -/
theorem gap_compl_pair_eq_erase_downdate (D : WeightedDesign m k) {c d : Fin m}
    (hcd : c ≠ d) :
    subsetSum D (({c, d} : Finset (Fin m))ᶜ) - 1
      = (subsetSum D (Finset.univ.erase d) - 1) - atomMatrix (D.atom c) := by
  classical
  have hinsert : insert c ((({c, d} : Finset (Fin m))ᶜ)) = Finset.univ.erase d := by
    ext a
    simp only [Finset.mem_insert, Finset.mem_compl, Finset.mem_singleton,
      Finset.mem_erase, Finset.mem_univ, and_true, not_or]
    constructor
    · rintro (rfl | ⟨_, had⟩)
      · exact hcd
      · exact had
    · intro had
      by_cases hac : a = c
      · exact Or.inl hac
      · exact Or.inr ⟨hac, had⟩
  have hnotmem : c ∉ (({c, d} : Finset (Fin m))ᶜ) := by simp
  have hsplit : subsetSum D (Finset.univ.erase d)
      = atomMatrix (D.atom c) + subsetSum D (({c, d} : Finset (Fin m))ᶜ) := by
    rw [subsetSum, subsetSum, ← hinsert, Finset.sum_insert hnotmem]
  rw [hsplit]
  abel

/-- **THE DETERMINANT FLOOR UPGRADES ITSELF TO DOMINATION.**  At a primitive
tie the four-set gap is a positive definite five-set gap less one rank-one
atom, so it has at most one nonpositive eigenvalue: nonnegative determinant,
positive semidefiniteness, and the reading cap are ONE condition. -/
theorem dominates_compl_pair_iff_coPairMinor_nonneg (D : WeightedDesign 6 3)
    (hprim : IsPrimitiveDesign D) (htie : IsTie D) {c d : Fin 6} (hcd : c ≠ d) :
    Dominates D (({c, d} : Finset (Fin 6))ᶜ) ↔ 0 ≤ coPairMinor D c d := by
  have hpd := forall_posDef_gap_erase_of_isPrimitiveDesign_of_isTie D hprim htie d
  rw [Dominates, gap_compl_pair_eq_erase_downdate D hcd,
    show atomMatrix (D.atom c) = Matrix.vecMulVec (D.atom c) (D.atom c) from rfl,
    posSemidef_sub_vecMulVec_iff _ hpd (D.atom c)]
  exact erase_gap_reading_le_one_iff_coPairMinor_nonneg D (by norm_num)
    (totalGapReading_lt_one_of_isPrimitiveDesign_of_isTie_sixThree D hprim htie d)

/-- **THE FOUR-SET FAMILY SAYS EVERY FOUR-SET DOMINATES.**  The determinant
floor and weak domination of every complement-of-pair four-set are the same
family at primitive ties. -/
theorem fourSetComplGapNonnegSixThree_iff_forall_dominates_compl_pair :
    FourSetComplGapNonnegSixThree
      ↔ ∀ D : WeightedDesign 6 3, IsTie D → IsPrimitiveDesign D →
          ∀ c d : Fin 6, c ≠ d → Dominates D (({c, d} : Finset (Fin 6))ᶜ) := by
  rw [fourSetComplGapNonnegSixThree_iff_coPairMinorNonneg]
  constructor
  · intro h D htie hprim c d hcd
    exact (dominates_compl_pair_iff_coPairMinor_nonneg D hprim htie hcd).mpr
      (h D htie hprim c d hcd)
  · intro h D htie hprim c d hcd
    exact (dominates_compl_pair_iff_coPairMinor_nonneg D hprim htie hcd).mp
      (h D htie hprim c d hcd)

/-! ## Part 3 — the support law implies both families -/

/-- One more atom keeps weak domination: the inserted rank-one is positive
semidefinite. -/
theorem dominates_insert_of_dominates (D : WeightedDesign m k)
    {T : Finset (Fin m)} (hdom : Dominates D T) {e : Fin m} (he : e ∉ T) :
    Dominates D (insert e T) := by
  have hsplit : subsetSum D (insert e T) - 1
      = atomMatrix (D.atom e) + (subsetSum D T - 1) := by
    rw [subsetSum, subsetSum, Finset.sum_insert he]
    abel
  rw [Dominates, hsplit]
  exact (posSemidef_atomMatrix (D.atom e)).add hdom

/-- **THE SUPPORT LAW DOMINATES EVERY FOUR-SET.**  A four-set with all four
triples dependent is four coplanar atoms, which a primitive tie forbids.  So
some triple is independent, the law dominates it, and the fourth atom is
free. -/
theorem dominates_fourSet_of_supportLawAt (D : WeightedDesign 6 3)
    (htie : IsTie D) (hprim : IsPrimitiveDesign D)
    (hlaw : ∀ x y z : Fin 6, x ≠ y → x ≠ z → y ≠ z →
      tripleBracket (D.atom x) (D.atom y) (D.atom z) ≠ 0 →
        Dominates D ({x, y, z} : Finset (Fin 6)))
    {x y z w : Fin 6} (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w)
    (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w) :
    Dominates D ({x, y, z, w} : Finset (Fin 6)) := by
  classical
  rcases ne_or_eq (tripleBracket (D.atom x) (D.atom y) (D.atom z)) 0 with h1 | h1
  · have hset : ({x, y, z, w} : Finset (Fin 6)) = insert w {x, y, z} := by
      ext a
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    have hmem : w ∉ ({x, y, z} : Finset (Fin 6)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨Ne.symm hxw, Ne.symm hyw, Ne.symm hzw⟩
    rw [hset]
    exact dominates_insert_of_dominates D (hlaw x y z hxy hxz hyz h1) hmem
  rcases ne_or_eq (tripleBracket (D.atom x) (D.atom y) (D.atom w)) 0 with h2 | h2
  · have hset : ({x, y, z, w} : Finset (Fin 6)) = insert z {x, y, w} := by
      ext a
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    have hmem : z ∉ ({x, y, w} : Finset (Fin 6)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨Ne.symm hxz, Ne.symm hyz, hzw⟩
    rw [hset]
    exact dominates_insert_of_dominates D (hlaw x y w hxy hxw hyw h2) hmem
  rcases ne_or_eq (tripleBracket (D.atom x) (D.atom z) (D.atom w)) 0 with h3 | h3
  · have hset : ({x, y, z, w} : Finset (Fin 6)) = insert y {x, z, w} := by
      ext a
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    have hmem : y ∉ ({x, z, w} : Finset (Fin 6)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨Ne.symm hxy, hyz, hyw⟩
    rw [hset]
    exact dominates_insert_of_dominates D (hlaw x z w hxz hxw hzw h3) hmem
  rcases ne_or_eq (tripleBracket (D.atom y) (D.atom z) (D.atom w)) 0 with h4 | h4
  · have hset : ({x, y, z, w} : Finset (Fin 6)) = insert x {y, z, w} := by
      ext a
      simp only [Finset.mem_insert, Finset.mem_singleton]
    have hmem : x ∉ ({y, z, w} : Finset (Fin 6)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hxy, hxz, hxw⟩
    rw [hset]
    exact dominates_insert_of_dominates D (hlaw y z w hyz hyw hzw h4) hmem
  · exact (not_fourCoplanar_of_isPrimitiveDesign_of_isTie D hprim htie
      hxy hxz hxw hyz hyw hzw ⟨h1, h2, h3, h4⟩).elim

/-- **THE SUPPORT LAW GIVES THE FOUR-SET FAMILY.**  Every complement of a pair
dominates under the law, and its gap determinant is then nonnegative. -/
theorem fourSetComplGapNonnegSixThree_of_supportLaw (hlaw : SupportLawSixThree) :
    FourSetComplGapNonnegSixThree := by
  intro D htie hprim y z hyz
  have hcard : (({y, z} : Finset (Fin 6))ᶜ).card = 4 := by
    rw [Finset.card_compl, Finset.card_pair hyz]
    rfl
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hset⟩ :=
    Finset.card_eq_four.mp hcard
  rw [hset]
  exact (dominates_fourSet_of_supportLawAt D htie hprim
    (fun p q r hpq hpr hqr hbr => hlaw D htie hprim p q r hpq hpr hqr hbr)
    hab hac had hbc hbd hcd).det_nonneg

/-- **THE SUPPORT LAW GIVES THE PAIR FAMILY.**  Through the landed
sharp-involution exchange: the law dominates the four-sets of the sharp dual,
and the exchange carries the sign to the pair minors. -/
theorem pairMinorNonnegSixThree_of_supportLaw (hlaw : SupportLawSixThree) :
    PairMinorNonnegSixThree :=
  pairMinorNonnegSixThree_of_fourSetComplGapNonneg
    (fourSetComplGapNonnegSixThree_of_supportLaw hlaw)

/-- **THE SUPPORT LAW GIVES THE CO-MINOR FAMILY.**  An independent triple
dominates under the law, so its gap determinant is nonnegative outright. -/
theorem coMinorNonnegSixThree_of_supportLaw (hlaw : SupportLawSixThree) :
    CoMinorNonnegSixThree :=
  fun D htie hprim x y z hxy hxz hyz hbr =>
    (hlaw D htie hprim x y z hxy hxz hyz hbr).det_nonneg

/-- **THE LOOP CLOSES: THE SUPPORT LAW IS THE TWO WEAK FAMILIES.**  Theorem D
composes the families into the law; the coplanar cap and the exchange recover
both families from the law.  With the landed
`Gtz.pairMinorPositiveSixThree_of_supportLaw`, any member of this equivalence
class forces the strict pair-minor target. -/
theorem supportLawSixThree_iff_pairMinorNonneg_and_coMinorNonneg :
    SupportLawSixThree ↔ PairMinorNonnegSixThree ∧ CoMinorNonnegSixThree := by
  constructor
  · intro hlaw
    exact ⟨pairMinorNonnegSixThree_of_supportLaw hlaw,
      coMinorNonnegSixThree_of_supportLaw hlaw⟩
  · rintro ⟨hminor, hco⟩
    exact supportLawSixThree_of_pairMinorNonneg_of_coMinorNonneg hminor hco

/-! ## Part 4 — the Cauchy–Schwarz floor, and its exact refutation -/

/-- **CAUCHY–SCHWARZ IN THE INVERSE TOTAL GAP.**  The squared co-pairing is at
most the product of the two readings.  Free, at every size and rank. -/
theorem sq_coPairing_le_mul_totalGapReading (D : WeightedDesign m k) (hm : 2 ≤ m)
    (c d : Fin m) :
    coPairing D c d ^ 2 ≤ totalGapReading D c * totalGapReading D d := by
  have hCS : coPairing D c d ^ 2
      ≤ totalGapReading D d * totalGapReading D c :=
    quadForm_sq_le_mul_of_posSemidef (posDef_totalGap_inv D hm).posSemidef
      (D.atom c) (D.atom d)
  linarith [hCS, mul_comm (totalGapReading D d) (totalGapReading D c)]

/-- **THE FREE FLOOR ON THE MINOR.**  Cauchy–Schwarz alone floors every
co-pair minor by one less the two readings. -/
theorem one_sub_add_le_coPairMinor (D : WeightedDesign m k) (hm : 2 ≤ m)
    (c d : Fin m) :
    1 - totalGapReading D c - totalGapReading D d ≤ coPairMinor D c d := by
  have h := sq_coPairing_le_mul_totalGapReading D hm c d
  rw [coPairMinor]
  nlinarith [h]

/-- **THE PAIRWISE CRITERION.**  A pair whose readings sum to at most one has
a nonnegative co-pair minor — no tie, no primitivity. -/
theorem coPairMinor_nonneg_of_totalGapReading_add_le_one (D : WeightedDesign m k)
    (hm : 2 ≤ m) {c d : Fin m}
    (h : totalGapReading D c + totalGapReading D d ≤ 1) :
    0 ≤ coPairMinor D c d := by
  have := one_sub_add_le_coPairMinor D hm c d
  linarith

/-- **THE TWO LARGEST READINGS OVERSPEND.**  At every `(6,3)` design two
distinct labels have readings summing to at least `1 + tr (totalGap)⁻¹ / 3`:
the reading total is `3` plus the inverse trace, and the top two labels carry
at least a third of it above the base. -/
theorem exists_pair_totalGapReading_add_ge (D : WeightedDesign 6 3) :
    ∃ c d : Fin 6, c ≠ d
      ∧ 1 + Matrix.trace (totalGap D)⁻¹ / 3
          ≤ totalGapReading D c + totalGapReading D d := by
  classical
  have hsum := sum_totalGapReading D (show (2 : ℕ) ≤ 6 by norm_num)
  norm_num at hsum
  obtain ⟨c, -, hc⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 6))
    (totalGapReading D) ⟨0, Finset.mem_univ 0⟩
  have hcard : ((Finset.univ : Finset (Fin 6)).erase c).card = 5 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ,
      Fintype.card_fin]
  have hnonempty : ((Finset.univ : Finset (Fin 6)).erase c).Nonempty :=
    Finset.card_pos.mp (by rw [hcard]; norm_num)
  obtain ⟨d, hdmem, hd⟩ := Finset.exists_max_image _ (totalGapReading D) hnonempty
  have hdc : d ≠ c := (Finset.mem_erase.mp hdmem).1
  refine ⟨c, d, hdc.symm, ?_⟩
  have hsplit : (∑ label, totalGapReading D label)
      = totalGapReading D c
        + ∑ label ∈ (Finset.univ : Finset (Fin 6)).erase c,
            totalGapReading D label :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ c)).symm
  have hbound : (∑ label ∈ (Finset.univ : Finset (Fin 6)).erase c,
        totalGapReading D label) ≤ 5 * totalGapReading D d := by
    have hle : (∑ label ∈ (Finset.univ : Finset (Fin 6)).erase c,
          totalGapReading D label)
        ≤ ∑ _label ∈ (Finset.univ : Finset (Fin 6)).erase c,
            totalGapReading D d :=
      Finset.sum_le_sum fun label hmem => hd label hmem
    rw [Finset.sum_const, hcard, nsmul_eq_mul] at hle
    push_cast at hle
    exact hle
  have hdlec : totalGapReading D d ≤ totalGapReading D c := hc d (Finset.mem_univ d)
  linarith [hsum, hsplit, hbound, hdlec]

/-- **THE PROPOSED CORE IS FALSE AT EVERY DESIGN.**  No `(6,3)` design has all
fifteen reading pair sums at most one: the inverse trace is positive, so the
top pair exceeds one strictly.  The pairwise Cauchy–Schwarz criterion can
therefore NEVER decide all fifteen pairs, and the honest endpoint of the
four-set floor is the whitened minor itself. -/
theorem not_forall_totalGapReading_add_le_one (D : WeightedDesign 6 3) :
    ¬ ∀ c d : Fin 6, c ≠ d →
        totalGapReading D c + totalGapReading D d ≤ 1 := by
  intro hall
  obtain ⟨c, d, hcd, hge⟩ := exists_pair_totalGapReading_add_ge D
  have htr : 0 < Matrix.trace (totalGap D)⁻¹ :=
    trace_totalGap_inv_pos D (by norm_num) (by norm_num)
  have := hall c d hcd
  linarith

/-! ## Part 5 — the signature split of `1 − Π` -/

/-- **THE GALE SPACE IS FIXED.**  The resolvent Gram annihilates every atom
dependency, so `1 − Π` carries eigenvalue one on the Gale space. -/
theorem resolventMatrix_mulVec_eq_zero_of_dependency (D : WeightedDesign m k)
    {coeff : Fin m → ℝ} (hdep : ∑ c, coeff c • D.atom c = 0) :
    resolventMatrix D *ᵥ coeff = 0 := by
  funext a
  have hrow : (resolventMatrix D *ᵥ coeff) a
      = ∑ c, coeff c * (D.atom a ⬝ᵥ ((totalGap D)⁻¹ *ᵥ D.atom c)) := by
    simp only [Matrix.mulVec, dotProduct, resolventMatrix_apply]
    exact Finset.sum_congr rfl fun c _ => mul_comm _ _
  have hcollect : ∑ c, coeff c * (D.atom a ⬝ᵥ ((totalGap D)⁻¹ *ᵥ D.atom c))
      = D.atom a ⬝ᵥ ((totalGap D)⁻¹ *ᵥ (∑ c, coeff c • D.atom c)) := by
    rw [Matrix.mulVec_sum, dotProduct_sum]
    exact Finset.sum_congr rfl fun c _ => by
      rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
  have hzero : (0 : Fin m → ℝ) a = 0 := rfl
  rw [hzero, hrow, hcollect, hdep, Matrix.mulVec_zero, dotProduct_zero]

/-- `1 − Π` fixes every dependency: the explicit eigenvalue-one clause. -/
theorem one_sub_resolventMatrix_mulVec_of_dependency (D : WeightedDesign m k)
    {coeff : Fin m → ℝ} (hdep : ∑ c, coeff c • D.atom c = 0) :
    ((1 : Matrix (Fin m) (Fin m) ℝ) - resolventMatrix D) *ᵥ coeff = coeff := by
  rw [Matrix.sub_mulVec, resolventMatrix_mulVec_eq_zero_of_dependency D hdep,
    Matrix.one_mulVec, sub_zero]

/-- **THE DESIGN SPACE IS READ NEGATIVELY.**  On the row of pairings against a
probe, `1 − Π` returns MINUS the pairings against the resolvent probe: the
design space carries `−G⁻¹`, so `1 − Π` has signature `(m − k, k)`. -/
theorem one_sub_resolventMatrix_mulVec_atomPairing (D : WeightedDesign m k)
    (hm : 2 ≤ m) (probe : Fin k → ℝ) :
    ((1 : Matrix (Fin m) (Fin m) ℝ) - resolventMatrix D)
        *ᵥ (fun c => D.atom c ⬝ᵥ probe)
      = fun c => -(D.atom c ⬝ᵥ ((totalGap D)⁻¹ *ᵥ probe)) := by
  have hunit : IsUnit (totalGap D).det := isUnit_det_totalGap D hm
  funext a
  have hrow : (resolventMatrix D *ᵥ (fun c => D.atom c ⬝ᵥ probe)) a
      = ∑ c, (D.atom c ⬝ᵥ probe)
          * (D.atom a ⬝ᵥ ((totalGap D)⁻¹ *ᵥ D.atom c)) := by
    simp only [Matrix.mulVec, dotProduct, resolventMatrix_apply]
    exact Finset.sum_congr rfl fun c _ => mul_comm _ _
  have hcollect : ∑ c, (D.atom c ⬝ᵥ probe)
        * (D.atom a ⬝ᵥ ((totalGap D)⁻¹ *ᵥ D.atom c))
      = D.atom a ⬝ᵥ ((totalGap D)⁻¹
          *ᵥ (∑ c, (D.atom c ⬝ᵥ probe) • D.atom c)) := by
    rw [Matrix.mulVec_sum, dotProduct_sum]
    exact Finset.sum_congr rfl fun c _ => by
      rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
  have hmoment : (∑ c, (D.atom c ⬝ᵥ probe) • D.atom c)
      = subsetSum D Finset.univ *ᵥ probe := by
    rw [subsetSum, Matrix.sum_mulVec]
    refine Finset.sum_congr rfl fun c _ => ?_
    exact (vecMulVec_mulVec_eq (D.atom c) (D.atom c) probe).symm
  have hshift : subsetSum D Finset.univ *ᵥ probe
      = totalGap D *ᵥ probe + probe := by
    have hsum : subsetSum D Finset.univ = totalGap D + 1 := by
      rw [totalGap]
      abel
    rw [hsum, Matrix.add_mulVec, Matrix.one_mulVec]
  have hcancel : (totalGap D)⁻¹ *ᵥ (totalGap D *ᵥ probe) = probe := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
  have hsub : (((1 : Matrix (Fin m) (Fin m) ℝ) - resolventMatrix D)
        *ᵥ (fun c => D.atom c ⬝ᵥ probe)) a
      = (D.atom a ⬝ᵥ probe)
        - (resolventMatrix D *ᵥ (fun c => D.atom c ⬝ᵥ probe)) a := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    rfl
  rw [hsub, hrow, hcollect, hmoment, hshift, Matrix.mulVec_add, hcancel,
    dotProduct_add]
  show _ = -(D.atom a ⬝ᵥ ((totalGap D)⁻¹ *ᵥ probe))
  ring

/-- **THE SCALAR SPLIT.**  `G⁻¹ = S⁻¹ + G⁻¹ S⁻¹` for the total gap `G` and the
full moment `S = G + 1`: the resolvent splits into the Gale projection kernel
and the sink. -/
theorem totalGap_inv_sub_subsetSum_univ_inv (D : WeightedDesign m k) (hm : 2 ≤ m) :
    (totalGap D)⁻¹ - (subsetSum D Finset.univ)⁻¹
      = (totalGap D)⁻¹ * (subsetSum D Finset.univ)⁻¹ := by
  have hS : (subsetSum D Finset.univ).PosDef := by
    have hG := posDef_totalGap D hm
    have hsum : subsetSum D Finset.univ = totalGap D + 1 := by
      rw [totalGap]
      abel
    rw [hsum]
    exact hG.add_posSemidef Matrix.PosSemidef.one
  have hGunit : IsUnit (totalGap D).det := isUnit_det_totalGap D hm
  have hSunit : IsUnit (subsetSum D Finset.univ).det :=
    isUnit_iff_ne_zero.mpr (ne_of_gt hS.det_pos)
  have hGS : (totalGap D)⁻¹ * subsetSum D Finset.univ
        * (subsetSum D Finset.univ)⁻¹
      = (totalGap D)⁻¹ := by
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hSunit, Matrix.mul_one]
  have hGG : (totalGap D)⁻¹ * totalGap D * (subsetSum D Finset.univ)⁻¹
      = (subsetSum D Finset.univ)⁻¹ := by
    rw [Matrix.nonsing_inv_mul _ hGunit, Matrix.one_mul]
  have hkey : (totalGap D)⁻¹ * (subsetSum D Finset.univ - totalGap D)
        * (subsetSum D Finset.univ)⁻¹
      = (totalGap D)⁻¹ - (subsetSum D Finset.univ)⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hGS, hGG]
  have hone : subsetSum D Finset.univ - totalGap D = 1 := by
    rw [totalGap]
    abel
  rw [← hkey, hone, Matrix.mul_one]

/-- **THE ENTRYWISE SPLIT `1 − Π = P_Gale − Sink`.**  Every resolvent reading
is the moment-inverse reading plus the sink reading, so the fifteen-block
condition pits the Gale block against the sink block at every pair. -/
theorem resolventReading_split (D : WeightedDesign m k) (hm : 2 ≤ m) (a b : Fin m) :
    resolventReading D a b
      = D.atom a ⬝ᵥ ((subsetSum D Finset.univ)⁻¹ *ᵥ D.atom b)
        + D.atom a ⬝ᵥ (((totalGap D)⁻¹ * (subsetSum D Finset.univ)⁻¹)
            *ᵥ D.atom b) := by
  have hdecomp : (totalGap D)⁻¹
      = (subsetSum D Finset.univ)⁻¹
        + (totalGap D)⁻¹ * (subsetSum D Finset.univ)⁻¹ := by
    rw [← totalGap_inv_sub_subsetSum_univ_inv D hm]
    abel
  have hread : resolventReading D a b
      = D.atom a ⬝ᵥ (((subsetSum D Finset.univ)⁻¹
          + (totalGap D)⁻¹ * (subsetSum D Finset.univ)⁻¹) *ᵥ D.atom b) := by
    show D.atom a ⬝ᵥ ((totalGap D)⁻¹ *ᵥ D.atom b) = _
    rw [← hdecomp]
  rw [hread, Matrix.add_mulVec, dotProduct_add]

/-- **SYLVESTER AT SIZE TWO.**  A symmetric `2 × 2` with nonnegative diagonal
and nonnegative determinant is positive semidefinite. -/
theorem posSemidef_fin_two_of_transpose_eq_of_diag_nonneg_of_det_nonneg
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hsymm : Mᵀ = M)
    (h00 : 0 ≤ M 0 0) (h11 : 0 ≤ M 1 1) (hdet : 0 ≤ M.det) :
    M.PosSemidef := by
  rw [posSemidef_iff_quadForm_nonneg M hsymm]
  intro v
  have h10 : M 1 0 = M 0 1 := by
    have := congrFun (congrFun hsymm 0) 1
    simpa [Matrix.transpose_apply] using this
  have hsq : M 0 1 ^ 2 ≤ M 0 0 * M 1 1 := by
    rw [Matrix.det_fin_two, h10] at hdet
    nlinarith [hdet]
  have hquad : v ⬝ᵥ (M *ᵥ v)
      = M 0 0 * v 0 ^ 2 + 2 * M 0 1 * (v 0 * v 1) + M 1 1 * v 1 ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, h10]
    ring
  rw [hquad]
  rcases eq_or_lt_of_le h00 with h0 | h0
  · have h01z : M 0 1 = 0 := by
      nlinarith [hsq, sq_nonneg (M 0 1)]
    rw [h01z, ← h0]
    nlinarith [sq_nonneg (v 1), h11]
  · nlinarith [sq_nonneg (M 0 0 * v 0 + M 0 1 * v 1), h0,
      mul_nonneg (sub_nonneg.mpr hsq) (sq_nonneg (v 1))]

/-- The `2 × 2` principal block of `1 − Π` at a distinct pair has the co-pair
minor as its determinant. -/
theorem det_one_sub_resolventBlock_eq_coPairMinor (D : WeightedDesign m k)
    {c d : Fin m} (hcd : c ≠ d) :
    (((1 : Matrix (Fin m) (Fin m) ℝ) - resolventMatrix D).submatrix
        ![c, d] ![c, d]).det
      = coPairMinor D c d := by
  have e00 : (((1 : Matrix (Fin m) (Fin m) ℝ) - resolventMatrix D).submatrix
      ![c, d] ![c, d]) 0 0 = 1 - totalGapReading D c := by
    simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.cons_val_zero,
      Matrix.one_apply_eq]
    rfl
  have e11 : (((1 : Matrix (Fin m) (Fin m) ℝ) - resolventMatrix D).submatrix
      ![c, d] ![c, d]) 1 1 = 1 - totalGapReading D d := by
    simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.cons_val_one,
      Matrix.one_apply_eq]
    rfl
  have e01 : (((1 : Matrix (Fin m) (Fin m) ℝ) - resolventMatrix D).submatrix
      ![c, d] ![c, d]) 0 1 = -(coPairing D c d) := by
    simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.one_apply_ne hcd]
    show 0 - resolventReading D c d = _
    rw [zero_sub]
    rfl
  have e10 : (((1 : Matrix (Fin m) (Fin m) ℝ) - resolventMatrix D).submatrix
      ![c, d] ![c, d]) 1 0 = -(coPairing D d c) := by
    simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.one_apply_ne (Ne.symm hcd)]
    show 0 - resolventReading D d c = _
    rw [zero_sub]
    rfl
  rw [Matrix.det_fin_two, e00, e01, e10, e11, coPairMinor,
    coPairing_comm D d c]
  ring

/-- **THE LOCAL FORM OF THE FAMILY.**  At a pair with both readings below one,
the co-pair minor is nonnegative exactly when the `2 × 2` block of `1 − Π` is
positive semidefinite — through the split, exactly when the sink block sits
below the Gale block in the Loewner order. -/
theorem coPairMinor_nonneg_iff_posSemidef_one_sub_resolventBlock
    (D : WeightedDesign m k) (hm : 2 ≤ m) {c d : Fin m} (hcd : c ≠ d)
    (hc : totalGapReading D c < 1) (hd : totalGapReading D d < 1) :
    0 ≤ coPairMinor D c d
      ↔ (((1 : Matrix (Fin m) (Fin m) ℝ) - resolventMatrix D).submatrix
          ![c, d] ![c, d]).PosSemidef := by
  constructor
  · intro h
    have hsymm : (((1 : Matrix (Fin m) (Fin m) ℝ) - resolventMatrix D).submatrix
        ![c, d] ![c, d])ᵀ
        = ((1 : Matrix (Fin m) (Fin m) ℝ) - resolventMatrix D).submatrix
            ![c, d] ![c, d] := by
      rw [Matrix.transpose_submatrix, Matrix.transpose_sub, Matrix.transpose_one,
        resolventMatrix_symm D hm]
    refine posSemidef_fin_two_of_transpose_eq_of_diag_nonneg_of_det_nonneg hsymm
      ?_ ?_ ?_
    · show (0 : ℝ) ≤ (((1 : Matrix (Fin m) (Fin m) ℝ) - resolventMatrix D).submatrix
        ![c, d] ![c, d]) 0 0
      simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.cons_val_zero,
        Matrix.one_apply_eq]
      show (0 : ℝ) ≤ 1 - totalGapReading D c
      linarith
    · show (0 : ℝ) ≤ (((1 : Matrix (Fin m) (Fin m) ℝ) - resolventMatrix D).submatrix
        ![c, d] ![c, d]) 1 1
      simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.cons_val_one,
        Matrix.one_apply_eq]
      show (0 : ℝ) ≤ 1 - totalGapReading D d
      linarith
    · rw [det_one_sub_resolventBlock_eq_coPairMinor D hcd]
      exact h
  · intro h
    rw [← det_one_sub_resolventBlock_eq_coPairMinor D hcd]
    exact h.det_nonneg

end Gtz
