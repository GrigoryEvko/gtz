/-
# The closed form of the mixed characteristic polynomial at rank three

`Gtz.mixedCharPoly` is the volume-sampling mixture of the characteristic
polynomials of the subset atom sums.  This module proves its closed form at
rank three, at every size and at every weight:

    `q(x) = x³ − A·x² + B·x − C` ,

with the three moments in the tree's own volume vocabulary:

    `A = Gtz.mixedTraceMoment D  = ∑_c t_c·ℓ_c²`
    `B = Gtz.mixedAreaMoment D   = (∑_p ∑_q δ_pq·w_pq) / 2`
    `C = Gtz.mixedVolumeMoment D = ∑_{|T|=3} det P_T · det S_T` .

Here `δ_pq = Gtz.pairVolume` is the pair mass and `w_pq = Gtz.crossNormSq` is
the squared area.  The theorem is `Gtz.mixedCharPoly_eval_closedForm`.

## The derivation, and the one new combinatorial brick

Each summand of `Gtz.mixedCharPoly_eval` is a shifted determinant, and the
landed `Gtz.det_scalar_sub_eq_characteristicCubic` expands it into the trace,
the second invariant, and the determinant of `S_T`.  The sum against the
shadow measure then needs three aggregates:

  * The total mass is one — the landed `Gtz.sum_shadowDeterminant_eq_one`.
  * The trace aggregate is `A` — through the DPP ONE-POINT MARGINAL.
  * The invariant aggregate is `B` — through the DPP TWO-POINT MARGINAL.

The tree carried the one-point marginal only as a named hypothesis,
`Gtz.IsProjectionOnePointMarginal` (`Gtz/Design/VolumeSamplingAverage.lean`),
with a construction plan and three theorems conditional on it.  This module
DISCHARGES it at rank three (`Gtz.isProjectionOnePointMarginal_rankThree`):

    `∑_{T ∋ c, |T|=3} det P_T = t_c·ℓ_c = Gtz.shareOf D c` ,

and proves the two-point sibling
(`Gtz.sum_shadowDeterminant_pair_eq_pairVolume`):

    `∑_{T ⊇ {p,q}, |T|=3} det P_T = Gtz.pairVolume D p q` .

The engine is one extraction lemma on subset sums,
`Gtz.sum_powersetCard_succ_filter_mem`, which trades the subsets through a
fixed label for the smaller subsets of the erased ground set.  Two
applications reduce each marginal to the landed ORDERED row laws of
`Gtz/Wave/TwentyVolumeMarginals.lean`
(`Gtz.sum_selectionVolume_eq_pairVolume`,
`Gtz.sum_sum_selectionVolume_eq_two_mul_shareOf`), because the shadow
determinant of a spanning triple IS the selection volume
(`Gtz.shadowDeterminant_triple_eq_selectionVolume`).

## The corollaries

  * `Gtz.mixedCharPoly_eval_one_closedForm`: `q(1) = 1 − A + B − C`.
  * `Gtz.TieMixedRootOneSixThree`: the Prop `A − B + C = 1` at every `(6,3)`
    tie — the scalar shadow of the Support Law, NOT proved here.
    `Gtz.tieMixedRootOneSixThree_iff_eval_one` reads it as `q(1) = 0`.
  * The tetrahedron: `Gtz.mixedCharPoly_tetraDesign` is FOUND LANDED in
    `Gtz/Quantitative/ExpectedCharPolynomial.lean` with the expansion
    `X³ − 9X² + 24X − 16`.  The moment values `A = 9`, `B = 24`, `C = 16`
    fall out of the closed form here
    (`Gtz.mixedTraceMoment_tetraDesign` and its two siblings).
  * The sign fixture `Gtz.dupBasisDesign`: three doubled basis directions at
    weight `1/6`, atoms `√3·e_i`.  Its mixture is `(X − 3)³` exactly
    (`Gtz.mixedCharPoly_dupBasisDesign`), so `q(1) = −8 < 0` while the landed
    `Gtz.rootKillDesign` has `q(1) = 7/16 > 0`: OFF the tie locus `q(1)` has
    no universal sign (`Gtz.mixedCharPoly_eval_one_no_universal_sign`).  The
    fixture is not a tie (`Gtz.not_isTie_dupBasisDesign`), and its moments are
    `A = 9`, `B = 27`, `C = 27`.

The conditional theorems
`Gtz.expectedSubsetTrace_eq_expectedElementary_one_of_marginal`,
`Gtz.coeff_mixedCharPoly_pred_rank_of_marginal` and
`Gtz.coeff_mixedCharPoly_two_le_neg_nine_of_marginal` become unconditional at
rank three through the discharged marginal.
-/
import Mathlib
import Gtz.Core.Basic
import Gtz.Certificates.ResidueDissolution
import Gtz.Reduction.PolarGapDeterminant
import Gtz.Reduction.MixedCharPolynomial
import Gtz.Quantitative.WindowPolarity
import Gtz.Quantitative.ExpectedCharPolynomial
import Gtz.Wave.TripleVolumeRowLaw
import Gtz.Wave.TripleInvariantLedger
import Gtz.Wave.DependencyAtomCap
import Gtz.Wave.TwentyVolumeMarginals
import Gtz.Wave.KOneWedgeProducer

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

namespace Gtz

open Matrix

variable {m k : ℕ}

/-! ## 1. The extraction kit for subset sums -/

/-- A nested conditional with a zero default splits into two conditionals. -/
theorem ite_and_zero {P Q : Prop} [Decidable P] [Decidable Q] (a : ℝ) :
    (if P ∧ Q then a else 0) = (if P then (if Q then a else 0) else 0) := by
  by_cases hP : P
  · by_cases hQ : Q
    · rw [if_pos ⟨hP, hQ⟩, if_pos hP, if_pos hQ]
    · rw [if_neg (fun h => hQ h.2), if_pos hP, if_neg hQ]
  · rw [if_neg (fun h => hP h.1), if_neg hP]

/-- The sum over the one-element subsets is the sum over the elements. -/
theorem sum_powersetCard_one {α : Type*} (s : Finset α) (F : Finset α → ℝ) :
    ∑ S ∈ s.powersetCard 1, F S = ∑ x ∈ s, F {x} := by
  rw [Finset.powersetCard_one, Finset.sum_map]
  rfl

/-- **THE EXTRACTION LEMMA.**  The sum over the `(n+1)`-subsets through a fixed
element is the sum over the `n`-subsets of the erased ground set.  The
bijection puts the fixed element in and takes it out. -/
theorem sum_powersetCard_succ_filter_mem {α : Type*} [DecidableEq α] {s : Finset α} {x : α}
    (hx : x ∈ s) (n : ℕ) (F : Finset α → ℝ) :
    ∑ T ∈ s.powersetCard (n + 1), (if x ∈ T then F T else 0)
      = ∑ S ∈ (s.erase x).powersetCard n, F (insert x S) := by
  classical
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun T => T.erase x) (fun S => insert x S) ?_ ?_ ?_ ?_ ?_
  · intro T hT
    obtain ⟨hmemP, hxT⟩ := Finset.mem_filter.mp hT
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hmemP
    refine Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase x hsub, ?_⟩
    rw [Finset.card_erase_of_mem hxT, hcard]
    omega
  · intro S hS
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hS
    have hxS : x ∉ S := fun hmem => Finset.notMem_erase x s (hsub hmem)
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.insert_subset hx (hsub.trans (Finset.erase_subset x s)), ?_⟩,
      Finset.mem_insert_self x S⟩
    rw [Finset.card_insert_of_notMem hxS, hcard]
  · intro T hT
    exact Finset.insert_erase (Finset.mem_filter.mp hT).2
  · intro S hS
    have hxS : x ∉ S := fun hmem =>
      Finset.notMem_erase x s ((Finset.mem_powersetCard.mp hS).1 hmem)
    exact Finset.erase_insert hxS
  · intro T hT
    rw [Finset.insert_erase (Finset.mem_filter.mp hT).2]

/-- The extraction lemma at pair size. -/
theorem sum_powersetCard_two_filter_mem {α : Type*} [DecidableEq α] {s : Finset α} {x : α}
    (hx : x ∈ s) (F : Finset α → ℝ) :
    ∑ T ∈ s.powersetCard 2, (if x ∈ T then F T else 0)
      = ∑ S ∈ (s.erase x).powersetCard 1, F (insert x S) :=
  sum_powersetCard_succ_filter_mem hx 1 F

/-- The extraction lemma at triple size. -/
theorem sum_powersetCard_three_filter_mem {α : Type*} [DecidableEq α] {s : Finset α} {x : α}
    (hx : x ∈ s) (F : Finset α → ℝ) :
    ∑ T ∈ s.powersetCard 3, (if x ∈ T then F T else 0)
      = ∑ S ∈ (s.erase x).powersetCard 2, F (insert x S) :=
  sum_powersetCard_succ_filter_mem hx 2 F

/-- **THE PAIR DOUBLING LAW.**  Twice the sum over the two-element subsets is
the ordered double sum, because each pair carries exactly two orders.  The
proof counts the two members of each pair and extracts each of them. -/
theorem two_mul_sum_powersetCard_two {α : Type*} [DecidableEq α] (s : Finset α)
    (F : Finset α → ℝ) :
    2 * ∑ S ∈ s.powersetCard 2, F S
      = ∑ p ∈ s, ∑ q ∈ s.erase p, F (insert p {q}) := by
  classical
  have hcount : ∀ T ∈ s.powersetCard 2, (2 : ℝ) * F T
      = ∑ p ∈ s, (if p ∈ T then F T else 0) := by
    intro T hT
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hT
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub, Finset.sum_const, hcard,
      nsmul_eq_mul]
    norm_num
  calc 2 * ∑ S ∈ s.powersetCard 2, F S
      = ∑ T ∈ s.powersetCard 2, ∑ p ∈ s, (if p ∈ T then F T else 0) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl hcount
    _ = ∑ p ∈ s, ∑ T ∈ s.powersetCard 2, (if p ∈ T then F T else 0) := Finset.sum_comm
    _ = ∑ p ∈ s, ∑ q ∈ s.erase p, F (insert p {q}) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [sum_powersetCard_two_filter_mem hp]
        exact sum_powersetCard_one _ _

/-! ## 2. The shadow determinant of a spanning triple is the selection volume -/

/-- **THE TRIPLE SHADOW IS THE TRIPLE MASS.**  At three distinct labels the
shadow determinant is the weight product times the squared bracket, which is
`Gtz.selectionVolume`.  The two landed halves are the enumeration-free shadow
evaluation and the triple determinant. -/
theorem shadowDeterminant_triple_eq_selectionVolume (D : WeightedDesign m 3)
    {a b c : Fin m} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    shadowDeterminant D ({a, b, c} : Finset (Fin m)) = selectionVolume D a b c := by
  have hcard : ({a, b, c} : Finset (Fin m)).card = 3 :=
    Finset.card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩
  have hprod : ∏ i ∈ ({a, b, c} : Finset (Fin m)), D.weight i
      = D.weight a * (D.weight b * D.weight c) := by
    rw [Finset.prod_insert (by simp [hab, hac]), Finset.prod_insert (by simp [hbc]),
      Finset.prod_singleton]
  rw [shadowDeterminant_eq_weightProduct_mul_detSubsetSum D hcard,
    det_subsetSum_triple D hab hac hbc, hprod, selectionVolume]
  ring

/-! ## 3. The two DPP marginals at rank three -/

/-- **THE ONE-POINT MARGINAL AT RANK THREE.**  The shadow masses of the triples
through a label total that label's share `t_c·ℓ_c`.  The extraction lemma and
the pair doubling law reduce the subset sum to the landed ordered marginal
`Gtz.sum_sum_selectionVolume_eq_two_mul_shareOf`. -/
theorem sum_shadowDeterminant_mem_eq_shareOf (D : WeightedDesign m 3) (center : Fin m) :
    ∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard 3,
        (if center ∈ T then shadowDeterminant D T else 0)
      = shareOf D center := by
  classical
  rw [sum_powersetCard_three_filter_mem (Finset.mem_univ center)]
  have hdouble := two_mul_sum_powersetCard_two (Finset.univ.erase center)
    (fun S => shadowDeterminant D (insert center S))
  have hinner : ∀ p ∈ Finset.univ.erase center,
      ∑ q ∈ (Finset.univ.erase center).erase p,
          shadowDeterminant D (insert center (insert p ({q} : Finset (Fin m))))
        = ∑ q, selectionVolume D center p q := by
    intro p hp
    have hpc : p ≠ center := (Finset.mem_erase.mp hp).1
    have hstep : ∀ q ∈ (Finset.univ.erase center).erase p,
        shadowDeterminant D (insert center (insert p ({q} : Finset (Fin m))))
          = selectionVolume D center p q := by
      intro q hq
      have hqp : q ≠ p := (Finset.mem_erase.mp hq).1
      have hqc : q ≠ center := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hq)).1
      exact shadowDeterminant_triple_eq_selectionVolume D hpc.symm hqc.symm hqp.symm
    rw [Finset.sum_congr rfl hstep,
      Finset.sum_erase _ (selectionVolume_repeat_right D center p),
      Finset.sum_erase _ (selectionVolume_repeat_outer D center p)]
  have hrhs : ∑ p ∈ Finset.univ.erase center, ∑ q ∈ (Finset.univ.erase center).erase p,
      shadowDeterminant D (insert center (insert p ({q} : Finset (Fin m))))
        = 2 * shareOf D center := by
    rw [Finset.sum_congr rfl hinner,
      Finset.sum_erase (f := fun p => ∑ q, selectionVolume D center p q) Finset.univ
        (Finset.sum_eq_zero fun q _ => selectionVolume_repeat_first D center q),
      sum_sum_selectionVolume_eq_two_mul_shareOf D center]
  linarith [hdouble, hrhs]

/-- **THE NAMED HYPOTHESIS IS A THEOREM AT RANK THREE.**  Every `(m,3)` design
obeys the DPP one-point inclusion identity.  The three conditional theorems of
`Gtz/Quantitative/ExpectedCharPolynomial.lean` and
`Gtz/Design/VolumeSamplingAverage.lean` become unconditional here. -/
theorem isProjectionOnePointMarginal_rankThree (D : WeightedDesign m 3) :
    IsProjectionOnePointMarginal D := by
  intro atomIndex
  rw [sum_shadowDeterminant_mem_eq_shareOf D atomIndex, shareOf]

/-- **THE TWO-POINT MARGINAL AT RANK THREE.**  The shadow masses of the triples
through a pair total that pair's mass `Gtz.pairVolume`.  Two extractions reduce
the subset sum to the landed row law `Gtz.sum_selectionVolume_eq_pairVolume`. -/
theorem sum_shadowDeterminant_pair_eq_pairVolume (D : WeightedDesign m 3)
    {p q : Fin m} (hpq : p ≠ q) :
    ∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard 3,
        (if p ∈ T ∧ q ∈ T then shadowDeterminant D T else 0)
      = pairVolume D p q := by
  classical
  have hsplit : ∀ T ∈ (Finset.univ : Finset (Fin m)).powersetCard 3,
      (if p ∈ T ∧ q ∈ T then shadowDeterminant D T else 0)
        = (if p ∈ T then (if q ∈ T then shadowDeterminant D T else 0) else 0) := by
    intro T _
    exact ite_and_zero _
  rw [Finset.sum_congr rfl hsplit,
    sum_powersetCard_three_filter_mem (Finset.mem_univ p)]
  have hcond : ∀ S ∈ (Finset.univ.erase p).powersetCard 2,
      (if q ∈ insert p S then shadowDeterminant D (insert p S) else 0)
        = (if q ∈ S then shadowDeterminant D (insert p S) else 0) := by
    intro S _
    by_cases hq : q ∈ S
    · rw [if_pos (Finset.mem_insert_of_mem hq), if_pos hq]
    · rw [if_neg ?_, if_neg hq]
      intro hmem
      rcases Finset.mem_insert.mp hmem with heq | hmem'
      · exact hpq heq.symm
      · exact hq hmem'
  rw [Finset.sum_congr rfl hcond,
    sum_powersetCard_two_filter_mem (Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩),
    sum_powersetCard_one]
  have hstep : ∀ r ∈ (Finset.univ.erase p).erase q,
      shadowDeterminant D (insert p (insert q ({r} : Finset (Fin m))))
        = selectionVolume D p q r := by
    intro r hr
    have hrq : r ≠ q := (Finset.mem_erase.mp hr).1
    have hrp : r ≠ p := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hr)).1
    exact shadowDeterminant_triple_eq_selectionVolume D hpq hrp.symm hrq.symm
  rw [Finset.sum_congr rfl hstep,
    Finset.sum_erase _ (selectionVolume_repeat_right D p q),
    Finset.sum_erase _ (selectionVolume_repeat_outer D p q),
    sum_selectionVolume_eq_pairVolume D p q]

/-! ## 4. The three moments -/

/-- **THE TRACE MOMENT** `A = ∑_c t_c·ℓ_c²`: the weighted second moment of the
leverages.  It equals `Gtz.expectedElementary D 1`. -/
noncomputable def mixedTraceMoment (D : WeightedDesign m 3) : ℝ :=
  ∑ c, D.weight c * leverageOf (D.atom c) ^ 2

/-- **THE AREA MOMENT** `B = ∑_{p<q} t_p·t_q·w_pq²`: the pair masses against
the squared areas, on the ordered double sum with the half factor. -/
noncomputable def mixedAreaMoment (D : WeightedDesign m 3) : ℝ :=
  (∑ p, ∑ q, pairVolume D p q * crossNormSq (D.atom p) (D.atom q)) / 2

/-- **THE VOLUME MOMENT** `C = ∑_{|T|=3} det P_T · det S_T`: the shadow masses
against the subset determinants — the weighted fourth powers of the triple
volumes. -/
noncomputable def mixedVolumeMoment (D : WeightedDesign m 3) : ℝ :=
  ∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard 3,
    shadowDeterminant D T * (subsetSum D T).det

/-- The trace moment is the landed first expected elementary coefficient. -/
theorem mixedTraceMoment_eq_expectedElementary_one (D : WeightedDesign m 3) :
    mixedTraceMoment D = expectedElementary D 1 := by
  rw [expectedElementary_one, mixedTraceMoment]

/-- The volume moment in the weight-product form of the brief:
`C = ∑_{|T|=3} (∏_{c∈T} t_c) · (det S_T)²`, and `det S_T = det Γ_T` is the
Gram determinant of the triple. -/
theorem mixedVolumeMoment_eq_sum_weightProd_mul_detSq (D : WeightedDesign m 3) :
    mixedVolumeMoment D
      = ∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard 3,
          (∏ atomIndex ∈ T, D.weight atomIndex) * (subsetSum D T).det ^ 2 := by
  rw [mixedVolumeMoment]
  refine Finset.sum_congr rfl fun T hT => ?_
  rw [shadowDeterminant_eq_weightProduct_mul_detSubsetSum D (Finset.mem_powersetCard.mp hT).2]
  ring

/-! ## 5. The two aggregate identities -/

/-- **THE TRACE AGGREGATE.**  The shadow average of the subset traces is the
trace moment.  This is the landed conditional bridge
`Gtz.expectedSubsetTrace_eq_expectedElementary_one_of_marginal`, with the
marginal hypothesis discharged by `Gtz.isProjectionOnePointMarginal_rankThree`. -/
theorem sum_shadowDeterminant_mul_trace (D : WeightedDesign m 3) :
    ∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard 3,
        shadowDeterminant D T * Matrix.trace (subsetSum D T)
      = mixedTraceMoment D := by
  have hmarg := expectedSubsetTrace_eq_expectedElementary_one_of_marginal D
    (isProjectionOnePointMarginal_rankThree D)
  rw [expectedElementary_one] at hmarg
  rw [mixedTraceMoment]
  exact hmarg

/-- The second invariant of a spanning triple's atom sum, as a half of the
ordered indicator sum of the squared areas inside the triple. -/
theorem secondInvariant_subsetSum_eq_half_pair_sum (D : WeightedDesign m 3)
    {T : Finset (Fin m)} (hcard : T.card = 3) :
    secondInvariantOfThree (subsetSum D T)
      = (∑ p, ∑ q, (if p ∈ T ∧ q ∈ T ∧ p ≠ q
          then crossNormSq (D.atom p) (D.atom q) else 0)) / 2 := by
  classical
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hcard
  have hsum : subsetSum D ({x, y, z} : Finset (Fin m))
      = atomMatrix (D.atom x) + (atomMatrix (D.atom y) + atomMatrix (D.atom z)) := by
    rw [subsetSum]
    exact sum_triple_eq hxy hxz hyz _
  have hcollapse : (∑ p, ∑ q, (if p ∈ ({x, y, z} : Finset (Fin m))
        ∧ q ∈ ({x, y, z} : Finset (Fin m)) ∧ p ≠ q
          then crossNormSq (D.atom p) (D.atom q) else 0))
      = ∑ p ∈ ({x, y, z} : Finset (Fin m)), ∑ q ∈ ({x, y, z} : Finset (Fin m)),
          (if p ≠ q then crossNormSq (D.atom p) (D.atom q) else 0) := by
    simp only [ite_and_zero]
    have hpull : ∀ p : Fin m,
        (∑ q, if p ∈ ({x, y, z} : Finset (Fin m))
            then (if q ∈ ({x, y, z} : Finset (Fin m))
              then (if p ≠ q then crossNormSq (D.atom p) (D.atom q) else 0) else 0) else 0)
          = (if p ∈ ({x, y, z} : Finset (Fin m))
              then (∑ q, if q ∈ ({x, y, z} : Finset (Fin m))
                then (if p ≠ q then crossNormSq (D.atom p) (D.atom q) else 0) else 0)
              else 0) := by
      intro p
      by_cases hp : p ∈ ({x, y, z} : Finset (Fin m))
      · simp only [if_pos hp]
      · simp only [if_neg hp, Finset.sum_const_zero]
    rw [Finset.sum_congr rfl fun p _ => hpull p, Finset.sum_ite_mem, Finset.univ_inter]
    exact Finset.sum_congr rfl fun p _ => by rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hnex : ¬ (x ≠ x) := fun h => h rfl
  have hney : ¬ (y ≠ y) := fun h => h rfl
  have hnez : ¬ (z ≠ z) := fun h => h rfl
  rw [hsum, secondInvariantOfThree_atomMatrix_triple, hcollapse,
    sum_triple_eq hxy hxz hyz, sum_triple_eq hxy hxz hyz, sum_triple_eq hxy hxz hyz,
    sum_triple_eq hxy hxz hyz, if_neg hnex, if_pos hxy, if_pos hxz, if_pos hxy.symm,
    if_neg hney, if_pos hyz, if_pos hxz.symm, if_pos hyz.symm, if_neg hnez,
    ← crossNormSq_eq_pairBracketSq, ← crossNormSq_eq_pairBracketSq,
    ← crossNormSq_eq_pairBracketSq, crossNormSq_comm (D.atom y) (D.atom x),
    crossNormSq_comm (D.atom z) (D.atom x), crossNormSq_comm (D.atom z) (D.atom y)]
  ring

/-- **THE INVARIANT AGGREGATE.**  The shadow average of the second invariants
is the area moment.  The exchange of summation turns each pair layer into the
two-point marginal. -/
theorem sum_shadowDeterminant_mul_secondInvariant (D : WeightedDesign m 3) :
    ∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard 3,
        shadowDeterminant D T * secondInvariantOfThree (subsetSum D T)
      = mixedAreaMoment D := by
  classical
  have hterm : ∀ T ∈ (Finset.univ : Finset (Fin m)).powersetCard 3,
      shadowDeterminant D T * secondInvariantOfThree (subsetSum D T)
        = (∑ p, ∑ q, (if p ∈ T ∧ q ∈ T ∧ p ≠ q
            then shadowDeterminant D T * crossNormSq (D.atom p) (D.atom q) else 0)) / 2 := by
    intro T hT
    rw [secondInvariant_subsetSum_eq_half_pair_sum D (Finset.mem_powersetCard.mp hT).2,
      ← mul_div_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [mul_ite, mul_zero]
  have hswap : ∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard 3,
      ∑ p, ∑ q, (if p ∈ T ∧ q ∈ T ∧ p ≠ q
        then shadowDeterminant D T * crossNormSq (D.atom p) (D.atom q) else 0)
      = ∑ p, ∑ q, ∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard 3,
          (if p ∈ T ∧ q ∈ T ∧ p ≠ q
            then shadowDeterminant D T * crossNormSq (D.atom p) (D.atom q) else 0) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_comm
  have hinner : ∀ p q : Fin m,
      (∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard 3,
          (if p ∈ T ∧ q ∈ T ∧ p ≠ q
            then shadowDeterminant D T * crossNormSq (D.atom p) (D.atom q) else 0))
        = pairVolume D p q * crossNormSq (D.atom p) (D.atom q) := by
    intro p q
    by_cases hpq : p = q
    · subst hpq
      rw [pairVolume_self, zero_mul]
      exact Finset.sum_eq_zero fun T _ => if_neg (fun h => h.2.2 rfl)
    · have hterm2 : ∀ T ∈ (Finset.univ : Finset (Fin m)).powersetCard 3,
          (if p ∈ T ∧ q ∈ T ∧ p ≠ q
            then shadowDeterminant D T * crossNormSq (D.atom p) (D.atom q) else 0)
            = (if p ∈ T ∧ q ∈ T then shadowDeterminant D T else 0)
              * crossNormSq (D.atom p) (D.atom q) := by
        intro T _
        by_cases h : p ∈ T ∧ q ∈ T
        · rw [if_pos ⟨h.1, h.2, hpq⟩, if_pos h]
        · rw [if_neg (fun hh => h ⟨hh.1, hh.2.1⟩), if_neg h, zero_mul]
      rw [Finset.sum_congr rfl hterm2, ← Finset.sum_mul,
        sum_shadowDeterminant_pair_eq_pairVolume D hpq]
  calc ∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard 3,
        shadowDeterminant D T * secondInvariantOfThree (subsetSum D T)
      = ∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard 3,
          (∑ p, ∑ q, (if p ∈ T ∧ q ∈ T ∧ p ≠ q
            then shadowDeterminant D T * crossNormSq (D.atom p) (D.atom q) else 0)) / 2 :=
        Finset.sum_congr rfl hterm
    _ = (∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard 3,
          ∑ p, ∑ q, (if p ∈ T ∧ q ∈ T ∧ p ≠ q
            then shadowDeterminant D T * crossNormSq (D.atom p) (D.atom q) else 0)) / 2 := by
        rw [← Finset.sum_div]
    _ = (∑ p, ∑ q, ∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard 3,
          (if p ∈ T ∧ q ∈ T ∧ p ≠ q
            then shadowDeterminant D T * crossNormSq (D.atom p) (D.atom q) else 0)) / 2 := by
        rw [hswap]
    _ = (∑ p, ∑ q, pairVolume D p q * crossNormSq (D.atom p) (D.atom q)) / 2 := by
        rw [Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => hinner p q]
    _ = mixedAreaMoment D := by rw [mixedAreaMoment]

/-! ## 6. The closed form -/

/-- **Step 1 and Step 2 of the derivation, per triple.**  The shifted
determinant of a spanning triple's atom sum is the cubic in the triple's
leverage sum, area sum, and squared bracket.  The spectrum transfer between
`S_T = G·Gᵀ` and the Gram `Γ_T = Gᵀ·G` costs nothing: the three invariants
agree entry-wise. -/
theorem det_scalar_sub_subsetSum_triple (D : WeightedDesign m 3) {a b c : Fin m}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (x : ℝ) :
    (Matrix.scalar (Fin 3) x - subsetSum D ({a, b, c} : Finset (Fin m))).det
      = x ^ 3 - tripleLeverageSum (D.atom a) (D.atom b) (D.atom c) * x ^ 2
        + triplePairAreaSum (D.atom a) (D.atom b) (D.atom c) * x
        - tripleBracket (D.atom a) (D.atom b) (D.atom c) ^ 2 := by
  have hsum : subsetSum D ({a, b, c} : Finset (Fin m))
      = atomMatrix (D.atom a) + (atomMatrix (D.atom b) + atomMatrix (D.atom c)) := by
    rw [subsetSum]
    exact sum_triple_eq hab hac hbc _
  have htrace : Matrix.trace (subsetSum D ({a, b, c} : Finset (Fin m)))
      = tripleLeverageSum (D.atom a) (D.atom b) (D.atom c) := by
    rw [hsum, Matrix.trace_add, Matrix.trace_add, trace_atomMatrix, trace_atomMatrix,
      trace_atomMatrix, tripleLeverageSum]
    ring
  have hsecond : secondInvariantOfThree (subsetSum D ({a, b, c} : Finset (Fin m)))
      = triplePairAreaSum (D.atom a) (D.atom b) (D.atom c) := by
    rw [hsum, secondInvariantOfThree_atomMatrix_triple, triplePairAreaSum,
      crossNormSq_eq_pairBracketSq, crossNormSq_eq_pairBracketSq,
      crossNormSq_eq_pairBracketSq]
  rw [det_scalar_sub_eq_characteristicCubic, htrace, hsecond,
    det_subsetSum_triple D hab hac hbc]

/-- **THE CLOSED FORM.**  At every `(m,3)` design and every point,

    `q(x) = x³ − A·x² + B·x − C`

with `A` the trace moment, `B` the area moment, and `C` the volume moment.
The three aggregates are the total mass, the one-point marginal against the
leverages, and the two-point marginal against the squared areas. -/
theorem mixedCharPoly_eval_closedForm (D : WeightedDesign m 3) (x : ℝ) :
    (mixedCharPoly D).eval x
      = x ^ 3 - mixedTraceMoment D * x ^ 2 + mixedAreaMoment D * x
        - mixedVolumeMoment D := by
  rw [mixedCharPoly_eval]
  have hterm : ∀ T ∈ (Finset.univ : Finset (Fin m)).powersetCard 3,
      shadowDeterminant D T * (Matrix.scalar (Fin 3) x - subsetSum D T).det
        = shadowDeterminant D T * x ^ 3
          - shadowDeterminant D T * Matrix.trace (subsetSum D T) * x ^ 2
          + shadowDeterminant D T * secondInvariantOfThree (subsetSum D T) * x
          - shadowDeterminant D T * (subsetSum D T).det := by
    intro T _
    rw [det_scalar_sub_eq_characteristicCubic]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul,
    sum_shadowDeterminant_eq_one, one_mul, sum_shadowDeterminant_mul_trace,
    sum_shadowDeterminant_mul_secondInvariant, mixedVolumeMoment]

/-- The closed form at size six, the campaign's residual size. -/
theorem mixedCharPoly_eval_closedForm_sixThree (D : WeightedDesign 6 3) (x : ℝ) :
    (mixedCharPoly D).eval x
      = x ^ 3 - mixedTraceMoment D * x ^ 2 + mixedAreaMoment D * x
        - mixedVolumeMoment D :=
  mixedCharPoly_eval_closedForm D x

/-- **The value at one**: `q(1) = 1 − A + B − C`. -/
theorem mixedCharPoly_eval_one_closedForm (D : WeightedDesign m 3) :
    (mixedCharPoly D).eval 1
      = 1 - mixedTraceMoment D + mixedAreaMoment D - mixedVolumeMoment D := by
  have h := mixedCharPoly_eval_closedForm D 1
  rw [h]
  norm_num

/-- **The value at zero** is minus the volume moment — the closed form of
`Gtz.mixedCharPoly_eval_zero` at rank three, in moment vocabulary. -/
theorem mixedCharPoly_eval_zero_eq_neg_mixedVolumeMoment (D : WeightedDesign m 3) :
    (mixedCharPoly D).eval 0 = -mixedVolumeMoment D := by
  have h := mixedCharPoly_eval_closedForm D 0
  rw [h]
  ring

/-! ## 7. The tie Prop: the scalar shadow of the Support Law -/

/-- **THE MOMENT RELATION AT A TIE — NOT PROVED.**  At every `(6,3)` tie the
three moments obey `A − B + C = 1`, which is `q(1) = 0` by the closed form.

This is the scalar shadow of the SUPPORT LAW: under that law every
positively-weighted triple of a tie has a singular gap, so every summand of
`q(1) = ∑_T det P_T · det(1 − S_T)` vanishes and `q(1) = 0` exactly.  The
landed `Gtz.mixedCharPoly_eval_one_eq_zero_of_totalTieSupported` proves this
under the totality hypothesis `Gtz.IsTotalTieSupported`; whether every
`(6,3)` tie is total is OPEN, so this Prop is a target, not a theorem. -/
def TieMixedRootOneSixThree : Prop :=
  ∀ D : WeightedDesign 6 3, IsTie D →
    mixedTraceMoment D - mixedAreaMoment D + mixedVolumeMoment D = 1

/-- The moment relation at a tie is exactly the root of the mixture at one. -/
theorem tieMixedRootOneSixThree_iff_eval_one :
    TieMixedRootOneSixThree
      ↔ ∀ D : WeightedDesign 6 3, IsTie D → (mixedCharPoly D).eval 1 = 0 := by
  constructor
  · intro h D htie
    have hval := mixedCharPoly_eval_one_closedForm D
    have hsum := h D htie
    rw [hval]
    linarith
  · intro h D htie
    have hval := mixedCharPoly_eval_one_closedForm D
    have hzero := h D htie
    rw [hval] at hzero
    linarith

/-! ## 8. The tetrahedron moments

`Gtz.mixedCharPoly_tetraDesign = (X − 1)(X − 4)²` and its expansion
`X³ − 9X² + 24X − 16` are FOUND LANDED in
`Gtz/Quantitative/ExpectedCharPolynomial.lean`.  The closed form here reads
the three moments off that expansion, with no fixture arithmetic. -/

/-- `A = 9` at the tetrahedron — the landed `Gtz.expectedElementary_one_tetraDesign`. -/
theorem mixedTraceMoment_tetraDesign : mixedTraceMoment tetraDesign = 9 := by
  rw [mixedTraceMoment_eq_expectedElementary_one]
  exact expectedElementary_one_tetraDesign

/-- `C = 16` at the tetrahedron, from the closed form at zero. -/
theorem mixedVolumeMoment_tetraDesign : mixedVolumeMoment tetraDesign = 16 := by
  have h := mixedCharPoly_eval_zero_eq_neg_mixedVolumeMoment tetraDesign
  rw [mixedCharPoly_tetraDesign_expanded] at h
  simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat] at h
  norm_num at h
  linarith

/-- `B = 24` at the tetrahedron, from the closed form at one and the two
sibling moments. -/
theorem mixedAreaMoment_tetraDesign : mixedAreaMoment tetraDesign = 24 := by
  have h := mixedCharPoly_eval_one_closedForm tetraDesign
  rw [mixedCharPoly_tetraDesign_expanded] at h
  simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat] at h
  rw [mixedTraceMoment_tetraDesign, mixedVolumeMoment_tetraDesign] at h
  norm_num at h
  linarith

/-! ## 9. The sign fixture: the doubled basis

Three coordinate directions, each doubled, at uniform weight `1/6` and scale
`√3`.  Every spanning triple has atom sum `3·I`, so the mixture is `(X − 3)³`
and `q(1) = −8 < 0`.  Against the landed `q(1) = 7/16 > 0` at
`Gtz.rootKillDesign` this shows: OFF the tie locus the sign of `q(1)` is
free.  The moment relation of `Gtz.TieMixedRootOneSixThree` is a statement
about ties only, and this fixture is not a tie. -/

/-- The six integer directions: each basis vector twice. -/
def dupBasisVector : Fin 6 → Fin 3 → ℤ :=
  ![![1, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 1, 0], ![0, 0, 1], ![0, 0, 1]]

/-- The integer Parseval identity `∑_c v_c v_cᵀ = 2·I₃`. -/
theorem dupBasisVector_parseval (rowCoord colCoord : Fin 3) :
    ∑ atomIndex : Fin 6, dupBasisVector atomIndex rowCoord * dupBasisVector atomIndex colCoord
      = if rowCoord = colCoord then 2 else 0 := by
  revert rowCoord colCoord
  decide

/-- Every direction has squared length one. -/
theorem dupBasisVector_lengthSq (atomIndex : Fin 6) :
    ∑ coord : Fin 3, dupBasisVector atomIndex coord * dupBasisVector atomIndex coord = 1 := by
  revert atomIndex
  decide

/-- The common scale `√3`: it turns the integer frame into a Parseval frame at
uniform weight `1/6`, because `(1/6)·3·2 = 1`. -/
noncomputable def dupBasisScale : ℝ := Real.sqrt 3

theorem dupBasisScale_mul_self : dupBasisScale * dupBasisScale = 3 :=
  Real.mul_self_sqrt (by norm_num)

/-- The six real atoms `√3·e_i`, each direction twice. -/
noncomputable def dupBasisAtom (atomIndex : Fin 6) : Fin 3 → ℝ :=
  fun coord => dupBasisScale * (dupBasisVector atomIndex coord : ℝ)

/-- **The doubled-basis `(6,3)` design**: uniform weight `1/6`, exact Parseval. -/
noncomputable def dupBasisDesign : WeightedDesign 6 3 where
  atom := dupBasisAtom
  weight := fun _ => 1 / 6
  weight_pos := fun _ => by norm_num
  weight_sum_one := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  isParseval := by
    ext rowCoord colCoord
    have hterm : ∀ atomIndex : Fin 6,
        (((1 : ℝ) / 6) • atomMatrix (dupBasisAtom atomIndex)) rowCoord colCoord
          = (1 / 2 : ℝ)
            * ((dupBasisVector atomIndex rowCoord
                * dupBasisVector atomIndex colCoord : ℤ) : ℝ) := by
      intro atomIndex
      simp only [Matrix.smul_apply, smul_eq_mul, atomMatrix, Matrix.vecMulVec_apply,
        dupBasisAtom]
      push_cast
      linear_combination ((dupBasisVector atomIndex rowCoord : ℝ)
        * (dupBasisVector atomIndex colCoord : ℝ) / 6) * dupBasisScale_mul_self
    rw [Matrix.sum_apply, Finset.sum_congr rfl (fun atomIndex _ => hterm atomIndex),
      ← Finset.mul_sum, ← Int.cast_sum, dupBasisVector_parseval, Matrix.one_apply]
    by_cases hdiagonal : rowCoord = colCoord
    · rw [if_pos hdiagonal, if_pos hdiagonal]
      norm_num
    · rw [if_neg hdiagonal, if_neg hdiagonal]
      norm_num

@[simp] theorem dupBasisDesign_atom (atomIndex : Fin 6) :
    dupBasisDesign.atom atomIndex = dupBasisAtom atomIndex := rfl

@[simp] theorem dupBasisDesign_weight (atomIndex : Fin 6) :
    dupBasisDesign.weight atomIndex = 1 / 6 := rfl

/-- Every leverage is exactly three. -/
theorem leverageOf_dupBasisAtom (atomIndex : Fin 6) :
    leverageOf (dupBasisAtom atomIndex) = 3 := by
  have hinteger : ∑ coord : Fin 3,
      (dupBasisVector atomIndex coord : ℝ) * (dupBasisVector atomIndex coord : ℝ) = 1 := by
    have hcast := congrArg (fun value : ℤ => (value : ℝ)) (dupBasisVector_lengthSq atomIndex)
    push_cast at hcast
    exact hcast
  have hterm : ∀ coord : Fin 3, dupBasisAtom atomIndex coord ^ 2
      = (3 : ℝ) * ((dupBasisVector atomIndex coord : ℝ)
          * (dupBasisVector atomIndex coord : ℝ)) := by
    intro coord
    simp only [dupBasisAtom]
    linear_combination ((dupBasisVector atomIndex coord : ℝ)
      * (dupBasisVector atomIndex coord : ℝ)) * dupBasisScale_mul_self
  rw [leverageOf, Finset.sum_congr rfl (fun coord _ => hterm coord), ← Finset.mul_sum,
    hinteger]
  norm_num

/-- The direction of each atom. -/
def dupBasisDirection : Fin 6 → Fin 3 := ![0, 0, 1, 1, 2, 2]

/-- The three integer basis directions. -/
def dupBasisDirVector : Fin 3 → Fin 3 → ℤ :=
  ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]

/-- The atom vectors factor through the direction map. -/
theorem dupBasisVector_eq_dirVector (atomIndex : Fin 6) (coord : Fin 3) :
    dupBasisVector atomIndex coord
      = dupBasisDirVector (dupBasisDirection atomIndex) coord := by
  revert atomIndex coord
  decide

/-- The real atom of one direction. -/
noncomputable def dupBasisDirAtom (dirIndex : Fin 3) : Fin 3 → ℝ :=
  fun coord => dupBasisScale * (dupBasisDirVector dirIndex coord : ℝ)

/-- The real atoms factor through the direction map. -/
theorem dupBasisAtom_eq_dirAtom (atomIndex : Fin 6) :
    dupBasisAtom atomIndex = dupBasisDirAtom (dupBasisDirection atomIndex) := by
  funext coord
  show dupBasisScale * (dupBasisVector atomIndex coord : ℝ)
      = dupBasisScale * (dupBasisDirVector (dupBasisDirection atomIndex) coord : ℝ)
  rw [dupBasisVector_eq_dirVector]

/-- Two atoms of one direction are equal. -/
theorem dupBasisAtom_eq_of_direction_eq {firstAtom secondAtom : Fin 6}
    (hdir : dupBasisDirection firstAtom = dupBasisDirection secondAtom) :
    dupBasisAtom firstAtom = dupBasisAtom secondAtom := by
  rw [dupBasisAtom_eq_dirAtom, dupBasisAtom_eq_dirAtom, hdir]

/-- The integer resolution of the three directions. -/
theorem dupBasisDirVector_resolution (rowCoord colCoord : Fin 3) :
    ∑ dirIndex : Fin 3,
        dupBasisDirVector dirIndex rowCoord * dupBasisDirVector dirIndex colCoord
      = if rowCoord = colCoord then 1 else 0 := by
  revert rowCoord colCoord
  decide

/-- The three direction atoms resolve `3·I`. -/
theorem sum_dupBasisDirAtomMatrix :
    ∑ dirIndex : Fin 3, atomMatrix (dupBasisDirAtom dirIndex)
      = (3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext rowCoord colCoord
  have hterm : ∀ dirIndex : Fin 3,
      atomMatrix (dupBasisDirAtom dirIndex) rowCoord colCoord
        = (3 : ℝ) * ((dupBasisDirVector dirIndex rowCoord
            * dupBasisDirVector dirIndex colCoord : ℤ) : ℝ) := by
    intro dirIndex
    simp only [atomMatrix, Matrix.vecMulVec_apply, dupBasisDirAtom]
    push_cast
    linear_combination ((dupBasisDirVector dirIndex rowCoord : ℝ)
      * (dupBasisDirVector dirIndex colCoord : ℝ)) * dupBasisScale_mul_self
  rw [Matrix.sum_apply, Finset.sum_congr rfl (fun dirIndex _ => hterm dirIndex),
    ← Finset.mul_sum, ← Int.cast_sum, dupBasisDirVector_resolution, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  by_cases hdiagonal : rowCoord = colCoord
  · rw [if_pos hdiagonal, if_pos hdiagonal]
    norm_num
  · rw [if_neg hdiagonal, if_neg hdiagonal]
    norm_num

/-- **A triple of distinct directions has atom sum `3·I`.**  The atom sum
reindexes along the direction map, whose image is all of `Fin 3`. -/
theorem subsetSum_dupBasisDesign_of_distinctDirections {selected : Finset (Fin 6)}
    (hcard : selected.card = 3)
    (hdistinct : ∀ firstAtom ∈ selected, ∀ secondAtom ∈ selected,
      dupBasisDirection firstAtom = dupBasisDirection secondAtom → firstAtom = secondAtom) :
    subsetSum dupBasisDesign selected = (3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  have hreindex : subsetSum dupBasisDesign selected
      = ∑ dirIndex ∈ selected.image dupBasisDirection,
          atomMatrix (dupBasisDirAtom dirIndex) := by
    rw [Finset.sum_image hdistinct, subsetSum]
    refine Finset.sum_congr rfl fun atomIndex _ => ?_
    rw [dupBasisDesign_atom, dupBasisAtom_eq_dirAtom]
  have himage : selected.image dupBasisDirection = (Finset.univ : Finset (Fin 3)) := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_image_of_injOn hdistinct, hcard, Fintype.card_fin]
  rw [hreindex, himage, sum_dupBasisDirAtomMatrix]

/-- The characteristic polynomial of `3·I` is `(X − 3)³`. -/
theorem charpoly_three_smul_one :
    ((3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).charpoly = (Polynomial.X - 3) ^ 3 := by
  rw [charpoly_fin_three_expand]
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.reduceEq, if_true,
    if_false, mul_one, mul_zero]
  norm_num
  simp only [map_ofNat]
  ring

/-- **The mixture of the doubled basis is `(X − 3)³` exactly.**  A triple with
a repeated direction repeats an atom and carries shadow mass zero; a triple of
three distinct directions has atom sum `3·I`.  No enumeration:
`Gtz.mixedCharPoly_eq_of_classes` aggregates. -/
theorem mixedCharPoly_dupBasisDesign :
    mixedCharPoly dupBasisDesign = (Polynomial.X - 3) ^ 3 := by
  refine mixedCharPoly_eq_of_classes dupBasisDesign _ fun selected hcard => ?_
  by_cases hdistinct : ∀ firstAtom ∈ selected, ∀ secondAtom ∈ selected,
      dupBasisDirection firstAtom = dupBasisDirection secondAtom → firstAtom = secondAtom
  · refine Or.inr ?_
    rw [subsetSum_dupBasisDesign_of_distinctDirections hcard hdistinct,
      charpoly_three_smul_one]
  · push Not at hdistinct
    obtain ⟨firstAtom, hfirstMem, secondAtom, hsecondMem, hsameDirection, hne⟩ := hdistinct
    refine Or.inl (shadowDeterminant_eq_zero_of_atom_eq dupBasisDesign hcard hfirstMem
      hsecondMem hne ?_)
    rw [dupBasisDesign_atom, dupBasisDesign_atom]
    exact dupBasisAtom_eq_of_direction_eq hsameDirection

/-- `q(1) = −8` at the doubled basis. -/
theorem mixedCharPoly_dupBasisDesign_eval_one :
    (mixedCharPoly dupBasisDesign).eval 1 = -8 := by
  rw [mixedCharPoly_dupBasisDesign]
  simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_ofNat]
  norm_num

/-- **OFF THE TIE LOCUS `q(1)` HAS NO UNIVERSAL SIGN.**  The doubled basis has
`q(1) = −8 < 0` while the landed `Gtz.rootKillDesign` has `q(1) = 7/16 > 0`. -/
theorem mixedCharPoly_eval_one_no_universal_sign :
    (mixedCharPoly dupBasisDesign).eval 1 < 0
      ∧ 0 < (mixedCharPoly rootKillDesign).eval 1 := by
  constructor
  · rw [mixedCharPoly_dupBasisDesign_eval_one]
    norm_num
  · rw [mixedCharPoly_rootKillDesign_eval_one]
    norm_num

/-- **The doubled basis is NOT a tie**: the triple `{0, 2, 4}` has gap `2·I`,
a strict dominator, and `Gtz.IsTie` forbids strict dominators. -/
theorem not_isTie_dupBasisDesign : ¬ IsTie dupBasisDesign := by
  intro htie
  have hdistinct : ∀ firstAtom ∈ ({0, 2, 4} : Finset (Fin 6)),
      ∀ secondAtom ∈ ({0, 2, 4} : Finset (Fin 6)),
      dupBasisDirection firstAtom = dupBasisDirection secondAtom
        → firstAtom = secondAtom := by decide
  have hsum := subsetSum_dupBasisDesign_of_distinctDirections (by decide) hdistinct
  have hgap : (3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - 1
      = (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [show (3 : ℝ) = 2 + 1 by norm_num, add_smul, one_smul, add_sub_cancel_right]
  have hposDef : (subsetSum dupBasisDesign ({0, 2, 4} : Finset (Fin 6)) - 1).PosDef := by
    rw [hsum, hgap]
    exact Matrix.PosDef.smul Matrix.PosDef.one (by norm_num)
  exact htie.2 ({0, 2, 4} : Finset (Fin 6)) (by decide) hposDef

/-- `A = 9` at the doubled basis: six shares of `(1/6)·9`. -/
theorem mixedTraceMoment_dupBasisDesign : mixedTraceMoment dupBasisDesign = 9 := by
  rw [mixedTraceMoment]
  have hterm : ∀ atomIndex : Fin 6,
      dupBasisDesign.weight atomIndex * leverageOf (dupBasisDesign.atom atomIndex) ^ 2
        = 3 / 2 := by
    intro atomIndex
    rw [dupBasisDesign_atom, dupBasisDesign_weight, leverageOf_dupBasisAtom]
    norm_num
  rw [Finset.sum_congr rfl fun atomIndex _ => hterm atomIndex, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin]
  norm_num

/-- `C = 27` at the doubled basis, from the closed form at zero. -/
theorem mixedVolumeMoment_dupBasisDesign : mixedVolumeMoment dupBasisDesign = 27 := by
  have h := mixedCharPoly_eval_zero_eq_neg_mixedVolumeMoment dupBasisDesign
  rw [mixedCharPoly_dupBasisDesign] at h
  simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_ofNat] at h
  norm_num at h
  linarith

/-- `B = 27` at the doubled basis, from the closed form at one:
`−8 = 1 − 9 + B − 27`. -/
theorem mixedAreaMoment_dupBasisDesign : mixedAreaMoment dupBasisDesign = 27 := by
  have h := mixedCharPoly_eval_one_closedForm dupBasisDesign
  rw [mixedCharPoly_dupBasisDesign_eval_one, mixedTraceMoment_dupBasisDesign,
    mixedVolumeMoment_dupBasisDesign] at h
  linarith

end Gtz
