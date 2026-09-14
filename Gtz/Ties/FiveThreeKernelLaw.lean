import Gtz.Reduction.SplitTransfer
import Gtz.Quantitative.HingeStressNarrowing
import Gtz.Ties.TotalTieCorankOne
import Gtz.Quantitative.ChartHadamard

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

/-!
# The kernel law of a `(5,3)` tie, through the unequal split

At a `(5,3)` tie, every atom `j` lies in a tight triple with a special gap `S_C - I`. The
gap is positive semidefinite, its kernel is one-dimensional, and the kernel is not
orthogonal to `a_j`. The tree has the equal split `Gtz.splitDesign` (two copies of one
vector). The tree also has the leverage theorem `Gtz.sq_eq_one_of_parallel_of_isTie_sixThree`
(a parallel pair of a `(6,3)` tie has unit ratio). This module joins the two through a
split with two copies of DIFFERENT length.

## The unequal split

Atom `j` becomes two parallel copies `long • a_j` and `short • a_j`, each with half the
weight. When `long ^ 2 + short ^ 2 = 2` the frame does not move. So the result is a design
(`Gtz.unequalSplitDesign`). Take the atom of the split at any slot. It is the atom of the
parent at the merged slot plus a boost of `a_j` (`Gtz.atomMatrix_unequalSplit_eq`). The
boost is `long ^ 2 - 1` at the long copy, `short ^ 2 - 1` at the short copy, zero elsewhere.

## The boost law

Take `long ^ 2 = 1 + δ` and `short ^ 2 = 1 - δ` with `0 < δ < 1`. The split of a `(5,3)`
tie is a `(6,3)` design with a parallel pair. The ratio square of the pair is
`(1 - δ) / (1 + δ)`, not one. So the split is not a tie. It has a weak dominator (the
parent's, lifted). So it has a strict dominator. A strict dominator cannot hold the two
copies, because a parallel pair never dominates. It cannot hold the short copy alone,
because that gap is below the parent gap. It cannot avoid the copies, because the parent
gap is not strict. So it holds the long copy alone. Some parent triple `B` through `j` has
`S_B - I + δ a_j a_jᵀ` positive definite (`Gtz.exists_boost_of_isTie_fiveThree`), for EVERY
`δ` in `(0, 1)`.

## The kernel law

For a small `δ`, a triple through `j` that does not dominate keeps a negative direction
after the boost. So the triple `B` of the boost law dominates. Its gap is positive
semidefinite. The boost by `a_j a_jᵀ` at any positive scale is positive definite
(`Gtz.fiveThree_isTie_kernel_law`). That is the law in matrix form. Its kernel form has
two parts. Every nonzero kernel vector of `S_B - I` has a nonzero reading against `a_j`
(`Gtz.fiveThree_isTie_kernel_not_orthogonal`). Any two kernel vectors are proportional
(`Gtz.fiveThree_isTie_kernel_proportional`). The kernel is nonzero because the tie has no
strict dominator (`Gtz.fiveThree_isTie_exists_kernel_vector`).
-/

namespace Gtz

open Matrix

variable {m k : ℕ}

/-! ## 1. The unequal split -/

/-- The atoms of the unequal split: the copy at the old slot is `long • a_j`, the fresh
last copy is `short • a_j`, every other atom is kept. -/
noncomputable def unequalSplitAtoms (atoms : Fin m → (Fin k → ℝ)) (splitLabel : Fin m)
    (long short : ℝ) : Fin (m + 1) → (Fin k → ℝ) :=
  Fin.snoc (Function.update atoms splitLabel (long • atoms splitLabel))
    (short • atoms splitLabel)

@[simp] theorem unequalSplitAtoms_last (atoms : Fin m → (Fin k → ℝ)) (splitLabel : Fin m)
    (long short : ℝ) :
    unequalSplitAtoms atoms splitLabel long short (Fin.last m) = short • atoms splitLabel :=
  Fin.snoc_last _ _

theorem unequalSplitAtoms_castSucc_self (atoms : Fin m → (Fin k → ℝ)) (splitLabel : Fin m)
    (long short : ℝ) :
    unequalSplitAtoms atoms splitLabel long short splitLabel.castSucc
      = long • atoms splitLabel := by
  rw [unequalSplitAtoms, Fin.snoc_castSucc, Function.update_self]

theorem unequalSplitAtoms_castSucc_of_ne (atoms : Fin m → (Fin k → ℝ))
    {splitLabel index : Fin m} (long short : ℝ) (hne : index ≠ splitLabel) :
    unequalSplitAtoms atoms splitLabel long short index.castSucc = atoms index := by
  rw [unequalSplitAtoms, Fin.snoc_castSucc, Function.update_of_ne hne]

/-- **The frame is kept.** Take `long ^ 2 + short ^ 2 = 2` and half the weight on each
copy. Then the weighted atom sum of the split is the weighted atom sum of the parent. -/
theorem sum_unequalSplitFrame (atoms : Fin m → (Fin k → ℝ)) (weight : Fin m → ℝ)
    (splitLabel : Fin m) (long short : ℝ) (hframe : long ^ 2 + short ^ 2 = 2) :
    ∑ c, splitWeights weight splitLabel (weight splitLabel / 2) c
        • atomMatrix (unequalSplitAtoms atoms splitLabel long short c)
      = ∑ c, weight c • atomMatrix (atoms c) := by
  rw [Fin.sum_univ_castSucc]
  simp only [splitWeights, unequalSplitAtoms, Fin.snoc_castSucc, Fin.snoc_last]
  rw [sum_eq_add_diff_of_agree_off
    (fun index => weight index • atomMatrix (atoms index))
    (fun index => Function.update weight splitLabel (weight splitLabel / 2) index
      • atomMatrix (Function.update atoms splitLabel (long • atoms splitLabel) index))
    splitLabel
    (fun index hindex => by
      rw [Function.update_of_ne hindex, Function.update_of_ne hindex]),
    Function.update_self, Function.update_self, atomMatrix_smul, atomMatrix_smul, smul_smul,
    smul_smul, ← sub_smul, add_assoc, ← add_smul]
  have hcancel : weight splitLabel / 2 * long ^ 2 - weight splitLabel
      + (weight splitLabel - weight splitLabel / 2) * short ^ 2 = 0 := by
    linear_combination (weight splitLabel / 2) * hframe
  rw [hcancel, zero_smul, add_zero]

/-- **The unequal split is a design.** -/
noncomputable def unequalSplitDesign (D : WeightedDesign m k) (splitLabel : Fin m)
    (long short : ℝ) (hframe : long ^ 2 + short ^ 2 = 2) : WeightedDesign (m + 1) k where
  atom := unequalSplitAtoms D.atom splitLabel long short
  weight := splitWeights D.weight splitLabel (D.weight splitLabel / 2)
  weight_pos := by
    intro c
    have hhalf : 0 < D.weight splitLabel / 2 := by linarith [D.weight_pos splitLabel]
    refine Fin.lastCases ?_ ?_ c
    · rw [splitWeights_last]
      linarith
    · intro index
      rcases eq_or_ne index splitLabel with hisSplit | hisOther
      · rw [hisSplit, splitWeights_castSucc_self]
        exact hhalf
      · rw [splitWeights_castSucc_of_ne _ _ hisOther]
        exact D.weight_pos index
  weight_sum_one := by rw [sum_splitWeights, D.weight_sum_one]
  isParseval := by
    rw [sum_unequalSplitFrame D.atom D.weight splitLabel long short hframe, D.isParseval]

@[simp] theorem unequalSplitDesign_atom_last (D : WeightedDesign m k) (splitLabel : Fin m)
    (long short : ℝ) (hframe : long ^ 2 + short ^ 2 = 2) :
    (unequalSplitDesign D splitLabel long short hframe).atom (Fin.last m)
      = short • D.atom splitLabel :=
  unequalSplitAtoms_last _ _ _ _

theorem unequalSplitDesign_atom_castSucc_self (D : WeightedDesign m k) (splitLabel : Fin m)
    (long short : ℝ) (hframe : long ^ 2 + short ^ 2 = 2) :
    (unequalSplitDesign D splitLabel long short hframe).atom splitLabel.castSucc
      = long • D.atom splitLabel :=
  unequalSplitAtoms_castSucc_self _ _ _ _

theorem unequalSplitDesign_atom_castSucc_of_ne (D : WeightedDesign m k)
    {splitLabel index : Fin m} (long short : ℝ) (hframe : long ^ 2 + short ^ 2 = 2)
    (hne : index ≠ splitLabel) :
    (unequalSplitDesign D splitLabel long short hframe).atom index.castSucc = D.atom index :=
  unequalSplitAtoms_castSucc_of_ne _ _ _ hne

/-! ## 2. The atom of the split is the merged atom plus a boost -/

/-- The boost of the split atom at each slot: `long ^ 2 - 1` at the long copy,
`short ^ 2 - 1` at the short copy, zero elsewhere. -/
noncomputable def copyBoost (splitLabel : Fin m) (long short : ℝ) : Fin (m + 1) → ℝ :=
  fun c => if c = splitLabel.castSucc then long ^ 2 - 1
    else if c = Fin.last m then short ^ 2 - 1 else 0

theorem copyBoost_castSucc_self (splitLabel : Fin m) (long short : ℝ) :
    copyBoost splitLabel long short splitLabel.castSucc = long ^ 2 - 1 := by
  simp [copyBoost]

theorem copyBoost_last (splitLabel : Fin m) (long short : ℝ) :
    copyBoost splitLabel long short (Fin.last m) = short ^ 2 - 1 := by
  simp [copyBoost, (Fin.castSucc_lt_last splitLabel).ne']

theorem copyBoost_castSucc_of_ne (splitLabel : Fin m) (long short : ℝ) {index : Fin m}
    (hne : index ≠ splitLabel) :
    copyBoost splitLabel long short index.castSucc = 0 := by
  simp [copyBoost, hne, Fin.castSucc_ne_last]

/-- **THE ATOM OF THE SPLIT.** At every slot, the atom matrix of the split is a sum of two
terms. The first is the atom matrix of the parent at the merged slot. The second is the
boost times the atom of the split label. -/
theorem atomMatrix_unequalSplit_eq (D : WeightedDesign m k) (splitLabel : Fin m)
    (long short : ℝ) (hframe : long ^ 2 + short ^ 2 = 2) (c : Fin (m + 1)) :
    atomMatrix ((unequalSplitDesign D splitLabel long short hframe).atom c)
      = atomMatrix (D.atom (replicationMerge splitLabel c))
        + copyBoost splitLabel long short c • atomMatrix (D.atom splitLabel) := by
  refine Fin.lastCases ?_ ?_ c
  · rw [unequalSplitDesign_atom_last, replicationMerge_last, copyBoost_last, atomMatrix_smul,
      sub_smul, one_smul, add_sub_cancel]
  · intro index
    rcases eq_or_ne index splitLabel with hisSplit | hisOther
    · rw [hisSplit, unequalSplitDesign_atom_castSucc_self, replicationMerge_castSucc,
        copyBoost_castSucc_self, atomMatrix_smul, sub_smul, one_smul, add_sub_cancel]
    · rw [unequalSplitDesign_atom_castSucc_of_ne _ _ _ _ hisOther, replicationMerge_castSucc,
        copyBoost_castSucc_of_ne _ _ _ hisOther, zero_smul, add_zero]

/-- The atom sum of the split over any selection. It is the sum of the parent atoms at the
merged slots, plus the total boost times the atom of the split label. -/
theorem subsetSum_unequalSplit (D : WeightedDesign m k) (splitLabel : Fin m) (long short : ℝ)
    (hframe : long ^ 2 + short ^ 2 = 2) (C : Finset (Fin (m + 1))) :
    subsetSum (unequalSplitDesign D splitLabel long short hframe) C
      = (∑ c ∈ C, atomMatrix (D.atom (replicationMerge splitLabel c)))
        + (∑ c ∈ C, copyBoost splitLabel long short c) • atomMatrix (D.atom splitLabel) := by
  rw [subsetSum, Finset.sum_congr rfl
    (fun c _ => atomMatrix_unequalSplit_eq D splitLabel long short hframe c),
    Finset.sum_add_distrib, Finset.sum_smul]

/-- The total boost of a selection reads which copies it holds. -/
theorem sum_copyBoost (splitLabel : Fin m) (long short : ℝ) (C : Finset (Fin (m + 1))) :
    ∑ c ∈ C, copyBoost splitLabel long short c
      = (if splitLabel.castSucc ∈ C then long ^ 2 - 1 else 0)
        + (if Fin.last m ∈ C then short ^ 2 - 1 else 0) := by
  have hpointwise : ∀ c, copyBoost splitLabel long short c
      = (if c = splitLabel.castSucc then long ^ 2 - 1 else 0)
        + (if c = Fin.last m then short ^ 2 - 1 else 0) := by
    intro c
    by_cases hcast : c = splitLabel.castSucc
    · subst hcast
      simp [copyBoost, (Fin.castSucc_lt_last splitLabel).ne]
    · simp [copyBoost, hcast]
  rw [Finset.sum_congr rfl fun c _ => hpointwise c, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.sum_ite_eq']

/-- The atom sum of a selection that does not hold the two copies together. It is the
parent atom sum of the merged selection, plus the total boost times the atom of the split
label. -/
theorem subsetSum_unequalSplit_of_not_both (D : WeightedDesign m k) (splitLabel : Fin m)
    (long short : ℝ) (hframe : long ^ 2 + short ^ 2 = 2) {C : Finset (Fin (m + 1))}
    (hnotBoth : Fin.last m ∈ C → splitLabel.castSucc ∉ C) :
    subsetSum (unequalSplitDesign D splitLabel long short hframe) C
      = subsetSum D (C.image (replicationMerge splitLabel))
        + ((if splitLabel.castSucc ∈ C then long ^ 2 - 1 else 0)
          + (if Fin.last m ∈ C then short ^ 2 - 1 else 0))
            • atomMatrix (D.atom splitLabel) := by
  rw [subsetSum_unequalSplit, sum_copyBoost, subsetSum, Finset.sum_image
    (fun left hleft right hright hmerge =>
      injOn_replicationMerge_of_not_both splitLabel hnotBoth hleft hright hmerge)]

/-! ## 3. Weak domination lifts, and a strict dominator of the split is a boost -/

/-- **A dominating selection of the parent lifts to the split** along the plain embedding.
The long copy must be at least as long as the parent atom. -/
theorem dominates_unequalSplit_image_castSucc (D : WeightedDesign m k) (splitLabel : Fin m)
    (long short : ℝ) (hframe : long ^ 2 + short ^ 2 = 2) (hlong : 1 ≤ long ^ 2)
    {C : Finset (Fin m)} (hdom : Dominates D C) :
    Dominates (unequalSplitDesign D splitLabel long short hframe) (C.image Fin.castSucc) := by
  have hnotBoth : Fin.last m ∈ C.image Fin.castSucc → splitLabel.castSucc ∉ C.image Fin.castSucc := by
    intro hlast
    exfalso
    obtain ⟨index, -, hindex⟩ := Finset.mem_image.mp hlast
    exact (Fin.castSucc_lt_last index).ne hindex
  have hlastNot : Fin.last m ∉ C.image Fin.castSucc := fun hlast => hnotBoth hlast
    (by exfalso; exact absurd hlast (by
      intro hlast'
      obtain ⟨index, -, hindex⟩ := Finset.mem_image.mp hlast'
      exact (Fin.castSucc_lt_last index).ne hindex))
  have hmerge : (C.image Fin.castSucc).image (replicationMerge splitLabel) = C := by
    rw [Finset.image_image]
    convert Finset.image_id (s := C) using 2
    funext index
    simp
  rw [Dominates, subsetSum_unequalSplit_of_not_both D splitLabel long short hframe hnotBoth,
    hmerge]
  simp only [hlastNot, ↓reduceIte, add_zero]
  have hboost : 0 ≤ (if splitLabel.castSucc ∈ C.image Fin.castSucc then long ^ 2 - 1 else 0) := by
    split_ifs <;> linarith
  rw [add_sub_right_comm]
  exact hdom.add ((posSemidef_atomMatrix _).smul hboost)

/-- **A STRICT DOMINATOR OF THE SPLIT IS A BOOSTED PARENT TRIPLE THROUGH THE SPLIT LABEL.**
The parent is a tie. Then a strictly dominating selection of the split holds the long copy
and not the short one. Its merged selection is a parent selection through the split label.
The gap of that selection, boosted by `(long ^ 2 - 1) a_j a_jᵀ`, is positive definite. -/
theorem exists_boost_of_posDef_unequalSplit (D : WeightedDesign m k) (htie : IsTie D)
    (splitLabel : Fin m) (long short : ℝ) (hframe : long ^ 2 + short ^ 2 = 2)
    (hlongNe : long ≠ 0) (hshort : short ^ 2 < 1) {C : Finset (Fin (m + 1))}
    (hcard : C.card = k)
    (hpd : (subsetSum (unequalSplitDesign D splitLabel long short hframe) C - 1).PosDef) :
    ∃ B : Finset (Fin m), B.card = k ∧ splitLabel ∈ B
      ∧ (subsetSum D B - 1 + (long ^ 2 - 1) • atomMatrix (D.atom splitLabel)).PosDef := by
  classical
  by_cases hboth : Fin.last m ∈ C ∧ splitLabel.castSucc ∈ C
  · exfalso
    refine not_dominates_of_parallel (unequalSplitDesign D splitLabel long short hframe) C
      hcard hboth.2 hboth.1 (Fin.castSucc_lt_last splitLabel).ne (ratio := short / long) ?_
      hpd.posSemidef
    rw [unequalSplitDesign_atom_last, unequalSplitDesign_atom_castSucc_self, smul_smul,
      div_mul_cancel₀ short hlongNe]
  · have hnotBoth : Fin.last m ∈ C → splitLabel.castSucc ∉ C :=
      fun hlast hcast => hboth ⟨hlast, hcast⟩
    have hcardB : (C.image (replicationMerge splitLabel)).card = k := by
      rw [Finset.card_image_of_injOn (injOn_replicationMerge_of_not_both splitLabel hnotBoth),
        hcard]
    rw [subsetSum_unequalSplit_of_not_both D splitLabel long short hframe hnotBoth] at hpd
    by_cases hcast : splitLabel.castSucc ∈ C
    · have hlast : Fin.last m ∉ C := fun hlast => hnotBoth hlast hcast
      simp only [hcast, hlast, ↓reduceIte, add_zero] at hpd
      refine ⟨C.image (replicationMerge splitLabel), hcardB, ?_, ?_⟩
      · exact Finset.mem_image.mpr ⟨splitLabel.castSucc, hcast, replicationMerge_castSucc _ _⟩
      · rwa [add_sub_right_comm] at hpd
    · exfalso
      simp only [hcast, ↓reduceIte, zero_add] at hpd
      refine htie.2 (C.image (replicationMerge splitLabel)) hcardB ?_
      by_cases hlast : Fin.last m ∈ C
      · simp only [hlast, ↓reduceIte] at hpd
        have hsplit : subsetSum D (C.image (replicationMerge splitLabel)) - 1
            = (subsetSum D (C.image (replicationMerge splitLabel))
                + (short ^ 2 - 1) • atomMatrix (D.atom splitLabel) - 1)
              + (1 - short ^ 2) • atomMatrix (D.atom splitLabel) := by
          rw [add_sub_right_comm, add_assoc, ← add_smul]
          norm_num
        rw [hsplit]
        exact hpd.add_posSemidef ((posSemidef_atomMatrix _).smul (by linarith))
      · simp only [hlast, ↓reduceIte, zero_smul, add_zero] at hpd
        exact hpd

/-! ## 4. The boost law at a `(5,3)` tie -/

/-- **THE BOOST LAW.** Take a `(5,3)` tie and a `δ` in `(0, 1)`. Then every atom `j` lies in
a triple `B` whose gap boosted by `δ a_j a_jᵀ` is positive definite. The unequal split with
`long ^ 2 = 1 + δ` and `short ^ 2 = 1 - δ` is a `(6,3)` design with a parallel pair. The
ratio square of the pair is `(1 - δ) / (1 + δ)`. So the split is not a tie, and its strict
dominator is that boost. -/
theorem exists_boost_of_isTie_fiveThree (D : WeightedDesign 5 3) (htie : IsTie D) (j : Fin 5)
    (δ : ℝ) (hδpos : 0 < δ) (hδlt : δ < 1) :
    ∃ B : Finset (Fin 5), B.card = 3 ∧ j ∈ B
      ∧ (subsetSum D B - 1 + δ • atomMatrix (D.atom j)).PosDef := by
  classical
  have hlongSq : Real.sqrt (1 + δ) ^ 2 = 1 + δ := Real.sq_sqrt (by linarith)
  have hshortSq : Real.sqrt (1 - δ) ^ 2 = 1 - δ := Real.sq_sqrt (by linarith)
  have hframe : Real.sqrt (1 + δ) ^ 2 + Real.sqrt (1 - δ) ^ 2 = 2 := by
    rw [hlongSq, hshortSq]
    ring
  have hlongPos : 0 < Real.sqrt (1 + δ) := Real.sqrt_pos.mpr (by linarith)
  set split := unequalSplitDesign D j (Real.sqrt (1 + δ)) (Real.sqrt (1 - δ)) hframe with hsplit
  -- the split is not a tie: its parallel pair has a ratio square different from one
  have hnotTie : ¬ IsTie split := by
    intro htieSplit
    have hratio := sq_eq_one_of_parallel_of_isTie_sixThree split htieSplit
      (keptLabel := j.castSucc) (dropLabel := Fin.last 5)
      (ratio := Real.sqrt (1 - δ) / Real.sqrt (1 + δ)) (Fin.castSucc_lt_last j).ne
      (by
        rw [hsplit, unequalSplitDesign_atom_last, unequalSplitDesign_atom_castSucc_self,
          smul_smul, div_mul_cancel₀ _ hlongPos.ne'])
    rw [div_pow, hlongSq, hshortSq, div_eq_one_iff_eq (by linarith)] at hratio
    linarith
  -- the split has a weak dominator: the parent's, lifted
  obtain ⟨C₀, hC₀card, hC₀dom⟩ := htie.1
  have hweak : ∃ C : Finset (Fin 6), C.card = 3 ∧ Dominates split C :=
    ⟨C₀.image Fin.castSucc, by rw [card_image_castSucc_eq, hC₀card],
      dominates_unequalSplit_image_castSucc D j _ _ hframe (by rw [hlongSq]; linarith) hC₀dom⟩
  -- so the split has a strict dominator
  have hstrict : ∃ C : Finset (Fin 6), C.card = 3 ∧ (subsetSum split C - 1).PosDef := by
    by_contra hnone
    push Not at hnone
    exact hnotTie ⟨hweak, fun C hc hpd => hnone C hc hpd⟩
  obtain ⟨C, hcard, hpd⟩ := hstrict
  obtain ⟨B, hBcard, hmem, hpdB⟩ := exists_boost_of_posDef_unequalSplit D htie j
    (Real.sqrt (1 + δ)) (Real.sqrt (1 - δ)) hframe hlongPos.ne'
    (by rw [hshortSq]; linarith) hcard hpd
  refine ⟨B, hBcard, hmem, ?_⟩
  rwa [hlongSq, add_sub_cancel_left] at hpdB

/-! ## 5. The kernel law -/

/-- A quadratic reading of a boosted gap. -/
theorem dotProduct_boost_mulVec (gap : Matrix (Fin k) (Fin k) ℝ) (axis probe : Fin k → ℝ)
    (scale : ℝ) :
    probe ⬝ᵥ ((gap + scale • atomMatrix axis) *ᵥ probe)
      = probe ⬝ᵥ (gap *ᵥ probe) + scale * (axis ⬝ᵥ probe) ^ 2 := by
  rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul,
    dotProduct_atomMatrix_mulVec_self, smul_eq_mul]

/-- **A NON-DOMINATING SELECTION STAYS NON-STRICT UNDER A SMALL BOOST.** Its negative
direction survives every boost below an explicit positive bound. -/
theorem exists_bound_of_not_dominates (D : WeightedDesign m k) (C : Finset (Fin m))
    (hnot : ¬ Dominates D C) (axis : Fin k → ℝ) :
    ∃ bound : ℝ, 0 < bound ∧ ∀ scale : ℝ, 0 < scale → scale < bound →
      ¬ (subsetSum D C - 1 + scale • atomMatrix axis).PosDef := by
  have hsymm : (subsetSum D C - 1)ᵀ = subsetSum D C - 1 := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, subsetSum_transpose]
  obtain ⟨probe, hprobe⟩ : ∃ probe : Fin k → ℝ, probe ⬝ᵥ ((subsetSum D C - 1) *ᵥ probe) < 0 := by
    by_contra hall
    push Not at hall
    exact hnot (Matrix.posSemidef_iff_dotProduct_mulVec.mpr
      ⟨isHermitian_of_transpose_eq hsymm, fun probe => by rw [star_trivial]; exact hall probe⟩)
  have hprobeNe : probe ≠ 0 := by
    rintro rfl
    simp at hprobe
  refine ⟨-(probe ⬝ᵥ ((subsetSum D C - 1) *ᵥ probe)) / ((axis ⬝ᵥ probe) ^ 2 + 1),
    div_pos (neg_pos.mpr hprobe) (by positivity), fun scale hscale hlt hpd => ?_⟩
  have hquad := (Matrix.posDef_iff_dotProduct_mulVec.mp hpd).2 hprobeNe
  rw [star_trivial, dotProduct_boost_mulVec] at hquad
  rw [lt_div_iff₀ (by positivity)] at hlt
  nlinarith [sq_nonneg (axis ⬝ᵥ probe)]

/-- **THE BOOST OF A POSITIVE SEMIDEFINITE GAP IS STRICT AT EVERY SCALE OR AT NONE.** -/
theorem posDef_boost_one_of_posDef_boost (gap : Matrix (Fin k) (Fin k) ℝ) (hpsd : gap.PosSemidef)
    (axis : Fin k → ℝ) {scale : ℝ} (hscale : 0 < scale)
    (hpd : (gap + scale • atomMatrix axis).PosDef) : (gap + atomMatrix axis).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨hpsd.isHermitian.add (posSemidef_atomMatrix axis).isHermitian, fun probe hprobe => ?_⟩
  have hquad := (Matrix.posDef_iff_dotProduct_mulVec.mp hpd).2 hprobe
  have hnonneg := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 probe
  rw [star_trivial, dotProduct_boost_mulVec] at hquad
  rw [star_trivial] at hnonneg
  have hone : probe ⬝ᵥ ((gap + atomMatrix axis) *ᵥ probe)
      = probe ⬝ᵥ (gap *ᵥ probe) + 1 * (axis ⬝ᵥ probe) ^ 2 := by
    have := dotProduct_boost_mulVec gap axis probe 1
    rwa [one_smul] at this
  rw [star_trivial, hone]
  nlinarith [sq_nonneg (axis ⬝ᵥ probe)]

/-- **THE KERNEL LAW OF A `(5,3)` TIE, MATRIX FORM.** Every atom `j` lies in a dominating
triple whose gap boosted by `a_j a_jᵀ` is positive definite. -/
theorem fiveThree_isTie_kernel_law (D : WeightedDesign 5 3) (htie : IsTie D) (j : Fin 5) :
    ∃ B : Finset (Fin 5), B.card = 3 ∧ j ∈ B ∧ Dominates D B
      ∧ (subsetSum D B - 1 + atomMatrix (D.atom j)).PosDef := by
  classical
  -- a positive bound at every selection, below which a non-dominator stays non-strict
  have hbound : ∀ C : Finset (Fin 5), ∃ bound : ℝ, 0 < bound ∧
      (¬ Dominates D C → ∀ scale : ℝ, 0 < scale → scale < bound →
        ¬ (subsetSum D C - 1 + scale • atomMatrix (D.atom j)).PosDef) := by
    intro C
    by_cases hdom : Dominates D C
    · exact ⟨1, one_pos, fun hnot => absurd hdom hnot⟩
    · obtain ⟨bound, hpos, hbound⟩ := exists_bound_of_not_dominates D C hdom (D.atom j)
      exact ⟨bound, hpos, fun _ => hbound⟩
  choose bound hboundPos hbound using hbound
  set least : ℝ := Finset.univ.inf' Finset.univ_nonempty bound with hleast
  have hleastPos : 0 < least := by
    rw [hleast, Finset.lt_inf'_iff]
    exact fun C _ => hboundPos C
  have hleastLe : ∀ C, least ≤ bound C := fun C => Finset.inf'_le bound (Finset.mem_univ C)
  set δ : ℝ := min (least / 2) (1 / 2) with hδ
  have hδpos : 0 < δ := by
    rw [hδ]
    exact lt_min (by linarith) (by norm_num)
  have hδlt : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hδbound : ∀ C, δ < bound C := fun C =>
    lt_of_le_of_lt (min_le_left _ _) (by linarith [hleastLe C])
  obtain ⟨B, hBcard, hmem, hpd⟩ := exists_boost_of_isTie_fiveThree D htie j δ hδpos hδlt
  have hdomB : Dominates D B := by
    by_contra hnot
    exact hbound B hnot δ hδpos (hδbound B) hpd
  exact ⟨B, hBcard, hmem, hdomB,
    posDef_boost_one_of_posDef_boost _ hdomB (D.atom j) hδpos hpd⟩

/-- **THE KERNEL IS NOT ORTHOGONAL TO THE ATOM.** Take the triple of the kernel law. Every
nonzero kernel vector of its gap has a nonzero reading against `a_j`. -/
theorem fiveThree_isTie_kernel_not_orthogonal (D : WeightedDesign 5 3) (htie : IsTie D)
    (j : Fin 5) :
    ∃ B : Finset (Fin 5), B.card = 3 ∧ j ∈ B ∧ Dominates D B
      ∧ ∀ probe : Fin 3 → ℝ, (subsetSum D B - 1) *ᵥ probe = 0 → probe ≠ 0
        → D.atom j ⬝ᵥ probe ≠ 0 := by
  obtain ⟨B, hBcard, hmem, hdom, hpd⟩ := fiveThree_isTie_kernel_law D htie j
  refine ⟨B, hBcard, hmem, hdom, fun probe hkernel hprobe hzero => ?_⟩
  have hquad := (Matrix.posDef_iff_dotProduct_mulVec.mp hpd).2 hprobe
  rw [star_trivial, Matrix.add_mulVec, dotProduct_add, hkernel, dotProduct_zero, zero_add,
    dotProduct_atomMatrix_mulVec_self, hzero] at hquad
  simp at hquad

/-- **THE KERNEL IS AT MOST ONE-DIMENSIONAL.** Take the triple of the kernel law. Any two
kernel vectors of its gap are proportional. The readings against `a_j` are the
coefficients. -/
theorem fiveThree_isTie_kernel_proportional (D : WeightedDesign 5 3) (htie : IsTie D)
    (j : Fin 5) :
    ∃ B : Finset (Fin 5), B.card = 3 ∧ j ∈ B ∧ Dominates D B
      ∧ ∀ first second : Fin 3 → ℝ, (subsetSum D B - 1) *ᵥ first = 0
        → (subsetSum D B - 1) *ᵥ second = 0
        → (D.atom j ⬝ᵥ second) • first = (D.atom j ⬝ᵥ first) • second := by
  obtain ⟨B, hBcard, hmem, hdom, hkernel⟩ := fiveThree_isTie_kernel_not_orthogonal D htie j
  refine ⟨B, hBcard, hmem, hdom, fun first second hfirst hsecond => ?_⟩
  by_contra hne
  have hcombo : (subsetSum D B - 1) *ᵥ ((D.atom j ⬝ᵥ second) • first
      - (D.atom j ⬝ᵥ first) • second) = 0 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hfirst, hsecond, smul_zero,
      smul_zero, sub_zero]
  have hcomboNe : (D.atom j ⬝ᵥ second) • first - (D.atom j ⬝ᵥ first) • second ≠ 0 :=
    sub_ne_zero.mpr hne
  have hread := hkernel _ hcombo hcomboNe
  apply hread
  rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, mul_comm]
  ring

/-- **THE KERNEL IS NONZERO.** A dominating triple of a tie is not strict, so its gap has a
nonzero kernel vector. -/
theorem exists_kernel_vector_of_isTie_of_dominates (D : WeightedDesign m k) (htie : IsTie D)
    {B : Finset (Fin m)} (hcard : B.card = k) (hdom : Dominates D B) :
    ∃ probe : Fin k → ℝ, probe ≠ 0 ∧ (subsetSum D B - 1) *ᵥ probe = 0 := by
  have hnotPd := htie.2 B hcard
  rw [Matrix.posDef_iff_dotProduct_mulVec] at hnotPd
  push Not at hnotPd
  obtain ⟨probe, hprobe, hle⟩ := hnotPd hdom.isHermitian
  refine ⟨probe, hprobe, ?_⟩
  have hnonneg := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hdom).2 probe
  have hzero : star probe ⬝ᵥ ((subsetSum D B - 1) *ᵥ probe) = 0 := le_antisymm hle hnonneg
  exact (Matrix.PosSemidef.dotProduct_mulVec_zero_iff hdom probe).mp hzero

/-- **THE KERNEL LAW, FULL FORM.** At a `(5,3)` tie, every atom `j` lies in a dominating
triple with three properties. Its gap has a nonzero kernel. Every nonzero kernel vector
reads nonzero against `a_j`. Any two kernel vectors are proportional. -/
theorem fiveThree_isTie_exists_kernel_vector (D : WeightedDesign 5 3) (htie : IsTie D)
    (j : Fin 5) :
    ∃ B : Finset (Fin 5), B.card = 3 ∧ j ∈ B ∧ Dominates D B
      ∧ (∃ probe : Fin 3 → ℝ, probe ≠ 0 ∧ (subsetSum D B - 1) *ᵥ probe = 0)
      ∧ (∀ probe : Fin 3 → ℝ, (subsetSum D B - 1) *ᵥ probe = 0 → probe ≠ 0
          → D.atom j ⬝ᵥ probe ≠ 0)
      ∧ ∀ first second : Fin 3 → ℝ, (subsetSum D B - 1) *ᵥ first = 0
          → (subsetSum D B - 1) *ᵥ second = 0
          → (D.atom j ⬝ᵥ second) • first = (D.atom j ⬝ᵥ first) • second := by
  obtain ⟨B, hBcard, hmem, hdom, hpd⟩ := fiveThree_isTie_kernel_law D htie j
  have hkernel : ∀ probe : Fin 3 → ℝ, (subsetSum D B - 1) *ᵥ probe = 0 → probe ≠ 0
      → D.atom j ⬝ᵥ probe ≠ 0 := by
    intro probe hker hprobe hzero
    have hquad := (Matrix.posDef_iff_dotProduct_mulVec.mp hpd).2 hprobe
    rw [star_trivial, Matrix.add_mulVec, dotProduct_add, hker, dotProduct_zero, zero_add,
      dotProduct_atomMatrix_mulVec_self, hzero] at hquad
    simp at hquad
  refine ⟨B, hBcard, hmem, hdom, exists_kernel_vector_of_isTie_of_dominates D htie hBcard hdom,
    hkernel, fun first second hfirst hsecond => ?_⟩
  by_contra hne
  have hcombo : (subsetSum D B - 1) *ᵥ ((D.atom j ⬝ᵥ second) • first
      - (D.atom j ⬝ᵥ first) • second) = 0 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hfirst, hsecond, smul_zero,
      smul_zero, sub_zero]
  have hread := hkernel _ hcombo (sub_ne_zero.mpr hne)
  apply hread
  rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, mul_comm]
  ring

end Gtz
