/-
# The three-fold symmetry of the Klein-symmetric family

The Klein-symmetric family carries more symmetry than the involution `q <-> n`
of `SymmetricCollapseSwap`.  The three mirror pairs (heavies, spikes, ghosts)
live on the three coordinate planes `(q,n)`, `(p,q)` and `(p,n)`.  The 3-cycle
of the pairs together with the 3-cycle of the axes is again a member of the
family:

```
  (bp, bq, wq, wn, ap, an, ta, tb)  ->  (an, ap, bp, bq, wn, wq, tw, ta),
```

with `tw = 1/2 - ta - tb`.  The new heavies are the old spikes, the new spikes
are the old ghosts, and the new ghosts are the old heavies.  The three Parseval
equations of the image are the three equations of the source, permuted.

Two levels of transport are landed.

* The DESIGN level: `isTie_rotate_iff`.  The rotated design is the source
  design after a relabeling of the six atoms (`relabelDesign`), a permutation
  of the three coordinates (`coordPermDesign`, new in this module for every
  design), and a sign flip of two atoms (`negateAtom`).  Each step preserves
  the tie predicate, so a member is a tie iff its rotation is.  Every kill of
  the family, whatever its proof, transports through this equivalence.
* The ORBIT level: `orbitStrict_rotate_iff`.  On the eight Klein orbits the
  rotation acts by the two 3-cycles `{w,g,b} -> {b,f,a} -> {w,a,e} -> {w,g,b}`
  and `{w,g,a} -> {b,f,w} -> {b,a,e} -> {w,g,a}`, and it fixes the two corner
  orbits.  Seven gap matrices are literally permuted, and the corner orbit
  `{w,b,e}` needs Sylvester in the order `n, p, q`.

The consumers: `not_isTie_of_two_light` says that a member is not a tie as
soon as any two of the three pair weights are at most `1/100`.  Before this
module only the pair `(ta, tb)` was known.  The tube kill and the two-orbit
overlap kill transport in the same way.

MEASURED at 256 bits (`klein_rotate.jl`, 4000 random members): the rotated
member is Parseval, its design is the relabeled and permuted source, the orbit
map is the one stated, and both corner determinants are invariant.  Zero
failures.
-/
import Gtz.Wave.SymmetricCollapseSwap
import Gtz.Wave.SymmetricCollapseFarRegion
import Gtz.Wave.DominatedPairCollapse
import Gtz.Design.PrimitiveTightClassification
import Gtz.Wave.TieAtomRepeatRefutation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

open Matrix

/-! ## 1. A permutation of the coordinates of a design

A design reads its atoms through a fixed orthonormal frame.  A permutation of
the frame is an orthogonal map, so it changes no subset sum in an essential
way: the new subset sum is the old one with rows and columns permuted.  The tie
predicate reads the atoms only through these subset sums, so it is invariant. -/

variable {m k : ℕ}

/-- Two designs with the same atoms and the same weights are equal. -/
theorem WeightedDesign.ext_atom_weight {D E : WeightedDesign m k} (hatom : D.atom = E.atom)
    (hweight : D.weight = E.weight) : D = E := by
  cases D
  cases E
  simp only at hatom hweight
  subst hatom
  subst hweight
  rfl

/-- The rank-one matrix of a permuted vector is the permuted rank-one matrix. -/
theorem atomMatrix_comp_perm (g : Fin k → ℝ) (σ : Equiv.Perm (Fin k)) :
    atomMatrix (fun i => g (σ i)) = (atomMatrix g).submatrix σ σ := by
  ext i j
  simp [atomMatrix, Matrix.vecMulVec_apply, Matrix.submatrix_apply]

/-- The design whose atoms read the coordinates of `D` through the permutation
`σ`: the atom `c` of the new design has coordinate `i` equal to the coordinate
`σ i` of the atom `c` of `D`. -/
noncomputable def coordPermDesign (D : WeightedDesign m k) (σ : Equiv.Perm (Fin k)) :
    WeightedDesign m k where
  atom c := fun i => D.atom c (σ i)
  weight := D.weight
  weight_pos := D.weight_pos
  weight_sum_one := D.weight_sum_one
  isParseval := by
    ext i j
    have hP := congrFun (congrFun D.isParseval (σ i)) (σ j)
    simp only [Matrix.sum_apply, Matrix.smul_apply, atomMatrix, Matrix.vecMulVec_apply,
      smul_eq_mul, Matrix.one_apply, σ.injective.eq_iff] at hP ⊢
    exact hP

theorem coordPermDesign_atom (D : WeightedDesign m k) (σ : Equiv.Perm (Fin k)) (c : Fin m)
    (i : Fin k) : (coordPermDesign D σ).atom c i = D.atom c (σ i) := rfl

theorem coordPermDesign_weight (D : WeightedDesign m k) (σ : Equiv.Perm (Fin k)) (c : Fin m) :
    (coordPermDesign D σ).weight c = D.weight c := rfl

/-- Every subset sum of the permuted design is the permuted subset sum. -/
theorem subsetSum_coordPermDesign (D : WeightedDesign m k) (σ : Equiv.Perm (Fin k))
    (C : Finset (Fin m)) :
    subsetSum (coordPermDesign D σ) C = (subsetSum D C).submatrix σ σ := by
  ext i j
  simp [subsetSum, coordPermDesign, atomMatrix, Matrix.sum_apply, Matrix.vecMulVec_apply,
    Matrix.submatrix_apply]

/-- The gap of the permuted design is the permuted gap. -/
theorem subsetSum_sub_one_coordPermDesign (D : WeightedDesign m k) (σ : Equiv.Perm (Fin k))
    (C : Finset (Fin m)) :
    subsetSum (coordPermDesign D σ) C - 1 = (subsetSum D C - 1).submatrix σ σ := by
  rw [subsetSum_coordPermDesign]
  ext i j
  simp [Matrix.submatrix_apply, Matrix.one_apply, σ.injective.eq_iff]

/-- Positive definiteness is invariant under a simultaneous permutation of the
rows and the columns. -/
theorem posDef_submatrix_equiv_iff {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (σ : Equiv.Perm (Fin n)) : (M.submatrix σ σ).PosDef ↔ M.PosDef := by
  constructor
  · intro h
    have hback := h.submatrix σ.symm.injective
    rwa [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id] at hback
  · intro h
    exact h.submatrix σ.injective

theorem dominates_coordPermDesign_iff (D : WeightedDesign m k) (σ : Equiv.Perm (Fin k))
    (C : Finset (Fin m)) : Dominates (coordPermDesign D σ) C ↔ Dominates D C := by
  unfold Dominates
  rw [subsetSum_sub_one_coordPermDesign]
  exact Matrix.posSemidef_submatrix_equiv σ

/-- **A PERMUTATION OF THE COORDINATES CARRIES A TIE TO A TIE.** -/
theorem isTie_coordPermDesign_iff (D : WeightedDesign m k) (σ : Equiv.Perm (Fin k)) :
    IsTie (coordPermDesign D σ) ↔ IsTie D := by
  unfold IsTie
  simp only [dominates_coordPermDesign_iff, subsetSum_sub_one_coordPermDesign,
    posDef_submatrix_equiv_iff]

/-! ## 2. The two permutations of the rotation

The new axis `p` is the old axis `n`, the new `q` is the old `p`, and the new
`n` is the old `q`.  The new atoms `w, g, b, f, a, e` read the old atoms
`b, f, a, e, w, g`. -/

/-- The 3-cycle of the coordinates: `0 -> 2`, `1 -> 0`, `2 -> 1`. -/
def cycNPQ : Equiv.Perm (Fin 3) where
  toFun i := ![2, 0, 1] i
  invFun i := ![1, 2, 0] i
  left_inv := by decide
  right_inv := by decide

theorem cycNPQ_zero : cycNPQ 0 = 2 := rfl

theorem cycNPQ_one : cycNPQ 1 = 0 := rfl

theorem cycNPQ_two : cycNPQ 2 = 1 := rfl

/-- The relabeling of the atoms: `0 -> 2`, `1 -> 3`, `2 -> 4`, `3 -> 5`,
`4 -> 0`, `5 -> 1`. -/
def rotLabel : Equiv.Perm (Fin 6) where
  toFun c := ![2, 3, 4, 5, 0, 1] c
  invFun c := ![4, 5, 0, 1, 2, 3] c
  left_inv := by decide
  right_inv := by decide

/-- **SYLVESTER IN THE ORDER `n, p, q`.** -/
theorem posDef_fin_three_iff'' {M : Matrix (Fin 3) (Fin 3) ℝ} (hsym : M.IsHermitian) :
    M.PosDef ↔ 0 < M 2 2 ∧ 0 < M 2 2 * M 0 0 - M 2 0 ^ 2 ∧ 0 < M.det := by
  rw [← posDef_submatrix_equiv_iff cycNPQ, posDef_fin_three_iff (hsym.submatrix _),
    Matrix.det_submatrix_equiv_self]
  simp only [Matrix.submatrix_apply, cycNPQ_zero, cycNPQ_one]

/-! ## 3. The rotation -/

namespace SymmetricCollapseData

variable (d : SymmetricCollapseData)

/-- The 3-cycle of the pairs: the heavies become the ghosts, the spikes become
the heavies, the ghosts become the spikes, with their weights and axes. -/
noncomputable def rotate : SymmetricCollapseData where
  bp := d.an
  bq := d.ap
  wq := d.bp
  wn := d.bq
  ap := d.wn
  an := d.wq
  ta := 1 / 2 - d.ta - d.tb
  tb := d.ta
  ta_pos := d.tw_pos
  tb_pos := d.ta_pos
  tw_pos := by have := d.tb_pos; linarith
  parseval_p := by linear_combination d.parseval_n
  parseval_q := by linear_combination d.parseval_p
  parseval_n := by linear_combination d.parseval_q

theorem rotate_tw : d.rotate.tw = d.tb := by
  unfold tw
  simp only [rotate]
  ring

theorem rotate_rotate_ta : d.rotate.rotate.ta = d.tb := by
  simp only [rotate]
  ring

theorem rotate_rotate_tb : d.rotate.rotate.tb = 1 / 2 - d.ta - d.tb := rfl

/-! ## 4. The rotated design is the source design, transported -/

/-- **THE ROTATED DESIGN, IDENTIFIED.**  It is the source design after the
relabeling `rotLabel`, the coordinate permutation `cycNPQ`, and a sign flip of
the atoms `f` and `e` (labels `3` and `5`). -/
theorem design_rotate :
    d.rotate.design
      = negateAtom (negateAtom (coordPermDesign (relabelDesign d.design rotLabel) cycNPQ) 3) 5 := by
  apply WeightedDesign.ext_atom_weight
  · funext c i
    fin_cases c <;> fin_cases i <;>
      simp [design, atom, rotate, negateAtom, coordPermDesign, relabelDesign, rotLabel, cycNPQ]
  · funext c
    fin_cases c <;>
      simp [design, weight, tw, rotate, negateAtom, coordPermDesign, relabelDesign, rotLabel] <;>
      ring

/-- **THE ROTATION CARRIES A TIE TO A TIE.** -/
theorem isTie_rotate_iff : IsTie d.rotate.design ↔ IsTie d.design := by
  rw [design_rotate, isTie_negateAtom_iff, isTie_negateAtom_iff, isTie_coordPermDesign_iff,
    isTie_relabelDesign_iff]

theorem not_isTie_of_rotate (h : ¬ IsTie d.rotate.design) : ¬ IsTie d.design :=
  fun htie => h ((d.isTie_rotate_iff).mpr htie)

theorem not_isTie_of_rotate_rotate (h : ¬ IsTie d.rotate.rotate.design) : ¬ IsTie d.design :=
  d.not_isTie_of_rotate (d.rotate.not_isTie_of_rotate h)

/-! ## 5. The orbit map

Seven of the eight orbit gaps of the rotation are literal permutations of a
gap of the source.  The corner orbit `{w,b,e}` of the rotation is the corner
triple `{g,b,a}` of the source, a reflection of `{w,b,e}`, so it is handled by
its criterion and Sylvester in the order `n, p, q`. -/

theorem gapWGB_rotate : d.rotate.gapWGB = d.gapBFA.submatrix cycNPQ cycNPQ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotate, gapWGB, gapBFA, cycNPQ] <;> ring

theorem gapWGA_rotate : d.rotate.gapWGA = d.gapBFW.submatrix cycNPQ cycNPQ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotate, gapWGA, gapBFW, cycNPQ] <;> ring

theorem gapBFW_rotate : d.rotate.gapBFW = d.gapBAE.submatrix cycNPQ cycNPQ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotate, gapBFW, gapBAE, cycNPQ] <;> ring

theorem gapBFA_rotate : d.rotate.gapBFA = d.gapWAE.submatrix cycNPQ cycNPQ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotate, gapBFA, gapWAE, cycNPQ] <;> ring

theorem gapWBA_rotate : d.rotate.gapWBA = d.gapWBA.submatrix cycNPQ cycNPQ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotate, gapWBA, cycNPQ] <;> ring

theorem gapWAE_rotate : d.rotate.gapWAE = d.gapWGB.submatrix cycNPQ cycNPQ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotate, gapWAE, gapWGB, cycNPQ] <;> ring

theorem gapBAE_rotate : d.rotate.gapBAE = d.gapWGA.submatrix cycNPQ cycNPQ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotate, gapBAE, gapWGA, cycNPQ] <;> ring

theorem detWBE_rotate : d.rotate.detWBE = d.detWBE := by
  unfold detWBE
  simp only [rotate]
  ring

theorem detWBA_rotate : d.rotate.detWBA = d.detWBA := by
  unfold detWBA
  simp only [rotate]
  ring

theorem gapWBE_rotate_posDef_iff : d.rotate.gapWBE.PosDef ↔ d.gapWBE.PosDef := by
  rw [gapWBE_posDef_iff, posDef_fin_three_iff'' d.gapWBE_isHermitian, det_gapWBE, detWBE_rotate]
  have h00 : d.gapWBE 0 0 = d.bp ^ 2 + d.ap ^ 2 - 1 := by simp [gapWBE]
  have h20 : d.gapWBE 2 0 = -(d.ap * d.an) := by simp [gapWBE]
  have h22 : d.gapWBE 2 2 = d.wn ^ 2 + d.an ^ 2 - 1 := by simp [gapWBE]
  rw [h00, h20, h22]
  simp only [rotate]
  have hmid : (d.an ^ 2 + d.wn ^ 2 - 1) * (d.ap ^ 2 + d.bp ^ 2 - 1) - d.an ^ 2 * d.ap ^ 2
      = (d.wn ^ 2 + d.an ^ 2 - 1) * (d.bp ^ 2 + d.ap ^ 2 - 1) - (-(d.ap * d.an)) ^ 2 := by
    ring
  rw [hmid]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, h2, h3⟩

/-- **THE ROTATION PRESERVES STRICTNESS.**  The orbit map is the two 3-cycles
`{w,g,b} -> {b,f,a} -> {w,a,e}` and `{w,g,a} -> {b,f,w} -> {b,a,e}`, with the
corner orbits fixed. -/
theorem orbitStrict_rotate_iff : d.rotate.OrbitStrict ↔ d.OrbitStrict := by
  unfold OrbitStrict
  rw [gapWGB_rotate, gapWGA_rotate, gapBFW_rotate, gapBFA_rotate, gapWBA_rotate,
    gapWAE_rotate, gapBAE_rotate, gapWBE_rotate_posDef_iff, posDef_submatrix_equiv_iff,
    posDef_submatrix_equiv_iff, posDef_submatrix_equiv_iff, posDef_submatrix_equiv_iff,
    posDef_submatrix_equiv_iff, posDef_submatrix_equiv_iff, posDef_submatrix_equiv_iff]
  tauto

/-! ## 6. The consumers: every kill of the family has two rotated copies -/

/-- The light kill at the pair `(tw, ta)`: the heavies and the ghosts are light,
the spikes carry the weight. -/
theorem not_isTie_of_light_heavy_ghost (htw : 1 / 2 - d.ta - d.tb ≤ 1 / 100)
    (hta : d.ta ≤ 1 / 100) : ¬ IsTie d.design :=
  d.not_isTie_of_rotate (d.rotate.not_isTie_of_light htw hta)

/-- The light kill at the pair `(tb, tw)`: the spikes and the heavies are light,
the ghosts carry the weight. -/
theorem not_isTie_of_light_spike_heavy (htb : d.tb ≤ 1 / 100)
    (htw : 1 / 2 - d.ta - d.tb ≤ 1 / 100) : ¬ IsTie d.design := by
  refine d.not_isTie_of_rotate_rotate (d.rotate.rotate.not_isTie_of_light ?_ ?_)
  · rw [rotate_rotate_ta]
    exact htb
  · rw [rotate_rotate_tb]
    exact htw

/-- **TWO LIGHT PAIRS EXCLUDE A TIE.**  A member of the family whose weights
carry two pairs at most `1/100` each is not a tie, whichever two pairs they
are. -/
theorem not_isTie_of_two_light
    (h : (d.ta ≤ 1 / 100 ∧ d.tb ≤ 1 / 100)
      ∨ (d.ta ≤ 1 / 100 ∧ 1 / 2 - d.ta - d.tb ≤ 1 / 100)
      ∨ (d.tb ≤ 1 / 100 ∧ 1 / 2 - d.ta - d.tb ≤ 1 / 100)) : ¬ IsTie d.design := by
  rcases h with ⟨hta, htb⟩ | ⟨hta, htw⟩ | ⟨htb, htw⟩
  · exact d.not_isTie_of_light hta htb
  · exact d.not_isTie_of_light_heavy_ghost htw hta
  · exact d.not_isTie_of_light_spike_heavy htb htw

/-- The small tube around the rotated singular point is tie-free. -/
theorem not_isTie_of_rotate_inTubeSmall (h : d.rotate.InTubeSmall) : ¬ IsTie d.design :=
  d.not_isTie_of_rotate (d.rotate.not_isTie_of_inTubeSmall h)

/-- The small tube around the twice-rotated singular point is tie-free. -/
theorem not_isTie_of_rotate_rotate_inTubeSmall (h : d.rotate.rotate.InTubeSmall) :
    ¬ IsTie d.design :=
  d.not_isTie_of_rotate_rotate (d.rotate.rotate.not_isTie_of_inTubeSmall h)

/-- The strict-orbit form of the tube transport. -/
theorem orbitStrict_of_rotate_inTubeSmall (h : d.rotate.InTubeSmall) : d.OrbitStrict :=
  (d.orbitStrict_rotate_iff).mp (d.rotate.orbitStrict_of_inTubeSmall h)

/-- The closed half `bp^2 < 1`, `bq^2 <= 1` of the spike pair is tie-free: the
rotation of the closed heavy half. -/
theorem not_isTie_of_bq_sq_le_one (hp : d.bp ^ 2 < 1) (hq : d.bq ^ 2 ≤ 1) :
    ¬ IsTie d.design :=
  d.not_isTie_of_rotate (d.rotate.not_isTie_of_wn_sq_le_one hp hq)

/-- The closed half `an^2 < 1`, `ap^2 <= 1` of the ghost pair is tie-free: the
double rotation of the closed heavy half. -/
theorem not_isTie_of_ap_sq_le_one (hn : d.an ^ 2 < 1) (hp : d.ap ^ 2 ≤ 1) :
    ¬ IsTie d.design :=
  d.not_isTie_of_rotate_rotate (d.rotate.rotate.not_isTie_of_wn_sq_le_one hn hp)

/-- **THE ROTATED TWO-ORBIT OVERLAP.**  The overlap kill of
`DominatedPairCollapse`, read at the rotation: the roles of `(w, b, a)` are
taken by `(b, a, w)`. -/
theorem not_isTie_of_rotate_orbit_overlap (hq : d.bp ^ 2 < 1) (hbp : 1 < 2 * d.an ^ 2)
    (hbq : 1 < 2 * d.ap ^ 2)
    (hΦ : d.bp ^ 2 * d.tb * (2 * d.an ^ 2 - 1)
      < (2 * d.ap ^ 2 - 1) * (d.ta * (2 * d.an ^ 2 - 1) - d.wn ^ 2 * (1 / 2 - d.ta - d.tb))) :
    ¬ IsTie d.design := by
  refine d.not_isTie_of_rotate (d.rotate.not_isTie_of_orbit_overlap ?_ ?_ ?_ ?_)
  · exact hq
  · exact hbp
  · exact hbq
  · have e : (1 / 2 - d.rotate.ta - d.rotate.tb) = d.tb := by
      simp only [rotate]
      ring
    simp only [rotate] at e ⊢
    rw [e]
    exact hΦ

/-- **THE TWICE-ROTATED TWO-ORBIT OVERLAP.**  The roles of `(w, b, a)` are
taken by `(a, w, b)`: the double rotation makes the ghosts heavy, the heavies
spikes, and the spikes ghosts. -/
theorem not_isTie_of_rotate_rotate_orbit_overlap (hq : d.an ^ 2 < 1) (hbp : 1 < 2 * d.wq ^ 2)
    (hbq : 1 < 2 * d.wn ^ 2)
    (hΦ : d.an ^ 2 * d.ta * (2 * d.wq ^ 2 - 1)
      < (2 * d.wn ^ 2 - 1) * ((1 / 2 - d.ta - d.tb) * (2 * d.wq ^ 2 - 1) - d.bq ^ 2 * d.tb)) :
    ¬ IsTie d.design := by
  refine d.not_isTie_of_rotate_rotate (d.rotate.rotate.not_isTie_of_orbit_overlap ?_ ?_ ?_ ?_)
  · exact hq
  · exact hbp
  · exact hbq
  · have e : (1 / 2 - d.rotate.rotate.ta - d.rotate.rotate.tb) = d.ta := by
      simp only [rotate]
      ring
    have e'' : d.rotate.rotate.ta = d.tb := d.rotate_rotate_ta
    rw [e, e'']
    exact hΦ

end SymmetricCollapseData

end Gtz
