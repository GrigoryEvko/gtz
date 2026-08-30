/-
# Exact rank-one whitening of an arbitrary two-atom merge

Merging two nonparallel atoms by their weighted mean leaves the exact positive
rank-one defect `mergeFrameDefect`.  The raw merged family therefore has frame
operator `I - kappa dd^T`.  The already-landed deletion shear is its inverse
square root.  This module supplies the matrix congruence and the raw merge
moment needed to turn that family into a genuine five-point design.
-/
import Gtz.Wave.DesignSplitChartBlowup
import Gtz.Wave.PrimitiveTiePackage
import Gtz.Reduction.PolarDeletionWhitening

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix Filter Topology

/-- The self-adjoint matrix implementing `shear`. -/
noncomputable def shearMatrix {dim : ℕ} (gain : ℝ) (axis : Fin dim → ℝ) :
    Matrix (Fin dim) (Fin dim) ℝ :=
  1 + gain • atomMatrix axis

theorem shearMatrix_mulVec {dim : ℕ} (gain : ℝ)
    (axis probe : Fin dim → ℝ) :
    shearMatrix gain axis *ᵥ probe = shear gain axis probe := by
  rw [shearMatrix, Matrix.add_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, atomMatrix_mulVec_eq_smul, shear, smul_smul]

theorem shearMatrix_transpose {dim : ℕ} (gain : ℝ) (axis : Fin dim → ℝ) :
    (shearMatrix gain axis)ᵀ = shearMatrix gain axis := by
  rw [shearMatrix, Matrix.transpose_add, Matrix.transpose_one,
    Matrix.transpose_smul, atomMatrix, Matrix.transpose_vecMulVec]

/-- The scalar coefficient in the rank-one congruence vanishes. -/
theorem whitenGain_rankOne_coefficient_eq_zero
    {dim : ℕ} {scale : ℝ} {axis : Fin dim → ℝ}
    (haxis : axis ≠ 0)
    (hunsat : scale * (axis ⬝ᵥ axis) < 1) :
    2 * whitenGain scale axis
        + (whitenGain scale axis)^2 * (axis ⬝ᵥ axis)
        - scale * (1 + whitenGain scale axis * (axis ⬝ᵥ axis))^2 = 0 := by
  let energy := axis ⬝ᵥ axis
  let gain := whitenGain scale axis
  let root := Real.sqrt (1 - scale * energy)
  have hrootPos : 0 < root := sqrt_deficit_pos hunsat
  have hrootSq : root^2 = 1 - scale * energy := sq_sqrt_deficit hunsat
  have hgain : gain * energy = root⁻¹ - 1 := whitenGain_mul_self scale axis
  have henergy : energy ≠ 0 := ne_of_gt (dotProduct_self_pos haxis)
  have hrootNe : root ≠ 0 := ne_of_gt hrootPos
  have hscaled :
      (2 * gain + gain^2 * energy
        - scale * (1 + gain * energy)^2) * energy = 0 := by
    rw [show (2 * gain + gain^2 * energy
          - scale * (1 + gain * energy)^2) * energy
        = 2 * (gain * energy) + (gain * energy)^2
            - scale * energy * (1 + gain * energy)^2 by ring,
      hgain]
    field_simp [hrootNe]
    nlinarith [hrootSq]
  exact (mul_eq_zero.mp hscaled).resolve_right henergy

/-- **THE RANK-ONE SHEAR WHITENS EXACTLY.** -/
theorem shearMatrix_whitens_one_sub_atomMatrix
    {dim : ℕ} {scale : ℝ} {axis : Fin dim → ℝ}
    (hunsat : scale * (axis ⬝ᵥ axis) < 1) :
    let whitener := shearMatrix (whitenGain scale axis) axis
    whitenerᵀ * (1 - scale • atomMatrix axis) * whitener = 1 := by
  by_cases haxis : axis = 0
  · subst axis
    have hatomZero : atomMatrix (0 : Fin dim → ℝ) = 0 := by
      ext row column
      simp [atomMatrix]
    rw [hatomZero, smul_zero, sub_zero]
    simp [shearMatrix, whitenGain]
  let gain := whitenGain scale axis
  let atom := atomMatrix axis
  let whitener := shearMatrix gain axis
  have hatomSq : atom * atom = (axis ⬝ᵥ axis) • atom := by
    dsimp only [atom]
    rw [atomMatrix_mul_atomMatrix]
    rfl
  have hcoeff := whitenGain_rankOne_coefficient_eq_zero haxis hunsat
  dsimp only [whitener]
  rw [shearMatrix_transpose]
  change (1 + gain • atom) * (1 - scale • atom) * (1 + gain • atom) = 1
  have hexpand :
      (1 + gain • atom) * (1 - scale • atom) * (1 + gain • atom)
        = 1 + (2 * gain + gain^2 * (axis ⬝ᵥ axis)
          - scale * (1 + gain * (axis ⬝ᵥ axis))^2) • atom := by
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, hatomSq]
    module
  rw [hexpand, hcoeff, zero_smul, add_zero]

/-- Rationalized form of the whitening correction.  Unlike `whitenGain`
itself, this matrix expression is manifestly continuous at the zero axis. -/
theorem whitenGain_smul_atomMatrix_eq_rationalized
    {dim : ℕ} {scale : ℝ} {axis : Fin dim → ℝ}
    (hunsat : scale * (axis ⬝ᵥ axis) < 1) :
    whitenGain scale axis • atomMatrix axis
      = (scale / (Real.sqrt (1 - scale * (axis ⬝ᵥ axis))
          * (1 + Real.sqrt (1 - scale * (axis ⬝ᵥ axis)))))
          • atomMatrix axis := by
  by_cases haxis : axis = 0
  · subst axis
    have hatomZero : atomMatrix (0 : Fin dim → ℝ) = 0 := by
      ext row column
      simp [atomMatrix]
    rw [hatomZero, smul_zero, smul_zero]
  · have henergy : axis ⬝ᵥ axis ≠ 0 :=
      ne_of_gt (dotProduct_self_pos haxis)
    let root := Real.sqrt (1 - scale * (axis ⬝ᵥ axis))
    have hrootPos : 0 < root := sqrt_deficit_pos hunsat
    have hrootNe : root ≠ 0 := ne_of_gt hrootPos
    have hrootPlusNe : 1 + root ≠ 0 := by linarith
    apply congrArg (fun coefficient => coefficient • atomMatrix axis)
    rw [whitenGain]
    change (root⁻¹ - 1) / (axis ⬝ᵥ axis)
      = scale / (root * (1 + root))
    field_simp [henergy, hrootNe, hrootPlusNe]
    have hrootSq := sq_sqrt_deficit hunsat
    nlinarith

/-- **THE RANK-ONE WHITENER TENDS TO THE IDENTITY AT A COLLAPSED PAIR.** -/
theorem tendsto_shearMatrix_whitenGain_axis_zero
    {scale : ℕ → ℝ} {scaleLimit : ℝ}
    (hscale : Tendsto scale atTop (nhds scaleLimit))
    {axis : ℕ → Fin 3 → ℝ}
    (haxis : Tendsto axis atTop (nhds 0))
    (hunsat : ∀ n, scale n * (axis n ⬝ᵥ axis n) < 1) :
    Tendsto (fun n => shearMatrix (whitenGain (scale n) (axis n)) (axis n))
      atTop (nhds 1) := by
  have henergy : Tendsto (fun n => axis n ⬝ᵥ axis n) atTop (nhds 0) := by
    simpa only [dotProduct_zero] using
      Gtz.Tendsto.dotProduct_finThree haxis haxis
  have hdefect : Tendsto (fun n => scale n * (axis n ⬝ᵥ axis n))
      atTop (nhds 0) := by
    simpa only [mul_zero] using hscale.mul henergy
  have hroot : Tendsto
      (fun n => Real.sqrt (1 - scale n * (axis n ⬝ᵥ axis n)))
      atTop (nhds 1) := by
    have hinside : Tendsto
        (fun n => 1 - scale n * (axis n ⬝ᵥ axis n)) atTop (nhds 1) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hdefect
    simpa only [Real.sqrt_one] using hinside.sqrt
  have hdenominator : Tendsto
      (fun n => Real.sqrt (1 - scale n * (axis n ⬝ᵥ axis n))
        * (1 + Real.sqrt (1 - scale n * (axis n ⬝ᵥ axis n))))
      atTop (nhds 2) := by
    convert hroot.mul (tendsto_const_nhds.add hroot) using 1 <;> norm_num
  have hcoefficient : Tendsto
      (fun n => scale n /
        (Real.sqrt (1 - scale n * (axis n ⬝ᵥ axis n))
          * (1 + Real.sqrt (1 - scale n * (axis n ⬝ᵥ axis n)))))
      atTop (nhds (scaleLimit / 2)) :=
    hscale.div hdenominator (by norm_num)
  have hatom : Tendsto (fun n => atomMatrix (axis n)) atTop (nhds 0) := by
    have hcontinuous : Continuous (fun candidate : Fin 3 → ℝ =>
        atomMatrix candidate) := by
      exact continuous_id.matrix_vecMulVec continuous_id
    have := (hcontinuous.tendsto (0 : Fin 3 → ℝ)).comp haxis
    simpa only [Function.comp_def, atomMatrix, Matrix.vecMulVec_zero] using this
  have hcorrection : Tendsto
      (fun n => whitenGain (scale n) (axis n) • atomMatrix (axis n))
      atTop (nhds 0) := by
    have hrationalized := hcoefficient.smul hatom
    simpa only [smul_zero,
      whitenGain_smul_atomMatrix_eq_rationalized (hunsat _)] using hrationalized
  simpa only [shearMatrix, add_zero] using tendsto_const_nhds.add hcorrection

/-- Raw weights after dropping one label and adding its weight to the kept
label. -/
noncomputable def arbitraryMergedWeight
    {m : ℕ} (weight : Fin (m+1) → ℝ)
    (keptLabel dropLabel : Fin (m+1)) (keptIndex : Fin m) : Fin m → ℝ :=
  Function.update (fun index => weight (dropLabel.succAbove index)) keptIndex
    (weight keptLabel + weight dropLabel)

/-- Raw atoms after replacing the kept label by the weighted-mean atom. -/
noncomputable def arbitraryMergedAtom
    {m k : ℕ} (atom : Fin (m+1) → Fin k → ℝ)
    (weight : Fin (m+1) → ℝ)
    (keptLabel dropLabel : Fin (m+1)) (keptIndex : Fin m) :
    Fin m → Fin k → ℝ :=
  Function.update (fun index => atom (dropLabel.succAbove index)) keptIndex
    (mergedAtom (weight keptLabel) (weight dropLabel)
      (atom keptLabel) (atom dropLabel))

theorem arbitraryMergedWeight_pos
    {m : ℕ} (weight : Fin (m+1) → ℝ) (hweightPos : ∀ label, 0 < weight label)
    (keptLabel dropLabel : Fin (m+1)) (keptIndex : Fin m) :
    ∀ index, 0 < arbitraryMergedWeight weight keptLabel dropLabel keptIndex index := by
  intro index
  by_cases hindex : index = keptIndex
  · subst index
    rw [arbitraryMergedWeight, Function.update_self]
    exact add_pos (hweightPos keptLabel) (hweightPos dropLabel)
  · rw [arbitraryMergedWeight, Function.update_of_ne hindex]
    exact hweightPos _

theorem sum_arbitraryMergedWeight
    {m : ℕ} (weight : Fin (m+1) → ℝ) (hsum : ∑ label, weight label = 1)
    {keptLabel dropLabel : Fin (m+1)} {keptIndex : Fin m}
    (hkeptIndex : dropLabel.succAbove keptIndex = keptLabel) :
    ∑ index, arbitraryMergedWeight weight keptLabel dropLabel keptIndex index = 1 := by
  have hoff : ∑ index, weight (dropLabel.succAbove index) = 1 - weight dropLabel := by
    have hsplit := Fin.sum_univ_succAbove weight dropLabel
    rw [hsum] at hsplit
    linarith
  rw [sum_eq_add_diff_of_agree_off (fun index => weight (dropLabel.succAbove index))
    (arbitraryMergedWeight weight keptLabel dropLabel keptIndex) keptIndex
    (fun index hindex => Function.update_of_ne hindex _ _),
    arbitraryMergedWeight, Function.update_self, hoff, hkeptIndex]
  ring

/-- **THE ARBITRARY RAW MERGE HAS EXACTLY THE MERGE DEFECT.** -/
theorem sum_arbitraryMergedMoment
    {m k : ℕ} (D : WeightedDesign (m+1) k)
    {keptLabel dropLabel : Fin (m+1)} {keptIndex : Fin m}
    (hkeptIndex : dropLabel.succAbove keptIndex = keptLabel) :
    ∑ index,
      arbitraryMergedWeight D.weight keptLabel dropLabel keptIndex index •
        atomMatrix (arbitraryMergedAtom D.atom D.weight
          keptLabel dropLabel keptIndex index)
      = 1 - mergeFrameDefect (D.weight keptLabel) (D.weight dropLabel)
          (D.atom keptLabel) (D.atom dropLabel) := by
  have hoff : ∑ index, D.weight (dropLabel.succAbove index) •
        atomMatrix (D.atom (dropLabel.succAbove index))
      = 1 - D.weight dropLabel • atomMatrix (D.atom dropLabel) := by
    have hsplit := Fin.sum_univ_succAbove
      (fun label => D.weight label • atomMatrix (D.atom label)) dropLabel
    rw [D.isParseval] at hsplit
    rw [eq_sub_iff_add_eq, add_comm]
    exact hsplit.symm
  rw [sum_eq_add_diff_of_agree_off
    (fun index => D.weight (dropLabel.succAbove index) •
      atomMatrix (D.atom (dropLabel.succAbove index)))
    (fun index =>
      arbitraryMergedWeight D.weight keptLabel dropLabel keptIndex index •
        atomMatrix (arbitraryMergedAtom D.atom D.weight
          keptLabel dropLabel keptIndex index))
    keptIndex (fun index hindex => by
      rw [arbitraryMergedWeight, arbitraryMergedAtom,
        Function.update_of_ne hindex, Function.update_of_ne hindex]),
    arbitraryMergedWeight, arbitraryMergedAtom,
    Function.update_self, Function.update_self, hoff, hkeptIndex]
  rw [mergeFrameDefect]
  abel

/-- The reduced mass multiplying the rank-one merge defect. -/
noncomputable def arbitraryMergeReducedMass
    {m k : ℕ} (D : WeightedDesign (m+1) k)
    (keptLabel dropLabel : Fin (m+1)) : ℝ :=
  D.weight keptLabel * D.weight dropLabel /
    (D.weight keptLabel + D.weight dropLabel)

/-- The explicit rank-one whitener of the arbitrary raw merge. -/
noncomputable def arbitraryMergeWhitener
    {m : ℕ} (D : WeightedDesign (m+1) 3)
    (keptLabel dropLabel : Fin (m+1)) : Matrix (Fin 3) (Fin 3) ℝ :=
  shearMatrix
    (whitenGain (arbitraryMergeReducedMass D keptLabel dropLabel)
      (D.atom keptLabel - D.atom dropLabel))
    (D.atom keptLabel - D.atom dropLabel)

/-- The whitener exactly corrects the arbitrary raw merge. -/
theorem arbitraryMergeWhitener_congruence
    {m : ℕ} (D : WeightedDesign (m+1) 3)
    (keptLabel dropLabel : Fin (m+1))
    (hunsat : arbitraryMergeReducedMass D keptLabel dropLabel
        * leverageOf (D.atom keptLabel - D.atom dropLabel) < 1) :
    (arbitraryMergeWhitener D keptLabel dropLabel)ᵀ
        * (1 - mergeFrameDefect
          (D.weight keptLabel) (D.weight dropLabel)
          (D.atom keptLabel) (D.atom dropLabel))
        * arbitraryMergeWhitener D keptLabel dropLabel = 1 := by
  have hdefect := mergeFrameDefect_eq
    (D.atom keptLabel) (D.atom dropLabel)
    (D.weight_pos keptLabel) (D.weight_pos dropLabel)
  rw [hdefect]
  change (arbitraryMergeWhitener D keptLabel dropLabel)ᵀ
      * (1 - arbitraryMergeReducedMass D keptLabel dropLabel •
          atomMatrix (D.atom keptLabel - D.atom dropLabel))
      * arbitraryMergeWhitener D keptLabel dropLabel = 1
  exact shearMatrix_whitens_one_sub_atomMatrix
    (by rwa [leverageOf_eq_dotProduct] at hunsat)

/-- **THE CORRECTED ARBITRARY MERGE IS AN EXACT WEIGHTED DESIGN.** -/
noncomputable def correctedArbitraryMergedDesign
    {m : ℕ} (D : WeightedDesign (m+1) 3)
    (keptLabel dropLabel : Fin (m+1)) (keptIndex : Fin m)
    (hkeptIndex : dropLabel.succAbove keptIndex = keptLabel)
    (hunsat : arbitraryMergeReducedMass D keptLabel dropLabel
        * leverageOf (D.atom keptLabel - D.atom dropLabel) < 1) :
    WeightedDesign m 3 :=
  whitenedFamilyDesign
    (arbitraryMergedAtom D.atom D.weight keptLabel dropLabel keptIndex)
    (arbitraryMergedWeight D.weight keptLabel dropLabel keptIndex)
    (arbitraryMergedWeight_pos D.weight D.weight_pos
      keptLabel dropLabel keptIndex)
    (sum_arbitraryMergedWeight D.weight D.weight_sum_one hkeptIndex)
    (arbitraryMergeWhitener D keptLabel dropLabel)
    (by
      rw [sum_arbitraryMergedMoment D hkeptIndex]
      exact arbitraryMergeWhitener_congruence D keptLabel dropLabel hunsat)

theorem correctedArbitraryMergedDesign_weight
    {m : ℕ} (D : WeightedDesign (m+1) 3)
    (keptLabel dropLabel : Fin (m+1)) (keptIndex : Fin m)
    (hkeptIndex : dropLabel.succAbove keptIndex = keptLabel)
    (hunsat : arbitraryMergeReducedMass D keptLabel dropLabel
        * leverageOf (D.atom keptLabel - D.atom dropLabel) < 1)
    (index : Fin m) :
    (correctedArbitraryMergedDesign D keptLabel dropLabel keptIndex
      hkeptIndex hunsat).weight index
      = arbitraryMergedWeight D.weight keptLabel dropLabel keptIndex index := rfl

theorem correctedArbitraryMergedDesign_atom
    {m : ℕ} (D : WeightedDesign (m+1) 3)
    (keptLabel dropLabel : Fin (m+1)) (keptIndex : Fin m)
    (hkeptIndex : dropLabel.succAbove keptIndex = keptLabel)
    (hunsat : arbitraryMergeReducedMass D keptLabel dropLabel
        * leverageOf (D.atom keptLabel - D.atom dropLabel) < 1)
    (index : Fin m) :
    (correctedArbitraryMergedDesign D keptLabel dropLabel keptIndex
      hkeptIndex hunsat).atom index
      = (arbitraryMergeWhitener D keptLabel dropLabel)ᵀ *ᵥ
          arbitraryMergedAtom D.atom D.weight
            keptLabel dropLabel keptIndex index := rfl

/-- At an equal-atom split the corrective whitener is exactly the identity. -/
theorem arbitraryMergeWhitener_eq_one_of_atoms_eq
    {m : ℕ} (D : WeightedDesign (m+1) 3)
    (keptLabel dropLabel : Fin (m+1))
    (hatoms : D.atom keptLabel = D.atom dropLabel) :
    arbitraryMergeWhitener D keptLabel dropLabel = 1 := by
  rw [arbitraryMergeWhitener, hatoms, sub_self]
  have hatomZero : atomMatrix (0 : Fin 3 → ℝ) = 0 := by
    ext row column
    simp [atomMatrix]
  rw [shearMatrix, hatomZero, smul_zero, add_zero]

/-- Sequence-level continuity of the arbitrary merge whitener. -/
theorem tendsto_arbitraryMergeWhitener_one
    {m : ℕ} (D : ℕ → WeightedDesign (m+1) 3)
    (keptLabel dropLabel : Fin (m+1))
    {massLimit : ℝ}
    (hmass : Tendsto
      (fun n => arbitraryMergeReducedMass (D n) keptLabel dropLabel)
      atTop (nhds massLimit))
    (hdifference : Tendsto
      (fun n => (D n).atom keptLabel - (D n).atom dropLabel)
      atTop (nhds 0))
    (hunsat : ∀ n, arbitraryMergeReducedMass (D n) keptLabel dropLabel
      * (((D n).atom keptLabel - (D n).atom dropLabel) ⬝ᵥ
        ((D n).atom keptLabel - (D n).atom dropLabel)) < 1) :
    Tendsto (fun n => arbitraryMergeWhitener (D n) keptLabel dropLabel)
      atTop (nhds 1) := by
  exact tendsto_shearMatrix_whitenGain_axis_zero hmass hdifference hunsat

/-- Positive definiteness of the raw merged moment is exactly the strict
unsaturation needed by the rank-one whitener. -/
theorem arbitraryMerge_unsat_of_moment_posDef
    {m : ℕ} (D : WeightedDesign (m+1) 3)
    (keptLabel dropLabel : Fin (m+1))
    (hpos : (1 - mergeFrameDefect
      (D.weight keptLabel) (D.weight dropLabel)
      (D.atom keptLabel) (D.atom dropLabel)).PosDef) :
    arbitraryMergeReducedMass D keptLabel dropLabel
        * leverageOf (D.atom keptLabel - D.atom dropLabel) < 1 := by
  let difference := D.atom keptLabel - D.atom dropLabel
  change arbitraryMergeReducedMass D keptLabel dropLabel
    * leverageOf difference < 1
  by_cases hdifference : difference = 0
  · rw [hdifference, leverageOf]
    simp
  · have hform := hpos.dotProduct_mulVec_pos hdifference
    have hdefect := mergeFrameDefect_eq
      (D.atom keptLabel) (D.atom dropLabel)
      (D.weight_pos keptLabel) (D.weight_pos dropLabel)
    rw [star_trivial, hdefect, Matrix.sub_mulVec, Matrix.one_mulVec,
      dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      dotProduct_atomMatrix_mulVec, dotProduct_comm difference difference,
      ← leverageOf_eq_dotProduct] at hform
    change arbitraryMergeReducedMass D keptLabel dropLabel
        * leverageOf difference < 1
    have hlevPos : 0 < leverageOf difference := by
      rw [leverageOf_eq_dotProduct]
      exact dotProduct_self_pos hdifference
    change 0 < leverageOf difference
      - arbitraryMergeReducedMass D keptLabel dropLabel
          * leverageOf difference ^ 2 at hform
    nlinarith

/-- **AT A PRIMITIVE SIX-THREE TIE EVERY ARBITRARY PAIR MERGE IS
UNSATURATED.**  The four complementary atoms already span rank three, so the
raw merged moment is positive definite. -/
theorem arbitraryMerge_unsat_of_primitiveTie
    (D : WeightedDesign 6 3) (htie : IsTie D)
    (hprimitive : IsPrimitiveDesign D)
    {keptLabel dropLabel : Fin 6} (hdistinct : keptLabel ≠ dropLabel)
    {keptIndex : Fin 5} (hkeptIndex : dropLabel.succAbove keptIndex = keptLabel) :
    arbitraryMergeReducedMass D keptLabel dropLabel
        * leverageOf (D.atom keptLabel - D.atom dropLabel) < 1 := by
  let rawAtom := arbitraryMergedAtom D.atom D.weight
    keptLabel dropLabel keptIndex
  let rawWeight := arbitraryMergedWeight D.weight
    keptLabel dropLabel keptIndex
  have hrawWeightPos : ∀ index, 0 < rawWeight index :=
    arbitraryMergedWeight_pos D.weight D.weight_pos
      keptLabel dropLabel keptIndex
  have hspan : ∀ probe : Fin 3 → ℝ,
      (∀ index, rawAtom index ⬝ᵥ probe = 0) → probe = 0 := by
    intro probe horthogonal
    by_contra hprobe
    obtain ⟨x, y, z, w, hxy, hxz, hxw, hyz, hyw, hzw,
      hkx, hky, hkz, hkw, hdx, hdy, hdz, hdw⟩ :=
      exists_complementary_four keptLabel dropLabel hdistinct
    have hrawOfOther : ∀ label : Fin 6, label ≠ keptLabel → label ≠ dropLabel →
        D.atom label ⬝ᵥ probe = 0 := by
      intro label hlabelKept hlabelDrop
      obtain ⟨index, hindex⟩ := Fin.exists_succAbove_eq hlabelDrop
      have hindexNe : index ≠ keptIndex := by
        intro heq
        subst index
        exact hlabelKept (hindex.symm.trans hkeptIndex)
      have hraw := horthogonal index
      dsimp only [rawAtom, arbitraryMergedAtom] at hraw
      rw [Function.update_of_ne hindexNe, hindex] at hraw
      exact hraw
    have hcoplanar : ∀ label ∈ ({x, y, z, w} : Finset (Fin 6)),
        D.atom label ⬝ᵥ probe = 0 := by
      intro label hlabel
      simp only [Finset.mem_insert, Finset.mem_singleton] at hlabel
      rcases hlabel with hx | hy | hz | hw
      · subst label
        exact hrawOfOther x (Ne.symm hkx) (Ne.symm hdx)
      · subst label
        exact hrawOfOther y (Ne.symm hky) (Ne.symm hdy)
      · subst label
        exact hrawOfOther z (Ne.symm hkz) (Ne.symm hdz)
      · subst label
        exact hrawOfOther w (Ne.symm hkw) (Ne.symm hdw)
    have hcard : ({x, y, z, w} : Finset (Fin 6)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hxy, hxz, hxw]),
        Finset.card_insert_of_notMem (by simp [hyz, hyw]),
        Finset.card_insert_of_notMem (by simp [hzw]), Finset.card_singleton]
    have hbound := card_coplanar_le_three_of_isPrimitiveDesign_of_isTie
      D hprimitive htie ({x, y, z, w} : Finset (Fin 6)) hprobe hcoplanar
    omega
  have hrawPos : (∑ index, rawWeight index • atomMatrix (rawAtom index)).PosDef :=
    posDef_massMoment_of_span rawAtom rawWeight hrawWeightPos hspan
  rw [sum_arbitraryMergedMoment D hkeptIndex] at hrawPos
  exact arbitraryMerge_unsat_of_moment_posDef
    D keptLabel dropLabel hrawPos

/-- The corrected five-point merge of any named pair in a primitive
six-three tie, with unsaturation discharged internally. -/
noncomputable def primitiveTieCorrectedMergedDesign
    (D : WeightedDesign 6 3) (htie : IsTie D)
    (hprimitive : IsPrimitiveDesign D)
    {keptLabel dropLabel : Fin 6} (hdistinct : keptLabel ≠ dropLabel)
    {keptIndex : Fin 5} (hkeptIndex : dropLabel.succAbove keptIndex = keptLabel) :
    WeightedDesign 5 3 :=
  correctedArbitraryMergedDesign D keptLabel dropLabel keptIndex hkeptIndex
    (arbitraryMerge_unsat_of_primitiveTie
      D htie hprimitive hdistinct hkeptIndex)

theorem primitiveTieCorrectedMergedDesign_weight
    (D : WeightedDesign 6 3) (htie : IsTie D)
    (hprimitive : IsPrimitiveDesign D)
    {keptLabel dropLabel : Fin 6} (hdistinct : keptLabel ≠ dropLabel)
    {keptIndex : Fin 5} (hkeptIndex : dropLabel.succAbove keptIndex = keptLabel)
    (index : Fin 5) :
    (primitiveTieCorrectedMergedDesign D htie hprimitive hdistinct hkeptIndex).weight index
      = arbitraryMergedWeight D.weight keptLabel dropLabel keptIndex index := rfl

theorem primitiveTieCorrectedMergedDesign_atom
    (D : WeightedDesign 6 3) (htie : IsTie D)
    (hprimitive : IsPrimitiveDesign D)
    {keptLabel dropLabel : Fin 6} (hdistinct : keptLabel ≠ dropLabel)
    {keptIndex : Fin 5} (hkeptIndex : dropLabel.succAbove keptIndex = keptLabel)
    (index : Fin 5) :
    (primitiveTieCorrectedMergedDesign D htie hprimitive hdistinct hkeptIndex).atom index
      = (arbitraryMergeWhitener D keptLabel dropLabel)ᵀ *ᵥ
          arbitraryMergedAtom D.atom D.weight
            keptLabel dropLabel keptIndex index := rfl

end Gtz
