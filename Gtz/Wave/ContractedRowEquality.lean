import Gtz.Wave.BlockTightnessScalar
import Gtz.Wave.CommonNormalDescent

/-!
# The contracted atom row bound at equality

## What this module does

The block dictionary of a crux has ONE reading that the stationary population attains with
equality, the CONTRACTED ATOM ROW BOUND
`Gtz.SixThreeCrux.chartDiagonal_le_sum_sq_div_levelWeight`:

    P_dd  ≤  Σ_{c ∈ T} P_cd² / w_c      at every active triple `T` and every atom `d`.

Its least slack over the 89 stationary data of counts five to nine, all active triples and all
six atoms, is `3.4e-77`, that is EXACTLY ZERO.  It occurs at precisely two instances, both at
count six and both at a stress-free class: `nc_r4_942` at level `-0.079923` (triple `(2,3,6)`,
atom 1) and `nc_r4_1171` at `-0.076057` (triple `(3,5,6)`, atom 1).  Every TRACE reading of the
same dictionary is two orders loose.  This module settles what equality means, and how far a
crux sits from it.

## The dichotomy

The bound is the quadratic form of the positive semidefinite `G_T - 1` at the shifted atom
`ã_d`, so equality forces `(G_T - 1) ã_d = 0`.  The module states that kernel condition in
three equivalent inverse-free forms and reads each one off the chart entries.

* `Gtz.contractedCrossSlack design T c d` is the polarized slack.  The three-way equivalence
  `Gtz.contractedRowSlack_eq_zero_iff_shiftedBlockSum_mulVec` and
  `Gtz.contractedRowSlack_eq_zero_iff_forall_cross` say

      row slack zero  ↔  `G_T ã_d = ã_d`  ↔  the three cross slacks vanish.

* `Gtz.chart_mulVec_blockShareVec_sub_eq` reads the same condition WITHOUT the shifted frame.
  The SHARE VECTOR `z_c = P_cd / w_c` on the block obeys the tightness equations of `T` exactly
  when the cross slacks vanish
  (`Gtz.contractedRowSlack_eq_zero_iff_blockShareVec_isTight`).  So EQUALITY IS A TIGHTNESS: the
  chart column of `d`, restricted to `T` and divided by the level weights, is a nonzero tight
  direction of `T` (`Gtz.blockShareVec_ne_zero_of_contractedRowSlack_eq_zero`), and its frame
  image is the frame row of `d` (`Gtz.transpose_scaledAtomRows_mulVec_blockShareVec_eq`).

`Gtz.SixThreeCrux.contractedRow_dichotomy` puts the two branches side by side.

## Branch one, on the locus

When the tight direction of the block is unique up to scale, the share vector is a multiple of
it, and the shifted atom of `d` is PARALLEL to the range tight vector `a_T`
(`Gtz.SixThreeCrux.exists_smul_rangeTight_of_contractedRowSlack_eq_zero`).  THE HYPOTHESIS IS
NOT FREE.  The corank of the level block is ONE at every active block of every datum of the
population, with ONE exception: at the degenerate uniform-weight class `nc_r4_1094`, level
`(2 - √6)/6`, the block `(2,4,5)` carries a TWO-dimensional kernel.  So the module carries the
corank-one condition as an explicit hypothesis, stated with no matrix.

Four consequences follow at a count-six crux.

* `Gtz.SixThreeCrux.false_of_two_atoms_contractedRowSlack_eq_zero`: at most ONE atom outside a
  block meets the bound, because two of them make two atoms parallel.
* `Gtz.SixThreeCrux.false_of_two_blocks_contractedRowSlack_eq_zero`: at most ONE block meets the
  bound at a given atom, because two of them make two range tight vectors parallel, which the
  nonsingular share matrix forbids
  (`Gtz.SixThreeCrux.rangeTight_not_parallel_of_card_eq_six`).  The equality instances of a
  count-six crux therefore form a PARTIAL MATCHING between the six blocks and the six atoms.
* `Gtz.SixThreeCrux.chartDiagonal_add_rangeTight_normSq_le_one`: `P_dd + |a_T|² ≤ 1`.  The proof
  is the Parseval of the chart column of the tight direction, the tightness on the block, and
  one Cauchy-Schwarz.
* `Gtz.SixThreeCrux.six_mul_multiplier_mul_rangeTight_normSq_mul_chartDiagonal_le`:
  `6 μ_T |a_T|² P_dd ≤ w_d (1 - w_d)`, from the row law and the sphere.

## Branch two, off the locus

`Gtz.contractedCrossSlack_sq_le_mul` is Cauchy-Schwarz for the same positive semidefinite form,
root-free and inverse-free:

    (Σ_{c ∈ T} P_cb P_cd / w_c − P_bd)²  ≤  rowSlack(T, b) · rowSlack(T, d) .

The IN-BLOCK FLOOR `Gtz.chartDiagonal_mul_sub_div_le_contractedRowSlack` gives
`P_cc (P_cc − w_c) / w_c ≤ rowSlack(T, c)`, which
`Gtz.SixThreeCrux.contractedRowSlack_pos_of_mem` turns into a strict positivity at a crux,
because `w_c < P_cc`.  The two together give the margin
`Gtz.SixThreeCrux.contractedCrossSlack_sq_div_le_contractedRowSlack`:

    rowSlack(T, d)  ≥  crossSlack(T, c, d)² / rowSlack(T, c)      at every `c ∈ T`.

The bound is a genuine certificate, because it vanishes exactly at equality.  Measured over the
1965 off-block instances of the population with a positive slack, it recovers a median `0.87`
of the true slack, and more than half of the slack at 1757 of them.

## What the measurement says about a crux

`scratchpad/fakecrux/qcre.jl` and `qcre2.jl`, 89 data of counts five to nine at 256 bits.  The
two equality instances are the only ones, they obey the matching law, and at both of them the
shifted atom is parallel to the range tight vector to `1e-77`.  Neither datum is a crux, and TWO
landed instruments say so, both of them blind to the equality.  Each carries a NONCONSTANT leak
kernel of dimension two, against the landed
`Gtz.SixThreeCrux.diagDir_const_of_flat_of_card_eq_six`.  And the landed affine sandwich kills
each, with a drift of `0.104` and `0.109` against the zero a crux needs.  The other landed
count-six conditions hold at both: six positive multipliers, a positive definite dyad assembly,
and a nonsingular share matrix.

So the population gives no evidence either way about the equality locus at a crux.  Every
statement of this module about that locus is a necessary condition and not a kill.  One more
measured fact sharpens the level bound: at both instances the Cauchy-Schwarz step of
`P_dd + |a_T|² ≤ 1` is TIGHT, because the level weights are equal on the block, and the whole
slack of that law is then the spill mass that the other five atoms carry.
-/
namespace Gtz

open Matrix

variable {design : WeightedDesign 6 3}

/-! ## 1. The two slacks of the contracted bound -/

/-- **THE CROSS SLACK.**  The polarized form of the contracted atom row bound: the defect of
the chart entry `P_bd` against the block sum `Σ_{c ∈ T} P_cb P_cd / w_c`.  It is polynomial in
the chart entries once the level weights are cleared, and it is symmetric in its two atoms. -/
noncomputable def contractedCrossSlack (design : WeightedDesign 6 3)
    (triple : Finset (Fin 6)) (blockIndex atomIndex : Fin 6) : ℝ :=
  (∑ other ∈ triple, (chartPointOfDesign design).chart other blockIndex
      * (chartPointOfDesign design).chart other atomIndex
      / ((chartPointOfDesign design).weight other
        + chartObjective (chartPointOfDesign design)))
    - (chartPointOfDesign design).chart blockIndex atomIndex

/-- **THE ROW SLACK.**  The slack of the contracted atom row bound itself. -/
noncomputable def contractedRowSlack (design : WeightedDesign 6 3)
    (triple : Finset (Fin 6)) (atomIndex : Fin 6) : ℝ :=
  (∑ other ∈ triple, (chartPointOfDesign design).chart other atomIndex ^ 2
      / ((chartPointOfDesign design).weight other
        + chartObjective (chartPointOfDesign design)))
    - (chartPointOfDesign design).chart atomIndex atomIndex

/-- The row slack is the cross slack at a repeated atom. -/
theorem contractedRowSlack_eq_contractedCrossSlack_self (triple : Finset (Fin 6))
    (atomIndex : Fin 6) :
    contractedRowSlack design triple atomIndex
      = contractedCrossSlack design triple atomIndex atomIndex := by
  rw [contractedRowSlack, contractedCrossSlack]
  congr 1
  exact Finset.sum_congr rfl fun other _ => by rw [sq]

/-- The cross slack is symmetric in its two atoms. -/
theorem contractedCrossSlack_symm (triple : Finset (Fin 6)) (blockIndex atomIndex : Fin 6) :
    contractedCrossSlack design triple blockIndex atomIndex
      = contractedCrossSlack design triple atomIndex blockIndex := by
  have hsymm : ∀ leftIndex rightIndex : Fin 6,
      (chartPointOfDesign design).chart leftIndex rightIndex
        = (chartPointOfDesign design).chart rightIndex leftIndex := fun leftIndex rightIndex =>
    congrFun (congrFun (chartPointOfDesign design).isSymmetric rightIndex) leftIndex
  rw [contractedCrossSlack, contractedCrossSlack, hsymm blockIndex atomIndex]
  congr 1
  exact Finset.sum_congr rfl fun other _ => by rw [mul_comm]

/-! ## 2. The bridge to the shifted frame -/

/-- A chart entry is the inner product of two frame rows. -/
private theorem cre_chart_apply_eq_dotProduct (leftIndex rightIndex : Fin 6) :
    (chartPointOfDesign design).chart leftIndex rightIndex
      = scaledAtomRows design leftIndex ⬝ᵥ scaledAtomRows design rightIndex := by
  show projectionOfDesign design leftIndex rightIndex = _
  rw [projectionOfDesign, Matrix.mul_apply]
  rfl

/-- The inner product of two shifted atoms is the chart entry over the two square roots. -/
private theorem cre_dotProduct_shiftedAtom (leftIndex rightIndex : Fin 6) :
    shiftedAtom design leftIndex ⬝ᵥ shiftedAtom design rightIndex
      = (Real.sqrt ((chartPointOfDesign design).weight leftIndex
          + chartObjective (chartPointOfDesign design)))⁻¹
        * ((Real.sqrt ((chartPointOfDesign design).weight rightIndex
          + chartObjective (chartPointOfDesign design)))⁻¹
          * (chartPointOfDesign design).chart leftIndex rightIndex) := by
  rw [dotProduct_shiftedAtom, shiftedAtom, dotProduct_smul, smul_eq_mul,
    cre_chart_apply_eq_dotProduct]

/-- The shifted block acts on a probe through the inner products with its own atoms. -/
private theorem cre_shiftedBlockSum_mulVec (triple : Finset (Fin 6)) (probe : Fin 3 → ℝ) :
    shiftedBlockSum design triple *ᵥ probe
      = ∑ other ∈ triple, (shiftedAtom design other ⬝ᵥ probe) • shiftedAtom design other := by
  rw [shiftedBlockSum, Matrix.sum_mulVec]
  exact Finset.sum_congr rfl fun other _ => by rw [atomMatrix, vecMulVec_self_mulVec]

/-- **THE BRIDGE.**  The polarized block gap at two shifted atoms IS the cross slack, up to the
two positive square roots. -/
theorem dotProduct_shiftedAtom_blockGap_shiftedAtom
    (hfloor : ∀ atomIndex : Fin 6, 0 < (chartPointOfDesign design).weight atomIndex
      + chartObjective (chartPointOfDesign design))
    (triple : Finset (Fin 6)) (blockIndex atomIndex : Fin 6) :
    shiftedAtom design blockIndex
        ⬝ᵥ ((shiftedBlockSum design triple - 1) *ᵥ shiftedAtom design atomIndex)
      = (Real.sqrt ((chartPointOfDesign design).weight blockIndex
          + chartObjective (chartPointOfDesign design)))⁻¹
        * ((Real.sqrt ((chartPointOfDesign design).weight atomIndex
          + chartObjective (chartPointOfDesign design)))⁻¹
          * contractedCrossSlack design triple blockIndex atomIndex) := by
  classical
  have hsymm : ∀ leftIndex rightIndex : Fin 6,
      (chartPointOfDesign design).chart leftIndex rightIndex
        = (chartPointOfDesign design).chart rightIndex leftIndex := fun leftIndex rightIndex =>
    congrFun (congrFun (chartPointOfDesign design).isSymmetric rightIndex) leftIndex
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec, cre_shiftedBlockSum_mulVec,
    dotProduct_sum, cre_dotProduct_shiftedAtom blockIndex atomIndex, contractedCrossSlack]
  have hterm : ∀ other ∈ triple,
      shiftedAtom design blockIndex
          ⬝ᵥ ((shiftedAtom design other ⬝ᵥ shiftedAtom design atomIndex)
            • shiftedAtom design other)
        = (Real.sqrt ((chartPointOfDesign design).weight blockIndex
            + chartObjective (chartPointOfDesign design)))⁻¹
          * ((Real.sqrt ((chartPointOfDesign design).weight atomIndex
            + chartObjective (chartPointOfDesign design)))⁻¹
            * ((chartPointOfDesign design).chart other blockIndex
              * (chartPointOfDesign design).chart other atomIndex
              / ((chartPointOfDesign design).weight other
                + chartObjective (chartPointOfDesign design)))) := by
    intro other _
    rw [dotProduct_smul, smul_eq_mul, cre_dotProduct_shiftedAtom other atomIndex,
      cre_dotProduct_shiftedAtom blockIndex other,
      hsymm blockIndex other]
    have hcancel := inv_sqrt_mul_inv_sqrt (hfloor other)
    linear_combination ((Real.sqrt ((chartPointOfDesign design).weight atomIndex
        + chartObjective (chartPointOfDesign design)))⁻¹
      * (Real.sqrt ((chartPointOfDesign design).weight blockIndex
        + chartObjective (chartPointOfDesign design)))⁻¹
      * (chartPointOfDesign design).chart other atomIndex
      * (chartPointOfDesign design).chart other blockIndex) * hcancel
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

/-- The row slack read in the shifted frame. -/
theorem dotProduct_shiftedAtom_blockGap_self
    (hfloor : ∀ atomIndex : Fin 6, 0 < (chartPointOfDesign design).weight atomIndex
      + chartObjective (chartPointOfDesign design))
    (triple : Finset (Fin 6)) (atomIndex : Fin 6) :
    shiftedAtom design atomIndex
        ⬝ᵥ ((shiftedBlockSum design triple - 1) *ᵥ shiftedAtom design atomIndex)
      = ((chartPointOfDesign design).weight atomIndex
          + chartObjective (chartPointOfDesign design))⁻¹
        * contractedRowSlack design triple atomIndex := by
  rw [dotProduct_shiftedAtom_blockGap_shiftedAtom hfloor,
    contractedRowSlack_eq_contractedCrossSlack_self, ← mul_assoc,
    inv_sqrt_mul_inv_sqrt (hfloor atomIndex)]

/-! ## 3. Branch two: the margin -/

/-- **CAUCHY-SCHWARZ FOR THE CONTRACTED BOUND**, root-free and inverse-free: the cross slack of
two atoms is dominated by the two row slacks.  The Loewner half of the block dictionary is the
only input. -/
theorem contractedCrossSlack_sq_le_mul
    (hfloor : ∀ atomIndex : Fin 6, 0 < (chartPointOfDesign design).weight atomIndex
      + chartObjective (chartPointOfDesign design))
    {triple : Finset (Fin 6)} (hpsd : (shiftedBlockSum design triple - 1).PosSemidef)
    (blockIndex atomIndex : Fin 6) :
    contractedCrossSlack design triple blockIndex atomIndex ^ 2
      ≤ contractedRowSlack design triple blockIndex
        * contractedRowSlack design triple atomIndex := by
  have hcs := quadForm_sq_le_mul_of_posSemidef hpsd (shiftedAtom design blockIndex)
    (shiftedAtom design atomIndex)
  rw [dotProduct_shiftedAtom_blockGap_shiftedAtom hfloor,
    dotProduct_shiftedAtom_blockGap_self hfloor,
    dotProduct_shiftedAtom_blockGap_self hfloor] at hcs
  have hb := hfloor blockIndex
  have hd := hfloor atomIndex
  have hsqb := inv_sqrt_mul_inv_sqrt hb
  have hsqd := inv_sqrt_mul_inv_sqrt hd
  have hexpand : ((Real.sqrt ((chartPointOfDesign design).weight blockIndex
          + chartObjective (chartPointOfDesign design)))⁻¹
        * ((Real.sqrt ((chartPointOfDesign design).weight atomIndex
          + chartObjective (chartPointOfDesign design)))⁻¹
          * contractedCrossSlack design triple blockIndex atomIndex)) ^ 2
      = ((chartPointOfDesign design).weight blockIndex
          + chartObjective (chartPointOfDesign design))⁻¹
        * (((chartPointOfDesign design).weight atomIndex
          + chartObjective (chartPointOfDesign design))⁻¹
          * contractedCrossSlack design triple blockIndex atomIndex ^ 2) := by
    rw [mul_pow, mul_pow, ← hsqb, ← hsqd]
    ring
  rw [hexpand] at hcs
  have hposb : 0 < ((chartPointOfDesign design).weight blockIndex
      + chartObjective (chartPointOfDesign design))⁻¹ := inv_pos.mpr hb
  have hposd : 0 < ((chartPointOfDesign design).weight atomIndex
      + chartObjective (chartPointOfDesign design))⁻¹ := inv_pos.mpr hd
  nlinarith [hcs, hposb, hposd, mul_pos hposb hposd]

/-- **THE IN-BLOCK FLOOR.**  At an atom of the block itself the row slack is at least
`P_cc (P_cc - w_c) / w_c`, because the term of that atom alone already exceeds `P_cc`. -/
theorem chartDiagonal_mul_sub_div_le_contractedRowSlack
    (hfloor : ∀ atomIndex : Fin 6, 0 < (chartPointOfDesign design).weight atomIndex
      + chartObjective (chartPointOfDesign design))
    {triple : Finset (Fin 6)} {blockIndex : Fin 6} (hin : blockIndex ∈ triple) :
    (chartPointOfDesign design).chart blockIndex blockIndex
        * ((chartPointOfDesign design).chart blockIndex blockIndex
          - ((chartPointOfDesign design).weight blockIndex
            + chartObjective (chartPointOfDesign design)))
        / ((chartPointOfDesign design).weight blockIndex
          + chartObjective (chartPointOfDesign design))
      ≤ contractedRowSlack design triple blockIndex := by
  classical
  have hsingle : (chartPointOfDesign design).chart blockIndex blockIndex ^ 2
        / ((chartPointOfDesign design).weight blockIndex
          + chartObjective (chartPointOfDesign design))
      ≤ ∑ other ∈ triple, (chartPointOfDesign design).chart other blockIndex ^ 2
        / ((chartPointOfDesign design).weight other
          + chartObjective (chartPointOfDesign design)) :=
    Finset.single_le_sum (f := fun other => (chartPointOfDesign design).chart other blockIndex ^ 2
      / ((chartPointOfDesign design).weight other
        + chartObjective (chartPointOfDesign design)))
      (fun other _ => div_nonneg (sq_nonneg _) (hfloor other).le) hin
  have hb := hfloor blockIndex
  rw [contractedRowSlack]
  have hsplit : (chartPointOfDesign design).chart blockIndex blockIndex
        * ((chartPointOfDesign design).chart blockIndex blockIndex
          - ((chartPointOfDesign design).weight blockIndex
            + chartObjective (chartPointOfDesign design)))
        / ((chartPointOfDesign design).weight blockIndex
          + chartObjective (chartPointOfDesign design))
      = (chartPointOfDesign design).chart blockIndex blockIndex ^ 2
        / ((chartPointOfDesign design).weight blockIndex
          + chartObjective (chartPointOfDesign design))
        - (chartPointOfDesign design).chart blockIndex blockIndex := by
    field_simp
  rw [hsplit]
  linarith

/-! ## 4. The equality criterion -/

/-- Equality in the contracted bound puts the shifted atom in the kernel of the block gap. -/
theorem shiftedBlockSum_mulVec_shiftedAtom_of_contractedRowSlack_eq_zero
    (hfloor : ∀ atomIndex : Fin 6, 0 < (chartPointOfDesign design).weight atomIndex
      + chartObjective (chartPointOfDesign design))
    {triple : Finset (Fin 6)} (hpsd : (shiftedBlockSum design triple - 1).PosSemidef)
    {atomIndex : Fin 6} (hzero : contractedRowSlack design triple atomIndex = 0) :
    shiftedBlockSum design triple *ᵥ shiftedAtom design atomIndex
      = shiftedAtom design atomIndex := by
  have hquad : shiftedAtom design atomIndex
      ⬝ᵥ ((shiftedBlockSum design triple - 1) *ᵥ shiftedAtom design atomIndex) = 0 := by
    rw [dotProduct_shiftedAtom_blockGap_self hfloor, hzero, mul_zero]
  have hker : (shiftedBlockSum design triple - 1) *ᵥ shiftedAtom design atomIndex = 0 := by
    rw [← Matrix.PosSemidef.dotProduct_mulVec_zero_iff hpsd (shiftedAtom design atomIndex),
      star_trivial]
    exact hquad
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hker
  exact hker

/-- The kernel condition kills every cross slack, at every atom of the six. -/
theorem contractedCrossSlack_eq_zero_of_shiftedBlockSum_mulVec
    (hfloor : ∀ atomIndex : Fin 6, 0 < (chartPointOfDesign design).weight atomIndex
      + chartObjective (chartPointOfDesign design))
    {triple : Finset (Fin 6)} {atomIndex : Fin 6}
    (hker : shiftedBlockSum design triple *ᵥ shiftedAtom design atomIndex
      = shiftedAtom design atomIndex) (blockIndex : Fin 6) :
    contractedCrossSlack design triple blockIndex atomIndex = 0 := by
  have hbridge := dotProduct_shiftedAtom_blockGap_shiftedAtom hfloor triple blockIndex atomIndex
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, hker, sub_self, dotProduct_zero] at hbridge
  have hb : (Real.sqrt ((chartPointOfDesign design).weight blockIndex
      + chartObjective (chartPointOfDesign design)))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_ne_zero'.mpr (hfloor blockIndex))
  have hd : (Real.sqrt ((chartPointOfDesign design).weight atomIndex
      + chartObjective (chartPointOfDesign design)))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_ne_zero'.mpr (hfloor atomIndex))
  have h1 := (mul_eq_zero.mp hbridge.symm).resolve_left hb
  exact (mul_eq_zero.mp h1).resolve_left hd

/-- Vanishing cross slacks at the atoms of the block force the kernel condition.  The proof
pairs the gap image with its own expansion: every term of the expansion is a cross slack of the
block, so the squared norm of the image collapses onto minus the row slack, which the Loewner
half keeps nonnegative. -/
theorem shiftedBlockSum_mulVec_shiftedAtom_of_forall_cross_eq_zero
    (hfloor : ∀ atomIndex : Fin 6, 0 < (chartPointOfDesign design).weight atomIndex
      + chartObjective (chartPointOfDesign design))
    {triple : Finset (Fin 6)} (hpsd : (shiftedBlockSum design triple - 1).PosSemidef)
    {atomIndex : Fin 6}
    (hcross : ∀ blockIndex ∈ triple, contractedCrossSlack design triple blockIndex atomIndex = 0) :
    shiftedBlockSum design triple *ᵥ shiftedAtom design atomIndex
      = shiftedAtom design atomIndex := by
  classical
  set image : Fin 3 → ℝ :=
    (shiftedBlockSum design triple - 1) *ᵥ shiftedAtom design atomIndex with himage
  have hexpand : image
      = (∑ other ∈ triple, (shiftedAtom design other ⬝ᵥ shiftedAtom design atomIndex)
          • shiftedAtom design other) - shiftedAtom design atomIndex := by
    rw [himage, Matrix.sub_mulVec, Matrix.one_mulVec, cre_shiftedBlockSum_mulVec]
  have hperp : ∀ other ∈ triple, image ⬝ᵥ shiftedAtom design other = 0 := by
    intro other hin
    have hbridge := dotProduct_shiftedAtom_blockGap_shiftedAtom hfloor triple other atomIndex
    rw [hcross other hin, mul_zero, mul_zero] at hbridge
    rw [dotProduct_comm]
    exact hbridge
  have hself : image ⬝ᵥ shiftedAtom design atomIndex
      = ((chartPointOfDesign design).weight atomIndex
          + chartObjective (chartPointOfDesign design))⁻¹
        * contractedRowSlack design triple atomIndex := by
    rw [dotProduct_comm]
    exact dotProduct_shiftedAtom_blockGap_self hfloor triple atomIndex
  have hnorm : image ⬝ᵥ image = -(image ⬝ᵥ shiftedAtom design atomIndex) := by
    nth_rewrite 2 [hexpand]
    rw [dotProduct_sub, dotProduct_sum]
    have hzero : ∑ other ∈ triple,
        image ⬝ᵥ ((shiftedAtom design other ⬝ᵥ shiftedAtom design atomIndex)
          • shiftedAtom design other) = 0 := by
      refine Finset.sum_eq_zero fun other hin => ?_
      rw [dotProduct_smul, smul_eq_mul, hperp other hin, mul_zero]
    rw [hzero, zero_sub]
  have hgap : 0 ≤ image ⬝ᵥ shiftedAtom design atomIndex := by
    rw [dotProduct_comm]
    exact quadForm_nonneg_of_posSemidef hpsd (shiftedAtom design atomIndex)
  have hnonneg : 0 ≤ image ⬝ᵥ image := dotProduct_self_nonneg image
  have hzeroImage : image = 0 := eq_zero_of_dotProduct_self_eq_zero (by linarith)
  rw [himage, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hzeroImage
  exact hzeroImage

/-- **THE EQUALITY CRITERION, IN THE SHIFTED FRAME.**  The contracted bound is an equality at
`(T, d)` exactly when the shifted block fixes the shifted atom of `d`. -/
theorem contractedRowSlack_eq_zero_iff_shiftedBlockSum_mulVec
    (hfloor : ∀ atomIndex : Fin 6, 0 < (chartPointOfDesign design).weight atomIndex
      + chartObjective (chartPointOfDesign design))
    {triple : Finset (Fin 6)} (hpsd : (shiftedBlockSum design triple - 1).PosSemidef)
    (atomIndex : Fin 6) :
    contractedRowSlack design triple atomIndex = 0
      ↔ shiftedBlockSum design triple *ᵥ shiftedAtom design atomIndex
        = shiftedAtom design atomIndex := by
  refine ⟨shiftedBlockSum_mulVec_shiftedAtom_of_contractedRowSlack_eq_zero hfloor hpsd,
    fun hker => ?_⟩
  have hself := contractedCrossSlack_eq_zero_of_shiftedBlockSum_mulVec hfloor hker atomIndex
  rw [contractedRowSlack_eq_contractedCrossSlack_self]
  exact hself

/-- **THE EQUALITY CRITERION, IN THE CHART ENTRIES.**  The contracted bound is an equality at
`(T, d)` exactly when the three cross slacks of the block vanish.  Both directions, and no
matrix inverse and no square root in the statement. -/
theorem contractedRowSlack_eq_zero_iff_forall_cross
    (hfloor : ∀ atomIndex : Fin 6, 0 < (chartPointOfDesign design).weight atomIndex
      + chartObjective (chartPointOfDesign design))
    {triple : Finset (Fin 6)} (hpsd : (shiftedBlockSum design triple - 1).PosSemidef)
    (atomIndex : Fin 6) :
    contractedRowSlack design triple atomIndex = 0
      ↔ ∀ blockIndex ∈ triple, contractedCrossSlack design triple blockIndex atomIndex = 0 := by
  refine ⟨fun hzero blockIndex _ => ?_, fun hcross => ?_⟩
  · exact contractedCrossSlack_eq_zero_of_shiftedBlockSum_mulVec hfloor
      ((contractedRowSlack_eq_zero_iff_shiftedBlockSum_mulVec hfloor hpsd atomIndex).mp hzero)
      blockIndex
  · exact (contractedRowSlack_eq_zero_iff_shiftedBlockSum_mulVec hfloor hpsd atomIndex).mpr
      (shiftedBlockSum_mulVec_shiftedAtom_of_forall_cross_eq_zero hfloor hpsd hcross)

/-! ## 5. Equality is a tightness of the block -/

/-- **THE SHARE VECTOR.**  The chart column of the atom `d`, restricted to the block and
divided by the level weights.  It is the object the equality case produces. -/
noncomputable def blockShareVec (design : WeightedDesign 6 3) (triple : Finset (Fin 6))
    (atomIndex : Fin 6) : Fin 6 → ℝ :=
  fun blockIndex => if blockIndex ∈ triple then
    (chartPointOfDesign design).chart blockIndex atomIndex
      / ((chartPointOfDesign design).weight blockIndex
        + chartObjective (chartPointOfDesign design)) else 0

/-- The share vector is supported inside the block. -/
theorem blockShareVec_of_notMem (triple : Finset (Fin 6)) (atomIndex : Fin 6)
    {blockIndex : Fin 6} (hnot : blockIndex ∉ triple) :
    blockShareVec design triple atomIndex blockIndex = 0 := by
  rw [blockShareVec]
  simp only [hnot, ↓reduceIte]

/-- **THE TIGHTNESS DEFECT IS THE CROSS SLACK.**  On the block, the defect of the share vector
against the tightness equations of the triple is exactly the cross slack.  No shifted frame and
no square root enters. -/
theorem chart_mulVec_blockShareVec_sub_eq
    (hfloor : ∀ atomIndex : Fin 6, 0 < (chartPointOfDesign design).weight atomIndex
      + chartObjective (chartPointOfDesign design))
    {triple : Finset (Fin 6)} {blockIndex : Fin 6} (hin : blockIndex ∈ triple)
    (atomIndex : Fin 6) :
    ((chartPointOfDesign design).chart *ᵥ blockShareVec design triple atomIndex) blockIndex
        - ((chartPointOfDesign design).weight blockIndex
          + chartObjective (chartPointOfDesign design))
          * blockShareVec design triple atomIndex blockIndex
      = contractedCrossSlack design triple blockIndex atomIndex := by
  classical
  have hsymm : ∀ leftIndex rightIndex : Fin 6,
      (chartPointOfDesign design).chart leftIndex rightIndex
        = (chartPointOfDesign design).chart rightIndex leftIndex := fun leftIndex rightIndex =>
    congrFun (congrFun (chartPointOfDesign design).isSymmetric rightIndex) leftIndex
  have hrow : ((chartPointOfDesign design).chart *ᵥ blockShareVec design triple atomIndex)
        blockIndex
      = ∑ other ∈ triple, (chartPointOfDesign design).chart other blockIndex
        * (chartPointOfDesign design).chart other atomIndex
        / ((chartPointOfDesign design).weight other
          + chartObjective (chartPointOfDesign design)) := by
    rw [Matrix.mulVec, dotProduct]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun other => other ∈ triple)]
    have hin' : (Finset.univ.filter fun other => other ∈ triple) = triple := by
      ext other
      simp
    have hout : ∑ other ∈ Finset.univ.filter fun other => other ∉ triple,
        (chartPointOfDesign design).chart blockIndex other
          * blockShareVec design triple atomIndex other = 0 := by
      refine Finset.sum_eq_zero fun other hmemf => ?_
      rw [blockShareVec_of_notMem triple atomIndex (Finset.mem_filter.mp hmemf).2, mul_zero]
    rw [hin', hout, add_zero]
    refine Finset.sum_congr rfl fun other hmemo => ?_
    rw [blockShareVec]
    simp only [hmemo, ↓reduceIte]
    rw [hsymm blockIndex other]
    ring
  have hdiag : ((chartPointOfDesign design).weight blockIndex
        + chartObjective (chartPointOfDesign design))
      * blockShareVec design triple atomIndex blockIndex
      = (chartPointOfDesign design).chart blockIndex atomIndex := by
    have hne : ((chartPointOfDesign design).weight blockIndex
        + chartObjective (chartPointOfDesign design)) ≠ 0 := (hfloor blockIndex).ne'
    rw [blockShareVec]
    simp only [hin, ↓reduceIte]
    field_simp
  rw [hrow, hdiag, contractedCrossSlack]

/-- **EQUALITY IS A TIGHTNESS.**  The contracted bound is an equality at `(T, d)` exactly when
the share vector obeys the tightness equations of the block. -/
theorem contractedRowSlack_eq_zero_iff_blockShareVec_isTight
    (hfloor : ∀ atomIndex : Fin 6, 0 < (chartPointOfDesign design).weight atomIndex
      + chartObjective (chartPointOfDesign design))
    {triple : Finset (Fin 6)} (hpsd : (shiftedBlockSum design triple - 1).PosSemidef)
    (atomIndex : Fin 6) :
    contractedRowSlack design triple atomIndex = 0
      ↔ ∀ blockIndex ∈ triple,
        ((chartPointOfDesign design).chart *ᵥ blockShareVec design triple atomIndex) blockIndex
          = ((chartPointOfDesign design).weight blockIndex
            + chartObjective (chartPointOfDesign design))
            * blockShareVec design triple atomIndex blockIndex := by
  rw [contractedRowSlack_eq_zero_iff_forall_cross hfloor hpsd atomIndex]
  refine ⟨fun hcross blockIndex hin => ?_, fun htightRow blockIndex hin => ?_⟩
  · have h := chart_mulVec_blockShareVec_sub_eq hfloor hin atomIndex
    rw [hcross blockIndex hin] at h
    linarith
  · rw [← chart_mulVec_blockShareVec_sub_eq hfloor hin atomIndex, htightRow blockIndex hin,
      sub_self]

/-- At equality the share vector is nonzero, because a zero one would make the row slack the
negative chart diagonal. -/
theorem blockShareVec_ne_zero_of_contractedRowSlack_eq_zero
    (hfloor : ∀ atomIndex : Fin 6, 0 < (chartPointOfDesign design).weight atomIndex
      + chartObjective (chartPointOfDesign design))
    {triple : Finset (Fin 6)} {atomIndex : Fin 6}
    (hdiag : 0 < (chartPointOfDesign design).chart atomIndex atomIndex)
    (hzero : contractedRowSlack design triple atomIndex = 0) :
    blockShareVec design triple atomIndex ≠ 0 := by
  classical
  intro hvec
  have hcol : ∀ other ∈ triple, (chartPointOfDesign design).chart other atomIndex = 0 := by
    intro other hin
    have h := congrFun hvec other
    rw [blockShareVec] at h
    simp only [hin, ↓reduceIte] at h
    rw [Pi.zero_apply, div_eq_zero_iff] at h
    exact h.resolve_right (hfloor other).ne'
  have hsum : ∑ other ∈ triple, (chartPointOfDesign design).chart other atomIndex ^ 2
      / ((chartPointOfDesign design).weight other
        + chartObjective (chartPointOfDesign design)) = 0 :=
    Finset.sum_eq_zero fun other hin => by rw [hcol other hin]; simp
  rw [contractedRowSlack, hsum, zero_sub, neg_eq_zero] at hzero
  exact absurd hzero hdiag.ne'

/-- **THE FRAME ROW OF THE ATOM IS THE BLOCK COMBINATION.**  At equality the frame row of `d`
is the combination of the block rows with the share coefficients. -/
theorem transpose_scaledAtomRows_mulVec_blockShareVec_eq
    (hfloor : ∀ atomIndex : Fin 6, 0 < (chartPointOfDesign design).weight atomIndex
      + chartObjective (chartPointOfDesign design))
    {triple : Finset (Fin 6)} {atomIndex : Fin 6}
    (hker : shiftedBlockSum design triple *ᵥ shiftedAtom design atomIndex
      = shiftedAtom design atomIndex) :
    (scaledAtomRows design)ᵀ *ᵥ blockShareVec design triple atomIndex
      = scaledAtomRows design atomIndex := by
  classical
  have hrow := cre_shiftedBlockSum_mulVec (design := design) triple (shiftedAtom design atomIndex)
  rw [hker] at hrow
  have hscale : ∀ other : Fin 6, blockShareVec design triple atomIndex other
      • scaledAtomRows design other
      = if other ∈ triple then
          (Real.sqrt ((chartPointOfDesign design).weight atomIndex
            + chartObjective (chartPointOfDesign design)))
          • ((shiftedAtom design other ⬝ᵥ shiftedAtom design atomIndex)
            • shiftedAtom design other)
        else 0 := by
    intro other
    by_cases hin : other ∈ triple
    · rw [blockShareVec]
      simp only [hin, ↓reduceIte]
      rw [cre_dotProduct_shiftedAtom other atomIndex, shiftedAtom, smul_smul, smul_smul]
      congr 1
      have hother := inv_sqrt_mul_inv_sqrt (hfloor other)
      have hthis : Real.sqrt ((chartPointOfDesign design).weight atomIndex
            + chartObjective (chartPointOfDesign design))
          * (Real.sqrt ((chartPointOfDesign design).weight atomIndex
            + chartObjective (chartPointOfDesign design)))⁻¹ = 1 :=
        mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (hfloor atomIndex))
      linear_combination (-((chartPointOfDesign design).chart other atomIndex
          * Real.sqrt ((chartPointOfDesign design).weight atomIndex
            + chartObjective (chartPointOfDesign design))
          * (Real.sqrt ((chartPointOfDesign design).weight atomIndex
            + chartObjective (chartPointOfDesign design)))⁻¹)) * hother
        + (-((chartPointOfDesign design).chart other atomIndex
          * ((chartPointOfDesign design).weight other
            + chartObjective (chartPointOfDesign design))⁻¹)) * hthis
    · simp only [hin, ↓reduceIte]
      rw [blockShareVec_of_notMem triple atomIndex hin, zero_smul]
  rw [transpose_scaledAtomRows_mulVec, Finset.sum_congr rfl fun other _ => hscale other,
    Finset.sum_ite_mem, Finset.univ_inter, ← Finset.smul_sum, ← hrow, shiftedAtom, smul_smul,
    mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (hfloor atomIndex)), one_smul]

/-! ## 6. Branch one: the parallel reading and the matching law -/

/-- **THE PARALLEL READING.**  When the tight direction of the block is unique up to scale, the
share vector is a multiple of it, so the frame row of `d` is a multiple of the range tight
vector of `T`.  The hypothesis is the corank-one condition on the level block, stated with no
matrix: it is FALSE at the degenerate uniform-weight class of the count-six census, where an
active block carries a two-dimensional kernel. -/
theorem exists_smul_rangeTight_of_contractedRowSlack_eq_zero
    (hfloor : ∀ atomIndex : Fin 6, 0 < (chartPointOfDesign design).weight atomIndex
      + chartObjective (chartPointOfDesign design))
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    {triple : Finset (Fin 6)} (hpsd : (shiftedBlockSum design triple - 1).PosSemidef)
    {atomIndex : Fin 6} (hzero : contractedRowSlack design triple atomIndex = 0)
    (hsimple : ∀ vec : Fin 6 → ℝ, (∀ blockIndex : Fin 6, blockIndex ∉ triple → vec blockIndex = 0)
      → (∀ blockIndex ∈ triple, ((chartPointOfDesign design).chart *ᵥ vec) blockIndex
          = ((chartPointOfDesign design).weight blockIndex
            + chartObjective (chartPointOfDesign design)) * vec blockIndex)
      → ∃ scale : ℝ, vec = scale • tightDir triple) :
    ∃ scale : ℝ, scaledAtomRows design atomIndex
      = scale • ((scaledAtomRows design)ᵀ *ᵥ tightDir triple) := by
  obtain ⟨scale, hscale⟩ := hsimple (blockShareVec design triple atomIndex)
    (fun blockIndex hnot => blockShareVec_of_notMem triple atomIndex hnot)
    ((contractedRowSlack_eq_zero_iff_blockShareVec_isTight hfloor hpsd atomIndex).mp hzero)
  refine ⟨scale, ?_⟩
  rw [← transpose_scaledAtomRows_mulVec_blockShareVec_eq hfloor
    ((contractedRowSlack_eq_zero_iff_shiftedBlockSum_mulVec hfloor hpsd atomIndex).mp hzero),
    hscale, Matrix.mulVec_smul]

/-! ## 7. The matching law -/

/-- A frame row of a crux is nonzero, because every atom is heavy and every weight positive.
The tree already carries `Gtz.SixThreeCrux.scaledAtomRows_ne_zero`
(`Gtz/Wave/LeverageDeterminant.lean:403`) under the whole multiplier package, which this module
does not import, so this two-line form stays private here. -/
private theorem cre_scaledAtomRows_ne_zero (crux : SixThreeCrux) (atomIndex : Fin 6) :
    scaledAtomRows crux.design atomIndex ≠ 0 := by
  rw [scaledAtomRows_row]
  refine smul_ne_zero ?_ (atom_ne_zero_of_allHeavy crux.isAllHeavy atomIndex)
  exact Real.sqrt_ne_zero'.mpr (crux.design.weight_pos atomIndex)

/-- **AT MOST ONE ATOM PER BLOCK.**  Two frame rows parallel to one range tight vector are
parallel to each other, and a crux has no parallel pair of atoms. -/
theorem SixThreeCrux.false_of_two_scaledAtomRows_smul (crux : SixThreeCrux)
    {leftIndex rightIndex : Fin 6} (hne : leftIndex ≠ rightIndex) {target : Fin 3 → ℝ}
    {leftScale rightScale : ℝ}
    (hleft : scaledAtomRows crux.design leftIndex = leftScale • target)
    (hright : scaledAtomRows crux.design rightIndex = rightScale • target) : False := by
  have hleftNe := cre_scaledAtomRows_ne_zero crux leftIndex
  have hscaleNe : leftScale ≠ 0 := by
    intro hzero
    rw [hzero, zero_smul] at hleft
    exact hleftNe hleft
  have htarget : target = leftScale⁻¹ • scaledAtomRows crux.design leftIndex := by
    rw [hleft, smul_smul, inv_mul_cancel₀ hscaleNe, one_smul]
  have hpar : scaledAtomRows crux.design rightIndex
      = (rightScale * leftScale⁻¹) • scaledAtomRows crux.design leftIndex := by
    rw [hright, htarget, smul_smul]
  rw [scaledAtomRows_row, scaledAtomRows_row, smul_smul] at hpar
  have hrootNe : Real.sqrt (crux.design.weight rightIndex) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (crux.design.weight_pos rightIndex)
  have hatom : crux.design.atom rightIndex
      = ((Real.sqrt (crux.design.weight rightIndex))⁻¹
        * (rightScale * leftScale⁻¹ * Real.sqrt (crux.design.weight leftIndex)))
        • crux.design.atom leftIndex := by
    rw [← smul_smul, ← hpar, smul_smul, inv_mul_cancel₀ hrootNe, one_smul]
  exact crux.false_of_atom_eq_smul hne.symm hatom

/-- **NO TWO RANGE TIGHT VECTORS ARE PARALLEL** at a count-six crux.  Two proportional tight
vectors make two proportional rows of the share matrix `R[T, c] = (P y_T)_c² / w_c`, so `R` is
singular, while the landed share-flat exclusion says its right kernel is trivial and the square
matrix is a unit.  The left-kernel step mirrors the one inside
`Gtz.SixThreeCrux.card_filter_pos_le_three_of_perp`, which is not factored out there. -/
theorem SixThreeCrux.rangeTight_not_parallel_of_card_eq_six (crux : SixThreeCrux)
    (hsix : (chartArgmaxFamily (chartPointOfDesign crux.design)).card = 6)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)} {multiplier : Finset (Fin 6) → ℝ}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hannihilator : ∀ direction : Fin 6 → ℝ, (∑ atomIndex : Fin 6, direction atomIndex = 0) →
      (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        ∑ atomIndex : Fin 6, direction atomIndex * tightDir triple atomIndex ^ 2 = 0) →
      direction = 0)
    (hnonneg : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      0 ≤ multiplier triple)
    (hmulSum : ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      multiplier triple = 1)
    {leftTriple rightTriple : Finset (Fin 6)}
    (hleft : leftTriple ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    (hright : rightTriple ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    (hne : leftTriple ≠ rightTriple) {scale : ℝ}
    (hpar : (scaledAtomRows crux.design)ᵀ *ᵥ tightDir leftTriple
      = scale • ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir rightTriple)) : False := by
  classical
  -- the chart columns of the two tight directions are proportional
  have hcol : ∀ atomIndex : Fin 6,
      ((chartPointOfDesign crux.design).chart *ᵥ tightDir leftTriple) atomIndex
        = scale * ((chartPointOfDesign crux.design).chart *ᵥ tightDir rightTriple) atomIndex := by
    intro atomIndex
    rw [chart_mulVec_eq_row_dotProduct, chart_mulVec_eq_row_dotProduct, hpar, dotProduct_smul,
      smul_eq_mul]
  -- the share matrix on an enumeration of the six active triples
  have hcardFam : Fintype.card ↥(chartArgmaxFamily (chartPointOfDesign crux.design)) = 6 := by
    rw [Fintype.card_coe]
    exact hsix
  obtain ⟨enum, -⟩ : ∃ enum : ↥(chartArgmaxFamily (chartPointOfDesign crux.design)) ≃ Fin 6,
      True := ⟨Fintype.equivFinOfCardEq hcardFam, trivial⟩
  obtain ⟨share, hshare⟩ : ∃ share : Matrix (Fin 6) (Fin 6) ℝ,
      share = Matrix.of fun rowIndex atomIndex =>
        ((chartPointOfDesign crux.design).chart *ᵥ tightDir (enum.symm rowIndex).1) atomIndex ^ 2
          / (crux.design.weight atomIndex + chartObjective (chartPointOfDesign crux.design)) :=
    ⟨_, rfl⟩
  have hrightKernel : ∀ dt : Fin 6 → ℝ, share *ᵥ dt = 0 → dt = 0 := by
    intro dt hdt
    refine crux.shareFlat_eq_zero_of_card_eq_six hsix htight hassembly hannihilator hnonneg
      hmulSum dt ?_
    intro triple hmem
    have hi : ∑ atomIndex, share (enum ⟨triple, hmem⟩) atomIndex * dt atomIndex = 0 :=
      congrFun hdt (enum ⟨triple, hmem⟩)
    simp only [hshare, Matrix.of_apply, Equiv.symm_apply_apply] at hi
    rw [← hi]
    exact Finset.sum_congr rfl fun atomIndex _ => by ring
  have hunit : IsUnit share :=
    Matrix.mulVec_injective_iff_isUnit.mp fun x y hxy =>
      sub_eq_zero.mp (hrightKernel (x - y) (by rw [Matrix.mulVec_sub, hxy, sub_self]))
  have hleftInj : Function.Injective share.vecMul := Matrix.vecMul_injective_iff_isUnit.mpr hunit
  -- the dependency between the two rows
  set leftIdx : Fin 6 := enum ⟨leftTriple, hleft⟩ with hleftIdx
  set rightIdx : Fin 6 := enum ⟨rightTriple, hright⟩ with hrightIdx
  have hidxNe : leftIdx ≠ rightIdx := by
    intro heq
    exact hne (congrArg Subtype.val (enum.injective heq))
  obtain ⟨combo, hcombo⟩ : ∃ combo : Fin 6 → ℝ, combo
      = fun index => if index = leftIdx then (1 : ℝ)
        else if index = rightIdx then -(scale ^ 2) else 0 := ⟨_, rfl⟩
  have hcomboLeft : combo leftIdx = 1 := by rw [hcombo]; simp
  have hcomboRight : combo rightIdx = -(scale ^ 2) := by
    have hswap : ¬ (rightIdx = leftIdx) := hidxNe.symm
    rw [hcombo]
    simp [hswap]
  have hcomboZero : ∀ index : Fin 6, index ≠ leftIdx → index ≠ rightIdx → combo index = 0 := by
    intro index hl hr
    rw [hcombo]
    simp [hl, hr]
  have hrowLeft : ∀ atomIndex : Fin 6, share leftIdx atomIndex
      = scale ^ 2 * share rightIdx atomIndex := by
    intro atomIndex
    rw [hshare]
    simp only [Matrix.of_apply, hleftIdx, hrightIdx, Equiv.symm_apply_apply]
    rw [hcol atomIndex, mul_pow]
    ring
  have hvanish : combo ᵥ* share = 0 := by
    funext atomIndex
    show ∑ index, combo index * share index atomIndex = 0
    rw [Fintype.sum_eq_add leftIdx rightIdx hidxNe
      (fun index hpair => by rw [hcomboZero index hpair.1 hpair.2, zero_mul]), hcomboLeft,
      hcomboRight, hrowLeft atomIndex]
    ring
  have hzero := hleftInj (show combo ᵥ* share = (0 : Fin 6 → ℝ) ᵥ* share by
    rw [hvanish, Matrix.zero_vecMul])
  have hone : (1 : ℝ) = 0 := by rw [← hcomboLeft, hzero]; rfl
  exact one_ne_zero hone

/-- **AT MOST ONE ATOM PER BLOCK, ON THE EQUALITY LOCUS.**  Under the corank-one hypothesis at
the block, two atoms outside it cannot both meet the contracted bound. -/
theorem SixThreeCrux.false_of_two_atoms_contractedRowSlack_eq_zero (crux : SixThreeCrux)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    {triple : Finset (Fin 6)}
    (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    (hsimple : ∀ vec : Fin 6 → ℝ, (∀ blockIndex : Fin 6, blockIndex ∉ triple → vec blockIndex = 0)
      → (∀ blockIndex ∈ triple,
          ((chartPointOfDesign crux.design).chart *ᵥ vec) blockIndex
            = ((chartPointOfDesign crux.design).weight blockIndex
              + chartObjective (chartPointOfDesign crux.design)) * vec blockIndex)
      → ∃ scale : ℝ, vec = scale • tightDir triple)
    {leftIndex rightIndex : Fin 6} (hne : leftIndex ≠ rightIndex)
    (hleft : contractedRowSlack crux.design triple leftIndex = 0)
    (hright : contractedRowSlack crux.design triple rightIndex = 0) : False := by
  have hfloor := crux.weight_add_value_pos_of_tightDir htight
  have hpsd := crux.posSemidef_shiftedBlockSum_sub_one_of_mem htight hmem
  obtain ⟨leftScale, hleftEq⟩ :=
    exists_smul_rangeTight_of_contractedRowSlack_eq_zero hfloor hpsd hleft hsimple
  obtain ⟨rightScale, hrightEq⟩ :=
    exists_smul_rangeTight_of_contractedRowSlack_eq_zero hfloor hpsd hright hsimple
  exact crux.false_of_two_scaledAtomRows_smul hne hleftEq hrightEq

/-! ## 8. Branch one: the level bound at an equality instance -/

/-- The chart pairing of two probes is the frame pairing of their two range images. -/
private theorem cre_dotProduct_chart_mulVec (probe vec : Fin 6 → ℝ) :
    probe ⬝ᵥ ((chartPointOfDesign design).chart *ᵥ vec)
      = ((scaledAtomRows design)ᵀ *ᵥ probe) ⬝ᵥ ((scaledAtomRows design)ᵀ *ᵥ vec) := by
  classical
  rw [transpose_scaledAtomRows_mulVec probe, sum_dotProduct]
  simp only [smul_dotProduct, smul_eq_mul]
  rw [dotProduct]
  exact Finset.sum_congr rfl fun atomIndex _ => by
    rw [chart_mulVec_eq_row_dotProduct design vec atomIndex]

/-- The chart column of a probe has squared norm the squared norm of its range image. -/
private theorem cre_chartColumn_normSq (vec : Fin 6 → ℝ) :
    ((chartPointOfDesign design).chart *ᵥ vec) ⬝ᵥ ((chartPointOfDesign design).chart *ᵥ vec)
      = ((scaledAtomRows design)ᵀ *ᵥ vec) ⬝ᵥ ((scaledAtomRows design)ᵀ *ᵥ vec) := by
  rw [cre_dotProduct_chart_mulVec ((chartPointOfDesign design).chart *ᵥ vec) vec]
  have hidem : (scaledAtomRows design)ᵀ *ᵥ ((chartPointOfDesign design).chart *ᵥ vec)
      = (scaledAtomRows design)ᵀ *ᵥ vec := by
    show (scaledAtomRows design)ᵀ
        *ᵥ ((scaledAtomRows design * (scaledAtomRows design)ᵀ) *ᵥ vec) = _
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, transpose_mul_scaledAtomRows, Matrix.one_mul]
  rw [hidem]

/-- The chart diagonal of an atom whose frame row is a multiple of a target. -/
private theorem cre_chartDiagonal_of_par {atomIndex : Fin 6} {target : Fin 3 → ℝ} {scale : ℝ}
    (hpar : scaledAtomRows design atomIndex = scale • target) :
    (chartPointOfDesign design).chart atomIndex atomIndex = scale ^ 2 * (target ⬝ᵥ target) := by
  rw [cre_chart_apply_eq_dotProduct, hpar, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    smul_eq_mul]
  ring

/-- **THE LEVEL BOUND ON THE EQUALITY LOCUS.**  At an equality instance whose block has a
one-dimensional kernel, the chart diagonal of the atom and the range fraction of the block add
to at most one.

The proof is three exact facts and one Cauchy-Schwarz.  The chart column of the tight direction
has squared norm the range fraction `s`, it equals `w_c y_c` on the block, and at the atom `d`
it equals `scale · s` while `P_dd = scale² s`.  So `s ≥ s² + P_dd s`, and `s` is positive
because `P_dd` is. -/
theorem SixThreeCrux.chartDiagonal_add_rangeTight_normSq_le_one (crux : SixThreeCrux)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    {triple : Finset (Fin 6)}
    (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    {atomIndex : Fin 6} (hnot : atomIndex ∉ triple) {scale : ℝ}
    (hpar : scaledAtomRows crux.design atomIndex
      = scale • ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple)) :
    (chartPointOfDesign crux.design).chart atomIndex atomIndex
        + ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple)
          ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple)
      ≤ 1 := by
  classical
  -- the chart column at the atom, and the chart diagonal
  have hcolAtom : ((chartPointOfDesign crux.design).chart *ᵥ tightDir triple) atomIndex
      = scale * (((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple)
        ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple)) := by
    rw [chart_mulVec_eq_row_dotProduct, hpar, smul_dotProduct, smul_eq_mul]
  have hdiagAtom : (chartPointOfDesign crux.design).chart atomIndex atomIndex
      = scale ^ 2 * (((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple)
        ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple)) :=
    cre_chartDiagonal_of_par hpar
  -- the Parseval of the chart column, and the mixed pairing
  have hbridge : tightDir triple ⬝ᵥ ((chartPointOfDesign crux.design).chart *ᵥ tightDir triple)
      = ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple)
        ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple) :=
    cre_dotProduct_chart_mulVec (tightDir triple) (tightDir triple)
  have hparseval : ∑ index : Fin 6,
      ((chartPointOfDesign crux.design).chart *ᵥ tightDir triple) index ^ 2
      = ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple)
        ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple) := by
    rw [← dotProduct_self_eq_sum_sq]
    exact cre_chartColumn_normSq (tightDir triple)
  -- the column on the block and off it
  have hblock : ∀ index ∈ triple,
      ((chartPointOfDesign crux.design).chart *ᵥ tightDir triple) index
        = ((chartPointOfDesign crux.design).weight index
          + chartObjective (chartPointOfDesign crux.design)) * tightDir triple index :=
    fun index hin => chart_mulVec_tightDir_apply_of_mem (chartPointOfDesign crux.design)
      htight hmem hin
  have hoff : ∀ index : Fin 6, index ∉ triple → tightDir triple index = 0 :=
    fun index hout => (htight triple hmem).hasSupport index hout
  -- Cauchy-Schwarz between the tight direction and the weighted tight direction
  have hmixed : tightDir triple ⬝ᵥ (fun index => ((chartPointOfDesign crux.design).weight index
      + chartObjective (chartPointOfDesign crux.design)) * tightDir triple index)
      = ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple)
        ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple) := by
    rw [← hbridge, dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun index _ => ?_
    by_cases hin : index ∈ triple
    · rw [hblock index hin]
    · rw [hoff index hin, zero_mul, zero_mul]
  have hsquare : (fun index => ((chartPointOfDesign crux.design).weight index
      + chartObjective (chartPointOfDesign crux.design)) * tightDir triple index)
      ⬝ᵥ (fun index => ((chartPointOfDesign crux.design).weight index
        + chartObjective (chartPointOfDesign crux.design)) * tightDir triple index)
      = ∑ index ∈ triple,
        ((chartPointOfDesign crux.design).chart *ᵥ tightDir triple) index ^ 2 := by
    rw [dotProduct,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun index => index ∈ triple)]
    have hin' : (Finset.univ.filter fun index => index ∈ triple) = triple := by
      ext index
      simp
    have houtZero : ∑ index ∈ Finset.univ.filter fun index => index ∉ triple,
        (((chartPointOfDesign crux.design).weight index
          + chartObjective (chartPointOfDesign crux.design)) * tightDir triple index)
          * (((chartPointOfDesign crux.design).weight index
            + chartObjective (chartPointOfDesign crux.design)) * tightDir triple index) = 0 := by
      refine Finset.sum_eq_zero fun index hmemf => ?_
      rw [hoff index (Finset.mem_filter.mp hmemf).2, mul_zero, mul_zero]
    rw [hin', houtZero, add_zero]
    exact Finset.sum_congr rfl fun index hin => by rw [hblock index hin, sq]
  have hcs := dotProduct_sq_le_mul (tightDir triple) (fun index =>
    ((chartPointOfDesign crux.design).weight index
      + chartObjective (chartPointOfDesign crux.design)) * tightDir triple index)
  rw [hmixed, hsquare, (htight triple hmem).isUnit, one_mul] at hcs
  -- the off-block part dominates the term of the atom
  have hsplit : ∑ index : Fin 6,
        ((chartPointOfDesign crux.design).chart *ᵥ tightDir triple) index ^ 2
      = ∑ index ∈ triple, ((chartPointOfDesign crux.design).chart *ᵥ tightDir triple) index ^ 2
        + ∑ index ∈ Finset.univ \ triple,
          ((chartPointOfDesign crux.design).chart *ᵥ tightDir triple) index ^ 2 := by
    rw [← Finset.sum_sdiff (Finset.subset_univ triple)]
    ring
  have hatomTerm : ((chartPointOfDesign crux.design).chart *ᵥ tightDir triple) atomIndex ^ 2
      ≤ ∑ index ∈ Finset.univ \ triple,
        ((chartPointOfDesign crux.design).chart *ᵥ tightDir triple) index ^ 2 :=
    Finset.single_le_sum
      (f := fun index => ((chartPointOfDesign crux.design).chart *ᵥ tightDir triple) index ^ 2)
      (fun index _ => sq_nonneg _) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ atomIndex, hnot⟩)
  -- the range fraction is positive
  have hdiagPos : 0 < (chartPointOfDesign crux.design).chart atomIndex atomIndex :=
    lt_of_le_of_lt (crux.weight_add_value_pos_of_tightDir htight atomIndex).le
      (crux.levelWeight_lt_chart_diagonal atomIndex)
  have hfracPos : 0 < ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple)
      ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple) := by
    by_contra hle
    push Not at hle
    have hnp : (chartPointOfDesign crux.design).chart atomIndex atomIndex ≤ 0 := by
      rw [hdiagAtom]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg scale) hle
    linarith
  have hatomSq : ((chartPointOfDesign crux.design).chart *ᵥ tightDir triple) atomIndex ^ 2
      = (chartPointOfDesign crux.design).chart atomIndex atomIndex
        * (((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple)
          ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple)) := by
    rw [hcolAtom, hdiagAtom]
    ring
  rw [hatomSq] at hatomTerm
  nlinarith [hcs, hatomTerm, hsplit, hparseval, hfracPos]

/-! ## 9. The dichotomy at a crux -/

/-- The row slack of a crux is nonnegative, at every active triple and every atom.  This is the
landed contracted bound, read through the symmetry of the chart. -/
theorem SixThreeCrux.contractedRowSlack_nonneg (crux : SixThreeCrux)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    {triple : Finset (Fin 6)}
    (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    (atomIndex : Fin 6) : 0 ≤ contractedRowSlack crux.design triple atomIndex := by
  have hbound := crux.chartDiagonal_le_sum_sq_div_levelWeight htight hmem atomIndex
  have hsymm : ∀ blockIndex : Fin 6,
      (chartPointOfDesign crux.design).chart atomIndex blockIndex
        = (chartPointOfDesign crux.design).chart blockIndex atomIndex := fun blockIndex =>
    congrFun (congrFun (chartPointOfDesign crux.design).isSymmetric blockIndex) atomIndex
  rw [Finset.sum_congr rfl fun blockIndex (_ : blockIndex ∈ triple) => by
    rw [hsymm blockIndex]] at hbound
  rw [contractedRowSlack, sub_nonneg]
  exact hbound

/-- **THE IN-BLOCK ROW SLACK IS STRICTLY POSITIVE** at a crux, because the level weight is
below the chart diagonal.  This is what makes the margin a genuine certificate. -/
theorem SixThreeCrux.contractedRowSlack_pos_of_mem (crux : SixThreeCrux)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    {triple : Finset (Fin 6)} {blockIndex : Fin 6} (hin : blockIndex ∈ triple) :
    0 < contractedRowSlack crux.design triple blockIndex := by
  have hfloor := crux.weight_add_value_pos_of_tightDir htight
  have hfloorBlock := hfloor blockIndex
  have hgrow := crux.levelWeight_lt_chart_diagonal blockIndex
  have hdiagPos : 0 < (chartPointOfDesign crux.design).chart blockIndex blockIndex := by
    linarith
  have hbound := chartDiagonal_mul_sub_div_le_contractedRowSlack hfloor hin
  have hpos : 0 < (chartPointOfDesign crux.design).chart blockIndex blockIndex
      * ((chartPointOfDesign crux.design).chart blockIndex blockIndex
        - ((chartPointOfDesign crux.design).weight blockIndex
          + chartObjective (chartPointOfDesign crux.design)))
      / ((chartPointOfDesign crux.design).weight blockIndex
        + chartObjective (chartPointOfDesign crux.design)) :=
    div_pos (mul_pos hdiagPos (by linarith)) hfloorBlock
  linarith

/-- **THE MARGIN.**  Off the equality locus the row slack is bounded below by the squared cross
slack over the in-block row slack, at every atom of the block.  The bound is inverse-free once
the two positive denominators are cleared, and it vanishes exactly at equality. -/
theorem SixThreeCrux.contractedCrossSlack_sq_div_le_contractedRowSlack (crux : SixThreeCrux)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    {triple : Finset (Fin 6)}
    (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    {blockIndex : Fin 6} (hin : blockIndex ∈ triple) (atomIndex : Fin 6) :
    contractedCrossSlack crux.design triple blockIndex atomIndex ^ 2
        / contractedRowSlack crux.design triple blockIndex
      ≤ contractedRowSlack crux.design triple atomIndex := by
  have hfloor := crux.weight_add_value_pos_of_tightDir htight
  have hpsd := crux.posSemidef_shiftedBlockSum_sub_one_of_mem htight hmem
  have hblockPos := crux.contractedRowSlack_pos_of_mem htight hin
  rw [div_le_iff₀ hblockPos]
  have hcs := contractedCrossSlack_sq_le_mul hfloor hpsd blockIndex atomIndex
  linarith [hcs]

/-- **THE DICHOTOMY.**  At every active triple of a crux and every atom, either the shifted
atom sits in the kernel of the block gap and every cross slack vanishes, or the row slack is
strictly positive and some cross slack is nonzero. -/
theorem SixThreeCrux.contractedRow_dichotomy (crux : SixThreeCrux)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    {triple : Finset (Fin 6)}
    (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    (atomIndex : Fin 6) :
    (shiftedBlockSum crux.design triple *ᵥ shiftedAtom crux.design atomIndex
          = shiftedAtom crux.design atomIndex
        ∧ ∀ blockIndex : Fin 6,
          contractedCrossSlack crux.design triple blockIndex atomIndex = 0)
      ∨ (0 < contractedRowSlack crux.design triple atomIndex
        ∧ ∃ blockIndex ∈ triple,
          contractedCrossSlack crux.design triple blockIndex atomIndex ≠ 0) := by
  classical
  have hfloor := crux.weight_add_value_pos_of_tightDir htight
  have hpsd := crux.posSemidef_shiftedBlockSum_sub_one_of_mem htight hmem
  by_cases hzero : contractedRowSlack crux.design triple atomIndex = 0
  · refine Or.inl ⟨?_, ?_⟩
    · exact (contractedRowSlack_eq_zero_iff_shiftedBlockSum_mulVec hfloor hpsd atomIndex).mp hzero
    · intro blockIndex
      exact contractedCrossSlack_eq_zero_of_shiftedBlockSum_mulVec hfloor
        ((contractedRowSlack_eq_zero_iff_shiftedBlockSum_mulVec hfloor hpsd atomIndex).mp hzero)
        blockIndex
  · refine Or.inr ⟨lt_of_le_of_ne (crux.contractedRowSlack_nonneg htight hmem atomIndex)
      (Ne.symm hzero), ?_⟩
    by_contra hnone
    push Not at hnone
    exact hzero ((contractedRowSlack_eq_zero_iff_forall_cross hfloor hpsd atomIndex).mpr hnone)

/-- **AT MOST ONE BLOCK PER ATOM, ON THE EQUALITY LOCUS.**  Under the corank-one hypothesis at
both blocks, two active triples cannot both meet the contracted bound at one atom outside them:
their range tight vectors would be parallel, and the nonsingular share matrix forbids that. -/
theorem SixThreeCrux.false_of_two_blocks_contractedRowSlack_eq_zero (crux : SixThreeCrux)
    (hsix : (chartArgmaxFamily (chartPointOfDesign crux.design)).card = 6)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)} {multiplier : Finset (Fin 6) → ℝ}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hannihilator : ∀ direction : Fin 6 → ℝ, (∑ atomIndex : Fin 6, direction atomIndex = 0) →
      (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        ∑ atomIndex : Fin 6, direction atomIndex * tightDir triple atomIndex ^ 2 = 0) →
      direction = 0)
    (hnonneg : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      0 ≤ multiplier triple)
    (hmulSum : ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      multiplier triple = 1)
    {leftTriple rightTriple : Finset (Fin 6)}
    (hleft : leftTriple ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    (hright : rightTriple ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    (hne : leftTriple ≠ rightTriple) {atomIndex : Fin 6}
    (hsimpleLeft : ∀ vec : Fin 6 → ℝ,
      (∀ blockIndex : Fin 6, blockIndex ∉ leftTriple → vec blockIndex = 0)
      → (∀ blockIndex ∈ leftTriple,
          ((chartPointOfDesign crux.design).chart *ᵥ vec) blockIndex
            = ((chartPointOfDesign crux.design).weight blockIndex
              + chartObjective (chartPointOfDesign crux.design)) * vec blockIndex)
      → ∃ scale : ℝ, vec = scale • tightDir leftTriple)
    (hsimpleRight : ∀ vec : Fin 6 → ℝ,
      (∀ blockIndex : Fin 6, blockIndex ∉ rightTriple → vec blockIndex = 0)
      → (∀ blockIndex ∈ rightTriple,
          ((chartPointOfDesign crux.design).chart *ᵥ vec) blockIndex
            = ((chartPointOfDesign crux.design).weight blockIndex
              + chartObjective (chartPointOfDesign crux.design)) * vec blockIndex)
      → ∃ scale : ℝ, vec = scale • tightDir rightTriple)
    (hzeroLeft : contractedRowSlack crux.design leftTriple atomIndex = 0)
    (hzeroRight : contractedRowSlack crux.design rightTriple atomIndex = 0) : False := by
  have hfloor := crux.weight_add_value_pos_of_tightDir htight
  obtain ⟨leftScale, hleftEq⟩ := exists_smul_rangeTight_of_contractedRowSlack_eq_zero hfloor
    (crux.posSemidef_shiftedBlockSum_sub_one_of_mem htight hleft) hzeroLeft hsimpleLeft
  obtain ⟨rightScale, hrightEq⟩ := exists_smul_rangeTight_of_contractedRowSlack_eq_zero hfloor
    (crux.posSemidef_shiftedBlockSum_sub_one_of_mem htight hright) hzeroRight hsimpleRight
  have hrowNe := cre_scaledAtomRows_ne_zero crux atomIndex
  have hleftScaleNe : leftScale ≠ 0 := by
    intro hzero
    rw [hzero, zero_smul] at hleftEq
    exact hrowNe hleftEq
  have hpar : (scaledAtomRows crux.design)ᵀ *ᵥ tightDir leftTriple
      = (rightScale * leftScale⁻¹) • ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir rightTriple) := by
    rw [mul_comm, ← smul_smul, ← hrightEq, hleftEq, smul_smul, inv_mul_cancel₀ hleftScaleNe,
      one_smul]
  exact crux.rangeTight_not_parallel_of_card_eq_six hsix htight hassembly hannihilator hnonneg
    hmulSum hleft hright hne hpar

/-! ## 10. Branch one: the multiplier bound at an equality instance -/

/-- **THE MULTIPLIER BOUND ON THE EQUALITY LOCUS.**  At an equality instance whose block has a
one-dimensional kernel,

    6 μ_T |a_T|² P_dd  ≤  w_d (1 - w_d) .

The row law of the stationary datum, read at the atom `d` and paired with the tight vector of
`T`, says that the blocks through `d` carry the fraction `w_d` of the assembly reading of `a_T`.
The block `T` itself misses `d`, so its own term sits inside the complementary fraction
`1 - w_d`, and the sphere turns the assembly reading into `1/6`.  Measured at the two equality
instances of the population, the slack is `0.0637` and `0.0668` against a right side of about
`0.09`. -/
theorem SixThreeCrux.six_mul_multiplier_mul_rangeTight_normSq_mul_chartDiagonal_le
    (crux : SixThreeCrux)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)} {multiplier : Finset (Fin 6) → ℝ}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hcommute : (chartPointOfDesign crux.design).chart
        * chartAssemblyMatrix (chartArgmaxFamily (chartPointOfDesign crux.design))
          multiplier tightDir
      = chartAssemblyMatrix (chartArgmaxFamily (chartPointOfDesign crux.design))
          multiplier tightDir * (chartPointOfDesign crux.design).chart)
    (hnonneg : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      0 ≤ multiplier triple)
    {block : Finset (Fin 6)}
    (hmem : block ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    {atomIndex : Fin 6} (hnot : atomIndex ∉ block) {scale : ℝ}
    (hpar : scaledAtomRows crux.design atomIndex
      = scale • ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir block)) :
    6 * multiplier block
        * (((scaledAtomRows crux.design)ᵀ *ᵥ tightDir block)
          ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir block))
        * (chartPointOfDesign crux.design).chart atomIndex atomIndex
      ≤ ((chartPointOfDesign crux.design).weight atomIndex
          + chartObjective (chartPointOfDesign crux.design))
        * (1 - ((chartPointOfDesign crux.design).weight atomIndex
          + chartObjective (chartPointOfDesign crux.design))) := by
  classical
  have hfloor := crux.weight_add_value_pos_of_tightDir htight
  have hwd := hfloor atomIndex
  -- the shifted atom is a multiple of the range tight vector
  have hscaleNe : scale ≠ 0 := by
    intro hzero
    rw [hzero, zero_smul] at hpar
    exact cre_scaledAtomRows_ne_zero crux atomIndex hpar
  have hrootNe : Real.sqrt ((chartPointOfDesign crux.design).weight atomIndex
      + chartObjective (chartPointOfDesign crux.design)) ≠ 0 := Real.sqrt_ne_zero'.mpr hwd
  have hkappaNe : (Real.sqrt ((chartPointOfDesign crux.design).weight atomIndex
      + chartObjective (chartPointOfDesign crux.design)))⁻¹ * scale ≠ 0 :=
    mul_ne_zero (inv_ne_zero hrootNe) hscaleNe
  have hshift : shiftedAtom crux.design atomIndex
      = ((Real.sqrt ((chartPointOfDesign crux.design).weight atomIndex
        + chartObjective (chartPointOfDesign crux.design)))⁻¹ * scale)
        • ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir block) := by
    rw [shiftedAtom, hpar, smul_smul]
  -- the sphere, at the multiple
  have hsphere := dotProduct_shiftedAtom_dyadAssembly htight hassembly hcommute hwd
  rw [hshift, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    smul_eq_mul] at hsphere
  -- the row law, paired with the range tight vector
  have hrow := sum_ite_smul_rangeTight_eq_smul_dyadAssembly_mulVec_shiftedAtom
    (design := crux.design) (family := chartArgmaxFamily (chartPointOfDesign crux.design))
    (multiplier := multiplier) (tightDir := tightDir) htight hcommute atomIndex
  have hpaired : (∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        (if atomIndex ∈ triple then
            multiplier triple * (((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple)
              ⬝ᵥ shiftedAtom crux.design atomIndex) else 0)
          • ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple))
        ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir block)
      = (((chartPointOfDesign crux.design).weight atomIndex
          + chartObjective (chartPointOfDesign crux.design))
        • (dyadAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
            (fun triple => (scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple)
          *ᵥ shiftedAtom crux.design atomIndex))
        ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir block) := by
    rw [hrow]
  rw [sum_dotProduct, smul_dotProduct, smul_eq_mul] at hpaired
  -- both sides carry the factor kappa
  have hleftTerm : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      ((if atomIndex ∈ triple then
            multiplier triple * (((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple)
              ⬝ᵥ shiftedAtom crux.design atomIndex) else 0)
          • ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple))
          ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir block)
      = ((Real.sqrt ((chartPointOfDesign crux.design).weight atomIndex
          + chartObjective (chartPointOfDesign crux.design)))⁻¹ * scale)
        * (if atomIndex ∈ triple then multiplier triple
            * (((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple)
              ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir block)) ^ 2 else 0) := by
    intro triple _
    rw [smul_dotProduct, smul_eq_mul, hshift, dotProduct_smul, smul_eq_mul]
    by_cases hin : atomIndex ∈ triple
    · simp only [hin, ↓reduceIte]
      ring
    · simp only [hin, ↓reduceIte]
      ring
  rw [Finset.sum_congr rfl hleftTerm, ← Finset.mul_sum] at hpaired
  have hrightTerm : (dyadAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
        (fun triple => (scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple)
        *ᵥ shiftedAtom crux.design atomIndex)
        ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir block)
      = ((Real.sqrt ((chartPointOfDesign crux.design).weight atomIndex
          + chartObjective (chartPointOfDesign crux.design)))⁻¹ * scale)
        * (((scaledAtomRows crux.design)ᵀ *ᵥ tightDir block)
          ⬝ᵥ (dyadAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
            (fun triple => (scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple)
            *ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir block))) := by
    rw [hshift, Matrix.mulVec_smul, smul_dotProduct, smul_eq_mul, dotProduct_comm]
  rw [hrightTerm] at hpaired
  -- cancel the factor
  have hcancel : ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        (if atomIndex ∈ triple then multiplier triple
          * (((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple)
            ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir block)) ^ 2 else 0)
      = ((chartPointOfDesign crux.design).weight atomIndex
          + chartObjective (chartPointOfDesign crux.design))
        * (((scaledAtomRows crux.design)ᵀ *ᵥ tightDir block)
          ⬝ᵥ (dyadAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
            (fun triple => (scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple)
            *ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir block))) := by
    have hmulLeft := mul_left_cancel₀ hkappaNe (by linarith [hpaired] :
      ((Real.sqrt ((chartPointOfDesign crux.design).weight atomIndex
          + chartObjective (chartPointOfDesign crux.design)))⁻¹ * scale)
        * (∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
          (if atomIndex ∈ triple then multiplier triple
            * (((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple)
              ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir block)) ^ 2 else 0))
      = ((Real.sqrt ((chartPointOfDesign crux.design).weight atomIndex
          + chartObjective (chartPointOfDesign crux.design)))⁻¹ * scale)
        * (((chartPointOfDesign crux.design).weight atomIndex
            + chartObjective (chartPointOfDesign crux.design))
          * (((scaledAtomRows crux.design)ᵀ *ᵥ tightDir block)
            ⬝ᵥ (dyadAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
              (fun triple => (scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple)
              *ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir block)))))
    exact hmulLeft
  -- the complementary part carries the block itself
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (chartArgmaxFamily (chartPointOfDesign crux.design)) (fun triple => atomIndex ∈ triple)
    (fun triple => multiplier triple
      * (((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple)
        ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir block)) ^ 2)
  have hquad := dotProduct_dyadAssembly_mulVec
    (family := chartArgmaxFamily (chartPointOfDesign crux.design)) (mult := multiplier)
    (vec := fun triple => (scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple)
    ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir block)
  have hin : ∑ triple ∈ (chartArgmaxFamily (chartPointOfDesign crux.design)).filter
        (fun triple => atomIndex ∈ triple), multiplier triple
        * (((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple)
          ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir block)) ^ 2
      = ((chartPointOfDesign crux.design).weight atomIndex
          + chartObjective (chartPointOfDesign crux.design))
        * (((scaledAtomRows crux.design)ᵀ *ᵥ tightDir block)
          ⬝ᵥ (dyadAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
            (fun triple => (scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple)
            *ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir block))) := by
    rw [← hcancel, Finset.sum_filter]
  have hout : ∑ triple ∈ (chartArgmaxFamily (chartPointOfDesign crux.design)).filter
        (fun triple => atomIndex ∉ triple), multiplier triple
        * (((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple)
          ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir block)) ^ 2
      = (1 - ((chartPointOfDesign crux.design).weight atomIndex
          + chartObjective (chartPointOfDesign crux.design)))
        * (((scaledAtomRows crux.design)ᵀ *ᵥ tightDir block)
          ⬝ᵥ (dyadAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
            (fun triple => (scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple)
            *ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir block))) := by
    have := hsplit
    rw [hin, hquad] at this
    linarith [this]
  have hsingle : multiplier block
        * (((scaledAtomRows crux.design)ᵀ *ᵥ tightDir block)
          ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir block)) ^ 2
      ≤ ∑ triple ∈ (chartArgmaxFamily (chartPointOfDesign crux.design)).filter
        (fun triple => atomIndex ∉ triple), multiplier triple
        * (((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple)
          ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir block)) ^ 2 :=
    Finset.single_le_sum (f := fun triple => multiplier triple
        * (((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple)
          ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir block)) ^ 2)
      (fun triple hmemf =>
        mul_nonneg (hnonneg triple (Finset.mem_filter.mp hmemf).1) (sq_nonneg _))
      (Finset.mem_filter.mpr ⟨hmem, hnot⟩)
  rw [hout] at hsingle
  -- the sphere converts the assembly reading, and the diagonal converts the scale
  have hdiag := cre_chartDiagonal_of_par (design := crux.design) hpar
  have hkappaSq : ((Real.sqrt ((chartPointOfDesign crux.design).weight atomIndex
        + chartObjective (chartPointOfDesign crux.design)))⁻¹ * scale) ^ 2
      * ((chartPointOfDesign crux.design).weight atomIndex
        + chartObjective (chartPointOfDesign crux.design)) = scale ^ 2 := by
    rw [mul_pow, inv_pow, Real.sq_sqrt hwd.le]
    field_simp
  have hkappaPos : 0 < ((Real.sqrt ((chartPointOfDesign crux.design).weight atomIndex
      + chartObjective (chartPointOfDesign crux.design)))⁻¹ * scale) ^ 2 :=
    lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hkappaNe))
  have hsix : 6 * ((Real.sqrt ((chartPointOfDesign crux.design).weight atomIndex
      + chartObjective (chartPointOfDesign crux.design)))⁻¹ * scale) ^ 2 * (((scaledAtomRows crux.design)ᵀ *ᵥ tightDir block) ⬝ᵥ ((dyadAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
      (fun triple => (scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple)) *ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir block))) = 1 := by
    rw [sq]
    linarith [hsphere]
  have hfactor : (0 : ℝ) ≤ 6 * ((Real.sqrt ((chartPointOfDesign crux.design).weight atomIndex
      + chartObjective (chartPointOfDesign crux.design)))⁻¹ * scale) ^ 2 * ((chartPointOfDesign crux.design).weight atomIndex
      + chartObjective (chartPointOfDesign crux.design)) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hsingle hfactor
  have hleft : 6 * ((Real.sqrt ((chartPointOfDesign crux.design).weight atomIndex
      + chartObjective (chartPointOfDesign crux.design)))⁻¹ * scale) ^ 2 * ((chartPointOfDesign crux.design).weight atomIndex
      + chartObjective (chartPointOfDesign crux.design))
        * (multiplier block * (((scaledAtomRows crux.design)ᵀ *ᵥ tightDir block) ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir block)) ^ 2)
      = 6 * multiplier block * (((scaledAtomRows crux.design)ᵀ *ᵥ tightDir block) ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir block)) * ((chartPointOfDesign crux.design).chart atomIndex atomIndex) := by
    rw [hdiag]
    linear_combination (6 * multiplier block * (((scaledAtomRows crux.design)ᵀ *ᵥ tightDir block) ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir block)) ^ 2) * hkappaSq
  have hright : 6 * ((Real.sqrt ((chartPointOfDesign crux.design).weight atomIndex
      + chartObjective (chartPointOfDesign crux.design)))⁻¹ * scale) ^ 2 * ((chartPointOfDesign crux.design).weight atomIndex
      + chartObjective (chartPointOfDesign crux.design))
        * ((1 - ((chartPointOfDesign crux.design).weight atomIndex
      + chartObjective (chartPointOfDesign crux.design))) * (((scaledAtomRows crux.design)ᵀ *ᵥ tightDir block) ⬝ᵥ ((dyadAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
      (fun triple => (scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple)) *ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir block))))
      = ((chartPointOfDesign crux.design).weight atomIndex
      + chartObjective (chartPointOfDesign crux.design)) * (1 - ((chartPointOfDesign crux.design).weight atomIndex
      + chartObjective (chartPointOfDesign crux.design))) := by
    linear_combination (((chartPointOfDesign crux.design).weight atomIndex
      + chartObjective (chartPointOfDesign crux.design)) * (1 - ((chartPointOfDesign crux.design).weight atomIndex
      + chartObjective (chartPointOfDesign crux.design)))) * hsix
  linarith [hmul, hleft, hright]

end Gtz
