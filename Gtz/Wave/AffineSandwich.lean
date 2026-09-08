import Gtz.Wave.LevelFlipSelection

/-!
# The two-sided affine sandwich at a crux

The affine kill (`Gtz.SixThreeCrux.false_of_affineFlatPair`) says that a crux admits no flat pair
`(h, dt)` with a positive drift.  This module states the kill in chart form, applies it at the
flipped crux of `Gtz/Wave/LevelFlip.lean`, and pulls the dual half back.  The result is a
two-sided bound at every crux and every flat pair:

    Σ_c dt_c² / (1 - w_c)  ≤  2 Σ_c h_c dt_c  ≤  Σ_c dt_c² / w_c.

The upper half is the affine kill.  The lower half is new, and it comes from the flip: the pair
`(-h + dt / (2 n²), dt)` with `n² = w (1 - w)` is a flat pair of the flipped crux, and its drift
is `-2 h·dt + Σ dt² / (1 - w)`.

Chart form.  With the tight square `y_{T,c}²` and the spill square `(P y_T)_c² - w_c² y_{T,c}²`
(which is the square of the spill `σ_T = (P - D_w) y_T`), flatness at an active triple reads

    2 Σ_c h_c (n_c² tightSquare_{T,c} - spillSquare_{T,c}) = Σ_c dt_c tightSquare_{T,c},

that is `2 L' h = Y' dt` in the matrix notation of the ledger.  Under the flip the two squares
exchange roles: `tightSquare_E(Tᶜ, c) = ρ_T⁻² spillSquare_{T,c} / n_c²` and
`spillSquare_E(Tᶜ, c) = ρ_T⁻² n_c² tightSquare_{T,c}`, so the flatness of the flipped pair is the
flatness of the original one, times `ρ_T⁻²`.

The corollary at a crux: every flat pair with a nonzero weight direction has `h·dt > 0`.  In the
matrix form, with `Y'` invertible, the leak operator `M_L = Y'⁻¹ L'` obeys

    M_L' (1 - W)⁻¹ M_L  ⪯  sym(M_L)  ⪯  M_L' W⁻¹ M_L,

and its symmetric part is positive definite off the constants.
-/

namespace Gtz

open Matrix

variable (crux : SixThreeCrux) {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}

/-! ## 1. The chart form of a flat pair -/

/-- The tight square `y_{T,c}²` of a selection. -/
noncomputable def tightSquare (tightDir : Finset (Fin 6) → (Fin 6 → ℝ))
    (triple : Finset (Fin 6)) (c : Fin 6) : ℝ :=
  tightDir triple c ^ 2

/-- The spill square `(P y_T)_c² - w_c² y_{T,c}²`.  It vanishes on the block and equals the
square of the chart image off it. -/
noncomputable def spillSquare (crux : SixThreeCrux)
    (tightDir : Finset (Fin 6) → (Fin 6 → ℝ)) (triple : Finset (Fin 6)) (c : Fin 6) : ℝ :=
  ((chartPointOfDesign crux.design).chart *ᵥ tightDir triple) c ^ 2
    - levelWeight crux c ^ 2 * tightDir triple c ^ 2

/-- The leak row `(L' h)_T = Σ_c h_c (n_c² y_{T,c}² - spill_{T,c}²)`. -/
noncomputable def leakRow (crux : SixThreeCrux)
    (tightDir : Finset (Fin 6) → (Fin 6 → ℝ)) (triple : Finset (Fin 6)) (h : Fin 6 → ℝ) : ℝ :=
  ∑ c, h c * (levelWeight crux c * (1 - levelWeight crux c) * tightSquare tightDir triple c
    - spillSquare crux tightDir triple c)

/-- The tight row `(Y' dt)_T = Σ_c dt_c y_{T,c}²`. -/
noncomputable def tightRow (tightDir : Finset (Fin 6) → (Fin 6 → ℝ))
    (triple : Finset (Fin 6)) (dt : Fin 6 → ℝ) : ℝ :=
  ∑ c, dt c * tightSquare tightDir triple c

/-- **A CHART FLAT PAIR**: a zero-sum weight direction and a frame direction with `2 L' h = Y' dt`
at every active triple. -/
def IsChartFlatPair (crux : SixThreeCrux) (tightDir : Finset (Fin 6) → (Fin 6 → ℝ))
    (h dt : Fin 6 → ℝ) : Prop :=
  (∑ c, dt c = 0) ∧
    ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      2 * leakRow crux tightDir triple h = tightRow tightDir triple dt

/-- The spill square is the square of the spill. -/
theorem spillSquare_eq_levelSpill_sq
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    {triple : Finset (Fin 6)} (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    (c : Fin 6) :
    spillSquare crux tightDir triple c = levelSpill crux tightDir triple c ^ 2 := by
  have hmid : tightDir triple c * levelSpill crux tightDir triple c = 0 :=
    tightDir_mul_levelSpill crux htight hmem c
  have hS : levelSpill crux tightDir triple c
      = ((chartPointOfDesign crux.design).chart *ᵥ tightDir triple) c
        - levelWeight crux c * tightDir triple c := by
    rw [levelSpill, levelGap, Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec_diagonal]
  have hcross : ((chartPointOfDesign crux.design).chart *ᵥ tightDir triple) c
      * tightDir triple c = levelWeight crux c * tightDir triple c ^ 2 := by
    have hz := hmid
    rw [hS] at hz
    linear_combination hz
  rw [spillSquare, hS]
  linear_combination (2 * levelWeight crux c) * hcross

/-! ## 2. The chart form of the affine kill -/

/-- **THE AFFINE KILL IN CHART FORM.**  At a crux every chart flat pair has a nonpositive drift. -/
theorem SixThreeCrux.affineDrift_nonpos_of_chartFlatPair
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (h dt : Fin 6 → ℝ) (hflat : IsChartFlatPair crux tightDir h dt) :
    affineDrift h dt (levelWeight crux) ≤ 0 := by
  by_contra hcon
  rw [not_le] at hcon
  refine crux.false_of_affineFlatPair h dt hflat.1 hcon ?_
  intro selected hcard hval
  have hmem : selected ∈ chartArgmaxFamily (chartPointOfDesign crux.design) :=
    (mem_chartArgmaxFamily_iff _ _).mpr ⟨hcard, hval.ge⟩
  have hwl : ∀ c, crux.design.weight c + chartObjective (chartPointOfDesign crux.design)
      = levelWeight crux c := fun c => rfl
  have hwpos : ∀ c, 0 < levelWeight crux c := fun c => levelWeight_pos crux c
  refine ⟨(scaledAtomRows crux.design)ᵀ *ᵥ tightDir selected,
    crux.tightVec_frame_ne_zero htight hmem, ?_, ?_⟩
  · -- tightness in the atom form
    have hoff : ∀ c, c ∉ selected → levelWeight crux c * tightDir selected c ^ 2 = 0 :=
      fun c hc => by
        rw [(htight selected hmem).hasSupport c hc]
        ring
    have hleft : ∑ c ∈ selected, crux.design.weight c
        / (crux.design.weight c + chartObjective (chartPointOfDesign crux.design))
        * (crux.design.atom c ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir selected)) ^ 2
        = ∑ c ∈ selected, levelWeight crux c * tightDir selected c ^ 2 := by
      refine Finset.sum_congr rfl fun c hc => ?_
      rw [hwl, div_mul_eq_mul_div, weight_mul_atom_dotProduct_sq,
        chart_mulVec_tightDir_eq_levelWeight_mul crux htight hmem hc]
      have h1 := (hwpos c).ne'
      field_simp
    have hright : ∑ c, crux.design.weight c
        * (crux.design.atom c ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir selected)) ^ 2
        = ∑ c, levelWeight crux c * tightDir selected c ^ 2 := by
      have hnorm : ∑ c, crux.design.weight c
          * (crux.design.atom c ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir selected)) ^ 2
          = ((chartPointOfDesign crux.design).chart *ᵥ tightDir selected)
            ⬝ᵥ ((chartPointOfDesign crux.design).chart *ᵥ tightDir selected) := by
        rw [dotProduct]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [weight_mul_atom_dotProduct_sq, sq]
      rw [hnorm, chart_mulVec_dotProduct_self_eq, dotProduct]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [tightDir_mul_chart_mulVec crux htight hmem c]
    rw [hleft, hright]
    exact Finset.sum_subset (Finset.subset_univ _) fun c _ hc => hoff c hc
  · -- flatness in the atom form
    have hterm : ∀ c ∈ selected,
        (2 * h c - dt c / (crux.design.weight c + chartObjective (chartPointOfDesign crux.design)))
          * (crux.design.weight c
            / (crux.design.weight c + chartObjective (chartPointOfDesign crux.design)))
          * (crux.design.atom c ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir selected)) ^ 2
        = 2 * h c * (levelWeight crux c * tightSquare tightDir selected c)
          - dt c * tightSquare tightDir selected c := by
      intro c hc
      have h1 := (hwpos c).ne'
      have hw := weight_mul_atom_dotProduct_sq crux (tightDir selected) c
      have hy := chart_mulVec_tightDir_eq_levelWeight_mul crux htight hmem hc
      rw [hwl]
      have hshape : (2 * h c - dt c / levelWeight crux c)
          * (crux.design.weight c / levelWeight crux c)
          * (crux.design.atom c ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir selected)) ^ 2
          = (2 * h c - dt c / levelWeight crux c)
            * (crux.design.weight c
              * (crux.design.atom c ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir selected)) ^ 2)
            / levelWeight crux c := by ring
      rw [hshape, hw, hy, tightSquare]
      field_simp
    have hleft : ∑ c ∈ selected,
        (2 * h c - dt c / (crux.design.weight c + chartObjective (chartPointOfDesign crux.design)))
          * (crux.design.weight c
            / (crux.design.weight c + chartObjective (chartPointOfDesign crux.design)))
          * (crux.design.atom c ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir selected)) ^ 2
        = ∑ c, (2 * h c * (levelWeight crux c * tightSquare tightDir selected c)
          - dt c * tightSquare tightDir selected c) := by
      rw [Finset.sum_congr rfl hterm]
      refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc => ?_
      rw [tightSquare, (htight selected hmem).hasSupport c hc]
      ring
    have hright : ∑ c, 2 * h c * crux.design.weight c
        * (crux.design.atom c ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir selected)) ^ 2
        = ∑ c, 2 * h c
          * ((chartPointOfDesign crux.design).chart *ᵥ tightDir selected) c ^ 2 := by
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [mul_assoc (2 * h c), weight_mul_atom_dotProduct_sq]
    have hkey := hflat.2 selected hmem
    rw [leakRow, tightRow, Finset.mul_sum] at hkey
    rw [hleft, hright, ← sub_eq_zero, ← Finset.sum_sub_distrib]
    calc ∑ c, (2 * h c * (levelWeight crux c * tightSquare tightDir selected c)
          - dt c * tightSquare tightDir selected c
          - 2 * h c * ((chartPointOfDesign crux.design).chart *ᵥ tightDir selected) c ^ 2)
        = ∑ c, (2 * (h c * (levelWeight crux c * (1 - levelWeight crux c)
            * tightSquare tightDir selected c - spillSquare crux tightDir selected c))
            - dt c * tightSquare tightDir selected c) :=
          Finset.sum_congr rfl fun c _ => by rw [spillSquare, tightSquare]; ring
      _ = 0 := by rw [Finset.sum_sub_distrib, hkey, sub_self]

/-! ## 3. The squares of the flipped selection -/

/-- The flipped tight square is the primal spill square, scaled. -/
theorem tightSquare_flipTightDir (triple : Finset (Fin 6)) (c : Fin 6) :
    tightSquare (flipTightDir crux tightDir) tripleᶜ c
      = (spillNorm crux tightDir triple)⁻¹ ^ 2
        * (levelSpill crux tightDir triple c ^ 2
          / (levelWeight crux c * (1 - levelWeight crux c))) := by
  rw [tightSquare, flipTightDir, compl_compl, Pi.smul_apply, smul_eq_mul, mul_pow,
    scaledSpill_apply_sq]

/-- The flipped spill square is the primal tight square, scaled. -/
theorem spillSquare_flipTightDir
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    {triple : Finset (Fin 6)} (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    (c : Fin 6) :
    spillSquare (levelFlipCrux crux) (flipTightDir crux tightDir) tripleᶜ c
      = (spillNorm crux tightDir triple)⁻¹ ^ 2
        * (levelWeight crux c * (1 - levelWeight crux c) * tightSquare tightDir triple c) := by
  have hmid : tightDir triple c * levelSpill crux tightDir triple c = 0 :=
    tightDir_mul_levelSpill crux htight hmem c
  have hn := mul_pos (levelWeight_pos crux c) (sub_pos.mpr (levelWeight_lt_one crux c))
  have hsq := Real.sq_sqrt hn.le
  -- the flipped chart image of the flipped direction
  have himage : ((chartPointOfDesign (levelFlipCrux crux).design).chart
        *ᵥ flipTightDir crux tightDir tripleᶜ) c
      = -((spillNorm crux tightDir triple)⁻¹
          * (Real.sqrt (levelWeight crux c * (1 - levelWeight crux c)) * tightDir triple c))
        + levelWeight crux c * flipTightDir crux tightDir tripleᶜ c := by
    rw [chartPointOfDesign_levelFlipCrux]
    show (levelFlipChart crux *ᵥ flipTightDir crux tightDir tripleᶜ) c = _
    rw [flipTightDir, compl_compl, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
      levelFlipChart_mulVec_scaledSpill, Pi.add_apply, Pi.neg_apply, levelScaling,
      Matrix.mulVec_diagonal, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    ring
  have hcross : tightDir triple c * flipTightDir crux tightDir tripleᶜ c = 0 := by
    rw [flipTightDir, compl_compl, Pi.smul_apply, smul_eq_mul, scaledSpill_apply]
    calc tightDir triple c * ((spillNorm crux tightDir triple)⁻¹
          * ((Real.sqrt (levelWeight crux c * (1 - levelWeight crux c)))⁻¹
            * levelSpill crux tightDir triple c))
        = (spillNorm crux tightDir triple)⁻¹
          * (Real.sqrt (levelWeight crux c * (1 - levelWeight crux c)))⁻¹
          * (tightDir triple c * levelSpill crux tightDir triple c) := by ring
      _ = 0 := by rw [hmid, mul_zero]
  have hlw : levelWeight (levelFlipCrux crux) c = levelWeight crux c := by
    rw [levelWeight_levelFlipCrux]
  rw [spillSquare, hlw, himage, tightSquare]
  linear_combination ((spillNorm crux tightDir triple)⁻¹ ^ 2 * tightDir triple c ^ 2) * hsq
    - (2 * (spillNorm crux tightDir triple)⁻¹
      * Real.sqrt (levelWeight crux c * (1 - levelWeight crux c))
      * levelWeight crux c) * hcross

/-! ## 4. The flipped pair is flat -/

/-- The flipped frame direction `h_E = -h + dt / (2 n²)`. -/
noncomputable def flipFrameDir (crux : SixThreeCrux) (h dt : Fin 6 → ℝ) (c : Fin 6) : ℝ :=
  -h c + dt c / (2 * (levelWeight crux c * (1 - levelWeight crux c)))

/-- **THE FLATNESS TRANSPORTS.**  The flatness defect of the flipped pair at the complement is
the primal defect at the triple, scaled by the inverse squared spill norm. -/
theorem flatDefect_flipTightDir
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    {triple : Finset (Fin 6)} (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    (h dt : Fin 6 → ℝ) :
    2 * leakRow (levelFlipCrux crux) (flipTightDir crux tightDir) tripleᶜ
          (flipFrameDir crux h dt)
        - tightRow (flipTightDir crux tightDir) tripleᶜ dt
      = (spillNorm crux tightDir triple)⁻¹ ^ 2
        * (2 * leakRow crux tightDir triple h - tightRow tightDir triple dt) := by
  have hlw : ∀ c, levelWeight (levelFlipCrux crux) c = levelWeight crux c := fun c => by
    rw [levelWeight_levelFlipCrux]
  simp only [leakRow, tightRow, mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hn := mul_pos (levelWeight_pos crux c) (sub_pos.mpr (levelWeight_lt_one crux c))
  have hspill := spillSquare_eq_levelSpill_sq crux htight hmem c
  rw [hlw, tightSquare_flipTightDir, spillSquare_flipTightDir crux htight hmem, flipFrameDir,
    ← hspill]
  have hwne := (levelWeight_pos crux c).ne'
  have h1ne := (sub_pos.mpr (levelWeight_lt_one crux c)).ne'
  generalize (spillNorm crux tightDir triple)⁻¹ ^ 2 = scale
  field_simp
  ring

/-- The flipped pair is a chart flat pair of the flipped crux. -/
theorem isChartFlatPair_flip
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    {h dt : Fin 6 → ℝ} (hflat : IsChartFlatPair crux tightDir h dt) :
    IsChartFlatPair (levelFlipCrux crux) (flipTightDir crux tightDir)
      (flipFrameDir crux h dt) dt := by
  refine ⟨hflat.1, ?_⟩
  intro selected hmemE
  rw [chartPointOfDesign_levelFlipCrux, chartArgmaxFamily_levelFlipPoint] at hmemE
  obtain ⟨triple, hmem, hsel⟩ := Finset.mem_image.mp hmemE
  have hsel' : selected = tripleᶜ := hsel.symm
  subst hsel'
  have hdefect := flatDefect_flipTightDir crux htight hmem h dt
  rw [hflat.2 triple hmem, sub_self, mul_zero, sub_eq_zero] at hdefect
  exact hdefect

/-! ## 5. The tight directions of the flipped crux -/

/-- The flipped selection is tight at the flipped crux. -/
theorem flipTightDir_isChartTightDirection_levelFlipCrux
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple)) :
    ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign (levelFlipCrux crux).design),
      IsChartTightDirection (chartPointOfDesign (levelFlipCrux crux).design).chart
        (chartPointOfDesign (levelFlipCrux crux).design).weight
        (chartObjective (chartPointOfDesign (levelFlipCrux crux).design)) triple
        (flipTightDir crux tightDir triple) := by
  rw [chartPointOfDesign_levelFlipCrux, chartArgmaxFamily_levelFlipPoint]
  exact fun triple hmem => flipTightDir_isChartTightDirection crux htight hmem

/-! ## 6. The sandwich -/

/-- The drift of the flipped pair is the dual drift. -/
theorem affineDrift_flipFrameDir (h dt : Fin 6 → ℝ) :
    affineDrift (flipFrameDir crux h dt) dt (levelWeight (levelFlipCrux crux))
      = -(2 * ∑ c, h c * dt c) + ∑ c, dt c ^ 2 / (1 - levelWeight crux c) := by
  have hlw : ∀ c, levelWeight (levelFlipCrux crux) c = levelWeight crux c := fun c => by
    rw [levelWeight_levelFlipCrux]
  rw [affineDrift, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, neg_add_eq_sub,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h1 := (levelWeight_pos crux c).ne'
  have h2 := (sub_pos.mpr (levelWeight_lt_one crux c)).ne'
  rw [hlw c, flipFrameDir]
  field_simp
  ring

/-- **THE DUAL AFFINE KILL.**  At a crux every chart flat pair obeys the lower bound. -/
theorem SixThreeCrux.dualDrift_nonpos_of_chartFlatPair
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (h dt : Fin 6 → ℝ) (hflat : IsChartFlatPair crux tightDir h dt) :
    ∑ c, dt c ^ 2 / (1 - levelWeight crux c) ≤ 2 * ∑ c, h c * dt c := by
  have hkill := (levelFlipCrux crux).affineDrift_nonpos_of_chartFlatPair
    (flipTightDir_isChartTightDirection_levelFlipCrux crux htight) (flipFrameDir crux h dt) dt
    (isChartFlatPair_flip crux htight hflat)
  rw [affineDrift_flipFrameDir crux h dt] at hkill
  linarith

/-- **THE PRIMAL HALF.**  At a crux every chart flat pair obeys the upper bound. -/
theorem SixThreeCrux.primalDrift_nonneg_of_chartFlatPair
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (h dt : Fin 6 → ℝ) (hflat : IsChartFlatPair crux tightDir h dt) :
    2 * ∑ c, h c * dt c ≤ ∑ c, dt c ^ 2 / levelWeight crux c := by
  have hkill := crux.affineDrift_nonpos_of_chartFlatPair htight h dt hflat
  rw [affineDrift] at hkill
  linarith

/-- **THE TWO-SIDED AFFINE SANDWICH AT A CRUX.** -/
theorem SixThreeCrux.affineSandwich
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (h dt : Fin 6 → ℝ) (hflat : IsChartFlatPair crux tightDir h dt) :
    ∑ c, dt c ^ 2 / (1 - levelWeight crux c) ≤ 2 * ∑ c, h c * dt c
      ∧ 2 * ∑ c, h c * dt c ≤ ∑ c, dt c ^ 2 / levelWeight crux c :=
  ⟨crux.dualDrift_nonpos_of_chartFlatPair htight h dt hflat,
    crux.primalDrift_nonneg_of_chartFlatPair htight h dt hflat⟩

/-- **THE LEAK FORM IS POSITIVE.**  At a crux every chart flat pair with a nonzero weight
direction has a positive frame pairing.  In matrix form the symmetric part of the leak operator
is positive definite off the constants. -/
theorem SixThreeCrux.pos_dotProduct_of_chartFlatPair
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (h dt : Fin 6 → ℝ) (hflat : IsChartFlatPair crux tightDir h dt) (hne : dt ≠ 0) :
    0 < ∑ c, h c * dt c := by
  have hlow := crux.dualDrift_nonpos_of_chartFlatPair htight h dt hflat
  obtain ⟨c0, hc0⟩ := Function.ne_iff.mp hne
  have hpos : 0 < ∑ c, dt c ^ 2 / (1 - levelWeight crux c) := by
    refine Finset.sum_pos' (fun c _ => div_nonneg (sq_nonneg _)
      (sub_pos.mpr (levelWeight_lt_one crux c)).le)
      ⟨c0, Finset.mem_univ _, div_pos (sq_pos_iff.mpr hc0)
        (sub_pos.mpr (levelWeight_lt_one crux c0))⟩
  linarith

end Gtz
