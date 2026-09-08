import Gtz.Wave.AffineSandwich

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

/-!
# The leak dictionary of the flip, the resolvent law, and the dual spanning law

`Gtz/Wave/AffineSandwich.lean` lands the two square identities of the level flip: the tight
square of the flipped selection is the primal spill square, and the flipped spill square is the
primal tight square, both scaled by `ρ_T⁻²`.  This module reads the leak matrix off them, states
the resolvent law of the leak operator, and pulls the dual of the count-six spanning law back to
primal terms.

## The three row functions

With `Y'[T,c] = y_{T,c}²` the tight square, `S'[T,c] = σ_{T,c}²` the spill square and
`n_c² = w_c (1 - w_c)` the pair mass, the leak matrix is `L' = Y' N² - S'` entry by entry
(`Gtz.leakEntry`), and `Gtz.leakRow` of `Gtz/Wave/AffineSandwich.lean` is its row action.  Two
facts about `L'` come free: the entry is `w_c y_{T,c}² - (P y_T)_c²`
(`Gtz.leakEntry_eq_weight_mul_sub`), and each row sums to zero
(`Gtz.sum_leakEntry_eq_zero`), because tightness makes `y_T ⬝ P y_T = |P y_T|²`.

## The dictionary

At an active triple `T` of a crux, the flipped crux carries at the complement `Tᶜ`

    Y'_E[Tᶜ,c] = ρ_T⁻² S'[T,c] / n_c²,   S'_E[Tᶜ,c] = ρ_T⁻² n_c² Y'[T,c],
    L'_E[Tᶜ,c] = -ρ_T⁻² L'[T,c].

The first two are the landed square identities.  The third is `Gtz.leakEntry_flip_eq`, and its
row form `Gtz.leakRow_flip_eq` is also two lines from `Gtz.flatDefect_flipTightDir` at weight
direction zero.  The leak matrix is flip-invariant up to the row scaling.

## The resolvent law

The leak operator `M_L` obeys `Y' M_L = L'`, the dual leak operator `M_{L,E}` obeys
`Y'_E M_{L,E} = L'_E`.  The second reduces at once to `S' N⁻² M_{L,E} = -L'`
(`Gtz.dualLeakOp_spillRow_eq`), and the two together give the INVERSE-FREE resolvent law

    M_L + M_{L,E} = M_L N⁻² M_{L,E}                (`Gtz.resolvent_inverseFree`),

because `Y'` is injective at a crux (`Gtz.tightRow_eq_zero_imp`: the weight equations turn a
kernel vector of `Y'` into a zero-sum one, and the annihilator clause kills it).  The inverse
form `M_L⁻¹ + M_{L,E}⁻¹ = N⁻²` follows (`Gtz.resolvent_law_of_isUnit`), BUT ITS HYPOTHESIS IS
NEVER MET: `L'` has zero row sums, so `M_L 1 = 0` (`Gtz.leakOp_mulVec_one_eq_zero`) and `M_L` is
not a unit (`Gtz.not_isUnit_leakOp`).  The inverse-free form is the one with content.

## The dual laws at count six

The leak condition is self-dual (`Gtz.leakRow_flip_eq_zero_iff`) and the multiplier support is
flip-invariant (`Gtz.card_filter_pos_flipMultiplier`), so neither dualizes to a new condition.
The dual of the share-flat exclusion is landed as
`Gtz.SixThreeCrux.dualShareFlat_eq_zero_of_card_eq_six`.  What is new is the dual of the
spanning law: at a count-six crux, a kernel vector `x` of the chart with

    Σ_{c ∉ T} x_c (P y_T)_c / (1 - w_c) = 0   at every active triple of positive multiplier

is zero (`Gtz.SixThreeCrux.dualSpan_eq_zero_of_card_eq_six`).  The spill vectors
`(1 - W)⁻¹ σ_T` of the positive blocks span the kernel of the chart, where the primal law spans
its range with the tight vectors.
-/

namespace Gtz

open Matrix

variable (crux : SixThreeCrux) {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
  {multiplier : Finset (Fin 6) → ℝ}

/-! ## 1. The pair mass and the leak entry -/

/-- The pair mass `n_c² = w_c (1 - w_c)`. -/
noncomputable def levelPairMass (crux : SixThreeCrux) (c : Fin 6) : ℝ :=
  levelWeight crux c * (1 - levelWeight crux c)

theorem levelPairMass_pos (c : Fin 6) : 0 < levelPairMass crux c :=
  mul_pos (levelWeight_pos crux c) (sub_pos.mpr (levelWeight_lt_one crux c))

theorem levelPairMass_ne_zero (c : Fin 6) : levelPairMass crux c ≠ 0 :=
  (levelPairMass_pos crux c).ne'

theorem levelPairMass_levelFlipCrux :
    levelPairMass (levelFlipCrux crux) = levelPairMass crux := by
  funext c
  rw [levelPairMass, levelPairMass, levelWeight_levelFlipCrux]

/-- The leak entry `L'[T,c] = n_c² y_{T,c}² - σ_{T,c}²`. -/
noncomputable def leakEntry (crux : SixThreeCrux)
    (tightDir : Finset (Fin 6) → (Fin 6 → ℝ)) (triple : Finset (Fin 6)) (c : Fin 6) : ℝ :=
  levelPairMass crux c * tightSquare tightDir triple c - spillSquare crux tightDir triple c

/-- The spill row `(S' h)_T = Σ_c h_c σ_{T,c}²`. -/
noncomputable def spillRow (crux : SixThreeCrux)
    (tightDir : Finset (Fin 6) → (Fin 6 → ℝ)) (triple : Finset (Fin 6)) (h : Fin 6 → ℝ) : ℝ :=
  ∑ c, h c * spillSquare crux tightDir triple c

/-- The leak row is the row action of the leak entry. -/
theorem leakRow_eq_sum_leakEntry (triple : Finset (Fin 6)) (h : Fin 6 → ℝ) :
    leakRow crux tightDir triple h = ∑ c, h c * leakEntry crux tightDir triple c := by
  simp only [leakRow, leakEntry, levelPairMass]

/-- The leak entry in chart terms: `L'[T,c] = w_c y_{T,c}² - (P y_T)_c²`. -/
theorem leakEntry_eq_weight_mul_sub (triple : Finset (Fin 6)) (c : Fin 6) :
    leakEntry crux tightDir triple c
      = levelWeight crux c * tightDir triple c ^ 2
        - ((chartPointOfDesign crux.design).chart *ᵥ tightDir triple) c ^ 2 := by
  simp only [leakEntry, levelPairMass, tightSquare, spillSquare]
  ring

/-- **THE LEAK ROWS SUM TO ZERO.**  Tightness makes the chart form of a tight direction equal to
the square norm of its chart image. -/
theorem sum_leakEntry_eq_zero
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    {triple : Finset (Fin 6)} (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design)) :
    ∑ c, leakEntry crux tightDir triple c = 0 := by
  have hsplit : ∀ c : Fin 6, leakEntry crux tightDir triple c
      = levelWeight crux c * tightDir triple c ^ 2
        - ((chartPointOfDesign crux.design).chart *ᵥ tightDir triple) c ^ 2 :=
    fun c => leakEntry_eq_weight_mul_sub crux triple c
  have h1 : ∑ c, levelWeight crux c * tightDir triple c ^ 2
      = tightDir triple ⬝ᵥ ((chartPointOfDesign crux.design).chart *ᵥ tightDir triple) := by
    rw [dotProduct]
    exact Finset.sum_congr rfl fun c _ =>
      (tightDir_mul_chart_mulVec crux htight hmem c).symm
  have h2 : ∑ c, ((chartPointOfDesign crux.design).chart *ᵥ tightDir triple) c ^ 2
      = ((chartPointOfDesign crux.design).chart *ᵥ tightDir triple)
        ⬝ᵥ ((chartPointOfDesign crux.design).chart *ᵥ tightDir triple) := by
    rw [dotProduct]
    exact Finset.sum_congr rfl fun c _ => sq _
  rw [Finset.sum_congr rfl fun c _ => hsplit c, Finset.sum_sub_distrib, h1, h2,
    chart_mulVec_dotProduct_self_eq, sub_self]

/-! ## 2. The flip dictionary of the three matrices -/

/-- **THE DUAL TIGHT SQUARE.**  `Y'_E[Tᶜ,c] = ρ_T⁻² S'[T,c] / n_c²`. -/
theorem tightSquare_flip_eq
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    {triple : Finset (Fin 6)} (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    (c : Fin 6) :
    tightSquare (flipTightDir crux tightDir) tripleᶜ c
      = (spillNorm crux tightDir triple)⁻¹ ^ 2
        * (spillSquare crux tightDir triple c / levelPairMass crux c) := by
  rw [tightSquare_flipTightDir, ← spillSquare_eq_levelSpill_sq crux htight hmem c, levelPairMass]

/-- **THE DUAL SPILL SQUARE.**  `S'_E[Tᶜ,c] = ρ_T⁻² n_c² Y'[T,c]`, the landed square identity in
the pair-mass notation. -/
theorem spillSquare_flip_eq
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    {triple : Finset (Fin 6)} (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    (c : Fin 6) :
    spillSquare (levelFlipCrux crux) (flipTightDir crux tightDir) tripleᶜ c
      = (spillNorm crux tightDir triple)⁻¹ ^ 2
        * (levelPairMass crux c * tightSquare tightDir triple c) := by
  rw [spillSquare_flipTightDir crux htight hmem c, levelPairMass]

/-- **THE LEAK MATRIX IS FLIP-INVARIANT UP TO THE ROW SCALING.**  `L'_E[Tᶜ,c] = -ρ_T⁻² L'[T,c]`. -/
theorem leakEntry_flip_eq
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    {triple : Finset (Fin 6)} (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    (c : Fin 6) :
    leakEntry (levelFlipCrux crux) (flipTightDir crux tightDir) tripleᶜ c
      = -((spillNorm crux tightDir triple)⁻¹ ^ 2 * leakEntry crux tightDir triple c) := by
  have hne : levelPairMass crux c ≠ 0 := levelPairMass_ne_zero crux c
  have hpm : levelPairMass (levelFlipCrux crux) c = levelPairMass crux c :=
    congrFun (levelPairMass_levelFlipCrux crux) c
  show levelPairMass (levelFlipCrux crux) c * tightSquare (flipTightDir crux tightDir) tripleᶜ c
      - spillSquare (levelFlipCrux crux) (flipTightDir crux tightDir) tripleᶜ c
    = -((spillNorm crux tightDir triple)⁻¹ ^ 2
        * (levelPairMass crux c * tightSquare tightDir triple c
          - spillSquare crux tightDir triple c))
  rw [hpm, tightSquare_flip_eq crux htight hmem c, spillSquare_flip_eq crux htight hmem c]
  field_simp
  ring

/-- The row form of the leak dictionary. -/
theorem leakRow_flip_eq
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    {triple : Finset (Fin 6)} (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    (h : Fin 6 → ℝ) :
    leakRow (levelFlipCrux crux) (flipTightDir crux tightDir) tripleᶜ h
      = -((spillNorm crux tightDir triple)⁻¹ ^ 2 * leakRow crux tightDir triple h) := by
  have hstep : ∑ c : Fin 6,
      h c * leakEntry (levelFlipCrux crux) (flipTightDir crux tightDir) tripleᶜ c
      = ∑ c : Fin 6, (-(spillNorm crux tightDir triple)⁻¹ ^ 2)
          * (h c * leakEntry crux tightDir triple c) :=
    Finset.sum_congr rfl fun c _ => by
      rw [leakEntry_flip_eq crux htight hmem c]; ring
  rw [leakRow_eq_sum_leakEntry, leakRow_eq_sum_leakEntry, hstep, ← Finset.mul_sum]
  ring

/-! ## 3. The tight squares are injective at a crux -/

/-- **THE TIGHT-SQUARE MATRIX IS INJECTIVE.**  The weight equations turn a kernel vector of `Y'`
into a zero-sum vector, and the annihilator clause kills it.  This is the annihilator clause with
the zero-sum hypothesis removed. -/
theorem tightRow_eq_zero_imp
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hannihilator : ∀ direction : Fin 6 → ℝ, (∑ atomIndex : Fin 6, direction atomIndex = 0) →
      (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        ∑ atomIndex : Fin 6, direction atomIndex * tightDir triple atomIndex ^ 2 = 0) →
      direction = 0)
    (dt : Fin 6 → ℝ)
    (hrows : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      tightRow tightDir triple dt = 0) :
    dt = 0 := by
  have hrow' : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      ∑ c : Fin 6, dt c * tightDir triple c ^ 2 = 0 := hrows
  refine hannihilator dt ?_ hrow'
  have hswap : ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * (∑ c : Fin 6, dt c * tightDir triple c ^ 2)
      = ∑ c : Fin 6, dt c * (∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
          multiplier triple * tightDir triple c ^ 2) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun triple _ => by ring
  have hleft : ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      multiplier triple * (∑ c : Fin 6, dt c * tightDir triple c ^ 2) = 0 :=
    Finset.sum_eq_zero fun triple hmem => by rw [hrow' triple hmem, mul_zero]
  have hright : ∑ c : Fin 6, dt c * (∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * tightDir triple c ^ 2)
      = (6 : ℝ)⁻¹ * ∑ c : Fin 6, dt c := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by rw [hassembly c]; ring
  rw [hswap, hright] at hleft
  have h6 : (6 : ℝ)⁻¹ ≠ 0 := by norm_num
  exact (mul_eq_zero.mp hleft).resolve_left h6

/-! ## 4. The resolvent law -/

/-- **THE ALGEBRAIC CORE OF THE RESOLVENT LAW.**  One row of `Y' (A + B - A N⁻² B) = 0` from
`L' = Y' N² - S'`, `Y' A = L'` and `S' N⁻² B = -L'`. -/
theorem resolvent_core (Yrow Srow Lrow nsq : Fin 6 → ℝ) (hnsq : ∀ c, nsq c ≠ 0)
    (hL : ∀ c, Lrow c = nsq c * Yrow c - Srow c)
    (A B : Matrix (Fin 6) (Fin 6) ℝ)
    (hA : ∀ e, ∑ d, A d e * Yrow d = Lrow e)
    (hB : ∀ c, ∑ d, ((nsq d)⁻¹ * B d c) * Srow d = -Lrow c)
    (c : Fin 6) :
    ∑ d, (A + B - A * Matrix.diagonal (fun e => (nsq e)⁻¹) * B) d c * Yrow d = 0 := by
  have hentry : ∀ d : Fin 6,
      (A + B - A * Matrix.diagonal (fun e => (nsq e)⁻¹) * B) d c
        = A d c + B d c - ∑ e, A d e * (nsq e)⁻¹ * B e c := by
    intro d
    rw [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply]
    congr 1
    exact Finset.sum_congr rfl fun e _ => by rw [Matrix.mul_diagonal]
  have hstep : ∀ d : Fin 6,
      (A + B - A * Matrix.diagonal (fun e => (nsq e)⁻¹) * B) d c * Yrow d
        = A d c * Yrow d + B d c * Yrow d
          - ∑ e, (A d e * (nsq e)⁻¹ * B e c) * Yrow d := by
    intro d
    rw [hentry d, sub_mul, add_mul, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun d _ => hstep d, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hmixed : ∑ d : Fin 6, ∑ e : Fin 6, (A d e * (nsq e)⁻¹ * B e c) * Yrow d
      = ∑ e : Fin 6, ((nsq e)⁻¹ * B e c) * (∑ d : Fin 6, A d e * Yrow d) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ => by ring
  have hmixed2 : ∀ e : Fin 6, ((nsq e)⁻¹ * B e c) * (∑ d : Fin 6, A d e * Yrow d)
      = B e c * Yrow e - ((nsq e)⁻¹ * B e c) * Srow e := by
    intro e
    have hne := hnsq e
    rw [hA e, hL e]
    field_simp
  rw [hmixed, Finset.sum_congr rfl fun e _ => hmixed2 e, Finset.sum_sub_distrib, hB c, hA c]
  ring

/-- **THE DUAL LEAK EQUATION IN PRIMAL TERMS.**  `Y'_E M_{L,E} = L'_E` reduces to
`S' N⁻² M_{L,E} = -L'`, because both sides carry the same row factor `ρ_T⁻²`. -/
theorem dualLeakOp_spillRow_eq
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (dualOp : Matrix (Fin 6) (Fin 6) ℝ)
    (hdualOp : ∀ selected ∈ chartArgmaxFamily (chartPointOfDesign (levelFlipCrux crux).design),
      ∀ c : Fin 6,
        tightRow (flipTightDir crux tightDir) selected (fun d => dualOp d c)
          = leakEntry (levelFlipCrux crux) (flipTightDir crux tightDir) selected c)
    {triple : Finset (Fin 6)} (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    (c : Fin 6) :
    spillRow crux tightDir triple (fun d => (levelPairMass crux d)⁻¹ * dualOp d c)
      = -leakEntry crux tightDir triple c := by
  have hmemE : tripleᶜ ∈ chartArgmaxFamily (chartPointOfDesign (levelFlipCrux crux).design) := by
    rw [chartArgmaxFamily_levelFlipCrux]
    exact Finset.mem_image.mpr ⟨triple, hmem, rfl⟩
  have hrhoNe : (spillNorm crux tightDir triple)⁻¹ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (inv_ne_zero (spillNorm_ne_zero crux htight hmem))
  have hkey := hdualOp tripleᶜ hmemE c
  rw [leakEntry_flip_eq crux htight hmem c] at hkey
  have hleft : tightRow (flipTightDir crux tightDir) tripleᶜ (fun d => dualOp d c)
      = (spillNorm crux tightDir triple)⁻¹ ^ 2
        * spillRow crux tightDir triple (fun d => (levelPairMass crux d)⁻¹ * dualOp d c) := by
    rw [spillRow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hne := levelPairMass_ne_zero crux d
    show dualOp d c * tightSquare (flipTightDir crux tightDir) tripleᶜ d = _
    rw [tightSquare_flip_eq crux htight hmem d]
    field_simp
  rw [hleft] at hkey
  have hcancel : (spillNorm crux tightDir triple)⁻¹ ^ 2
      * spillRow crux tightDir triple (fun d => (levelPairMass crux d)⁻¹ * dualOp d c)
      = (spillNorm crux tightDir triple)⁻¹ ^ 2 * -leakEntry crux tightDir triple c := by
    rw [hkey]; ring
  exact mul_left_cancel₀ hrhoNe hcancel

/-- **THE RESOLVENT LAW, INVERSE-FREE.**  At a crux, the leak operator and the dual leak operator
obey `M_L + M_{L,E} = M_L N⁻² M_{L,E}`. -/
theorem resolvent_inverseFree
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
    (leakOp dualOp : Matrix (Fin 6) (Fin 6) ℝ)
    (hleakOp : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design), ∀ c : Fin 6,
      tightRow tightDir triple (fun d => leakOp d c) = leakEntry crux tightDir triple c)
    (hdualOp : ∀ selected ∈ chartArgmaxFamily (chartPointOfDesign (levelFlipCrux crux).design),
      ∀ c : Fin 6,
        tightRow (flipTightDir crux tightDir) selected (fun d => dualOp d c)
          = leakEntry (levelFlipCrux crux) (flipTightDir crux tightDir) selected c) :
    leakOp + dualOp
      = leakOp * Matrix.diagonal (fun c => (levelPairMass crux c)⁻¹) * dualOp := by
  have hcol : ∀ c : Fin 6, (fun d => (leakOp + dualOp
      - leakOp * Matrix.diagonal (fun e => (levelPairMass crux e)⁻¹) * dualOp) d c)
      = (0 : Fin 6 → ℝ) := by
    intro c
    refine tightRow_eq_zero_imp crux hassembly hannihilator _ ?_
    intro triple hmem
    exact resolvent_core (fun d => tightSquare tightDir triple d)
      (fun d => spillSquare crux tightDir triple d)
      (fun d => leakEntry crux tightDir triple d)
      (fun d => levelPairMass crux d) (levelPairMass_ne_zero crux)
      (fun d => rfl) leakOp dualOp
      (fun e => hleakOp triple hmem e)
      (fun e => dualLeakOp_spillRow_eq crux htight dualOp hdualOp hmem e) c
  have hzero : leakOp + dualOp
      - leakOp * Matrix.diagonal (fun c => (levelPairMass crux c)⁻¹) * dualOp = 0 := by
    ext d c
    exact congrFun (hcol c) d
  exact sub_eq_zero.mp hzero

/-! ## 5. The inverse form is vacuous at a crux -/

/-- **THE LEAK OPERATOR KILLS THE CONSTANTS.**  `L'` has zero row sums, so `M_L 1 = 0`. -/
theorem leakOp_mulVec_one_eq_zero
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
    (leakOp : Matrix (Fin 6) (Fin 6) ℝ)
    (hleakOp : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design), ∀ c : Fin 6,
      tightRow tightDir triple (fun d => leakOp d c) = leakEntry crux tightDir triple c) :
    leakOp *ᵥ (fun _ => (1 : ℝ)) = 0 := by
  refine tightRow_eq_zero_imp crux hassembly hannihilator _ ?_
  intro triple hmem
  have hentry : ∀ d : Fin 6, (leakOp *ᵥ (fun _ => (1 : ℝ))) d = ∑ c : Fin 6, leakOp d c := by
    intro d
    simp [Matrix.mulVec, dotProduct]
  have hstep : ∀ d : Fin 6,
      (leakOp *ᵥ (fun _ => (1 : ℝ))) d * tightSquare tightDir triple d
        = ∑ c : Fin 6, leakOp d c * tightSquare tightDir triple d := by
    intro d
    rw [hentry d, Finset.sum_mul]
  have hinner : ∀ c : Fin 6, ∑ d : Fin 6, leakOp d c * tightSquare tightDir triple d
      = leakEntry crux tightDir triple c := fun c => hleakOp triple hmem c
  show ∑ d : Fin 6, (leakOp *ᵥ (fun _ => (1 : ℝ))) d * tightSquare tightDir triple d = 0
  rw [Finset.sum_congr rfl fun d _ => hstep d, Finset.sum_comm,
    Finset.sum_congr rfl fun c _ => hinner c]
  exact sum_leakEntry_eq_zero crux htight hmem

/-- **THE LEAK OPERATOR IS NOT A UNIT AT A CRUX.**  So the inverse form of the resolvent law has
a hypothesis that no crux meets. -/
theorem not_isUnit_leakOp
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
    (leakOp : Matrix (Fin 6) (Fin 6) ℝ)
    (hleakOp : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design), ∀ c : Fin 6,
      tightRow tightDir triple (fun d => leakOp d c) = leakEntry crux tightDir triple c) :
    ¬ IsUnit leakOp := by
  intro hunit
  have hinj := (Matrix.mulVec_injective_iff_isUnit (A := leakOp)).mpr hunit
  have hzero : leakOp *ᵥ (fun _ => (1 : ℝ)) = leakOp *ᵥ (0 : Fin 6 → ℝ) := by
    rw [Matrix.mulVec_zero]
    exact leakOp_mulVec_one_eq_zero crux htight hassembly hannihilator leakOp hleakOp
  have hone : (1 : ℝ) = (0 : ℝ) := congrFun (hinj hzero) 0
  exact one_ne_zero hone

/-- **THE RESOLVENT LAW WITH INVERSES.**  From the inverse-free form.  At a crux the hypothesis
`IsUnit leakOp` is never met (`Gtz.not_isUnit_leakOp`), so this form carries no content there. -/
theorem resolvent_law_of_isUnit (leakOp dualOp : Matrix (Fin 6) (Fin 6) ℝ)
    (hres : leakOp + dualOp
      = leakOp * Matrix.diagonal (fun c => (levelPairMass crux c)⁻¹) * dualOp)
    (hunitL : IsUnit leakOp) (hunitE : IsUnit dualOp) :
    leakOp⁻¹ + dualOp⁻¹ = Matrix.diagonal (fun c => (levelPairMass crux c)⁻¹) := by
  have hL : leakOp⁻¹ * leakOp = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunitL)
  have hE : dualOp * dualOp⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunitE)
  have hleft : leakOp⁻¹ * (leakOp + dualOp) * dualOp⁻¹ = dualOp⁻¹ + leakOp⁻¹ := by
    rw [Matrix.mul_add, Matrix.add_mul, hL, Matrix.one_mul, Matrix.mul_assoc, hE, Matrix.mul_one]
  have hright : leakOp⁻¹
      * (leakOp * Matrix.diagonal (fun c => (levelPairMass crux c)⁻¹) * dualOp) * dualOp⁻¹
      = Matrix.diagonal (fun c => (levelPairMass crux c)⁻¹) := by
    rw [Matrix.mul_assoc leakOp (Matrix.diagonal (fun c => (levelPairMass crux c)⁻¹)) dualOp,
      ← Matrix.mul_assoc leakOp⁻¹ leakOp
        (Matrix.diagonal (fun c => (levelPairMass crux c)⁻¹) * dualOp),
      hL, Matrix.one_mul, Matrix.mul_assoc, hE, Matrix.mul_one]
  rw [hres, hright] at hleft
  exact (add_comm leakOp⁻¹ dualOp⁻¹).trans hleft.symm

/-! ## 6. Part B: the conditions that dualize to nothing -/

/-- **THE LEAK CONDITION IS SELF-DUAL.**  A direction is leak-flat at the complement of an active
triple at the flipped crux exactly when it is leak-flat at that triple. -/
theorem leakRow_flip_eq_zero_iff
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    {triple : Finset (Fin 6)} (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    (h : Fin 6 → ℝ) :
    leakRow (levelFlipCrux crux) (flipTightDir crux tightDir) tripleᶜ h = 0
      ↔ leakRow crux tightDir triple h = 0 := by
  have hrhoNe : (spillNorm crux tightDir triple)⁻¹ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (inv_ne_zero (spillNorm_ne_zero crux htight hmem))
  rw [leakRow_flip_eq crux htight hmem h, neg_eq_zero, mul_eq_zero]
  constructor
  · rintro (hrho | hval)
    · exact absurd hrho hrhoNe
    · exact hval
  · intro hval
    exact Or.inr hval

/-- **THE MULTIPLIER SIGN IS FLIP-INVARIANT.** -/
theorem flipMultiplier_pos_iff
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    {triple : Finset (Fin 6)} (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design)) :
    0 < flipMultiplier crux tightDir multiplier tripleᶜ ↔ 0 < multiplier triple := by
  have hpos : 0 < spillNorm crux tightDir triple ^ 2 :=
    pow_pos (spillNorm_pos crux htight hmem) 2
  rw [flipMultiplier, compl_compl]
  constructor
  · intro hmul
    by_contra hle
    push Not at hle
    nlinarith
  · intro hmul
    exact mul_pos hmul hpos

/-- **THE MULTIPLIER SUPPORT HAS THE SAME SIZE AT THE FLIPPED CRUX.**  So the count of positive
multipliers dualizes to itself. -/
theorem card_filter_pos_flipMultiplier
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple)) :
    ((chartArgmaxFamily (chartPointOfDesign (levelFlipCrux crux).design)).filter
        fun selected => 0 < flipMultiplier crux tightDir multiplier selected).card
      = ((chartArgmaxFamily (chartPointOfDesign crux.design)).filter
        fun triple => 0 < multiplier triple).card := by
  have hinj : Function.Injective (fun triple : Finset (Fin 6) => tripleᶜ) := by
    intro a b hab
    have := congrArg (fun selected : Finset (Fin 6) => selectedᶜ) hab
    simpa using this
  have hset : ((chartArgmaxFamily (chartPointOfDesign (levelFlipCrux crux).design)).filter
      fun selected => 0 < flipMultiplier crux tightDir multiplier selected)
      = ((chartArgmaxFamily (chartPointOfDesign crux.design)).filter
        fun triple => 0 < multiplier triple).image (fun triple => tripleᶜ) := by
    ext selected
    constructor
    · intro hmemsel
      rw [Finset.mem_filter, chartArgmaxFamily_levelFlipCrux] at hmemsel
      obtain ⟨hmemE, hposE⟩ := hmemsel
      obtain ⟨triple, hmem, hsel⟩ := Finset.mem_image.mp hmemE
      rw [← hsel] at hposE ⊢
      exact Finset.mem_image.mpr ⟨triple, Finset.mem_filter.mpr ⟨hmem,
        (flipMultiplier_pos_iff crux htight hmem).mp hposE⟩, rfl⟩
    · intro hmemsel
      obtain ⟨triple, hmemT, hsel⟩ := Finset.mem_image.mp hmemsel
      rw [Finset.mem_filter] at hmemT
      rw [← hsel, Finset.mem_filter, chartArgmaxFamily_levelFlipCrux]
      exact ⟨Finset.mem_image.mpr ⟨triple, hmemT.1, rfl⟩,
        (flipMultiplier_pos_iff crux htight hmemT.1).mpr hmemT.2⟩
  rw [hset, Finset.card_image_of_injective _ hinj]

/-! ## 7. Part B: the dual spanning law -/

/-- The dual range vector `z_E = N⁻¹ M x` of a chart kernel vector `x`. -/
noncomputable def dualRangeVec (crux : SixThreeCrux) (x : Fin 6 → ℝ) : Fin 6 → ℝ :=
  levelScalingInv crux *ᵥ (levelGap crux *ᵥ x)

/-- On the kernel of the chart the dual range vector is `-w_c x_c / n_c`. -/
theorem dualRangeVec_apply (x : Fin 6 → ℝ)
    (hker : (chartPointOfDesign crux.design).chart *ᵥ x = 0) (c : Fin 6) :
    dualRangeVec crux x c
      = -((Real.sqrt (levelWeight crux c * (1 - levelWeight crux c)))⁻¹
          * (levelWeight crux c * x c)) := by
  rw [dualRangeVec, levelScalingInv, Matrix.mulVec_diagonal, levelGap, Matrix.sub_mulVec,
    Pi.sub_apply, hker, Pi.zero_apply, Matrix.mulVec_diagonal]
  ring

/-- **THE DUAL RANGE VECTOR IS FIXED BY THE FLIPPED CHART.**  The image of the kernel of `P`
under `N⁻¹ M` is the range of `P_E`. -/
theorem levelFlipChart_mulVec_dualRangeVec (x : Fin 6 → ℝ)
    (hker : (chartPointOfDesign crux.design).chart *ᵥ x = 0) :
    levelFlipChart crux *ᵥ dualRangeVec crux x = dualRangeVec crux x := by
  have hNz : levelScaling crux *ᵥ dualRangeVec crux x = levelGap crux *ᵥ x :=
    levelScaling_mul_levelScalingInv_mulVec crux _
  have hinvM : (levelGap crux)⁻¹ *ᵥ (levelGap crux *ᵥ x) = x := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (levelGap_det_isUnit crux),
      Matrix.one_mulVec]
  have hgap : levelFlipGap crux *ᵥ dualRangeVec crux x = -(levelScaling crux *ᵥ x) := by
    rw [levelFlipGap, Matrix.neg_mulVec]
    congr 1
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hNz, hinvM]
  rw [levelFlipChart, Matrix.add_mulVec, hgap]
  funext c
  have hpos : 0 < levelWeight crux c * (1 - levelWeight crux c) :=
    mul_pos (levelWeight_pos crux c) (sub_pos.mpr (levelWeight_lt_one crux c))
  have hsq : Real.sqrt (levelWeight crux c * (1 - levelWeight crux c)) ^ 2
      = levelWeight crux c * (1 - levelWeight crux c) := Real.sq_sqrt hpos.le
  have hsne : Real.sqrt (levelWeight crux c * (1 - levelWeight crux c)) ≠ 0 :=
    (levelScaling_apply_pos crux c).ne'
  rw [Pi.add_apply, Pi.neg_apply, levelScaling, Matrix.mulVec_diagonal, Matrix.mulVec_diagonal,
    dualRangeVec_apply crux x hker c]
  field_simp
  linear_combination (-(x c)) * hsq

/-- **THE DUAL SPANNING LAW AT A COUNT-SIX CRUX, IN PRIMAL TERMS.**  A kernel vector of the chart
that the spills of the positive blocks annihilate in the `(1 - w)` metric is zero: the vectors
`(1 - W)⁻¹ σ_T` of the active triples with a positive multiplier span the kernel of the chart.
This is the spanning law of the flipped crux, pulled back through the transported selection. -/
theorem SixThreeCrux.dualSpan_eq_zero_of_card_eq_six
    (hcommute : (chartPointOfDesign crux.design).chart
        * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir
        = chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir * (chartPointOfDesign crux.design).chart)
    (hsix : (chartArgmaxFamily (chartPointOfDesign crux.design)).card = 6)
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hnonneg : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      0 ≤ multiplier triple)
    (x : Fin 6 → ℝ)
    (hker : (chartPointOfDesign crux.design).chart *ᵥ x = 0)
    (hperp : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      0 < multiplier triple →
      ∑ c, x c * (if c ∈ triple then 0
          else ((chartPointOfDesign crux.design).chart *ᵥ tightDir triple) c
            / (1 - levelWeight crux c)) = 0) :
    x = 0 := by
  obtain ⟨htightE, hassemblyE, hannihilatorE, hnonnegE, hmulSumE, hweightSumE, hcommuteE⟩ :=
    levelFlipCrux_selection crux hcommute htight hassembly hnonneg
  have hsixE : (chartArgmaxFamily (chartPointOfDesign (levelFlipCrux crux).design)).card = 6 := by
    rw [card_chartArgmaxFamily_levelFlipCrux]
    exact hsix
  have hAA : scaledAtomRows (levelFlipCrux crux).design
      * (scaledAtomRows (levelFlipCrux crux).design)ᵀ = levelFlipChart crux := by
    rw [scaledAtomRows_mul_transpose]
    show (chartPointOfDesign (levelFlipCrux crux).design).chart = levelFlipChart crux
    rw [chartPointOfDesign_levelFlipCrux]
    rfl
  have hfix : levelFlipChart crux *ᵥ dualRangeVec crux x = dualRangeVec crux x :=
    levelFlipChart_mulVec_dualRangeVec crux x hker
  have hpair : ∀ y : Fin 6 → ℝ,
      ((scaledAtomRows (levelFlipCrux crux).design)ᵀ *ᵥ dualRangeVec crux x)
        ⬝ᵥ ((scaledAtomRows (levelFlipCrux crux).design)ᵀ *ᵥ y)
      = dualRangeVec crux x ⬝ᵥ y := by
    intro y
    rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
      Matrix.mulVec_mulVec, hAA, hfix]
  -- the dual orthogonality at every complement of a positive block
  have hperpE : ∀ selected ∈ chartArgmaxFamily (chartPointOfDesign (levelFlipCrux crux).design),
      0 < flipMultiplier crux tightDir multiplier selected →
      ((scaledAtomRows (levelFlipCrux crux).design)ᵀ *ᵥ dualRangeVec crux x)
        ⬝ᵥ ((scaledAtomRows (levelFlipCrux crux).design)ᵀ
          *ᵥ flipTightDir crux tightDir selected) = 0 := by
    intro selected hmemE hposE
    rw [chartArgmaxFamily_levelFlipCrux] at hmemE
    obtain ⟨triple, hmem, hsel⟩ := Finset.mem_image.mp hmemE
    subst hsel
    have hpos : 0 < multiplier triple := (flipMultiplier_pos_iff crux htight hmem).mp hposE
    rw [hpair]
    have hterm : ∀ c : Fin 6,
        dualRangeVec crux x c * scaledSpill crux tightDir triple c
          = -(x c * (if c ∈ triple then 0
              else ((chartPointOfDesign crux.design).chart *ᵥ tightDir triple) c
                / (1 - levelWeight crux c))) := by
      intro c
      have hpos' : 0 < levelWeight crux c * (1 - levelWeight crux c) :=
        mul_pos (levelWeight_pos crux c) (sub_pos.mpr (levelWeight_lt_one crux c))
      have hsq : Real.sqrt (levelWeight crux c * (1 - levelWeight crux c))
          * Real.sqrt (levelWeight crux c * (1 - levelWeight crux c))
          = levelWeight crux c * (1 - levelWeight crux c) := Real.mul_self_sqrt hpos'.le
      have hsne : Real.sqrt (levelWeight crux c * (1 - levelWeight crux c)) ≠ 0 :=
        (levelScaling_apply_pos crux c).ne'
      have hwne : levelWeight crux c ≠ 0 := (levelWeight_pos crux c).ne'
      have h1ne : (1 : ℝ) - levelWeight crux c ≠ 0 :=
        (sub_pos.mpr (levelWeight_lt_one crux c)).ne'
      rw [dualRangeVec_apply crux x hker c, scaledSpill_apply]
      by_cases hc : c ∈ triple
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hc), levelSpill_apply_of_mem crux htight hmem hc]
        ring
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hc),
          levelSpill_apply_of_notMem crux htight hmem hc]
        field_simp
        linear_combination
          (x c * ((chartPointOfDesign crux.design).chart *ᵥ tightDir triple) c) * hsq
    rw [flipTightDir, compl_compl, dotProduct_smul, smul_eq_mul, dotProduct,
      Finset.sum_congr rfl fun c _ => hterm c]
    have hsum : ∑ c : Fin 6, -(x c * (if c ∈ triple then 0
        else ((chartPointOfDesign crux.design).chart *ᵥ tightDir triple) c
          / (1 - levelWeight crux c))) = 0 := by
      rw [Finset.sum_neg_distrib, hperp triple hmem hpos, neg_zero]
    rw [hsum, mul_zero]
  have hnormal : (scaledAtomRows (levelFlipCrux crux).design)ᵀ *ᵥ dualRangeVec crux x = 0 :=
    positiveSpanSixThree (levelFlipCrux crux) (flipTightDir crux tightDir)
      (flipMultiplier crux tightDir multiplier) htightE hassemblyE hannihilatorE hnonnegE
      hmulSumE hweightSumE hcommuteE hsixE _ hperpE
  have hz : dualRangeVec crux x = 0 := by
    rw [← hfix, ← hAA, ← Matrix.mulVec_mulVec, hnormal, Matrix.mulVec_zero]
  funext c
  have hc := congrFun hz c
  rw [dualRangeVec_apply crux x hker c, Pi.zero_apply] at hc
  have hsne : Real.sqrt (levelWeight crux c * (1 - levelWeight crux c)) ≠ 0 :=
    (levelScaling_apply_pos crux c).ne'
  have hwne : levelWeight crux c ≠ 0 := (levelWeight_pos crux c).ne'
  have hc' : (Real.sqrt (levelWeight crux c * (1 - levelWeight crux c)))⁻¹
      * (levelWeight crux c * x c) = 0 := by
    rw [← neg_eq_zero]
    exact hc
  show x c = 0
  rcases mul_eq_zero.mp hc' with hleft | hright
  · exact absurd hleft (inv_ne_zero hsne)
  · rcases mul_eq_zero.mp hright with hw | hx
    · exact absurd hw hwne
    · exact hx

end Gtz
