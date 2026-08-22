/-
# The tight-direction weight balance, and the window it pins

A **tight direction** of a subset `C` is a probe on which the domination gap
`subsetSum D C - 1` has zero quadratic form.  Two landed identities read such a
probe.  The gap form (`Gtz.dominationGap_form`) turns tightness into
`sum_{c in C} (g_c . v)^2 = v . v`.  Weighted Parseval
(`Gtz.sum_weight_mul_dotProduct_sq`) reads the same probe against ALL the atoms
and returns the same number `v . v`.

Subtracting the second from the first is the content of this module.

## The balance

    sum_{c in C} (1 - t_c) (g_c . v)^2  =  sum_{c not in C} t_c (g_c . v)^2

`Gtz.tightBalance` proves it.  The hypothesis is one scalar equation.  There is
no domination hypothesis, no unit hypothesis on the probe, no rank hypothesis
and no size hypothesis.  The two sides are the co-weighted reading of the subset
and the weighted reading of its complement, and at a tight direction they agree
exactly.

## The window

The left side is a nonnegative combination of the numbers `1 - t_c` for `c` in
`C`, and tightness makes the combination sum to `v . v`.  A combination lies
between its smallest and its largest entry, so the right side is trapped:

    (1 - tmax) (v . v)  <=  sum_{c not in C} t_c (g_c . v)^2  <=  (1 - tmin) (v . v)

for any `tmax` above and `tmin` below the weights of `C`
(`Gtz.tightWindow_lower`, `Gtz.tightWindow_upper`).  The window depends on the
weights of the SUBSET alone.  Nothing about the complement enters, and nothing
about the atoms enters.

## What the window gives

Dividing the lower bound by the total weight outside `C` names an atom.  Some
atom outside reads the tight direction at least
`(1 - tmax) (v . v) / (sum_{c not in C} t_c)`
(`Gtz.exists_outside_reading_ge_window`).  The floor is built from the weights
only.  `Gtz.exists_outside_reading_gt_of_lt_one` turns it into a strict
over-reading whenever the outside weight total is below one, which holds at
every design with an atom inside `C`.

## The polarised form

The balance holds at every vector of the gap kernel at once, and the kernel
carries a bilinear form, not only a quadratic one.  `Gtz.tightBalance_pair`
polarises it: for kernel vectors `v` and `w`,

    sum_{c in C} (1 - t_c) (g_c . v)(g_c . w) = sum_{c not in C} t_c (g_c . v)(g_c . w)

At a corank-one dominator this says no more than the quadratic form does.  At a
corank-two dominator the kernel is a plane, and the polarised balance is three
equations rather than one.

## Scope

Everything here is stated at general size and general rank.  The `(6,3)`
instances at the end of the module specialise the general statements and add no
hypothesis of their own.
-/
import Gtz.Reduction.RayleighCertificate
import Gtz.Wave.TieStratumClassification
import Gtz.Quantitative.CriticalQuadric
import Gtz.Design.LineFreeConicBridge

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

open Matrix Finset

variable {m k : ℕ}

/-! ## 1. The reading of an atom against a probe -/

/-- **The squared reading** of one atom against a probe. -/
noncomputable def tightReading (D : WeightedDesign m k) (probe : Fin k → ℝ)
    (label : Fin m) : ℝ :=
  (D.atom label ⬝ᵥ probe) ^ 2

theorem tightReading_nonneg (D : WeightedDesign m k) (probe : Fin k → ℝ)
    (label : Fin m) : 0 ≤ tightReading D probe label :=
  sq_nonneg _

theorem tightReading_def (D : WeightedDesign m k) (probe : Fin k → ℝ)
    (label : Fin m) :
    tightReading D probe label = (D.atom label ⬝ᵥ probe) ^ 2 := rfl

/-- Weighted Parseval, in the reading vocabulary. -/
theorem sum_weight_mul_tightReading (D : WeightedDesign m k) (probe : Fin k → ℝ) :
    ∑ label, D.weight label * tightReading D probe label = probe ⬝ᵥ probe := by
  simpa only [tightReading] using sum_weight_mul_dotProduct_sq D probe

/-- The split of weighted Parseval across a subset and its complement. -/
theorem sum_weight_mul_tightReading_split (D : WeightedDesign m k)
    (C : Finset (Fin m)) (probe : Fin k → ℝ) :
    (∑ c ∈ C, D.weight c * tightReading D probe c)
      + ∑ c ∈ Cᶜ, D.weight c * tightReading D probe c = probe ⬝ᵥ probe := by
  rw [Finset.sum_add_sum_compl]
  exact sum_weight_mul_tightReading D probe

/-! ## 2. Tightness -/

/-- **The tightness identity.**  A probe on which the domination gap of `C` has
zero quadratic form has total squared reading from `C` equal to its own squared
length.  No domination hypothesis. -/
theorem sum_tightReading_eq_of_gapForm_zero (D : WeightedDesign m k)
    (C : Finset (Fin m)) (probe : Fin k → ℝ)
    (htight : probe ⬝ᵥ ((subsetSum D C - 1) *ᵥ probe) = 0) :
    ∑ c ∈ C, tightReading D probe c = probe ⬝ᵥ probe := by
  have hform := dominationGap_form D C probe
  rw [htight] at hform
  simp only [tightReading]
  linarith

/-- A kernel vector of the gap is a tight direction. -/
theorem gapForm_zero_of_mulVec_zero (D : WeightedDesign m k) (C : Finset (Fin m))
    (probe : Fin k → ℝ) (hker : (subsetSum D C - 1) *ᵥ probe = 0) :
    probe ⬝ᵥ ((subsetSum D C - 1) *ᵥ probe) = 0 := by
  rw [hker, dotProduct_zero]

/-- At a weak dominator, a tight direction lies in the gap kernel. -/
theorem mulVec_zero_of_dominates_of_gapForm_zero (D : WeightedDesign m k)
    (C : Finset (Fin m)) (probe : Fin k → ℝ) (hdom : Dominates D C)
    (htight : probe ⬝ᵥ ((subsetSum D C - 1) *ᵥ probe) = 0) :
    (subsetSum D C - 1) *ᵥ probe = 0 :=
  (Matrix.PosSemidef.dotProduct_mulVec_zero_iff hdom probe).mp
    (by rw [star_trivial]; exact htight)

/-! ## 3. The balance -/

/-- **THE TIGHT-DIRECTION WEIGHT BALANCE.**  At any probe on which the domination
gap of `C` has zero quadratic form, the co-weighted reading of `C` equals the
weighted reading of the complement.

The proof is one subtraction.  Tightness makes the unweighted reading of `C`
equal `v . v`, weighted Parseval makes the weighted reading of everything equal
`v . v`, and the difference of the two statements is the claim.

No domination hypothesis, no unit hypothesis, no rank or size hypothesis. -/
theorem tightBalance (D : WeightedDesign m k) (C : Finset (Fin m))
    (probe : Fin k → ℝ)
    (htight : probe ⬝ᵥ ((subsetSum D C - 1) *ᵥ probe) = 0) :
    ∑ c ∈ C, (1 - D.weight c) * tightReading D probe c
      = ∑ c ∈ Cᶜ, D.weight c * tightReading D probe c := by
  have hin := sum_tightReading_eq_of_gapForm_zero D C probe htight
  have hsplit := sum_weight_mul_tightReading_split D C probe
  have hexpand : ∑ c ∈ C, (1 - D.weight c) * tightReading D probe c
      = (∑ c ∈ C, tightReading D probe c)
        - ∑ c ∈ C, D.weight c * tightReading D probe c := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun c _ => by ring
  rw [hexpand, hin]
  linarith

/-- The balance at a weak dominator, stated from the kernel. -/
theorem tightBalance_of_mulVec_zero (D : WeightedDesign m k) (C : Finset (Fin m))
    (probe : Fin k → ℝ) (hker : (subsetSum D C - 1) *ᵥ probe = 0) :
    ∑ c ∈ C, (1 - D.weight c) * tightReading D probe c
      = ∑ c ∈ Cᶜ, D.weight c * tightReading D probe c :=
  tightBalance D C probe (gapForm_zero_of_mulVec_zero D C probe hker)

/-- Both sides of the balance are nonnegative. -/
theorem tightBalance_nonneg (D : WeightedDesign m k) (C : Finset (Fin m))
    (probe : Fin k → ℝ) :
    0 ≤ ∑ c ∈ Cᶜ, D.weight c * tightReading D probe c :=
  Finset.sum_nonneg fun c _ =>
    mul_nonneg (D.weight_pos c).le (tightReading_nonneg D probe c)

/-! ## 4. The window -/

/-- **THE LOWER EDGE OF THE WINDOW.**  If every weight inside `C` is at most
`weightCap`, the weighted reading of the complement is at least
`(1 - weightCap)` times the squared length of the probe.

The bound reads only the weights of `C`. -/
theorem tightWindow_lower (D : WeightedDesign m k) (C : Finset (Fin m))
    (probe : Fin k → ℝ)
    (htight : probe ⬝ᵥ ((subsetSum D C - 1) *ᵥ probe) = 0)
    {weightCap : ℝ} (hcap : ∀ c ∈ C, D.weight c ≤ weightCap) :
    (1 - weightCap) * (probe ⬝ᵥ probe)
      ≤ ∑ c ∈ Cᶜ, D.weight c * tightReading D probe c := by
  have hbal := tightBalance D C probe htight
  have hin := sum_tightReading_eq_of_gapForm_zero D C probe htight
  have hmono : ∑ c ∈ C, (1 - weightCap) * tightReading D probe c
      ≤ ∑ c ∈ C, (1 - D.weight c) * tightReading D probe c := by
    refine Finset.sum_le_sum fun c hc => ?_
    exact mul_le_mul_of_nonneg_right (by linarith [hcap c hc])
      (tightReading_nonneg D probe c)
  rw [← Finset.mul_sum, hin] at hmono
  linarith

/-- **THE UPPER EDGE OF THE WINDOW.**  If every weight inside `C` is at least
`weightFloor`, the weighted reading of the complement is at most
`(1 - weightFloor)` times the squared length of the probe. -/
theorem tightWindow_upper (D : WeightedDesign m k) (C : Finset (Fin m))
    (probe : Fin k → ℝ)
    (htight : probe ⬝ᵥ ((subsetSum D C - 1) *ᵥ probe) = 0)
    {weightFloor : ℝ} (hfloor : ∀ c ∈ C, weightFloor ≤ D.weight c) :
    (∑ c ∈ Cᶜ, D.weight c * tightReading D probe c)
      ≤ (1 - weightFloor) * (probe ⬝ᵥ probe) := by
  have hbal := tightBalance D C probe htight
  have hin := sum_tightReading_eq_of_gapForm_zero D C probe htight
  have hmono : ∑ c ∈ C, (1 - D.weight c) * tightReading D probe c
      ≤ ∑ c ∈ C, (1 - weightFloor) * tightReading D probe c := by
    refine Finset.sum_le_sum fun c hc => ?_
    exact mul_le_mul_of_nonneg_right (by linarith [hfloor c hc])
      (tightReading_nonneg D probe c)
  rw [← Finset.mul_sum, hin] at hmono
  linarith

/-- **THE WINDOW.**  The two edges together. -/
theorem tightWindow (D : WeightedDesign m k) (C : Finset (Fin m))
    (probe : Fin k → ℝ)
    (htight : probe ⬝ᵥ ((subsetSum D C - 1) *ᵥ probe) = 0)
    {weightFloor weightCap : ℝ}
    (hfloor : ∀ c ∈ C, weightFloor ≤ D.weight c)
    (hcap : ∀ c ∈ C, D.weight c ≤ weightCap) :
    (1 - weightCap) * (probe ⬝ᵥ probe)
        ≤ ∑ c ∈ Cᶜ, D.weight c * tightReading D probe c
      ∧ (∑ c ∈ Cᶜ, D.weight c * tightReading D probe c)
        ≤ (1 - weightFloor) * (probe ⬝ᵥ probe) :=
  ⟨tightWindow_lower D C probe htight hcap,
   tightWindow_upper D C probe htight hfloor⟩

/-- The window is nonempty only when the cap is at least the floor.  A design
whose subset weights straddle a value gives the value both ways. -/
theorem weightFloor_le_weightCap_of_nonempty (D : WeightedDesign m k)
    (C : Finset (Fin m)) (hne : C.Nonempty)
    {weightFloor weightCap : ℝ}
    (hfloor : ∀ c ∈ C, weightFloor ≤ D.weight c)
    (hcap : ∀ c ∈ C, D.weight c ≤ weightCap) :
    weightFloor ≤ weightCap := by
  obtain ⟨c, hc⟩ := hne
  exact le_trans (hfloor c hc) (hcap c hc)

/-! ## 5. Naming an atom outside -/

/-- **SOME ATOM OUTSIDE READS THE TIGHT DIRECTION AT LEAST THE WINDOW FLOOR.**
The floor divides the lower window edge by the total weight outside `C`, and it
is built from the weights alone. -/
theorem exists_outside_reading_ge_window (D : WeightedDesign m k)
    (C : Finset (Fin m)) (probe : Fin k → ℝ) (hne : (Cᶜ : Finset (Fin m)).Nonempty)
    (htight : probe ⬝ᵥ ((subsetSum D C - 1) *ᵥ probe) = 0)
    {weightCap : ℝ} (hcap : ∀ c ∈ C, D.weight c ≤ weightCap) :
    ∃ b ∈ (Cᶜ : Finset (Fin m)),
      (1 - weightCap) * (probe ⬝ᵥ probe)
        ≤ (∑ c ∈ Cᶜ, D.weight c) * tightReading D probe b := by
  classical
  obtain ⟨b, hb, hmax⟩ :=
    (Cᶜ : Finset (Fin m)).exists_max_image (fun c => tightReading D probe c) hne
  refine ⟨b, hb, ?_⟩
  have hlow := tightWindow_lower D C probe htight hcap
  have hbound : ∑ c ∈ Cᶜ, D.weight c * tightReading D probe c
      ≤ (∑ c ∈ Cᶜ, D.weight c) * tightReading D probe b := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun c hc =>
      mul_le_mul_of_nonneg_left (hmax c hc) (D.weight_pos c).le
  linarith

/-- The outside weight total is strictly below one whenever `C` has an atom. -/
theorem sum_compl_weight_lt_one (D : WeightedDesign m k) (C : Finset (Fin m))
    (hne : C.Nonempty) : (∑ c ∈ Cᶜ, D.weight c) < 1 := by
  classical
  obtain ⟨a, ha⟩ := hne
  have hsplit : (∑ c ∈ C, D.weight c) + ∑ c ∈ Cᶜ, D.weight c = 1 := by
    rw [Finset.sum_add_sum_compl]
    exact D.weight_sum_one
  have hpos : 0 < ∑ c ∈ C, D.weight c :=
    Finset.sum_pos' (fun c _ => (D.weight_pos c).le) ⟨a, ha, D.weight_pos a⟩
  linarith

/-- **A STRICT OVER-READING FROM THE WEIGHTS ALONE.**  When the probe is not the
zero vector and the weights of `C` are capped strictly below one, some atom
outside `C` reads the tight direction strictly more than the cap deficit allows
on average. -/
theorem exists_outside_reading_gt_of_lt_one (D : WeightedDesign m k)
    (C : Finset (Fin m)) (probe : Fin k → ℝ)
    (hne : C.Nonempty) (hcne : (Cᶜ : Finset (Fin m)).Nonempty)
    (htight : probe ⬝ᵥ ((subsetSum D C - 1) *ᵥ probe) = 0)
    (hprobe : 0 < probe ⬝ᵥ probe)
    {weightCap : ℝ} (hcap : ∀ c ∈ C, D.weight c ≤ weightCap)
    (hlt : weightCap < 1) :
    ∃ b ∈ (Cᶜ : Finset (Fin m)),
      (1 - weightCap) * (probe ⬝ᵥ probe) < tightReading D probe b := by
  obtain ⟨b, hb, hge⟩ :=
    exists_outside_reading_ge_window D C probe hcne htight hcap
  refine ⟨b, hb, ?_⟩
  have houtlt := sum_compl_weight_lt_one D C hne
  have hnn : 0 ≤ tightReading D probe b := tightReading_nonneg D probe b
  have hposlow : 0 < (1 - weightCap) * (probe ⬝ᵥ probe) := by
    apply mul_pos (by linarith) hprobe
  have hxpos : 0 < tightReading D probe b := by
    by_contra hcon
    push_neg at hcon
    have hzero : tightReading D probe b = 0 := le_antisymm hcon hnn
    rw [hzero, mul_zero] at hge
    linarith
  have hkey : (∑ c ∈ Cᶜ, D.weight c) * tightReading D probe b
      < tightReading D probe b := by
    nlinarith [mul_pos (sub_pos.mpr houtlt) hxpos]
  linarith

/-! ## 6. The polarised balance -/

/-- Polarised tightness: two kernel vectors of the gap pair through `C` exactly
as they pair in the ambient space. -/
theorem sum_tightReading_pair_of_mulVec_zero (D : WeightedDesign m k)
    (C : Finset (Fin m)) (left right : Fin k → ℝ)
    (hker : (subsetSum D C - 1) *ᵥ right = 0) :
    ∑ c ∈ C, (D.atom c ⬝ᵥ left) * (D.atom c ⬝ᵥ right) = left ⬝ᵥ right := by
  have hzero : left ⬝ᵥ ((subsetSum D C - 1) *ᵥ right) = 0 := by
    rw [hker, dotProduct_zero]
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec,
    subsetSum_bilinearForm_eq_sum_mul, sub_eq_zero] at hzero
  exact hzero

/-- **THE POLARISED BALANCE.**  At a kernel vector of the gap the balance holds
against every probe, not only against the kernel vector itself.

At a corank-one dominator this repeats the quadratic balance.  At a corank-two
dominator the kernel is a plane and this is three independent equations. -/
theorem tightBalance_pair (D : WeightedDesign m k) (C : Finset (Fin m))
    (left right : Fin k → ℝ) (hker : (subsetSum D C - 1) *ᵥ right = 0) :
    ∑ c ∈ C, (1 - D.weight c) * ((D.atom c ⬝ᵥ left) * (D.atom c ⬝ᵥ right))
      = ∑ c ∈ Cᶜ, D.weight c * ((D.atom c ⬝ᵥ left) * (D.atom c ⬝ᵥ right)) := by
  have hin := sum_tightReading_pair_of_mulVec_zero D C left right hker
  have hall : ∑ label, D.weight label
      * ((D.atom label ⬝ᵥ left) * (D.atom label ⬝ᵥ right)) = left ⬝ᵥ right :=
    sum_weight_mul_dotProduct_pair D left right
  have hsplit : (∑ c ∈ C, D.weight c * ((D.atom c ⬝ᵥ left) * (D.atom c ⬝ᵥ right)))
      + ∑ c ∈ Cᶜ, D.weight c * ((D.atom c ⬝ᵥ left) * (D.atom c ⬝ᵥ right))
      = left ⬝ᵥ right := by
    rw [Finset.sum_add_sum_compl]; exact hall
  have hexpand : ∑ c ∈ C, (1 - D.weight c) * ((D.atom c ⬝ᵥ left) * (D.atom c ⬝ᵥ right))
      = (∑ c ∈ C, (D.atom c ⬝ᵥ left) * (D.atom c ⬝ᵥ right))
        - ∑ c ∈ C, D.weight c * ((D.atom c ⬝ᵥ left) * (D.atom c ⬝ᵥ right)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun c _ => by ring
  rw [hexpand, hin]
  linarith

/-- The quadratic balance is the diagonal of the polarised one. -/
theorem tightBalance_pair_self (D : WeightedDesign m k) (C : Finset (Fin m))
    (probe : Fin k → ℝ) (hker : (subsetSum D C - 1) *ᵥ probe = 0) :
    ∑ c ∈ C, (1 - D.weight c) * tightReading D probe c
      = ∑ c ∈ Cᶜ, D.weight c * tightReading D probe c := by
  have h := tightBalance_pair D C probe probe hker
  simpa only [tightReading, sq] using h

/-! ## 7. The balance at a tie -/

/-- **THE BALANCE AT A WEAK DOMINATOR THAT IS NOT STRICT.**  A weak dominator
whose gap is singular carries a nonzero tight direction, and the balance holds
there.  This is the shape the tie stratum presents. -/
theorem exists_tightBalance_of_dominates_of_not_posDef (D : WeightedDesign m k)
    (C : Finset (Fin m)) (hdom : Dominates D C)
    (hnot : ¬ (subsetSum D C - 1).PosDef) :
    ∃ probe : Fin k → ℝ, probe ≠ 0
      ∧ (subsetSum D C - 1) *ᵥ probe = 0
      ∧ ∑ c ∈ C, (1 - D.weight c) * tightReading D probe c
        = ∑ c ∈ Cᶜ, D.weight c * tightReading D probe c := by
  classical
  obtain ⟨probe, hne, hzero⟩ :=
    exists_tightDirection_of_dominates_not_posDef D C hdom hnot
  refine ⟨probe, hne, mulVec_zero_of_dominates_of_gapForm_zero D C probe hdom hzero,
    tightBalance D C probe hzero⟩

/-- **THE WINDOW AT A TIE.**  Combining the previous statement with the window
gives a nonzero probe whose complement reading is trapped by the subset weights
alone. -/
theorem exists_tightWindow_of_dominates_of_not_posDef (D : WeightedDesign m k)
    (C : Finset (Fin m)) (hdom : Dominates D C)
    (hnot : ¬ (subsetSum D C - 1).PosDef)
    {weightFloor weightCap : ℝ}
    (hfloor : ∀ c ∈ C, weightFloor ≤ D.weight c)
    (hcap : ∀ c ∈ C, D.weight c ≤ weightCap) :
    ∃ probe : Fin k → ℝ, probe ≠ 0
      ∧ (1 - weightCap) * (probe ⬝ᵥ probe)
          ≤ ∑ c ∈ Cᶜ, D.weight c * tightReading D probe c
      ∧ (∑ c ∈ Cᶜ, D.weight c * tightReading D probe c)
          ≤ (1 - weightFloor) * (probe ⬝ᵥ probe) := by
  obtain ⟨probe, hne, hker, _⟩ :=
    exists_tightBalance_of_dominates_of_not_posDef D C hdom hnot
  have htight := gapForm_zero_of_mulVec_zero D C probe hker
  exact ⟨probe, hne, tightWindow_lower D C probe htight hcap,
    tightWindow_upper D C probe htight hfloor⟩

/-! ## 8. The swap gain

The window names an atom outside `C` that reads the tight direction strongly.
Tightness names an atom inside `C` that reads it weakly, because `C.card`
nonnegative readings sum to `v . v`.  Exchanging the two raises the gap form
along the tight direction by the difference, and the difference is positive
under a condition on the weights alone. -/

/-- **AN ATOM OF THE SUBSET READS AT MOST THE AVERAGE.**  Tightness spreads
`v . v` over `C.card` nonnegative readings. -/
theorem exists_member_reading_le_average (D : WeightedDesign m k)
    (C : Finset (Fin m)) (probe : Fin k → ℝ) (hne : C.Nonempty)
    (htight : probe ⬝ᵥ ((subsetSum D C - 1) *ᵥ probe) = 0) :
    ∃ a ∈ C, (C.card : ℝ) * tightReading D probe a ≤ probe ⬝ᵥ probe := by
  classical
  obtain ⟨a, ha, hmin⟩ :=
    C.exists_min_image (fun c => tightReading D probe c) hne
  refine ⟨a, ha, ?_⟩
  have hin := sum_tightReading_eq_of_gapForm_zero D C probe htight
  have hbound : ∑ c ∈ C, tightReading D probe a ≤ ∑ c ∈ C, tightReading D probe c :=
    Finset.sum_le_sum fun c hc => hmin c hc
  rw [Finset.sum_const, nsmul_eq_mul, hin] at hbound
  exact hbound

/-- The reading sum of a one-slot swap. -/
theorem sum_tightReading_swap (D : WeightedDesign m k) (C : Finset (Fin m))
    (probe : Fin k → ℝ) {a b : Fin m} (ha : a ∈ C) (hb : b ∉ C) :
    ∑ c ∈ insert b (C.erase a), tightReading D probe c
      = (∑ c ∈ C, tightReading D probe c)
        - tightReading D probe a + tightReading D probe b := by
  classical
  have hbnot : b ∉ C.erase a := fun hmem => hb (Finset.mem_of_mem_erase hmem)
  rw [Finset.sum_insert hbnot]
  have herase : (∑ c ∈ C.erase a, tightReading D probe c) + tightReading D probe a
      = ∑ c ∈ C, tightReading D probe c := Finset.sum_erase_add C _ ha
  linarith

/-- **THE SWAP GAP FORM AT THE TIGHT DIRECTION.**  Exchanging one atom of `C`
for one atom outside moves the gap form along the tight direction by exactly the
difference of the two readings. -/
theorem swap_gapForm_at_tightDirection (D : WeightedDesign m k)
    (C : Finset (Fin m)) (probe : Fin k → ℝ) {a b : Fin m} (ha : a ∈ C) (hb : b ∉ C)
    (htight : probe ⬝ᵥ ((subsetSum D C - 1) *ᵥ probe) = 0) :
    probe ⬝ᵥ ((subsetSum D (insert b (C.erase a)) - 1) *ᵥ probe)
      = tightReading D probe b - tightReading D probe a := by
  classical
  have hform := dominationGap_form D (insert b (C.erase a)) probe
  have hswap := sum_tightReading_swap D C probe ha hb
  have hin := sum_tightReading_eq_of_gapForm_zero D C probe htight
  simp only [tightReading] at hform hswap hin ⊢
  rw [hform, hswap, hin]
  ring

/-- **THE SWAP GAIN.**  At a tight direction of `C` there is a one-slot swap
whose gap form along that direction is at least the window floor minus the
average reading of `C`. -/
theorem exists_swap_gain (D : WeightedDesign m k) (C : Finset (Fin m))
    (probe : Fin k → ℝ) (hne : C.Nonempty) (hcne : (Cᶜ : Finset (Fin m)).Nonempty)
    (htight : probe ⬝ᵥ ((subsetSum D C - 1) *ᵥ probe) = 0)
    (hcard : 0 < C.card)
    {weightCap : ℝ} (hcap : ∀ c ∈ C, D.weight c ≤ weightCap) :
    ∃ a ∈ C, ∃ b ∈ (Cᶜ : Finset (Fin m)),
      (∑ c ∈ Cᶜ, D.weight c) * (C.card : ℝ)
          * (probe ⬝ᵥ ((subsetSum D (insert b (C.erase a)) - 1) *ᵥ probe))
        ≥ (C.card : ℝ) * ((1 - weightCap) * (probe ⬝ᵥ probe))
          - (∑ c ∈ Cᶜ, D.weight c) * (probe ⬝ᵥ probe) := by
  classical
  obtain ⟨a, ha, havg⟩ := exists_member_reading_le_average D C probe hne htight
  obtain ⟨b, hb, hbig⟩ :=
    exists_outside_reading_ge_window D C probe hcne htight hcap
  have hbnot : b ∉ C := by
    simpa only [Finset.mem_compl] using hb
  refine ⟨a, ha, b, hb, ?_⟩
  rw [swap_gapForm_at_tightDirection D C probe ha hbnot htight]
  have houtnn : 0 ≤ ∑ c ∈ Cᶜ, D.weight c :=
    Finset.sum_nonneg fun c _ => (D.weight_pos c).le
  have hcardnn : (0 : ℝ) ≤ (C.card : ℝ) := Nat.cast_nonneg _
  nlinarith [hbig, havg, houtnn, hcardnn]

/-- **THE SWAP GAIN IS POSITIVE UNDER A WEIGHT CONDITION.**  When the subset's
weight cap and the complement's weight total satisfy
`C.card * (1 - weightCap) > sum of the complement weights`, the swap strictly
raises the gap form along the tight direction. -/
theorem exists_swap_gain_pos (D : WeightedDesign m k) (C : Finset (Fin m))
    (probe : Fin k → ℝ) (hne : C.Nonempty) (hcne : (Cᶜ : Finset (Fin m)).Nonempty)
    (htight : probe ⬝ᵥ ((subsetSum D C - 1) *ᵥ probe) = 0)
    (hcard : 0 < C.card) (hprobe : 0 < probe ⬝ᵥ probe)
    {weightCap : ℝ} (hcap : ∀ c ∈ C, D.weight c ≤ weightCap)
    (hgain : (∑ c ∈ Cᶜ, D.weight c) < (C.card : ℝ) * (1 - weightCap)) :
    ∃ a ∈ C, ∃ b ∈ (Cᶜ : Finset (Fin m)),
      0 < probe ⬝ᵥ ((subsetSum D (insert b (C.erase a)) - 1) *ᵥ probe) := by
  classical
  obtain ⟨a, ha, b, hb, hbound⟩ :=
    exists_swap_gain D C probe hne hcne htight hcard hcap
  refine ⟨a, ha, b, hb, ?_⟩
  have houtpos : 0 < ∑ c ∈ Cᶜ, D.weight c :=
    Finset.sum_pos (fun c _ => D.weight_pos c) hcne
  have hcardpos : (0 : ℝ) < (C.card : ℝ) := by exact_mod_cast hcard
  have hSn : 0 < (∑ c ∈ Cᶜ, D.weight c) * (C.card : ℝ) := mul_pos houtpos hcardpos
  by_contra hcon
  push_neg at hcon
  nlinarith [hbound, mul_pos hprobe (sub_pos.mpr hgain),
    mul_nonneg hSn.le (neg_nonneg.mpr hcon)]

/-! ## 9. The `(6,3)` instances -/

/-- The balance at `(6,3)`, at any tight direction of any triple. -/
theorem tightBalance_sixThree (D : WeightedDesign 6 3) (C : Finset (Fin 6))
    (probe : Fin 3 → ℝ)
    (htight : probe ⬝ᵥ ((subsetSum D C - 1) *ᵥ probe) = 0) :
    ∑ c ∈ C, (1 - D.weight c) * tightReading D probe c
      = ∑ c ∈ Cᶜ, D.weight c * tightReading D probe c :=
  tightBalance D C probe htight

/-- The window at `(6,3)`, at any tight direction of any triple. -/
theorem tightWindow_sixThree (D : WeightedDesign 6 3) (C : Finset (Fin 6))
    (probe : Fin 3 → ℝ)
    (htight : probe ⬝ᵥ ((subsetSum D C - 1) *ᵥ probe) = 0)
    {weightFloor weightCap : ℝ}
    (hfloor : ∀ c ∈ C, weightFloor ≤ D.weight c)
    (hcap : ∀ c ∈ C, D.weight c ≤ weightCap) :
    (1 - weightCap) * (probe ⬝ᵥ probe)
        ≤ ∑ c ∈ Cᶜ, D.weight c * tightReading D probe c
      ∧ (∑ c ∈ Cᶜ, D.weight c * tightReading D probe c)
        ≤ (1 - weightFloor) * (probe ⬝ᵥ probe) :=
  tightWindow D C probe htight hfloor hcap

/-- **THE `(6,3)` TIE WINDOW.**  At a `(6,3)` tie every weak dominator supplies a
nonzero probe whose complement reading is trapped between the two edges built
from that dominator's three weights. -/
theorem exists_tightWindow_sixThree_of_isTie (D : WeightedDesign 6 3)
    (htie : IsTie D) {weightFloor weightCap : ℝ} :
    ∃ C : Finset (Fin 6), C.card = 3 ∧
      ((∀ c ∈ C, weightFloor ≤ D.weight c) → (∀ c ∈ C, D.weight c ≤ weightCap) →
        ∃ probe : Fin 3 → ℝ, probe ≠ 0
          ∧ (1 - weightCap) * (probe ⬝ᵥ probe)
              ≤ ∑ c ∈ Cᶜ, D.weight c * tightReading D probe c
          ∧ (∑ c ∈ Cᶜ, D.weight c * tightReading D probe c)
              ≤ (1 - weightFloor) * (probe ⬝ᵥ probe)) := by
  obtain ⟨⟨C, hcard, hdom⟩, hnostrict⟩ := htie
  refine ⟨C, hcard, fun hfloor hcap => ?_⟩
  exact exists_tightWindow_of_dominates_of_not_posDef D C hdom
    (hnostrict C hcard) hfloor hcap

end Gtz
