import Gtz.Ties.CorankOneTieCriterion
import Gtz.Reduction.PolarCrossWitness
import Gtz.Wave.PairDefectLaw

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2000000

/-!
# The share-weight law is a dependency concentration statement

Write `s_c = Gtz.atomShare D c` and `t_c = D.weight c`.  The target
`Gtz.ShareWeightLawSixThree` asks `s_c + t_c < 1` at each label of a primitive
`(6,3)` tie.  This module proves that the inequality at ONE label is EXACTLY
the existence of one concentrated atom dependency, at every size and rank.

## The concentration criterion

Call `mu : Fin m → ℝ` a dependency when `Σ_c (t_c mu_c) • g_c = 0`, and call it
CONCENTRATED at `d` when its weighted energy is below its own square there:
`Σ_c t_c mu_c² < mu_d²`.

* `Gtz.atomShare_add_weight_lt_one_of_dependency_concentration` — a dependency
  concentrated at `d` forces `s_d + t_d < 1`.  The proof is Parseval read at
  `g_d` plus one weighted Cauchy–Schwarz step, and it closes by a
  self-improvement: the negation of the law, fed into the same chain, returns
  the law.
* `Gtz.concentrationRow` — the canonical candidate,
  `mu_c = [c = d]/t_d − g_c ⬝ᵥ g_d`.  It is a dependency at every design
  (`Gtz.concentrationRow_isDependency`), it is the row
  `Gtz.parsevalRow D d` rescaled by `−1/(t_d t_c)`, and its weighted energy
  EQUALS its own reading at `d`
  (`Gtz.sum_weight_mul_sq_concentrationRow`, `Gtz.concentrationRow_self`):

    `Σ_c t_c mu_c² = mu_d = 1/t_d − ℓ_d = (1 − s_d)/t_d` .

  That common value is the leverage of the naive Gale co-atom at `d`, so the
  canonical row is concentrated exactly when the co-atom is HEAVY.
* `Gtz.atomShare_add_weight_lt_one_iff_exists_dependency_concentration` — the
  equivalence.  The law at `d` holds iff SOME dependency concentrates at `d`,
  and the canonical row is then a witness.
* `Gtz.shareWeightLawSixThree_iff_forall_dependency_concentration` — the open
  target restated: the share-weight law IS the statement that every label of
  every primitive `(6,3)` tie carries a concentrated dependency.

## The two computable sufficient criteria

* `Gtz.atomShare_add_weight_lt_one_of_triple_expansion` and
  `Gtz.atomShare_add_weight_lt_one_of_bracket_criterion` — the FOUR-SUPPORT
  test.  If `g_d` expands over a basis triple `{x,y,z}` with coefficients whose
  weighted energy `Σ a_i²/t_i` stays below `(1−t_d)/t_d²`, the law holds at
  `d`.  In bracket form the coefficients are the Cramer ratios, so at a `K1`
  dominator the first one is the transverse reading of the ledger
  `Gtz.kOne_transverse_parseval`.
* `Gtz.atomShare_add_weight_lt_one_of_resolventRow_concentration` — the
  RESOLVENT test: the concentration reading of the landed dependency
  `Gtz.resolventRow D d`, whose reading at `d` is `(1−t_d) rho_d − 1`, the
  negative of the sharp share by `Gtz.one_sub_naimarkSharpShare`.

MEASURED (256 bits, near-tie frontier with primitivity floor `0.01` and
leverage cap `50`, 2026-08-27): at law-violating designs the obstruction
`max_C (λ_min(S_C) − 1)` stays above `4.8e-3` and the minimiser is the spike
escape (one label at `s + t ≈ 1.92`, leverage `≈ 1.04`).  On that frontier the
four-support and resolvent margins both go NEGATIVE at heavy outside labels
where the law still holds, so neither sufficient test is the closing argument
there — the canonical row is, exactly.  The realness of the target lives in
WHICH dependencies a tie admits, not in this criterion, which is field-blind
as an equivalence.
-/

namespace Gtz

open Matrix

variable {m k : ℕ}

/-! ## Part 1 — the concentration criterion, one direction -/

/-- Weighted Cauchy–Schwarz on a finite index set: nonnegative weights `w`
inside every factor. -/
theorem sum_weight_mul_mul_sq_le (s : Finset (Fin m)) (w f g : Fin m → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * (f i * g i)) ^ 2
      ≤ (∑ i ∈ s, w i * f i ^ 2) * ∑ i ∈ s, w i * g i ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s
    (fun i => Real.sqrt (w i) * f i) (fun i => Real.sqrt (w i) * g i)
  have hleft : ∀ i ∈ s, (Real.sqrt (w i) * f i) * (Real.sqrt (w i) * g i)
      = w i * (f i * g i) := by
    intro i hi
    have hself := Real.mul_self_sqrt (hw i hi)
    linear_combination (f i * g i) * hself
  have hf : ∀ i ∈ s, (Real.sqrt (w i) * f i) ^ 2 = w i * f i ^ 2 := by
    intro i hi
    have hself := Real.mul_self_sqrt (hw i hi)
    linear_combination (f i ^ 2) * hself
  have hg : ∀ i ∈ s, (Real.sqrt (w i) * g i) ^ 2 = w i * g i ^ 2 := by
    intro i hi
    have hself := Real.mul_self_sqrt (hw i hi)
    linear_combination (g i ^ 2) * hself
  rw [Finset.sum_congr rfl hleft, Finset.sum_congr rfl hf,
    Finset.sum_congr rfl hg] at hcs
  exact hcs

/-- **THE CONCENTRATION CRITERION.**  A dependency of the atoms whose weighted
energy is beaten by its own square at `d` forces the share-weight law at `d`:

  `Σ_c (t_c mu_c) • g_c = 0` and `Σ_c t_c mu_c² < mu_d²` give `s_d + t_d < 1`.

Parseval reads `Σ_c t_c (g_c ⬝ᵥ g_d)² = ℓ_d`, the dependency reads
`t_d mu_d ℓ_d = −Σ_{c≠d} t_c mu_c (g_c ⬝ᵥ g_d)`, and weighted Cauchy–Schwarz
on the erased sum closes against the negated law. -/
theorem atomShare_add_weight_lt_one_of_dependency_concentration
    (D : WeightedDesign m k) (d : Fin m) {mu : Fin m → ℝ}
    (hdep : ∑ c, (D.weight c * mu c) • D.atom c = 0)
    (hconc : ∑ c, D.weight c * mu c ^ 2 < mu d ^ 2) :
    atomShare D d + D.weight d < 1 := by
  set E : ℝ := ∑ c, D.weight c * mu c ^ 2 with hE
  set L : ℝ := leverageOf (D.atom d) with hL
  have hterm_nonneg : ∀ c : Fin m, (0 : ℝ) ≤ D.weight c * mu c ^ 2 :=
    fun c => mul_nonneg (D.weight_pos c).le (sq_nonneg _)
  have hEd : D.weight d * mu d ^ 2 ≤ E :=
    Finset.single_le_sum (fun c _ => hterm_nonneg c) (Finset.mem_univ d)
  have hmud : mu d ^ 2 ≠ 0 := by
    intro hzero
    rw [hzero] at hconc
    have : (0 : ℝ) ≤ E := Finset.sum_nonneg fun c _ => hterm_nonneg c
    linarith
  have hmudpos : 0 < mu d ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hmud)
  have htd : D.weight d < 1 := by
    nlinarith [hEd, hconc, hmudpos]
  -- the dependency read at the probe `g_d`
  have hpair : ∑ c, D.weight c * mu c * (D.atom c ⬝ᵥ D.atom d) = 0 := by
    have hdot := congrArg (fun v : Fin k → ℝ => v ⬝ᵥ D.atom d) hdep
    simp only [sum_dotProduct, smul_dotProduct, smul_eq_mul,
      zero_dotProduct] at hdot
    exact hdot
  -- Parseval read at the probe `g_d`
  have hpars : ∑ c, D.weight c * (D.atom c ⬝ᵥ D.atom d) ^ 2 = L := by
    rw [hL, leverageOf_eq_dotProduct]
    exact sum_weight_mul_sq_dotProduct D (D.atom d)
  have hLnonneg : 0 ≤ L := by
    rw [hL, leverageOf]
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  have hself : D.atom d ⬝ᵥ D.atom d = L := by
    rw [hL, leverageOf_eq_dotProduct]
  -- split the three sums at the label `d`
  have hsplitPair := Finset.sum_erase_add Finset.univ
    (fun c => D.weight c * mu c * (D.atom c ⬝ᵥ D.atom d)) (Finset.mem_univ d)
  rw [hpair, hself] at hsplitPair
  have hsplitPars := Finset.sum_erase_add Finset.univ
    (fun c => D.weight c * (D.atom c ⬝ᵥ D.atom d) ^ 2) (Finset.mem_univ d)
  rw [hpars, hself] at hsplitPars
  have hsplitE := Finset.sum_erase_add Finset.univ
    (fun c => D.weight c * mu c ^ 2) (Finset.mem_univ d)
  rw [← hE] at hsplitE
  -- weighted Cauchy–Schwarz on the erased sum
  have hcs := sum_weight_mul_mul_sq_le (Finset.univ.erase d) D.weight mu
    (fun c => D.atom c ⬝ᵥ D.atom d) (fun c _ => (D.weight_pos c).le)
  have hcsL : (∑ c ∈ Finset.univ.erase d,
      D.weight c * (mu c * (D.atom c ⬝ᵥ D.atom d)))
      = ∑ c ∈ Finset.univ.erase d, D.weight c * mu c * (D.atom c ⬝ᵥ D.atom d) :=
    Finset.sum_congr rfl fun c _ => by ring
  rw [hcsL] at hcs
  -- assemble: the erased sums in terms of the global quantities
  have herasePair : ∑ c ∈ Finset.univ.erase d,
      D.weight c * mu c * (D.atom c ⬝ᵥ D.atom d)
      = -(D.weight d * mu d * L) := by linarith
  have herasePars : ∑ c ∈ Finset.univ.erase d,
      D.weight c * (D.atom c ⬝ᵥ D.atom d) ^ 2 = L - D.weight d * L ^ 2 := by
    linarith
  have heraseE : ∑ c ∈ Finset.univ.erase d, D.weight c * mu c ^ 2
      = E - D.weight d * mu d ^ 2 := by linarith
  rw [herasePair, herasePars, heraseE] at hcs
  -- the self-improving contradiction
  by_contra hcon
  push_neg at hcon
  have hshare : atomShare D d = D.weight d * L := rfl
  rcases eq_or_lt_of_le hLnonneg with hLzero | hLpos
  · -- a zero leverage kills the share, and the weight alone is below one
    rw [hshare, ← hLzero] at hcon
    simp only [mul_zero, zero_add] at hcon
    linarith
  · rw [hshare] at hcon
    have hEmud : 0 ≤ E - D.weight d * mu d ^ 2 := by linarith
    -- `(t_d mu_d L)² ≤ (E − t_d mu_d²) L (1 − s_d) ≤ (E − t_d mu_d²) L t_d`
    have hfactor : L - D.weight d * L ^ 2 = L * (1 - D.weight d * L) := by ring
    have hlaw : 1 - D.weight d * L ≤ D.weight d := by linarith
    have hchain : (D.weight d * mu d * L) ^ 2
        ≤ (E - D.weight d * mu d ^ 2) * (L * D.weight d) := by
      have hstep : (E - D.weight d * mu d ^ 2) * (L * (1 - D.weight d * L))
          ≤ (E - D.weight d * mu d ^ 2) * (L * D.weight d) := by
        have := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hlaw hLpos.le) hEmud
        linarith
      calc (D.weight d * mu d * L) ^ 2
          = (-(D.weight d * mu d * L)) ^ 2 := by ring
        _ ≤ (E - D.weight d * mu d ^ 2) * (L - D.weight d * L ^ 2) := hcs
        _ = (E - D.weight d * mu d ^ 2) * (L * (1 - D.weight d * L)) := by
            rw [hfactor]
        _ ≤ (E - D.weight d * mu d ^ 2) * (L * D.weight d) := hstep
    -- divide by `t_d L > 0` and feed the concentration
    have htdpos := D.weight_pos d
    have hdiv : D.weight d * mu d ^ 2 * L + D.weight d * mu d ^ 2 ≤ E := by
      nlinarith [hchain, mul_pos htdpos hLpos]
    have hfinal : D.weight d * L + D.weight d < 1 := by
      nlinarith [hdiv, hconc, hmudpos]
    linarith

/-! ## Part 2 — the canonical dependency and the equivalence -/

/-- **THE CANONICAL CONCENTRATION ROW** at a label:
`mu_c = [c = d]/t_d − g_c ⬝ᵥ g_d`.  It is `Gtz.parsevalRow D d` rescaled by
`−1/(t_d t_c)` entrywise. -/
noncomputable def concentrationRow (D : WeightedDesign m k) (d c : Fin m) : ℝ :=
  (if c = d then (D.weight d)⁻¹ else 0) - D.atom c ⬝ᵥ D.atom d

/-- The canonical row IS a dependency, at every design and every label:
Parseval reproduces `g_d` from the readings `g_c ⬝ᵥ g_d`. -/
theorem concentrationRow_isDependency (D : WeightedDesign m k) (d : Fin m) :
    ∑ c, (D.weight c * concentrationRow D d c) • D.atom c = 0 := by
  have hsplit : ∀ c : Fin m,
      (D.weight c * concentrationRow D d c) • D.atom c
        = (D.weight c * (if c = d then (D.weight d)⁻¹ else 0)) • D.atom c
          - (D.weight c * (D.atom c ⬝ᵥ D.atom d)) • D.atom c := by
    intro c
    rw [concentrationRow, mul_sub, sub_smul]
  simp only [hsplit]
  rw [Finset.sum_sub_distrib, parseval_reproduces D (D.atom d)]
  have hsingle : ∑ c, (D.weight c * (if c = d then (D.weight d)⁻¹ else 0)) • D.atom c
      = D.atom d := by
    rw [Finset.sum_eq_single d]
    · rw [if_pos rfl, mul_inv_cancel₀ (ne_of_gt (D.weight_pos d)), one_smul]
    · intro c _ hne
      rw [if_neg hne, mul_zero, zero_smul]
    · intro hd
      exact absurd (Finset.mem_univ d) hd
  rw [hsingle, sub_self]

/-- The canonical row reads itself at `d` as the co-atom leverage:
`mu_d = 1/t_d − ℓ_d = (1 − s_d)/t_d`. -/
theorem concentrationRow_self (D : WeightedDesign m k) (d : Fin m) :
    concentrationRow D d d = (D.weight d)⁻¹ - leverageOf (D.atom d) := by
  rw [concentrationRow, if_pos rfl, leverageOf_eq_dotProduct]

/-- **THE SELF-ENERGY LAW.**  The weighted energy of the canonical row equals
its own reading at `d`:

  `Σ_c t_c mu_c² = 1/t_d − ℓ_d` .

The square expands into the inverse-weight mass, minus twice the reproducing
reading, plus the Parseval energy — and the last two collapse to `−ℓ_d`. -/
theorem sum_weight_mul_sq_concentrationRow (D : WeightedDesign m k) (d : Fin m) :
    ∑ c, D.weight c * concentrationRow D d c ^ 2
      = (D.weight d)⁻¹ - leverageOf (D.atom d) := by
  have htd := D.weight_pos d
  have hexpand : ∀ c : Fin m, D.weight c * concentrationRow D d c ^ 2
      = D.weight c * (if c = d then (D.weight d)⁻¹ else 0) ^ 2
        - 2 * (D.weight c * (if c = d then (D.weight d)⁻¹ else 0)
            * (D.atom c ⬝ᵥ D.atom d))
        + D.weight c * (D.atom c ⬝ᵥ D.atom d) ^ 2 := by
    intro c
    rw [concentrationRow]
    ring
  simp only [hexpand]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hsq : ∑ c, D.weight c * (if c = d then (D.weight d)⁻¹ else 0) ^ 2
      = (D.weight d)⁻¹ := by
    rw [Finset.sum_eq_single d]
    · rw [if_pos rfl, sq, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt htd), one_mul]
    · intro c _ hne
      rw [if_neg hne]
      ring
    · intro hd
      exact absurd (Finset.mem_univ d) hd
  have hcross : ∑ c, 2 * (D.weight c * (if c = d then (D.weight d)⁻¹ else 0)
      * (D.atom c ⬝ᵥ D.atom d)) = 2 * leverageOf (D.atom d) := by
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_eq_single d]
    · rw [if_pos rfl, leverageOf_eq_dotProduct, mul_comm (D.weight d) (D.weight d)⁻¹,
        mul_assoc, inv_mul_cancel_left₀ (ne_of_gt htd)]
    · intro c _ hne
      rw [if_neg hne]
      ring
    · intro hd
      exact absurd (Finset.mem_univ d) hd
  have hpars : ∑ c, D.weight c * (D.atom c ⬝ᵥ D.atom d) ^ 2
      = leverageOf (D.atom d) := by
    rw [leverageOf_eq_dotProduct]
    exact sum_weight_mul_sq_dotProduct D (D.atom d)
  rw [hsq, hcross, hpars]
  ring

/-- **THE LAW PRODUCES ITS OWN WITNESS.**  Under `s_d + t_d < 1` the canonical
row is a concentrated dependency at `d`: its common energy-and-reading value
`kappa = (1 − s_d)/t_d` passes one, and `kappa < kappa²`. -/
theorem exists_dependency_concentration_of_atomShare_add_weight_lt_one
    (D : WeightedDesign m k) (d : Fin m)
    (hlaw : atomShare D d + D.weight d < 1) :
    ∃ mu : Fin m → ℝ, (∑ c, (D.weight c * mu c) • D.atom c = 0)
      ∧ ∑ c, D.weight c * mu c ^ 2 < mu d ^ 2 := by
  refine ⟨concentrationRow D d, concentrationRow_isDependency D d, ?_⟩
  rw [sum_weight_mul_sq_concentrationRow, concentrationRow_self]
  have htd := D.weight_pos d
  have hshare : atomShare D d = D.weight d * leverageOf (D.atom d) := rfl
  have hkappa : 1 < (D.weight d)⁻¹ - leverageOf (D.atom d) := by
    have hexp : D.weight d * ((D.weight d)⁻¹ - leverageOf (D.atom d))
        = 1 - D.weight d * leverageOf (D.atom d) := by
      field_simp
    have hkey : D.weight d * 1
        < D.weight d * ((D.weight d)⁻¹ - leverageOf (D.atom d)) := by
      rw [hexp, mul_one]
      rw [hshare] at hlaw
      linarith
    exact lt_of_mul_lt_mul_left hkey htd.le
  nlinarith [hkappa]

/-- **THE EQUIVALENCE.**  At every design, every size and every rank, the
share-weight law at a label is EXACTLY the existence of a dependency
concentrated there. -/
theorem atomShare_add_weight_lt_one_iff_exists_dependency_concentration
    (D : WeightedDesign m k) (d : Fin m) :
    atomShare D d + D.weight d < 1
      ↔ ∃ mu : Fin m → ℝ, (∑ c, (D.weight c * mu c) • D.atom c = 0)
          ∧ ∑ c, D.weight c * mu c ^ 2 < mu d ^ 2 := by
  constructor
  · exact exists_dependency_concentration_of_atomShare_add_weight_lt_one D d
  · rintro ⟨mu, hdep, hconc⟩
    exact atomShare_add_weight_lt_one_of_dependency_concentration D d hdep hconc

/-- **THE OPEN TARGET, RESTATED.**  `Gtz.ShareWeightLawSixThree` is exactly:
every label of every primitive `(6,3)` tie carries a concentrated dependency. -/
theorem shareWeightLawSixThree_iff_forall_dependency_concentration :
    ShareWeightLawSixThree
      ↔ ∀ D : WeightedDesign 6 3, IsTie D → IsPrimitiveDesign D → ∀ d : Fin 6,
          ∃ mu : Fin 6 → ℝ, (∑ c, (D.weight c * mu c) • D.atom c = 0)
            ∧ ∑ c, D.weight c * mu c ^ 2 < mu d ^ 2 := by
  constructor
  · intro hlaw D htie hprim d
    exact (atomShare_add_weight_lt_one_iff_exists_dependency_concentration D d).mp
      (hlaw D htie hprim d)
  · intro hdep D htie hprim d
    exact (atomShare_add_weight_lt_one_iff_exists_dependency_concentration D d).mpr
      (hdep D htie hprim d)

/-! ## Part 3 — the four-support criterion -/

/-- A weighted single-label sum collapses to its label. -/
theorem sum_weight_single_mul_smul_atom (D : WeightedDesign m k) (p : Fin m)
    (a : ℝ) :
    ∑ c, (D.weight c * (if c = p then a else 0)) • D.atom c
      = (D.weight p * a) • D.atom p := by
  rw [Finset.sum_eq_single p]
  · rw [if_pos rfl]
  · intro c _ hne
    rw [if_neg hne, mul_zero, zero_smul]
  · intro hp
    exact absurd (Finset.mem_univ p) hp

/-- **THE FOUR-SUPPORT CRITERION.**  If `g_d` expands over three other atoms
with coefficients whose weighted energy stays below `(1 − t_d)/t_d²`,

  `a_x²/t_x + a_y²/t_y + a_z²/t_z < (1 − t_d)/t_d²` ,

then the share-weight law holds at `d`.  The witness dependency is supported
on the four labels only. -/
theorem atomShare_add_weight_lt_one_of_triple_expansion
    (D : WeightedDesign m k) {x y z d : Fin m}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hdx : d ≠ x) (hdy : d ≠ y) (hdz : d ≠ z) {ax ay az : ℝ}
    (hexp : D.atom d = ax • D.atom x + ay • D.atom y + az • D.atom z)
    (hcrit : ax ^ 2 / D.weight x + ay ^ 2 / D.weight y + az ^ 2 / D.weight z
      < (1 - D.weight d) / D.weight d ^ 2) :
    atomShare D d + D.weight d < 1 := by
  have htd := D.weight_pos d
  have htx := D.weight_pos x
  have hty := D.weight_pos y
  have htz := D.weight_pos z
  set mu : Fin m → ℝ := fun c =>
    (if c = d then (D.weight d)⁻¹ else 0) - (if c = x then ax / D.weight x else 0)
      - (if c = y then ay / D.weight y else 0)
      - (if c = z then az / D.weight z else 0) with hmu
  have hsplit : ∀ c : Fin m, (D.weight c * mu c) • D.atom c
      = (D.weight c * (if c = d then (D.weight d)⁻¹ else 0)) • D.atom c
        - (D.weight c * (if c = x then ax / D.weight x else 0)) • D.atom c
        - (D.weight c * (if c = y then ay / D.weight y else 0)) • D.atom c
        - (D.weight c * (if c = z then az / D.weight z else 0)) • D.atom c := by
    intro c
    simp only [hmu]
    simp only [mul_sub, sub_smul]
  have hdep : ∑ c, (D.weight c * mu c) • D.atom c = 0 := by
    simp only [hsplit]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      sum_weight_single_mul_smul_atom D d, sum_weight_single_mul_smul_atom D x,
      sum_weight_single_mul_smul_atom D y, sum_weight_single_mul_smul_atom D z,
      mul_inv_cancel₀ (ne_of_gt htd), one_smul]
    have hx' : D.weight x * (ax / D.weight x) = ax := by field_simp
    have hy' : D.weight y * (ay / D.weight y) = ay := by field_simp
    have hz' : D.weight z * (az / D.weight z) = az := by field_simp
    rw [hx', hy', hz', hexp]
    abel
  -- the energy of the four-supported row
  have hmud : mu d = (D.weight d)⁻¹ := by
    simp only [hmu, if_neg hdx, if_neg hdy, if_neg hdz]
    norm_num
  have hmux : mu x = -(ax / D.weight x) := by
    simp only [hmu, if_neg (Ne.symm hdx), if_neg hxy, if_neg hxz]
    norm_num
  have hmuy : mu y = -(ay / D.weight y) := by
    simp only [hmu, if_neg (Ne.symm hdy), if_neg (Ne.symm hxy), if_neg hyz]
    norm_num
  have hmuz : mu z = -(az / D.weight z) := by
    simp only [hmu, if_neg (Ne.symm hdz), if_neg (Ne.symm hxz), if_neg (Ne.symm hyz)]
    norm_num
  have hmuother : ∀ c : Fin m, c ≠ d → c ≠ x → c ≠ y → c ≠ z → mu c = 0 := by
    intro c hcd hcx hcy hcz
    simp only [hmu, if_neg hcd, if_neg hcx, if_neg hcy, if_neg hcz]
    norm_num
  have henergy : ∑ c, D.weight c * mu c ^ 2
      = (D.weight d)⁻¹ + ax ^ 2 / D.weight x + ay ^ 2 / D.weight y
        + az ^ 2 / D.weight z := by
    have hdx' : d ∈ Finset.univ.erase x ∧ d ∈ (Finset.univ.erase x).erase y
        ∧ d ∈ ((Finset.univ.erase x).erase y).erase z := by
      refine ⟨Finset.mem_erase.mpr ⟨hdx, Finset.mem_univ d⟩,
        Finset.mem_erase.mpr ⟨hdy, Finset.mem_erase.mpr ⟨hdx, Finset.mem_univ d⟩⟩,
        Finset.mem_erase.mpr ⟨hdz, Finset.mem_erase.mpr
          ⟨hdy, Finset.mem_erase.mpr ⟨hdx, Finset.mem_univ d⟩⟩⟩⟩
    have hstep1 := Finset.sum_erase_add Finset.univ
      (fun c => D.weight c * mu c ^ 2) (Finset.mem_univ x)
    have hstep2 := Finset.sum_erase_add (Finset.univ.erase x)
      (fun c => D.weight c * mu c ^ 2)
      (Finset.mem_erase.mpr ⟨Ne.symm hxy, Finset.mem_univ y⟩)
    have hstep3 := Finset.sum_erase_add ((Finset.univ.erase x).erase y)
      (fun c => D.weight c * mu c ^ 2)
      (Finset.mem_erase.mpr ⟨Ne.symm hyz,
        Finset.mem_erase.mpr ⟨Ne.symm hxz, Finset.mem_univ z⟩⟩)
    have hstep4 := Finset.sum_erase_add (((Finset.univ.erase x).erase y).erase z)
      (fun c => D.weight c * mu c ^ 2) hdx'.2.2
    have htail : ∑ c ∈ ((((Finset.univ.erase x).erase y).erase z).erase d),
        D.weight c * mu c ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun c hc => ?_
      have h1 := Finset.mem_erase.mp hc
      have h2 := Finset.mem_erase.mp h1.2
      have h3 := Finset.mem_erase.mp h2.2
      have h4 := Finset.mem_erase.mp h3.2
      rw [hmuother c h1.1 h4.1 h3.1 h2.1]
      ring
    rw [htail] at hstep4
    rw [hmud] at hstep4
    rw [← hstep1, ← hstep2, ← hstep3, ← hstep4, hmux, hmuy, hmuz]
    have hxsq : D.weight x * (-(ax / D.weight x)) ^ 2 = ax ^ 2 / D.weight x := by
      field_simp
    have hysq : D.weight y * (-(ay / D.weight y)) ^ 2 = ay ^ 2 / D.weight y := by
      field_simp
    have hzsq : D.weight z * (-(az / D.weight z)) ^ 2 = az ^ 2 / D.weight z := by
      field_simp
    have hdsq : D.weight d * ((D.weight d)⁻¹) ^ 2 = (D.weight d)⁻¹ := by
      field_simp
    rw [hxsq, hysq, hzsq, hdsq]
    ring
  have hconc : ∑ c, D.weight c * mu c ^ 2 < mu d ^ 2 := by
    rw [henergy, hmud]
    have hinv : ((D.weight d)⁻¹) ^ 2 = (D.weight d)⁻¹ + (1 - D.weight d) / D.weight d ^ 2 := by
      field_simp
      ring
    rw [hinv]
    linarith
  exact atomShare_add_weight_lt_one_of_dependency_concentration D d hdep hconc

/-! ## Part 4 — the bracket form of the four-support criterion -/

/-- **THE BRACKET CRITERION.**  At rank three, a triple with nonzero bracket
expands every other atom by Cramer ratios, and the four-support criterion
reads on brackets alone:

  `[yzd]²/t_x + [xzd]²/t_y + [xyd]²/t_z < (1 − t_d)·[xyz]²/t_d²`

forces `s_d + t_d < 1`.  At a `K1` dominator the inside bracket obeys the
strict floor `Gtz.kOne_bracket_gt_wedge` and the first numerator is the
transverse reading of `Gtz.kOne_transverse_parseval`, so every quantity here
is already a ledger currency of the stratum. -/
theorem atomShare_add_weight_lt_one_of_bracket_criterion
    (D : WeightedDesign m 3) {x y z d : Fin m}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hdx : d ≠ x) (hdy : d ≠ y) (hdz : d ≠ z)
    (hbr : atomBracket D x y z ≠ 0)
    (hcrit : atomBracket D y z d ^ 2 / D.weight x
        + atomBracket D x z d ^ 2 / D.weight y
        + atomBracket D x y d ^ 2 / D.weight z
      < (1 - D.weight d) * atomBracket D x y z ^ 2 / D.weight d ^ 2) :
    atomShare D d + D.weight d < 1 := by
  set B : ℝ := atomBracket D x y z with hB
  -- Cramer: `[xyz] • g_d = [yzd] • g_x − [xzd] • g_y + [xyd] • g_z`
  have hcramer := tripleBracket_cramer (D.atom x) (D.atom y) (D.atom z) (D.atom d)
  have hexpB : B • D.atom d
      = atomBracket D y z d • D.atom x - atomBracket D x z d • D.atom y
        + atomBracket D x y d • D.atom z := by
    have hzero : atomBracket D y z d • D.atom x - atomBracket D x z d • D.atom y
        + atomBracket D x y d • D.atom z - B • D.atom d = 0 := by
      rw [hB]
      simp only [atomBracket]
      exact hcramer
    exact (eq_of_sub_eq_zero hzero).symm
  have hexp2 : D.atom d = (B⁻¹ * atomBracket D y z d) • D.atom x
      + (-(B⁻¹ * atomBracket D x z d)) • D.atom y
      + (B⁻¹ * atomBracket D x y d) • D.atom z := by
    have hinj := congrArg (fun v : Fin 3 → ℝ => B⁻¹ • v) hexpB
    simp only [smul_smul, smul_sub, smul_add] at hinj
    rw [inv_mul_cancel₀ hbr, one_smul] at hinj
    rw [hinj]
    simp only [neg_smul]
    abel
  refine atomShare_add_weight_lt_one_of_triple_expansion D hxy hxz hyz hdx hdy hdz
    hexp2 ?_
  have hBsq : 0 < B ^ 2 := by positivity
  have htx := D.weight_pos x
  have hty := D.weight_pos y
  have htz := D.weight_pos z
  have hx0 : D.weight x ≠ 0 := ne_of_gt htx
  have hy0 : D.weight y ≠ 0 := ne_of_gt hty
  have hz0 : D.weight z ≠ 0 := ne_of_gt htz
  have hB0 : B ^ 2 ≠ 0 := ne_of_gt hBsq
  have hrw : (B⁻¹ * atomBracket D y z d) ^ 2 / D.weight x
      + (-(B⁻¹ * atomBracket D x z d)) ^ 2 / D.weight y
      + (B⁻¹ * atomBracket D x y d) ^ 2 / D.weight z
      = (atomBracket D y z d ^ 2 / D.weight x
        + atomBracket D x z d ^ 2 / D.weight y
        + atomBracket D x y d ^ 2 / D.weight z) / B ^ 2 := by
    field_simp
  rw [hrw, div_lt_iff₀ hBsq]
  calc atomBracket D y z d ^ 2 / D.weight x + atomBracket D x z d ^ 2 / D.weight y
        + atomBracket D x y d ^ 2 / D.weight z
      < (1 - D.weight d) * B ^ 2 / D.weight d ^ 2 := hcrit
    _ = (1 - D.weight d) / D.weight d ^ 2 * B ^ 2 := by ring

/-! ## Part 5 — the resolvent instance -/

/-- **THE RESOLVENT CONCENTRATION TEST.**  The landed dependency
`Gtz.resolventRow D d` concentrated at `d` forces the law at `d`:

  `Σ_c (Z'_dc)²/t_c < (Z'_dd)²/t_d²` gives `s_d + t_d < 1` ,

with `Z'_dc = (1−t_d)(1−t_c)⟨g_d, W⁻¹ g_c⟩ − (1−t_d)[c=d]` and `W = S_[m] − 1`.
The reading `Z'_dd` is `−(1−t_d)` times the sharp share of
`Gtz.one_sub_naimarkSharpShare`, so this is the exact gate through which sharp
heaviness can reach the law.  MEASURED: on the 256-bit law-violating frontier
this margin goes negative at heavy labels where the law still holds, so the
test is strictly weaker than the canonical row. -/
theorem atomShare_add_weight_lt_one_of_resolventRow_concentration
    (D : WeightedDesign m k) (hm : 2 ≤ m) (d : Fin m)
    (hconc : ∑ c, resolventRow D d c ^ 2 / D.weight c
      < resolventRow D d d ^ 2 / D.weight d ^ 2) :
    atomShare D d + D.weight d < 1 := by
  set mu : Fin m → ℝ := fun c => resolventRow D d c / D.weight c with hmu
  have hdep : ∑ c, (D.weight c * mu c) • D.atom c = 0 := by
    have hrw : ∀ c : Fin m, (D.weight c * mu c) • D.atom c
        = resolventRow D d c • D.atom c := by
      intro c
      rw [hmu]
      congr 1
      have h0 : D.weight c ≠ 0 := ne_of_gt (D.weight_pos c)
      field_simp
    simp only [hrw]
    exact resolventRow_isDependency D hm d
  have henergy : ∑ c, D.weight c * mu c ^ 2
      = ∑ c, resolventRow D d c ^ 2 / D.weight c := by
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hmu]
    have h0 : D.weight c ≠ 0 := ne_of_gt (D.weight_pos c)
    field_simp
  have hmud : mu d ^ 2 = resolventRow D d d ^ 2 / D.weight d ^ 2 := by
    rw [hmu]
    rw [div_pow]
  refine atomShare_add_weight_lt_one_of_dependency_concentration D d hdep ?_
  rw [henergy, hmud]
  exact hconc

end Gtz
