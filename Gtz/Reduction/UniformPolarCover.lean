/-
# The polar budget cover at rank three

An atom of a weighted design of rank three is the POLE of this file.  Let `t` be its weight and
let `l` be its leverage.  The polar budget is the inequality `(2 + t) / 3 <= t * l`.  At the
uniform weight `1/6` of a `(6,3)` design it is `l >= 13/3`, that is `P_aa >= 13/18`.

## The result

`Gtz.exists_dominating_triple_mem_of_polarBudget`: an atom inside the polar budget is a member of
a dominating triple.  The proof uses the theorem `Gtz.gtz_rank_two` one time.

## The proof

Let `e` be the unit vector along the pole, and let `q = l - 1`.  Each other atom `g_j` has the
coupling `z_j = g_j . e` and a planar part in the plane orthogonal to `e`.

1. The planar parts are a weighted design of rank two on the other labels, with the weights
   `t_j (q + 2 z_j^2) / q` divided by their total.  The total is
   `1 - t + (2 / q)(1 - t l)`, and the polar budget gives a total of one or less.
2. `Gtz.gtz_rank_two` gives a dominating pair of this planar design.
3. For a probe `s e + w` with `w` orthogonal to `e`, the form of the triple is
   `q s^2 + sum (s z_j + b_j)^2 - |w|^2`, with `b_j = g_j . w`.  The planar pair gives
   `|w|^2 <= sum r_j b_j^2` with `r_j (q + 2 z_j^2) <= q`.  The completed square
   `(q + 2 z^2)((s z + b)^2 + (q/2) s^2) - q b^2 = (1/2)(2 z b + (q + 2 z^2) s)^2` closes the
   proof for each of the two atoms.

## The dual cover and the window

`Gtz.exists_dominating_triple_not_mem_of_uniform_diagonal`: at a uniform `(6,3)` design, some
dominating triple does not contain an atom with `P_dd <= 5/18`.  The Naimark dual has the projector
`1 - P`, and the cover of the dual gives the complement of the triple.

`Gtz.exists_dominating_triple_of_uniform_diagonal_outside`: a uniform `(6,3)` design with a
diagonal entry `>= 13/18` or `<= 5/18` has a dominating triple.  The open part of the uniform cell
is `5/18 < P_cc < 13/18` for each label.

The file makes no change to a declaration of the tree.
-/
import Mathlib
import Gtz.Reduction.PolarCoverDescent
import Gtz.Wave.AbundantCoveringLaw
import Gtz.Wave.GaleSelfDualCell
import Gtz.Reduction.UniformTopTwoChain

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix Finset

variable {n : ℕ}

/-! ## 1. The completed square of the tilt -/

/-- **THE COMPLETED SQUARE OF THE TILT.**  Let `ratio * (excess + 2 * coupling ^ 2) <= excess`.
Then the planar term `ratio * plane ^ 2` is at most the square of the full reading plus one half
of the excess of the pole. -/
theorem polarBudget_square_le {excess coupling plane normalCoord ratio : ℝ}
    (hexcess : 0 < excess) (hratio : ratio * (excess + 2 * coupling ^ 2) ≤ excess) :
    ratio * plane ^ 2
      ≤ (normalCoord * coupling + plane) ^ 2 + excess / 2 * normalCoord ^ 2 := by
  have hden : 0 < excess + 2 * coupling ^ 2 := by positivity
  have hkey : (excess + 2 * coupling ^ 2)
        * ((normalCoord * coupling + plane) ^ 2 + excess / 2 * normalCoord ^ 2
          - ratio * plane ^ 2)
      = 1 / 2 * (2 * coupling * plane + (excess + 2 * coupling ^ 2) * normalCoord) ^ 2
        + (excess - ratio * (excess + 2 * coupling ^ 2)) * plane ^ 2 := by ring
  have hslack : 0 ≤ (excess - ratio * (excess + 2 * coupling ^ 2)) * plane ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg plane)
  have hsquare : 0 ≤ 1 / 2 * (2 * coupling * plane
      + (excess + 2 * coupling ^ 2) * normalCoord) ^ 2 := by positivity
  have hnonneg : 0 ≤ (excess + 2 * coupling ^ 2)
        * ((normalCoord * coupling + plane) ^ 2 + excess / 2 * normalCoord ^ 2
          - ratio * plane ^ 2) := by
    rw [hkey]
    linarith
  have hfactor := (mul_nonneg_iff_of_pos_left hden).mp hnonneg
  linarith

/-! ## 2. The planar design of the budget -/

/-- The weight of a label of the planar design, before the division by the total.  The label
`i` is the label `pole.succAbove i` of the design. -/
noncomputable def polarBudgetWeight (D : WeightedDesign (n + 1) 3) (pole : Fin (n + 1))
    (normal : Fin 3 → ℝ) (excess : ℝ) (i : Fin n) : ℝ :=
  D.weight (pole.succAbove i)
    * ((excess + 2 * (D.atom (pole.succAbove i) ⬝ᵥ normal) ^ 2) / excess)

/-- Each weight of the planar design is positive. -/
theorem polarBudgetWeight_pos (D : WeightedDesign (n + 1) 3) (pole : Fin (n + 1))
    (normal : Fin 3 → ℝ) {excess : ℝ} (hexcess : 0 < excess) (i : Fin n) :
    0 < polarBudgetWeight D pole normal excess i := by
  rw [polarBudgetWeight]
  exact mul_pos (D.weight_pos _) (div_pos (by positivity) hexcess)

/-- The total of the weights of the planar design, before the division. -/
noncomputable def polarBudgetTotal (D : WeightedDesign (n + 1) 3) (pole : Fin (n + 1))
    (normal : Fin 3 → ℝ) (excess : ℝ) : ℝ :=
  ∑ i : Fin n, polarBudgetWeight D pole normal excess i

/-- The total is positive when the design has a label other than the pole. -/
theorem polarBudgetTotal_pos (D : WeightedDesign (n + 1) 3) (pole : Fin (n + 1))
    (normal : Fin 3 → ℝ) {excess : ℝ} (hn : 0 < n) (hexcess : 0 < excess) :
    0 < polarBudgetTotal D pole normal excess := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  exact Finset.sum_pos (fun i _ => polarBudgetWeight_pos D pole normal hexcess i)
    Finset.univ_nonempty

/-- **THE TOTAL OF THE BUDGET.**  Parseval along `normal` gives the total in closed form. -/
theorem polarBudgetTotal_eq (D : WeightedDesign (n + 1) 3) (pole : Fin (n + 1))
    (normal : Fin 3 → ℝ) {excess : ℝ} (hexcess : excess ≠ 0) :
    polarBudgetTotal D pole normal excess
      = (1 - D.weight pole)
        + 2 / excess
          * (normal ⬝ᵥ normal - D.weight pole * (D.atom pole ⬝ᵥ normal) ^ 2) := by
  have hmass := Fin.sum_univ_succAbove D.weight pole
  rw [D.weight_sum_one] at hmass
  have hparseval := dotProduct_eq_sum_weight_mul_pair D normal normal
  rw [Fin.sum_univ_succAbove _ pole] at hparseval
  have hsplit : polarBudgetTotal D pole normal excess
      = ∑ i : Fin n, D.weight (pole.succAbove i)
        + 2 / excess * ∑ i : Fin n, D.weight (pole.succAbove i)
            * ((D.atom (pole.succAbove i) ⬝ᵥ normal)
              * (D.atom (pole.succAbove i) ⬝ᵥ normal)) := by
    rw [polarBudgetTotal, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [polarBudgetWeight]
    field_simp
  have hfirst : ∑ i : Fin n, D.weight (pole.succAbove i) = 1 - D.weight pole := by linarith
  have hsecond : ∑ i : Fin n, D.weight (pole.succAbove i)
        * ((D.atom (pole.succAbove i) ⬝ᵥ normal) * (D.atom (pole.succAbove i) ⬝ᵥ normal))
      = normal ⬝ᵥ normal - D.weight pole * (D.atom pole ⬝ᵥ normal) ^ 2 := by
    rw [sq]
    linarith
  rw [hsplit, hfirst, hsecond]

/-- The squared scale of the atom of a label of the planar design. -/
noncomputable def polarBudgetRatio (D : WeightedDesign (n + 1) 3) (pole : Fin (n + 1))
    (normal : Fin 3 → ℝ) (excess : ℝ) (i : Fin n) : ℝ :=
  polarBudgetTotal D pole normal excess * excess
    / (excess + 2 * (D.atom (pole.succAbove i) ⬝ᵥ normal) ^ 2)

/-- The squared scale is not negative. -/
theorem polarBudgetRatio_nonneg (D : WeightedDesign (n + 1) 3) (pole : Fin (n + 1))
    (normal : Fin 3 → ℝ) {excess : ℝ} (hn : 0 < n) (hexcess : 0 < excess) (i : Fin n) :
    0 ≤ polarBudgetRatio D pole normal excess i := by
  rw [polarBudgetRatio]
  exact div_nonneg
    (mul_nonneg (polarBudgetTotal_pos D pole normal hn hexcess).le hexcess.le) (by positivity)

/-- The weight of the planar design times the squared scale is the weight of the design. -/
theorem polarBudgetWeight_div_mul_ratio (D : WeightedDesign (n + 1) 3) (pole : Fin (n + 1))
    (normal : Fin 3 → ℝ) {excess : ℝ} (hn : 0 < n) (hexcess : 0 < excess) (i : Fin n) :
    polarBudgetWeight D pole normal excess i / polarBudgetTotal D pole normal excess
        * polarBudgetRatio D pole normal excess i
      = D.weight (pole.succAbove i) := by
  have htotal : polarBudgetTotal D pole normal excess ≠ 0 :=
    (polarBudgetTotal_pos D pole normal hn hexcess).ne'
  have hden : excess + 2 * (D.atom (pole.succAbove i) ⬝ᵥ normal) ^ 2 ≠ 0 := by positivity
  have hexcessNe : excess ≠ 0 := hexcess.ne'
  rw [polarBudgetWeight, polarBudgetRatio]
  field_simp

/-- The squared scale times its denominator is the total times the excess. -/
theorem polarBudgetRatio_mul (D : WeightedDesign (n + 1) 3) (pole : Fin (n + 1))
    (normal : Fin 3 → ℝ) {excess : ℝ} (hexcess : 0 < excess) (i : Fin n) :
    polarBudgetRatio D pole normal excess i
        * (excess + 2 * (D.atom (pole.succAbove i) ⬝ᵥ normal) ^ 2)
      = polarBudgetTotal D pole normal excess * excess := by
  have hden : excess + 2 * (D.atom (pole.succAbove i) ⬝ᵥ normal) ^ 2 ≠ 0 := by positivity
  rw [polarBudgetRatio]
  exact div_mul_cancel₀ _ hden

/-- **THE PLANAR DESIGN OF THE BUDGET.**  The labels are the labels of the design other than the
pole.  The atom of a label is its planar part along an orthonormal frame of the plane orthogonal
to the pole, times the square root of `Gtz.polarBudgetRatio`.  The weights are
`Gtz.polarBudgetWeight` divided by `Gtz.polarBudgetTotal`.  It is a weighted design of rank
two. -/
noncomputable def polarBudgetDesign (D : WeightedDesign (n + 1) 3) (pole : Fin (n + 1))
    (frame : Fin 2 → Fin 3 → ℝ) (normal : Fin 3 → ℝ) (excess : ℝ)
    (hn : 0 < n) (hexcess : 0 < excess)
    (horthonormal : ∀ μ ν : Fin 2, frame μ ⬝ᵥ frame ν = if μ = ν then 1 else 0)
    (hpoleFlat : ∀ μ : Fin 2, D.atom pole ⬝ᵥ frame μ = 0) : WeightedDesign n 2 where
  atom := fun i μ => Real.sqrt (polarBudgetRatio D pole normal excess i)
    * (D.atom (pole.succAbove i) ⬝ᵥ frame μ)
  weight := fun i =>
    polarBudgetWeight D pole normal excess i / polarBudgetTotal D pole normal excess
  weight_pos := fun i => div_pos (polarBudgetWeight_pos D pole normal hexcess i)
    (polarBudgetTotal_pos D pole normal hn hexcess)
  weight_sum_one := by
    rw [← Finset.sum_div]
    exact div_self (polarBudgetTotal_pos D pole normal hn hexcess).ne'
  isParseval := by
    ext μ ν
    rw [Matrix.sum_apply, Matrix.one_apply, ← horthonormal μ ν,
      dotProduct_eq_sum_weight_mul_pair D (frame μ) (frame ν), Fin.sum_univ_succAbove _ pole,
      hpoleFlat μ, zero_mul, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.smul_apply, atomMatrix, Matrix.vecMulVec_apply, smul_eq_mul]
    have hsq : Real.sqrt (polarBudgetRatio D pole normal excess i) ^ 2
        = polarBudgetRatio D pole normal excess i :=
      Real.sq_sqrt (polarBudgetRatio_nonneg D pole normal hn hexcess i)
    have hmul := polarBudgetWeight_div_mul_ratio D pole normal hn hexcess i
    calc polarBudgetWeight D pole normal excess i / polarBudgetTotal D pole normal excess
          * (Real.sqrt (polarBudgetRatio D pole normal excess i)
              * (D.atom (pole.succAbove i) ⬝ᵥ frame μ)
            * (Real.sqrt (polarBudgetRatio D pole normal excess i)
              * (D.atom (pole.succAbove i) ⬝ᵥ frame ν)))
        = polarBudgetWeight D pole normal excess i / polarBudgetTotal D pole normal excess
            * Real.sqrt (polarBudgetRatio D pole normal excess i) ^ 2
            * ((D.atom (pole.succAbove i) ⬝ᵥ frame μ)
              * (D.atom (pole.succAbove i) ⬝ᵥ frame ν)) := by ring
      _ = D.weight (pole.succAbove i)
            * ((D.atom (pole.succAbove i) ⬝ᵥ frame μ)
              * (D.atom (pole.succAbove i) ⬝ᵥ frame ν)) := by rw [hsq, hmul]

/-! ## 3. The cover at an orthonormal frame of the plane -/

/-- **THE POLAR BUDGET COVER AT A FRAME.**  Let the pole be `root` times the unit vector `normal`,
and let `frame` be an orthonormal basis of the plane orthogonal to `normal`.  If the pole is
inside the polar budget, some triple that contains the pole dominates. -/
theorem exists_dominating_triple_of_polarFrame (D : WeightedDesign (n + 1) 3)
    (pole : Fin (n + 1)) {normal : Fin 3 → ℝ} {root : ℝ} (frame : Fin 2 → Fin 3 → ℝ)
    (hunit : normal ⬝ᵥ normal = 1)
    (hpoleEq : D.atom pole = root • normal)
    (horthonormal : ∀ μ ν : Fin 2, frame μ ⬝ᵥ frame ν = if μ = ν then 1 else 0)
    (hframeNormal : ∀ μ : Fin 2, frame μ ⬝ᵥ normal = 0)
    (hspans : ∀ w : Fin 3 → ℝ, w ⬝ᵥ normal = 0 → w = ∑ μ : Fin 2, (w ⬝ᵥ frame μ) • frame μ)
    (hbudget : (2 + D.weight pole) / 3 ≤ D.weight pole * root ^ 2) :
    ∃ C : Finset (Fin (n + 1)), C.card = 3 ∧ pole ∈ C ∧ Dominates D C := by
  classical
  have hsize : 3 ≤ n + 1 := rank_le_of_design D
  have hn : 0 < n := by omega
  have hweightPos := D.weight_pos pole
  -- the weight of the pole is less than one
  have hmass := Fin.sum_univ_succAbove D.weight pole
  rw [D.weight_sum_one] at hmass
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hrestPos : 0 < ∑ i : Fin n, D.weight (pole.succAbove i) :=
    Finset.sum_pos (fun i _ => D.weight_pos _) Finset.univ_nonempty
  have hweightLt : D.weight pole < 1 := by linarith
  -- the pole is longer than one
  have hlong : 1 < root ^ 2 := by
    by_contra hnot
    push Not at hnot
    have hle : D.weight pole * root ^ 2 ≤ D.weight pole := by nlinarith
    linarith
  obtain ⟨excess, hexcessDef⟩ : ∃ q : ℝ, q = root ^ 2 - 1 := ⟨_, rfl⟩
  have hexcess : 0 < excess := by rw [hexcessDef]; linarith
  -- the readings of the pole
  have hpoleNormal : D.atom pole ⬝ᵥ normal = root := by
    rw [hpoleEq, smul_dotProduct, smul_eq_mul, hunit, mul_one]
  have hpoleFlat : ∀ μ : Fin 2, D.atom pole ⬝ᵥ frame μ = 0 := by
    intro μ
    rw [hpoleEq, smul_dotProduct, smul_eq_mul, dotProduct_comm, hframeNormal μ, mul_zero]
  -- the planar design and its dominating pair
  obtain ⟨planar, hplanar⟩ : ∃ E : WeightedDesign n 2,
      E = polarBudgetDesign D pole frame normal excess hn hexcess horthonormal hpoleFlat :=
    ⟨_, rfl⟩
  obtain ⟨planarPair, hpairCard, hpairDom⟩ := gtz_rank_two n planar
  -- the total of the budget is at most one
  have htotalEq := polarBudgetTotal_eq D pole normal hexcess.ne'
  rw [hunit, hpoleNormal] at htotalEq
  have htotalLe : polarBudgetTotal D pole normal excess ≤ 1 := by
    rw [htotalEq]
    have hstep : 2 / excess * (1 - D.weight pole * root ^ 2) ≤ D.weight pole := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hexcess, hexcessDef]
      nlinarith
    linarith
  -- the triple
  have hinj : Function.Injective pole.succAbove := Fin.succAbove_right_injective
  have hnotMem : pole ∉ planarPair.image pole.succAbove := by
    intro hmem
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hmem
    exact Fin.succAbove_ne pole i hi
  refine ⟨insert pole (planarPair.image pole.succAbove), ?_, Finset.mem_insert_self _ _, ?_⟩
  · rw [Finset.card_insert_of_notMem hnotMem, Finset.card_image_of_injective _ hinj, hpairCard]
  · rw [dominates_iff_forall_probe]
    intro probe
    rw [Finset.sum_insert hnotMem, Finset.sum_image (fun i _ j _ hij => hinj hij)]
    -- the probe has a part along the pole and a part in the plane
    obtain ⟨normalCoord, hnormalCoord⟩ : ∃ s : ℝ, s = probe ⬝ᵥ normal := ⟨_, rfl⟩
    obtain ⟨planePart, hplanePart⟩ : ∃ w : Fin 3 → ℝ, w = probe - normalCoord • normal :=
      ⟨_, rfl⟩
    have hplanePerp : planePart ⬝ᵥ normal = 0 := by
      rw [hplanePart, sub_dotProduct, smul_dotProduct, smul_eq_mul, hunit, mul_one,
        hnormalCoord, sub_self]
    have hprobeEq : probe = planePart + normalCoord • normal := by
      rw [hplanePart, sub_add_cancel]
    have hread : ∀ c : Fin (n + 1), D.atom c ⬝ᵥ probe
        = normalCoord * (D.atom c ⬝ᵥ normal) + D.atom c ⬝ᵥ planePart := by
      intro c
      rw [hprobeEq, dotProduct_add, dotProduct_smul, smul_eq_mul]
      ring
    have hprobeSq : probe ⬝ᵥ probe = normalCoord ^ 2 + planePart ⬝ᵥ planePart := by
      rw [hprobeEq]
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        hplanePerp, hunit, dotProduct_comm normal planePart]
      ring
    have hpoleRead : (D.atom pole ⬝ᵥ probe) ^ 2 = root ^ 2 * normalCoord ^ 2 := by
      have hflat : D.atom pole ⬝ᵥ planePart = 0 := by
        rw [hpoleEq, smul_dotProduct, smul_eq_mul, dotProduct_comm, hplanePerp, mul_zero]
      rw [hread pole, hpoleNormal, hflat]
      ring
    -- the frame coordinates of the planar part
    have hexpansion := hspans planePart hplanePerp
    obtain ⟨coeff, hcoeff⟩ : ∃ u : Fin 2 → ℝ, ∀ μ, u μ = planePart ⬝ᵥ frame μ :=
      ⟨fun μ => planePart ⬝ᵥ frame μ, fun _ => rfl⟩
    have hplaneRead : ∀ c : Fin (n + 1), D.atom c ⬝ᵥ planePart
        = ∑ μ : Fin 2, coeff μ * (D.atom c ⬝ᵥ frame μ) := by
      intro c
      conv_lhs => rw [hexpansion]
      rw [dotProduct_sum]
      exact Finset.sum_congr rfl fun μ _ => by rw [dotProduct_smul, smul_eq_mul, hcoeff μ]
    have hplaneSq : coeff ⬝ᵥ coeff = planePart ⬝ᵥ planePart := by
      have hstep : planePart ⬝ᵥ planePart
          = ∑ μ : Fin 2, coeff μ * (frame μ ⬝ᵥ planePart) := by
        nth_rewrite 1 [hexpansion]
        rw [sum_dotProduct]
        exact Finset.sum_congr rfl fun μ _ => by rw [smul_dotProduct, smul_eq_mul, hcoeff μ]
      rw [hstep, dotProduct]
      exact Finset.sum_congr rfl fun μ _ => by
        rw [dotProduct_comm (frame μ) planePart, hcoeff μ]
    -- the planar pair at the frame coordinates
    have hplanarProbe := (dominates_iff_forall_probe planar planarPair).mp hpairDom coeff
    have hatomRead : ∀ i : Fin n, (planar.atom i ⬝ᵥ coeff) ^ 2
        = polarBudgetRatio D pole normal excess i
          * (D.atom (pole.succAbove i) ⬝ᵥ planePart) ^ 2 := by
      intro i
      have hlin : planar.atom i ⬝ᵥ coeff
          = Real.sqrt (polarBudgetRatio D pole normal excess i)
            * (D.atom (pole.succAbove i) ⬝ᵥ planePart) := by
        rw [hplaneRead (pole.succAbove i), Finset.mul_sum, hplanar]
        show ∑ μ : Fin 2, Real.sqrt (polarBudgetRatio D pole normal excess i)
              * (D.atom (pole.succAbove i) ⬝ᵥ frame μ) * coeff μ
            = ∑ μ : Fin 2, Real.sqrt (polarBudgetRatio D pole normal excess i)
              * (coeff μ * (D.atom (pole.succAbove i) ⬝ᵥ frame μ))
        exact Finset.sum_congr rfl fun μ _ => by ring
      rw [hlin, mul_pow, Real.sq_sqrt (polarBudgetRatio_nonneg D pole normal hn hexcess i)]
    rw [Finset.sum_congr rfl fun i _ => hatomRead i, hplaneSq] at hplanarProbe
    -- the completed square at each atom of the pair
    have hbound : ∀ i ∈ planarPair,
        polarBudgetRatio D pole normal excess i
            * (D.atom (pole.succAbove i) ⬝ᵥ planePart) ^ 2
          ≤ (D.atom (pole.succAbove i) ⬝ᵥ probe) ^ 2 + excess / 2 * normalCoord ^ 2 := by
      intro i _
      rw [hread (pole.succAbove i)]
      refine polarBudget_square_le hexcess ?_
      rw [polarBudgetRatio_mul D pole normal hexcess i]
      nlinarith [htotalLe, hexcess]
    have hsum := Finset.sum_le_sum hbound
    simp only [Finset.sum_add_distrib, Finset.sum_const, hpairCard, nsmul_eq_mul,
      Nat.cast_ofNat] at hsum
    rw [hprobeSq, hpoleRead]
    have hexcessMul : excess * normalCoord ^ 2 = root ^ 2 * normalCoord ^ 2 - normalCoord ^ 2 := by
      rw [hexcessDef]
      ring
    linarith

/-! ## 4. The cover at each design, and the uniform `(6,3)` cell -/

/-- **THE POLAR BUDGET COVER (Theorem A').**  In a weighted design of rank three, let an atom
have the weight `t` and the leverage `l` with `(2 + t) / 3 <= t * l`.  Then the atom is a member
of a dominating triple.  The plane orthogonal to the atom gets the Householder frame, and
`Gtz.gtz_rank_two` gives the two other atoms. -/
theorem exists_dominating_triple_mem_of_polarBudget {m : ℕ} (D : WeightedDesign m 3)
    (pole : Fin m)
    (hbudget : (2 + D.weight pole) / 3 ≤ D.weight pole * leverageOf (D.atom pole)) :
    ∃ C : Finset (Fin m), C.card = 3 ∧ pole ∈ C ∧ Dominates D C := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 :=
    ⟨m - 1, by have hsize := rank_le_of_design D; omega⟩
  rw [leverageOf_eq_dotProduct] at hbudget
  have hweightPos := D.weight_pos pole
  have hprodPos : 0 < D.weight pole * (D.atom pole ⬝ᵥ D.atom pole) := by linarith
  have hlevPos : 0 < D.atom pole ⬝ᵥ D.atom pole :=
    (mul_pos_iff_of_pos_left hweightPos).mp hprodPos
  obtain ⟨root, hrootDef⟩ : ∃ r : ℝ, r = Real.sqrt (D.atom pole ⬝ᵥ D.atom pole) := ⟨_, rfl⟩
  have hrootPos : 0 < root := by rw [hrootDef]; exact Real.sqrt_pos.mpr hlevPos
  have hrootSq : root ^ 2 = D.atom pole ⬝ᵥ D.atom pole := by
    rw [hrootDef]; exact Real.sq_sqrt hlevPos.le
  obtain ⟨normal, hnormalDef⟩ : ∃ e : Fin 3 → ℝ, e = root⁻¹ • D.atom pole := ⟨_, rfl⟩
  have hunit : normal ⬝ᵥ normal = 1 := by
    rw [hnormalDef, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← hrootSq]
    field_simp
  have hpoleEq : D.atom pole = root • normal := by
    rw [hnormalDef, smul_smul, mul_inv_cancel₀ hrootPos.ne', one_smul]
  have hpos : 0 < 3 := by norm_num
  exact exists_dominating_triple_of_polarFrame D pole (householderFrame hpos normal) hunit hpoleEq
    (householderFrame_orthonormal hpos normal)
    (householderFrame_dotProduct_normal hpos hunit)
    (fun w hw => householderFrame_spans hpos hunit hw)
    (by rw [hrootSq]; exact hbudget)

/-- **THE POLAR COVER OF THE UNIFORM `(6,3)` CELL (Theorem A).**  At a `(6,3)` design with each
weight `1/6`, an atom with a leverage of `13/3` or more is a member of a dominating triple.  In
the projector this is `P_aa >= 13/18`. -/
theorem exists_dominating_triple_mem_of_uniform_leverage (D : WeightedDesign 6 3)
    (huniform : ∀ c, D.weight c = 1 / 6) (pole : Fin 6)
    (hheavy : 13 / 3 ≤ leverageOf (D.atom pole)) :
    ∃ C : Finset (Fin 6), C.card = 3 ∧ pole ∈ C ∧ Dominates D C := by
  refine exists_dominating_triple_mem_of_polarBudget D pole ?_
  rw [huniform pole]
  linarith

/-- The polar cover of the uniform `(6,3)` cell, with the diagonal of the projector: an atom
with `P_aa >= 13/18` is a member of a dominating triple. -/
theorem exists_dominating_triple_mem_of_uniform_diagonal (D : WeightedDesign 6 3)
    (huniform : ∀ c, D.weight c = 1 / 6) (pole : Fin 6)
    (hheavy : 13 / 18 ≤ projectionOfDesign D pole pole) :
    ∃ C : Finset (Fin 6), C.card = 3 ∧ pole ∈ C ∧ Dominates D C := by
  refine exists_dominating_triple_mem_of_polarBudget D pole ?_
  have hsqrt : Real.sqrt (D.weight pole) * Real.sqrt (D.weight pole) = D.weight pole :=
    Real.mul_self_sqrt (D.weight_pos pole).le
  rw [projectionOfDesign_apply, hsqrt, ← leverageOf_eq_dotProduct] at hheavy
  rw [huniform pole] at hheavy ⊢
  linarith

/-! ## 5. The dual cover: some dominating triple does not contain a light atom -/

/-- At the uniform weight the diagonal of the projector of a Naimark dual is `1 - P_cc`. -/
theorem projectionOfDesign_naimarkDual_diag_of_uniform (D : WeightedDesign 6 3)
    (huniform : ∀ c, D.weight c = 1 / 6) (N : NaimarkDual D 3) (c : Fin 6) :
    projectionOfDesign N.dual c c = 1 - projectionOfDesign D c c := by
  have hid := naimark_gram_identity N c c
  have hsq : Real.sqrt (1 / 6 : ℝ) * Real.sqrt (1 / 6) = 1 / 6 :=
    Real.mul_self_sqrt (by norm_num)
  rw [projectionOfDesign_apply, projectionOfDesign_apply, NaimarkDual.dual_weight,
    NaimarkDual.dual_atom, huniform c, hsq]
  rw [huniform c] at hid
  simp only [↓reduceIte] at hid
  linarith

/-- At the uniform weight a triple dominates the Naimark dual if and only if its complement
dominates the design. -/
theorem dominates_naimarkDual_iff_dominates_compl_of_uniform (D : WeightedDesign 6 3)
    (huniform : ∀ c, D.weight c = 1 / 6) (N : NaimarkDual D 3) {T : Finset (Fin 6)}
    (hT : T.card = 3) : Dominates N.dual T ↔ Dominates D Tᶜ := by
  have huniformInv : ∀ c, D.weight c = ((6 : ℕ) : ℝ)⁻¹ := fun c => by
    rw [huniform c]
    norm_num
  have hcompl : Finset.image (T.orderEmbOfFin hT) Finset.univ = Tᶜᶜ := by
    rw [compl_compl]
    exact image_orderEmbOfFin_eq hT
  have hlaw := dominates_iff_dominates_naimarkDual_compl_of_uniform N huniformInv (by norm_num)
    (T.orderEmbOfFin hT).injective hcompl
  rw [compl_compl] at hlaw
  exact hlaw.symm

/-- **THE DUAL POLAR COVER OF THE UNIFORM `(6,3)` CELL.**  At a `(6,3)` design with each weight
`1/6`, some dominating triple does not contain an atom with `P_dd <= 5/18`. -/
theorem exists_dominating_triple_not_mem_of_uniform_diagonal (D : WeightedDesign 6 3)
    (huniform : ∀ c, D.weight c = 1 / 6) (light : Fin 6)
    (hlight : projectionOfDesign D light light ≤ 5 / 18) :
    ∃ C : Finset (Fin 6), C.card = 3 ∧ light ∉ C ∧ Dominates D C := by
  obtain ⟨N⟩ : Nonempty (NaimarkDual D 3) := exists_naimarkDual D (by norm_num)
  have huniformDual : ∀ c, N.dual.weight c = 1 / 6 := fun c => huniform c
  have hheavy : 13 / 18 ≤ projectionOfDesign N.dual light light := by
    rw [projectionOfDesign_naimarkDual_diag_of_uniform D huniform N light]
    linarith
  obtain ⟨T, hT, hmem, hdom⟩ :=
    exists_dominating_triple_mem_of_uniform_diagonal N.dual huniformDual light hheavy
  refine ⟨Tᶜ, card_compl_three hT, ?_,
    (dominates_naimarkDual_iff_dominates_compl_of_uniform D huniform N hT).mp hdom⟩
  rw [Finset.mem_compl]
  exact not_not.mpr hmem

/-- **THE UNIFORM `(6,3)` CELL OUT OF THE WINDOW.**  A `(6,3)` design with each weight `1/6`
and a diagonal entry of the projector that is `13/18` or more, or `5/18` or less, has a
dominating triple.  The open part of the uniform cell is `5/18 < P_cc < 13/18` for each label. -/
theorem exists_dominating_triple_of_uniform_diagonal_outside (D : WeightedDesign 6 3)
    (huniform : ∀ c, D.weight c = 1 / 6)
    (hout : ∃ c : Fin 6, 13 / 18 ≤ projectionOfDesign D c c
      ∨ projectionOfDesign D c c ≤ 5 / 18) :
    ∃ T ∈ uniformTriples, Dominates D T := by
  obtain ⟨c, hheavy | hlight⟩ := hout
  · obtain ⟨C, hC, -, hdom⟩ :=
      exists_dominating_triple_mem_of_uniform_diagonal D huniform c hheavy
    exact ⟨C, mem_uniformTriples.mpr hC, hdom⟩
  · obtain ⟨C, hC, -, hdom⟩ :=
      exists_dominating_triple_not_mem_of_uniform_diagonal D huniform c hlight
    exact ⟨C, mem_uniformTriples.mpr hC, hdom⟩

end Gtz
