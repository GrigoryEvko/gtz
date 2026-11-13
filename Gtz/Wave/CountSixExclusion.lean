/-
# No crux has exactly six argmax triples (agent LA10)

The hand proof is the count-six theorem of agent HF5 (report `hf5_report.txt`, sections 2 and 3).
This file gives a kernel proof.  The proof is shorter than the hand proof.  It has no case split
on the sign of the atom forms, no limit and no subspace.

## Part 1: the frozen form of the atom chart with the weights (pure linear algebra)

The data are six atoms `a_c` of `ℝ³`, six level weights `s_c`, a family `F` of triples, and for
each triple `C` of the family a normal `n_C` and a multiplier `ν_C`.  Put

    N = Σ_C ν_C n_C n_Cᵀ,   N_c = Σ_{C ∋ c} ν_C n_C n_Cᵀ,
    α_{C,c} = a_c ⬝ n_C,    ζ_{C,c} = 1_C(c) - s_c.

A motion is a pair `(x, σ)`: the atom `a_c` moves by `x_c` and the weight `s_c` moves by `σ_c`.

    g_C(x, σ)  = Σ_c (2 ζ α (x_c ⬝ n_C) - σ_c α²)                 (`Gtz.CountSix.frozenGradient`)
    FROZ(x, σ) = Σ_c (x_cᵀ (N_c - s_c N) x_c - 2 σ_c x_cᵀ N a_c)  (`Gtz.CountSix.frozenWeightForm`)

**THE THEOREM** (`Gtz.CountSix.exists_critical_frozenWeightForm_neg_of_card_le_six`).  Let `F` have
six triples or less.  Let `0 < s_c < 1`, `Σ s_c < 3`, `Σ_c ζ α² = 0` for each triple, `ν ≥ 0`, `N`
positive definite, `N_c a_c = s_c N a_c`, `a_cᵀ N a_c = 1/6`, and let no two atoms be parallel.
Then some motion has `g_C = 0` for each triple of the family and `FROZ < 0`.

The proof uses the majorant form

    PHI(x, σ) = Σ_c ((1 - s_c) (x_cᵀ N x_c - 6 (x_cᵀ N a_c)²) - 2 σ_c x_cᵀ N a_c)  ≥  FROZ(x, σ).

For a triple `C` and the vector `m` with `N m = n_C` the motion

    x_C(c) = (2 ζ α / (1 - s_c)) (m - 6 α a_c) + 6 α² a_c,    σ_C(c) = -12 ζ α²

has the polar value `PHI((x_C, σ_C), (y, ρ)) = g_C(y, ρ)` for each motion `(y, ρ)`, and
`g_C(x_C, σ_C) = 4 Σ_{c ∉ C} (s_c / (1 - s_c)) α² (n_C ⬝ m - 6 α²)`.  A count gives one triple
with a positive value.  The seven motions (the six atom scalings and `x_C`) have a combination
`u ≠ 0` with `g = 0` on each of the six triples, and `PHI(u) = -(1/3) Σ t² - r² g_C(x_C) < 0`.

## Part 2: the bridge to the chart language of the kernel

At a crux the chart is `P = W Wᵀ`, the level weights are `s_c = w_c + v`, the atoms are
`a_c = W_c / √s_c`, the normals are `n_T = Wᵀ y_T` and the multipliers are the multipliers of the
kernel.  A motion `(x, σ)` is the frame motion `L = X Wᵀ` with the rows
`X_c = √s_c x_c + (σ_c / (2 s_c)) W_c` and the weight direction `σ`.  The flat functional of the
kernel is the frozen gradient.  The multiplier average of the straight second coefficients at
the test vectors of the fixed normals is at most `FROZ(x, σ)`.

## Part 3: the rung

`Gtz.isSixThreeActiveCountExcluded_six` and `Gtz.SixThreeCrux.seven_le_card_chartArgmaxFamily`.
-/
import Mathlib
import Gtz.Wave.TransverseAtomDescent

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

namespace CountSix

/-! ## Part 1: the frozen form of the atom chart with the weights -/

section Abstract

variable (a : Fin 6 → Fin 3 → ℝ) (s : Fin 6 → ℝ) (F : Finset (Finset (Fin 6)))
  (n : Finset (Fin 6) → Fin 3 → ℝ) (nu : Finset (Fin 6) → ℝ)

/-- **THE TIGHTNESS COEFFICIENT** `ζ_{C,c} = 1_C(c) - s_c` of a label in a triple. -/
noncomputable def tightCoeff (C : Finset (Fin 6)) (c : Fin 6) : ℝ :=
  (if c ∈ C then 1 else 0) - s c

/-- The tightness coefficient of a label of the triple is `1 - s_c`. -/
theorem tightCoeff_of_mem {C : Finset (Fin 6)} {c : Fin 6} (hmem : c ∈ C) :
    tightCoeff s C c = 1 - s c := by
  rw [tightCoeff, ite_eq_left hmem]

/-- The tightness coefficient of a label out of the triple is `-s_c`. -/
theorem tightCoeff_of_notMem {C : Finset (Fin 6)} {c : Fin 6} (hmem : c ∉ C) :
    tightCoeff s C c = -s c := by
  rw [tightCoeff, ite_eq_right hmem, zero_sub]

/-- **THE NORMAL SUM** `N = Σ_C ν_C n_C n_Cᵀ` on the triples of the family. -/
noncomputable def normalSum : Matrix (Fin 3) (Fin 3) ℝ :=
  ∑ C ∈ F, nu C • vecMulVec (n C) (n C)

/-- **THE NORMAL SUM OF A LABEL** `N_c = Σ_{C ∋ c} ν_C n_C n_Cᵀ` on the triples of the family that
hold the label. -/
noncomputable def atomNormal (c : Fin 6) : Matrix (Fin 3) (Fin 3) ℝ :=
  ∑ C ∈ F.filter (fun C => c ∈ C), nu C • vecMulVec (n C) (n C)

/-- **THE FROZEN GRADIENT** `g_C(x, σ) = Σ_c (2 ζ α (x_c ⬝ n_C) - σ_c α²)`: the first-order term of
the frozen function `n_Cᵀ H_C n_C` at the motion `(x, σ)` of the atoms and of the level
weights. -/
noncomputable def frozenGradient (C : Finset (Fin 6)) (x : Fin 6 → Fin 3 → ℝ) (σ : Fin 6 → ℝ) :
    ℝ :=
  ∑ c, (2 * tightCoeff s C c * (a c ⬝ᵥ n C) * (x c ⬝ᵥ n C) - σ c * (a c ⬝ᵥ n C) ^ 2)

/-- **THE FROZEN FORM** `FROZ(x, σ) = Σ_c (x_cᵀ (N_c - s_c N) x_c - 2 σ_c x_cᵀ N a_c)`: the
multiplier sum of the second-order terms of the frozen functions. -/
noncomputable def frozenWeightForm (x : Fin 6 → Fin 3 → ℝ) (σ : Fin 6 → ℝ) : ℝ :=
  ∑ c, (x c ⬝ᵥ (atomNormal F n nu c - s c • normalSum F n nu) *ᵥ x c
    - 2 * σ c * (x c ⬝ᵥ normalSum F n nu *ᵥ a c))

/-- **THE POLAR FORM OF THE MAJORANT**
`PHI((x, σ), (y, ρ)) = Σ_c ((1 - s_c) (x_cᵀ N y_c - 6 (x_cᵀ N a_c) (y_cᵀ N a_c))
- σ_c y_cᵀ N a_c - ρ_c x_cᵀ N a_c)`.  The quadratic form `PHI((x, σ), (x, σ))` is not less than
the frozen form. -/
noncomputable def majorantPolar (x : Fin 6 → Fin 3 → ℝ) (σ : Fin 6 → ℝ) (y : Fin 6 → Fin 3 → ℝ)
    (ρ : Fin 6 → ℝ) : ℝ :=
  ∑ c, ((1 - s c) * (x c ⬝ᵥ normalSum F n nu *ᵥ y c
        - 6 * (x c ⬝ᵥ normalSum F n nu *ᵥ a c) * (y c ⬝ᵥ normalSum F n nu *ᵥ a c))
      - σ c * (y c ⬝ᵥ normalSum F n nu *ᵥ a c) - ρ c * (x c ⬝ᵥ normalSum F n nu *ᵥ a c))

/-- **THE ATOM PART OF THE RIESZ MOTION** of a triple `C`, for a vector `m` with `N m = n_C`:
`x_C(c) = (2 ζ α / (1 - s_c)) (m - 6 α a_c) + 6 α² a_c`. -/
noncomputable def rieszAtom (C : Finset (Fin 6)) (m : Fin 3 → ℝ) (c : Fin 6) : Fin 3 → ℝ :=
  (2 * tightCoeff s C c * (a c ⬝ᵥ n C) / (1 - s c)) • (m - (6 * (a c ⬝ᵥ n C)) • a c)
    + (6 * (a c ⬝ᵥ n C) ^ 2) • a c

/-- **THE WEIGHT PART OF THE RIESZ MOTION** of a triple `C`: `σ_C(c) = -12 ζ α²`. -/
noncomputable def rieszWeight (C : Finset (Fin 6)) (c : Fin 6) : ℝ :=
  -12 * tightCoeff s C c * (a c ⬝ᵥ n C) ^ 2

/-! ### The normal sums as sums of products -/

/-- The form of one weighted dyad `ν n nᵀ` is `ν (y ⬝ n) (z ⬝ n)`. -/
private theorem dotProduct_smul_vecMulVec_mulVec (coeff : ℝ) (normal y z : Fin 3 → ℝ) :
    y ⬝ᵥ (coeff • vecMulVec normal normal) *ᵥ z = coeff * (y ⬝ᵥ normal) * (z ⬝ᵥ normal) := by
  rw [Matrix.smul_mulVec, vecMulVec_mulVec_eq, dotProduct_smul, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, dotProduct_comm normal z]
  ring

/-- The form of the normal sum is `yᵀ N z = Σ_C ν_C (y ⬝ n_C) (z ⬝ n_C)`. -/
theorem dotProduct_normalSum_mulVec (y z : Fin 3 → ℝ) :
    y ⬝ᵥ normalSum F n nu *ᵥ z = ∑ C ∈ F, nu C * (y ⬝ᵥ n C) * (z ⬝ᵥ n C) := by
  rw [normalSum, Matrix.sum_mulVec, dotProduct_sum]
  exact Finset.sum_congr rfl fun C _ => dotProduct_smul_vecMulVec_mulVec (nu C) (n C) y z

/-- The form of the normal sum of a label is the sum on the triples that hold the label. -/
theorem dotProduct_atomNormal_mulVec (c : Fin 6) (y z : Fin 3 → ℝ) :
    y ⬝ᵥ atomNormal F n nu c *ᵥ z
      = ∑ C ∈ F, if c ∈ C then nu C * (y ⬝ᵥ n C) * (z ⬝ᵥ n C) else 0 := by
  rw [atomNormal, Matrix.sum_mulVec, dotProduct_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun C _ => ?_
  split_ifs
  · exact dotProduct_smul_vecMulVec_mulVec (nu C) (n C) y z
  · rfl

/-- The form of the normal sum is symmetric. -/
theorem dotProduct_normalSum_mulVec_comm (y z : Fin 3 → ℝ) :
    y ⬝ᵥ normalSum F n nu *ᵥ z = z ⬝ᵥ normalSum F n nu *ᵥ y := by
  rw [dotProduct_normalSum_mulVec, dotProduct_normalSum_mulVec]
  exact Finset.sum_congr rfl fun C _ => by ring

/-- The form `N - N_c` of a label is the sum on the triples that do not hold the label. -/
theorem dotProduct_normalSum_sub_atomNormal (c : Fin 6) (y z : Fin 3 → ℝ) :
    y ⬝ᵥ normalSum F n nu *ᵥ z - y ⬝ᵥ atomNormal F n nu c *ᵥ z
      = ∑ C ∈ F, if c ∈ C then 0 else nu C * (y ⬝ᵥ n C) * (z ⬝ᵥ n C) := by
  rw [dotProduct_normalSum_mulVec, dotProduct_atomNormal_mulVec, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun C _ => by split_ifs <;> ring

/-- The multiplier sum of the tightness coefficients at a label is the residual form
`yᵀ N_c z - s_c yᵀ N z`. -/
theorem sum_nu_tightCoeff_mul (c : Fin 6) (y z : Fin 3 → ℝ) :
    ∑ C ∈ F, nu C * (tightCoeff s C c * ((y ⬝ᵥ n C) * (z ⬝ᵥ n C)))
      = y ⬝ᵥ atomNormal F n nu c *ᵥ z - s c * (y ⬝ᵥ normalSum F n nu *ᵥ z) := by
  rw [dotProduct_atomNormal_mulVec, dotProduct_normalSum_mulVec, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [tightCoeff]
  split_ifs <;> ring

/-! ### The first order -/

/-- The frozen gradient is linear in the motion. -/
theorem frozenGradient_add_smul (C : Finset (Fin 6)) (x y : Fin 6 → Fin 3 → ℝ)
    (σ ρ : Fin 6 → ℝ) (r : ℝ) :
    frozenGradient a s n C (x + r • y) (σ + r • ρ)
      = frozenGradient a s n C x σ + r * frozenGradient a s n C y ρ := by
  simp only [frozenGradient, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, add_dotProduct, smul_dotProduct, smul_eq_mul]
  ring

/-- The frozen gradient at the atom scalings `(t_c a_c, t_c)` is `Σ_c (2 ζ - 1) α² t_c`. -/
theorem frozenGradient_scaling (C : Finset (Fin 6)) (t : Fin 6 → ℝ) :
    frozenGradient a s n C (fun c => t c • a c) t
      = ∑ c, (2 * tightCoeff s C c - 1) * (a c ⬝ᵥ n C) ^ 2 * t c := by
  rw [frozenGradient]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [smul_dotProduct, smul_eq_mul]
  ring

/-! ### The majorant -/

/-- The majorant at a combination `X + r Y` of two motions. -/
theorem majorantPolar_add_smul (x y : Fin 6 → Fin 3 → ℝ) (σ ρ : Fin 6 → ℝ) (r : ℝ) :
    majorantPolar a s F n nu (x + r • y) (σ + r • ρ) (x + r • y) (σ + r • ρ)
      = majorantPolar a s F n nu x σ x σ + 2 * r * majorantPolar a s F n nu y ρ x σ
        + r ^ 2 * majorantPolar a s F n nu y ρ y ρ := by
  simp only [majorantPolar, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, add_dotProduct, smul_dotProduct, Matrix.mulVec_add,
    Matrix.mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_normalSum_mulVec_comm F n nu (x c) (y c)]
  ring

/-- **THE MAJORANT ON THE ATOM SCALINGS.**  At the motion `(t_c a_c, t_c)` the majorant is
`-(1/3) Σ_c t_c²`.  Each atom gives one negative direction. -/
theorem majorantPolar_scaling (hweight : ∀ c, a c ⬝ᵥ normalSum F n nu *ᵥ a c = 1 / 6)
    (t : Fin 6 → ℝ) :
    majorantPolar a s F n nu (fun c => t c • a c) t (fun c => t c • a c) t
      = -(1 / 3) * ∑ c, t c ^ 2 := by
  rw [majorantPolar, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, hweight c]
  ring

/-- **THE OUTSIDE BOUND.**  `6 (1 - s_c) (zᵀ N a_c)² ≤ zᵀ (N - N_c) z`.  The form `N - N_c` is a
sum of squares with the weights `ν ≥ 0`, its value at `(z, a_c)` is `(1 - s_c) zᵀ N a_c` and its
value at `(a_c, a_c)` is `(1 - s_c) / 6`.  The inequality is the Cauchy-Schwarz inequality. -/
theorem six_mul_sq_le_outside (hs : ∀ c, s c < 1) (hnu : ∀ C ∈ F, 0 ≤ nu C)
    (hstat : ∀ (c : Fin 6) (z : Fin 3 → ℝ),
      z ⬝ᵥ atomNormal F n nu c *ᵥ a c = s c * (z ⬝ᵥ normalSum F n nu *ᵥ a c))
    (hweight : ∀ c, a c ⬝ᵥ normalSum F n nu *ᵥ a c = 1 / 6) (c : Fin 6) (z : Fin 3 → ℝ) :
    6 * (1 - s c) * (z ⬝ᵥ normalSum F n nu *ᵥ a c) ^ 2
      ≤ z ⬝ᵥ normalSum F n nu *ᵥ z - z ⬝ᵥ atomNormal F n nu c *ᵥ z := by
  have hpos : 0 < 1 - s c := sub_pos.mpr (hs c)
  have hcs : (∑ C ∈ F, if c ∈ C then 0 else nu C * (z ⬝ᵥ n C) * (a c ⬝ᵥ n C)) ^ 2
      ≤ (∑ C ∈ F, if c ∈ C then 0 else nu C * (z ⬝ᵥ n C) * (z ⬝ᵥ n C))
        * ∑ C ∈ F, if c ∈ C then 0 else nu C * (a c ⬝ᵥ n C) * (a c ⬝ᵥ n C) := by
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul F (fun C hC => ?_) (fun C hC => ?_)
      (fun C hC => ?_)
    · split_ifs
      · exact le_rfl
      · rw [mul_assoc]
        exact mul_nonneg (hnu C hC) (mul_self_nonneg _)
    · split_ifs
      · exact le_rfl
      · rw [mul_assoc]
        exact mul_nonneg (hnu C hC) (mul_self_nonneg _)
    · split_ifs
      · simp
      · exact le_of_eq (by ring)
  rw [← dotProduct_normalSum_sub_atomNormal, ← dotProduct_normalSum_sub_atomNormal,
    ← dotProduct_normalSum_sub_atomNormal, hstat c z, hstat c (a c), hweight c] at hcs
  by_contra hcon
  have hgt : 0 < 6 * (1 - s c) * (z ⬝ᵥ normalSum F n nu *ᵥ a c) ^ 2
      - (z ⬝ᵥ normalSum F n nu *ᵥ z - z ⬝ᵥ atomNormal F n nu c *ᵥ z) := by
    linarith [not_le.mp hcon]
  have hprod := mul_pos hpos hgt
  nlinarith [hcs, hprod]

/-- **THE FROZEN FORM IS BELOW THE MAJORANT** at each motion. -/
theorem frozenWeightForm_le_majorantPolar (hs : ∀ c, s c < 1) (hnu : ∀ C ∈ F, 0 ≤ nu C)
    (hstat : ∀ (c : Fin 6) (z : Fin 3 → ℝ),
      z ⬝ᵥ atomNormal F n nu c *ᵥ a c = s c * (z ⬝ᵥ normalSum F n nu *ᵥ a c))
    (hweight : ∀ c, a c ⬝ᵥ normalSum F n nu *ᵥ a c = 1 / 6)
    (x : Fin 6 → Fin 3 → ℝ) (σ : Fin 6 → ℝ) :
    frozenWeightForm a s F n nu x σ ≤ majorantPolar a s F n nu x σ x σ := by
  rw [frozenWeightForm, majorantPolar]
  refine Finset.sum_le_sum fun c _ => ?_
  have hout := six_mul_sq_le_outside a s F n nu hs hnu hstat hweight c (x c)
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  nlinarith [hout]

/-! ### The Riesz motion of a triple -/

/-- **THE RIESZ PROPERTY.**  Let `N m = n_C`.  The polar form of the majorant at the Riesz motion
of `C` is the frozen gradient of `C`. -/
theorem majorantPolar_rieszAtom (hs : ∀ c, s c < 1)
    (hweight : ∀ c, a c ⬝ᵥ normalSum F n nu *ᵥ a c = 1 / 6) {C : Finset (Fin 6)}
    {m : Fin 3 → ℝ} (hm : normalSum F n nu *ᵥ m = n C) (y : Fin 6 → Fin 3 → ℝ)
    (ρ : Fin 6 → ℝ) :
    majorantPolar a s F n nu (rieszAtom a s n C m) (rieszWeight a s n C) y ρ
      = frozenGradient a s n C y ρ := by
  rw [majorantPolar, frozenGradient]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hne : 1 - s c ≠ 0 := (sub_pos.mpr (hs c)).ne'
  have hmz : ∀ z : Fin 3 → ℝ, m ⬝ᵥ normalSum F n nu *ᵥ z = z ⬝ᵥ n C := fun z => by
    rw [dotProduct_normalSum_mulVec_comm, hm]
  have hay : a c ⬝ᵥ normalSum F n nu *ᵥ y c = y c ⬝ᵥ normalSum F n nu *ᵥ a c :=
    dotProduct_normalSum_mulVec_comm F n nu (a c) (y c)
  simp only [rieszAtom, rieszWeight, add_dotProduct, smul_dotProduct, sub_dotProduct, smul_eq_mul,
    hmz, hweight c, hay]
  field_simp
  ring

/-- **THE CLOSED FORM.**  Let `Σ_c ζ α² = 0`.  The frozen gradient of `C` at its Riesz motion is
`Σ_{c ∉ C} 4 (s_c / (1 - s_c)) α² (n_C ⬝ m - 6 α²)`. -/
theorem frozenGradient_rieszAtom (hs : ∀ c, s c < 1) {C : Finset (Fin 6)}
    (htight : ∑ c, tightCoeff s C c * (a c ⬝ᵥ n C) ^ 2 = 0) (m : Fin 3 → ℝ) :
    frozenGradient a s n C (rieszAtom a s n C m) (rieszWeight a s n C)
      = ∑ c, if c ∈ C then 0
          else 4 * s c / (1 - s c) * (a c ⬝ᵥ n C) ^ 2 * (n C ⬝ᵥ m - 6 * (a c ⬝ᵥ n C) ^ 2) := by
  have hterm : ∀ c, 2 * tightCoeff s C c * (a c ⬝ᵥ n C) * (rieszAtom a s n C m c ⬝ᵥ n C)
        - rieszWeight a s n C c * (a c ⬝ᵥ n C) ^ 2
      = (if c ∈ C then 0
          else 4 * s c / (1 - s c) * (a c ⬝ᵥ n C) ^ 2 * (n C ⬝ᵥ m - 6 * (a c ⬝ᵥ n C) ^ 2))
        + 4 * (n C ⬝ᵥ m) * (tightCoeff s C c * (a c ⬝ᵥ n C) ^ 2) := by
    intro c
    have hne : 1 - s c ≠ 0 := (sub_pos.mpr (hs c)).ne'
    simp only [rieszAtom, rieszWeight, add_dotProduct, smul_dotProduct, sub_dotProduct,
      smul_eq_mul, dotProduct_comm m (n C)]
    by_cases hc : c ∈ C
    · rw [ite_eq_left hc, tightCoeff_of_mem s hc]
      field_simp
      ring
    · rw [ite_eq_right hc, tightCoeff_of_notMem s hc]
      field_simp
      ring
  rw [frozenGradient, Finset.sum_congr rfl fun c _ => hterm c, Finset.sum_add_distrib,
    ← Finset.mul_sum, htight, mul_zero, add_zero]

/-- The frozen gradient of `C` at its Riesz motion is positive, if `6 α² ≤ n_C ⬝ m` at each label
and one label out of `C` has `α ≠ 0` and `6 α² < n_C ⬝ m`. -/
theorem frozenGradient_rieszAtom_pos (hs0 : ∀ c, 0 < s c) (hs : ∀ c, s c < 1)
    {C : Finset (Fin 6)} (htight : ∑ c, tightCoeff s C c * (a c ⬝ᵥ n C) ^ 2 = 0)
    {m : Fin 3 → ℝ} (hle : ∀ c, 6 * (a c ⬝ᵥ n C) ^ 2 ≤ n C ⬝ᵥ m) {witness : Fin 6}
    (hout : witness ∉ C) (hne : a witness ⬝ᵥ n C ≠ 0)
    (hlt : 6 * (a witness ⬝ᵥ n C) ^ 2 < n C ⬝ᵥ m) :
    0 < frozenGradient a s n C (rieszAtom a s n C m) (rieszWeight a s n C) := by
  rw [frozenGradient_rieszAtom a s n hs htight m]
  refine Finset.sum_pos' (fun c _ => ?_) ⟨witness, Finset.mem_univ witness, ?_⟩
  · split_ifs
    · exact le_rfl
    · have hcoeff : 0 ≤ 4 * s c / (1 - s c) :=
        div_nonneg (by linarith [hs0 c]) (sub_pos.mpr (hs c)).le
      exact mul_nonneg (mul_nonneg hcoeff (sq_nonneg _)) (sub_nonneg.mpr (hle c))
  · rw [ite_eq_right hout]
    have hcoeff : 0 < 4 * s witness / (1 - s witness) :=
      div_pos (by linarith [hs0 witness]) (sub_pos.mpr (hs witness))
    have hsq : 0 < (a witness ⬝ᵥ n C) ^ 2 :=
      lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hne))
    exact mul_pos (mul_pos hcoeff hsq) (sub_pos.mpr hlt)

/-! ### The inverse of the normal sum and the count -/

/-- A positive definite normal sum has a determinant that is not zero. -/
theorem det_normalSum_ne_zero
    (hN : ∀ y : Fin 3 → ℝ, y ≠ 0 → 0 < y ⬝ᵥ normalSum F n nu *ᵥ y) :
    (normalSum F n nu).det ≠ 0 := by
  intro hdet
  obtain ⟨kernelVec, hne, hzero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hpos := hN kernelVec hne
  rw [hzero, dotProduct_zero] at hpos
  exact lt_irrefl _ hpos

/-- The vector `N⁻¹ v` solves `N m = v`. -/
theorem normalSum_mulVec_inv_mulVec
    (hN : ∀ y : Fin 3 → ℝ, y ≠ 0 → 0 < y ⬝ᵥ normalSum F n nu *ᵥ y) (v : Fin 3 → ℝ) :
    normalSum F n nu *ᵥ ((normalSum F n nu)⁻¹ *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
    (isUnit_iff_ne_zero.mpr (det_normalSum_ne_zero F n nu hN)), Matrix.one_mulVec]

/-- **THE TRACE COUNT.**  `Σ_C ν_C n_Cᵀ N⁻¹ n_C = tr (N⁻¹ N) = 3`. -/
theorem sum_nu_dotProduct_inv_mulVec
    (hN : ∀ y : Fin 3 → ℝ, y ≠ 0 → 0 < y ⬝ᵥ normalSum F n nu *ᵥ y) :
    ∑ C ∈ F, nu C * (n C ⬝ᵥ (normalSum F n nu)⁻¹ *ᵥ n C) = 3 := by
  have hterm : ∀ C, nu C * (n C ⬝ᵥ (normalSum F n nu)⁻¹ *ᵥ n C)
      = Matrix.trace ((normalSum F n nu)⁻¹ * (nu C • vecMulVec (n C) (n C))) := by
    intro C
    rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec,
      smul_eq_mul, dotProduct_comm]
  rw [Finset.sum_congr rfl fun C _ => hterm C, ← Matrix.trace_sum, ← Finset.mul_sum]
  change Matrix.trace ((normalSum F n nu)⁻¹ * normalSum F n nu) = 3
  rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (det_normalSum_ne_zero F n nu hN)),
    Matrix.trace_one, Fintype.card_fin]
  norm_num

/-- **THE GAP IDENTITY.**  Let `N m = n_C`.  Then
`(m - 6 α a_c)ᵀ N (m - 6 α a_c) = n_C ⬝ m - 6 α²`. -/
theorem dotProduct_normalSum_mulVec_sub_smul
    (hweight : ∀ c, a c ⬝ᵥ normalSum F n nu *ᵥ a c = 1 / 6) {C : Finset (Fin 6)}
    {m : Fin 3 → ℝ} (hm : normalSum F n nu *ᵥ m = n C) (c : Fin 6) :
    (m - (6 * (a c ⬝ᵥ n C)) • a c) ⬝ᵥ normalSum F n nu *ᵥ (m - (6 * (a c ⬝ᵥ n C)) • a c)
      = n C ⬝ᵥ m - 6 * (a c ⬝ᵥ n C) ^ 2 := by
  have hmm : m ⬝ᵥ normalSum F n nu *ᵥ m = n C ⬝ᵥ m := by rw [hm, dotProduct_comm]
  have ham : a c ⬝ᵥ normalSum F n nu *ᵥ m = a c ⬝ᵥ n C := by rw [hm]
  have hma : m ⬝ᵥ normalSum F n nu *ᵥ a c = a c ⬝ᵥ n C := by
    rw [dotProduct_normalSum_mulVec_comm, hm]
  simp only [sub_dotProduct, smul_dotProduct, Matrix.mulVec_sub, Matrix.mulVec_smul,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, hmm, ham, hma, hweight c]
  ring

/-- A positive definite form is not negative. -/
private theorem dotProduct_normalSum_mulVec_self_nonneg
    (hN : ∀ y : Fin 3 → ℝ, y ≠ 0 → 0 < y ⬝ᵥ normalSum F n nu *ᵥ y) (z : Fin 3 → ℝ) :
    0 ≤ z ⬝ᵥ normalSum F n nu *ᵥ z := by
  by_cases hz : z = 0
  · rw [hz, zero_dotProduct]
  · exact (hN z hz).le

/-- **THE CAUCHY-SCHWARZ BOUND OF A NORMAL.**  Let `N m = n_C`.  Then `6 α² ≤ n_C ⬝ m` at each
label. -/
theorem six_mul_sq_le_dotProduct
    (hN : ∀ y : Fin 3 → ℝ, y ≠ 0 → 0 < y ⬝ᵥ normalSum F n nu *ᵥ y)
    (hweight : ∀ c, a c ⬝ᵥ normalSum F n nu *ᵥ a c = 1 / 6) {C : Finset (Fin 6)}
    {m : Fin 3 → ℝ} (hm : normalSum F n nu *ᵥ m = n C) (c : Fin 6) :
    6 * (a c ⬝ᵥ n C) ^ 2 ≤ n C ⬝ᵥ m := by
  have hnonneg := dotProduct_normalSum_mulVec_self_nonneg F n nu hN
    (m - (6 * (a c ⬝ᵥ n C)) • a c)
  rw [dotProduct_normalSum_mulVec_sub_smul a F n nu hweight hm c] at hnonneg
  linarith

/-- **THE EQUALITY CASE.**  Let `N m = n_C` and `n_C ⬝ m ≤ 6 α²` at a label `c`.  Then
`m = 6 α a_c`. -/
theorem eq_smul_of_dotProduct_le
    (hN : ∀ y : Fin 3 → ℝ, y ≠ 0 → 0 < y ⬝ᵥ normalSum F n nu *ᵥ y)
    (hweight : ∀ c, a c ⬝ᵥ normalSum F n nu *ᵥ a c = 1 / 6) {C : Finset (Fin 6)}
    {m : Fin 3 → ℝ} (hm : normalSum F n nu *ᵥ m = n C) {c : Fin 6}
    (hle : n C ⬝ᵥ m ≤ 6 * (a c ⬝ᵥ n C) ^ 2) : m = (6 * (a c ⬝ᵥ n C)) • a c := by
  by_contra hne
  have hpos := hN (m - (6 * (a c ⬝ᵥ n C)) • a c) (sub_ne_zero.mpr hne)
  rw [dotProduct_normalSum_mulVec_sub_smul a F n nu hweight hm c] at hpos
  linarith

/-- **THE COUNT.**  `Σ_C ν_C Σ_{c ∉ C} 6 α² = 6 - Σ_c s_c`. -/
theorem sum_nu_sum_outside_sq
    (hstat : ∀ (c : Fin 6) (z : Fin 3 → ℝ),
      z ⬝ᵥ atomNormal F n nu c *ᵥ a c = s c * (z ⬝ᵥ normalSum F n nu *ᵥ a c))
    (hweight : ∀ c, a c ⬝ᵥ normalSum F n nu *ᵥ a c = 1 / 6) :
    ∑ C ∈ F, nu C * ∑ c, (if c ∈ C then 0 else 6 * (a c ⬝ᵥ n C) ^ 2) = 6 - ∑ c, s c := by
  have hrow : ∀ c, ∑ C ∈ F, nu C * (if c ∈ C then 0 else 6 * (a c ⬝ᵥ n C) ^ 2) = 1 - s c := by
    intro c
    have hout := dotProduct_normalSum_sub_atomNormal F n nu c (a c) (a c)
    rw [hstat c (a c), hweight c] at hout
    have hsix : ∑ C ∈ F, nu C * (if c ∈ C then 0 else 6 * (a c ⬝ᵥ n C) ^ 2)
        = 6 * ∑ C ∈ F, if c ∈ C then 0 else nu C * (a c ⬝ᵥ n C) * (a c ⬝ᵥ n C) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun C _ => by split_ifs <;> ring
    rw [hsix, ← hout]
    ring
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun c _ => hrow c, Finset.sum_sub_distrib]
  simp

/-- **ONE TRIPLE HAS A GAP.**  Let `Σ s_c < 3` and let no two atoms be parallel.  Some triple `C`
of the family, with the vector `m` of `N m = n_C`, has `6 α² ≤ n_C ⬝ m` at each label and a label
out of `C` with `α ≠ 0` and `6 α² < n_C ⬝ m`.  If no triple has such a label, each triple has
`Σ_{c ∉ C} 6 α² ≤ n_C ⬝ m`, and the count gives `6 - Σ s_c ≤ 3`. -/
theorem exists_triple_gap (hW : ∑ c, s c < 3) (hnu : ∀ C ∈ F, 0 ≤ nu C)
    (hN : ∀ y : Fin 3 → ℝ, y ≠ 0 → 0 < y ⬝ᵥ normalSum F n nu *ᵥ y)
    (hstat : ∀ (c : Fin 6) (z : Fin 3 → ℝ),
      z ⬝ᵥ atomNormal F n nu c *ᵥ a c = s c * (z ⬝ᵥ normalSum F n nu *ᵥ a c))
    (hweight : ∀ c, a c ⬝ᵥ normalSum F n nu *ᵥ a c = 1 / 6)
    (hpar : ∀ c d : Fin 6, c ≠ d → ∀ ratio : ℝ, a d ≠ ratio • a c) :
    ∃ C ∈ F, ∃ m : Fin 3 → ℝ, normalSum F n nu *ᵥ m = n C
      ∧ (∀ c, 6 * (a c ⬝ᵥ n C) ^ 2 ≤ n C ⬝ᵥ m)
      ∧ ∃ c, c ∉ C ∧ a c ⬝ᵥ n C ≠ 0 ∧ 6 * (a c ⬝ᵥ n C) ^ 2 < n C ⬝ᵥ m := by
  by_contra hall
  have hbound : ∀ C ∈ F, ∑ c, (if c ∈ C then 0 else 6 * (a c ⬝ᵥ n C) ^ 2)
      ≤ n C ⬝ᵥ (normalSum F n nu)⁻¹ *ᵥ n C := by
    intro C hC
    have hm := normalSum_mulVec_inv_mulVec F n nu hN (n C)
    have hle := six_mul_sq_le_dotProduct a F n nu hN hweight hm
    have heq : ∀ c, c ∉ C → a c ⬝ᵥ n C ≠ 0
        → (normalSum F n nu)⁻¹ *ᵥ n C = (6 * (a c ⬝ᵥ n C)) • a c := by
      intro c hc hne
      refine eq_smul_of_dotProduct_le a F n nu hN hweight hm ?_
      by_contra hlt
      exact hall ⟨C, hC, _, hm, hle, c, hc, hne, not_le.mp hlt⟩
    by_cases hex : ∃ c, c ∉ C ∧ a c ⬝ᵥ n C ≠ 0
    · obtain ⟨base, hbase, hbaseNe⟩ := hex
      have hothers : ∀ c, c ≠ base → (if c ∈ C then 0 else 6 * (a c ⬝ᵥ n C) ^ 2) = 0 := by
        intro c hcne
        by_cases hc : c ∈ C
        · rw [ite_eq_left hc]
        · rw [ite_eq_right hc]
          by_contra hnz
          have hne : a c ⬝ᵥ n C ≠ 0 := by
            intro hzero
            exact hnz (by rw [hzero]; ring)
          have hsame : (6 * (a c ⬝ᵥ n C)) • a c = (6 * (a base ⬝ᵥ n C)) • a base := by
            rw [← heq c hc hne, ← heq base hbase hbaseNe]
          have hsix : (6 * (a c ⬝ᵥ n C)) ≠ 0 := mul_ne_zero (by norm_num) hne
          refine hpar base c (Ne.symm hcne) ((6 * (a c ⬝ᵥ n C))⁻¹ * (6 * (a base ⬝ᵥ n C))) ?_
          rw [← smul_smul, ← hsame, smul_smul, inv_mul_cancel₀ hsix, one_smul]
      rw [Finset.sum_eq_single base (fun c _ hcne => hothers c hcne)
        (fun hnot => absurd (Finset.mem_univ base) hnot), ite_eq_right hbase]
      exact hle base
    · have hzero : ∀ c, (if c ∈ C then 0 else 6 * (a c ⬝ᵥ n C) ^ 2) = 0 := by
        intro c
        by_cases hc : c ∈ C
        · rw [ite_eq_left hc]
        · rw [ite_eq_right hc]
          have hval : a c ⬝ᵥ n C = 0 := by
            by_contra hne
            exact hex ⟨c, hc, hne⟩
          rw [hval]
          ring
      rw [Finset.sum_eq_zero fun c _ => hzero c]
      have hnonneg := dotProduct_normalSum_mulVec_self_nonneg F n nu hN
        ((normalSum F n nu)⁻¹ *ᵥ n C)
      rw [hm, dotProduct_comm] at hnonneg
      exact hnonneg
  have hsum : ∑ C ∈ F, nu C * ∑ c, (if c ∈ C then 0 else 6 * (a c ⬝ᵥ n C) ^ 2) ≤ 3 := by
    rw [← sum_nu_dotProduct_inv_mulVec F n nu hN]
    exact Finset.sum_le_sum fun C hC => mul_le_mul_of_nonneg_left (hbound C hC) (hnu C hC)
  rw [sum_nu_sum_outside_sq a s F n nu hstat hweight] at hsum
  linarith

/-! ### The count-six theorem -/

/-- **A CRITICAL MOTION WITH A NEGATIVE MAJORANT.**  Let the family have six triples or less.
Let a motion `(x*, σ*)` have the polar form `g_C*` and a positive value `g_C*(x*, σ*)`, for a
triple `C*` of the family.  The seven motions (the six atom scalings and `(x*, σ*)`) have a
combination `u = (t_c a_c + r x*_c, t_c + r σ*_c)`, not zero, with `g_C(u) = 0` at each triple.
Its majorant is `-(1/3) Σ t² - r² g_C*(x*, σ*) < 0`. -/
theorem exists_critical_majorantPolar_neg (hcard : F.card ≤ 6)
    (hweight : ∀ c, a c ⬝ᵥ normalSum F n nu *ᵥ a c = 1 / 6) {base : Finset (Fin 6)}
    (hbase : base ∈ F) (xs : Fin 6 → Fin 3 → ℝ) (σs : Fin 6 → ℝ)
    (hriesz : ∀ (y : Fin 6 → Fin 3 → ℝ) (ρ : Fin 6 → ℝ),
      majorantPolar a s F n nu xs σs y ρ = frozenGradient a s n base y ρ)
    (hpos : 0 < frozenGradient a s n base xs σs) :
    ∃ (x : Fin 6 → Fin 3 → ℝ) (σ : Fin 6 → ℝ),
      (∀ C ∈ F, frozenGradient a s n C x σ = 0) ∧ majorantPolar a s F n nu x σ x σ < 0 := by
  classical
  obtain ⟨t, r, hne, hrow⟩ : ∃ (t : Fin 6 → ℝ) (r : ℝ), (t ≠ 0 ∨ r ≠ 0)
      ∧ ∀ C ∈ F, frozenGradient a s n C xs σs * r
        + ∑ c, (2 * tightCoeff s C c - 1) * (a c ⬝ᵥ n C) ^ 2 * t c = 0 := by
    let system : Matrix {C // C ∈ F} (Option (Fin 6)) ℝ := Matrix.of fun C column =>
      column.elim (frozenGradient a s n C.1 xs σs)
        fun c => (2 * tightCoeff s C.1 c - 1) * (a c ⬝ᵥ n C.1) ^ 2
    have hker : LinearMap.ker system.mulVecLin ≠ ⊥ := by
      refine LinearMap.ker_ne_bot_of_finrank_lt ?_
      rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
        Fintype.card_coe, Fintype.card_option, Fintype.card_fin]
      omega
    obtain ⟨solution, hmem, hsolution⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    have hzero : system *ᵥ solution = 0 := LinearMap.mem_ker.mp hmem
    refine ⟨fun c => solution (some c), solution none, ?_, fun C hC => ?_⟩
    · by_contra hboth
      push Not at hboth
      refine hsolution (funext fun column => ?_)
      cases column with
      | none => exact hboth.2
      | some c => exact congrFun hboth.1 c
    · have hentry : ∑ column, system ⟨C, hC⟩ column * solution column = 0 :=
        congrFun hzero ⟨C, hC⟩
      rw [Fintype.sum_option] at hentry
      exact hentry
  refine ⟨(fun c => t c • a c) + r • xs, t + r • σs, fun C hC => ?_, ?_⟩
  · rw [frozenGradient_add_smul, frozenGradient_scaling]
    linarith [hrow C hC]
  · rw [majorantPolar_add_smul, hriesz, hriesz, frozenGradient_scaling,
      majorantPolar_scaling a s F n nu hweight]
    have hflat : ∑ c, (2 * tightCoeff s base c - 1) * (a c ⬝ᵥ n base) ^ 2 * t c
        = -(frozenGradient a s n base xs σs * r) := by
      linarith [hrow base hbase]
    rw [hflat]
    have hsq : 0 ≤ ∑ c, t c ^ 2 := Finset.sum_nonneg fun c _ => sq_nonneg _
    by_cases hr : r = 0
    · have ht : t ≠ 0 := hne.resolve_right (not_not.mpr hr)
      obtain ⟨c, hc⟩ := Function.ne_iff.mp ht
      have hsqPos : 0 < ∑ c, t c ^ 2 :=
        Finset.sum_pos' (fun c _ => sq_nonneg _)
          ⟨c, Finset.mem_univ c, lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hc))⟩
      rw [hr]
      nlinarith
    · have hrPos : 0 < r ^ 2 * frozenGradient a s n base xs σs :=
        mul_pos (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hr))) hpos
      nlinarith

/-- **THE COUNT-SIX THEOREM (T6), WITH THE STATIONARITY IN THE PAIRED FORM.**  Let the family
have six triples or less.  Hypotheses: `0 < s_c < 1` and `Σ s_c < 3`, the tightness scalar
`Σ_c ζ α² = 0` of each triple, `ν ≥ 0`, `N` positive definite, the stationarity
`zᵀ N_c a_c = s_c zᵀ N a_c`, the weight equations `a_cᵀ N a_c = 1/6`, and no two parallel atoms.
Then some motion `(x, σ)` of the atoms and of the level weights has `g_C(x, σ) = 0` at each triple
of the family and `FROZ(x, σ) < 0`. -/
theorem exists_critical_frozenWeightForm_neg_of_card_le_six (hcard : F.card ≤ 6)
    (hs0 : ∀ c, 0 < s c) (hs : ∀ c, s c < 1) (hW : ∑ c, s c < 3)
    (htight : ∀ C ∈ F, ∑ c, tightCoeff s C c * (a c ⬝ᵥ n C) ^ 2 = 0)
    (hnu : ∀ C ∈ F, 0 ≤ nu C)
    (hN : ∀ y : Fin 3 → ℝ, y ≠ 0 → 0 < y ⬝ᵥ normalSum F n nu *ᵥ y)
    (hstat : ∀ (c : Fin 6) (z : Fin 3 → ℝ),
      z ⬝ᵥ atomNormal F n nu c *ᵥ a c = s c * (z ⬝ᵥ normalSum F n nu *ᵥ a c))
    (hweight : ∀ c, a c ⬝ᵥ normalSum F n nu *ᵥ a c = 1 / 6)
    (hpar : ∀ c d : Fin 6, c ≠ d → ∀ ratio : ℝ, a d ≠ ratio • a c) :
    ∃ (x : Fin 6 → Fin 3 → ℝ) (σ : Fin 6 → ℝ),
      (∀ C ∈ F, frozenGradient a s n C x σ = 0) ∧ frozenWeightForm a s F n nu x σ < 0 := by
  obtain ⟨base, hbase, m, hm, hle, witness, hout, hne, hlt⟩ :=
    exists_triple_gap a s F n nu hW hnu hN hstat hweight hpar
  have hpos := frozenGradient_rieszAtom_pos a s n hs0 hs (htight base hbase) hle hout hne hlt
  obtain ⟨x, σ, hflat, hneg⟩ := exists_critical_majorantPolar_neg a s F n nu hcard hweight hbase
    (rieszAtom a s n base m) (rieszWeight a s n base)
    (majorantPolar_rieszAtom a s F n nu hs hweight hm) hpos
  exact ⟨x, σ, hflat,
    lt_of_le_of_lt (frozenWeightForm_le_majorantPolar a s F n nu hs hnu hstat hweight x σ) hneg⟩

/-- **THE COUNT-SIX THEOREM (T6)** of agent HF5, with the stationarity as a vector equation
`N_c a_c = s_c N a_c`.  The normals are not necessarily unit vectors. -/
theorem exists_critical_frozenWeightForm_neg_of_card_eq_six (hcard : F.card = 6)
    (hs : ∀ c, 0 < s c ∧ s c < 1) (hW : ∑ c, s c < 3)
    (htight : ∀ C ∈ F, ∑ c, ((if c ∈ C then 1 else 0) - s c) * (a c ⬝ᵥ n C) ^ 2 = 0)
    (hnu : ∀ C ∈ F, 0 ≤ nu C)
    (hN : ∀ y : Fin 3 → ℝ, y ≠ 0 → 0 < y ⬝ᵥ normalSum F n nu *ᵥ y)
    (hstat : ∀ c, atomNormal F n nu c *ᵥ a c = s c • normalSum F n nu *ᵥ a c)
    (hweight : ∀ c, a c ⬝ᵥ normalSum F n nu *ᵥ a c = 1 / 6)
    (hpar : ∀ c d : Fin 6, c ≠ d → ∀ ratio : ℝ, a d ≠ ratio • a c) :
    ∃ (x : Fin 6 → Fin 3 → ℝ) (σ : Fin 6 → ℝ),
      (∀ C ∈ F, frozenGradient a s n C x σ = 0) ∧ frozenWeightForm a s F n nu x σ < 0 :=
  exists_critical_frozenWeightForm_neg_of_card_le_six a s F n nu hcard.le (fun c => (hs c).1)
    (fun c => (hs c).2) hW htight hnu hN
    (fun c z => by rw [hstat c, dotProduct_smul, smul_eq_mul]) hweight hpar

/-- **THE MULTIPLIER SUM OF THE BLOCK BOUNDS IS THE FROZEN FORM.**  The stationarity removes the
terms of the shift `σ_c / (2 s_c)` along the atom. -/
theorem sum_nu_blockBound_eq_frozenWeightForm
    (hstat : ∀ (c : Fin 6) (z : Fin 3 → ℝ),
      z ⬝ᵥ atomNormal F n nu c *ᵥ a c = s c * (z ⬝ᵥ normalSum F n nu *ᵥ a c))
    (x : Fin 6 → Fin 3 → ℝ) (σ : Fin 6 → ℝ) :
    ∑ C ∈ F, nu C * ∑ c, (tightCoeff s C c
          * (x c ⬝ᵥ n C - σ c / (2 * s c) * (a c ⬝ᵥ n C)) ^ 2
        - 2 * σ c * (a c ⬝ᵥ n C) * (x c ⬝ᵥ n C))
      = frozenWeightForm a s F n nu x σ := by
  rw [frozenWeightForm]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hxx := sum_nu_tightCoeff_mul s F n nu c (x c) (x c)
  have hxa := sum_nu_tightCoeff_mul s F n nu c (x c) (a c)
  have haa := sum_nu_tightCoeff_mul s F n nu c (a c) (a c)
  have hform := dotProduct_normalSum_mulVec F n nu (x c) (a c)
  rw [hstat c (x c), sub_self] at hxa
  rw [hstat c (a c), sub_self] at haa
  have hexpand : ∑ C ∈ F, nu C * (tightCoeff s C c
          * (x c ⬝ᵥ n C - σ c / (2 * s c) * (a c ⬝ᵥ n C)) ^ 2
        - 2 * σ c * (a c ⬝ᵥ n C) * (x c ⬝ᵥ n C))
      = ∑ C ∈ F, nu C * (tightCoeff s C c * ((x c ⬝ᵥ n C) * (x c ⬝ᵥ n C)))
        - 2 * (σ c / (2 * s c))
          * ∑ C ∈ F, nu C * (tightCoeff s C c * ((x c ⬝ᵥ n C) * (a c ⬝ᵥ n C)))
        + (σ c / (2 * s c)) ^ 2
          * ∑ C ∈ F, nu C * (tightCoeff s C c * ((a c ⬝ᵥ n C) * (a c ⬝ᵥ n C)))
        - 2 * σ c * ∑ C ∈ F, nu C * (x c ⬝ᵥ n C) * (a c ⬝ᵥ n C) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun C _ => by ring
  rw [hexpand, hxx, hxa, haa, ← hform, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul]
  ring

/-- **THE NORMAL SUM IS POSITIVE DEFINITE**, if the multipliers are not negative and the normals
with a positive multiplier span `ℝ³`. -/
theorem dotProduct_normalSum_mulVec_pos (hnu : ∀ C ∈ F, 0 ≤ nu C)
    (hspan : ∀ normal : Fin 3 → ℝ, (∀ C ∈ F, 0 < nu C → normal ⬝ᵥ n C = 0) → normal = 0)
    {y : Fin 3 → ℝ} (hy : y ≠ 0) : 0 < y ⬝ᵥ normalSum F n nu *ᵥ y := by
  rw [dotProduct_normalSum_mulVec]
  obtain ⟨witness, hwitness, hpos, hne⟩ : ∃ C ∈ F, 0 < nu C ∧ y ⬝ᵥ n C ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hy (hspan y hall)
  refine Finset.sum_pos' (fun C hC => ?_) ⟨witness, hwitness, ?_⟩
  · rw [mul_assoc]
    exact mul_nonneg (hnu C hC) (mul_self_nonneg _)
  · rw [mul_assoc]
    exact mul_pos hpos (mul_self_pos.mpr hne)

end Abstract

/-! ## Part 2: the bridge to the chart language of the kernel -/

open TransverseAtom

/-- **THE LEVEL WEIGHT** `s_c = w_c + v` of a label at a chart point. -/
noncomputable def chartLevel (point : ChartPoint 6 3) (c : Fin 6) : ℝ :=
  point.weight c + chartObjective point

/-- **THE ATOM** `a_c = W_c / √s_c` of a label, for a frame `W` of the chart. -/
noncomputable def chartAtom (point : ChartPoint 6 3) (frame : Matrix (Fin 6) (Fin 3) ℝ)
    (c : Fin 6) : Fin 3 → ℝ :=
  (Real.sqrt (chartLevel point c))⁻¹ • frame c

/-- **THE ROWS OF THE FRAME MOTION** of a motion `(x, σ)` of the atoms and of the level weights:
`X_c = √s_c x_c + (σ_c / (2 s_c)) W_c`.  The frame `W = diag(√s) A` moves by `X`. -/
noncomputable def motionRows (point : ChartPoint 6 3) (frame : Matrix (Fin 6) (Fin 3) ℝ)
    (x : Fin 6 → Fin 3 → ℝ) (σ : Fin 6 → ℝ) : Matrix (Fin 6) (Fin 3) ℝ :=
  Matrix.of fun c =>
    Real.sqrt (chartLevel point c) • x c + (σ c / (2 * chartLevel point c)) • frame c

/-! ### The scalar identities of one label -/

/-- The term of a label of the triple in the flat functional. -/
private theorem flat_term_of_mem {lvl q yv β p σ r α : ℝ} (hq0 : q ≠ 0) (hq : q ^ 2 = lvl)
    (hβ : β = lvl * yv) (hr : r = q * p + σ / (2 * lvl) * β) (hα : α = q⁻¹ * β) :
    2 * (yv - β) * r - σ * yv ^ 2 = 2 * (1 - lvl) * α * p - σ * α ^ 2 := by
  subst hq hβ hr hα
  field_simp
  ring

/-- The term of a label out of the triple in the flat functional. -/
private theorem flat_term_of_notMem {lvl q yv β p σ r α : ℝ} (hq0 : q ≠ 0) (hq : q ^ 2 = lvl)
    (hy : yv = 0) (hr : r = q * p + σ / (2 * lvl) * β) (hα : α = q⁻¹ * β) :
    2 * (yv - β) * r - σ * yv ^ 2 = 2 * (-lvl) * α * p - σ * α ^ 2 := by
  subst hq hy hr hα
  field_simp
  ring

/-- The term of a label of the triple in the block bound. -/
private theorem bound_term_of_mem {lvl q yv β p σ r α : ℝ} (hq0 : q ≠ 0) (hq : q ^ 2 = lvl)
    (hβ : β = lvl * yv) (hr : r = q * p + σ / (2 * lvl) * β) (hα : α = q⁻¹ * β) :
    (r - σ * yv) ^ 2 / lvl - r ^ 2
      = (1 - lvl) * (p - σ / (2 * lvl) * α) ^ 2 - 2 * σ * α * p := by
  subst hq hβ hr hα
  field_simp
  ring

/-- The term of a label out of the triple in the block bound. -/
private theorem bound_term_of_notMem {lvl q β p σ r α : ℝ} (hq0 : q ≠ 0) (hq : q ^ 2 = lvl)
    (hr : r = q * p + σ / (2 * lvl) * β) (hα : α = q⁻¹ * β) :
    0 - r ^ 2 = (-lvl) * (p - σ / (2 * lvl) * α) ^ 2 - 2 * σ * α * p := by
  subst hq hr hα
  field_simp
  ring

/-- The term of a label of the triple in the tightness scalar. -/
private theorem tight_term_of_mem {lvl q yv β α : ℝ} (hq0 : q ≠ 0) (hq : q ^ 2 = lvl)
    (hβ : β = lvl * yv) (hα : α = q⁻¹ * β) : (1 - lvl) * α ^ 2 = yv * β - β * β := by
  subst hq hβ hα
  have hcancel : q⁻¹ * (q ^ 2 * yv) = q * yv := by
    rw [pow_two, mul_assoc, inv_mul_cancel_left₀ hq0]
  rw [hcancel]
  ring

/-- The term of a label out of the triple in the tightness scalar. -/
private theorem tight_term_of_notMem {lvl q yv β α : ℝ} (hq0 : q ≠ 0) (hq : q ^ 2 = lvl)
    (hy : yv = 0) (hα : α = q⁻¹ * β) : (-lvl) * α ^ 2 = yv * β - β * β := by
  subst hq hy hα
  field_simp
  ring

/-! ### The dictionary of the atoms, the normals and the frame motion -/

/-- The inner product of a frame row with the normal `Wᵀ y` is the entry of the chart image. -/
theorem frame_dotProduct_transpose_mulVec {point : ChartPoint 6 3}
    {frame : Matrix (Fin 6) (Fin 3) ℝ} (hchart : point.chart = frame * frameᵀ) (y : Fin 6 → ℝ)
    (c : Fin 6) : frame c ⬝ᵥ frameᵀ *ᵥ y = (point.chart *ᵥ y) c := by
  rw [hchart, ← Matrix.mulVec_mulVec]
  rfl

/-- The inner product of an atom with the normal `Wᵀ y` is `(P y)_c / √s_c`. -/
theorem chartAtom_dotProduct_transpose_mulVec {point : ChartPoint 6 3}
    {frame : Matrix (Fin 6) (Fin 3) ℝ} (hchart : point.chart = frame * frameᵀ) (y : Fin 6 → ℝ)
    (c : Fin 6) :
    chartAtom point frame c ⬝ᵥ frameᵀ *ᵥ y
      = (Real.sqrt (chartLevel point c))⁻¹ * (point.chart *ᵥ y) c := by
  rw [chartAtom, smul_dotProduct, smul_eq_mul, frame_dotProduct_transpose_mulVec hchart]

/-- The image `r = L P y` of the frame motion `L = X Wᵀ` of a motion `(x, σ)` has the entries
`√s_c (x_c ⬝ Wᵀ y) + (σ_c / (2 s_c)) (P y)_c`. -/
theorem motionImage_motionRows_apply {point : ChartPoint 6 3}
    {frame : Matrix (Fin 6) (Fin 3) ℝ} (hchart : point.chart = frame * frameᵀ)
    (hparseval : frameᵀ * frame = 1) (x : Fin 6 → Fin 3 → ℝ) (σ : Fin 6 → ℝ) (y : Fin 6 → ℝ)
    (c : Fin 6) :
    motionImage point.chart (motionRows point frame x σ * frameᵀ) y c
      = Real.sqrt (chartLevel point c) * (x c ⬝ᵥ frameᵀ *ᵥ y)
        + σ c / (2 * chartLevel point c) * (point.chart *ᵥ y) c := by
  have hword : motionRows point frame x σ * frameᵀ * (frame * frameᵀ)
      = motionRows point frame x σ * frameᵀ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc frameᵀ, hparseval, Matrix.one_mul]
  have hvec : motionImage point.chart (motionRows point frame x σ * frameᵀ) y
      = motionRows point frame x σ *ᵥ (frameᵀ *ᵥ y) := by
    rw [motionImage, hchart, Matrix.mulVec_mulVec, hword, ← Matrix.mulVec_mulVec]
  have hrow : (motionRows point frame x σ *ᵥ (frameᵀ *ᵥ y)) c
      = (Real.sqrt (chartLevel point c) • x c + (σ c / (2 * chartLevel point c)) • frame c)
        ⬝ᵥ frameᵀ *ᵥ y := rfl
  rw [hvec, hrow, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
    frame_dotProduct_transpose_mulVec hchart]

/-! ### The first order: the flat functional is the frozen gradient -/

/-- The flat functional is its value at the weight direction zero minus the weight term. -/
theorem chartFlatFunctional_eq_zero_weight_sub (projection skew : Matrix (Fin 6) (Fin 6) ℝ)
    (σ y : Fin 6 → ℝ) :
    chartFlatFunctional projection skew σ y
      = chartFlatFunctional projection skew 0 y - ∑ c, σ c * y c ^ 2 := by
  rw [chartFlatFunctional_eq, chartFlatFunctional_eq]
  simp

/-- **THE FLAT FUNCTIONAL OF A FRAME MOTION** at the weight direction zero is
`2 (y - P y) ⬝ (L P y)`. -/
theorem chartFlatFunctional_frameMotionSkew_zero (point : ChartPoint 6 3)
    (motion : Matrix (Fin 6) (Fin 6) ℝ) (y : Fin 6 → ℝ) :
    chartFlatFunctional point.chart (frameMotionSkew point.chart motion) 0 y
      = 2 * ((y - point.chart *ᵥ y) ⬝ᵥ motionImage point.chart motion y) := by
  have hsymm : point.chartᵀ = point.chart := point.isSymmetric
  have hidem : point.chart * point.chart = point.chart := point.isIdempotent
  have hslopeVec : chartSlopeMatrix point.chart (frameMotionSkew point.chart motion) 0 *ᵥ y
      = motionImage point.chart motion y - point.chart *ᵥ motionImage point.chart motion y
        + point.chart *ᵥ motionCoImage point.chart motion y := by
    rw [chartSlopeMatrix_frameMotionSkew hidem, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec,
      Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.one_mulVec, motionImage, motionCoImage]
  have hco : (point.chart *ᵥ y) ⬝ᵥ motionCoImage point.chart motion y
      = (y - point.chart *ᵥ y) ⬝ᵥ motionImage point.chart motion y := by
    rw [motionCoImage, dotProduct_mulVec_eq_transpose, Matrix.transpose_transpose,
      dotProduct_comm]
    rfl
  rw [chartFlatFunctional, hslopeVec, dotProduct_add, dotProduct_sub,
    dotProduct_mulVec_of_symm hsymm y (motionImage point.chart motion y),
    dotProduct_mulVec_of_symm hsymm y (motionCoImage point.chart motion y), hco, sub_dotProduct]
  ring

/-- **THE FLAT FUNCTIONAL IS THE FROZEN GRADIENT.**  Let `y` be tight on the triple `T` and let
`n_T = Wᵀ y`.  The flat functional of the kernel at the frame motion of `(x, σ)` and the weight
direction `σ` is the frozen gradient `g_T(x, σ)` of the atom chart. -/
theorem chartFlatFunctional_motionRows_eq_frozenGradient (point : ChartPoint 6 3)
    {frame : Matrix (Fin 6) (Fin 3) ℝ} (hchart : point.chart = frame * frameᵀ)
    (hparseval : frameᵀ * frame = 1) (hfloor : ∀ c, 0 < chartLevel point c)
    {T : Finset (Fin 6)} {y : Fin 6 → ℝ}
    (htight : IsChartTightDirection point.chart point.weight (chartObjective point) T y)
    {n : Finset (Fin 6) → Fin 3 → ℝ} (hn : n T = frameᵀ *ᵥ y) (x : Fin 6 → Fin 3 → ℝ)
    (σ : Fin 6 → ℝ) :
    chartFlatFunctional point.chart
        (frameMotionSkew point.chart (motionRows point frame x σ * frameᵀ)) σ y
      = frozenGradient (chartAtom point frame) (chartLevel point) n T x σ := by
  rw [chartFlatFunctional_eq_zero_weight_sub, chartFlatFunctional_frameMotionSkew_zero,
    frozenGradient, dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hlvl : 0 < chartLevel point c := hfloor c
  have hq0 : Real.sqrt (chartLevel point c) ≠ 0 := (Real.sqrt_pos.mpr hlvl).ne'
  have hqsq : Real.sqrt (chartLevel point c) ^ 2 = chartLevel point c := Real.sq_sqrt hlvl.le
  have hα : chartAtom point frame c ⬝ᵥ n T
      = (Real.sqrt (chartLevel point c))⁻¹ * (point.chart *ᵥ y) c := by
    rw [hn, chartAtom_dotProduct_transpose_mulVec hchart]
  have hr : motionImage point.chart (motionRows point frame x σ * frameᵀ) y c
      = Real.sqrt (chartLevel point c) * (x c ⬝ᵥ n T)
        + σ c / (2 * chartLevel point c) * (point.chart *ᵥ y) c := by
    rw [hn, motionImage_motionRows_apply hchart hparseval]
  rw [Pi.sub_apply]
  by_cases hc : c ∈ T
  · have hβ : (point.chart *ᵥ y) c = chartLevel point c * y c :=
      chart_mulVec_apply_of_isChartTightDirection htight hc
    have hident := flat_term_of_mem hq0 hqsq hβ hr hα
    rw [tightCoeff_of_mem _ hc]
    linarith
  · have hy : y c = 0 := htight.hasSupport c hc
    have hident := flat_term_of_notMem (β := (point.chart *ᵥ y) c) hq0 hqsq hy hr hα
    rw [tightCoeff_of_notMem _ hc]
    linarith

/-! ### The second order: the block bound -/

/-- The straight second coefficient is its value at the weight direction zero minus the weight
term `2 Σ_c σ_c z_c y_c`. -/
theorem straightSecondCoefficient_eq_zero_weight_sub (point : ChartPoint 6 3)
    (skew : Matrix (Fin 6) (Fin 6) ℝ) (σ y z : Fin 6 → ℝ) :
    straightSecondCoefficient point skew σ y z
      = straightSecondCoefficient point skew 0 y z - 2 * ∑ c, σ c * (z c * y c) := by
  have hdiagonalZero : Matrix.diagonal (0 : Fin 6 → ℝ) = 0 := Matrix.diagonal_zero
  have hslope : chartSlopeMatrix point.chart skew σ
      = chartSlopeMatrix point.chart skew 0 - Matrix.diagonal σ := by
    rw [chartSlopeMatrix, chartSlopeMatrix, hdiagonalZero, sub_zero]
  have hzy : z ⬝ᵥ (Matrix.diagonal σ *ᵥ y) = ∑ c, σ c * (z c * y c) := by
    simp only [dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun c _ => by ring
  have hyz : y ⬝ᵥ (Matrix.diagonal σ *ᵥ z) = ∑ c, σ c * (z c * y c) := by
    simp only [dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun c _ => by ring
  rw [straightSecondCoefficient, straightSecondCoefficient, rayleighCoefficientTwo,
    rayleighCoefficientTwo, hslope, Matrix.sub_mulVec, Matrix.sub_mulVec, dotProduct_sub,
    dotProduct_sub, hzy, hyz]
  ring

/-- **THE BLOCK BOUND.**  Let `y` be tight on the triple `T` and let `n_T = Wᵀ y`.  At a test
vector `z` with support in `T` and `P z = P r - P t`, the straight second coefficient of the
frame motion of `(x, σ)` with the weight direction `σ` is at most
`Σ_c (ζ (x_c ⬝ n_T - (σ_c / (2 s_c)) α)² - 2 σ_c α (x_c ⬝ n_T)) + 2 (P r) ⬝ t`. -/
theorem straightSecondCoefficient_motionRows_le (point : ChartPoint 6 3)
    {frame : Matrix (Fin 6) (Fin 3) ℝ} (hchart : point.chart = frame * frameᵀ)
    (hparseval : frameᵀ * frame = 1) (hfloor : ∀ c, 0 < chartLevel point c)
    {T : Finset (Fin 6)} {y z : Fin 6 → ℝ}
    (htight : IsChartTightDirection point.chart point.weight (chartObjective point) T y)
    {n : Finset (Fin 6) → Fin 3 → ℝ} (hn : n T = frameᵀ *ᵥ y) (x : Fin 6 → Fin 3 → ℝ)
    (σ : Fin 6 → ℝ) (hsupport : ∀ c, c ∉ T → z c = 0)
    (htest : point.chart *ᵥ z
      = point.chart *ᵥ motionImage point.chart (motionRows point frame x σ * frameᵀ) y
        - point.chart *ᵥ motionCoImage point.chart (motionRows point frame x σ * frameᵀ) y) :
    straightSecondCoefficient point
        (frameMotionSkew point.chart (motionRows point frame x σ * frameᵀ)) σ y z
      ≤ ∑ c, (tightCoeff (chartLevel point) T c
            * (x c ⬝ᵥ n T
              - σ c / (2 * chartLevel point c) * (chartAtom point frame c ⬝ᵥ n T)) ^ 2
          - 2 * σ c * (chartAtom point frame c ⬝ᵥ n T) * (x c ⬝ᵥ n T))
        + 2 * ((point.chart
            *ᵥ motionImage point.chart (motionRows point frame x σ * frameᵀ) y)
          ⬝ᵥ motionCoImage point.chart (motionRows point frame x σ * frameᵀ) y) := by
  rw [straightSecondCoefficient_eq_zero_weight_sub,
    straightSecondCoefficient_frameMotionSkew_eq_of_chart_mulVec point _ y z htest]
  set image := motionImage point.chart (motionRows point frame x σ * frameᵀ) y with himage
  have hkey : -∑ c, (point.weight c + chartObjective point) * z c ^ 2 + 2 * (z ⬝ᵥ image)
        - image ⬝ᵥ image - 2 * ∑ c, σ c * (z c * y c)
      ≤ ∑ c, (tightCoeff (chartLevel point) T c
            * (x c ⬝ᵥ n T
              - σ c / (2 * chartLevel point c) * (chartAtom point frame c ⬝ᵥ n T)) ^ 2
          - 2 * σ c * (chartAtom point frame c ⬝ᵥ n T) * (x c ⬝ᵥ n T)) := by
    have hsplit : -∑ c, (point.weight c + chartObjective point) * z c ^ 2 + 2 * (z ⬝ᵥ image)
          - image ⬝ᵥ image - 2 * ∑ c, σ c * (z c * y c)
        = ∑ c, (-(chartLevel point c * z c ^ 2) + 2 * (z c * image c) - image c * image c
          - 2 * (σ c * (z c * y c))) := by
      simp only [dotProduct, Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_neg_distrib, chartLevel]
    rw [hsplit]
    refine Finset.sum_le_sum fun c _ => ?_
    have hlvl : 0 < chartLevel point c := hfloor c
    have hq0 : Real.sqrt (chartLevel point c) ≠ 0 := (Real.sqrt_pos.mpr hlvl).ne'
    have hqsq : Real.sqrt (chartLevel point c) ^ 2 = chartLevel point c := Real.sq_sqrt hlvl.le
    have hα : chartAtom point frame c ⬝ᵥ n T
        = (Real.sqrt (chartLevel point c))⁻¹ * (point.chart *ᵥ y) c := by
      rw [hn, chartAtom_dotProduct_transpose_mulVec hchart]
    have hr : image c = Real.sqrt (chartLevel point c) * (x c ⬝ᵥ n T)
        + σ c / (2 * chartLevel point c) * (point.chart *ᵥ y) c := by
      rw [himage, hn, motionImage_motionRows_apply hchart hparseval]
    by_cases hc : c ∈ T
    · have hβ : (point.chart *ᵥ y) c = chartLevel point c * y c :=
        chart_mulVec_apply_of_isChartTightDirection htight hc
      have hident := bound_term_of_mem hq0 hqsq hβ hr hα
      have hsq : -(chartLevel point c * z c ^ 2) + 2 * (z c * (image c - σ c * y c))
          ≤ (image c - σ c * y c) ^ 2 / chartLevel point c := by
        rw [le_div_iff₀ hlvl]
        nlinarith [sq_nonneg (chartLevel point c * z c - (image c - σ c * y c))]
      rw [tightCoeff_of_mem _ hc]
      linarith
    · have hident := bound_term_of_notMem hq0 hqsq hr hα
      rw [hsupport c hc, tightCoeff_of_notMem _ hc]
      linarith
  linarith

/-! ### The hypotheses of the count-six theorem at a chart point -/

/-- **THE TIGHTNESS SCALAR.**  Let `y` be tight on the triple `T` and let `n_T = Wᵀ y`.  Then
`Σ_c ζ α² = y ⬝ P y - |P y|² = 0`. -/
theorem sum_tightCoeff_chartAtom_sq (point : ChartPoint 6 3)
    {frame : Matrix (Fin 6) (Fin 3) ℝ} (hchart : point.chart = frame * frameᵀ)
    (hfloor : ∀ c, 0 < chartLevel point c) {T : Finset (Fin 6)} {y : Fin 6 → ℝ}
    (htight : IsChartTightDirection point.chart point.weight (chartObjective point) T y)
    {n : Finset (Fin 6) → Fin 3 → ℝ} (hn : n T = frameᵀ *ᵥ y) :
    ∑ c, tightCoeff (chartLevel point) T c * (chartAtom point frame c ⬝ᵥ n T) ^ 2 = 0 := by
  have hsymm : point.chartᵀ = point.chart := point.isSymmetric
  have hidem : point.chart * point.chart = point.chart := point.isIdempotent
  have hterm : ∀ c, tightCoeff (chartLevel point) T c * (chartAtom point frame c ⬝ᵥ n T) ^ 2
      = y c * (point.chart *ᵥ y) c - (point.chart *ᵥ y) c * (point.chart *ᵥ y) c := by
    intro c
    have hlvl : 0 < chartLevel point c := hfloor c
    have hq0 : Real.sqrt (chartLevel point c) ≠ 0 := (Real.sqrt_pos.mpr hlvl).ne'
    have hqsq : Real.sqrt (chartLevel point c) ^ 2 = chartLevel point c := Real.sq_sqrt hlvl.le
    have hα : chartAtom point frame c ⬝ᵥ n T
        = (Real.sqrt (chartLevel point c))⁻¹ * (point.chart *ᵥ y) c := by
      rw [hn, chartAtom_dotProduct_transpose_mulVec hchart]
    by_cases hc : c ∈ T
    · have hβ : (point.chart *ᵥ y) c = chartLevel point c * y c :=
        chart_mulVec_apply_of_isChartTightDirection htight hc
      rw [tightCoeff_of_mem _ hc]
      exact tight_term_of_mem hq0 hqsq hβ hα
    · have hy : y c = 0 := htight.hasSupport c hc
      rw [tightCoeff_of_notMem _ hc]
      exact tight_term_of_notMem hq0 hqsq hy hα
  have hfirst : ∑ c, y c * (point.chart *ᵥ y) c = y ⬝ᵥ (point.chart *ᵥ y) := rfl
  have hsecond : ∑ c, (point.chart *ᵥ y) c * (point.chart *ᵥ y) c
      = (point.chart *ᵥ y) ⬝ᵥ (point.chart *ᵥ y) := rfl
  rw [Finset.sum_congr rfl fun c _ => hterm c, Finset.sum_sub_distrib, hfirst, hsecond,
    ← dotProduct_mulVec_of_symm hsymm, Matrix.mulVec_mulVec, hidem, sub_self]

/-- **THE WEIGHT EQUATIONS.**  `a_cᵀ N a_c = 1/6` at each label.  This is the diagonal of
`P Ξ P`. -/
theorem chartAtom_dotProduct_normalSum_mulVec_self (point : ChartPoint 6 3)
    {frame : Matrix (Fin 6) (Fin 3) ℝ} (hchart : point.chart = frame * frameᵀ)
    (hfloor : ∀ c, 0 < chartLevel point c) {family : Finset (Finset (Fin 6))}
    {multiplier : Finset (Fin 6) → ℝ} {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ T ∈ family,
      IsChartTightDirection point.chart point.weight (chartObjective point) T (tightDir T))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ T ∈ family, multiplier T * tightDir T atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hcommute : point.chart * chartAssemblyMatrix family multiplier tightDir
      = chartAssemblyMatrix family multiplier tightDir * point.chart)
    {n : Finset (Fin 6) → Fin 3 → ℝ} (hn : ∀ T, n T = frameᵀ *ᵥ tightDir T) (c : Fin 6) :
    chartAtom point frame c ⬝ᵥ normalSum family n multiplier *ᵥ chartAtom point frame c
      = 1 / 6 := by
  have hlvl : 0 < chartLevel point c := hfloor c
  have hqsq : Real.sqrt (chartLevel point c) ^ 2 = chartLevel point c := Real.sq_sqrt hlvl.le
  have hdiag : ∑ T ∈ family, multiplier T * (point.chart *ᵥ tightDir T) c ^ 2
      = chartLevel point c * (6 : ℝ)⁻¹ :=
    sum_multiplier_chart_mulVec_sq_eq point htight hassembly hcommute c
  have hterm : ∀ T ∈ family,
      multiplier T * (chartAtom point frame c ⬝ᵥ n T) * (chartAtom point frame c ⬝ᵥ n T)
        = (Real.sqrt (chartLevel point c))⁻¹ ^ 2
          * (multiplier T * (point.chart *ᵥ tightDir T) c ^ 2) := by
    intro T _
    rw [hn T, chartAtom_dotProduct_transpose_mulVec hchart]
    ring
  have hinv : (Real.sqrt (chartLevel point c))⁻¹ ^ 2 * chartLevel point c = 1 := by
    rw [inv_pow, hqsq]
    exact inv_mul_cancel₀ hlvl.ne'
  rw [dotProduct_normalSum_mulVec, Finset.sum_congr rfl hterm, ← Finset.mul_sum, hdiag,
    ← mul_assoc, hinv]
  norm_num

/-- **THE COMMUTATION AT A LABEL.**  For a vector `z` of `ℝ³` the vector `Ξ W z` is in the range
of the chart.  Its entry at the label `c` is `Σ_T μ_T (z ⬝ n_T) (P y_T)_c` and also
`Σ_T μ_T (z ⬝ n_T) (y_T)_c`. -/
theorem sum_multiplier_dotProduct_mul_chart_mulVec_eq (point : ChartPoint 6 3)
    {frame : Matrix (Fin 6) (Fin 3) ℝ} (hchart : point.chart = frame * frameᵀ)
    (hparseval : frameᵀ * frame = 1) {family : Finset (Finset (Fin 6))}
    {multiplier : Finset (Fin 6) → ℝ} {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (hcommute : point.chart * chartAssemblyMatrix family multiplier tightDir
      = chartAssemblyMatrix family multiplier tightDir * point.chart)
    (z : Fin 3 → ℝ) (c : Fin 6) :
    ∑ T ∈ family, multiplier T
        * ((z ⬝ᵥ frameᵀ *ᵥ tightDir T) * (point.chart *ᵥ tightDir T) c)
      = ∑ T ∈ family, multiplier T * ((z ⬝ᵥ frameᵀ *ᵥ tightDir T) * tightDir T c) := by
  have hpair : ∀ T, z ⬝ᵥ frameᵀ *ᵥ tightDir T = (frame *ᵥ z) ⬝ᵥ tightDir T := by
    intro T
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hrange : point.chart *ᵥ (frame *ᵥ z) = frame *ᵥ z := by
    rw [hchart, Matrix.mulVec_mulVec, Matrix.mul_assoc, hparseval, Matrix.mul_one]
  set assemblyVec : Fin 6 → ℝ := chartAssemblyMatrix family multiplier tightDir *ᵥ (frame *ᵥ z)
    with hassemblyVec
  have hexpand : assemblyVec
      = ∑ T ∈ family, (multiplier T * ((frame *ᵥ z) ⬝ᵥ tightDir T)) • tightDir T := by
    rw [hassemblyVec, chartAssemblyMatrix, Matrix.sum_mulVec]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Matrix.smul_mulVec, atomMatrix, vecMulVec_mulVec_eq, smul_smul, dotProduct_comm]
  have hfixed : point.chart *ᵥ assemblyVec = assemblyVec := by
    rw [hassemblyVec, Matrix.mulVec_mulVec, hcommute, ← Matrix.mulVec_mulVec, hrange]
  have hleft : (point.chart *ᵥ assemblyVec) c
      = ∑ T ∈ family, multiplier T
        * (((frame *ᵥ z) ⬝ᵥ tightDir T) * (point.chart *ᵥ tightDir T) c) := by
    rw [hexpand, Matrix.mulVec_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    ring
  have hright : assemblyVec c
      = ∑ T ∈ family, multiplier T * (((frame *ᵥ z) ⬝ᵥ tightDir T) * tightDir T c) := by
    rw [hexpand, Finset.sum_apply]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Pi.smul_apply, smul_eq_mul]
    ring
  simp only [hpair]
  rw [← hleft, ← hright, hfixed]

/-- **THE STATIONARITY.**  `zᵀ N_c a_c = s_c zᵀ N a_c` at each label and each vector `z`.  This
is the commutation of the assembly with the chart. -/
theorem dotProduct_atomNormal_mulVec_chartAtom (point : ChartPoint 6 3)
    {frame : Matrix (Fin 6) (Fin 3) ℝ} (hchart : point.chart = frame * frameᵀ)
    (hparseval : frameᵀ * frame = 1) {family : Finset (Finset (Fin 6))}
    {multiplier : Finset (Fin 6) → ℝ} {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ T ∈ family,
      IsChartTightDirection point.chart point.weight (chartObjective point) T (tightDir T))
    (hcommute : point.chart * chartAssemblyMatrix family multiplier tightDir
      = chartAssemblyMatrix family multiplier tightDir * point.chart)
    {n : Finset (Fin 6) → Fin 3 → ℝ} (hn : ∀ T, n T = frameᵀ *ᵥ tightDir T) (c : Fin 6)
    (z : Fin 3 → ℝ) :
    z ⬝ᵥ atomNormal family n multiplier c *ᵥ chartAtom point frame c
      = chartLevel point c * (z ⬝ᵥ normalSum family n multiplier *ᵥ chartAtom point frame c) := by
  have hkey := sum_multiplier_dotProduct_mul_chart_mulVec_eq point hchart hparseval hcommute z c
  have hleft : ∀ T ∈ family,
      (if c ∈ T then multiplier T * (z ⬝ᵥ n T) * (chartAtom point frame c ⬝ᵥ n T) else 0)
        = (Real.sqrt (chartLevel point c))⁻¹ * chartLevel point c
          * (multiplier T * ((z ⬝ᵥ frameᵀ *ᵥ tightDir T) * tightDir T c)) := by
    intro T hT
    rw [hn T, chartAtom_dotProduct_transpose_mulVec hchart]
    by_cases hc : c ∈ T
    · have hβ : (point.chart *ᵥ tightDir T) c = chartLevel point c * tightDir T c :=
        chart_mulVec_apply_of_isChartTightDirection (htight T hT) hc
      rw [ite_eq_left hc, hβ]
      ring
    · rw [ite_eq_right hc, (htight T hT).hasSupport c hc]
      ring
  have hright : ∀ T ∈ family,
      chartLevel point c * (multiplier T * (z ⬝ᵥ n T) * (chartAtom point frame c ⬝ᵥ n T))
        = (Real.sqrt (chartLevel point c))⁻¹ * chartLevel point c
          * (multiplier T * ((z ⬝ᵥ frameᵀ *ᵥ tightDir T) * (point.chart *ᵥ tightDir T) c)) := by
    intro T _
    rw [hn T, chartAtom_dotProduct_transpose_mulVec hchart]
    ring
  rw [dotProduct_atomNormal_mulVec, dotProduct_normalSum_mulVec, Finset.mul_sum,
    Finset.sum_congr rfl hleft, Finset.sum_congr rfl hright, ← Finset.mul_sum, ← Finset.mul_sum,
    hkey]

end CountSix

open CountSix TransverseAtom

/-- **NO TWO ATOMS OF A CRUX ARE PARALLEL.**  The atoms `W_c / √s_c` are positive multiples of
the design atoms. -/
theorem SixThreeCrux.chartAtom_ne_smul (crux : SixThreeCrux)
    (hfloor : ∀ c, 0 < chartLevel (chartPointOfDesign crux.design) c) (c d : Fin 6)
    (hne : c ≠ d) (ratio : ℝ) :
    chartAtom (chartPointOfDesign crux.design) (scaledAtomRows crux.design) d
      ≠ ratio • chartAtom (chartPointOfDesign crux.design) (scaledAtomRows crux.design) c := by
  intro hparallel
  obtain ⟨scale, hscale⟩ : ∃ scale : Fin 6 → ℝ, ∀ label,
      scale label = (Real.sqrt (chartLevel (chartPointOfDesign crux.design) label))⁻¹
        * Real.sqrt (crux.design.weight label) := ⟨_, fun _ => rfl⟩
  have hscaleNe : ∀ label : Fin 6, scale label ≠ 0 := fun label => by
    rw [hscale label]
    exact mul_ne_zero (inv_ne_zero (Real.sqrt_pos.mpr (hfloor label)).ne')
      (Real.sqrt_pos.mpr (crux.design.weight_pos label)).ne'
  have hrow : ∀ label : Fin 6,
      chartAtom (chartPointOfDesign crux.design) (scaledAtomRows crux.design) label
        = scale label • crux.design.atom label := fun label => by
    rw [chartAtom, scaledAtomRows_row, smul_smul, hscale label]
  rw [hrow d, hrow c, smul_smul] at hparallel
  refine crux.hasNoParallelPair ⟨c, d, (scale d)⁻¹ * (ratio * scale c), hne, ?_⟩
  rw [← smul_smul, ← hparallel, smul_smul, inv_mul_cancel₀ (hscaleNe d), one_smul]

/-- **THE AVERAGE DESCENT AT A COUNT-SIX CRUX.**  Let a crux have six argmax triples and no more.
For each tight selection with the first-order package of the kernel, some skew direction and
some weight direction of sum zero are flat on each argmax triple, and the multiplier average of
the straight second coefficients at some test vectors is negative.  This is the conclusion of
`Gtz.AverageDescentLawSixThree` at this crux.  The direction is the critical motion of the
count-six theorem of the atom chart with the weights. -/
theorem SixThreeCrux.exists_flat_neg_average_of_card_eq_six (crux : SixThreeCrux)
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
    (hweightSum : ∑ atomIndex : Fin 6, (chartPointOfDesign crux.design).weight atomIndex = 1)
    (hcommute : (chartPointOfDesign crux.design).chart
        * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir
      = chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir * (chartPointOfDesign crux.design).chart) :
    ∃ (skew : Matrix (Fin 6) (Fin 6) ℝ) (weightDir : Fin 6 → ℝ)
      (testVec : Finset (Fin 6) → (Fin 6 → ℝ)),
      skewᵀ = -skew
        ∧ (∑ atomIndex : Fin 6, weightDir atomIndex = 0)
        ∧ (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
            ∀ atomIndex : Fin 6, atomIndex ∉ triple → testVec triple atomIndex = 0)
        ∧ (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
            chartFlatFunctional (chartPointOfDesign crux.design).chart skew weightDir
              (tightDir triple) = 0)
        ∧ ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
            multiplier triple * straightSecondCoefficient (chartPointOfDesign crux.design)
              skew weightDir (tightDir triple) (testVec triple) < 0 := by
  have hspan := positiveSpanSixThree crux tightDir multiplier htight hassembly hannihilator
    hnonneg hmulSum hweightSum hcommute hsix
  set design := crux.design with hdesign
  set point := chartPointOfDesign design with hpoint
  set family := chartArgmaxFamily point with hfamily
  set frame := scaledAtomRows design with hframe
  have hparseval : frameᵀ * frame = 1 := transpose_mul_scaledAtomRows design
  have hchart : point.chart = frame * frameᵀ := rfl
  have hcommuteBlock : point.chart * chartAssemblyMatrix family multiplier tightDir
      = chartAssemblyMatrix family multiplier tightDir * point.chart := hcommute
  have hfloor : ∀ c, 0 < chartLevel point c := crux.weight_add_value_pos_of_tightDir htight
  -- the data of the atom chart
  obtain ⟨n, hn⟩ : ∃ n : Finset (Fin 6) → Fin 3 → ℝ, ∀ T, n T = frameᵀ *ᵥ tightDir T :=
    ⟨fun T => frameᵀ *ᵥ tightDir T, fun _ => rfl⟩
  have hvalue : chartObjective point < 0 := crux.hasNegativeChartValue
  have hweightLe : ∀ c, point.weight c ≤ 1 := fun c => by
    rw [← point.weight_sum_one]
    exact Finset.single_le_sum (fun label _ => point.weight_nonneg label) (Finset.mem_univ c)
  have hlevelLt : ∀ c, chartLevel point c < 1 := fun c => by
    have hle := hweightLe c
    rw [chartLevel]
    linarith
  have hlevelSum : ∑ c, chartLevel point c < 3 := by
    have hsum : ∑ c, chartLevel point c = 1 + 6 * chartObjective point := by
      simp only [chartLevel]
      rw [Finset.sum_add_distrib, point.weight_sum_one, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      norm_num
    rw [hsum]
    linarith
  have htightScalar : ∀ T ∈ family,
      ∑ c, tightCoeff (chartLevel point) T c * (chartAtom point frame c ⬝ᵥ n T) ^ 2 = 0 :=
    fun T hT => sum_tightCoeff_chartAtom_sq point hchart hfloor (htight T hT) (hn T)
  have hposDef : ∀ y : Fin 3 → ℝ, y ≠ 0 → 0 < y ⬝ᵥ normalSum family n multiplier *ᵥ y :=
    fun y hy => dotProduct_normalSum_mulVec_pos family n multiplier hnonneg
      (fun normal hperp => hspan normal fun T hT hpos => by
        rw [← hn T]
        exact hperp T hT hpos) hy
  have hstat : ∀ (c : Fin 6) (z : Fin 3 → ℝ),
      z ⬝ᵥ CountSix.atomNormal family n multiplier c *ᵥ chartAtom point frame c
        = chartLevel point c
          * (z ⬝ᵥ CountSix.normalSum family n multiplier *ᵥ chartAtom point frame c) :=
    fun c z => dotProduct_atomNormal_mulVec_chartAtom point hchart hparseval htight
      hcommuteBlock hn c z
  have hweight : ∀ c,
      chartAtom point frame c ⬝ᵥ normalSum family n multiplier *ᵥ chartAtom point frame c
        = 1 / 6 :=
    fun c => chartAtom_dotProduct_normalSum_mulVec_self point hchart hfloor htight hassembly
      hcommuteBlock hn c
  have hpar : ∀ c d : Fin 6, c ≠ d → ∀ ratio : ℝ,
      chartAtom point frame d ≠ ratio • chartAtom point frame c :=
    fun c d hne ratio => crux.chartAtom_ne_smul hfloor c d hne ratio
  -- the critical motion of the count-six theorem
  obtain ⟨x, σ, hcritical, hneg⟩ := exists_critical_frozenWeightForm_neg_of_card_le_six
    (chartAtom point frame) (chartLevel point) family n multiplier hsix.le hfloor hlevelLt
    hlevelSum htightScalar hnonneg hposDef hstat hweight hpar
  set motion : Matrix (Fin 6) (Fin 6) ℝ := motionRows point frame x σ * frameᵀ with hmotion
  -- the flat functionals
  have hflat : ∀ T ∈ family,
      chartFlatFunctional point.chart (frameMotionSkew point.chart motion) σ (tightDir T) = 0 :=
    fun T hT => by
      rw [hmotion, chartFlatFunctional_motionRows_eq_frozenGradient point hchart hparseval hfloor
        (htight T hT) (hn T) x σ]
      exact hcritical T hT
  -- the weight direction has the sum zero
  have hsigma : ∑ c, σ c = 0 := by
    have hrelation := sum_multiplier_chartFlatFunctional_eq_zero family multiplier tightDir
      hcommuteBlock (frameMotionSkew point.chart motion)
    have henergy := sum_multiplier_mul_blockEnergy_eq hassembly σ
    have hzero : ∑ T ∈ family, multiplier T
        * chartFlatFunctional point.chart (frameMotionSkew point.chart motion) σ (tightDir T)
        = 0 :=
      Finset.sum_eq_zero fun T hT => by rw [hflat T hT, mul_zero]
    have hsplit : ∑ T ∈ family, multiplier T
          * chartFlatFunctional point.chart (frameMotionSkew point.chart motion) σ (tightDir T)
        = ∑ T ∈ family, multiplier T
            * chartFlatFunctional point.chart (frameMotionSkew point.chart motion) 0 (tightDir T)
          - ∑ T ∈ family, multiplier T * ∑ c, σ c * tightDir T c ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [chartFlatFunctional_eq_zero_weight_sub]
      ring
    rw [hsplit, hrelation, henergy] at hzero
    linarith
  -- the test vectors of the fixed normals
  have hexists : ∀ T ∈ family, ∃ testVec : Fin 6 → ℝ,
      (∀ atomIndex, atomIndex ∉ T → testVec atomIndex = 0)
        ∧ point.chart *ᵥ testVec
          = point.chart *ᵥ (motionImage point.chart motion (tightDir T)
            - motionCoImage point.chart motion (tightDir T)) :=
    fun T hT => crux.exists_testVec_chart_mulVec_eq htight hT _
  choose! testVec htestSupport htestChart using hexists
  refine ⟨frameMotionSkew point.chart motion, σ, testVec,
    frameMotionSkew_transpose point.isSymmetric _, hsigma, htestSupport, hflat, ?_⟩
  -- the average is at most the frozen form
  have hblock : ∀ T ∈ family, multiplier T
        * straightSecondCoefficient point (frameMotionSkew point.chart motion) σ (tightDir T)
          (testVec T)
      ≤ multiplier T * ∑ c, (tightCoeff (chartLevel point) T c
            * (x c ⬝ᵥ n T
              - σ c / (2 * chartLevel point c) * (chartAtom point frame c ⬝ᵥ n T)) ^ 2
          - 2 * σ c * (chartAtom point frame c ⬝ᵥ n T) * (x c ⬝ᵥ n T))
        + 2 * (multiplier T * ((point.chart *ᵥ motionImage point.chart motion (tightDir T))
          ⬝ᵥ motionCoImage point.chart motion (tightDir T))) := by
    intro T hT
    have hone := mul_le_mul_of_nonneg_left
      (straightSecondCoefficient_motionRows_le point hchart hparseval hfloor (htight T hT) (hn T)
        x σ (htestSupport T hT) (by rw [htestChart T hT, Matrix.mulVec_sub]))
      (hnonneg T hT)
    rw [← hmotion] at hone
    linarith
  have hcorrection := sum_multiplier_chart_motionImage_dotProduct_motionCoImage_eq_zero point
    family multiplier tightDir hcommuteBlock motion
  have hfrozen := sum_nu_blockBound_eq_frozenWeightForm (chartAtom point frame) (chartLevel point)
    family n multiplier hstat x σ
  refine lt_of_le_of_lt (Finset.sum_le_sum hblock) ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hcorrection, hfrozen]
  linarith

/-! ## Part 3: the rung -/

/-- **NO CRUX HAS EXACTLY SIX ARGMAX TRIPLES.**  The count-six stratum falls to one scalar
inequality (`Gtz.SixThreeCrux.false_of_neg_average_of_card_eq_six`), and the critical motion of
the count-six theorem gives the negative average. -/
theorem isSixThreeActiveCountExcluded_six : IsSixThreeActiveCountExcluded 6 :=
  fun crux hcount => crux.false_of_neg_average_of_card_eq_six hcount
    fun _ _ htight hassembly hannihilator hnonneg hmulSum hweightSum hcommute =>
      crux.exists_flat_neg_average_of_card_eq_six hcount htight hassembly hannihilator hnonneg
        hmulSum hweightSum hcommute

/-- **A CRUX HAS SEVEN ARGMAX TRIPLES OR MORE.**  The kernel floor is six
(`Gtz.SixThreeCrux.six_le_card_chartArgmaxFamily`), and the count six is not possible. -/
theorem SixThreeCrux.seven_le_card_chartArgmaxFamily (crux : SixThreeCrux) :
    7 ≤ (chartArgmaxFamily (chartPointOfDesign crux.design)).card := by
  have hfloor := crux.six_le_card_chartArgmaxFamily
  have hne := isSixThreeActiveCountExcluded_six crux
  omega

end Gtz
