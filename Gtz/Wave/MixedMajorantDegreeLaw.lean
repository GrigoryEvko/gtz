/-
# The mixed majorant of the atom chart with the weights (the weight degree law, abstract form)

Agent HF9.  Report: `scratchpad/fakecrux/logs/fresh/forks/hf9_report.txt`.

The file continues the abstract part of `Gtz/Wave/CountSixExclusion.lean` (namespace
`Gtz.CountSix`, the data `a s F n nu`).  It is pure linear algebra over `ℝ`.

A LOW VECTOR of a label `c` is a vector `κ` of `ℝ³` that is orthogonal to the normal `n_C` of each
triple `C` of the family that holds `c`.  The frozen form `FROZ` is `-s_c κᵀ N κ` on a low vector.
The file takes `m` low vectors `kap i` at the labels `lab i`.  The low vectors of one label are
orthonormal in the form `N`.

* `mixedMajorantPolar` is the majorant of `CountSixExclusion.lean` minus the squares of the low
  coordinates `κ_iᵀ N x_{c(i)}`.  `frozenWeightForm_le_mixedMajorantPolar`: the frozen form of each
  multiplier with the same normal sum is at most the mixed majorant.
* `mixedRieszAtom` and `mixedMajorantPolar_mixedRieszAtom`: the Riesz motion of EACH triple `D` of
  the family in the mixed majorant.  `frozenGradient_mixedRieszAtom_pos`: its value is a sum of
  terms that are not negative, and it is positive if one label out of `D` with no low vector has a
  strict Cauchy-Schwarz bound.
* `exists_triple_gap_off_low`: the count.  If the labels with no low vector have
  `Σ (1 - s_c) > 3`, one triple has such a label.
* `exists_critical_forall_frozenWeightForm_neg_of_low`: THE THEOREM.  A family of `6 + m` triples
  or less has a critical motion with a negative mixed majorant, and the frozen form of each
  multiplier is negative at this motion.

For `m = 0` the theorem is `exists_critical_frozenWeightForm_neg_of_card_le_six` (the count-six
theorem).  The hypothesis `F.card ≤ 6 + m` is the place where the count enters.

THE BRIDGE TO A CRUX (namespace `Gtz`).  Each bridge theorem has the hypothesis
`Gtz.SixThreeCrux.HasPositiveSpan` (the regular assembly quadric).  The module
`Gtz/Wave/RegularAssemblyQuadric.lean` proves it at each crux
(`Gtz.SixThreeCrux.hasPositiveSpan`).  The last section gives the forms with no hypothesis:
`SixThreeCrux.card_filter_mem_of_card_eq_seven`, `SixThreeCrux.card_filter_mem_of_card_eq_eight`,
`SixThreeCrux.three_le_card_filter_mem_or_of_card_eq_eight` and
`SixThreeCrux.normal_eq_zero_of_forall_mem_perp_of_card_eq_seven`.

* `SixThreeCrux.false_of_lowVectors_of_hasPositiveSpan`: a crux with `m` low vectors, four labels
  or more with no low vector, and `6 + m` argmax triples or less is a contradiction.  The proof
  uses the bridge of `CountSixExclusion.lean`, the equality of the form `N` for each multiplier
  (`Gtz.SixThreeCrux.eq_of_forall_row_form_eq`) and the Gordan descent theorem
  (`Gtz.SixThreeCrux.false_of_forall_packageMultiplier_neg_average_of_slope_nonpos`).
* `SixThreeCrux.normal_eq_zero_of_forall_mem_perp_of_card_le_seven`: at a crux with seven argmax
  triples or less, the tight vectors of the triples that hold a label span `ℝ³`.
* `SixThreeCrux.three_le_card_filter_mem_of_card_le_seven` and
  `SixThreeCrux.card_filter_mem_le_four_of_card_eq_seven`: each label of a count-seven crux is in
  three or four argmax triples.
* `SixThreeCrux.two_le_card_filter_mem_of_card_le_eight` and
  `SixThreeCrux.card_filter_mem_le_six_of_card_eq_eight`: each label of a count-eight crux is in
  two to six argmax triples.
* `SixThreeCrux.false_of_two_labels_perp_of_card_le_eight` and
  `SixThreeCrux.three_le_card_filter_mem_or_of_card_le_eight`: one label at most of a count-eight
  crux is in two argmax triples or less.
-/
import Mathlib
import Gtz.Wave.CountSixExclusion
import Gtz.Wave.GordanDescent
import Gtz.Wave.RegularAssemblyQuadric

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

namespace CountSix

section LowVectors

variable (a : Fin 6 → Fin 3 → ℝ) (s : Fin 6 → ℝ) (F : Finset (Finset (Fin 6)))
  (n : Finset (Fin 6) → Fin 3 → ℝ) (nu : Finset (Fin 6) → ℝ)
  {m : ℕ} (lab : Fin m → Fin 6) (kap : Fin m → Fin 3 → ℝ)

/-- **THE LOW COMBINATION AT A LABEL**: the sum of the vectors `q_i κ_i` of the low vectors of the
label `c`. -/
noncomputable def lowVec (q : Fin m → ℝ) (c : Fin 6) : Fin 3 → ℝ :=
  ∑ i, if lab i = c then q i • kap i else 0

/-- The dot product of a low combination with a vector. -/
theorem lowVec_dotProduct (q : Fin m → ℝ) (c : Fin 6) (v : Fin 3 → ℝ) :
    lowVec lab kap q c ⬝ᵥ v = ∑ i, if lab i = c then q i * (kap i ⬝ᵥ v) else 0 := by
  rw [lowVec, sum_dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · rw [smul_dotProduct, smul_eq_mul]
  · rw [zero_dotProduct]

/-- A sum over the low vectors is a sum over the labels of the sums over the low vectors of each
label. -/
theorem sum_low_eq_sum_label (g : Fin m → Fin 6 → ℝ) :
    ∑ i, g i (lab i) = ∑ c, ∑ i, if lab i = c then g i c else 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_ite_eq]
  simp

/-- A low combination of a label is orthogonal to the normal of each triple of the family that
holds the label. -/
theorem lowVec_dotProduct_normal_eq_zero
    (hperp : ∀ i, ∀ C ∈ F, lab i ∈ C → kap i ⬝ᵥ n C = 0) (q : Fin m → ℝ) {c : Fin 6}
    {C : Finset (Fin 6)} (hC : C ∈ F) (hc : c ∈ C) : lowVec lab kap q c ⬝ᵥ n C = 0 := by
  rw [lowVec_dotProduct]
  refine Finset.sum_eq_zero fun i _ => ?_
  split_ifs with hi
  · rw [hperp i C hC (hi ▸ hc), mul_zero]
  · rfl

/-- The form `N_c` of a label is zero at a low combination of the label, in the first place. -/
theorem lowVec_dotProduct_atomNormal_mulVec
    (hperp : ∀ i, ∀ C ∈ F, lab i ∈ C → kap i ⬝ᵥ n C = 0) (q : Fin m → ℝ) (c : Fin 6)
    (z : Fin 3 → ℝ) : lowVec lab kap q c ⬝ᵥ atomNormal F n nu c *ᵥ z = 0 := by
  rw [dotProduct_atomNormal_mulVec]
  refine Finset.sum_eq_zero fun C hC => ?_
  split_ifs with hc
  · rw [lowVec_dotProduct_normal_eq_zero F n lab kap hperp q hC hc]
    ring
  · rfl

/-- The form `N_c` of a label is zero at a low combination of the label, in the second place. -/
theorem dotProduct_atomNormal_mulVec_lowVec
    (hperp : ∀ i, ∀ C ∈ F, lab i ∈ C → kap i ⬝ᵥ n C = 0) (q : Fin m → ℝ) (c : Fin 6)
    (z : Fin 3 → ℝ) : z ⬝ᵥ atomNormal F n nu c *ᵥ lowVec lab kap q c = 0 := by
  rw [dotProduct_atomNormal_mulVec]
  refine Finset.sum_eq_zero fun C hC => ?_
  split_ifs with hc
  · rw [lowVec_dotProduct_normal_eq_zero F n lab kap hperp q hC hc]
    ring
  · rfl

/-- **A LOW COMBINATION IS ORTHOGONAL TO ITS ATOM IN THE FORM `N`.**  The stationarity gives
`s_c vᵀ N a_c = vᵀ N_c a_c = 0`. -/
theorem lowVec_dotProduct_normalSum_mulVec_atom (hs0 : ∀ c, 0 < s c)
    (hstat : ∀ (c : Fin 6) (z : Fin 3 → ℝ),
      z ⬝ᵥ atomNormal F n nu c *ᵥ a c = s c * (z ⬝ᵥ normalSum F n nu *ᵥ a c))
    (hperp : ∀ i, ∀ C ∈ F, lab i ∈ C → kap i ⬝ᵥ n C = 0) (q : Fin m → ℝ) (c : Fin 6) :
    lowVec lab kap q c ⬝ᵥ normalSum F n nu *ᵥ a c = 0 := by
  have hzero := hstat c (lowVec lab kap q c)
  rw [lowVec_dotProduct_atomNormal_mulVec F n nu lab kap hperp q c (a c)] at hzero
  exact (mul_eq_zero.mp hzero.symm).resolve_left (hs0 c).ne'

/-- The form `N` of a low combination and a vector. -/
theorem lowVec_dotProduct_normalSum_mulVec (q : Fin m → ℝ) (c : Fin 6) (z : Fin 3 → ℝ) :
    lowVec lab kap q c ⬝ᵥ normalSum F n nu *ᵥ z
      = ∑ i, if lab i = c then q i * (kap i ⬝ᵥ normalSum F n nu *ᵥ z) else 0 :=
  lowVec_dotProduct lab kap q c (normalSum F n nu *ᵥ z)

/-- **THE FORM `N` OF TWO LOW COMBINATIONS OF ONE LABEL** is the sum of the products of the
coefficients, if the low vectors of each label are orthonormal in the form `N`. -/
theorem lowVec_dotProduct_normalSum_mulVec_lowVec
    (hortho : ∀ i j, lab i = lab j →
      kap i ⬝ᵥ normalSum F n nu *ᵥ kap j = if i = j then 1 else 0)
    (q r : Fin m → ℝ) (c : Fin 6) :
    lowVec lab kap q c ⬝ᵥ normalSum F n nu *ᵥ lowVec lab kap r c
      = ∑ i, if lab i = c then q i * r i else 0 := by
  rw [lowVec_dotProduct_normalSum_mulVec]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with hi
  · rw [dotProduct_normalSum_mulVec_comm, lowVec_dotProduct_normalSum_mulVec]
    have hinner : ∑ j, (if lab j = c then r j * (kap j ⬝ᵥ normalSum F n nu *ᵥ kap i) else 0)
        = r i := by
      rw [Finset.sum_eq_single i]
      · rw [ite_eq_left hi, hortho i i rfl, ite_eq_left rfl, mul_one]
      · intro j _ hji
        split_ifs with hj
        · rw [hortho j i (hj.trans hi.symm), ite_eq_right hji, mul_zero]
        · rfl
      · intro hnot
        exact absurd (Finset.mem_univ i) hnot
    rw [hinner]
  · rfl

/-- **THE OUTSIDE BOUND WITH THE LOW VECTORS** (the inequality of Bessel).
`6 (1 - s_c) (zᵀ N a_c)² + Σ_{i at c} (κ_iᵀ N z)² ≤ zᵀ (N - N_c) z`.  The bound of the kernel at the
vector `z - Σ_{i at c} (κ_iᵀ N z) κ_i`. -/
theorem six_mul_sq_add_low_le_outside (hs0 : ∀ c, 0 < s c) (hs : ∀ c, s c < 1)
    (hnu : ∀ C ∈ F, 0 ≤ nu C)
    (hstat : ∀ (c : Fin 6) (z : Fin 3 → ℝ),
      z ⬝ᵥ atomNormal F n nu c *ᵥ a c = s c * (z ⬝ᵥ normalSum F n nu *ᵥ a c))
    (hweight : ∀ c, a c ⬝ᵥ normalSum F n nu *ᵥ a c = 1 / 6)
    (hortho : ∀ i j, lab i = lab j →
      kap i ⬝ᵥ normalSum F n nu *ᵥ kap j = if i = j then 1 else 0)
    (hperp : ∀ i, ∀ C ∈ F, lab i ∈ C → kap i ⬝ᵥ n C = 0) (c : Fin 6) (z : Fin 3 → ℝ) :
    6 * (1 - s c) * (z ⬝ᵥ normalSum F n nu *ᵥ a c) ^ 2
        + ∑ i, (if lab i = c then (kap i ⬝ᵥ normalSum F n nu *ᵥ z) ^ 2 else 0)
      ≤ z ⬝ᵥ normalSum F n nu *ᵥ z - z ⬝ᵥ atomNormal F n nu c *ᵥ z := by
  set q : Fin m → ℝ := fun i => kap i ⬝ᵥ normalSum F n nu *ᵥ z with hq
  set v : Fin 3 → ℝ := lowVec lab kap q c with hv
  have hout := six_mul_sq_le_outside a s F n nu hs hnu hstat hweight c (z - v)
  have hva : v ⬝ᵥ normalSum F n nu *ᵥ a c = 0 :=
    lowVec_dotProduct_normalSum_mulVec_atom a s F n nu lab kap hs0 hstat hperp q c
  have hvz : v ⬝ᵥ normalSum F n nu *ᵥ z = ∑ i, if lab i = c then q i * q i else 0 :=
    lowVec_dotProduct_normalSum_mulVec F n nu lab kap q c z
  have hzv : z ⬝ᵥ normalSum F n nu *ᵥ v = ∑ i, if lab i = c then q i * q i else 0 := by
    rw [dotProduct_normalSum_mulVec_comm, hvz]
  have hvv : v ⬝ᵥ normalSum F n nu *ᵥ v = ∑ i, if lab i = c then q i * q i else 0 :=
    lowVec_dotProduct_normalSum_mulVec_lowVec F n nu lab kap hortho q q c
  have hcv1 : v ⬝ᵥ atomNormal F n nu c *ᵥ z = 0 :=
    lowVec_dotProduct_atomNormal_mulVec F n nu lab kap hperp q c z
  have hcv2 : z ⬝ᵥ atomNormal F n nu c *ᵥ v = 0 :=
    dotProduct_atomNormal_mulVec_lowVec F n nu lab kap hperp q c z
  have hcv3 : v ⬝ᵥ atomNormal F n nu c *ᵥ v = 0 :=
    lowVec_dotProduct_atomNormal_mulVec F n nu lab kap hperp q c v
  have hsq : ∑ i, (if lab i = c then (kap i ⬝ᵥ normalSum F n nu *ᵥ z) ^ 2 else 0)
      = ∑ i, if lab i = c then q i * q i else 0 :=
    Finset.sum_congr rfl fun i _ => by
      split_ifs
      · rw [hq]; ring
      · rfl
  simp only [sub_dotProduct, Matrix.mulVec_sub, dotProduct_sub, hva, hvz, hzv, hvv, hcv1, hcv2,
    hcv3] at hout
  rw [hsq]
  linarith

/-- **THE POLAR FORM OF THE MIXED MAJORANT**: the majorant minus the products of the low
coordinates `κ_iᵀ N x_{c(i)}`. -/
noncomputable def mixedMajorantPolar (x : Fin 6 → Fin 3 → ℝ) (σ : Fin 6 → ℝ)
    (y : Fin 6 → Fin 3 → ℝ) (ρ : Fin 6 → ℝ) : ℝ :=
  majorantPolar a s F n nu x σ y ρ
    - ∑ i, (kap i ⬝ᵥ normalSum F n nu *ᵥ x (lab i)) * (kap i ⬝ᵥ normalSum F n nu *ᵥ y (lab i))

/-- **THE FROZEN FORM IS BELOW THE MIXED MAJORANT** at each motion. -/
theorem frozenWeightForm_le_mixedMajorantPolar (hs0 : ∀ c, 0 < s c) (hs : ∀ c, s c < 1)
    (hnu : ∀ C ∈ F, 0 ≤ nu C)
    (hstat : ∀ (c : Fin 6) (z : Fin 3 → ℝ),
      z ⬝ᵥ atomNormal F n nu c *ᵥ a c = s c * (z ⬝ᵥ normalSum F n nu *ᵥ a c))
    (hweight : ∀ c, a c ⬝ᵥ normalSum F n nu *ᵥ a c = 1 / 6)
    (hortho : ∀ i j, lab i = lab j →
      kap i ⬝ᵥ normalSum F n nu *ᵥ kap j = if i = j then 1 else 0)
    (hperp : ∀ i, ∀ C ∈ F, lab i ∈ C → kap i ⬝ᵥ n C = 0)
    (x : Fin 6 → Fin 3 → ℝ) (σ : Fin 6 → ℝ) :
    frozenWeightForm a s F n nu x σ ≤ mixedMajorantPolar a s F n nu lab kap x σ x σ := by
  have hlow : ∑ i, (kap i ⬝ᵥ normalSum F n nu *ᵥ x (lab i))
        * (kap i ⬝ᵥ normalSum F n nu *ᵥ x (lab i))
      = ∑ c, ∑ i, if lab i = c then (kap i ⬝ᵥ normalSum F n nu *ᵥ x c) ^ 2 else 0 := by
    rw [← sum_low_eq_sum_label lab fun i c => (kap i ⬝ᵥ normalSum F n nu *ᵥ x c) ^ 2]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [mixedMajorantPolar, hlow, frozenWeightForm, majorantPolar, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun c _ => ?_
  have hout := six_mul_sq_add_low_le_outside a s F n nu lab kap hs0 hs hnu hstat hweight hortho
    hperp c (x c)
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  nlinarith [hout]

/-! ### The Riesz motion of a triple in the mixed majorant -/

/-- A low vector is orthogonal to the atom of its label in the form `N`. -/
theorem kap_dotProduct_normalSum_mulVec_atom (hs0 : ∀ c, 0 < s c)
    (hstat : ∀ (c : Fin 6) (z : Fin 3 → ℝ),
      z ⬝ᵥ atomNormal F n nu c *ᵥ a c = s c * (z ⬝ᵥ normalSum F n nu *ᵥ a c))
    (hperp : ∀ i, ∀ C ∈ F, lab i ∈ C → kap i ⬝ᵥ n C = 0) (i : Fin m) :
    kap i ⬝ᵥ normalSum F n nu *ᵥ a (lab i) = 0 := by
  have hzero := hstat (lab i) (kap i)
  have hsum : kap i ⬝ᵥ atomNormal F n nu (lab i) *ᵥ a (lab i) = 0 := by
    rw [dotProduct_atomNormal_mulVec]
    refine Finset.sum_eq_zero fun C hC => ?_
    split_ifs with hc
    · rw [hperp i C hC hc]
      ring
    · rfl
  rw [hsum] at hzero
  exact (mul_eq_zero.mp hzero.symm).resolve_left (hs0 _).ne'

/-- The low coordinate of a low combination of the same label is its coefficient. -/
theorem kap_dotProduct_normalSum_mulVec_lowVec
    (hortho : ∀ i j, lab i = lab j →
      kap i ⬝ᵥ normalSum F n nu *ᵥ kap j = if i = j then 1 else 0)
    (q : Fin m → ℝ) (i : Fin m) :
    kap i ⬝ᵥ normalSum F n nu *ᵥ lowVec lab kap q (lab i) = q i := by
  rw [dotProduct_normalSum_mulVec_comm, lowVec_dotProduct_normalSum_mulVec,
    Finset.sum_eq_single i]
  · rw [ite_eq_left rfl, hortho i i rfl, ite_eq_left rfl, mul_one]
  · intro j _ hji
    split_ifs with hj
    · rw [hortho j i hj, ite_eq_right hji, mul_zero]
    · rfl
  · intro hnot
    exact absurd (Finset.mem_univ i) hnot

/-- **THE ATOM PART OF THE RIESZ MOTION IN THE MIXED MAJORANT.**  The Riesz motion of the majorant
plus the low part `(2 α / (1 - s_c)) Σ_{i at c} (κ_i ⬝ n_D) κ_i`. -/
noncomputable def mixedRieszAtom (D : Finset (Fin 6)) (mvec : Fin 3 → ℝ) (c : Fin 6) :
    Fin 3 → ℝ :=
  rieszAtom a s n D mvec c
    + (2 * (a c ⬝ᵥ n D) / (1 - s c)) • lowVec lab kap (fun i => kap i ⬝ᵥ n D) c

/-- The low coordinate of the Riesz motion of the majorant. -/
theorem kap_dotProduct_normalSum_mulVec_rieszAtom (hs0 : ∀ c, 0 < s c)
    (hstat : ∀ (c : Fin 6) (z : Fin 3 → ℝ),
      z ⬝ᵥ atomNormal F n nu c *ᵥ a c = s c * (z ⬝ᵥ normalSum F n nu *ᵥ a c))
    (hperp : ∀ i, ∀ C ∈ F, lab i ∈ C → kap i ⬝ᵥ n C = 0)
    {D : Finset (Fin 6)} {mvec : Fin 3 → ℝ} (hm : normalSum F n nu *ᵥ mvec = n D) (i : Fin m) :
    kap i ⬝ᵥ normalSum F n nu *ᵥ rieszAtom a s n D mvec (lab i)
      = 2 * tightCoeff s D (lab i) * (a (lab i) ⬝ᵥ n D) / (1 - s (lab i)) * (kap i ⬝ᵥ n D) := by
  have hka := kap_dotProduct_normalSum_mulVec_atom a s F n nu lab kap hs0 hstat hperp i
  simp only [rieszAtom, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sub, dotProduct_add,
    dotProduct_smul, dotProduct_sub, smul_eq_mul, hm, hka]
  ring

/-- **THE LOW COORDINATE OF THE MIXED RIESZ MOTION** is `2 α (κ_i ⬝ n_D)`. -/
theorem kap_dotProduct_normalSum_mulVec_mixedRieszAtom (hs0 : ∀ c, 0 < s c) (hs : ∀ c, s c < 1)
    (hstat : ∀ (c : Fin 6) (z : Fin 3 → ℝ),
      z ⬝ᵥ atomNormal F n nu c *ᵥ a c = s c * (z ⬝ᵥ normalSum F n nu *ᵥ a c))
    (hortho : ∀ i j, lab i = lab j →
      kap i ⬝ᵥ normalSum F n nu *ᵥ kap j = if i = j then 1 else 0)
    (hperp : ∀ i, ∀ C ∈ F, lab i ∈ C → kap i ⬝ᵥ n C = 0)
    {D : Finset (Fin 6)} (hD : D ∈ F) {mvec : Fin 3 → ℝ}
    (hm : normalSum F n nu *ᵥ mvec = n D) (i : Fin m) :
    kap i ⬝ᵥ normalSum F n nu *ᵥ mixedRieszAtom a s n lab kap D mvec (lab i)
      = 2 * (a (lab i) ⬝ᵥ n D) * (kap i ⬝ᵥ n D) := by
  have hne : 1 - s (lab i) ≠ 0 := (sub_pos.mpr (hs (lab i))).ne'
  rw [mixedRieszAtom, Matrix.mulVec_add, dotProduct_add, Matrix.mulVec_smul, dotProduct_smul,
    smul_eq_mul,
    kap_dotProduct_normalSum_mulVec_rieszAtom a s F n nu lab kap hs0 hstat hperp hm i,
    kap_dotProduct_normalSum_mulVec_lowVec F n nu lab kap hortho (fun j => kap j ⬝ᵥ n D) i]
  by_cases hc : lab i ∈ D
  · rw [hperp i D hD hc]
    ring
  · rw [tightCoeff_of_notMem s hc]
    field_simp
    ring

/-- **THE RIESZ PROPERTY IN THE MIXED MAJORANT.**  Let `N m = n_D` for a triple `D` of the family.
The polar form of the mixed majorant at the mixed Riesz motion of `D` is the frozen gradient of
`D`. -/
theorem mixedMajorantPolar_mixedRieszAtom (hs0 : ∀ c, 0 < s c) (hs : ∀ c, s c < 1)
    (hstat : ∀ (c : Fin 6) (z : Fin 3 → ℝ),
      z ⬝ᵥ atomNormal F n nu c *ᵥ a c = s c * (z ⬝ᵥ normalSum F n nu *ᵥ a c))
    (hweight : ∀ c, a c ⬝ᵥ normalSum F n nu *ᵥ a c = 1 / 6)
    (hortho : ∀ i j, lab i = lab j →
      kap i ⬝ᵥ normalSum F n nu *ᵥ kap j = if i = j then 1 else 0)
    (hperp : ∀ i, ∀ C ∈ F, lab i ∈ C → kap i ⬝ᵥ n C = 0)
    {D : Finset (Fin 6)} (hD : D ∈ F) {mvec : Fin 3 → ℝ}
    (hm : normalSum F n nu *ᵥ mvec = n D) (y : Fin 6 → Fin 3 → ℝ) (ρ : Fin 6 → ℝ) :
    mixedMajorantPolar a s F n nu lab kap (mixedRieszAtom a s n lab kap D mvec)
        (rieszWeight a s n D) y ρ
      = frozenGradient a s n D y ρ := by
  have hsplit : majorantPolar a s F n nu (mixedRieszAtom a s n lab kap D mvec)
        (rieszWeight a s n D) y ρ
      = majorantPolar a s F n nu (rieszAtom a s n D mvec) (rieszWeight a s n D) y ρ
        + ∑ c, 2 * (a c ⬝ᵥ n D)
          * (lowVec lab kap (fun i => kap i ⬝ᵥ n D) c ⬝ᵥ normalSum F n nu *ᵥ y c) := by
    simp only [majorantPolar, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hne : 1 - s c ≠ 0 := (sub_pos.mpr (hs c)).ne'
    have hva := lowVec_dotProduct_normalSum_mulVec_atom a s F n nu lab kap hs0 hstat hperp
      (fun i => kap i ⬝ᵥ n D) c
    simp only [mixedRieszAtom, add_dotProduct, smul_dotProduct, smul_eq_mul, hva]
    field_simp
    ring
  have hlowsum : ∑ c, 2 * (a c ⬝ᵥ n D)
        * (lowVec lab kap (fun i => kap i ⬝ᵥ n D) c ⬝ᵥ normalSum F n nu *ᵥ y c)
      = ∑ i, 2 * (a (lab i) ⬝ᵥ n D) * (kap i ⬝ᵥ n D)
          * (kap i ⬝ᵥ normalSum F n nu *ᵥ y (lab i)) := by
    rw [sum_low_eq_sum_label lab fun i c =>
      2 * (a c ⬝ᵥ n D) * (kap i ⬝ᵥ n D) * (kap i ⬝ᵥ normalSum F n nu *ᵥ y c)]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [lowVec_dotProduct_normalSum_mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  have hcoef : ∑ i, (kap i ⬝ᵥ normalSum F n nu *ᵥ mixedRieszAtom a s n lab kap D mvec (lab i))
        * (kap i ⬝ᵥ normalSum F n nu *ᵥ y (lab i))
      = ∑ i, 2 * (a (lab i) ⬝ᵥ n D) * (kap i ⬝ᵥ n D)
          * (kap i ⬝ᵥ normalSum F n nu *ᵥ y (lab i)) :=
    Finset.sum_congr rfl fun i _ => by
      rw [kap_dotProduct_normalSum_mulVec_mixedRieszAtom a s F n nu lab kap hs0 hs hstat hortho
        hperp hD hm i]
  rw [mixedMajorantPolar, hsplit, hlowsum, hcoef,
    majorantPolar_rieszAtom a s F n nu hs hweight hm]
  ring

/-- A positive definite form is not negative. -/
theorem dotProduct_normalSum_mulVec_self_nonneg'
    (hN : ∀ y : Fin 3 → ℝ, y ≠ 0 → 0 < y ⬝ᵥ normalSum F n nu *ᵥ y) (z : Fin 3 → ℝ) :
    0 ≤ z ⬝ᵥ normalSum F n nu *ᵥ z := by
  by_cases hz : z = 0
  · rw [hz, zero_dotProduct]
  · exact (hN z hz).le

/-- **THE INEQUALITY OF BESSEL OF A NORMAL.**  Let `N m = n_D`.  Then
`6 α² + Σ_{i at c} (κ_i ⬝ n_D)² ≤ n_D ⬝ m` at each label. -/
theorem six_mul_sq_add_low_le_dotProduct (hs0 : ∀ c, 0 < s c)
    (hN : ∀ y : Fin 3 → ℝ, y ≠ 0 → 0 < y ⬝ᵥ normalSum F n nu *ᵥ y)
    (hstat : ∀ (c : Fin 6) (z : Fin 3 → ℝ),
      z ⬝ᵥ atomNormal F n nu c *ᵥ a c = s c * (z ⬝ᵥ normalSum F n nu *ᵥ a c))
    (hweight : ∀ c, a c ⬝ᵥ normalSum F n nu *ᵥ a c = 1 / 6)
    (hortho : ∀ i j, lab i = lab j →
      kap i ⬝ᵥ normalSum F n nu *ᵥ kap j = if i = j then 1 else 0)
    (hperp : ∀ i, ∀ C ∈ F, lab i ∈ C → kap i ⬝ᵥ n C = 0)
    {D : Finset (Fin 6)} {mvec : Fin 3 → ℝ} (hm : normalSum F n nu *ᵥ mvec = n D) (c : Fin 6) :
    6 * (a c ⬝ᵥ n D) ^ 2
        + ∑ i, (if lab i = c then (kap i ⬝ᵥ n D) * (kap i ⬝ᵥ n D) else 0)
      ≤ n D ⬝ᵥ mvec := by
  have hnonneg := dotProduct_normalSum_mulVec_self_nonneg' F n nu hN
    ((mvec - (6 * (a c ⬝ᵥ n D)) • a c) - lowVec lab kap (fun i => kap i ⬝ᵥ n D) c)
  have hww := dotProduct_normalSum_mulVec_sub_smul a F n nu hweight hm c
  have hva := lowVec_dotProduct_normalSum_mulVec_atom a s F n nu lab kap hs0 hstat hperp
    (fun i => kap i ⬝ᵥ n D) c
  have hvm : lowVec lab kap (fun i => kap i ⬝ᵥ n D) c ⬝ᵥ normalSum F n nu *ᵥ mvec
      = ∑ i, if lab i = c then (kap i ⬝ᵥ n D) * (kap i ⬝ᵥ n D) else 0 := by
    rw [hm, lowVec_dotProduct]
  have hvw : lowVec lab kap (fun i => kap i ⬝ᵥ n D) c
        ⬝ᵥ normalSum F n nu *ᵥ (mvec - (6 * (a c ⬝ᵥ n D)) • a c)
      = ∑ i, if lab i = c then (kap i ⬝ᵥ n D) * (kap i ⬝ᵥ n D) else 0 := by
    rw [Matrix.mulVec_sub, dotProduct_sub, Matrix.mulVec_smul, dotProduct_smul, hva, hvm,
      smul_zero, sub_zero]
  have hwv : (mvec - (6 * (a c ⬝ᵥ n D)) • a c)
        ⬝ᵥ normalSum F n nu *ᵥ lowVec lab kap (fun i => kap i ⬝ᵥ n D) c
      = ∑ i, if lab i = c then (kap i ⬝ᵥ n D) * (kap i ⬝ᵥ n D) else 0 := by
    rw [dotProduct_normalSum_mulVec_comm, hvw]
  have hvv := lowVec_dotProduct_normalSum_mulVec_lowVec F n nu lab kap hortho
    (fun i => kap i ⬝ᵥ n D) (fun i => kap i ⬝ᵥ n D) c
  rw [sub_dotProduct, Matrix.mulVec_sub, dotProduct_sub, dotProduct_sub, hww, hwv, hvw, hvv]
    at hnonneg
  linarith

/-- **THE MIXED RIESZ MOTION HAS A POSITIVE VALUE**, if one label out of the triple has no low
vector, a normal product that is not zero and a strict Cauchy-Schwarz bound. -/
theorem frozenGradient_mixedRieszAtom_pos (hs0 : ∀ c, 0 < s c) (hs : ∀ c, s c < 1)
    (hN : ∀ y : Fin 3 → ℝ, y ≠ 0 → 0 < y ⬝ᵥ normalSum F n nu *ᵥ y)
    (hstat : ∀ (c : Fin 6) (z : Fin 3 → ℝ),
      z ⬝ᵥ atomNormal F n nu c *ᵥ a c = s c * (z ⬝ᵥ normalSum F n nu *ᵥ a c))
    (hweight : ∀ c, a c ⬝ᵥ normalSum F n nu *ᵥ a c = 1 / 6)
    (hortho : ∀ i j, lab i = lab j →
      kap i ⬝ᵥ normalSum F n nu *ᵥ kap j = if i = j then 1 else 0)
    (hperp : ∀ i, ∀ C ∈ F, lab i ∈ C → kap i ⬝ᵥ n C = 0)
    {D : Finset (Fin 6)} (hD : D ∈ F)
    (htight : ∑ c, tightCoeff s D c * (a c ⬝ᵥ n D) ^ 2 = 0) {mvec : Fin 3 → ℝ}
    (hm : normalSum F n nu *ᵥ mvec = n D) {witness : Fin 6} (hout : witness ∉ D)
    (hfull : ∀ i, lab i ≠ witness) (hne : a witness ⬝ᵥ n D ≠ 0)
    (hlt : 6 * (a witness ⬝ᵥ n D) ^ 2 < n D ⬝ᵥ mvec) :
    0 < frozenGradient a s n D (mixedRieszAtom a s n lab kap D mvec) (rieszWeight a s n D) := by
  have hstep : frozenGradient a s n D (mixedRieszAtom a s n lab kap D mvec) (rieszWeight a s n D)
      = frozenGradient a s n D (rieszAtom a s n D mvec) (rieszWeight a s n D)
        + ∑ c, 2 * tightCoeff s D c * (a c ⬝ᵥ n D) * ((2 * (a c ⬝ᵥ n D) / (1 - s c))
          * (lowVec lab kap (fun i => kap i ⬝ᵥ n D) c ⬝ᵥ n D)) := by
    simp only [frozenGradient, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [mixedRieszAtom, add_dotProduct, smul_dotProduct, smul_eq_mul]
    ring
  rw [hstep, frozenGradient_rieszAtom a s n hs htight mvec, ← Finset.sum_add_distrib]
  have hterm : ∀ c, (if c ∈ D then 0
        else 4 * s c / (1 - s c) * (a c ⬝ᵥ n D) ^ 2 * (n D ⬝ᵥ mvec - 6 * (a c ⬝ᵥ n D) ^ 2))
        + 2 * tightCoeff s D c * (a c ⬝ᵥ n D) * ((2 * (a c ⬝ᵥ n D) / (1 - s c))
          * (lowVec lab kap (fun i => kap i ⬝ᵥ n D) c ⬝ᵥ n D))
      = if c ∈ D then 0
        else 4 * s c / (1 - s c) * (a c ⬝ᵥ n D) ^ 2 * (n D ⬝ᵥ mvec - 6 * (a c ⬝ᵥ n D) ^ 2
          - ∑ i, if lab i = c then (kap i ⬝ᵥ n D) * (kap i ⬝ᵥ n D) else 0) := by
    intro c
    have hne1 : 1 - s c ≠ 0 := (sub_pos.mpr (hs c)).ne'
    by_cases hc : c ∈ D
    · rw [ite_eq_left hc, ite_eq_left hc,
        lowVec_dotProduct_normal_eq_zero F n lab kap hperp (fun i => kap i ⬝ᵥ n D) hD hc]
      ring
    · rw [ite_eq_right hc, ite_eq_right hc, tightCoeff_of_notMem s hc, lowVec_dotProduct]
      field_simp
      ring
  rw [Finset.sum_congr rfl fun c _ => hterm c]
  refine Finset.sum_pos' (fun c _ => ?_) ⟨witness, Finset.mem_univ witness, ?_⟩
  · split_ifs
    · exact le_rfl
    · have hcoeff : 0 ≤ 4 * s c / (1 - s c) :=
        div_nonneg (by linarith [hs0 c]) (sub_pos.mpr (hs c)).le
      have hbessel := six_mul_sq_add_low_le_dotProduct a s F n nu lab kap hs0 hN hstat hweight
        hortho hperp hm c
      exact mul_nonneg (mul_nonneg hcoeff (sq_nonneg _)) (by linarith)
  · rw [ite_eq_right hout]
    have hcoeff : 0 < 4 * s witness / (1 - s witness) :=
      div_pos (by linarith [hs0 witness]) (sub_pos.mpr (hs witness))
    have hzero : ∑ i, (if lab i = witness then (kap i ⬝ᵥ n D) * (kap i ⬝ᵥ n D) else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => ite_eq_right (hfull i)
    rw [hzero, sub_zero]
    exact mul_pos (mul_pos hcoeff (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hne))))
      (by linarith)

/-! ### The count on the labels with no low vector -/

/-- **ONE TRIPLE HAS A GAP AT A LABEL WITH NO LOW VECTOR.**  Let the labels with no low vector have
`Σ (1 - s_c) > 3` and let no two atoms be parallel.  Some triple `C` of the family, with the
vector `m` of `N m = n_C`, has a label out of `C` with no low vector, `α ≠ 0` and
`6 α² < n_C ⬝ m`.  If no triple has such a label, each triple has
`Σ_{c ∉ C, c with no low vector} 6 α² ≤ n_C ⬝ m`, and the count gives `Σ (1 - s_c) ≤ 3`. -/
theorem exists_triple_gap_off_low
    (hWlow : 3 < ∑ c ∈ Finset.univ.filter (fun c : Fin 6 => ∀ i, lab i ≠ c), (1 - s c))
    (hnu : ∀ C ∈ F, 0 ≤ nu C)
    (hN : ∀ y : Fin 3 → ℝ, y ≠ 0 → 0 < y ⬝ᵥ normalSum F n nu *ᵥ y)
    (hstat : ∀ (c : Fin 6) (z : Fin 3 → ℝ),
      z ⬝ᵥ atomNormal F n nu c *ᵥ a c = s c * (z ⬝ᵥ normalSum F n nu *ᵥ a c))
    (hweight : ∀ c, a c ⬝ᵥ normalSum F n nu *ᵥ a c = 1 / 6)
    (hpar : ∀ c d : Fin 6, c ≠ d → ∀ ratio : ℝ, a d ≠ ratio • a c) :
    ∃ C ∈ F, ∃ mvec : Fin 3 → ℝ, normalSum F n nu *ᵥ mvec = n C
      ∧ ∃ c, c ∉ C ∧ (∀ i, lab i ≠ c) ∧ a c ⬝ᵥ n C ≠ 0
        ∧ 6 * (a c ⬝ᵥ n C) ^ 2 < n C ⬝ᵥ mvec := by
  set full : Finset (Fin 6) := Finset.univ.filter (fun c : Fin 6 => ∀ i, lab i ≠ c) with hfullDef
  by_contra hall
  have hbound : ∀ C ∈ F, ∑ c ∈ full, (if c ∈ C then 0 else 6 * (a c ⬝ᵥ n C) ^ 2)
      ≤ n C ⬝ᵥ (normalSum F n nu)⁻¹ *ᵥ n C := by
    intro C hC
    have hm := normalSum_mulVec_inv_mulVec F n nu hN (n C)
    have hle := six_mul_sq_le_dotProduct a F n nu hN hweight hm
    have heq : ∀ c, c ∈ full → c ∉ C → a c ⬝ᵥ n C ≠ 0
        → (normalSum F n nu)⁻¹ *ᵥ n C = (6 * (a c ⬝ᵥ n C)) • a c := by
      intro c hcfull hc hne
      refine eq_smul_of_dotProduct_le a F n nu hN hweight hm ?_
      by_contra hlt
      exact hall ⟨C, hC, _, hm, c, hc, (Finset.mem_filter.mp hcfull).2, hne, not_le.mp hlt⟩
    by_cases hex : ∃ c, c ∈ full ∧ c ∉ C ∧ a c ⬝ᵥ n C ≠ 0
    · obtain ⟨base, hbasefull, hbase, hbaseNe⟩ := hex
      have hothers : ∀ c ∈ full, c ≠ base
          → (if c ∈ C then 0 else 6 * (a c ⬝ᵥ n C) ^ 2) = 0 := by
        intro c hcfull hcne
        by_cases hc : c ∈ C
        · rw [ite_eq_left hc]
        · rw [ite_eq_right hc]
          by_contra hnz
          have hne : a c ⬝ᵥ n C ≠ 0 := by
            intro hzero
            exact hnz (by rw [hzero]; ring)
          have hsame : (6 * (a c ⬝ᵥ n C)) • a c = (6 * (a base ⬝ᵥ n C)) • a base := by
            rw [← heq c hcfull hc hne, ← heq base hbasefull hbase hbaseNe]
          have hsix : (6 * (a c ⬝ᵥ n C)) ≠ 0 := mul_ne_zero (by norm_num) hne
          refine hpar base c (Ne.symm hcne) ((6 * (a c ⬝ᵥ n C))⁻¹ * (6 * (a base ⬝ᵥ n C))) ?_
          rw [← smul_smul, ← hsame, smul_smul, inv_mul_cancel₀ hsix, one_smul]
      rw [Finset.sum_eq_single_of_mem base hbasefull (fun c hc hcne => hothers c hc hcne),
        ite_eq_right hbase]
      exact hle base
    · have hzero : ∀ c ∈ full, (if c ∈ C then 0 else 6 * (a c ⬝ᵥ n C) ^ 2) = 0 := by
        intro c hcfull
        by_cases hc : c ∈ C
        · rw [ite_eq_left hc]
        · rw [ite_eq_right hc]
          have hval : a c ⬝ᵥ n C = 0 := by
            by_contra hne
            exact hex ⟨c, hcfull, hc, hne⟩
          rw [hval]
          ring
      rw [Finset.sum_eq_zero hzero]
      have hnonneg := dotProduct_normalSum_mulVec_self_nonneg' F n nu hN
        ((normalSum F n nu)⁻¹ *ᵥ n C)
      rw [hm, dotProduct_comm] at hnonneg
      exact hnonneg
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
  have hsum : ∑ C ∈ F, nu C * ∑ c ∈ full, (if c ∈ C then 0 else 6 * (a c ⬝ᵥ n C) ^ 2) ≤ 3 := by
    rw [← sum_nu_dotProduct_inv_mulVec F n nu hN]
    exact Finset.sum_le_sum fun C hC => mul_le_mul_of_nonneg_left (hbound C hC) (hnu C hC)
  have hcount : ∑ C ∈ F, nu C * ∑ c ∈ full, (if c ∈ C then 0 else 6 * (a c ⬝ᵥ n C) ^ 2)
      = ∑ c ∈ full, (1 - s c) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => hrow c
  rw [hcount] at hsum
  linarith

/-! ### The critical motion -/

/-- The mixed majorant at a combination `X + r Y` of two motions. -/
theorem mixedMajorantPolar_add_smul (x y : Fin 6 → Fin 3 → ℝ) (σ ρ : Fin 6 → ℝ) (r : ℝ) :
    mixedMajorantPolar a s F n nu lab kap (x + r • y) (σ + r • ρ) (x + r • y) (σ + r • ρ)
      = mixedMajorantPolar a s F n nu lab kap x σ x σ
        + 2 * r * mixedMajorantPolar a s F n nu lab kap y ρ x σ
        + r ^ 2 * mixedMajorantPolar a s F n nu lab kap y ρ y ρ := by
  have hlow : ∑ i, (kap i ⬝ᵥ normalSum F n nu *ᵥ (x + r • y) (lab i))
        * (kap i ⬝ᵥ normalSum F n nu *ᵥ (x + r • y) (lab i))
      = ∑ i, (kap i ⬝ᵥ normalSum F n nu *ᵥ x (lab i)) * (kap i ⬝ᵥ normalSum F n nu *ᵥ x (lab i))
        + 2 * r * ∑ i, (kap i ⬝ᵥ normalSum F n nu *ᵥ y (lab i))
          * (kap i ⬝ᵥ normalSum F n nu *ᵥ x (lab i))
        + r ^ 2 * ∑ i, (kap i ⬝ᵥ normalSum F n nu *ᵥ y (lab i))
          * (kap i ⬝ᵥ normalSum F n nu *ᵥ y (lab i)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add,
      dotProduct_smul, smul_eq_mul]
    ring
  simp only [mixedMajorantPolar]
  rw [majorantPolar_add_smul, hlow]
  ring

/-- The frozen gradient at the atom scalings plus the low combinations. -/
theorem frozenGradient_scaling_add_lowVec (C : Finset (Fin 6)) (t : Fin 6 → ℝ) (q : Fin m → ℝ) :
    frozenGradient a s n C (fun c => t c • a c + lowVec lab kap q c) t
      = ∑ c, (2 * tightCoeff s C c - 1) * (a c ⬝ᵥ n C) ^ 2 * t c
        + ∑ i, 2 * tightCoeff s C (lab i) * (a (lab i) ⬝ᵥ n C) * (kap i ⬝ᵥ n C) * q i := by
  rw [sum_low_eq_sum_label lab fun i c =>
      2 * tightCoeff s C c * (a c ⬝ᵥ n C) * (kap i ⬝ᵥ n C) * q i,
    frozenGradient, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hlow : 2 * tightCoeff s C c * (a c ⬝ᵥ n C)
        * (∑ i, if lab i = c then q i * (kap i ⬝ᵥ n C) else 0)
      = ∑ i, if lab i = c then 2 * tightCoeff s C c * (a c ⬝ᵥ n C) * (kap i ⬝ᵥ n C) * q i
          else 0 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
  rw [add_dotProduct, smul_dotProduct, smul_eq_mul, lowVec_dotProduct, ← hlow]
  ring

/-- **THE MIXED MAJORANT ON THE NEGATIVE MOTIONS.**  At the motion of the atom scalings `t` and of
the low combinations `q` the mixed majorant is `-(1/3) Σ_c t_c² - Σ_i s_{c(i)} q_i²`. -/
theorem mixedMajorantPolar_scaling_add_lowVec (hs0 : ∀ c, 0 < s c)
    (hstat : ∀ (c : Fin 6) (z : Fin 3 → ℝ),
      z ⬝ᵥ atomNormal F n nu c *ᵥ a c = s c * (z ⬝ᵥ normalSum F n nu *ᵥ a c))
    (hweight : ∀ c, a c ⬝ᵥ normalSum F n nu *ᵥ a c = 1 / 6)
    (hortho : ∀ i j, lab i = lab j →
      kap i ⬝ᵥ normalSum F n nu *ᵥ kap j = if i = j then 1 else 0)
    (hperp : ∀ i, ∀ C ∈ F, lab i ∈ C → kap i ⬝ᵥ n C = 0) (t : Fin 6 → ℝ) (q : Fin m → ℝ) :
    mixedMajorantPolar a s F n nu lab kap (fun c => t c • a c + lowVec lab kap q c) t
        (fun c => t c • a c + lowVec lab kap q c) t
      = -(1 / 3) * ∑ c, t c ^ 2 - ∑ i, s (lab i) * q i ^ 2 := by
  have hmaj : majorantPolar a s F n nu (fun c => t c • a c + lowVec lab kap q c) t
        (fun c => t c • a c + lowVec lab kap q c) t
      = ∑ c, ((1 - s c) * (∑ i, if lab i = c then q i * q i else 0) - t c ^ 2 / 3) := by
    rw [majorantPolar]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hva := lowVec_dotProduct_normalSum_mulVec_atom a s F n nu lab kap hs0 hstat hperp q c
    have hav : a c ⬝ᵥ normalSum F n nu *ᵥ lowVec lab kap q c = 0 := by
      rw [dotProduct_normalSum_mulVec_comm, hva]
    have hvv := lowVec_dotProduct_normalSum_mulVec_lowVec F n nu lab kap hortho q q c
    simp only [add_dotProduct, smul_dotProduct, Matrix.mulVec_add, Matrix.mulVec_smul,
      dotProduct_add, dotProduct_smul, smul_eq_mul, hweight c, hva, hav, hvv]
    ring
  have hlow : ∀ i, kap i ⬝ᵥ normalSum F n nu *ᵥ (t (lab i) • a (lab i)
        + lowVec lab kap q (lab i)) = q i := by
    intro i
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul,
      kap_dotProduct_normalSum_mulVec_atom a s F n nu lab kap hs0 hstat hperp i,
      kap_dotProduct_normalSum_mulVec_lowVec F n nu lab kap hortho q i, smul_zero, zero_add]
  have hsplit : ∑ c, (1 - s c) * (∑ i, if lab i = c then q i * q i else 0)
      = ∑ i, (1 - s (lab i)) * (q i * q i) := by
    rw [sum_low_eq_sum_label lab fun i c => (1 - s c) * (q i * q i)]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
  have hthird : ∑ c, t c ^ 2 / 3 = (1 / 3) * ∑ c, t c ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring
  have hsq : ∑ i, (1 - s (lab i)) * (q i * q i) - ∑ i, q i * q i
      = -∑ i, s (lab i) * q i ^ 2 := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [mixedMajorantPolar, hlow]
  rw [hmaj, Finset.sum_sub_distrib, hsplit, hthird]
  linarith [hsq]

/-- **A CRITICAL MOTION WITH A NEGATIVE MIXED MAJORANT.**  Let the family have `6 + m` triples or
less, with `m` low vectors.  Let a motion `(x*, σ*)` have the polar form `g_D` and a positive value
`g_D(x*, σ*)`, for a triple `D` of the family.  The `7 + m` motions (the six atom scalings, the
`m` low vectors and `(x*, σ*)`) have a combination, not zero, with `g_C = 0` at each triple.  Its
mixed majorant is `-(1/3) Σ t² - Σ_i s q_i² - r² g_D(x*, σ*) < 0`. -/
theorem exists_critical_mixedMajorantPolar_neg_of_riesz (hcard : F.card ≤ 6 + m)
    (hs0 : ∀ c, 0 < s c)
    (hstat : ∀ (c : Fin 6) (z : Fin 3 → ℝ),
      z ⬝ᵥ atomNormal F n nu c *ᵥ a c = s c * (z ⬝ᵥ normalSum F n nu *ᵥ a c))
    (hweight : ∀ c, a c ⬝ᵥ normalSum F n nu *ᵥ a c = 1 / 6)
    (hortho : ∀ i j, lab i = lab j →
      kap i ⬝ᵥ normalSum F n nu *ᵥ kap j = if i = j then 1 else 0)
    (hperp : ∀ i, ∀ C ∈ F, lab i ∈ C → kap i ⬝ᵥ n C = 0)
    {base : Finset (Fin 6)} (hbase : base ∈ F) (xs : Fin 6 → Fin 3 → ℝ) (σs : Fin 6 → ℝ)
    (hriesz : ∀ (y : Fin 6 → Fin 3 → ℝ) (ρ : Fin 6 → ℝ),
      mixedMajorantPolar a s F n nu lab kap xs σs y ρ = frozenGradient a s n base y ρ)
    (hpos : 0 < frozenGradient a s n base xs σs) :
    ∃ (x : Fin 6 → Fin 3 → ℝ) (σ : Fin 6 → ℝ),
      (∀ C ∈ F, frozenGradient a s n C x σ = 0)
        ∧ mixedMajorantPolar a s F n nu lab kap x σ x σ < 0 := by
  classical
  obtain ⟨t, q, r, hne, hrow⟩ : ∃ (t : Fin 6 → ℝ) (q : Fin m → ℝ) (r : ℝ),
      (t ≠ 0 ∨ q ≠ 0 ∨ r ≠ 0)
      ∧ ∀ C ∈ F, frozenGradient a s n C xs σs * r
        + (∑ c, (2 * tightCoeff s C c - 1) * (a c ⬝ᵥ n C) ^ 2 * t c
          + ∑ i, 2 * tightCoeff s C (lab i) * (a (lab i) ⬝ᵥ n C) * (kap i ⬝ᵥ n C) * q i)
        = 0 := by
    let system : Matrix {C // C ∈ F} (Option (Fin 6 ⊕ Fin m)) ℝ := Matrix.of fun C column =>
      column.elim (frozenGradient a s n C.1 xs σs)
        (Sum.elim (fun c => (2 * tightCoeff s C.1 c - 1) * (a c ⬝ᵥ n C.1) ^ 2)
          (fun i => 2 * tightCoeff s C.1 (lab i) * (a (lab i) ⬝ᵥ n C.1) * (kap i ⬝ᵥ n C.1)))
    have hker : LinearMap.ker system.mulVecLin ≠ ⊥ := by
      refine LinearMap.ker_ne_bot_of_finrank_lt ?_
      rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
        Fintype.card_coe, Fintype.card_option, Fintype.card_sum, Fintype.card_fin,
        Fintype.card_fin]
      omega
    obtain ⟨solution, hmem, hsolution⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    have hzero : system *ᵥ solution = 0 := LinearMap.mem_ker.mp hmem
    refine ⟨fun c => solution (some (Sum.inl c)), fun i => solution (some (Sum.inr i)),
      solution none, ?_, fun C hC => ?_⟩
    · by_contra hboth
      push Not at hboth
      refine hsolution (funext fun column => ?_)
      cases column with
      | none => exact hboth.2.2
      | some col =>
        cases col with
        | inl c => exact congrFun hboth.1 c
        | inr i => exact congrFun hboth.2.1 i
    · have hentry : ∑ column, system ⟨C, hC⟩ column * solution column = 0 :=
        congrFun hzero ⟨C, hC⟩
      rw [Fintype.sum_option, Fintype.sum_sum_type] at hentry
      exact hentry
  refine ⟨(fun c => t c • a c + lowVec lab kap q c) + r • xs, t + r • σs, fun C hC => ?_, ?_⟩
  · rw [frozenGradient_add_smul, frozenGradient_scaling_add_lowVec]
    linarith [hrow C hC]
  · rw [mixedMajorantPolar_add_smul, hriesz, hriesz, frozenGradient_scaling_add_lowVec,
      mixedMajorantPolar_scaling_add_lowVec a s F n nu lab kap hs0 hstat hweight hortho hperp]
    have hflat : ∑ c, (2 * tightCoeff s base c - 1) * (a c ⬝ᵥ n base) ^ 2 * t c
          + ∑ i, 2 * tightCoeff s base (lab i) * (a (lab i) ⬝ᵥ n base) * (kap i ⬝ᵥ n base) * q i
        = -(frozenGradient a s n base xs σs * r) := by
      linarith [hrow base hbase]
    rw [hflat]
    have hsqT : 0 ≤ ∑ c, t c ^ 2 := Finset.sum_nonneg fun c _ => sq_nonneg _
    have hsqQ : 0 ≤ ∑ i, s (lab i) * q i ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hs0 _).le (sq_nonneg _)
    by_cases hr : r = 0
    · have hsome : 0 < ∑ c, t c ^ 2 ∨ 0 < ∑ i, s (lab i) * q i ^ 2 := by
        rcases hne with ht | hq | hr'
        · left
          obtain ⟨c, hc⟩ := Function.ne_iff.mp ht
          exact Finset.sum_pos' (fun c _ => sq_nonneg _)
            ⟨c, Finset.mem_univ c, lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hc))⟩
        · right
          obtain ⟨i, hi⟩ := Function.ne_iff.mp hq
          exact Finset.sum_pos' (fun i _ => mul_nonneg (hs0 _).le (sq_nonneg _))
            ⟨i, Finset.mem_univ i,
              mul_pos (hs0 _) (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hi)))⟩
        · exact absurd hr hr'
      rw [hr]
      rcases hsome with hT | hQ <;> nlinarith
    · have hrPos : 0 < r ^ 2 * frozenGradient a s n base xs σs :=
        mul_pos (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hr))) hpos
      nlinarith

/-- The mixed majorant depends on the multiplier only through the normal sum. -/
theorem mixedMajorantPolar_congr {nu' : Finset (Fin 6) → ℝ}
    (hsame : normalSum F n nu' = normalSum F n nu) (x : Fin 6 → Fin 3 → ℝ) (σ : Fin 6 → ℝ)
    (y : Fin 6 → Fin 3 → ℝ) (ρ : Fin 6 → ℝ) :
    mixedMajorantPolar a s F n nu' lab kap x σ y ρ
      = mixedMajorantPolar a s F n nu lab kap x σ y ρ := by
  simp only [mixedMajorantPolar, majorantPolar, hsame]

/-- **THEOREM S (THE WEIGHT DEGREE LAW, ABSTRACT FORM).**  Let a family of `6 + m` triples or less
have `m` low vectors: vectors `κ_i` at labels `c(i)`, orthonormal in the form `N` at each label,
and orthogonal to the normal of each triple of the family that holds the label.  Hypotheses:
`0 < s_c < 1`, the labels with no low vector have `Σ (1 - s_c) > 3`, the tightness scalar of each
triple, `ν ≥ 0`, `N` positive definite, the stationarity, the weight equations `a_cᵀ N a_c = 1/6`,
and no two parallel atoms.  Then some motion `(x, σ)` has `g_C(x, σ) = 0` at each triple of the
family, a negative mixed majorant, and `FROZ_ν'(x, σ) < 0` for EACH multiplier `ν' ≥ 0` with the
same normal sum and the stationarity. -/
theorem exists_critical_forall_frozenWeightForm_neg_of_low (hcard : F.card ≤ 6 + m)
    (hs0 : ∀ c, 0 < s c) (hs : ∀ c, s c < 1)
    (hWlow : 3 < ∑ c ∈ Finset.univ.filter (fun c : Fin 6 => ∀ i, lab i ≠ c), (1 - s c))
    (htight : ∀ C ∈ F, ∑ c, tightCoeff s C c * (a c ⬝ᵥ n C) ^ 2 = 0)
    (hnu : ∀ C ∈ F, 0 ≤ nu C)
    (hN : ∀ y : Fin 3 → ℝ, y ≠ 0 → 0 < y ⬝ᵥ normalSum F n nu *ᵥ y)
    (hstat : ∀ (c : Fin 6) (z : Fin 3 → ℝ),
      z ⬝ᵥ atomNormal F n nu c *ᵥ a c = s c * (z ⬝ᵥ normalSum F n nu *ᵥ a c))
    (hweight : ∀ c, a c ⬝ᵥ normalSum F n nu *ᵥ a c = 1 / 6)
    (hpar : ∀ c d : Fin 6, c ≠ d → ∀ ratio : ℝ, a d ≠ ratio • a c)
    (hortho : ∀ i j, lab i = lab j →
      kap i ⬝ᵥ normalSum F n nu *ᵥ kap j = if i = j then 1 else 0)
    (hperp : ∀ i, ∀ C ∈ F, lab i ∈ C → kap i ⬝ᵥ n C = 0) :
    ∃ (x : Fin 6 → Fin 3 → ℝ) (σ : Fin 6 → ℝ),
      (∀ C ∈ F, frozenGradient a s n C x σ = 0)
        ∧ mixedMajorantPolar a s F n nu lab kap x σ x σ < 0
        ∧ ∀ nu' : Finset (Fin 6) → ℝ, normalSum F n nu' = normalSum F n nu
          → (∀ C ∈ F, 0 ≤ nu' C)
          → (∀ (c : Fin 6) (z : Fin 3 → ℝ),
              z ⬝ᵥ atomNormal F n nu' c *ᵥ a c = s c * (z ⬝ᵥ normalSum F n nu' *ᵥ a c))
          → frozenWeightForm a s F n nu' x σ < 0 := by
  obtain ⟨base, hbase, mvec, hm, witness, hout, hfull, hne, hlt⟩ :=
    exists_triple_gap_off_low a s F n nu lab hWlow hnu hN hstat hweight hpar
  have hpos := frozenGradient_mixedRieszAtom_pos a s F n nu lab kap hs0 hs hN hstat hweight hortho
    hperp hbase (htight base hbase) hm hout hfull hne hlt
  obtain ⟨x, σ, hflat, hneg⟩ := exists_critical_mixedMajorantPolar_neg_of_riesz a s F n nu lab kap
    hcard hs0 hstat hweight hortho hperp hbase (mixedRieszAtom a s n lab kap base mvec)
    (rieszWeight a s n base)
    (mixedMajorantPolar_mixedRieszAtom a s F n nu lab kap hs0 hs hstat hweight hortho hperp hbase
      hm) hpos
  refine ⟨x, σ, hflat, hneg, fun nu' hsame hnu' hstat' => ?_⟩
  have hweight' : ∀ c, a c ⬝ᵥ normalSum F n nu' *ᵥ a c = 1 / 6 := fun c => by
    rw [hsame]
    exact hweight c
  have hortho' : ∀ i j, lab i = lab j →
      kap i ⬝ᵥ normalSum F n nu' *ᵥ kap j = if i = j then 1 else 0 := fun i j hij => by
    rw [hsame]
    exact hortho i j hij
  have hle := frozenWeightForm_le_mixedMajorantPolar a s F n nu' lab kap hs0 hs hnu' hstat'
    hweight' hortho' hperp x σ
  rw [mixedMajorantPolar_congr a s F n nu lab kap hsame] at hle
  exact lt_of_le_of_lt hle hneg

/-- The normal sum is a symmetric matrix. -/
theorem normalSum_transpose : (normalSum F n nu)ᵀ = normalSum F n nu := by
  rw [normalSum, Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [Matrix.transpose_smul, Matrix.transpose_vecMulVec]

end LowVectors

end CountSix

/-! ## The bridge to a crux -/

open CountSix TransverseAtom

/-- **THE WEIGHT DEGREE LAW AT A CRUX, IN THE FORM OF THE LOW VECTORS.**  Let a crux have the
spanning property (the regular assembly quadric), a tight selection and one multiplier with the
first-order package.  Let `m` vectors `kap i` of `ℝ³` at the labels `lab i` be orthogonal to the
tight vector `Wᵀ y_T` of each argmax triple `T` that holds the label, and orthonormal at each
label in the form `N` of the multiplier.  Let four labels or more have no such vector.  Then the
crux has more than `6 + m` argmax triples.

The critical motion of `Gtz.CountSix.exists_critical_forall_frozenWeightForm_neg_of_low` has a
negative frozen form for EACH multiplier with the package: the form `N` is the same for each
multiplier (`Gtz.SixThreeCrux.eq_of_forall_row_form_eq`).  The bridge of the count-six module
gives a negative average of the straight second coefficients for each multiplier, and the Gordan
descent theorem of the kernel gives the contradiction. -/
theorem SixThreeCrux.false_of_lowVectors_of_hasPositiveSpan (crux : SixThreeCrux)
    (hspan : crux.HasPositiveSpan)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)} {multiplier : Finset (Fin 6) → ℝ}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hnonneg : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      0 ≤ multiplier triple)
    (hmulSum : ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      multiplier triple = 1)
    (hcommute : (chartPointOfDesign crux.design).chart
        * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir
      = chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir * (chartPointOfDesign crux.design).chart)
    {m : ℕ} (lab : Fin m → Fin 6) (kap : Fin m → Fin 3 → ℝ)
    (hcard : (chartArgmaxFamily (chartPointOfDesign crux.design)).card ≤ 6 + m)
    (hfullCard : 4 ≤ (Finset.univ.filter (fun c : Fin 6 => ∀ i, lab i ≠ c)).card)
    (hortho : ∀ i j, lab i = lab j →
      kap i ⬝ᵥ normalSum (chartArgmaxFamily (chartPointOfDesign crux.design))
          (fun T => (scaledAtomRows crux.design)ᵀ *ᵥ tightDir T) multiplier *ᵥ kap j
        = if i = j then 1 else 0)
    (hperp : ∀ i, ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      lab i ∈ triple → kap i ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple) = 0) :
    False := by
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
  let n : Finset (Fin 6) → Fin 3 → ℝ := fun T => frameᵀ *ᵥ tightDir T
  have hn : ∀ T, n T = frameᵀ *ᵥ tightDir T := fun _ => rfl
  have horthoN : ∀ i j, lab i = lab j →
      kap i ⬝ᵥ normalSum family n multiplier *ᵥ kap j = if i = j then 1 else 0 := hortho
  have hperpN : ∀ i, ∀ C ∈ family, lab i ∈ C → kap i ⬝ᵥ n C = 0 := hperp
  have hvalue : chartObjective point < 0 := crux.hasNegativeChartValue
  have hweightLe : ∀ c, point.weight c ≤ 1 := fun c => by
    rw [← point.weight_sum_one]
    exact Finset.single_le_sum (fun label _ => point.weight_nonneg label) (Finset.mem_univ c)
  have hlevelLt : ∀ c, chartLevel point c < 1 := fun c => by
    have hle := hweightLe c
    rw [chartLevel]
    linarith
  have hlevelSum : ∑ c, chartLevel point c < 1 := by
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
      (fun normal hperp' => hspan tightDir multiplier htight hassembly hnonneg hmulSum hcommute
        normal fun T hT hpos => by
          rw [← hn T]
          exact hperp' T hT hpos) hy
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
  -- the weight condition: four labels or more with no low vector, and the level sum is below one
  have hWlow : 3 < ∑ c ∈ Finset.univ.filter (fun c : Fin 6 => ∀ i, lab i ≠ c),
      (1 - chartLevel point c) := by
    have hpart : ∑ c ∈ Finset.univ.filter (fun c : Fin 6 => ∀ i, lab i ≠ c), chartLevel point c
        ≤ ∑ c, chartLevel point c :=
      Finset.sum_le_univ_sum_of_nonneg fun c => (hfloor c).le
    have hcast : (4 : ℝ)
        ≤ ((Finset.univ.filter (fun c : Fin 6 => ∀ i, lab i ≠ c)).card : ℝ) := by
      exact_mod_cast hfullCard
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    linarith
  -- the critical motion of the abstract theorem
  obtain ⟨x, σ, hcritical, -, hall⟩ := exists_critical_forall_frozenWeightForm_neg_of_low
    (chartAtom point frame) (chartLevel point) family n multiplier lab kap hcard hfloor hlevelLt
    hWlow htightScalar hnonneg hposDef hstat hweight hpar horthoN hperpN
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
  -- the Gordan descent theorem: a negative average for EACH multiplier with the package
  refine crux.false_of_forall_packageMultiplier_neg_average_of_slope_nonpos
    (frameMotionSkew_transpose point.isSymmetric motion) hsigma htight htestSupport
    (fun T hT => (hflat T hT).le) fun μ hassemblyμ hnonnegμ _ hcommuteμ _ => ?_
  have hcommuteBlockμ : point.chart * chartAssemblyMatrix family μ tightDir
      = chartAssemblyMatrix family μ tightDir * point.chart := hcommuteμ
  have hstatμ : ∀ (c : Fin 6) (z : Fin 3 → ℝ),
      z ⬝ᵥ CountSix.atomNormal family n μ c *ᵥ chartAtom point frame c
        = chartLevel point c * (z ⬝ᵥ CountSix.normalSum family n μ *ᵥ chartAtom point frame c) :=
    fun c z => dotProduct_atomNormal_mulVec_chartAtom point hchart hparseval htight
      hcommuteBlockμ hn c z
  have hweightμ : ∀ c,
      chartAtom point frame c ⬝ᵥ normalSum family n μ *ᵥ chartAtom point frame c = 1 / 6 :=
    fun c => chartAtom_dotProduct_normalSum_mulVec_self point hchart hfloor htight hassemblyμ
      hcommuteBlockμ hn c
  -- the form `N` is the same for each multiplier
  have hsame : normalSum family n μ = normalSum family n multiplier := by
    refine crux.eq_of_forall_row_form_eq (normalSum_transpose family n μ)
      (normalSum_transpose family n multiplier) fun c => ?_
    have hrow := hweightμ c
    rw [← hweight c] at hrow
    have hq0 : (Real.sqrt (chartLevel point c))⁻¹ ≠ 0 :=
      inv_ne_zero (Real.sqrt_pos.mpr (hfloor c)).ne'
    simp only [chartAtom, smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
      at hrow
    exact mul_left_cancel₀ hq0 (mul_left_cancel₀ hq0 hrow)
  have hfrozenNeg := hall μ hsame hnonnegμ hstatμ
  -- the average is at most the frozen form of the multiplier `μ`
  have hblock : ∀ T ∈ family, μ T
        * straightSecondCoefficient point (frameMotionSkew point.chart motion) σ (tightDir T)
          (testVec T)
      ≤ μ T * ∑ c, (tightCoeff (chartLevel point) T c
            * (x c ⬝ᵥ n T
              - σ c / (2 * chartLevel point c) * (chartAtom point frame c ⬝ᵥ n T)) ^ 2
          - 2 * σ c * (chartAtom point frame c ⬝ᵥ n T) * (x c ⬝ᵥ n T))
        + 2 * (μ T * ((point.chart *ᵥ motionImage point.chart motion (tightDir T))
          ⬝ᵥ motionCoImage point.chart motion (tightDir T))) := by
    intro T hT
    have hone := mul_le_mul_of_nonneg_left
      (straightSecondCoefficient_motionRows_le point hchart hparseval hfloor (htight T hT) (hn T)
        x σ (htestSupport T hT) (by rw [htestChart T hT, Matrix.mulVec_sub]))
      (hnonnegμ T hT)
    rw [← hmotion] at hone
    linarith
  have hcorrection := sum_multiplier_chart_motionImage_dotProduct_motionCoImage_eq_zero point
    family μ tightDir hcommuteBlockμ motion
  have hfrozen := sum_nu_blockBound_eq_frozenWeightForm (chartAtom point frame) (chartLevel point)
    family n μ hstatμ x σ
  refine lt_of_le_of_lt (Finset.sum_le_sum hblock) ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hcorrection, hfrozen]
  linarith

/-! ## The count seven -/

/-- **THE LABEL SPAN LAW AT THE COUNT SEVEN.**  Let a crux with the spanning property have seven
argmax triples or less.  For each label the tight vectors `Wᵀ y_T` of the argmax triples that hold
the label span `ℝ³`: a vector that is orthogonal to each of them is zero.  A vector that is not
zero is one low vector of the label, after the scaling to the norm one in the form `N`. -/
theorem SixThreeCrux.normal_eq_zero_of_forall_mem_perp_of_card_le_seven (crux : SixThreeCrux)
    (hspan : crux.HasPositiveSpan)
    (hcard : (chartArgmaxFamily (chartPointOfDesign crux.design)).card ≤ 7)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (label : Fin 6) (normal : Fin 3 → ℝ)
    (hperp : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design), label ∈ triple →
      normal ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple) = 0) : normal = 0 := by
  by_contra hne
  obtain ⟨multiplier, hassembly, hnonneg, hmulSum, hcommute⟩ :=
    crux.exists_multiplier_package htight
  have hpos : 0 < normal ⬝ᵥ normalSum (chartArgmaxFamily (chartPointOfDesign crux.design))
      (fun T => (scaledAtomRows crux.design)ᵀ *ᵥ tightDir T) multiplier *ᵥ normal :=
    dotProduct_normalSum_mulVec_pos (chartArgmaxFamily (chartPointOfDesign crux.design))
      (fun T => (scaledAtomRows crux.design)ᵀ *ᵥ tightDir T) multiplier hnonneg
      (fun v hv => hspan tightDir multiplier htight hassembly hnonneg hmulSum hcommute v hv) hne
  obtain ⟨root, hroot0, hroot2⟩ : ∃ root : ℝ, root ≠ 0
      ∧ root * root = normal ⬝ᵥ normalSum (chartArgmaxFamily (chartPointOfDesign crux.design))
        (fun T => (scaledAtomRows crux.design)ᵀ *ᵥ tightDir T) multiplier *ᵥ normal :=
    ⟨Real.sqrt _, (Real.sqrt_pos.mpr hpos).ne', Real.mul_self_sqrt hpos.le⟩
  refine crux.false_of_lowVectors_of_hasPositiveSpan hspan htight hassembly hnonneg hmulSum
    hcommute (m := 1) (fun _ => label) (fun _ => root⁻¹ • normal) (by omega) ?_ ?_ ?_
  · refine le_trans ?_ (Finset.card_le_card (s := Finset.univ.erase label) ?_)
    · rw [Finset.card_erase_of_mem (Finset.mem_univ label), Finset.card_univ, Fintype.card_fin]
      omega
    · intro c hc
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ c, fun _ => (Finset.ne_of_mem_erase hc).symm⟩
  · intro i j _
    rw [ite_eq_left (Subsingleton.elim i j), Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, smul_eq_mul, ← hroot2]
    field_simp
  · intro i triple hT hmem
    rw [smul_dotProduct, hperp triple hT hmem, smul_zero]

/-- **EACH LABEL OF A COUNT-SEVEN CRUX IS IN THREE ARGMAX TRIPLES OR MORE.**  Let a crux with the
spanning property have seven argmax triples or less.  Two tight vectors or less have a common
orthogonal vector that is not zero, against the label span law. -/
theorem SixThreeCrux.three_le_card_filter_mem_of_card_le_seven (crux : SixThreeCrux)
    (hspan : crux.HasPositiveSpan)
    (hcard : (chartArgmaxFamily (chartPointOfDesign crux.design)).card ≤ 7) (label : Fin 6) :
    3 ≤ ((chartArgmaxFamily (chartPointOfDesign crux.design)).filter
      fun triple => label ∈ triple).card := by
  obtain ⟨tightDir, -, htight, -⟩ := crux.exists_tightSelection_assembly_annihilator
  by_contra hlt
  let system : Matrix {T // T ∈ (chartArgmaxFamily (chartPointOfDesign crux.design)).filter
      fun triple => label ∈ triple} (Fin 3) ℝ :=
    Matrix.of fun T column => ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir T.1) column
  have hker : LinearMap.ker system.mulVecLin ≠ ⊥ := by
    refine LinearMap.ker_ne_bot_of_finrank_lt ?_
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe, Fintype.card_fin]
    omega
  obtain ⟨normal, hmem, hnormal⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hzero : system *ᵥ normal = 0 := LinearMap.mem_ker.mp hmem
  refine hnormal (crux.normal_eq_zero_of_forall_mem_perp_of_card_le_seven hspan hcard htight label
    normal fun triple hT hmemT => ?_)
  have hentry : (system *ᵥ normal) ⟨triple, Finset.mem_filter.mpr ⟨hT, hmemT⟩⟩ = 0 := by
    rw [hzero]
    rfl
  rw [dotProduct_comm]
  exact hentry

/-- **EACH LABEL OF A COUNT-SEVEN CRUX IS IN FOUR ARGMAX TRIPLES OR LESS.**  The level flip of a
crux is a crux with the complement family.  The hypothesis is the spanning property of the level
flip. -/
theorem SixThreeCrux.card_filter_mem_le_four_of_card_eq_seven (crux : SixThreeCrux)
    (hspan : (levelFlipCrux crux).HasPositiveSpan)
    (hseven : (chartArgmaxFamily (chartPointOfDesign crux.design)).card = 7) (label : Fin 6) :
    ((chartArgmaxFamily (chartPointOfDesign crux.design)).filter
      fun triple => label ∈ triple).card ≤ 4 := by
  have hflip := (levelFlipCrux crux).three_le_card_filter_mem_of_card_le_seven hspan
    (by rw [card_chartArgmaxFamily_levelFlipCrux, hseven]) label
  rw [crux.card_filter_mem_chartArgmaxFamily_levelFlipCrux label, hseven] at hflip
  omega

/-! ## The count eight -/

/-- **EACH LABEL OF A COUNT-EIGHT CRUX IS IN TWO ARGMAX TRIPLES OR MORE.**  Let a crux with the
spanning property have eight argmax triples or less.  If a label is in one argmax triple or in
none, the vectors that are orthogonal to the tight vector of that triple make a plane.  Two
vectors of the plane, orthonormal in the form `N`, are two low vectors of the label, and
`8 ≤ 6 + 2`. -/
theorem SixThreeCrux.two_le_card_filter_mem_of_card_le_eight (crux : SixThreeCrux)
    (hspan : crux.HasPositiveSpan)
    (hcard : (chartArgmaxFamily (chartPointOfDesign crux.design)).card ≤ 8) (label : Fin 6) :
    2 ≤ ((chartArgmaxFamily (chartPointOfDesign crux.design)).filter
      fun triple => label ∈ triple).card := by
  obtain ⟨tightDir, multiplier, htight, hassembly, -, hnonneg, hmulSum, -, hcommute⟩ :=
    crux.exists_tightSelection_assembly_annihilator
  by_contra hlt
  obtain ⟨form, hform⟩ : ∃ form : Matrix (Fin 3) (Fin 3) ℝ,
      form = normalSum (chartArgmaxFamily (chartPointOfDesign crux.design))
        (fun T => (scaledAtomRows crux.design)ᵀ *ᵥ tightDir T) multiplier := ⟨_, rfl⟩
  have hposDef : ∀ y : Fin 3 → ℝ, y ≠ 0 → 0 < y ⬝ᵥ form *ᵥ y := fun y hy => by
    rw [hform]
    exact dotProduct_normalSum_mulVec_pos (chartArgmaxFamily (chartPointOfDesign crux.design))
      (fun T => (scaledAtomRows crux.design)ᵀ *ᵥ tightDir T) multiplier hnonneg
      (fun v hv => hspan tightDir multiplier htight hassembly hnonneg hmulSum hcommute v hv) hy
  have hformComm : ∀ y z : Fin 3 → ℝ, y ⬝ᵥ form *ᵥ z = z ⬝ᵥ form *ᵥ y := fun y z => by
    rw [hform]
    exact dotProduct_normalSum_mulVec_comm _ _ _ y z
  -- the first vector: orthogonal to the tight vectors of the triples that hold the label
  let systemOne : Matrix {T // T ∈ (chartArgmaxFamily (chartPointOfDesign crux.design)).filter
      fun triple => label ∈ triple} (Fin 3) ℝ :=
    Matrix.of fun T column => ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir T.1) column
  have hkerOne : LinearMap.ker systemOne.mulVecLin ≠ ⊥ := by
    refine LinearMap.ker_ne_bot_of_finrank_lt ?_
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe, Fintype.card_fin]
    omega
  obtain ⟨first, hmemOne, hfirst⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hkerOne
  have hzeroOne : systemOne *ᵥ first = 0 := LinearMap.mem_ker.mp hmemOne
  -- the second vector: also orthogonal to the first vector in the form `N`
  let systemTwo : Matrix (Option {T // T ∈ (chartArgmaxFamily
      (chartPointOfDesign crux.design)).filter fun triple => label ∈ triple}) (Fin 3) ℝ :=
    Matrix.of fun row column =>
      row.elim ((form *ᵥ first) column)
        fun T => ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir T.1) column
  have hkerTwo : LinearMap.ker systemTwo.mulVecLin ≠ ⊥ := by
    refine LinearMap.ker_ne_bot_of_finrank_lt ?_
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      Fintype.card_option, Fintype.card_coe, Fintype.card_fin]
    omega
  obtain ⟨second, hmemTwo, hsecond⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hkerTwo
  have hzeroTwo : systemTwo *ᵥ second = 0 := LinearMap.mem_ker.mp hmemTwo
  have hperpOne : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design), label ∈ triple →
      first ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple) = 0 :=
    fun triple hT hmemT => by
      have hentry : (systemOne *ᵥ first) ⟨triple, Finset.mem_filter.mpr ⟨hT, hmemT⟩⟩ = 0 := by
        rw [hzeroOne]
        rfl
      rw [dotProduct_comm]
      exact hentry
  have hperpTwo : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design), label ∈ triple →
      second ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple) = 0 :=
    fun triple hT hmemT => by
      have hentry : (systemTwo *ᵥ second)
          (some ⟨triple, Finset.mem_filter.mpr ⟨hT, hmemT⟩⟩) = 0 := by
        rw [hzeroTwo]
        rfl
      rw [dotProduct_comm]
      exact hentry
  have hcross : second ⬝ᵥ form *ᵥ first = 0 := by
    have hentry : (systemTwo *ᵥ second) none = 0 := by
      rw [hzeroTwo]
      rfl
    rw [dotProduct_comm]
    exact hentry
  have hcross' : first ⬝ᵥ form *ᵥ second = 0 := by rw [hformComm, hcross]
  have hposOne := hposDef first hfirst
  have hposTwo := hposDef second hsecond
  obtain ⟨rootOne, hrootOne0, hrootOne2⟩ : ∃ root : ℝ, root ≠ 0
      ∧ root * root = first ⬝ᵥ form *ᵥ first :=
    ⟨Real.sqrt _, (Real.sqrt_pos.mpr hposOne).ne', Real.mul_self_sqrt hposOne.le⟩
  obtain ⟨rootTwo, hrootTwo0, hrootTwo2⟩ : ∃ root : ℝ, root ≠ 0
      ∧ root * root = second ⬝ᵥ form *ᵥ second :=
    ⟨Real.sqrt _, (Real.sqrt_pos.mpr hposTwo).ne', Real.mul_self_sqrt hposTwo.le⟩
  have hOneOne : (rootOne⁻¹ • first) ⬝ᵥ form *ᵥ (rootOne⁻¹ • first) = 1 := by
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      ← hrootOne2]
    field_simp
  have hTwoTwo : (rootTwo⁻¹ • second) ⬝ᵥ form *ᵥ (rootTwo⁻¹ • second) = 1 := by
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      ← hrootTwo2]
    field_simp
  have hOneTwo : (rootOne⁻¹ • first) ⬝ᵥ form *ᵥ (rootTwo⁻¹ • second) = 0 := by
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, hcross',
      mul_zero, mul_zero]
  have hTwoOne : (rootTwo⁻¹ • second) ⬝ᵥ form *ᵥ (rootOne⁻¹ • first) = 0 := by
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, hcross,
      mul_zero, mul_zero]
  refine crux.false_of_lowVectors_of_hasPositiveSpan hspan htight hassembly hnonneg hmulSum
    hcommute (m := 2) (fun _ => label) ![rootOne⁻¹ • first, rootTwo⁻¹ • second] (by omega)
    ?_ ?_ ?_
  · refine le_trans ?_ (Finset.card_le_card (s := Finset.univ.erase label) ?_)
    · rw [Finset.card_erase_of_mem (Finset.mem_univ label), Finset.card_univ, Fintype.card_fin]
      omega
    · intro c hc
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ c, fun _ => (Finset.ne_of_mem_erase hc).symm⟩
  · intro i j _
    rw [← hform]
    fin_cases i <;> fin_cases j <;> simp [hOneOne, hTwoTwo, hOneTwo, hTwoOne]
  · intro i triple hT hmem
    fin_cases i
    · simp [smul_dotProduct, hperpOne triple hT hmem]
    · simp [smul_dotProduct, hperpTwo triple hT hmem]

/-- **EACH LABEL OF A COUNT-EIGHT CRUX IS IN SIX ARGMAX TRIPLES OR LESS.**  The level flip of a
crux is a crux with the complement family.  The hypothesis is the spanning property of the level
flip. -/
theorem SixThreeCrux.card_filter_mem_le_six_of_card_eq_eight (crux : SixThreeCrux)
    (hspan : (levelFlipCrux crux).HasPositiveSpan)
    (height : (chartArgmaxFamily (chartPointOfDesign crux.design)).card = 8) (label : Fin 6) :
    ((chartArgmaxFamily (chartPointOfDesign crux.design)).filter
      fun triple => label ∈ triple).card ≤ 6 := by
  have hflip := (levelFlipCrux crux).two_le_card_filter_mem_of_card_le_eight hspan
    (by rw [card_chartArgmaxFamily_levelFlipCrux, height]) label
  rw [crux.card_filter_mem_chartArgmaxFamily_levelFlipCrux label, height] at hflip
  omega

/-- **TWO LABELS WITH A LOW VECTOR AT THE COUNT EIGHT.**  Let a crux with the spanning property have
eight argmax triples or less.  Two different labels do not have, each one, a vector that is not
zero and that is orthogonal to the tight vector of each argmax triple that holds the label.  The
two vectors, with the norm one in the form `N`, are two low vectors at two labels, and
`8 ≤ 6 + 2`. -/
theorem SixThreeCrux.false_of_two_labels_perp_of_card_le_eight (crux : SixThreeCrux)
    (hspan : crux.HasPositiveSpan)
    (hcard : (chartArgmaxFamily (chartPointOfDesign crux.design)).card ≤ 8)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    {labelOne labelTwo : Fin 6} (hlabel : labelOne ≠ labelTwo) {normalOne normalTwo : Fin 3 → ℝ}
    (hOne : normalOne ≠ 0) (hTwo : normalTwo ≠ 0)
    (hperpOne : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design), labelOne ∈ triple →
      normalOne ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple) = 0)
    (hperpTwo : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design), labelTwo ∈ triple →
      normalTwo ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple) = 0) : False := by
  obtain ⟨multiplier, hassembly, hnonneg, hmulSum, hcommute⟩ :=
    crux.exists_multiplier_package htight
  obtain ⟨form, hform⟩ : ∃ form : Matrix (Fin 3) (Fin 3) ℝ,
      form = normalSum (chartArgmaxFamily (chartPointOfDesign crux.design))
        (fun T => (scaledAtomRows crux.design)ᵀ *ᵥ tightDir T) multiplier := ⟨_, rfl⟩
  have hposDef : ∀ y : Fin 3 → ℝ, y ≠ 0 → 0 < y ⬝ᵥ form *ᵥ y := fun y hy => by
    rw [hform]
    exact dotProduct_normalSum_mulVec_pos (chartArgmaxFamily (chartPointOfDesign crux.design))
      (fun T => (scaledAtomRows crux.design)ᵀ *ᵥ tightDir T) multiplier hnonneg
      (fun v hv => hspan tightDir multiplier htight hassembly hnonneg hmulSum hcommute v hv) hy
  have hposOne := hposDef normalOne hOne
  have hposTwo := hposDef normalTwo hTwo
  obtain ⟨rootOne, hrootOne0, hrootOne2⟩ : ∃ root : ℝ, root ≠ 0
      ∧ root * root = normalOne ⬝ᵥ form *ᵥ normalOne :=
    ⟨Real.sqrt _, (Real.sqrt_pos.mpr hposOne).ne', Real.mul_self_sqrt hposOne.le⟩
  obtain ⟨rootTwo, hrootTwo0, hrootTwo2⟩ : ∃ root : ℝ, root ≠ 0
      ∧ root * root = normalTwo ⬝ᵥ form *ᵥ normalTwo :=
    ⟨Real.sqrt _, (Real.sqrt_pos.mpr hposTwo).ne', Real.mul_self_sqrt hposTwo.le⟩
  have hOneOne : (rootOne⁻¹ • normalOne) ⬝ᵥ form *ᵥ (rootOne⁻¹ • normalOne) = 1 := by
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      ← hrootOne2]
    field_simp
  have hTwoTwo : (rootTwo⁻¹ • normalTwo) ⬝ᵥ form *ᵥ (rootTwo⁻¹ • normalTwo) = 1 := by
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      ← hrootTwo2]
    field_simp
  refine crux.false_of_lowVectors_of_hasPositiveSpan hspan htight hassembly hnonneg hmulSum
    hcommute (m := 2) ![labelOne, labelTwo] ![rootOne⁻¹ • normalOne, rootTwo⁻¹ • normalTwo]
    (by omega) ?_ ?_ ?_
  · refine le_trans ?_
      (Finset.card_le_card (s := (Finset.univ.erase labelOne).erase labelTwo) ?_)
    · rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hlabel.symm, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ labelOne), Finset.card_univ, Fintype.card_fin]
    · intro c hc
      have hcTwo : c ≠ labelTwo := Finset.ne_of_mem_erase hc
      have hcOne : c ≠ labelOne := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ c, fun i => ?_⟩
      fin_cases i
      · exact hcOne.symm
      · exact hcTwo.symm
  · intro i j hij
    rw [← hform]
    fin_cases i <;> fin_cases j
    · simp [hOneOne]
    · exact absurd (show labelOne = labelTwo from hij) hlabel
    · exact absurd (show labelTwo = labelOne from hij) hlabel.symm
    · simp [hTwoTwo]
  · intro i triple hT hmem
    fin_cases i
    · have hzero := hperpOne triple hT hmem
      simp [smul_dotProduct, hzero]
    · have hzero := hperpTwo triple hT hmem
      simp [smul_dotProduct, hzero]

/-- **ONE LABEL AT MOST OF A COUNT-EIGHT CRUX IS IN TWO ARGMAX TRIPLES OR LESS.**  Let a crux with
the spanning property have eight argmax triples or less.  Of two different labels, one is in three
argmax triples or more. -/
theorem SixThreeCrux.three_le_card_filter_mem_or_of_card_le_eight (crux : SixThreeCrux)
    (hspan : crux.HasPositiveSpan)
    (hcard : (chartArgmaxFamily (chartPointOfDesign crux.design)).card ≤ 8)
    {labelOne labelTwo : Fin 6} (hlabel : labelOne ≠ labelTwo) :
    3 ≤ ((chartArgmaxFamily (chartPointOfDesign crux.design)).filter
        fun triple => labelOne ∈ triple).card
      ∨ 3 ≤ ((chartArgmaxFamily (chartPointOfDesign crux.design)).filter
        fun triple => labelTwo ∈ triple).card := by
  obtain ⟨tightDir, -, htight, -⟩ := crux.exists_tightSelection_assembly_annihilator
  by_contra hboth
  have hexists : ∀ label : Fin 6,
      ((chartArgmaxFamily (chartPointOfDesign crux.design)).filter
        fun triple => label ∈ triple).card < 3 →
      ∃ normal : Fin 3 → ℝ, normal ≠ 0
        ∧ ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design), label ∈ triple →
          normal ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple) = 0 := by
    intro label hlt
    let system : Matrix {T // T ∈ (chartArgmaxFamily (chartPointOfDesign crux.design)).filter
        fun triple => label ∈ triple} (Fin 3) ℝ :=
      Matrix.of fun T column => ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir T.1) column
    have hker : LinearMap.ker system.mulVecLin ≠ ⊥ := by
      refine LinearMap.ker_ne_bot_of_finrank_lt ?_
      rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
        Fintype.card_coe, Fintype.card_fin]
      exact hlt
    obtain ⟨normal, hmem, hnormal⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    have hzero : system *ᵥ normal = 0 := LinearMap.mem_ker.mp hmem
    refine ⟨normal, hnormal, fun triple hT hmemT => ?_⟩
    have hentry : (system *ᵥ normal) ⟨triple, Finset.mem_filter.mpr ⟨hT, hmemT⟩⟩ = 0 := by
      rw [hzero]
      rfl
    rw [dotProduct_comm]
    exact hentry
  obtain ⟨normalOne, hOne, hperpOne⟩ := hexists labelOne (by omega)
  obtain ⟨normalTwo, hTwo, hperpTwo⟩ := hexists labelTwo (by omega)
  exact crux.false_of_two_labels_perp_of_card_le_eight hspan hcard htight hlabel hOne hTwo hperpOne
    hperpTwo

/-! ## The forms with no hypothesis

The spanning property is the theorem `Gtz.SixThreeCrux.hasPositiveSpan`.  It holds at each crux,
and the level flip of a crux is a crux. -/

/-- **THE LABEL SPAN LAW AT THE COUNT SEVEN, WITH NO HYPOTHESIS.**  At a crux with seven argmax
triples, for each label the tight vectors `Wᵀ y_T` of the argmax triples that hold the label span
`ℝ³`. -/
theorem SixThreeCrux.normal_eq_zero_of_forall_mem_perp_of_card_eq_seven (crux : SixThreeCrux)
    (hseven : (chartArgmaxFamily (chartPointOfDesign crux.design)).card = 7)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (label : Fin 6) (normal : Fin 3 → ℝ)
    (hperp : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design), label ∈ triple →
      normal ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple) = 0) : normal = 0 :=
  crux.normal_eq_zero_of_forall_mem_perp_of_card_le_seven crux.hasPositiveSpan hseven.le htight
    label normal hperp

/-- **THE DEGREES OF A COUNT-SEVEN CRUX.**  Each label of a crux with seven argmax triples is in
three or four argmax triples.  The seven triples have 21 incidences, so three labels are in three
triples and three labels are in four triples. -/
theorem SixThreeCrux.card_filter_mem_of_card_eq_seven (crux : SixThreeCrux)
    (hseven : (chartArgmaxFamily (chartPointOfDesign crux.design)).card = 7) (label : Fin 6) :
    3 ≤ ((chartArgmaxFamily (chartPointOfDesign crux.design)).filter
        fun triple => label ∈ triple).card
      ∧ ((chartArgmaxFamily (chartPointOfDesign crux.design)).filter
        fun triple => label ∈ triple).card ≤ 4 :=
  ⟨crux.three_le_card_filter_mem_of_card_le_seven crux.hasPositiveSpan hseven.le label,
    crux.card_filter_mem_le_four_of_card_eq_seven (levelFlipCrux crux).hasPositiveSpan hseven
      label⟩

/-- **THE DEGREES OF A COUNT-EIGHT CRUX.**  Each label of a crux with eight argmax triples is in
two to six argmax triples. -/
theorem SixThreeCrux.card_filter_mem_of_card_eq_eight (crux : SixThreeCrux)
    (height : (chartArgmaxFamily (chartPointOfDesign crux.design)).card = 8) (label : Fin 6) :
    2 ≤ ((chartArgmaxFamily (chartPointOfDesign crux.design)).filter
        fun triple => label ∈ triple).card
      ∧ ((chartArgmaxFamily (chartPointOfDesign crux.design)).filter
        fun triple => label ∈ triple).card ≤ 6 :=
  ⟨crux.two_le_card_filter_mem_of_card_le_eight crux.hasPositiveSpan height.le label,
    crux.card_filter_mem_le_six_of_card_eq_eight (levelFlipCrux crux).hasPositiveSpan height
      label⟩

/-- **ONE LABEL AT MOST OF A COUNT-EIGHT CRUX IS IN TWO ARGMAX TRIPLES, WITH NO HYPOTHESIS.**  Of two
different labels of a crux with eight argmax triples, one is in three argmax triples or more. -/
theorem SixThreeCrux.three_le_card_filter_mem_or_of_card_eq_eight (crux : SixThreeCrux)
    (height : (chartArgmaxFamily (chartPointOfDesign crux.design)).card = 8)
    {labelOne labelTwo : Fin 6} (hlabel : labelOne ≠ labelTwo) :
    3 ≤ ((chartArgmaxFamily (chartPointOfDesign crux.design)).filter
        fun triple => labelOne ∈ triple).card
      ∨ 3 ≤ ((chartArgmaxFamily (chartPointOfDesign crux.design)).filter
        fun triple => labelTwo ∈ triple).card :=
  crux.three_le_card_filter_mem_or_of_card_le_eight crux.hasPositiveSpan height.le hlabel

end Gtz
