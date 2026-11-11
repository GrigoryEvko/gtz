/-
# A weighted certificate of the sign law in the real Plücker coordinates

`Gtz/Reduction/CanonicalStress.lean` proves the weighted Johnson form: the weighted gap
determinant `det (P − diag t)[C]` is a fixed linear image of the twenty squared Plücker
coordinates `shadowDeterminant D T`.  The tree has the signed minor of a frame as an
expression (`Gtz.det_scaledRows_block`, `Gtz.detCrossTable_projection_eq_vecMulVec`) and the
square law (`Gtz.det_projectionBlock_eq_sq_volume`).  It has no name for the vector of the
twenty signed minors on the triples.  This module gives that name, and it states the
certificate that a sum-of-squares search in these twenty real variables can give.

## The objects

* `Gtz.framePluecker M T`: the determinant of the three rows of `M` at the triple `T`, in
  increasing order of the labels.
* `Gtz.plueckerGapForm t p C`: the quadratic form `Σ_T weightedJohnsonCoeff t C T · p_T ²`.
* `Gtz.plueckerNormSq p`: the sum of the twenty squares.
* `Gtz.plueckerProductPart t p`: the sum `Σ_C p_C ² · (plueckerGapForm t p C) ²`.
* `Gtz.WeightedPlueckerCertificate t level`: twenty nonnegative multipliers, a nonnegative
  remainder and a positive rate, with the identity

      `Σ_C multiplier_C · gap_C − rate · normSq ^ (level − 2) · productPart = remainder`

  at the Plücker vector of EACH real `6 × 3` matrix.

## The results

* `Gtz.framePluecker_scaledAtomRows_sq`: the square of the signed coordinate of the scaled
  frame of a design is the shadow determinant.  This is the square law of the tree, read at
  the order embedding of a triple.
* `Gtz.plueckerGapForm_scaledAtomRows`: the gap form at the scaled frame is
  `Gtz.weightedTripleDet`.
* `Gtz.WeightedPlueckerCertificate.not_forall_neg`: a certificate at the weight `t` gives, at
  each frame of rank three, a triple with a gap form that is not negative.
* `Gtz.exists_det_subsetSum_sub_one_nonneg_of_certificate`: a certificate at the weights of a
  design gives a triple `C` with `0 ≤ det (S_C − 1)`.
* `Gtz.weightedSomeDeterminantNonneg_of_certificates`: a certificate at each weight vector
  gives the weighted sign law `Gtz.WeightedSomeDeterminantNonneg` of
  `Gtz/Reduction/WeightedCaseOne.lean`.
* `Gtz.levelTwo_pencil_core` and `Gtz.levelTwo_pencil_no_identity`: at level two, the shape that
  the ties leave for a certificate has no identity on one pencil of frames, at each weight
  vector.  The cause is the sign of the kernel entry of two triples with a common pair.

## Scope

The certificate is real-only by its variables: a Hermitian frame has no real Plücker vector.
The weighted sign law does not give domination.  A triple with two negative gap eigenvalues
has a positive determinant.  The second input is the weighted Case I.

There is no certificate in this module.  The identity is a hypothesis.
-/
import Mathlib
import Gtz.Reduction.CanonicalStress
import Gtz.Quantitative.CompoundGram
import Gtz.Ties.TieFreeNoGo
import Gtz.Reduction.WeightedCaseOne

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

/-! ## 1. The signed Plücker vector of a frame -/

/-- **The signed Plücker coordinate** of a real `6 × 3` matrix at a subset of the labels: the
determinant of the three rows of the subset, in increasing order of the labels.  The value
is zero at a subset that is not a triple. -/
noncomputable def framePluecker (M : Matrix (Fin 6) (Fin 3) ℝ) (T : Finset (Fin 6)) : ℝ :=
  if h : T.card = 3 then (M.submatrix (T.orderEmbOfFin h) id).det else 0

/-- The signed Plücker coordinate at a triple. -/
theorem framePluecker_of_card (M : Matrix (Fin 6) (Fin 3) ℝ) {T : Finset (Fin 6)}
    (hT : T.card = 3) : framePluecker M T = (M.submatrix (T.orderEmbOfFin hT) id).det := by
  unfold framePluecker
  split_ifs
  rfl

/-- **The square of the signed coordinate of the scaled frame is the shadow determinant.**
The block of the projection form at a triple is the product of the row block of the scaled
frame and its transpose.  The content is `Gtz.det_projectionBlock_eq_sq_volume`.  This form
has the triple as a `Finset`. -/
theorem framePluecker_scaledAtomRows_sq (D : WeightedDesign 6 3) {T : Finset (Fin 6)}
    (hT : T.card = 3) : framePluecker (scaledAtomRows D) T ^ 2 = shadowDeterminant D T := by
  rw [framePluecker_of_card _ hT,
    shadowDeterminant_eq_det_submatrix D _ (T.orderEmbOfFin hT).injective
      (image_orderEmbOfFin hT),
    projectionOfDesign, det_submatrix_mul_transpose_cross]
  ring

/-! ## 2. The three forms of the certificate -/

/-- **The weighted gap form**: the quadratic form `Σ_T weightedJohnsonCoeff t C T · p_T ²` of a
vector `p` on the twenty triples.  At the Plücker vector of the scaled frame of a design it is
the weighted gap determinant of `C`. -/
noncomputable def plueckerGapForm (t : Fin 6 → ℝ) (p : Finset (Fin 6) → ℝ)
    (C : Finset (Fin 6)) : ℝ :=
  ∑ T ∈ uniformTriples, weightedJohnsonCoeff t C T * p T ^ 2

/-- The sum of the twenty squares of a vector on the triples. -/
noncomputable def plueckerNormSq (p : Finset (Fin 6) → ℝ) : ℝ :=
  ∑ T ∈ uniformTriples, p T ^ 2

/-- **The product part** of the certificate: `Σ_C p_C ² · (gap form of C) ²`.  It is zero at a
vector exactly when each triple has a zero coordinate or a zero gap form. -/
noncomputable def plueckerProductPart (t : Fin 6 → ℝ) (p : Finset (Fin 6) → ℝ) : ℝ :=
  ∑ C ∈ uniformTriples, p C ^ 2 * plueckerGapForm t p C ^ 2

/-- **The gap form at the scaled frame of a design is the weighted gap determinant.**  The
parameter `t` is free.  The engine is `Gtz.weightedTripleDet_eq_sum_of_card`. -/
theorem plueckerGapForm_scaledAtomRows (D : WeightedDesign 6 3) (t : Fin 6 → ℝ)
    {C : Finset (Fin 6)} (hC : C.card = 3) :
    plueckerGapForm t (framePluecker (scaledAtomRows D)) C = weightedTripleDet D t C := by
  rw [weightedTripleDet_eq_sum_of_card D t hC]
  unfold plueckerGapForm
  refine Finset.sum_congr rfl fun T hT => ?_
  rw [framePluecker_scaledAtomRows_sq D (mem_uniformTriples.mp hT)]

/-- **The Plücker vector of the scaled frame of a design has the norm one.** -/
theorem plueckerNormSq_scaledAtomRows (D : WeightedDesign 6 3) :
    plueckerNormSq (framePluecker (scaledAtomRows D)) = 1 := by
  have hone := sum_shadowDeterminant_eq_one D
  rw [← uniformTriples_eq_powersetCard] at hone
  rw [← hone]
  unfold plueckerNormSq
  exact Finset.sum_congr rfl fun T hT =>
    framePluecker_scaledAtomRows_sq D (mem_uniformTriples.mp hT)

/-- The product part is a sum of squares. -/
theorem plueckerProductPart_nonneg (t : Fin 6 → ℝ) (p : Finset (Fin 6) → ℝ) :
    0 ≤ plueckerProductPart t p :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)

/-- **The product part is positive where each gap form is negative.**  A vector with a
positive norm has a nonzero coordinate, and the gap form of that triple is not zero. -/
theorem plueckerProductPart_pos_of_forall_neg (t : Fin 6 → ℝ) (p : Finset (Fin 6) → ℝ)
    (hnorm : 0 < plueckerNormSq p)
    (hneg : ∀ C ∈ uniformTriples, plueckerGapForm t p C < 0) :
    0 < plueckerProductPart t p := by
  have hexists : ∃ C ∈ uniformTriples, p C ≠ 0 := by
    by_contra hnone
    have hzero : plueckerNormSq p = 0 := by
      unfold plueckerNormSq
      refine Finset.sum_eq_zero fun T hT => ?_
      have hT0 : p T = 0 := by
        by_contra hne
        exact hnone ⟨T, hT, hne⟩
      rw [hT0]
      ring
    rw [hzero] at hnorm
    exact lt_irrefl 0 hnorm
  obtain ⟨C, hC, hne⟩ := hexists
  unfold plueckerProductPart
  refine Finset.sum_pos' (fun T _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) ⟨C, hC, ?_⟩
  have hgap : plueckerGapForm t p C ≠ 0 := (hneg C hC).ne
  have hfirst : 0 < p C ^ 2 := by positivity
  have hsecond : 0 < plueckerGapForm t p C ^ 2 := by positivity
  exact mul_pos hfirst hsecond

/-! ## 3. The certificate -/

/-- **A WEIGHTED PLÜCKER CERTIFICATE** at the weight parameter `t` and the level `level`.
The multipliers and the remainder are nonnegative functions of a vector on the twenty triples.
In a sum-of-squares search they are sums of squares of forms of degree `level` and
`level + 1`.  The identity is necessary only at the Plücker vectors of real `6 × 3` matrices:
this is the cone over the real Grassmannian, and it is the real-only input. -/
structure WeightedPlueckerCertificate (t : Fin 6 → ℝ) (level : ℕ) where
  /-- The multiplier of the gap form of each triple. -/
  multiplier : Finset (Fin 6) → (Finset (Fin 6) → ℝ) → ℝ
  /-- The remainder. -/
  remainder : (Finset (Fin 6) → ℝ) → ℝ
  /-- The rate of the product part. -/
  rate : ℝ
  /-- The rate is positive. -/
  rate_pos : 0 < rate
  /-- Each multiplier is nonnegative. -/
  multiplier_nonneg : ∀ (C : Finset (Fin 6)) (p : Finset (Fin 6) → ℝ), 0 ≤ multiplier C p
  /-- The remainder is nonnegative. -/
  remainder_nonneg : ∀ p : Finset (Fin 6) → ℝ, 0 ≤ remainder p
  /-- The identity at the Plücker vector of each real frame. -/
  identity : ∀ M : Matrix (Fin 6) (Fin 3) ℝ,
    ∑ C ∈ uniformTriples,
        multiplier C (framePluecker M) * plueckerGapForm t (framePluecker M) C
      - rate * plueckerNormSq (framePluecker M) ^ (level - 2)
          * plueckerProductPart t (framePluecker M)
      = remainder (framePluecker M)

/-- **A certificate from squares.**  Sums of squares of two families of functions are
nonnegative, so the identity is the only hypothesis. -/
noncomputable def WeightedPlueckerCertificate.ofSquares {t : Fin 6 → ℝ} {level : ℕ}
    {ι κ : Type} [Fintype ι] [Fintype κ]
    (q : Finset (Fin 6) → ι → (Finset (Fin 6) → ℝ) → ℝ)
    (q₀ : κ → (Finset (Fin 6) → ℝ) → ℝ) (rate : ℝ) (hrate : 0 < rate)
    (hidentity : ∀ M : Matrix (Fin 6) (Fin 3) ℝ,
      ∑ C ∈ uniformTriples,
          (∑ i, q C i (framePluecker M) ^ 2) * plueckerGapForm t (framePluecker M) C
        - rate * plueckerNormSq (framePluecker M) ^ (level - 2)
            * plueckerProductPart t (framePluecker M)
        = ∑ k, q₀ k (framePluecker M) ^ 2) :
    WeightedPlueckerCertificate t level where
  multiplier C p := ∑ i, q C i p ^ 2
  remainder p := ∑ k, q₀ k p ^ 2
  rate := rate
  rate_pos := hrate
  multiplier_nonneg _ _ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  remainder_nonneg _ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  identity := hidentity

/-- **A CERTIFICATE GIVES THE SIGN LAW AT EACH FRAME.**  At a real frame with a nonzero
Plücker vector, the twenty gap forms are not all negative.  If they are, the multiplier sum
is at most zero and the product part is positive, so the left side of the identity is
negative.  The remainder is nonnegative. -/
theorem WeightedPlueckerCertificate.not_forall_neg {t : Fin 6 → ℝ} {level : ℕ}
    (cert : WeightedPlueckerCertificate t level) (M : Matrix (Fin 6) (Fin 3) ℝ)
    (hM : 0 < plueckerNormSq (framePluecker M)) :
    ¬ ∀ C ∈ uniformTriples, plueckerGapForm t (framePluecker M) C < 0 := by
  intro hneg
  have hsum : ∑ C ∈ uniformTriples,
      cert.multiplier C (framePluecker M) * plueckerGapForm t (framePluecker M) C ≤ 0 :=
    Finset.sum_nonpos fun C hC =>
      mul_nonpos_of_nonneg_of_nonpos (cert.multiplier_nonneg C _) (hneg C hC).le
  have hprod := plueckerProductPart_pos_of_forall_neg t _ hM hneg
  have hterm : 0 < cert.rate * plueckerNormSq (framePluecker M) ^ (level - 2)
      * plueckerProductPart t (framePluecker M) :=
    mul_pos (mul_pos cert.rate_pos (pow_pos hM _)) hprod
  have hid := cert.identity M
  have hrem := cert.remainder_nonneg (framePluecker M)
  linarith

/-- **A certificate at the weights of a design gives a triple with a nonnegative weighted gap
determinant.** -/
theorem exists_nonneg_weightedTripleDet_of_certificate (D : WeightedDesign 6 3) {level : ℕ}
    (cert : WeightedPlueckerCertificate D.weight level) :
    ∃ C ∈ uniformTriples, 0 ≤ weightedTripleDet D D.weight C := by
  by_contra hno
  have hall : ∀ C ∈ uniformTriples, weightedTripleDet D D.weight C < 0 := fun C hC =>
    lt_of_not_ge fun hge => hno ⟨C, hC, hge⟩
  refine cert.not_forall_neg (scaledAtomRows D) ?_ fun C hC => ?_
  · rw [plueckerNormSq_scaledAtomRows]
    exact one_pos
  · rw [plueckerGapForm_scaledAtomRows D D.weight (mem_uniformTriples.mp hC)]
    exact hall C hC

/-- **The weighted gap determinant at the weights of the design** is the weight product times
the determinant of the gap of the atom sum.  This is `Gtz.det_chartGapMatrix_block`. -/
theorem weightedTripleDet_weight_eq (D : WeightedDesign 6 3) {C : Finset (Fin 6)}
    (hC : C.card = 3) :
    weightedTripleDet D D.weight C = (∏ x ∈ C, D.weight x) * (subsetSum D C - 1).det :=
  det_chartGapMatrix_block D hC

/-- **A certificate at the weights of a design gives a triple `C` with `0 ≤ det (S_C − 1)`.** -/
theorem exists_det_subsetSum_sub_one_nonneg_of_certificate (D : WeightedDesign 6 3)
    {level : ℕ} (cert : WeightedPlueckerCertificate D.weight level) :
    ∃ C : Finset (Fin 6), C.card = 3 ∧ 0 ≤ (subsetSum D C - 1).det := by
  obtain ⟨C, hC, hnonneg⟩ := exists_nonneg_weightedTripleDet_of_certificate D cert
  have hcard := mem_uniformTriples.mp hC
  refine ⟨C, hcard, ?_⟩
  rw [weightedTripleDet_weight_eq D hcard] at hnonneg
  have hpos : 0 < ∏ x ∈ C, D.weight x := Finset.prod_pos fun x _ => D.weight_pos x
  by_contra hneg
  have hlt : (subsetSum D C - 1).det < 0 := lt_of_not_ge hneg
  have hmul : (∏ x ∈ C, D.weight x) * (subsetSum D C - 1).det < 0 :=
    mul_neg_of_pos_of_neg hpos hlt
  linarith

/-! ## 4. The weighted sign law -/

/-- **A CERTIFICATE AT EACH WEIGHT VECTOR GIVES THE WEIGHTED SIGN LAW.**  The weighted sign law
is the Prop `Gtz.WeightedSomeDeterminantNonneg` of `Gtz/Reduction/WeightedCaseOne.lean`: each
design has a triple `C` with `0 ≤ det (S_C − 1)`.  The level can change with the design. -/
theorem weightedSomeDeterminantNonneg_of_certificates
    (hcert : ∀ D : WeightedDesign 6 3,
      ∃ level : ℕ, Nonempty (WeightedPlueckerCertificate D.weight level)) :
    WeightedSomeDeterminantNonneg := by
  intro D
  obtain ⟨level, ⟨cert⟩⟩ := hcert D
  exact exists_det_subsetSum_sub_one_nonneg_of_certificate D cert

/-! ## 5. Level two has no certificate on the face of the ties

At level two the ties of the closed system leave one shape for a certificate: the multiplier
of `C` is `p_C ² · Σ_T a_CT · p_T ²` and the remainder is `Σ_T c_T · p_T ² · gap_T ²`, with
nonnegative coefficients (fork W4, a rank computation at 256-bit tie points).  Take two
triples `C = abc` and `T = abd` and the frames with the rows `e_1` at `a`, `e_2` at `b`,
`x e_3` at `c` and `y e_3` at `d`.  The Plücker vector has the two coordinates `x` and `y`,
and the identity becomes a polynomial identity in `x` and `y`.  This section proves that no
such identity exists. -/

/-- **THE TWO-TRIPLE CORE OF LEVEL TWO.**  The identity of a level-two certificate on one
pencil of frames, with free numbers in the place of the four kernel entries.  If the two
diagonal entries and the `2 × 2` determinant are not zero and the entry `kCT` is negative,
then the coefficient `aCT` is `bC * kCT`, and this number is negative. -/
theorem levelTwo_pencil_core {kCC kCT kTC kTT aCC aCT aTC aTT bC bT : ℝ}
    (hCC : kCC ≠ 0) (hTT : kTT ≠ 0) (hdet : kCC * kTT - kCT * kTC ≠ 0)
    (hbC : 0 < bC) (hkCT : kCT < 0) (haCT : 0 ≤ aCT)
    (hid : ∀ x y : ℝ,
      x ^ 2 * (kCC * x ^ 2 + kCT * y ^ 2)
          * (aCC * x ^ 2 + aCT * y ^ 2 - bC * (kCC * x ^ 2 + kCT * y ^ 2))
        + y ^ 2 * (kTC * x ^ 2 + kTT * y ^ 2)
          * (aTC * x ^ 2 + aTT * y ^ 2 - bT * (kTC * x ^ 2 + kTT * y ^ 2)) = 0) :
    False := by
  have hA : aCC - bC * kCC = 0 := by
    have h := hid 1 0
    have hmul : kCC * (aCC - bC * kCC) = 0 := by linear_combination h
    exact (mul_eq_zero.mp hmul).resolve_left hCC
  have hB : aTT - bT * kTT = 0 := by
    have h := hid 0 1
    have hmul : kTT * (aTT - bT * kTT) = 0 := by linear_combination h
    exact (mul_eq_zero.mp hmul).resolve_left hTT
  have e1 : (kCC + kCT) * (aCT - bC * kCT) + (kTC + kTT) * (aTC - bT * kTC) = 0 := by
    linear_combination hid 1 1 - (kCC + kCT) * hA - (kTC + kTT) * hB
  have e2 : (kCC + 4 * kCT) * (aCT - bC * kCT) + (kTC + 4 * kTT) * (aTC - bT * kTC) = 0 := by
    linear_combination (1 / 4 : ℝ) * hid 1 2 - (1 / 4 : ℝ) * (kCC + 4 * kCT) * hA
      - 4 * (kTC + 4 * kTT) * hB
  have e3 : kCT * (aCT - bC * kCT) + kTT * (aTC - bT * kTC) = 0 := by
    linear_combination (1 / 3 : ℝ) * e2 - (1 / 3 : ℝ) * e1
  have e4 : kCC * (aCT - bC * kCT) + kTC * (aTC - bT * kTC) = 0 := by
    linear_combination e1 - e3
  have hm : (kCC * kTT - kCT * kTC) * (aCT - bC * kCT) = 0 := by
    linear_combination kTT * e4 - kTC * e3
  have hzero : aCT - bC * kCT = 0 := (mul_eq_zero.mp hm).resolve_left hdet
  have hneg : bC * kCT < 0 := mul_neg_of_pos_of_neg hbC hkCT
  linarith

/-- The weighted Johnson coefficient of a triple against the same triple. -/
theorem weightedJohnsonCoeff_triple_self (t : Fin 6 → ℝ) {a b c : Fin 6} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) :
    weightedJohnsonCoeff t {a, b, c} {a, b, c} = (1 - t a) * (1 - t b) * (1 - t c) := by
  rw [weightedJohnsonCoeff, Finset.prod_insert (by simp [hab, hac]),
    Finset.prod_insert (by simp [hbc]), Finset.prod_singleton]
  simp [mul_assoc]

/-- The weighted Johnson coefficient of the triple `abc` against the triple `abd`. -/
theorem weightedJohnsonCoeff_triple_swap (t : Fin 6 → ℝ) {a b c d : Fin 6} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (hcd : c ≠ d) :
    weightedJohnsonCoeff t {a, b, c} {a, b, d} = (1 - t a) * (1 - t b) * (-t c) := by
  rw [weightedJohnsonCoeff, Finset.prod_insert (by simp [hab, hac]),
    Finset.prod_insert (by simp [hbc]), Finset.prod_singleton]
  simp [mul_assoc, Ne.symm hac, Ne.symm hbc, hcd]

/-- **LEVEL TWO HAS NO IDENTITY ON A PENCIL, AT EACH WEIGHT VECTOR.**  Take four distinct
labels and weights in `(0, 1)` with `t c + t d < 1`.  With the kernel entries of the two
triples `abc` and `abd`, no coefficients with `0 < bC` and `0 ≤ aCT` give the identity of a
level-two certificate on the pencil.  The `2 × 2` determinant of the kernel is
`(1 − t a) ² (1 − t b) ² (1 − t c − t d)`, and it is positive. -/
theorem levelTwo_pencil_no_identity (t : Fin 6 → ℝ) {a b c d : Fin 6} (hab : a ≠ b)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hpos : ∀ x, 0 < t x) (hlt : ∀ x, t x < 1) (hsum : t c + t d < 1)
    {aCC aCT aTC aTT bC bT : ℝ} (hbC : 0 < bC) (haCT : 0 ≤ aCT) :
    ¬ ∀ x y : ℝ,
      x ^ 2 * (weightedJohnsonCoeff t {a, b, c} {a, b, c} * x ^ 2
            + weightedJohnsonCoeff t {a, b, c} {a, b, d} * y ^ 2)
          * (aCC * x ^ 2 + aCT * y ^ 2
            - bC * (weightedJohnsonCoeff t {a, b, c} {a, b, c} * x ^ 2
              + weightedJohnsonCoeff t {a, b, c} {a, b, d} * y ^ 2))
        + y ^ 2 * (weightedJohnsonCoeff t {a, b, d} {a, b, c} * x ^ 2
            + weightedJohnsonCoeff t {a, b, d} {a, b, d} * y ^ 2)
          * (aTC * x ^ 2 + aTT * y ^ 2
            - bT * (weightedJohnsonCoeff t {a, b, d} {a, b, c} * x ^ 2
              + weightedJohnsonCoeff t {a, b, d} {a, b, d} * y ^ 2)) = 0 := by
  intro hid
  rw [weightedJohnsonCoeff_triple_self t hab hac hbc,
    weightedJohnsonCoeff_triple_self t hab had hbd,
    weightedJohnsonCoeff_triple_swap t hab hac hbc hcd,
    weightedJohnsonCoeff_triple_swap t hab had hbd (Ne.symm hcd)] at hid
  have ha : 0 < 1 - t a := sub_pos.mpr (hlt a)
  have hb : 0 < 1 - t b := sub_pos.mpr (hlt b)
  have hc : 0 < 1 - t c := sub_pos.mpr (hlt c)
  have hd : 0 < 1 - t d := sub_pos.mpr (hlt d)
  have hcdpos : 0 < 1 - t c - t d := by linarith
  refine levelTwo_pencil_core (kCC := (1 - t a) * (1 - t b) * (1 - t c))
    (kCT := (1 - t a) * (1 - t b) * (-t c)) (kTC := (1 - t a) * (1 - t b) * (-t d))
    (kTT := (1 - t a) * (1 - t b) * (1 - t d)) (mul_pos (mul_pos ha hb) hc).ne'
    (mul_pos (mul_pos ha hb) hd).ne' ?_ hbC ?_ haCT hid
  · have hfactor : (1 - t a) * (1 - t b) * (1 - t c) * ((1 - t a) * (1 - t b) * (1 - t d))
        - (1 - t a) * (1 - t b) * (-t c) * ((1 - t a) * (1 - t b) * (-t d))
        = ((1 - t a) * (1 - t b)) ^ 2 * (1 - t c - t d) := by ring
    rw [hfactor]
    exact (mul_pos (pow_pos (mul_pos ha hb) 2) hcdpos).ne'
  · exact mul_neg_of_pos_of_neg (mul_pos ha hb) (neg_neg_of_pos (hpos c))

end Gtz
