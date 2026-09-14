import Mathlib
import Gtz.Core.Basic
import Gtz.Design.FrameConservation
import Gtz.Design.TripleGramSylvester
import Gtz.Wave.SignFreeTripleGate
import Gtz.Quantitative.DecisionAtlasCellsSevenThree

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The regular slice of the `K4` graphic family

A graphic `K4` design with equal conductances has the chart `P = G / 4`.  Here `G` is the Gram
matrix of the six edge vectors `Gtz.kFourEdgeVector`, and the chart does not change with the
weights.  So the slice is the family with free weights `t` and the atoms `kFourEdgeVector e`
at the scale `1 / (2 sqrt t_e)`.  This module proves that every design of the slice has a
dominating triple, and that a spanning tree of `K4` dominates.

## The labels

The vertices are `A, B, C, D`.  The edges are `0 = AB`, `1 = CD`, `2 = AC`, `3 = BD`, `4 = AD`
and `5 = BC`.  The stars are `{0,2,4}` at `A`, `{0,3,5}` at `B`, `{1,2,5}` at `C` and
`{1,3,4}` at `D`.  The three opposite pairs `{0,1}`, `{2,3}` and `{4,5}` have the Gram entry
zero.  Two other distinct edges have the Gram entry `1` or `-1`.  A path of `K4` is one opposite
pair plus one edge of a different pair.

## The criterion

`Gtz.dominates_of_signFreeTripleGate_of_tripleGapDet_nonneg` reads domination from three
leverages, three pair minors and one determinant.  On the slice each of them is a polynomial in
the weights over a positive monomial (`Gtz.k4Slice_leverage`, `Gtz.k4Slice_pairGapMinor`,
`Gtz.k4Slice_tripleGapDet`).  Write `p_e = 2 - 4 t_e`.  Then:

* A star dominates when `p_e p_f >= 1` at its three pairs and
  `p_e p_f p_g - p_e - p_f - p_g + 2 >= 0` (`Gtz.k4Slice_dominates_of_starClauses`).
* A path with the ends `e, f` and the middle `m` dominates when `p_e p_f >= 0`, `p_e p_m >= 1`,
  `p_f p_m >= 1` and `p_e p_f p_m - p_e - p_f >= 0` (`Gtz.k4Slice_dominates_of_pathClauses`).

## The case analysis

An edge is heavy when `t_e > 1/4`.  At most three edges are heavy, because the weights sum to
one.  The four cases are these:

1. Some vertex has three light edges.  Its star dominates (`Gtz.k4Slice_exists_of_lightStar`).
2. The heavy edges are one opposite pair `{m, m'}`.  Take the ends of a second pair and the
   lighter edge of the third pair as the middle.  This path dominates, because
   `4 t_mid + 2 t_e + 2 t_f <= 2 (1 - t_m - t_m') < 1` (`Gtz.k4Slice_exists_of_path`).
3. The three heavy edges make a path.  The three light edges make a second path, with a weight
   sum below one quarter, and that path dominates.
4. The three heavy edges make the star at a vertex `h`.  Take the lightest heavy edge `e = hw`.
   The star at `w` has the heavy edge `e` and two light edges, and `3 t_e + t_f + t_g <= 1`.
   That star dominates (`Gtz.k4Slice_exists_of_heavyStar`).

No other pattern occurs: if no star is light, then the heavy edges touch all four vertices.
`Gtz.k4Slice_exists_dominating_tree` closes the `64` sign patterns of `t_e - 1/4` one by one.

## The transport

Parseval fixes the weights of a design with its six atoms on the six edge lines:
`t_e c_e^2 = 1/4` (`Gtz.k4Slice_coefficients_eq_quarter`).  Such a design has the atom dyads of
the slice design at its own weights.  So it has a dominating triple
(`Gtz.exists_dominates_of_atoms_on_kFourEdgeLines`).

## What is NOT claimed

Nothing here is about unequal conductances.  At unequal conductances the star cell keeps an
exact rank-one form, but the heavy cases of this analysis fail at exact rational points.
-/

namespace Gtz

open Matrix

/-! ## 1. The slice design -/

/-- The scale `1 / (2 sqrt t_e)` of the slice atom at one edge. -/
noncomputable def k4SliceScale (weight : Fin 6 → ℝ) (edge : Fin 6) : ℝ :=
  1 / (2 * Real.sqrt (weight edge))

/-- The square of the slice scale is `1 / (4 t_e)`. -/
theorem k4SliceScale_sq (weight : Fin 6 → ℝ) (hpos : ∀ edge, 0 < weight edge) (edge : Fin 6) :
    k4SliceScale weight edge ^ 2 = 1 / (4 * weight edge) := by
  rw [k4SliceScale, div_pow, mul_pow, Real.sq_sqrt (hpos edge).le]
  norm_num

/-- The slice atom: the `K4` edge vector at the scale `1 / (2 sqrt t_e)`. -/
noncomputable def k4SliceAtom (weight : Fin 6 → ℝ) (edge : Fin 6) : Fin 3 → ℝ :=
  k4SliceScale weight edge • kFourEdgeVector edge

/-- The Gram entry of two `K4` edge vectors. -/
noncomputable def k4SliceGram (first second : Fin 6) : ℝ :=
  kFourEdgeVector first ⬝ᵥ kFourEdgeVector second

/-- The edge vector `0 = AB`. -/
theorem k4Slice_edgeVector_zero : kFourEdgeVector 0 = ![1, 1, 0] := rfl

/-- The edge vector `1 = CD`. -/
theorem k4Slice_edgeVector_one : kFourEdgeVector 1 = ![1, -1, 0] := rfl

/-- The edge vector `2 = AC`. -/
theorem k4Slice_edgeVector_two : kFourEdgeVector 2 = ![1, 0, 1] := rfl

/-- The edge vector `3 = BD`. -/
theorem k4Slice_edgeVector_three : kFourEdgeVector 3 = ![1, 0, -1] := rfl

/-- The edge vector `4 = AD`. -/
theorem k4Slice_edgeVector_four : kFourEdgeVector 4 = ![0, 1, 1] := rfl

/-- The edge vector `5 = BC`. -/
theorem k4Slice_edgeVector_five : kFourEdgeVector 5 = ![0, 1, -1] := rfl

/-- Every `K4` edge vector has the squared length two. -/
theorem k4Slice_leverage_edgeVector (edge : Fin 6) : leverageOf (kFourEdgeVector edge) = 2 := by
  fin_cases edge <;> simp [leverageOf, kFourEdgeVector, Fin.sum_univ_three] <;> norm_num

/-- The six edge dyads of `K4` sum to four times the identity. -/
theorem k4Slice_sum_atomMatrix_edgeVector :
    ∑ edge, atomMatrix (kFourEdgeVector edge) = (4 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext rowIndex colIndex
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_six, atomMatrix,
    Matrix.vecMulVec_apply]
  fin_cases rowIndex <;> fin_cases colIndex <;> simp [kFourEdgeVector] <;>
    norm_num

/-- **PARSEVAL ON THE SLICE.**  At every positive weight the slice atoms resolve the identity.
Each term is `t_e / (4 t_e) = 1/4` times an edge dyad. -/
theorem k4SliceAtom_parseval (weight : Fin 6 → ℝ) (hpos : ∀ edge, 0 < weight edge) :
    ∑ edge, weight edge • atomMatrix (k4SliceAtom weight edge) = 1 := by
  have hterm : ∀ edge, weight edge • atomMatrix (k4SliceAtom weight edge)
      = (1 / 4 : ℝ) • atomMatrix (kFourEdgeVector edge) := by
    intro edge
    rw [k4SliceAtom, atomMatrix_smul, k4SliceScale_sq weight hpos, smul_smul]
    congr 1
    rw [mul_one_div, div_eq_div_iff (mul_pos (by norm_num) (hpos edge)).ne' (by norm_num)]
    ring
  rw [Finset.sum_congr rfl fun edge _ => hterm edge, ← Finset.smul_sum,
    k4Slice_sum_atomMatrix_edgeVector, smul_smul]
  norm_num

/-- **THE SLICE DESIGN.**  The weights are free.  The atoms are the `K4` edge vectors at the
scale `1 / (2 sqrt t_e)`, so the chart is `G / 4` at every weight. -/
noncomputable def k4SliceDesign (weight : Fin 6 → ℝ) (hpos : ∀ edge, 0 < weight edge)
    (hsum : ∑ edge, weight edge = 1) : WeightedDesign 6 3 where
  atom := k4SliceAtom weight
  weight := weight
  weight_pos := hpos
  weight_sum_one := hsum
  isParseval := k4SliceAtom_parseval weight hpos

/-! ## 2. The scaled pair vocabulary -/

/-- The leverage of a slice atom is `1 / (2 t_e)`. -/
theorem k4Slice_leverage (weight : Fin 6 → ℝ) (hpos : ∀ edge, 0 < weight edge) (edge : Fin 6) :
    leverageOf (k4SliceAtom weight edge) = 1 / (2 * weight edge) := by
  rw [k4SliceAtom, leverageOf_smul, k4SliceScale_sq weight hpos, k4Slice_leverage_edgeVector]
  have hne : weight edge ≠ 0 := (hpos edge).ne'
  field_simp
  ring

/-- The pairing of two slice atoms is the product of the two scales and the Gram entry. -/
theorem k4Slice_dot (weight : Fin 6 → ℝ) (first second : Fin 6) :
    k4SliceAtom weight first ⬝ᵥ k4SliceAtom weight second
      = k4SliceScale weight first * k4SliceScale weight second * k4SliceGram first second := by
  rw [k4SliceAtom, k4SliceAtom, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    k4SliceGram]
  ring

/-- **THE PAIR MINOR ON THE SLICE.**
`pairGapMinor = ((2 - 4 t_e)(2 - 4 t_f) - G_ef^2) / (16 t_e t_f)`. -/
theorem k4Slice_pairGapMinor (weight : Fin 6 → ℝ) (hpos : ∀ edge, 0 < weight edge)
    (first second : Fin 6) :
    pairGapMinor (k4SliceAtom weight first) (k4SliceAtom weight second)
      = ((2 - 4 * weight first) * (2 - 4 * weight second) - k4SliceGram first second ^ 2)
          / (16 * weight first * weight second) := by
  have hfirst : weight first ≠ 0 := (hpos first).ne'
  have hsecond : weight second ≠ 0 := (hpos second).ne'
  have hsq : (k4SliceScale weight first * k4SliceScale weight second
      * k4SliceGram first second) ^ 2
      = 1 / (4 * weight first) * (1 / (4 * weight second)) * k4SliceGram first second ^ 2 := by
    rw [mul_pow, mul_pow, k4SliceScale_sq weight hpos, k4SliceScale_sq weight hpos]
  rw [pairGapMinor, k4Slice_leverage weight hpos, k4Slice_leverage weight hpos, k4Slice_dot, hsq]
  field_simp
  ring

/-- **THE TRIPLE DETERMINANT ON THE SLICE.**  With `p_e = 2 - 4 t_e`, the determinant is
`(p_e p_f p_g - p_e G_fg^2 - p_f G_eg^2 - p_g G_ef^2 + 2 G_ef G_eg G_fg) / (64 t_e t_f t_g)`. -/
theorem k4Slice_tripleGapDet (weight : Fin 6 → ℝ) (hpos : ∀ edge, 0 < weight edge)
    (first second third : Fin 6) :
    tripleGapDet (k4SliceAtom weight first) (k4SliceAtom weight second)
        (k4SliceAtom weight third)
      = ((2 - 4 * weight first) * (2 - 4 * weight second) * (2 - 4 * weight third)
          - (2 - 4 * weight first) * k4SliceGram second third ^ 2
          - (2 - 4 * weight second) * k4SliceGram first third ^ 2
          - (2 - 4 * weight third) * k4SliceGram first second ^ 2
          + 2 * k4SliceGram first second * k4SliceGram first third * k4SliceGram second third)
          / (64 * weight first * weight second * weight third) := by
  have hfirst : weight first ≠ 0 := (hpos first).ne'
  have hsecond : weight second ≠ 0 := (hpos second).ne'
  have hthird : weight third ≠ 0 := (hpos third).ne'
  have hs1 := k4SliceScale_sq weight hpos first
  have hs2 := k4SliceScale_sq weight hpos second
  have hs3 := k4SliceScale_sq weight hpos third
  have hsq12 : (k4SliceScale weight first * k4SliceScale weight second
      * k4SliceGram first second) ^ 2
      = 1 / (4 * weight first) * (1 / (4 * weight second)) * k4SliceGram first second ^ 2 := by
    rw [mul_pow, mul_pow, hs1, hs2]
  have hsq13 : (k4SliceScale weight first * k4SliceScale weight third
      * k4SliceGram first third) ^ 2
      = 1 / (4 * weight first) * (1 / (4 * weight third)) * k4SliceGram first third ^ 2 := by
    rw [mul_pow, mul_pow, hs1, hs3]
  have hsq23 : (k4SliceScale weight second * k4SliceScale weight third
      * k4SliceGram second third) ^ 2
      = 1 / (4 * weight second) * (1 / (4 * weight third)) * k4SliceGram second third ^ 2 := by
    rw [mul_pow, mul_pow, hs2, hs3]
  have hcube : 2 * (k4SliceScale weight first * k4SliceScale weight second
        * k4SliceGram first second)
      * (k4SliceScale weight first * k4SliceScale weight third * k4SliceGram first third)
      * (k4SliceScale weight second * k4SliceScale weight third * k4SliceGram second third)
      = 2 * (1 / (4 * weight first)) * (1 / (4 * weight second)) * (1 / (4 * weight third))
        * (k4SliceGram first second * k4SliceGram first third * k4SliceGram second third) := by
    rw [← hs1, ← hs2, ← hs3]
    ring
  rw [tripleGapDet, k4Slice_leverage weight hpos, k4Slice_leverage weight hpos,
    k4Slice_leverage weight hpos, k4Slice_dot, k4Slice_dot, k4Slice_dot, hsq12, hsq13, hsq23,
    hcube]
  field_simp
  ring

/-! ## 3. The two gate cells -/

/-- **THE STAR CELL.**  Three distinct edges with unit squared Gram entries and the Gram
product `1` dominate when the weights clear the leverage clauses, the pair clauses and the
determinant clause. -/
theorem k4Slice_dominates_of_starClauses (weight : Fin 6 → ℝ) (hpos : ∀ edge, 0 < weight edge)
    (hsum : ∑ edge, weight edge = 1) {first second third : Fin 6}
    (h12 : first ≠ second) (h13 : first ≠ third) (h23 : second ≠ third)
    (hg12 : k4SliceGram first second ^ 2 = 1) (hg13 : k4SliceGram first third ^ 2 = 1)
    (hg23 : k4SliceGram second third ^ 2 = 1)
    (hprod : k4SliceGram first second * k4SliceGram first third * k4SliceGram second third = 1)
    (hw1 : 2 * weight first ≤ 1) (hw2 : 2 * weight second ≤ 1) (hw3 : 2 * weight third ≤ 1)
    (hp12 : 1 ≤ (2 - 4 * weight first) * (2 - 4 * weight second))
    (hp13 : 1 ≤ (2 - 4 * weight first) * (2 - 4 * weight third))
    (hp23 : 1 ≤ (2 - 4 * weight second) * (2 - 4 * weight third))
    (hdet : 0 ≤ (2 - 4 * weight first) * (2 - 4 * weight second) * (2 - 4 * weight third)
        - (2 - 4 * weight first) - (2 - 4 * weight second) - (2 - 4 * weight third) + 2) :
    Dominates (k4SliceDesign weight hpos hsum) {first, second, third} := by
  have h1 := hpos first
  have h2 := hpos second
  have h3 := hpos third
  refine dominates_of_signFreeTripleGate_of_tripleGapDet_nonneg _ first second third h12 h13 h23
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ ?_
  · show 1 ≤ leverageOf (k4SliceAtom weight first)
    rw [k4Slice_leverage weight hpos, one_le_div₀ (by linarith)]
    linarith
  · show 1 ≤ leverageOf (k4SliceAtom weight second)
    rw [k4Slice_leverage weight hpos, one_le_div₀ (by linarith)]
    linarith
  · show 1 ≤ leverageOf (k4SliceAtom weight third)
    rw [k4Slice_leverage weight hpos, one_le_div₀ (by linarith)]
    linarith
  · show 0 ≤ pairGapMinor (k4SliceAtom weight first) (k4SliceAtom weight second)
    rw [k4Slice_pairGapMinor weight hpos, hg12]
    exact div_nonneg (by linarith) (by positivity)
  · show 0 ≤ pairGapMinor (k4SliceAtom weight first) (k4SliceAtom weight third)
    rw [k4Slice_pairGapMinor weight hpos, hg13]
    exact div_nonneg (by linarith) (by positivity)
  · show 0 ≤ pairGapMinor (k4SliceAtom weight second) (k4SliceAtom weight third)
    rw [k4Slice_pairGapMinor weight hpos, hg23]
    exact div_nonneg (by linarith) (by positivity)
  · show 0 ≤ tripleGapDet (k4SliceAtom weight first) (k4SliceAtom weight second)
      (k4SliceAtom weight third)
    have hprod2 : 2 * k4SliceGram first second * k4SliceGram first third
        * k4SliceGram second third = 2 := by
      linear_combination 2 * hprod
    rw [k4Slice_tripleGapDet weight hpos, hg12, hg13, hg23, hprod2]
    exact div_nonneg (by linarith) (by positivity)

/-- **THE PATH CELL.**  Two ends with the Gram entry zero and a middle with unit squared Gram
entries dominate when the weights clear the leverage clauses, the pair clauses and the
determinant clause. -/
theorem k4Slice_dominates_of_pathClauses (weight : Fin 6 → ℝ) (hpos : ∀ edge, 0 < weight edge)
    (hsum : ∑ edge, weight edge = 1) {endFirst endSecond middle : Fin 6}
    (h12 : endFirst ≠ endSecond) (h1m : endFirst ≠ middle) (h2m : endSecond ≠ middle)
    (hg12 : k4SliceGram endFirst endSecond = 0) (hg1m : k4SliceGram endFirst middle ^ 2 = 1)
    (hg2m : k4SliceGram endSecond middle ^ 2 = 1)
    (hw1 : 2 * weight endFirst ≤ 1) (hw2 : 2 * weight endSecond ≤ 1)
    (hwm : 2 * weight middle ≤ 1)
    (hp12 : 0 ≤ (2 - 4 * weight endFirst) * (2 - 4 * weight endSecond))
    (hp1m : 1 ≤ (2 - 4 * weight endFirst) * (2 - 4 * weight middle))
    (hp2m : 1 ≤ (2 - 4 * weight endSecond) * (2 - 4 * weight middle))
    (hdet : 0 ≤ (2 - 4 * weight endFirst) * (2 - 4 * weight endSecond) * (2 - 4 * weight middle)
        - (2 - 4 * weight endFirst) - (2 - 4 * weight endSecond)) :
    Dominates (k4SliceDesign weight hpos hsum) {endFirst, endSecond, middle} := by
  have h1 := hpos endFirst
  have h2 := hpos endSecond
  have hm := hpos middle
  refine dominates_of_signFreeTripleGate_of_tripleGapDet_nonneg _ endFirst endSecond middle
    h12 h1m h2m ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ ?_
  · show 1 ≤ leverageOf (k4SliceAtom weight endFirst)
    rw [k4Slice_leverage weight hpos, one_le_div₀ (by linarith)]
    linarith
  · show 1 ≤ leverageOf (k4SliceAtom weight endSecond)
    rw [k4Slice_leverage weight hpos, one_le_div₀ (by linarith)]
    linarith
  · show 1 ≤ leverageOf (k4SliceAtom weight middle)
    rw [k4Slice_leverage weight hpos, one_le_div₀ (by linarith)]
    linarith
  · show 0 ≤ pairGapMinor (k4SliceAtom weight endFirst) (k4SliceAtom weight endSecond)
    rw [k4Slice_pairGapMinor weight hpos, hg12]
    exact div_nonneg (by linarith) (by positivity)
  · show 0 ≤ pairGapMinor (k4SliceAtom weight endFirst) (k4SliceAtom weight middle)
    rw [k4Slice_pairGapMinor weight hpos, hg1m]
    exact div_nonneg (by linarith) (by positivity)
  · show 0 ≤ pairGapMinor (k4SliceAtom weight endSecond) (k4SliceAtom weight middle)
    rw [k4Slice_pairGapMinor weight hpos, hg2m]
    exact div_nonneg (by linarith) (by positivity)
  · show 0 ≤ tripleGapDet (k4SliceAtom weight endFirst) (k4SliceAtom weight endSecond)
      (k4SliceAtom weight middle)
    rw [k4Slice_tripleGapDet weight hpos, hg12, hg1m, hg2m]
    exact div_nonneg (by linarith) (by positivity)

/-! ## 4. The three sufficient cells of the case analysis -/

/-- **THE LIGHT STAR.**  A coherent star with three weights at most one quarter dominates.  Its
gap is `diag(u) + J` with `u_e = 1 - 4 t_e >= 0`. -/
theorem k4Slice_exists_of_lightStar (weight : Fin 6 → ℝ) (hpos : ∀ edge, 0 < weight edge)
    (hsum : ∑ edge, weight edge = 1) {first second third : Fin 6}
    (h12 : first ≠ second) (h13 : first ≠ third) (h23 : second ≠ third)
    (hg12 : k4SliceGram first second ^ 2 = 1) (hg13 : k4SliceGram first third ^ 2 = 1)
    (hg23 : k4SliceGram second third ^ 2 = 1)
    (hprod : k4SliceGram first second * k4SliceGram first third * k4SliceGram second third = 1)
    (hw1 : weight first ≤ 1 / 4) (hw2 : weight second ≤ 1 / 4) (hw3 : weight third ≤ 1 / 4) :
    ∃ selected : Finset (Fin 6), selected.card = 3 ∧
      Dominates (k4SliceDesign weight hpos hsum) selected := by
  refine ⟨{first, second, third},
    Finset.card_eq_three.mpr ⟨first, second, third, h12, h13, h23, rfl⟩, ?_⟩
  have hu1 : 0 ≤ 1 - 4 * weight first := by linarith
  have hu2 : 0 ≤ 1 - 4 * weight second := by linarith
  have hu3 : 0 ≤ 1 - 4 * weight third := by linarith
  refine k4Slice_dominates_of_starClauses weight hpos hsum h12 h13 h23 hg12 hg13 hg23 hprod
    (by linarith) (by linarith) (by linarith) ?_ ?_ ?_ ?_
  · nlinarith [mul_nonneg hu1 hu2]
  · nlinarith [mul_nonneg hu1 hu3]
  · nlinarith [mul_nonneg hu2 hu3]
  · nlinarith [mul_nonneg hu1 hu2, mul_nonneg hu1 hu3, mul_nonneg hu2 hu3,
      mul_nonneg (mul_nonneg hu1 hu2) hu3]

/-- **THE HEAVY STAR.**  A coherent star with two weights at most one quarter dominates when
`3 t_e + t_f + t_g <= 1` at its third edge `e`.  The certificates are
`3 (p_e p_f - 1) = H (2 - 4 t_f) + 4 t_g + u_f (1 + 4 t_f + 4 t_g)` and
`3 det = H q + 4 t_f u_f + 4 t_g u_g + (4 t_f + 4 t_g) u_f u_g`, with
`H = 4 - 12 t_e - 4 t_f - 4 t_g` and `q = u_f u_g + u_f + u_g`. -/
theorem k4Slice_exists_of_heavyStar (weight : Fin 6 → ℝ) (hpos : ∀ edge, 0 < weight edge)
    (hsum : ∑ edge, weight edge = 1) {heavy second third : Fin 6}
    (h12 : heavy ≠ second) (h13 : heavy ≠ third) (h23 : second ≠ third)
    (hg12 : k4SliceGram heavy second ^ 2 = 1) (hg13 : k4SliceGram heavy third ^ 2 = 1)
    (hg23 : k4SliceGram second third ^ 2 = 1)
    (hprod : k4SliceGram heavy second * k4SliceGram heavy third * k4SliceGram second third = 1)
    (hw2 : weight second ≤ 1 / 4) (hw3 : weight third ≤ 1 / 4)
    (hbudget : 3 * weight heavy + weight second + weight third ≤ 1) :
    ∃ selected : Finset (Fin 6), selected.card = 3 ∧
      Dominates (k4SliceDesign weight hpos hsum) selected := by
  refine ⟨{heavy, second, third},
    Finset.card_eq_three.mpr ⟨heavy, second, third, h12, h13, h23, rfl⟩, ?_⟩
  have h1 := hpos heavy
  have h2 := hpos second
  have h3 := hpos third
  have hu2 : 0 ≤ 1 - 4 * weight second := by linarith
  have hu3 : 0 ≤ 1 - 4 * weight third := by linarith
  have hH : 0 ≤ 4 - 12 * weight heavy - 4 * weight second - 4 * weight third := by linarith
  have hq : 0 ≤ (1 - 4 * weight second) * (1 - 4 * weight third) + (1 - 4 * weight second)
      + (1 - 4 * weight third) := by
    nlinarith [mul_nonneg hu2 hu3]
  have hspread : 0 ≤ 1 + 4 * weight second + 4 * weight third := by linarith
  refine k4Slice_dominates_of_starClauses weight hpos hsum h12 h13 h23 hg12 hg13 hg23 hprod
    (by linarith) (by linarith) (by linarith) ?_ ?_ ?_ ?_
  · nlinarith [mul_nonneg hH (show (0 : ℝ) ≤ 2 - 4 * weight second by linarith),
      mul_nonneg hu2 hspread]
  · nlinarith [mul_nonneg hH (show (0 : ℝ) ≤ 2 - 4 * weight third by linarith),
      mul_nonneg hu3 hspread]
  · nlinarith [mul_nonneg hu2 hu3]
  · nlinarith [mul_nonneg hH hq, mul_nonneg hu2 (show (0 : ℝ) ≤ 4 * weight second by linarith),
      mul_nonneg hu3 (show (0 : ℝ) ≤ 4 * weight third by linarith),
      mul_nonneg (mul_nonneg hu2 hu3)
        (show (0 : ℝ) ≤ 4 * weight second + 4 * weight third by linarith)]

/-- **THE PATH.**  A path with two ends at most one quarter dominates when
`4 t_m + 2 t_e + 2 t_f <= 1` at its middle `m`.  The certificate is
`p_e p_f p_m - p_e - p_f = p_e p_f (1 - 4 t_m - 2 t_e - 2 t_f) + 2 p_e t_f u_f + 2 p_f t_e u_e`. -/
theorem k4Slice_exists_of_path (weight : Fin 6 → ℝ) (hpos : ∀ edge, 0 < weight edge)
    (hsum : ∑ edge, weight edge = 1) {endFirst endSecond middle : Fin 6}
    (h12 : endFirst ≠ endSecond) (h1m : endFirst ≠ middle) (h2m : endSecond ≠ middle)
    (hg12 : k4SliceGram endFirst endSecond = 0) (hg1m : k4SliceGram endFirst middle ^ 2 = 1)
    (hg2m : k4SliceGram endSecond middle ^ 2 = 1)
    (hw1 : weight endFirst ≤ 1 / 4) (hw2 : weight endSecond ≤ 1 / 4)
    (hbudget : 4 * weight middle + 2 * weight endFirst + 2 * weight endSecond ≤ 1) :
    ∃ selected : Finset (Fin 6), selected.card = 3 ∧
      Dominates (k4SliceDesign weight hpos hsum) selected := by
  refine ⟨{endFirst, endSecond, middle},
    Finset.card_eq_three.mpr ⟨endFirst, endSecond, middle, h12, h1m, h2m, rfl⟩, ?_⟩
  have h1 := hpos endFirst
  have h2 := hpos endSecond
  have hm := hpos middle
  have hu1 : 0 ≤ 1 - 4 * weight endFirst := by linarith
  have hu2 : 0 ≤ 1 - 4 * weight endSecond := by linarith
  have hum : 0 ≤ 1 - 4 * weight middle := by linarith
  have hslack : 0 ≤ 1 - 4 * weight middle - 2 * weight endFirst - 2 * weight endSecond := by
    linarith
  have hp1 : 0 ≤ 2 - 4 * weight endFirst := by linarith
  have hp2 : 0 ≤ 2 - 4 * weight endSecond := by linarith
  refine k4Slice_dominates_of_pathClauses weight hpos hsum h12 h1m h2m hg12 hg1m hg2m
    (by linarith) (by linarith) (by linarith) ?_ ?_ ?_ ?_
  · exact mul_nonneg hp1 hp2
  · nlinarith [mul_nonneg hu1 hum]
  · nlinarith [mul_nonneg hu2 hum]
  · nlinarith [mul_nonneg (mul_nonneg hp1 hp2) hslack, mul_nonneg (mul_nonneg hp1 h2.le) hu2,
      mul_nonneg (mul_nonneg hp2 h1.le) hu1]

/-! ## 5. The sixteen trees, each with its cell -/

attribute [local simp] Matrix.cons_val_zero Matrix.cons_val_one Matrix.head_cons
  Matrix.cons_val_two Matrix.tail_cons

/-- The light star `{0, 2, 4}` at the vertex `A`. -/
theorem k4Slice_exists_lightStar_zeroTwoFour
    (weight : Fin 6 → ℝ) (hpos : ∀ edge, 0 < weight edge) (hsum : ∑ edge, weight edge = 1)
    (hwa : weight 0 ≤ 1 / 4) (hwb : weight 2 ≤ 1 / 4) (hwc : weight 4 ≤ 1 / 4) :
    ∃ selected : Finset (Fin 6), selected.card = 3 ∧
      Dominates (k4SliceDesign weight hpos hsum) selected :=
  k4Slice_exists_of_lightStar weight hpos hsum (first := 0) (second := 2) (third := 4)
    (by decide) (by decide) (by decide)
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_zero, k4Slice_edgeVector_two]
      norm_num [dotProduct, Fin.sum_univ_three])
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_zero, k4Slice_edgeVector_four]
      norm_num [dotProduct, Fin.sum_univ_three])
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_two, k4Slice_edgeVector_four]
      norm_num [dotProduct, Fin.sum_univ_three])
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_zero, k4Slice_edgeVector_two,
        k4Slice_edgeVector_four]
      norm_num [dotProduct, Fin.sum_univ_three])
    hwa hwb hwc

/-- The star `{0, 2, 4}` at the vertex `A` with the heavy edge `0`. -/
theorem k4Slice_exists_heavyStar_zeroTwoFour_zero
    (weight : Fin 6 → ℝ) (hpos : ∀ edge, 0 < weight edge) (hsum : ∑ edge, weight edge = 1)
    (hwf : weight 2 ≤ 1 / 4) (hwg : weight 4 ≤ 1 / 4)
    (hbudget : 3 * weight 0 + weight 2 + weight 4 ≤ 1) :
    ∃ selected : Finset (Fin 6), selected.card = 3 ∧
      Dominates (k4SliceDesign weight hpos hsum) selected :=
  k4Slice_exists_of_heavyStar weight hpos hsum (heavy := 0) (second := 2)
    (third := 4)
    (by decide) (by decide) (by decide)
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_zero, k4Slice_edgeVector_two]
      norm_num [dotProduct, Fin.sum_univ_three])
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_zero, k4Slice_edgeVector_four]
      norm_num [dotProduct, Fin.sum_univ_three])
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_two, k4Slice_edgeVector_four]
      norm_num [dotProduct, Fin.sum_univ_three])
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_zero, k4Slice_edgeVector_two,
        k4Slice_edgeVector_four]
      norm_num [dotProduct, Fin.sum_univ_three])
    hwf hwg hbudget

/-- The star `{0, 2, 4}` at the vertex `A` with the heavy edge `2`. -/
theorem k4Slice_exists_heavyStar_zeroTwoFour_two
    (weight : Fin 6 → ℝ) (hpos : ∀ edge, 0 < weight edge) (hsum : ∑ edge, weight edge = 1)
    (hwf : weight 0 ≤ 1 / 4) (hwg : weight 4 ≤ 1 / 4)
    (hbudget : 3 * weight 2 + weight 0 + weight 4 ≤ 1) :
    ∃ selected : Finset (Fin 6), selected.card = 3 ∧
      Dominates (k4SliceDesign weight hpos hsum) selected :=
  k4Slice_exists_of_heavyStar weight hpos hsum (heavy := 2) (second := 0)
    (third := 4)
    (by decide) (by decide) (by decide)
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_zero, k4Slice_edgeVector_two]
      norm_num [dotProduct, Fin.sum_univ_three])
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_two, k4Slice_edgeVector_four]
      norm_num [dotProduct, Fin.sum_univ_three])
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_zero, k4Slice_edgeVector_four]
      norm_num [dotProduct, Fin.sum_univ_three])
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_zero, k4Slice_edgeVector_two,
        k4Slice_edgeVector_four]
      norm_num [dotProduct, Fin.sum_univ_three])
    hwf hwg hbudget

/-- The star `{0, 2, 4}` at the vertex `A` with the heavy edge `4`. -/
theorem k4Slice_exists_heavyStar_zeroTwoFour_four
    (weight : Fin 6 → ℝ) (hpos : ∀ edge, 0 < weight edge) (hsum : ∑ edge, weight edge = 1)
    (hwf : weight 0 ≤ 1 / 4) (hwg : weight 2 ≤ 1 / 4)
    (hbudget : 3 * weight 4 + weight 0 + weight 2 ≤ 1) :
    ∃ selected : Finset (Fin 6), selected.card = 3 ∧
      Dominates (k4SliceDesign weight hpos hsum) selected :=
  k4Slice_exists_of_heavyStar weight hpos hsum (heavy := 4) (second := 0)
    (third := 2)
    (by decide) (by decide) (by decide)
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_zero, k4Slice_edgeVector_four]
      norm_num [dotProduct, Fin.sum_univ_three])
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_two, k4Slice_edgeVector_four]
      norm_num [dotProduct, Fin.sum_univ_three])
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_zero, k4Slice_edgeVector_two]
      norm_num [dotProduct, Fin.sum_univ_three])
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_zero, k4Slice_edgeVector_two,
        k4Slice_edgeVector_four]
      norm_num [dotProduct, Fin.sum_univ_three])
    hwf hwg hbudget

/-- The light star `{0, 3, 5}` at the vertex `B`. -/
theorem k4Slice_exists_lightStar_zeroThreeFive
    (weight : Fin 6 → ℝ) (hpos : ∀ edge, 0 < weight edge) (hsum : ∑ edge, weight edge = 1)
    (hwa : weight 0 ≤ 1 / 4) (hwb : weight 3 ≤ 1 / 4) (hwc : weight 5 ≤ 1 / 4) :
    ∃ selected : Finset (Fin 6), selected.card = 3 ∧
      Dominates (k4SliceDesign weight hpos hsum) selected :=
  k4Slice_exists_of_lightStar weight hpos hsum (first := 0) (second := 3) (third := 5)
    (by decide) (by decide) (by decide)
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_zero, k4Slice_edgeVector_three]
      norm_num [dotProduct, Fin.sum_univ_three])
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_zero, k4Slice_edgeVector_five]
      norm_num [dotProduct, Fin.sum_univ_three])
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_three, k4Slice_edgeVector_five]
      norm_num [dotProduct, Fin.sum_univ_three])
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_zero, k4Slice_edgeVector_three,
        k4Slice_edgeVector_five]
      norm_num [dotProduct, Fin.sum_univ_three])
    hwa hwb hwc

/-- The star `{0, 3, 5}` at the vertex `B` with the heavy edge `0`. -/
theorem k4Slice_exists_heavyStar_zeroThreeFive_zero
    (weight : Fin 6 → ℝ) (hpos : ∀ edge, 0 < weight edge) (hsum : ∑ edge, weight edge = 1)
    (hwf : weight 3 ≤ 1 / 4) (hwg : weight 5 ≤ 1 / 4)
    (hbudget : 3 * weight 0 + weight 3 + weight 5 ≤ 1) :
    ∃ selected : Finset (Fin 6), selected.card = 3 ∧
      Dominates (k4SliceDesign weight hpos hsum) selected :=
  k4Slice_exists_of_heavyStar weight hpos hsum (heavy := 0) (second := 3)
    (third := 5)
    (by decide) (by decide) (by decide)
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_zero, k4Slice_edgeVector_three]
      norm_num [dotProduct, Fin.sum_univ_three])
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_zero, k4Slice_edgeVector_five]
      norm_num [dotProduct, Fin.sum_univ_three])
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_three, k4Slice_edgeVector_five]
      norm_num [dotProduct, Fin.sum_univ_three])
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_zero, k4Slice_edgeVector_three,
        k4Slice_edgeVector_five]
      norm_num [dotProduct, Fin.sum_univ_three])
    hwf hwg hbudget

/-- The star `{0, 3, 5}` at the vertex `B` with the heavy edge `3`. -/
theorem k4Slice_exists_heavyStar_zeroThreeFive_three
    (weight : Fin 6 → ℝ) (hpos : ∀ edge, 0 < weight edge) (hsum : ∑ edge, weight edge = 1)
    (hwf : weight 0 ≤ 1 / 4) (hwg : weight 5 ≤ 1 / 4)
    (hbudget : 3 * weight 3 + weight 0 + weight 5 ≤ 1) :
    ∃ selected : Finset (Fin 6), selected.card = 3 ∧
      Dominates (k4SliceDesign weight hpos hsum) selected :=
  k4Slice_exists_of_heavyStar weight hpos hsum (heavy := 3) (second := 0)
    (third := 5)
    (by decide) (by decide) (by decide)
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_zero, k4Slice_edgeVector_three]
      norm_num [dotProduct, Fin.sum_univ_three])
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_three, k4Slice_edgeVector_five]
      norm_num [dotProduct, Fin.sum_univ_three])
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_zero, k4Slice_edgeVector_five]
      norm_num [dotProduct, Fin.sum_univ_three])
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_zero, k4Slice_edgeVector_three,
        k4Slice_edgeVector_five]
      norm_num [dotProduct, Fin.sum_univ_three])
    hwf hwg hbudget

/-- The star `{0, 3, 5}` at the vertex `B` with the heavy edge `5`. -/
theorem k4Slice_exists_heavyStar_zeroThreeFive_five
    (weight : Fin 6 → ℝ) (hpos : ∀ edge, 0 < weight edge) (hsum : ∑ edge, weight edge = 1)
    (hwf : weight 0 ≤ 1 / 4) (hwg : weight 3 ≤ 1 / 4)
    (hbudget : 3 * weight 5 + weight 0 + weight 3 ≤ 1) :
    ∃ selected : Finset (Fin 6), selected.card = 3 ∧
      Dominates (k4SliceDesign weight hpos hsum) selected :=
  k4Slice_exists_of_heavyStar weight hpos hsum (heavy := 5) (second := 0)
    (third := 3)
    (by decide) (by decide) (by decide)
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_zero, k4Slice_edgeVector_five]
      norm_num [dotProduct, Fin.sum_univ_three])
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_three, k4Slice_edgeVector_five]
      norm_num [dotProduct, Fin.sum_univ_three])
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_zero, k4Slice_edgeVector_three]
      norm_num [dotProduct, Fin.sum_univ_three])
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_zero, k4Slice_edgeVector_three,
        k4Slice_edgeVector_five]
      norm_num [dotProduct, Fin.sum_univ_three])
    hwf hwg hbudget

/-- The light star `{1, 2, 5}` at the vertex `C`. -/
theorem k4Slice_exists_lightStar_oneTwoFive
    (weight : Fin 6 → ℝ) (hpos : ∀ edge, 0 < weight edge) (hsum : ∑ edge, weight edge = 1)
    (hwa : weight 1 ≤ 1 / 4) (hwb : weight 2 ≤ 1 / 4) (hwc : weight 5 ≤ 1 / 4) :
    ∃ selected : Finset (Fin 6), selected.card = 3 ∧
      Dominates (k4SliceDesign weight hpos hsum) selected :=
  k4Slice_exists_of_lightStar weight hpos hsum (first := 1) (second := 2) (third := 5)
    (by decide) (by decide) (by decide)
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_one, k4Slice_edgeVector_two]
      norm_num [dotProduct, Fin.sum_univ_three])
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_one, k4Slice_edgeVector_five]
      norm_num [dotProduct, Fin.sum_univ_three])
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_two, k4Slice_edgeVector_five]
      norm_num [dotProduct, Fin.sum_univ_three])
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_one, k4Slice_edgeVector_two,
        k4Slice_edgeVector_five]
      norm_num [dotProduct, Fin.sum_univ_three])
    hwa hwb hwc

/-- The star `{1, 2, 5}` at the vertex `C` with the heavy edge `1`. -/
theorem k4Slice_exists_heavyStar_oneTwoFive_one
    (weight : Fin 6 → ℝ) (hpos : ∀ edge, 0 < weight edge) (hsum : ∑ edge, weight edge = 1)
    (hwf : weight 2 ≤ 1 / 4) (hwg : weight 5 ≤ 1 / 4)
    (hbudget : 3 * weight 1 + weight 2 + weight 5 ≤ 1) :
    ∃ selected : Finset (Fin 6), selected.card = 3 ∧
      Dominates (k4SliceDesign weight hpos hsum) selected :=
  k4Slice_exists_of_heavyStar weight hpos hsum (heavy := 1) (second := 2)
    (third := 5)
    (by decide) (by decide) (by decide)
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_one, k4Slice_edgeVector_two]
      norm_num [dotProduct, Fin.sum_univ_three])
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_one, k4Slice_edgeVector_five]
      norm_num [dotProduct, Fin.sum_univ_three])
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_two, k4Slice_edgeVector_five]
      norm_num [dotProduct, Fin.sum_univ_three])
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_one, k4Slice_edgeVector_two,
        k4Slice_edgeVector_five]
      norm_num [dotProduct, Fin.sum_univ_three])
    hwf hwg hbudget

/-- The star `{1, 2, 5}` at the vertex `C` with the heavy edge `2`. -/
theorem k4Slice_exists_heavyStar_oneTwoFive_two
    (weight : Fin 6 → ℝ) (hpos : ∀ edge, 0 < weight edge) (hsum : ∑ edge, weight edge = 1)
    (hwf : weight 1 ≤ 1 / 4) (hwg : weight 5 ≤ 1 / 4)
    (hbudget : 3 * weight 2 + weight 1 + weight 5 ≤ 1) :
    ∃ selected : Finset (Fin 6), selected.card = 3 ∧
      Dominates (k4SliceDesign weight hpos hsum) selected :=
  k4Slice_exists_of_heavyStar weight hpos hsum (heavy := 2) (second := 1)
    (third := 5)
    (by decide) (by decide) (by decide)
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_one, k4Slice_edgeVector_two]
      norm_num [dotProduct, Fin.sum_univ_three])
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_two, k4Slice_edgeVector_five]
      norm_num [dotProduct, Fin.sum_univ_three])
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_one, k4Slice_edgeVector_five]
      norm_num [dotProduct, Fin.sum_univ_three])
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_one, k4Slice_edgeVector_two,
        k4Slice_edgeVector_five]
      norm_num [dotProduct, Fin.sum_univ_three])
    hwf hwg hbudget

/-- The star `{1, 2, 5}` at the vertex `C` with the heavy edge `5`. -/
theorem k4Slice_exists_heavyStar_oneTwoFive_five
    (weight : Fin 6 → ℝ) (hpos : ∀ edge, 0 < weight edge) (hsum : ∑ edge, weight edge = 1)
    (hwf : weight 1 ≤ 1 / 4) (hwg : weight 2 ≤ 1 / 4)
    (hbudget : 3 * weight 5 + weight 1 + weight 2 ≤ 1) :
    ∃ selected : Finset (Fin 6), selected.card = 3 ∧
      Dominates (k4SliceDesign weight hpos hsum) selected :=
  k4Slice_exists_of_heavyStar weight hpos hsum (heavy := 5) (second := 1)
    (third := 2)
    (by decide) (by decide) (by decide)
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_one, k4Slice_edgeVector_five]
      norm_num [dotProduct, Fin.sum_univ_three])
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_two, k4Slice_edgeVector_five]
      norm_num [dotProduct, Fin.sum_univ_three])
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_one, k4Slice_edgeVector_two]
      norm_num [dotProduct, Fin.sum_univ_three])
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_one, k4Slice_edgeVector_two,
        k4Slice_edgeVector_five]
      norm_num [dotProduct, Fin.sum_univ_three])
    hwf hwg hbudget

/-- The light star `{1, 3, 4}` at the vertex `D`. -/
theorem k4Slice_exists_lightStar_oneThreeFour
    (weight : Fin 6 → ℝ) (hpos : ∀ edge, 0 < weight edge) (hsum : ∑ edge, weight edge = 1)
    (hwa : weight 1 ≤ 1 / 4) (hwb : weight 3 ≤ 1 / 4) (hwc : weight 4 ≤ 1 / 4) :
    ∃ selected : Finset (Fin 6), selected.card = 3 ∧
      Dominates (k4SliceDesign weight hpos hsum) selected :=
  k4Slice_exists_of_lightStar weight hpos hsum (first := 1) (second := 3) (third := 4)
    (by decide) (by decide) (by decide)
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_one, k4Slice_edgeVector_three]
      norm_num [dotProduct, Fin.sum_univ_three])
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_one, k4Slice_edgeVector_four]
      norm_num [dotProduct, Fin.sum_univ_three])
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_three, k4Slice_edgeVector_four]
      norm_num [dotProduct, Fin.sum_univ_three])
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_one, k4Slice_edgeVector_three,
        k4Slice_edgeVector_four]
      norm_num [dotProduct, Fin.sum_univ_three])
    hwa hwb hwc

/-- The star `{1, 3, 4}` at the vertex `D` with the heavy edge `1`. -/
theorem k4Slice_exists_heavyStar_oneThreeFour_one
    (weight : Fin 6 → ℝ) (hpos : ∀ edge, 0 < weight edge) (hsum : ∑ edge, weight edge = 1)
    (hwf : weight 3 ≤ 1 / 4) (hwg : weight 4 ≤ 1 / 4)
    (hbudget : 3 * weight 1 + weight 3 + weight 4 ≤ 1) :
    ∃ selected : Finset (Fin 6), selected.card = 3 ∧
      Dominates (k4SliceDesign weight hpos hsum) selected :=
  k4Slice_exists_of_heavyStar weight hpos hsum (heavy := 1) (second := 3)
    (third := 4)
    (by decide) (by decide) (by decide)
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_one, k4Slice_edgeVector_three]
      norm_num [dotProduct, Fin.sum_univ_three])
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_one, k4Slice_edgeVector_four]
      norm_num [dotProduct, Fin.sum_univ_three])
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_three, k4Slice_edgeVector_four]
      norm_num [dotProduct, Fin.sum_univ_three])
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_one, k4Slice_edgeVector_three,
        k4Slice_edgeVector_four]
      norm_num [dotProduct, Fin.sum_univ_three])
    hwf hwg hbudget

/-- The star `{1, 3, 4}` at the vertex `D` with the heavy edge `3`. -/
theorem k4Slice_exists_heavyStar_oneThreeFour_three
    (weight : Fin 6 → ℝ) (hpos : ∀ edge, 0 < weight edge) (hsum : ∑ edge, weight edge = 1)
    (hwf : weight 1 ≤ 1 / 4) (hwg : weight 4 ≤ 1 / 4)
    (hbudget : 3 * weight 3 + weight 1 + weight 4 ≤ 1) :
    ∃ selected : Finset (Fin 6), selected.card = 3 ∧
      Dominates (k4SliceDesign weight hpos hsum) selected :=
  k4Slice_exists_of_heavyStar weight hpos hsum (heavy := 3) (second := 1)
    (third := 4)
    (by decide) (by decide) (by decide)
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_one, k4Slice_edgeVector_three]
      norm_num [dotProduct, Fin.sum_univ_three])
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_three, k4Slice_edgeVector_four]
      norm_num [dotProduct, Fin.sum_univ_three])
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_one, k4Slice_edgeVector_four]
      norm_num [dotProduct, Fin.sum_univ_three])
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_one, k4Slice_edgeVector_three,
        k4Slice_edgeVector_four]
      norm_num [dotProduct, Fin.sum_univ_three])
    hwf hwg hbudget

/-- The star `{1, 3, 4}` at the vertex `D` with the heavy edge `4`. -/
theorem k4Slice_exists_heavyStar_oneThreeFour_four
    (weight : Fin 6 → ℝ) (hpos : ∀ edge, 0 < weight edge) (hsum : ∑ edge, weight edge = 1)
    (hwf : weight 1 ≤ 1 / 4) (hwg : weight 3 ≤ 1 / 4)
    (hbudget : 3 * weight 4 + weight 1 + weight 3 ≤ 1) :
    ∃ selected : Finset (Fin 6), selected.card = 3 ∧
      Dominates (k4SliceDesign weight hpos hsum) selected :=
  k4Slice_exists_of_heavyStar weight hpos hsum (heavy := 4) (second := 1)
    (third := 3)
    (by decide) (by decide) (by decide)
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_one, k4Slice_edgeVector_four]
      norm_num [dotProduct, Fin.sum_univ_three])
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_three, k4Slice_edgeVector_four]
      norm_num [dotProduct, Fin.sum_univ_three])
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_one, k4Slice_edgeVector_three]
      norm_num [dotProduct, Fin.sum_univ_three])
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_one, k4Slice_edgeVector_three,
        k4Slice_edgeVector_four]
      norm_num [dotProduct, Fin.sum_univ_three])
    hwf hwg hbudget

/-- The path with the ends `0`, `1` and the middle `2`. -/
theorem k4Slice_exists_path_zeroOne_two
    (weight : Fin 6 → ℝ) (hpos : ∀ edge, 0 < weight edge) (hsum : ∑ edge, weight edge = 1)
    (hwa : weight 0 ≤ 1 / 4) (hwb : weight 1 ≤ 1 / 4)
    (hbudget : 4 * weight 2 + 2 * weight 0 + 2 * weight 1 ≤ 1) :
    ∃ selected : Finset (Fin 6), selected.card = 3 ∧
      Dominates (k4SliceDesign weight hpos hsum) selected :=
  k4Slice_exists_of_path weight hpos hsum (endFirst := 0) (endSecond := 1)
    (middle := 2)
    (by decide) (by decide) (by decide)
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_zero, k4Slice_edgeVector_one]
      norm_num [dotProduct, Fin.sum_univ_three])
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_zero, k4Slice_edgeVector_two]
      norm_num [dotProduct, Fin.sum_univ_three])
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_one, k4Slice_edgeVector_two]
      norm_num [dotProduct, Fin.sum_univ_three])
    hwa hwb hbudget

/-- The path with the ends `0`, `1` and the middle `3`. -/
theorem k4Slice_exists_path_zeroOne_three
    (weight : Fin 6 → ℝ) (hpos : ∀ edge, 0 < weight edge) (hsum : ∑ edge, weight edge = 1)
    (hwa : weight 0 ≤ 1 / 4) (hwb : weight 1 ≤ 1 / 4)
    (hbudget : 4 * weight 3 + 2 * weight 0 + 2 * weight 1 ≤ 1) :
    ∃ selected : Finset (Fin 6), selected.card = 3 ∧
      Dominates (k4SliceDesign weight hpos hsum) selected :=
  k4Slice_exists_of_path weight hpos hsum (endFirst := 0) (endSecond := 1)
    (middle := 3)
    (by decide) (by decide) (by decide)
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_zero, k4Slice_edgeVector_one]
      norm_num [dotProduct, Fin.sum_univ_three])
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_zero, k4Slice_edgeVector_three]
      norm_num [dotProduct, Fin.sum_univ_three])
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_one, k4Slice_edgeVector_three]
      norm_num [dotProduct, Fin.sum_univ_three])
    hwa hwb hbudget

/-- The path with the ends `0`, `1` and the middle `4`. -/
theorem k4Slice_exists_path_zeroOne_four
    (weight : Fin 6 → ℝ) (hpos : ∀ edge, 0 < weight edge) (hsum : ∑ edge, weight edge = 1)
    (hwa : weight 0 ≤ 1 / 4) (hwb : weight 1 ≤ 1 / 4)
    (hbudget : 4 * weight 4 + 2 * weight 0 + 2 * weight 1 ≤ 1) :
    ∃ selected : Finset (Fin 6), selected.card = 3 ∧
      Dominates (k4SliceDesign weight hpos hsum) selected :=
  k4Slice_exists_of_path weight hpos hsum (endFirst := 0) (endSecond := 1)
    (middle := 4)
    (by decide) (by decide) (by decide)
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_zero, k4Slice_edgeVector_one]
      norm_num [dotProduct, Fin.sum_univ_three])
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_zero, k4Slice_edgeVector_four]
      norm_num [dotProduct, Fin.sum_univ_three])
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_one, k4Slice_edgeVector_four]
      norm_num [dotProduct, Fin.sum_univ_three])
    hwa hwb hbudget

/-- The path with the ends `0`, `1` and the middle `5`. -/
theorem k4Slice_exists_path_zeroOne_five
    (weight : Fin 6 → ℝ) (hpos : ∀ edge, 0 < weight edge) (hsum : ∑ edge, weight edge = 1)
    (hwa : weight 0 ≤ 1 / 4) (hwb : weight 1 ≤ 1 / 4)
    (hbudget : 4 * weight 5 + 2 * weight 0 + 2 * weight 1 ≤ 1) :
    ∃ selected : Finset (Fin 6), selected.card = 3 ∧
      Dominates (k4SliceDesign weight hpos hsum) selected :=
  k4Slice_exists_of_path weight hpos hsum (endFirst := 0) (endSecond := 1)
    (middle := 5)
    (by decide) (by decide) (by decide)
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_zero, k4Slice_edgeVector_one]
      norm_num [dotProduct, Fin.sum_univ_three])
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_zero, k4Slice_edgeVector_five]
      norm_num [dotProduct, Fin.sum_univ_three])
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_one, k4Slice_edgeVector_five]
      norm_num [dotProduct, Fin.sum_univ_three])
    hwa hwb hbudget

/-- The path with the ends `2`, `3` and the middle `0`. -/
theorem k4Slice_exists_path_twoThree_zero
    (weight : Fin 6 → ℝ) (hpos : ∀ edge, 0 < weight edge) (hsum : ∑ edge, weight edge = 1)
    (hwa : weight 2 ≤ 1 / 4) (hwb : weight 3 ≤ 1 / 4)
    (hbudget : 4 * weight 0 + 2 * weight 2 + 2 * weight 3 ≤ 1) :
    ∃ selected : Finset (Fin 6), selected.card = 3 ∧
      Dominates (k4SliceDesign weight hpos hsum) selected :=
  k4Slice_exists_of_path weight hpos hsum (endFirst := 2) (endSecond := 3)
    (middle := 0)
    (by decide) (by decide) (by decide)
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_two, k4Slice_edgeVector_three]
      norm_num [dotProduct, Fin.sum_univ_three])
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_zero, k4Slice_edgeVector_two]
      norm_num [dotProduct, Fin.sum_univ_three])
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_zero, k4Slice_edgeVector_three]
      norm_num [dotProduct, Fin.sum_univ_three])
    hwa hwb hbudget

/-- The path with the ends `2`, `3` and the middle `1`. -/
theorem k4Slice_exists_path_twoThree_one
    (weight : Fin 6 → ℝ) (hpos : ∀ edge, 0 < weight edge) (hsum : ∑ edge, weight edge = 1)
    (hwa : weight 2 ≤ 1 / 4) (hwb : weight 3 ≤ 1 / 4)
    (hbudget : 4 * weight 1 + 2 * weight 2 + 2 * weight 3 ≤ 1) :
    ∃ selected : Finset (Fin 6), selected.card = 3 ∧
      Dominates (k4SliceDesign weight hpos hsum) selected :=
  k4Slice_exists_of_path weight hpos hsum (endFirst := 2) (endSecond := 3)
    (middle := 1)
    (by decide) (by decide) (by decide)
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_two, k4Slice_edgeVector_three]
      norm_num [dotProduct, Fin.sum_univ_three])
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_one, k4Slice_edgeVector_two]
      norm_num [dotProduct, Fin.sum_univ_three])
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_one, k4Slice_edgeVector_three]
      norm_num [dotProduct, Fin.sum_univ_three])
    hwa hwb hbudget

/-- The path with the ends `2`, `3` and the middle `4`. -/
theorem k4Slice_exists_path_twoThree_four
    (weight : Fin 6 → ℝ) (hpos : ∀ edge, 0 < weight edge) (hsum : ∑ edge, weight edge = 1)
    (hwa : weight 2 ≤ 1 / 4) (hwb : weight 3 ≤ 1 / 4)
    (hbudget : 4 * weight 4 + 2 * weight 2 + 2 * weight 3 ≤ 1) :
    ∃ selected : Finset (Fin 6), selected.card = 3 ∧
      Dominates (k4SliceDesign weight hpos hsum) selected :=
  k4Slice_exists_of_path weight hpos hsum (endFirst := 2) (endSecond := 3)
    (middle := 4)
    (by decide) (by decide) (by decide)
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_two, k4Slice_edgeVector_three]
      norm_num [dotProduct, Fin.sum_univ_three])
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_two, k4Slice_edgeVector_four]
      norm_num [dotProduct, Fin.sum_univ_three])
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_three, k4Slice_edgeVector_four]
      norm_num [dotProduct, Fin.sum_univ_three])
    hwa hwb hbudget

/-- The path with the ends `2`, `3` and the middle `5`. -/
theorem k4Slice_exists_path_twoThree_five
    (weight : Fin 6 → ℝ) (hpos : ∀ edge, 0 < weight edge) (hsum : ∑ edge, weight edge = 1)
    (hwa : weight 2 ≤ 1 / 4) (hwb : weight 3 ≤ 1 / 4)
    (hbudget : 4 * weight 5 + 2 * weight 2 + 2 * weight 3 ≤ 1) :
    ∃ selected : Finset (Fin 6), selected.card = 3 ∧
      Dominates (k4SliceDesign weight hpos hsum) selected :=
  k4Slice_exists_of_path weight hpos hsum (endFirst := 2) (endSecond := 3)
    (middle := 5)
    (by decide) (by decide) (by decide)
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_two, k4Slice_edgeVector_three]
      norm_num [dotProduct, Fin.sum_univ_three])
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_two, k4Slice_edgeVector_five]
      norm_num [dotProduct, Fin.sum_univ_three])
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_three, k4Slice_edgeVector_five]
      norm_num [dotProduct, Fin.sum_univ_three])
    hwa hwb hbudget

/-- The path with the ends `4`, `5` and the middle `0`. -/
theorem k4Slice_exists_path_fourFive_zero
    (weight : Fin 6 → ℝ) (hpos : ∀ edge, 0 < weight edge) (hsum : ∑ edge, weight edge = 1)
    (hwa : weight 4 ≤ 1 / 4) (hwb : weight 5 ≤ 1 / 4)
    (hbudget : 4 * weight 0 + 2 * weight 4 + 2 * weight 5 ≤ 1) :
    ∃ selected : Finset (Fin 6), selected.card = 3 ∧
      Dominates (k4SliceDesign weight hpos hsum) selected :=
  k4Slice_exists_of_path weight hpos hsum (endFirst := 4) (endSecond := 5)
    (middle := 0)
    (by decide) (by decide) (by decide)
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_four, k4Slice_edgeVector_five]
      norm_num [dotProduct, Fin.sum_univ_three])
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_zero, k4Slice_edgeVector_four]
      norm_num [dotProduct, Fin.sum_univ_three])
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_zero, k4Slice_edgeVector_five]
      norm_num [dotProduct, Fin.sum_univ_three])
    hwa hwb hbudget

/-- The path with the ends `4`, `5` and the middle `1`. -/
theorem k4Slice_exists_path_fourFive_one
    (weight : Fin 6 → ℝ) (hpos : ∀ edge, 0 < weight edge) (hsum : ∑ edge, weight edge = 1)
    (hwa : weight 4 ≤ 1 / 4) (hwb : weight 5 ≤ 1 / 4)
    (hbudget : 4 * weight 1 + 2 * weight 4 + 2 * weight 5 ≤ 1) :
    ∃ selected : Finset (Fin 6), selected.card = 3 ∧
      Dominates (k4SliceDesign weight hpos hsum) selected :=
  k4Slice_exists_of_path weight hpos hsum (endFirst := 4) (endSecond := 5)
    (middle := 1)
    (by decide) (by decide) (by decide)
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_four, k4Slice_edgeVector_five]
      norm_num [dotProduct, Fin.sum_univ_three])
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_one, k4Slice_edgeVector_four]
      norm_num [dotProduct, Fin.sum_univ_three])
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_one, k4Slice_edgeVector_five]
      norm_num [dotProduct, Fin.sum_univ_three])
    hwa hwb hbudget

/-- The path with the ends `4`, `5` and the middle `2`. -/
theorem k4Slice_exists_path_fourFive_two
    (weight : Fin 6 → ℝ) (hpos : ∀ edge, 0 < weight edge) (hsum : ∑ edge, weight edge = 1)
    (hwa : weight 4 ≤ 1 / 4) (hwb : weight 5 ≤ 1 / 4)
    (hbudget : 4 * weight 2 + 2 * weight 4 + 2 * weight 5 ≤ 1) :
    ∃ selected : Finset (Fin 6), selected.card = 3 ∧
      Dominates (k4SliceDesign weight hpos hsum) selected :=
  k4Slice_exists_of_path weight hpos hsum (endFirst := 4) (endSecond := 5)
    (middle := 2)
    (by decide) (by decide) (by decide)
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_four, k4Slice_edgeVector_five]
      norm_num [dotProduct, Fin.sum_univ_three])
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_two, k4Slice_edgeVector_four]
      norm_num [dotProduct, Fin.sum_univ_three])
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_two, k4Slice_edgeVector_five]
      norm_num [dotProduct, Fin.sum_univ_three])
    hwa hwb hbudget

/-- The path with the ends `4`, `5` and the middle `3`. -/
theorem k4Slice_exists_path_fourFive_three
    (weight : Fin 6 → ℝ) (hpos : ∀ edge, 0 < weight edge) (hsum : ∑ edge, weight edge = 1)
    (hwa : weight 4 ≤ 1 / 4) (hwb : weight 5 ≤ 1 / 4)
    (hbudget : 4 * weight 3 + 2 * weight 4 + 2 * weight 5 ≤ 1) :
    ∃ selected : Finset (Fin 6), selected.card = 3 ∧
      Dominates (k4SliceDesign weight hpos hsum) selected :=
  k4Slice_exists_of_path weight hpos hsum (endFirst := 4) (endSecond := 5)
    (middle := 3)
    (by decide) (by decide) (by decide)
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_four, k4Slice_edgeVector_five]
      norm_num [dotProduct, Fin.sum_univ_three])
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_three, k4Slice_edgeVector_four]
      norm_num [dotProduct, Fin.sum_univ_three])
    (by
      simp only [k4SliceGram, k4Slice_edgeVector_three, k4Slice_edgeVector_five]
      norm_num [dotProduct, Fin.sum_univ_three])
    hwa hwb hbudget

/-! ## 6. The regular slice theorem -/

/-- **THE REGULAR SLICE THEOREM.**  At every positive weight vector, some spanning tree of
`K4` dominates in the slice design.  The proof splits on the sign of `t_e - 1/4` at each edge
and closes each of the `64` patterns with a light star, a heavy star or a path. -/
theorem k4Slice_exists_dominating_tree
    (weight : Fin 6 → ℝ) (hpos : ∀ edge, 0 < weight edge) (hsum : ∑ edge, weight edge = 1) :
    ∃ selected : Finset (Fin 6), selected.card = 3 ∧
      Dominates (k4SliceDesign weight hpos hsum) selected := by
  have hs : weight 0 + weight 1 + weight 2 + weight 3 + weight 4 + weight 5 = 1 := by
    rw [Fin.sum_univ_six] at hsum
    exact hsum
  have h0 := hpos 0
  have h1 := hpos 1
  have h2 := hpos 2
  have h3 := hpos 3
  have h4 := hpos 4
  have h5 := hpos 5
  rcases le_or_gt (weight 0) (1 / 4) with a0 | a0 <;>
  rcases le_or_gt (weight 1) (1 / 4) with a1 | a1 <;>
  rcases le_or_gt (weight 2) (1 / 4) with a2 | a2 <;>
  rcases le_or_gt (weight 3) (1 / 4) with a3 | a3 <;>
  rcases le_or_gt (weight 4) (1 / 4) with a4 | a4 <;>
  rcases le_or_gt (weight 5) (1 / 4) with a5 | a5
  · -- pattern LLLLLL
    exact k4Slice_exists_lightStar_zeroTwoFour weight hpos hsum a0 a2 a4
  · -- pattern LLLLLH
    exact k4Slice_exists_lightStar_zeroTwoFour weight hpos hsum a0 a2 a4
  · -- pattern LLLLHL
    exact k4Slice_exists_lightStar_zeroThreeFive weight hpos hsum a0 a3 a5
  · -- pattern LLLLHH
    rcases le_total (weight 2) (weight 3) with hmid | hmid
    · exact k4Slice_exists_path_zeroOne_two weight hpos hsum a0 a1
        (by linarith)
    · exact k4Slice_exists_path_zeroOne_three weight hpos hsum a0 a1
        (by linarith)
  · -- pattern LLLHLL
    exact k4Slice_exists_lightStar_zeroTwoFour weight hpos hsum a0 a2 a4
  · -- pattern LLLHLH
    exact k4Slice_exists_lightStar_zeroTwoFour weight hpos hsum a0 a2 a4
  · -- pattern LLLHHL
    exact k4Slice_exists_lightStar_oneTwoFive weight hpos hsum a1 a2 a5
  · -- pattern LLLHHH
    exact k4Slice_exists_path_zeroOne_two weight hpos hsum a0 a1
      (by linarith)
  · -- pattern LLHLLL
    exact k4Slice_exists_lightStar_zeroThreeFive weight hpos hsum a0 a3 a5
  · -- pattern LLHLLH
    exact k4Slice_exists_lightStar_oneThreeFour weight hpos hsum a1 a3 a4
  · -- pattern LLHLHL
    exact k4Slice_exists_lightStar_zeroThreeFive weight hpos hsum a0 a3 a5
  · -- pattern LLHLHH
    exact k4Slice_exists_path_zeroOne_three weight hpos hsum a0 a1
      (by linarith)
  · -- pattern LLHHLL
    rcases le_total (weight 4) (weight 5) with hmid | hmid
    · exact k4Slice_exists_path_zeroOne_four weight hpos hsum a0 a1
        (by linarith)
    · exact k4Slice_exists_path_zeroOne_five weight hpos hsum a0 a1
        (by linarith)
  · -- pattern LLHHLH
    exact k4Slice_exists_path_zeroOne_four weight hpos hsum a0 a1
      (by linarith)
  · -- pattern LLHHHL
    exact k4Slice_exists_path_zeroOne_five weight hpos hsum a0 a1
      (by linarith)
  · -- pattern LLHHHH
    exfalso
    linarith
  · -- pattern LHLLLL
    exact k4Slice_exists_lightStar_zeroTwoFour weight hpos hsum a0 a2 a4
  · -- pattern LHLLLH
    exact k4Slice_exists_lightStar_zeroTwoFour weight hpos hsum a0 a2 a4
  · -- pattern LHLLHL
    exact k4Slice_exists_lightStar_zeroThreeFive weight hpos hsum a0 a3 a5
  · -- pattern LHLLHH
    exact k4Slice_exists_path_twoThree_zero weight hpos hsum a2 a3
      (by linarith)
  · -- pattern LHLHLL
    exact k4Slice_exists_lightStar_zeroTwoFour weight hpos hsum a0 a2 a4
  · -- pattern LHLHLH
    exact k4Slice_exists_lightStar_zeroTwoFour weight hpos hsum a0 a2 a4
  · -- pattern LHLHHL
    rcases le_total (weight 1) (weight 3) with hfirst | hfirst
    · rcases le_total (weight 1) (weight 4) with hsecond | hsecond
      · exact k4Slice_exists_heavyStar_oneTwoFive_one weight hpos hsum a2 a5 (by linarith)
      · exact k4Slice_exists_heavyStar_zeroTwoFour_four weight hpos hsum a0 a2 (by linarith)
    · rcases le_total (weight 3) (weight 4) with hsecond | hsecond
      · exact k4Slice_exists_heavyStar_zeroThreeFive_three weight hpos hsum a0 a5 (by linarith)
      · exact k4Slice_exists_heavyStar_zeroTwoFour_four weight hpos hsum a0 a2 (by linarith)
  · -- pattern LHLHHH
    exfalso
    linarith
  · -- pattern LHHLLL
    exact k4Slice_exists_lightStar_zeroThreeFive weight hpos hsum a0 a3 a5
  · -- pattern LHHLLH
    rcases le_total (weight 1) (weight 2) with hfirst | hfirst
    · rcases le_total (weight 1) (weight 5) with hsecond | hsecond
      · exact k4Slice_exists_heavyStar_oneThreeFour_one weight hpos hsum a3 a4 (by linarith)
      · exact k4Slice_exists_heavyStar_zeroThreeFive_five weight hpos hsum a0 a3 (by linarith)
    · rcases le_total (weight 2) (weight 5) with hsecond | hsecond
      · exact k4Slice_exists_heavyStar_zeroTwoFour_two weight hpos hsum a0 a4 (by linarith)
      · exact k4Slice_exists_heavyStar_zeroThreeFive_five weight hpos hsum a0 a3 (by linarith)
  · -- pattern LHHLHL
    exact k4Slice_exists_lightStar_zeroThreeFive weight hpos hsum a0 a3 a5
  · -- pattern LHHLHH
    exfalso
    linarith
  · -- pattern LHHHLL
    exact k4Slice_exists_path_fourFive_zero weight hpos hsum a4 a5
      (by linarith)
  · -- pattern LHHHLH
    exfalso
    linarith
  · -- pattern LHHHHL
    exfalso
    linarith
  · -- pattern LHHHHH
    exfalso
    linarith
  · -- pattern HLLLLL
    exact k4Slice_exists_lightStar_oneTwoFive weight hpos hsum a1 a2 a5
  · -- pattern HLLLLH
    exact k4Slice_exists_lightStar_oneThreeFour weight hpos hsum a1 a3 a4
  · -- pattern HLLLHL
    exact k4Slice_exists_lightStar_oneTwoFive weight hpos hsum a1 a2 a5
  · -- pattern HLLLHH
    exact k4Slice_exists_path_twoThree_one weight hpos hsum a2 a3
      (by linarith)
  · -- pattern HLLHLL
    exact k4Slice_exists_lightStar_oneTwoFive weight hpos hsum a1 a2 a5
  · -- pattern HLLHLH
    rcases le_total (weight 0) (weight 3) with hfirst | hfirst
    · rcases le_total (weight 0) (weight 5) with hsecond | hsecond
      · exact k4Slice_exists_heavyStar_zeroTwoFour_zero weight hpos hsum a2 a4 (by linarith)
      · exact k4Slice_exists_heavyStar_oneTwoFive_five weight hpos hsum a1 a2 (by linarith)
    · rcases le_total (weight 3) (weight 5) with hsecond | hsecond
      · exact k4Slice_exists_heavyStar_oneThreeFour_three weight hpos hsum a1 a4 (by linarith)
      · exact k4Slice_exists_heavyStar_oneTwoFive_five weight hpos hsum a1 a2 (by linarith)
  · -- pattern HLLHHL
    exact k4Slice_exists_lightStar_oneTwoFive weight hpos hsum a1 a2 a5
  · -- pattern HLLHHH
    exfalso
    linarith
  · -- pattern HLHLLL
    exact k4Slice_exists_lightStar_oneThreeFour weight hpos hsum a1 a3 a4
  · -- pattern HLHLLH
    exact k4Slice_exists_lightStar_oneThreeFour weight hpos hsum a1 a3 a4
  · -- pattern HLHLHL
    rcases le_total (weight 0) (weight 2) with hfirst | hfirst
    · rcases le_total (weight 0) (weight 4) with hsecond | hsecond
      · exact k4Slice_exists_heavyStar_zeroThreeFive_zero weight hpos hsum a3 a5 (by linarith)
      · exact k4Slice_exists_heavyStar_oneThreeFour_four weight hpos hsum a1 a3 (by linarith)
    · rcases le_total (weight 2) (weight 4) with hsecond | hsecond
      · exact k4Slice_exists_heavyStar_oneTwoFive_two weight hpos hsum a1 a5 (by linarith)
      · exact k4Slice_exists_heavyStar_oneThreeFour_four weight hpos hsum a1 a3 (by linarith)
  · -- pattern HLHLHH
    exfalso
    linarith
  · -- pattern HLHHLL
    exact k4Slice_exists_path_fourFive_one weight hpos hsum a4 a5
      (by linarith)
  · -- pattern HLHHLH
    exfalso
    linarith
  · -- pattern HLHHHL
    exfalso
    linarith
  · -- pattern HLHHHH
    exfalso
    linarith
  · -- pattern HHLLLL
    rcases le_total (weight 4) (weight 5) with hmid | hmid
    · exact k4Slice_exists_path_twoThree_four weight hpos hsum a2 a3
        (by linarith)
    · exact k4Slice_exists_path_twoThree_five weight hpos hsum a2 a3
        (by linarith)
  · -- pattern HHLLLH
    exact k4Slice_exists_path_twoThree_four weight hpos hsum a2 a3
      (by linarith)
  · -- pattern HHLLHL
    exact k4Slice_exists_path_twoThree_five weight hpos hsum a2 a3
      (by linarith)
  · -- pattern HHLLHH
    exfalso
    linarith
  · -- pattern HHLHLL
    exact k4Slice_exists_path_fourFive_two weight hpos hsum a4 a5
      (by linarith)
  · -- pattern HHLHLH
    exfalso
    linarith
  · -- pattern HHLHHL
    exfalso
    linarith
  · -- pattern HHLHHH
    exfalso
    linarith
  · -- pattern HHHLLL
    exact k4Slice_exists_path_fourFive_three weight hpos hsum a4 a5
      (by linarith)
  · -- pattern HHHLLH
    exfalso
    linarith
  · -- pattern HHHLHL
    exfalso
    linarith
  · -- pattern HHHLHH
    exfalso
    linarith
  · -- pattern HHHHLL
    exfalso
    linarith
  · -- pattern HHHHLH
    exfalso
    linarith
  · -- pattern HHHHHL
    exfalso
    linarith
  · -- pattern HHHHHH
    exfalso
    linarith


/-! ## 7. The transport to every design on the six edge lines -/

/-- **PARSEVAL FIXES THE COEFFICIENTS.**  If `sum_e mu_e h_e h_e^T = 1` for the six `K4` edge
dyads, then every coefficient is one quarter.  The off-diagonal entries give `mu_0 = mu_1`,
`mu_2 = mu_3` and `mu_4 = mu_5`, and the diagonal entries give the three pair sums. -/
theorem k4Slice_coefficients_eq_quarter (mu : Fin 6 → ℝ)
    (hmu : ∑ edge, mu edge • atomMatrix (kFourEdgeVector edge) = 1) (edge : Fin 6) :
    mu edge = 1 / 4 := by
  have e00 : (∑ edge, mu edge • atomMatrix (kFourEdgeVector edge)) 0 0 = 1 := by
    rw [hmu]; exact Matrix.one_apply_eq 0
  have e11 : (∑ edge, mu edge • atomMatrix (kFourEdgeVector edge)) 1 1 = 1 := by
    rw [hmu]; exact Matrix.one_apply_eq 1
  have e22 : (∑ edge, mu edge • atomMatrix (kFourEdgeVector edge)) 2 2 = 1 := by
    rw [hmu]; exact Matrix.one_apply_eq 2
  have e01 : (∑ edge, mu edge • atomMatrix (kFourEdgeVector edge)) 0 1 = 0 := by
    rw [hmu]; exact Matrix.one_apply_ne (by decide)
  have e02 : (∑ edge, mu edge • atomMatrix (kFourEdgeVector edge)) 0 2 = 0 := by
    rw [hmu]; exact Matrix.one_apply_ne (by decide)
  have e12 : (∑ edge, mu edge • atomMatrix (kFourEdgeVector edge)) 1 2 = 0 := by
    rw [hmu]; exact Matrix.one_apply_ne (by decide)
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_six, atomMatrix,
    Matrix.vecMulVec_apply, k4Slice_edgeVector_zero, k4Slice_edgeVector_one,
    k4Slice_edgeVector_two, k4Slice_edgeVector_three, k4Slice_edgeVector_four,
    k4Slice_edgeVector_five] at e00 e11 e22 e01 e02 e12
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons] at e00 e11 e22 e01 e02 e12
  have q0 : mu 0 = 1 / 4 := by linarith
  have q1 : mu 1 = 1 / 4 := by linarith
  have q2 : mu 2 = 1 / 4 := by linarith
  have q3 : mu 3 = 1 / 4 := by linarith
  have q4 : mu 4 = 1 / 4 := by linarith
  have q5 : mu 5 = 1 / 4 := by linarith
  fin_cases edge
  exacts [q0, q1, q2, q3, q4, q5]

/-- **GTZ ON THE SIX EDGE LINES OF THE REGULAR TETRAHEDRON.**  Every weighted `(6, 3)` design
whose six atoms lie on the six lines of `Gtz.kFourEdgeVector` has a dominating triple.
Parseval fixes `t_e c_e^2 = 1/4`, so the design has the atom dyads of the slice design at its
own weights. -/
theorem exists_dominates_of_atoms_on_kFourEdgeLines (design : WeightedDesign 6 3)
    (hline : ∀ edge, ∃ scale : ℝ, design.atom edge = scale • kFourEdgeVector edge) :
    ∃ selected : Finset (Fin 6), selected.card = 3 ∧ Dominates design selected := by
  choose scale hscale using hline
  have hdyad : ∀ edge, atomMatrix (design.atom edge)
      = scale edge ^ 2 • atomMatrix (kFourEdgeVector edge) := by
    intro edge
    rw [hscale edge, atomMatrix_smul]
  have hmu : ∑ edge, (design.weight edge * scale edge ^ 2) • atomMatrix (kFourEdgeVector edge)
      = 1 := by
    rw [← design.isParseval]
    refine Finset.sum_congr rfl fun edge _ => ?_
    rw [hdyad edge, smul_smul]
  have hsame : ∀ edge, atomMatrix (design.atom edge)
      = atomMatrix (k4SliceAtom design.weight edge) := by
    intro edge
    have hw := design.weight_pos edge
    have hq := k4Slice_coefficients_eq_quarter _ hmu edge
    rw [hdyad edge, k4SliceAtom, atomMatrix_smul,
      k4SliceScale_sq design.weight design.weight_pos]
    congr 1
    rw [eq_div_iff (mul_pos (by norm_num) hw).ne']
    linarith
  obtain ⟨selected, hcard, hdom⟩ :=
    k4Slice_exists_dominating_tree design.weight design.weight_pos design.weight_sum_one
  refine ⟨selected, hcard, ?_⟩
  have hsub : subsetSum design selected
      = subsetSum (k4SliceDesign design.weight design.weight_pos design.weight_sum_one)
          selected :=
    Finset.sum_congr rfl fun edge _ => hsame edge
  unfold Dominates at hdom ⊢
  rw [hsub]
  exact hdom

end Gtz
