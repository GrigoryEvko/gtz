/-
# The merged rank at the ties of type A and type B

`Gtz.EqualPairMergedRank` is the one condition of the local theorems
`Gtz.typeA_local_domination` and `Gtz.typeB_local_domination`. This module proves it at each
type-A tie and at each type-B tie. The proof is scalar algebra in a frame of three atoms.

## The frame

The merge of the equal pair is a diamond. Its spine is `a_z`, and its two classes are
`{a_x, a_m}` and `{a_y, a_n}`. The frame is `a_z, a_x, a_y`, and the two coplanar triples give
`a_m = px a_x + qx a_z` and `a_n = py a_y + qy a_z`. Type A has `z = 1`, `x = 0`, and type B has
`z = 0`, `x = 1`. The two types have `m = 2`, `y = 4`, `n = 3`. The chart row `H 0` moves `a_n`,
and the chart row `H 1` moves `a_m`.

## The scalar core (section 1)

* `Gtz.FrameTight`: the six equations of one tight triple in the frame.
* `Gtz.FrameTight.swapX`, `Gtz.FrameTight.swapY`: two triples that are different in one atom
  of one class give one linear equation in one column of the chart rows.
* `Gtz.frameTight_py_sq`, `Gtz.frameTight_px_sq`: the squares of `py` and `px`.
* `Gtz.frameTight_ratio_ne_of_swapX`, `Gtz.frameTight_ratio_ne_of_swapY`: the ratio of the
  triple `{z, x, n}` is different from the ratios of `{m, n, y}` and `{x, m, y}`.
* `Gtz.frameTight_coefficients_eq_zero`: the seven forms have no common zero other than `0`.

## The frame of a design (sections 2 and 3)

* `Gtz.tripleBracket_smul_eq`, `Gtz.eq_zero_of_frame_combination`,
  `Gtz.exists_frame_coordinates`, `Gtz.exists_expansion_of_coplanar`,
  `Gtz.frame_relation_coordinates`: a frame of three vectors with a nonzero bracket.
* `Gtz.equalPairMergedWeight`, `Gtz.equalPairMergedCoeff`: the weights of the merge and the
  coefficients of its atoms in a gap.
* `Gtz.equalPair_kernel_relation`: the kernel equation of a tight triple without `a₅` is a
  linear relation between the five atoms of the merge.
* `Gtz.equalPair_mem_dotProduct_ne_zero`: each atom of such a triple has a nonzero product with
  each nonzero null vector of its gap.
* `Gtz.exists_frameTight_of_dominates`: the six equations of a dominating triple without `a₅`.

## The results (section 4)

* `Gtz.equalPairMergedRank_of_diamondFrame`: the merged rank from the frame and the seven
  dominating triples.
* `Gtz.equalPairMergedRank_of_typeA`, `Gtz.equalPairMergedRank_of_typeB`: the merged rank at
  each tie of the type.
* `Gtz.typeA_local_domination_unconditional`, `Gtz.typeB_local_domination_unconditional`: the
  two local theorems without the merged rank as a condition.
-/
import Mathlib
import Gtz.ClassLayer.EqualPairTieLocalTheorem

namespace Gtz

open Matrix

/-! ## 1. The scalar core -/

/-- **THE EQUATIONS OF ONE TIGHT TRIPLE IN THE FRAME.** The frame atoms are `a_z, a_x, a_y`, and
the two other atoms are `a_m = px a_x + qx a_z` and `a_n = py a_y + qy a_z`. The numbers
`nz, nx, ny, nm, nn` are the products of the five atoms with one null vector of the gap. The
numbers `kz, kx, km, ky, kn` are the coefficients of the atoms in the gap.

The rows `rowX` and `rowY` are the two expansions. The rows `kerX`, `kerY` and `kerZ` are the
frame coordinates of the kernel equation. The row `form` is the first-order form of the triple.
Its chart rows are `cz a_z + cx a_x + cy a_y` for `a_n` and `dz a_z + dx a_x + dy a_y` for
`a_m`. -/
structure FrameTight (px qx py qy cz cx cy dz dx dy kz kx km ky kn nz nx ny nm nn : ℝ) : Prop where
  rowX : nm = px * nx + qx * nz
  rowY : nn = py * ny + qy * nz
  kerX : kx * nx + px * (km * nm) = 0
  kerY : ky * ny + py * (kn * nn) = 0
  kerZ : kz * nz + qx * (km * nm) + qy * (kn * nn) = 0
  form : kn * nn * (cz * nz + cx * nx + cy * ny) + km * nm * (dz * nz + dx * nx + dy * ny) = 0

namespace FrameTight

variable {px qx py qy cz cx cy dz dx dy kz kx km ky kn nz nx ny nm nn : ℝ}
  {kx' km' ky' kn' nz' nx' ny' nm' nn' : ℝ}

/-- **THE SYMMETRY OF THE TWO CLASSES.** The six equations stay correct when `(x, m)` and
`(y, n)` interchange and the two chart rows interchange. -/
theorem symm (h : FrameTight px qx py qy cz cx cy dz dx dy kz kx km ky kn nz nx ny nm nn) :
    FrameTight py qy px qx dz dy dx cz cy cx kz ky kn kx km nz ny nx nn nm where
  rowX := h.rowY
  rowY := h.rowX
  kerX := h.kerY
  kerY := h.kerX
  kerZ := by linear_combination h.kerZ
  form := by linear_combination h.form

/-- If `nx ≠ 0` and `kx ≠ 0`, then `nm ≠ 0`. This comes from the row `kerX`. -/
theorem nm_ne_zero (h : FrameTight px qx py qy cz cx cy dz dx dy kz kx km ky kn nz nx ny nm nn)
    (hkx : kx ≠ 0) (hnx : nx ≠ 0) : nm ≠ 0 := by
  intro h0
  have h1 : kx * nx = 0 := by linear_combination h.kerX - px * km * h0
  exact mul_ne_zero hkx hnx h1

/-- If `ny ≠ 0` and `ky ≠ 0`, then `nn ≠ 0`. This comes from the row `kerY`. -/
theorem nn_ne_zero (h : FrameTight px qx py qy cz cx cy dz dx dy kz kx km ky kn nz nx ny nm nn)
    (hky : ky ≠ 0) (hny : ny ≠ 0) : nn ≠ 0 :=
  h.symm.nm_ne_zero hky hny

/-- **THE SPINE PRODUCT IS NOT ZERO WHEN `y` AND `n` ARE IN THE TRIPLE.** Let `ky > 0`, `kn > 0`
and `nn ≠ 0`. If `nz = 0`, the rows `rowY` and `kerY` give `(ky + py² kn) ny = 0`. Then `ny = 0`
and `nn = 0`. -/
theorem nz_ne_zero_of_pos
    (h : FrameTight px qx py qy cz cx cy dz dx dy kz kx km ky kn nz nx ny nm nn)
    (hky : 0 < ky) (hkn : 0 < kn) (hnn : nn ≠ 0) : nz ≠ 0 := by
  intro h0
  have e : (ky + py ^ 2 * kn) * ny = 0 := by
    linear_combination h.kerY - py * kn * h.rowY - py * kn * qy * h0
  have hpos : 0 < ky + py ^ 2 * kn :=
    add_pos_of_pos_of_nonneg hky (mul_nonneg (sq_nonneg py) hkn.le)
  have hny : ny = 0 := (mul_eq_zero.mp e).resolve_left hpos.ne'
  apply hnn
  rw [h.rowY, hny, h0]
  ring

/-- **THE `y` CHAIN, FIRST IDENTITY.** The rows `rowY` and `kerY` give the spine product `nz` as a
multiple of `kn nn`. -/
theorem chainSpine (h : FrameTight px qx py qy cz cx cy dz dx dy kz kx km ky kn nz nx ny nm nn) :
    qy * kn * ky * nz = (ky + py ^ 2 * kn) * (kn * nn) := by
  linear_combination (-(kn * ky)) * h.rowY - py * kn * h.kerY

/-- **THE `y` CHAIN, SECOND IDENTITY.** The rows `rowY`, `kerY` and `kerZ` give `km nm` as a
multiple of `kn nn`. The two factors use only `kz, ky, kn` and the frame numbers. -/
theorem chainRatio (h : FrameTight px qx py qy cz cx cy dz dx dy kz kx km ky kn nz nx ny nm nn) :
    qx * qy * kn * ky * (km * nm)
      = -(kz * (ky + py ^ 2 * kn) + qy ^ 2 * kn * ky) * (kn * nn) := by
  linear_combination (qy * kn * ky) * h.kerZ - kz * h.chainSpine

/-- **TWO TRIPLES WITH THE SAME `kz, ky, kn` HAVE THE SAME PROPORTIONS ON THE `y` CHAIN.** The
rows `kerY`, `rowY` and `kerZ` give `ny`, `nz` and `km nm` from `nn`. One factor `t` then
multiplies the four numbers of the first triple and gives those of the second triple. -/
theorem exists_scale (h : FrameTight px qx py qy cz cx cy dz dx dy kz kx km ky kn nz nx ny nm nn)
    (h' : FrameTight px qx py qy cz cx cy dz dx dy kz kx' km' ky kn nz' nx' ny' nm' nn')
    (hqx : qx ≠ 0) (hqy : qy ≠ 0) (hky : ky ≠ 0) (hnn : nn ≠ 0) :
    ∃ t : ℝ, nn' = t * nn ∧ ny' = t * ny ∧ nz' = t * nz ∧ km' * nm' = t * (km * nm) := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ, nn' = t * nn := ⟨nn' / nn, (div_mul_cancel₀ nn' hnn).symm⟩
  have hy : ny' = t * ny :=
    mul_left_cancel₀ hky (by linear_combination h'.kerY - t * h.kerY - py * kn * ht)
  have hz : nz' = t * nz :=
    mul_left_cancel₀ hqy (by linear_combination -h'.rowY + t * h.rowY + ht - py * hy)
  have hL : km' * nm' = t * (km * nm) :=
    mul_left_cancel₀ hqx
      (by linear_combination h'.kerZ - t * h.kerZ - kz * hz - qy * kn * ht)
  exact ⟨t, ht, hy, hz, hL⟩

/-- **TWO TRIPLES THAT ARE DIFFERENT IN THE CLASS OF `x`.** Two triples have the same
`kz, ky, kn` and different `kx`. Their forms are then different only in the `x` column, and
`kn nn cx + km nm dx = 0`. -/
theorem swapX (h : FrameTight px qx py qy cz cx cy dz dx dy kz kx km ky kn nz nx ny nm nn)
    (h' : FrameTight px qx py qy cz cx cy dz dx dy kz kx' km' ky kn nz' nx' ny' nm' nn')
    (hpx : px ≠ 0) (hqx : qx ≠ 0) (hqy : qy ≠ 0) (hky : ky ≠ 0) (hne : kx ≠ kx')
    (hnn : nn ≠ 0) (hnn' : nn' ≠ 0) (hL : km * nm ≠ 0) :
    kn * nn * cx + km * nm * dx = 0 := by
  obtain ⟨t, ht, hy, hz, hLt⟩ := h.exists_scale h' hqx hqy hky hnn
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact hnn' (by rw [ht, zero_mul])
  have hF' := h'.form
  have hX' := h'.kerX
  rw [hLt] at hF' hX'
  rw [ht, hy, hz] at hF'
  have key : t * ((kn * nn * cx + km * nm * dx) * (nx' - t * nx)) = 0 := by
    linear_combination hF' - t ^ 2 * h.form
  have hx : nx' - t * nx ≠ 0 := by
    intro h0
    have e : t * ((kx' - kx) * nx) = 0 := by
      linear_combination hX' - t * h.kerX - kx' * h0
    have hnx : nx = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_left ht0)).resolve_left
        (sub_ne_zero.mpr (Ne.symm hne))
    have hpL : px * (km * nm) = 0 := by linear_combination h.kerX - kx * hnx
    exact mul_ne_zero hpx hL hpL
  exact (mul_eq_zero.mp ((mul_eq_zero.mp key).resolve_left ht0)).resolve_right hx

/-- **TWO TRIPLES THAT ARE DIFFERENT IN THE CLASS OF `y`.** Two triples have the same
`kz, kx, km` and different `ky`. Then `kn nn cy + km nm dy = 0`. This is
`Gtz.FrameTight.swapX` after the symmetry of the two classes. -/
theorem swapY (h : FrameTight px qx py qy cz cx cy dz dx dy kz kx km ky kn nz nx ny nm nn)
    (h' : FrameTight px qx py qy cz cx cy dz dx dy kz kx km ky' kn' nz' nx' ny' nm' nn')
    (hpy : py ≠ 0) (hqx : qx ≠ 0) (hqy : qy ≠ 0) (hkx : kx ≠ 0) (hne : ky ≠ ky')
    (hnm : nm ≠ 0) (hnm' : nm' ≠ 0) (hMu : kn * nn ≠ 0) :
    kn * nn * cy + km * nm * dy = 0 := by
  have hs := h.symm.swapX h'.symm hpy hqy hqx hkx hne hnm hnm' hMu
  linear_combination hs

end FrameTight

/-- **THE SQUARE OF `py`.** The triples `{z, x, n}` and `{z, x, y}` have the same `kz, kx, km`.
They have the same proportions on the `x` chain, and their two `y` chains then give
`py² (1 - wn) wn = (1 - wy) wy`. -/
theorem frameTight_py_sq {px qx py qy cz cx cy dz dx dy kz kx km wy wn : ℝ}
    {nz nx ny nm nn nz' nx' ny' nm' nn' : ℝ}
    (h : FrameTight px qx py qy cz cx cy dz dx dy kz kx km (-wy) (1 - wn) nz nx ny nm nn)
    (h' : FrameTight px qx py qy cz cx cy dz dx dy kz kx km (1 - wy) (-wn) nz' nx' ny' nm' nn')
    (hqx : qx ≠ 0) (hqy : qy ≠ 0) (hkx : kx ≠ 0) (hnm : nm ≠ 0) (hnm' : nm' ≠ 0)
    (hMu : (1 - wn) * nn ≠ 0) :
    py ^ 2 * ((1 - wn) * wn) = (1 - wy) * wy := by
  obtain ⟨t, ht, -, hz, hMut⟩ := h.symm.exists_scale h'.symm hqy hqx hkx hnm
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact hnm' (by rw [ht, zero_mul])
  have E1 := h.chainSpine
  have E3 := h'.chainSpine
  rw [hz, hMut] at E3
  have key : t * ((1 - wn) * nn) * (py ^ 2 * ((1 - wn) * wn) - (1 - wy) * wy) = 0 := by
    linear_combination (1 - wn) * wy * E3 - wn * (1 - wy) * t * E1
  exact sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_left (mul_ne_zero ht0 hMu))

/-- **THE SQUARE OF `px`.** The triples `{z, x, n}` and `{z, m, n}` have the same `kz, ky, kn`.
Then `px² (1 - wm) wm = (1 - wx) wx`. This is `Gtz.frameTight_py_sq` after the symmetry of the
two classes. -/
theorem frameTight_px_sq {px qx py qy cz cx cy dz dx dy kz ky kn wx wm : ℝ}
    {nz nx ny nm nn nz' nx' ny' nm' nn' : ℝ}
    (h : FrameTight px qx py qy cz cx cy dz dx dy kz (1 - wx) (-wm) ky kn nz nx ny nm nn)
    (h' : FrameTight px qx py qy cz cx cy dz dx dy kz (-wx) (1 - wm) ky kn nz' nx' ny' nm' nn')
    (hqx : qx ≠ 0) (hqy : qy ≠ 0) (hky : ky ≠ 0) (hnn : nn ≠ 0) (hnn' : nn' ≠ 0)
    (hL' : (1 - wm) * nm' ≠ 0) :
    px ^ 2 * ((1 - wm) * wm) = (1 - wx) * wx :=
  frameTight_py_sq h'.symm h.symm hqy hqx hky hnn' hnn hL'

/-- **THE RATIOS OF `{z, x, n}` AND `{m, n, y}` ARE DIFFERENT.** The `y` chains of the two triples
give their ratios `km nm : kn nn`. With the square of `py` and the weight sum one, the difference
of the two ratios is a nonzero multiple of `(1 - wy) wy (wx + wm)`. -/
theorem frameTight_ratio_ne_of_swapX {px qx py qy cz cx cy dz dx dy wz wx wm wy wn : ℝ}
    {kx km kx' km' nz nx ny nm nn nz' nx' ny' nm' nn' : ℝ}
    (h : FrameTight px qx py qy cz cx cy dz dx dy (1 - wz) kx km (-wy) (1 - wn) nz nx ny nm nn)
    (h' : FrameTight px qx py qy cz cx cy dz dx dy (-wz) kx' km' (1 - wy) (1 - wn)
      nz' nx' ny' nm' nn')
    (hQY : py ^ 2 * ((1 - wn) * wn) = (1 - wy) * wy)
    (hsum : wz + wx + wm + wy + wn = 1) (hwx : 0 < wx) (hwm : 0 < wm) (hwy : 0 < wy)
    (hwy1 : wy < 1) (hMu : (1 - wn) * nn ≠ 0) (hMu' : (1 - wn) * nn' ≠ 0) :
    km * nm * ((1 - wn) * nn') - km' * nm' * ((1 - wn) * nn) ≠ 0 := by
  intro h0
  have E1 := h.chainRatio
  have EB := h'.chainRatio
  have key : (1 - wn) * nn * ((1 - wn) * nn') * ((1 - wy) * wy * (wx + wm)) = 0 := by
    linear_combination (wn * qx * qy * (1 - wn) * wy * (1 - wy)) * h0
      + (wn * (1 - wy) * ((1 - wn) * nn')) * E1 + (wn * wy * ((1 - wn) * nn)) * EB
      + ((1 - wn) * nn * ((1 - wn) * nn') * (1 - wy) * wy) * hsum
      - ((1 - wn) * nn * ((1 - wn) * nn') * (1 - wy - wz)) * hQY
  have hpos : 0 < (1 - wy) * wy * (wx + wm) :=
    mul_pos (mul_pos (by linarith) hwy) (by linarith)
  exact mul_ne_zero (mul_ne_zero hMu hMu') hpos.ne' key

/-- **THE RATIOS OF `{z, x, n}` AND `{x, m, y}` ARE DIFFERENT.** The `x` chains of the two triples
give their ratios `kn nn : km nm`. With the square of `px` and the weight sum one, the difference
of the two ratios is a nonzero multiple of `(1 - wx) (wy + wn)`. -/
theorem frameTight_ratio_ne_of_swapY {px qx py qy cz cx cy dz dx dy wz wx wm wy wn : ℝ}
    {ky kn ky' kn' nz nx ny nm nn nz' nx' ny' nm' nn' : ℝ}
    (h : FrameTight px qx py qy cz cx cy dz dx dy (1 - wz) (1 - wx) (-wm) ky kn nz nx ny nm nn)
    (h' : FrameTight px qx py qy cz cx cy dz dx dy (-wz) (1 - wx) (1 - wm) ky' kn'
      nz' nx' ny' nm' nn')
    (hQX : px ^ 2 * ((1 - wm) * wm) = (1 - wx) * wx)
    (hsum : wz + wx + wm + wy + wn = 1) (hwy : 0 < wy) (hwn : 0 < wn) (hwx1 : wx < 1)
    (hL : -wm * nm ≠ 0) (hL' : (1 - wm) * nm' ≠ 0) :
    -wm * nm * (kn' * nn') - (1 - wm) * nm' * (kn * nn) ≠ 0 := by
  intro h0
  have E1 := h.symm.chainRatio
  have EC := h'.symm.chainRatio
  have key : -wm * nm * ((1 - wm) * nm') * ((1 - wx) * (wy + wn)) = 0 := by
    linear_combination (-wm * nm * ((1 - wm) * nm') * (1 - wx)) * hsum
      + (-wm * nm * ((1 - wm) * nm')) * hQX
      - (qy * qx * (1 - wx) * wm * (1 - wm)) * h0
      + ((1 - wm) * ((1 - wm) * nm')) * E1 + (wm * (-wm * nm)) * EC
  have hpos : 0 < (1 - wx) * (wy + wn) := mul_pos (by linarith) (by linarith)
  exact mul_ne_zero (mul_ne_zero hL hL') hpos.ne' key

/-- **THE SCALAR CORE OF THE MERGED RANK.** The seven triples `{z, x, n}`, `{z, m, n}`,
`{z, x, y}`, `{m, n, y}`, `{x, n, y}`, `{x, m, y}` and `{x, m, n}` are tight, with the weights
`wz, wx, wm, wy, wn` of sum one. If the seven forms are zero at the chart rows
`cz a_z + cx a_x + cy a_y` and `dz a_z + dx a_x + dy a_y`, the six coefficients are zero. -/
theorem frameTight_coefficients_eq_zero {px qx py qy cz cx cy dz dx dy wz wx wm wy wn : ℝ}
    {zA1 xA1 yA1 mA1 nA1 zA2 xA2 yA2 mA2 nA2 zA3 xA3 yA3 mA3 nA3 : ℝ}
    {zB1 xB1 yB1 mB1 nB1 zB2 xB2 yB2 mB2 nB2 : ℝ}
    {zC1 xC1 yC1 mC1 nC1 zC2 xC2 yC2 mC2 nC2 : ℝ}
    (hwz : 0 < wz) (hwx : 0 < wx) (hwm : 0 < wm) (hwy : 0 < wy) (hwn : 0 < wn)
    (hsum : wz + wx + wm + wy + wn = 1)
    (hpx : px ≠ 0) (hqx : qx ≠ 0) (hpy : py ≠ 0) (hqy : qy ≠ 0)
    (hA1 : FrameTight px qx py qy cz cx cy dz dx dy (1 - wz) (1 - wx) (-wm) (-wy) (1 - wn)
      zA1 xA1 yA1 mA1 nA1)
    (hA2 : FrameTight px qx py qy cz cx cy dz dx dy (1 - wz) (-wx) (1 - wm) (-wy) (1 - wn)
      zA2 xA2 yA2 mA2 nA2)
    (hA3 : FrameTight px qx py qy cz cx cy dz dx dy (1 - wz) (1 - wx) (-wm) (1 - wy) (-wn)
      zA3 xA3 yA3 mA3 nA3)
    (hB1 : FrameTight px qx py qy cz cx cy dz dx dy (-wz) (-wx) (1 - wm) (1 - wy) (1 - wn)
      zB1 xB1 yB1 mB1 nB1)
    (hB2 : FrameTight px qx py qy cz cx cy dz dx dy (-wz) (1 - wx) (-wm) (1 - wy) (1 - wn)
      zB2 xB2 yB2 mB2 nB2)
    (hC1 : FrameTight px qx py qy cz cx cy dz dx dy (-wz) (1 - wx) (1 - wm) (1 - wy) (-wn)
      zC1 xC1 yC1 mC1 nC1)
    (hC2 : FrameTight px qx py qy cz cx cy dz dx dy (-wz) (1 - wx) (1 - wm) (-wy) (1 - wn)
      zC2 xC2 yC2 mC2 nC2)
    (hzA1 : zA1 ≠ 0) (hxA1 : xA1 ≠ 0) (hnA1 : nA1 ≠ 0) (hmA2 : mA2 ≠ 0) (hnA2 : nA2 ≠ 0)
    (hxA3 : xA3 ≠ 0) (hmB1 : mB1 ≠ 0) (hnB1 : nB1 ≠ 0) (hnB2 : nB2 ≠ 0)
    (hmC1 : mC1 ≠ 0) (hyC1 : yC1 ≠ 0) (hmC2 : mC2 ≠ 0) :
    cz = 0 ∧ cx = 0 ∧ cy = 0 ∧ dz = 0 ∧ dx = 0 ∧ dy = 0 := by
  have hsx : 1 - wx ≠ 0 := by linarith
  have hsm : 1 - wm ≠ 0 := by linarith
  have hsy : 1 - wy ≠ 0 := by linarith
  have hsn : 1 - wn ≠ 0 := by linarith
  have hnwm : -wm ≠ 0 := by linarith
  have hnwy : -wy ≠ 0 := by linarith
  have hnwn : -wn ≠ 0 := by linarith
  have hmA1 : mA1 ≠ 0 := hA1.nm_ne_zero hsx hxA1
  have hmA3 : mA3 ≠ 0 := hA3.nm_ne_zero hsx hxA3
  have hnC1 : nC1 ≠ 0 := hC1.nn_ne_zero hsy hyC1
  have hMuA1 : (1 - wn) * nA1 ≠ 0 := mul_ne_zero hsn hnA1
  have hLA1 : -wm * mA1 ≠ 0 := mul_ne_zero hnwm hmA1
  have hMuB1 : (1 - wn) * nB1 ≠ 0 := mul_ne_zero hsn hnB1
  have hLB1 : (1 - wm) * mB1 ≠ 0 := mul_ne_zero hsm hmB1
  have hMuC1 : -wn * nC1 ≠ 0 := mul_ne_zero hnwn hnC1
  have hLC1 : (1 - wm) * mC1 ≠ 0 := mul_ne_zero hsm hmC1
  have hQY := frameTight_py_sq hA1 hA3 hqx hqy hsx hmA1 hmA3 hMuA1
  have hQX := frameTight_px_sq hA1 hA2 hqx hqy hnwy hnA1 hnA2 (mul_ne_zero hsm hmA2)
  have s1 : (1 - wn) * nA1 * cx + -wm * mA1 * dx = 0 :=
    hA1.swapX hA2 hpx hqx hqy hnwy (by linarith) hnA1 hnA2 hLA1
  have s2 : (1 - wn) * nA1 * cy + -wm * mA1 * dy = 0 :=
    hA1.swapY hA3 hpy hqx hqy hsx (by linarith) hmA1 hmA3 hMuA1
  have s3 : (1 - wn) * nA1 * cz + -wm * mA1 * dz = 0 := by
    have e : zA1 * ((1 - wn) * nA1 * cz + -wm * mA1 * dz) = 0 := by
      linear_combination hA1.form - xA1 * s1 - yA1 * s2
    exact (mul_eq_zero.mp e).resolve_left hzA1
  have s4 : (1 - wn) * nB1 * cx + (1 - wm) * mB1 * dx = 0 :=
    hB1.swapX hB2 hpx hqx hqy hsy (by linarith) hnB1 hnB2 hLB1
  have s5 : -wn * nC1 * cy + (1 - wm) * mC1 * dy = 0 :=
    hC1.swapY hC2 hpy hqx hqy hsx (by linarith) hmC1 hmC2 hMuC1
  have d1 := frameTight_ratio_ne_of_swapX hA1 hB1 hQY hsum hwx hwm hwy (by linarith) hMuA1 hMuB1
  have d2 := frameTight_ratio_ne_of_swapY hA1 hC1 hQX hsum hwy hwn (by linarith) hLA1 hLC1
  have hdx : dx = 0 := by
    have e : (-wm * mA1 * ((1 - wn) * nB1) - (1 - wm) * mB1 * ((1 - wn) * nA1)) * dx = 0 := by
      linear_combination ((1 - wn) * nB1) * s1 - ((1 - wn) * nA1) * s4
    exact (mul_eq_zero.mp e).resolve_left d1
  have hcx : cx = 0 := by
    have e : (1 - wn) * nA1 * cx = 0 := by linear_combination s1 - (-wm * mA1) * hdx
    exact (mul_eq_zero.mp e).resolve_left hMuA1
  have hdy : dy = 0 := by
    have e : (-wm * mA1 * (-wn * nC1) - (1 - wm) * mC1 * ((1 - wn) * nA1)) * dy = 0 := by
      linear_combination (-wn * nC1) * s2 - ((1 - wn) * nA1) * s5
    exact (mul_eq_zero.mp e).resolve_left d2
  have hcy : cy = 0 := by
    have e : (1 - wn) * nA1 * cy = 0 := by linear_combination s2 - (-wm * mA1) * hdy
    exact (mul_eq_zero.mp e).resolve_left hMuA1
  have hzB1 : zB1 ≠ 0 := hB1.nz_ne_zero_of_pos (by linarith) (by linarith) hnB1
  have s6 : (1 - wn) * nB1 * cz + (1 - wm) * mB1 * dz = 0 := by
    have e : zB1 * ((1 - wn) * nB1 * cz + (1 - wm) * mB1 * dz) = 0 := by
      linear_combination hB1.form - ((1 - wn) * nB1 * xB1) * hcx - ((1 - wn) * nB1 * yB1) * hcy
        - ((1 - wm) * mB1 * xB1) * hdx - ((1 - wm) * mB1 * yB1) * hdy
    exact (mul_eq_zero.mp e).resolve_left hzB1
  have hdz : dz = 0 := by
    have e : (-wm * mA1 * ((1 - wn) * nB1) - (1 - wm) * mB1 * ((1 - wn) * nA1)) * dz = 0 := by
      linear_combination ((1 - wn) * nB1) * s3 - ((1 - wn) * nA1) * s6
    exact (mul_eq_zero.mp e).resolve_left d1
  have hcz : cz = 0 := by
    have e : (1 - wn) * nA1 * cz = 0 := by linear_combination s3 - (-wm * mA1) * hdz
    exact (mul_eq_zero.mp e).resolve_left hMuA1
  exact ⟨hcz, hcx, hcy, hdz, hdx, hdy⟩

/-! ## 2. A frame of three vectors -/

/-- **THE CRAMER IDENTITY IN DIMENSION THREE.** For all `a`, `b`, `c`, `v`,
`[a b c] v = [v b c] a + [a v c] b + [a b v] c`. -/
theorem tripleBracket_smul_eq (a b c v : Fin 3 → ℝ) :
    tripleBracket a b c • v
      = tripleBracket v b c • a + tripleBracket a v c • b + tripleBracket a b v • c := by
  funext i
  fin_cases i <;> simp [tripleBracket_eq] <;> ring

/-- **A ZERO COMBINATION OF A FRAME HAS ZERO COEFFICIENTS.** Let `[a b c] ≠ 0`. If
`A a + B b + C c = 0`, then `A = B = C = 0`. Each coefficient times the bracket is a bracket of
the combination. -/
theorem eq_zero_of_frame_combination {a b c : Fin 3 → ℝ} (hdet : tripleBracket a b c ≠ 0)
    {A B C : ℝ} (h : A • a + B • b + C • c = 0) : A = 0 ∧ B = 0 ∧ C = 0 := by
  have e0 := congrFun h 0
  have e1 := congrFun h 1
  have e2 := congrFun h 2
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at e0 e1 e2
  have hA : A * tripleBracket a b c = 0 := by
    rw [tripleBracket_eq]
    linear_combination (b 1 * c 2 - b 2 * c 1) * e0 - (b 0 * c 2 - b 2 * c 0) * e1
      + (b 0 * c 1 - b 1 * c 0) * e2
  have hB : B * tripleBracket a b c = 0 := by
    rw [tripleBracket_eq]
    linear_combination -(a 1 * c 2 - a 2 * c 1) * e0 + (a 0 * c 2 - a 2 * c 0) * e1
      - (a 0 * c 1 - a 1 * c 0) * e2
  have hC : C * tripleBracket a b c = 0 := by
    rw [tripleBracket_eq]
    linear_combination (a 1 * b 2 - a 2 * b 1) * e0 - (a 0 * b 2 - a 2 * b 0) * e1
      + (a 0 * b 1 - a 1 * b 0) * e2
  exact ⟨(mul_eq_zero.mp hA).resolve_right hdet, (mul_eq_zero.mp hB).resolve_right hdet,
    (mul_eq_zero.mp hC).resolve_right hdet⟩

/-- **THE COORDINATES OF A VECTOR IN A FRAME.** Let `[a b c] ≠ 0`. Each vector is a combination
of `a`, `b` and `c`. The Cramer identity gives the coefficients. -/
theorem exists_frame_coordinates {a b c : Fin 3 → ℝ} (hdet : tripleBracket a b c ≠ 0)
    (v : Fin 3 → ℝ) : ∃ A B C : ℝ, v = A • a + B • b + C • c := by
  refine ⟨tripleBracket v b c / tripleBracket a b c, tripleBracket a v c / tripleBracket a b c,
    tripleBracket a b v / tripleBracket a b c, ?_⟩
  calc v = (tripleBracket a b c)⁻¹ • (tripleBracket a b c • v) := by
        rw [smul_smul, inv_mul_cancel₀ hdet, one_smul]
    _ = _ := by
        rw [tripleBracket_smul_eq, smul_add, smul_add, smul_smul, smul_smul, smul_smul]
        simp only [div_eq_inv_mul]

/-- **THE EXPANSION OF A VECTOR IN THE PLANE OF TWO FRAME VECTORS.** Let `[a b c] ≠ 0` and
`[a b v] = 0`, with `[a v c] ≠ 0` and `[v b c] ≠ 0`. Then `v = p b + q a` with `p ≠ 0` and
`q ≠ 0`. -/
theorem exists_expansion_of_coplanar {a b c v : Fin 3 → ℝ} (hdet : tripleBracket a b c ≠ 0)
    (h0 : tripleBracket a b v = 0) (hp : tripleBracket a v c ≠ 0)
    (hq : tripleBracket v b c ≠ 0) : ∃ p q : ℝ, p ≠ 0 ∧ q ≠ 0 ∧ v = p • b + q • a := by
  refine ⟨tripleBracket a v c / tripleBracket a b c, tripleBracket v b c / tripleBracket a b c,
    div_ne_zero hp hdet, div_ne_zero hq hdet, ?_⟩
  calc v = (tripleBracket a b c)⁻¹ • (tripleBracket a b c • v) := by
        rw [smul_smul, inv_mul_cancel₀ hdet, one_smul]
    _ = _ := by
        rw [tripleBracket_smul_eq, h0, zero_smul, add_zero, smul_add, smul_smul, smul_smul,
          add_comm]
        simp only [div_eq_inv_mul]

/-- **THE FRAME COORDINATES OF A RELATION BETWEEN FIVE VECTORS.** Let `[a_z a_x a_y] ≠ 0`,
`a_m = px a_x + qx a_z` and `a_n = py a_y + qy a_z`. A relation
`rz a_z + rx a_x + rm a_m + ry a_y + rn a_n = 0` gives `rx + px rm = 0`, `ry + py rn = 0` and
`rz + qx rm + qy rn = 0`. -/
theorem frame_relation_coordinates {az ax ay am an : Fin 3 → ℝ} {px qx py qy : ℝ}
    (hframe : tripleBracket az ax ay ≠ 0) (hm : am = px • ax + qx • az)
    (hn : an = py • ay + qy • az) {rz rx rm ry rn : ℝ}
    (hrel : rz • az + rx • ax + rm • am + ry • ay + rn • an = 0) :
    rx + px * rm = 0 ∧ ry + py * rn = 0 ∧ rz + qx * rm + qy * rn = 0 := by
  subst hm hn
  have h : (rz + qx * rm + qy * rn) • az + (rx + px * rm) • ax + (ry + py * rn) • ay = 0 := by
    rw [← hrel]
    module
  obtain ⟨hA, hB, hC⟩ := eq_zero_of_frame_combination hframe h
  exact ⟨hB, hC, hA⟩

/-! ## 3. The frame equations of a tight triple -/

/-- **THE WEIGHTS OF THE MERGE.** The atom `a₀` has the weight `t₀ + t₅`, and each other atom
keeps its weight. -/
noncomputable def equalPairMergedWeight (D : WeightedDesign 6 3) (c : Fin 6) : ℝ :=
  if c = 0 then D.weight 0 + D.weight 5 else D.weight c

/-- The merged weight of `a₀` is `t₀ + t₅`. -/
theorem equalPairMergedWeight_zero (D : WeightedDesign 6 3) :
    equalPairMergedWeight D 0 = D.weight 0 + D.weight 5 :=
  ite_eq_left rfl

/-- The merged weight of an atom other than `a₀` is its weight. -/
theorem equalPairMergedWeight_of_ne (D : WeightedDesign 6 3) {c : Fin 6} (hc : c ≠ 0) :
    equalPairMergedWeight D c = D.weight c :=
  ite_eq_right hc

/-- Each merged weight is positive. -/
theorem equalPairMergedWeight_pos (D : WeightedDesign 6 3) (c : Fin 6) :
    0 < equalPairMergedWeight D c := by
  unfold equalPairMergedWeight
  split_ifs
  · linarith [D.weight_pos 0, D.weight_pos 5]
  · exact D.weight_pos c

/-- The merged weights of the five atoms `a₀, …, a₄` have the sum one. -/
theorem equalPairMergedWeight_sum (D : WeightedDesign 6 3) :
    equalPairMergedWeight D 0 + equalPairMergedWeight D 1 + equalPairMergedWeight D 2
      + equalPairMergedWeight D 3 + equalPairMergedWeight D 4 = 1 := by
  have h := D.weight_sum_one
  rw [Fin.sum_univ_six] at h
  rw [equalPairMergedWeight_zero, equalPairMergedWeight_of_ne D (by decide : (1 : Fin 6) ≠ 0),
    equalPairMergedWeight_of_ne D (by decide : (2 : Fin 6) ≠ 0),
    equalPairMergedWeight_of_ne D (by decide : (3 : Fin 6) ≠ 0),
    equalPairMergedWeight_of_ne D (by decide : (4 : Fin 6) ≠ 0)]
  linarith

/-- **THE COEFFICIENT OF AN ATOM OF THE MERGE IN THE GAP OF A TRIPLE.** It is `1 - w_c` for an
atom in `C`, and `-w_c` for an atom that is not in `C`. The weight `w_c` is the merged weight. -/
noncomputable def equalPairMergedCoeff (D : WeightedDesign 6 3) (C : Finset (Fin 6))
    (c : Fin 6) : ℝ :=
  (if c ∈ C then 1 else 0) - equalPairMergedWeight D c

/-- For an atom other than `a₀`, the merged coefficient is the coefficient of the design. -/
theorem equalPairMergedCoeff_of_ne (D : WeightedDesign 6 3) (C : Finset (Fin 6)) {c : Fin 6}
    (hc : c ≠ 0) : equalPairMergedCoeff D C c = typeDGapCoeff D C c := by
  rw [equalPairMergedCoeff, typeDGapCoeff, equalPairMergedWeight_of_ne D hc]

/-- For a triple without `a₅`, the merged coefficient of `a₀` is the sum of the coefficients
of `a₀` and `a₅` in the design. -/
theorem equalPairMergedCoeff_zero (D : WeightedDesign 6 3) {C : Finset (Fin 6)} (h5 : 5 ∉ C) :
    equalPairMergedCoeff D C 0 = typeDGapCoeff D C 0 + typeDGapCoeff D C 5 := by
  rw [equalPairMergedCoeff, typeDGapCoeff, typeDGapCoeff, equalPairMergedWeight_zero,
    ite_eq_right h5]
  ring

/-- The merged coefficient of an atom in the triple is `1 - w_c`. -/
theorem equalPairMergedCoeff_of_mem (D : WeightedDesign 6 3) {C : Finset (Fin 6)} {c : Fin 6}
    (hc : c ∈ C) : equalPairMergedCoeff D C c = 1 - equalPairMergedWeight D c := by
  rw [equalPairMergedCoeff, ite_eq_left hc]

/-- The merged coefficient of an atom that is not in the triple is `-w_c`. -/
theorem equalPairMergedCoeff_of_notMem (D : WeightedDesign 6 3) {C : Finset (Fin 6)} {c : Fin 6}
    (hc : c ∉ C) : equalPairMergedCoeff D C c = -equalPairMergedWeight D c := by
  rw [equalPairMergedCoeff, ite_eq_right hc, zero_sub]

/-- **THE KERNEL EQUATION IS A RELATION BETWEEN THE ATOMS OF THE MERGE.** Let `a₅ = a₀`, let
`C` be a triple without `a₅`, and let `n` be a null vector of its gap. The gap is
`Σ_c κ_c a_c a_cᵀ`. Its product with `n` gives `Σ_c κ_c (a_c ⬝ n) a_c = 0`. The two terms of the
pair make one term with the merged coefficient. -/
theorem equalPair_kernel_relation (D : WeightedDesign 6 3) (hpair : D.atom 5 = D.atom 0)
    {C : Finset (Fin 6)} (h5 : 5 ∉ C) {n : Fin 3 → ℝ} (hnull : (subsetSum D C - 1) *ᵥ n = 0) :
    (equalPairMergedCoeff D C 0 * (D.atom 0 ⬝ᵥ n)) • D.atom 0
      + (equalPairMergedCoeff D C 1 * (D.atom 1 ⬝ᵥ n)) • D.atom 1
      + (equalPairMergedCoeff D C 2 * (D.atom 2 ⬝ᵥ n)) • D.atom 2
      + (equalPairMergedCoeff D C 3 * (D.atom 3 ⬝ᵥ n)) • D.atom 3
      + (equalPairMergedCoeff D C 4 * (D.atom 4 ⬝ᵥ n)) • D.atom 4 = 0 := by
  have hgap : ∑ c, typeDGapCoeff D C c • atomMatrix (D.atom c) = subsetSum D C - 1 := by
    have h := typeDChartGap_zero D C
    simpa only [typeDChartGap, typeDChartRow, typeDLightInc_zero, Pi.zero_apply, add_zero] using h
  rw [← hgap, Matrix.sum_mulVec] at hnull
  simp only [Matrix.smul_mulVec, atomMatrix_mulVec_eq_smul] at hnull
  rw [Fin.sum_univ_six, hpair] at hnull
  rw [equalPairMergedCoeff_zero D h5, equalPairMergedCoeff_of_ne D C (by decide : (1 : Fin 6) ≠ 0),
    equalPairMergedCoeff_of_ne D C (by decide : (2 : Fin 6) ≠ 0),
    equalPairMergedCoeff_of_ne D C (by decide : (3 : Fin 6) ≠ 0),
    equalPairMergedCoeff_of_ne D C (by decide : (4 : Fin 6) ≠ 0), ← hnull]
  module

/-- **EACH ATOM OF A TIGHT TRIPLE WITHOUT `a₅` HAS A NONZERO PRODUCT WITH ITS NULL VECTOR.** At
an equal-pair tie, let `C` be a triple without `a₅`, and let `c` be in `C`. Let `n ≠ 0` be a null
vector of the gap of `C`. Then `a_c ⬝ n ≠ 0`. The two other labels of `C` are not the pair
`{0, 5}`. -/
theorem equalPair_mem_dotProduct_ne_zero (D : WeightedDesign 6 3) (htie : IsTie D)
    (hpair : D.atom 5 = D.atom 0) {C : Finset (Fin 6)} (hC : C.card = 3) (h5 : 5 ∉ C)
    {c : Fin 6} (hc : c ∈ C) {n : Fin 3 → ℝ} (hn : n ≠ 0)
    (hnull : (subsetSum D C - 1) *ᵥ n = 0) : D.atom c ⬝ᵥ n ≠ 0 := by
  have herase : (C.erase c).card = 2 := by rw [Finset.card_erase_of_mem hc, hC]
  obtain ⟨y, z, hyz, hyzC⟩ := Finset.card_eq_two.mp herase
  have hy : y ∈ C.erase c := by
    rw [hyzC]
    exact Finset.mem_insert_self _ _
  have hz : z ∈ C.erase c := by
    rw [hyzC]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hyc : y ≠ c := Finset.ne_of_mem_erase hy
  have hzc : z ≠ c := Finset.ne_of_mem_erase hz
  have hy5 : y ≠ 5 := fun h => h5 (h ▸ Finset.mem_of_mem_erase hy)
  have hz5 : z ≠ 5 := fun h => h5 (h ▸ Finset.mem_of_mem_erase hz)
  have hCeq : C = {c, y, z} := by rw [← hyzC, Finset.insert_erase hc]
  rw [hCeq] at hnull
  refine equalPair_atom_dotProduct_ne_zero D htie hpair (Ne.symm hyc) (Ne.symm hzc) hyz ?_ hn
    hnull
  rintro (⟨-, h1⟩ | ⟨h1, -⟩)
  · exact hz5 h1
  · exact hy5 h1

/-- **THE FRAME EQUATIONS OF A DOMINATING TRIPLE WITHOUT `a₅`.** At an equal-pair tie, let the
frame be `a_z, a_x, a₄` with `{z, x} = {0, 1}`, and let `a₂ = px a_x + qx a_z` and
`a₃ = py a₄ + qy a_z`. Let `H 2 = 0`, and let `H 0` and `H 1` have the frame coordinates
`cz, cx, cy` and `dz, dx, dy`. Let `C` be a dominating triple without `a₅`, with a form that is
zero at `H`. Then the gap of `C` has a null vector with a nonzero product with each atom of `C`.
The products of this vector with the five atoms obey the six equations of `Gtz.FrameTight`. -/
theorem exists_frameTight_of_dominates (D : WeightedDesign 6 3) (htie : IsTie D)
    (hpair : D.atom 5 = D.atom 0) {z x : Fin 6} (hzx : (z = 1 ∧ x = 0) ∨ (z = 0 ∧ x = 1))
    {px qx py qy : ℝ} (hframe : tripleBracket (D.atom z) (D.atom x) (D.atom 4) ≠ 0)
    (hm : D.atom 2 = px • D.atom x + qx • D.atom z)
    (hn : D.atom 3 = py • D.atom 4 + qy • D.atom z)
    {H : Fin 3 → Fin 3 → ℝ} (hH2 : H 2 = 0) {cz cx cy dz dx dy : ℝ}
    (hH0 : H 0 = cz • D.atom z + cx • D.atom x + cy • D.atom 4)
    (hH1 : H 1 = dz • D.atom z + dx • D.atom x + dy • D.atom 4)
    {C : Finset (Fin 6)} (hC : C.card = 3) (h5 : 5 ∉ C) (hdom : Dominates D C)
    (hform : typeDGapForm D C H = 0) :
    ∃ nv : Fin 3 → ℝ, (∀ c ∈ C, D.atom c ⬝ᵥ nv ≠ 0) ∧
      FrameTight px qx py qy cz cx cy dz dx dy
        (equalPairMergedCoeff D C z) (equalPairMergedCoeff D C x) (equalPairMergedCoeff D C 2)
        (equalPairMergedCoeff D C 4) (equalPairMergedCoeff D C 3)
        (D.atom z ⬝ᵥ nv) (D.atom x ⬝ᵥ nv) (D.atom 4 ⬝ᵥ nv) (D.atom 2 ⬝ᵥ nv)
        (D.atom 3 ⬝ᵥ nv) := by
  have hdet := det_subsetSum_sub_one_eq_zero_of_isTie_of_dominates D htie hC hdom
  obtain ⟨nv, hnv, hnull⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  refine ⟨nv, fun c hc => equalPair_mem_dotProduct_ne_zero D htie hpair hC h5 hc hnv hnull, ?_⟩
  have hrowX : D.atom 2 ⬝ᵥ nv = px * (D.atom x ⬝ᵥ nv) + qx * (D.atom z ⬝ᵥ nv) := by
    conv_lhs => rw [hm]
    rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  have hrowY : D.atom 3 ⬝ᵥ nv = py * (D.atom 4 ⬝ᵥ nv) + qy * (D.atom z ⬝ᵥ nv) := by
    conv_lhs => rw [hn]
    rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  have hrel := equalPair_kernel_relation D hpair h5 hnull
  have hrel' : (equalPairMergedCoeff D C z * (D.atom z ⬝ᵥ nv)) • D.atom z
      + (equalPairMergedCoeff D C x * (D.atom x ⬝ᵥ nv)) • D.atom x
      + (equalPairMergedCoeff D C 2 * (D.atom 2 ⬝ᵥ nv)) • D.atom 2
      + (equalPairMergedCoeff D C 4 * (D.atom 4 ⬝ᵥ nv)) • D.atom 4
      + (equalPairMergedCoeff D C 3 * (D.atom 3 ⬝ᵥ nv)) • D.atom 3 = 0 := by
    rcases hzx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [← hrel]
      abel
    · rw [← hrel]
      abel
  obtain ⟨hKX, hKY, hKZ⟩ := frame_relation_coordinates hframe hm hn hrel'
  have hH0n : H 0 ⬝ᵥ nv
      = cz * (D.atom z ⬝ᵥ nv) + cx * (D.atom x ⬝ᵥ nv) + cy * (D.atom 4 ⬝ᵥ nv) := by
    rw [hH0, add_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct,
      smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have hH1n : H 1 ⬝ᵥ nv
      = dz * (D.atom z ⬝ᵥ nv) + dx * (D.atom x ⬝ᵥ nv) + dy * (D.atom 4 ⬝ᵥ nv) := by
    rw [hH1, add_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct,
      smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have hF := dotProduct_self_mul_typeDGapForm D C H hnull
  rw [hform, mul_zero, hH2, zero_dotProduct, mul_zero, add_zero, hH0n, hH1n] at hF
  have he := (secondInvariant_pos_of_equalPair D htie hpair hC hdom).ne'
  refine ⟨hrowX, hrowY, hKX, hKY, hKZ, ?_⟩
  rw [equalPairMergedCoeff_of_ne D C (by decide : (3 : Fin 6) ≠ 0),
    equalPairMergedCoeff_of_ne D C (by decide : (2 : Fin 6) ≠ 0)]
  rcases mul_eq_zero.mp hF.symm with h | h
  · exact absurd h he
  · exact (mul_eq_zero.mp h).resolve_left two_ne_zero

/-! ## 4. The merged rank at the ties of type A and type B -/

/-- This tactic closes a decidable goal about the two frame labels `z` and `x`. It divides the
goal into the two values `(1, 0)` and `(0, 1)` of the label pair `(z, x)`. Then it calls `decide`
for each value. If `decide` does not close a goal, the tactic fails and records no error. -/
local macro "decide_frame_labels" : tactic =>
  `(tactic| first
    | (rcases ‹(_ = (1 : Fin 6) ∧ _ = (0 : Fin 6)) ∨ (_ = (0 : Fin 6) ∧ _ = (1 : Fin 6))›
        with ⟨hz, hx⟩ | ⟨hz, hx⟩ <;> subst hz hx <;> decide)
    | fail "The goal is false for one of the two values of the label pair.")

/-- **THE MERGED RANK FROM THE FRAME AND THE SEVEN TRIPLES.** At an equal-pair tie, let the frame
be `a_z, a_x, a₄` with `{z, x} = {0, 1}`, and let `a₂ = px a_x + qx a_z` and
`a₃ = py a₄ + qy a_z` with four nonzero coefficients. Let the seven triples `{z, x, 3}`,
`{z, 2, 3}`, `{z, x, 4}`, `{2, 3, 4}`, `{x, 3, 4}`, `{x, 2, 4}` and `{x, 2, 3}` dominate. Then the
merged rank holds. Each triple gives the six equations of `Gtz.FrameTight`, and
`Gtz.frameTight_coefficients_eq_zero` makes the frame coordinates of `H 0` and `H 1` zero. -/
theorem equalPairMergedRank_of_diamondFrame (D : WeightedDesign 6 3) (htie : IsTie D)
    (hpair : D.atom 5 = D.atom 0) {z x : Fin 6} (hzx : (z = 1 ∧ x = 0) ∨ (z = 0 ∧ x = 1))
    {px qx py qy : ℝ} (hpx : px ≠ 0) (hqx : qx ≠ 0) (hpy : py ≠ 0) (hqy : qy ≠ 0)
    (hframe : tripleBracket (D.atom z) (D.atom x) (D.atom 4) ≠ 0)
    (hm : D.atom 2 = px • D.atom x + qx • D.atom z)
    (hn : D.atom 3 = py • D.atom 4 + qy • D.atom z)
    (hA1 : Dominates D {z, x, 3}) (hA2 : Dominates D {z, 2, 3}) (hA3 : Dominates D {z, x, 4})
    (hB1 : Dominates D {2, 3, 4}) (hB2 : Dominates D {x, 3, 4}) (hC1 : Dominates D {x, 2, 4})
    (hC2 : Dominates D {x, 2, 3}) : EqualPairMergedRank D := by
  intro H hH2 hH
  obtain ⟨cz, cx, cy, hH0⟩ := exists_frame_coordinates hframe (H 0)
  obtain ⟨dz, dx, dy, hH1⟩ := exists_frame_coordinates hframe (H 1)
  have hdata := fun (C : Finset (Fin 6)) (hC : C.card = 3) (h5 : (5 : Fin 6) ∉ C)
      (hdom : Dominates D C) =>
    exists_frameTight_of_dominates D htie hpair hzx hframe hm hn hH2 hH0 hH1 hC h5 hdom
      (hH C hC hdom h5)
  have hsum : equalPairMergedWeight D z + equalPairMergedWeight D x + equalPairMergedWeight D 2
      + equalPairMergedWeight D 4 + equalPairMergedWeight D 3 = 1 := by
    rcases hzx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith [equalPairMergedWeight_sum D]
  obtain ⟨vA1, neA1, tA1⟩ := hdata {z, x, 3} (by decide_frame_labels) (by decide_frame_labels) hA1
  obtain ⟨vA2, neA2, tA2⟩ := hdata {z, 2, 3} (by decide_frame_labels) (by decide_frame_labels) hA2
  obtain ⟨vA3, neA3, tA3⟩ := hdata {z, x, 4} (by decide_frame_labels) (by decide_frame_labels) hA3
  obtain ⟨vB1, neB1, tB1⟩ := hdata {2, 3, 4} (by decide) (by decide) hB1
  obtain ⟨vB2, neB2, tB2⟩ := hdata {x, 3, 4} (by decide_frame_labels) (by decide_frame_labels) hB2
  obtain ⟨vC1, neC1, tC1⟩ := hdata {x, 2, 4} (by decide_frame_labels) (by decide_frame_labels) hC1
  obtain ⟨vC2, neC2, tC2⟩ := hdata {x, 2, 3} (by decide_frame_labels) (by decide_frame_labels) hC2
  simp (disch := decide_frame_labels) only [equalPairMergedCoeff_of_mem,
    equalPairMergedCoeff_of_notMem] at tA1 tA2 tA3 tB1 tB2 tC1 tC2
  obtain ⟨hcz, hcx, hcy, hdz, hdx, hdy⟩ := frameTight_coefficients_eq_zero
    (equalPairMergedWeight_pos D z) (equalPairMergedWeight_pos D x)
    (equalPairMergedWeight_pos D 2) (equalPairMergedWeight_pos D 4)
    (equalPairMergedWeight_pos D 3) hsum hpx hqx hpy hqy tA1 tA2 tA3 tB1 tB2 tC1 tC2
    (neA1 z (by simp)) (neA1 x (by simp)) (neA1 3 (by simp)) (neA2 2 (by simp))
    (neA2 3 (by simp)) (neA3 x (by simp)) (neB1 2 (by simp)) (neB1 3 (by simp))
    (neB2 3 (by simp)) (neC1 2 (by simp)) (neC1 4 (by simp)) (neC2 2 (by simp))
  have h0 : H 0 = 0 := by
    rw [hH0, hcz, hcx, hcy, zero_smul, zero_smul, zero_smul, add_zero, add_zero]
  have h1 : H 1 = 0 := by
    rw [hH1, hdz, hdx, hdy, zero_smul, zero_smul, zero_smul, add_zero, add_zero]
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact hH2

/-- **THE MERGED RANK AT A TYPE-A TIE.** The spine of the diamond is `a₁`, and the frame is
`a₁, a₀, a₄`. The coplanar triples `{0, 1, 2}` and `{1, 3, 4}` give the expansions of `a₂` and
`a₃`. Each other triple of the merge has a nonzero bracket, and it dominates. -/
theorem equalPairMergedRank_of_typeA (D : WeightedDesign 6 3) (htie : IsTie D)
    (hpair : D.atom 5 = D.atom 0) (hcop : MergedCoplanarTriples D hpair {0, 1, 2} {1, 3, 4}) :
    EqualPairMergedRank D := by
  have hprim := isPrimitiveDesign_of_mergedCoplanarTriples D hpair _ _ typeA_triples_count hcop
  have br := tripleBracket_ne_zero_of_mergedCoplanarTriples D hpair hcop
  have b102 : tripleBracket (D.atom 1) (D.atom 0) (D.atom 2) = 0 :=
    (hcop 1 0 2 (by decide) (by decide) (by decide)).mpr (Or.inl (by decide))
  have b143 : tripleBracket (D.atom 1) (D.atom 4) (D.atom 3) = 0 :=
    (hcop 1 4 3 (by decide) (by decide) (by decide)).mpr (Or.inr (by decide))
  have hframe : tripleBracket (D.atom 1) (D.atom 0) (D.atom 4) ≠ 0 :=
    br 1 0 4 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨px, qx, hpx, hqx, hm⟩ := exists_expansion_of_coplanar hframe b102
    (br 1 2 4 (by decide) (by decide) (by decide) (by decide))
    (br 2 0 4 (by decide) (by decide) (by decide) (by decide))
  obtain ⟨py, qy, hpy, hqy, hn⟩ := exists_expansion_of_coplanar
    (br 1 4 0 (by decide) (by decide) (by decide) (by decide)) b143
    (br 1 3 0 (by decide) (by decide) (by decide) (by decide))
    (br 3 4 0 (by decide) (by decide) (by decide) (by decide))
  exact equalPairMergedRank_of_diamondFrame D htie hpair (z := 1) (x := 0) (Or.inl ⟨rfl, rfl⟩)
    hpx hqx hpy hqy hframe hm hn
    (dominates_of_equalPair D htie hpair hprim (by decide) (by decide) (by decide)
      (br 1 0 3 (by decide) (by decide) (by decide) (by decide)))
    (dominates_of_equalPair D htie hpair hprim (by decide) (by decide) (by decide)
      (br 1 2 3 (by decide) (by decide) (by decide) (by decide)))
    (dominates_of_equalPair D htie hpair hprim (by decide) (by decide) (by decide)
      (br 1 0 4 (by decide) (by decide) (by decide) (by decide)))
    (dominates_of_equalPair D htie hpair hprim (by decide) (by decide) (by decide)
      (br 2 3 4 (by decide) (by decide) (by decide) (by decide)))
    (dominates_of_equalPair D htie hpair hprim (by decide) (by decide) (by decide)
      (br 0 3 4 (by decide) (by decide) (by decide) (by decide)))
    (dominates_of_equalPair D htie hpair hprim (by decide) (by decide) (by decide)
      (br 0 2 4 (by decide) (by decide) (by decide) (by decide)))
    (dominates_of_equalPair D htie hpair hprim (by decide) (by decide) (by decide)
      (br 0 2 3 (by decide) (by decide) (by decide) (by decide)))

/-- **THE MERGED RANK AT A TYPE-B TIE.** The spine of the diamond is the split atom `a₀`, and the
frame is `a₀, a₁, a₄`. The coplanar triples `{0, 1, 2}` and `{0, 3, 4}` give the expansions of
`a₂` and `a₃`. Each other triple of the merge has a nonzero bracket, and it dominates. -/
theorem equalPairMergedRank_of_typeB (D : WeightedDesign 6 3) (htie : IsTie D)
    (hpair : D.atom 5 = D.atom 0) (hcop : MergedCoplanarTriples D hpair {0, 1, 2} {0, 3, 4}) :
    EqualPairMergedRank D := by
  have hprim := isPrimitiveDesign_of_mergedCoplanarTriples D hpair _ _ typeB_triples_count hcop
  have br := tripleBracket_ne_zero_of_mergedCoplanarTriples D hpair hcop
  have b012 : tripleBracket (D.atom 0) (D.atom 1) (D.atom 2) = 0 :=
    (hcop 0 1 2 (by decide) (by decide) (by decide)).mpr (Or.inl rfl)
  have b043 : tripleBracket (D.atom 0) (D.atom 4) (D.atom 3) = 0 :=
    (hcop 0 4 3 (by decide) (by decide) (by decide)).mpr (Or.inr (by decide))
  have hframe : tripleBracket (D.atom 0) (D.atom 1) (D.atom 4) ≠ 0 :=
    br 0 1 4 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨px, qx, hpx, hqx, hm⟩ := exists_expansion_of_coplanar hframe b012
    (br 0 2 4 (by decide) (by decide) (by decide) (by decide))
    (br 2 1 4 (by decide) (by decide) (by decide) (by decide))
  obtain ⟨py, qy, hpy, hqy, hn⟩ := exists_expansion_of_coplanar
    (br 0 4 1 (by decide) (by decide) (by decide) (by decide)) b043
    (br 0 3 1 (by decide) (by decide) (by decide) (by decide))
    (br 3 4 1 (by decide) (by decide) (by decide) (by decide))
  exact equalPairMergedRank_of_diamondFrame D htie hpair (z := 0) (x := 1) (Or.inr ⟨rfl, rfl⟩)
    hpx hqx hpy hqy hframe hm hn
    (dominates_of_equalPair D htie hpair hprim (by decide) (by decide) (by decide)
      (br 0 1 3 (by decide) (by decide) (by decide) (by decide)))
    (dominates_of_equalPair D htie hpair hprim (by decide) (by decide) (by decide)
      (br 0 2 3 (by decide) (by decide) (by decide) (by decide)))
    (dominates_of_equalPair D htie hpair hprim (by decide) (by decide) (by decide)
      (br 0 1 4 (by decide) (by decide) (by decide) (by decide)))
    (dominates_of_equalPair D htie hpair hprim (by decide) (by decide) (by decide)
      (br 2 3 4 (by decide) (by decide) (by decide) (by decide)))
    (dominates_of_equalPair D htie hpair hprim (by decide) (by decide) (by decide)
      (br 1 3 4 (by decide) (by decide) (by decide) (by decide)))
    (dominates_of_equalPair D htie hpair hprim (by decide) (by decide) (by decide)
      (br 1 2 4 (by decide) (by decide) (by decide) (by decide)))
    (dominates_of_equalPair D htie hpair hprim (by decide) (by decide) (by decide)
      (br 1 2 3 (by decide) (by decide) (by decide) (by decide)))

/-- **THE LOCAL THEOREM AT A TYPE-A TIE, WITHOUT A CONDITION.** This is
`Gtz.typeA_local_domination` with the merged rank from `Gtz.equalPairMergedRank_of_typeA`. The
statement is at the weights of the tie. Each chart point `H` near `0` has a dominating triple of
the tie with a chart gap that is positive semidefinite. The determinant of this gap is `c ‖H‖`
or more. Each design near the tie with these weights has a dominating triple of the tie in its
dominating triples. -/
theorem typeA_local_domination_unconditional (D : WeightedDesign 6 3) (hA : IsTypeATie D) :
    (∃ c : ℝ, 0 < c ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ H : Fin 3 → Fin 3 → ℝ, ‖H‖ < δ →
      ∃ C : Finset (Fin 6), C.card = 3 ∧ Dominates D C
        ∧ c * ‖H‖ ≤ (typeDChartGap D C H).det ∧ (typeDChartGap D C H).PosSemidef
        ∧ (H ≠ 0 → (typeDChartGap D C H).PosDef))
    ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ D' : WeightedDesign 6 3, D'.weight = D.weight →
      (typeDFrame D').det ≠ 0 → ‖typeDChartOfDesign D D'‖ < δ →
        ∃ C : Finset (Fin 6), C.card = 3 ∧ Dominates D C ∧ Dominates D' C
          ∧ (typeDChartOfDesign D D' ≠ 0 → (subsetSum D' C - 1).PosDef) :=
  typeA_local_domination D hA
    (hA.2.elim fun hpair hcop => equalPairMergedRank_of_typeA D hA.1 hpair hcop)

/-- **THE LOCAL THEOREM AT A TYPE-B TIE, WITHOUT A CONDITION.** This is
`Gtz.typeB_local_domination` with the merged rank from `Gtz.equalPairMergedRank_of_typeB`. The
statement is at the weights of the tie. Each chart point `H` near `0` has a dominating triple of
the tie with a chart gap that is positive semidefinite. The determinant of this gap is `c ‖H‖`
or more. Each design near the tie with these weights has a dominating triple of the tie in its
dominating triples. -/
theorem typeB_local_domination_unconditional (D : WeightedDesign 6 3) (hB : IsTypeBTie D) :
    (∃ c : ℝ, 0 < c ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ H : Fin 3 → Fin 3 → ℝ, ‖H‖ < δ →
      ∃ C : Finset (Fin 6), C.card = 3 ∧ Dominates D C
        ∧ c * ‖H‖ ≤ (typeDChartGap D C H).det ∧ (typeDChartGap D C H).PosSemidef
        ∧ (H ≠ 0 → (typeDChartGap D C H).PosDef))
    ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ D' : WeightedDesign 6 3, D'.weight = D.weight →
      (typeDFrame D').det ≠ 0 → ‖typeDChartOfDesign D D'‖ < δ →
        ∃ C : Finset (Fin 6), C.card = 3 ∧ Dominates D C ∧ Dominates D' C
          ∧ (typeDChartOfDesign D D' ≠ 0 → (subsetSum D' C - 1).PosDef) :=
  typeB_local_domination D hB
    (hB.2.elim fun hpair hcop => equalPairMergedRank_of_typeB D hB.1 hpair hcop)

end Gtz
