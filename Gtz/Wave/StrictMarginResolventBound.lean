/-
# The strict margin of a deflated dominator at a tie

A strict dominator of the deflated design has a transverse margin.  The
finite resolvent price caps that margin: at a `(6,3)` tie, the margin is at
most `t (|v|^2 - 1)`, with `t` the erased weight and `v` the transformed
erased atom.  Every strict dominator that survives an erasure of a light atom
is therefore quantitatively close to singular.

The proof is the resolvent bound: a spectral floor `s0` on the gap makes the
inverse form at most `|v|^2 / (s0 + t)`, by one Cauchy–Schwarz step.
-/
import Gtz.Wave.FiniteDeflationCriterion

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

/-- **THE RESOLVENT BOUND.**  A spectral floor on the gap caps the finite
deflation price: `rho <= t |v|^2 / (s0 + t)`. -/
theorem finiteDeflationRho_le_of_spectralFloor
    {gap : Matrix (Fin 3) (Fin 3) ℝ} {marginFloor insertWeight : ℝ}
    (hfloor : 0 < marginFloor) (hweight : 0 < insertWeight)
    (hgapFloor : (gap - marginFloor • 1).PosSemidef) (inserted : Fin 3 → ℝ) :
    finiteDeflationRho gap insertWeight inserted
      ≤ insertWeight * (inserted ⬝ᵥ inserted) / (marginFloor + insertWeight) := by
  set level : ℝ := marginFloor + insertWeight with hlevel
  have hlevelPos : 0 < level := by rw [hlevel]; linarith
  have hbaseFloor : (gap + insertWeight • 1 - level • 1).PosSemidef := by
    have hrewrite : gap + insertWeight • 1 - level • 1 = gap - marginFloor • 1 := by
      rw [hlevel]
      module
    rw [hrewrite]
    exact hgapFloor
  have hbase : (gap + insertWeight • (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosDef := by
    have hsplit : gap + insertWeight • (1 : Matrix (Fin 3) (Fin 3) ℝ)
        = level • (1 : Matrix (Fin 3) (Fin 3) ℝ) + (gap + insertWeight • 1 - level • 1) := by
      module
    rw [hsplit]
    exact Matrix.PosDef.add_posSemidef
      (Matrix.PosDef.smul Matrix.PosDef.one hlevelPos) hbaseFloor
  set dual : Fin 3 → ℝ := (gap + insertWeight • 1)⁻¹ *ᵥ inserted with hdual
  have hdet : IsUnit (gap + insertWeight • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det :=
    isUnit_iff_ne_zero.mpr (ne_of_gt hbase.det_pos)
  have hsolve : (gap + insertWeight • 1) *ᵥ dual = inserted := by
    rw [hdual, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hreading : finiteDeflationRho gap insertWeight inserted
      = insertWeight * (inserted ⬝ᵥ dual) := by
    rw [finiteDeflationRho, hdual]
  have hfloorForm : level * (dual ⬝ᵥ dual) ≤ dual ⬝ᵥ inserted := by
    have hform := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hbaseFloor).2 dual
    rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, hsolve] at hform
    linarith
  have hcs := dotProduct_sq_le_mul inserted dual
  have hcomm : dual ⬝ᵥ inserted = inserted ⬝ᵥ dual := dotProduct_comm dual inserted
  rw [hcomm] at hfloorForm
  have hkey : level * (inserted ⬝ᵥ dual) ≤ inserted ⬝ᵥ inserted := by
    rcases le_or_gt (inserted ⬝ᵥ dual) 0 with hnonpos | hpos
    · have hselfNonneg : 0 ≤ inserted ⬝ᵥ inserted := dotProduct_self_nonneg inserted
      nlinarith
    · have hxx : 0 ≤ inserted ⬝ᵥ inserted := dotProduct_self_nonneg inserted
      nlinarith [mul_le_mul_of_nonneg_left hcs hlevelPos.le,
        mul_le_mul_of_nonneg_left hfloorForm hxx, hpos]
  rw [hreading, div_eq_mul_inv]
  have hstep : insertWeight * (inserted ⬝ᵥ dual)
      ≤ insertWeight * ((inserted ⬝ᵥ inserted) / level) := by
    have hdivide : inserted ⬝ᵥ dual ≤ (inserted ⬝ᵥ inserted) / level := by
      rw [le_div_iff₀ hlevelPos]
      linarith [hkey]
    exact mul_le_mul_of_nonneg_left hdivide hweight.le
  calc insertWeight * (inserted ⬝ᵥ dual)
      ≤ insertWeight * ((inserted ⬝ᵥ inserted) / level) := hstep
    _ = insertWeight * (inserted ⬝ᵥ inserted) * level⁻¹ := by
        rw [div_eq_mul_inv]
        ring

/-- **THE STRICT MARGIN CAP.**  A tie price of at least one turns the
resolvent bound into `s0 <= t (|v|^2 - 1)`: a strict deflated dominator at a
tie is close to singular in proportion to the erased weight. -/
theorem strictMargin_le_of_one_le_finiteDeflationRho
    {gap : Matrix (Fin 3) (Fin 3) ℝ} {marginFloor insertWeight : ℝ}
    (hfloor : 0 < marginFloor) (hweight : 0 < insertWeight)
    (hgapFloor : (gap - marginFloor • 1).PosSemidef) (inserted : Fin 3 → ℝ)
    (hprice : 1 ≤ finiteDeflationRho gap insertWeight inserted) :
    marginFloor ≤ insertWeight * (inserted ⬝ᵥ inserted - 1) := by
  have hcap := finiteDeflationRho_le_of_spectralFloor
    hfloor hweight hgapFloor inserted
  have hlevelPos : 0 < marginFloor + insertWeight := by linarith
  have hchain : 1 ≤ insertWeight * (inserted ⬝ᵥ inserted) / (marginFloor + insertWeight) :=
    hprice.trans hcap
  rw [le_div_iff₀ hlevelPos, one_mul] at hchain
  linarith [hchain]

end Gtz
