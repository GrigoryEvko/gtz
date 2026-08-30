/-
# One-point rigidity outside a tight planar cluster triangle

The global completeness theorem contains a sharper local fact.  Against a
pairwise-tight nondegenerate cluster triangle, a heavy external atom that is
silent against all three vertices has strictly positive conic defect unless it
is exactly one of the three cluster atoms.

Equivalently, an external atom on or outside the product conic is forced onto
a cluster vertex, with the cluster leverage.  This is the equality-rigidity
input for the five-three member-spike boundary.
-/
import Gtz.Planar.Completeness

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3200000

namespace Gtz

/-- **SILENCE PLUS NONPOSITIVE DEFECT FORCES A CLUSTER ATOM.** -/
theorem silent_heavy_nonposDefect_is_cluster
    {moment vertexA vertexB vertexC probe : Fin 2 → ℝ}
    {conicA conicB conicC levA levB levC lev : ℝ}
    (hlevPos : 0 < lev)
    (hunitP : probe ⬝ᵥ probe = 1)
    (hunitA : vertexA ⬝ᵥ vertexA = 1)
    (hunitB : vertexB ⬝ᵥ vertexB = 1)
    (hunitC : vertexC ⬝ᵥ vertexC = 1)
    (hgapAB : vertexA ⬝ᵥ vertexB < 1)
    (hgapAC : vertexA ⬝ᵥ vertexC < 1)
    (hgapBC : vertexB ⬝ᵥ vertexC < 1)
    (hindep : planarDet (vertexA - vertexC) (vertexB - vertexC) ≠ 0)
    (hconicAtA : conicA = 1/2 + moment ⬝ᵥ vertexA)
    (hconicAtB : conicB = 1/2 + moment ⬝ᵥ vertexB)
    (hconicAtC : conicC = 1/2 + moment ⬝ᵥ vertexC)
    (hopenA : conicA^2 < 1) (hopenB : conicB^2 < 1)
    (hopenC : conicC^2 < 1)
    (hposA : 0 < conicA) (hposB : 0 < conicB) (hposC : 0 < conicC)
    (hlevA : levA*(1-conicA) = 1)
    (hlevB : levB*(1-conicB) = 1)
    (hlevC : levC*(1-conicC) = 1)
    (htightAB : (1+vertexA ⬝ᵥ vertexB)/2 = conicA*conicB)
    (htightAC : (1+vertexA ⬝ᵥ vertexC)/2 = conicA*conicC)
    (htightBC : (1+vertexB ⬝ᵥ vertexC)/2 = conicB*conicC)
    (hsilentA : (1-1/lev)*conicA ≤ (1+probe ⬝ᵥ vertexA)/2)
    (hsilentB : (1-1/lev)*conicB ≤ (1+probe ⬝ᵥ vertexB)/2)
    (hsilentC : (1-1/lev)*conicC ≤ (1+probe ⬝ᵥ vertexC)/2)
    (hdefect : planarDefect moment (lev • probe) ≤ 0) :
    lev • probe = levA • vertexA
      ∨ lev • probe = levB • vertexB
      ∨ lev • probe = levC • vertexC := by
  have hdefectForm := planarDefect_scaled moment probe hlevPos hunitP
  rw [hdefectForm] at hdefect
  have hinv : 1/lev*lev = 1 := one_div_mul_cancel hlevPos.ne'
  rcases eq_or_ne probe vertexA with hprobeA | hneA
  · refine Or.inl ?_
    have hsqueeze : 1-1/lev ≤ conicA := by
      have hs := hsilentB
      rw [hprobeA, htightAB] at hs
      have hscaled : conicB*(1-1/lev) ≤ conicB*conicA := by linarith
      exact le_of_mul_le_mul_left hscaled hposB
    have hcompl : 1/2-moment ⬝ᵥ vertexA = 1-conicA := by
      rw [hconicAtA]
      ring
    have hupper : lev*(1-conicA) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hsqueeze hlevPos.le
      nlinarith [hinv]
    have hlower : 1 ≤ lev*(1-conicA) := by
      rw [hprobeA, hcompl] at hdefect
      linarith
    have hproduct : lev*(1-conicA) = 1 := le_antisymm hupper hlower
    have hgap : 0 < 1-conicA := by
      nlinarith [hopenA, sq_nonneg (conicA-1)]
    have hlevEq : lev = levA :=
      mul_right_cancel₀ hgap.ne' (by rw [hproduct, hlevA])
    rw [hprobeA, hlevEq]
  rcases eq_or_ne probe vertexB with hprobeB | hneB
  · refine Or.inr (Or.inl ?_)
    have hsqueeze : 1-1/lev ≤ conicB := by
      have hs := hsilentA
      rw [hprobeB, dotProduct_comm, htightAB] at hs
      have hscaled : conicA*(1-1/lev) ≤ conicA*conicB := by linarith
      exact le_of_mul_le_mul_left hscaled hposA
    have hcompl : 1/2-moment ⬝ᵥ vertexB = 1-conicB := by
      rw [hconicAtB]
      ring
    have hupper : lev*(1-conicB) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hsqueeze hlevPos.le
      nlinarith [hinv]
    have hlower : 1 ≤ lev*(1-conicB) := by
      rw [hprobeB, hcompl] at hdefect
      linarith
    have hproduct : lev*(1-conicB) = 1 := le_antisymm hupper hlower
    have hgap : 0 < 1-conicB := by
      nlinarith [hopenB, sq_nonneg (conicB-1)]
    have hlevEq : lev = levB :=
      mul_right_cancel₀ hgap.ne' (by rw [hproduct, hlevB])
    rw [hprobeB, hlevEq]
  rcases eq_or_ne probe vertexC with hprobeC | hneC
  · refine Or.inr (Or.inr ?_)
    have hsqueeze : 1-1/lev ≤ conicC := by
      have hs := hsilentA
      rw [hprobeC, dotProduct_comm, htightAC] at hs
      have hscaled : conicA*(1-1/lev) ≤ conicA*conicC := by linarith
      exact le_of_mul_le_mul_left hscaled hposA
    have hcompl : 1/2-moment ⬝ᵥ vertexC = 1-conicC := by
      rw [hconicAtC]
      ring
    have hupper : lev*(1-conicC) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hsqueeze hlevPos.le
      nlinarith [hinv]
    have hlower : 1 ≤ lev*(1-conicC) := by
      rw [hprobeC, hcompl] at hdefect
      linarith
    have hproduct : lev*(1-conicC) = 1 := le_antisymm hupper hlower
    have hgap : 0 < 1-conicC := by
      nlinarith [hopenC, sq_nonneg (conicC-1)]
    have hlevEq : lev = levC :=
      mul_right_cancel₀ hgap.ne' (by rw [hproduct, hlevC])
    rw [hprobeC, hlevEq]
  · have henvelope := chord_silence_envelope hunitA hunitB hunitC hunitP
      hgapAB hgapAC hgapBC hindep hconicAtA hconicAtB hconicAtC
      hopenA hopenB hopenC htightAB htightAC htightBC (probe := probe)
    have hcurveLe : 1/2+moment ⬝ᵥ probe ≤ 1-1/lev := by
      have hscaled : 1 ≤ lev*(1/2-moment ⬝ᵥ probe) := by linarith
      have hscaled' : 1 ≤ (1/2-moment ⬝ᵥ probe)*lev := by
        simpa only [mul_comm] using hscaled
      have hdiv : 1/lev ≤ 1/2-moment ⬝ᵥ probe := by
        have h := (div_le_iff₀ hlevPos).2 hscaled'
        simpa only [one_div] using h
      linarith
    have hchordA : 0 ≤ chordFn vertexA moment conicA probe := by
      rw [chordFn, dotProduct_comm vertexA probe]
      have hscaled := mul_le_mul_of_nonneg_left hcurveLe hposA.le
      linarith
    have hchordB : 0 ≤ chordFn vertexB moment conicB probe := by
      rw [chordFn, dotProduct_comm vertexB probe]
      have hscaled := mul_le_mul_of_nonneg_left hcurveLe hposB.le
      linarith
    have hchordC : 0 ≤ chordFn vertexC moment conicC probe := by
      rw [chordFn, dotProduct_comm vertexC probe]
      have hscaled := mul_le_mul_of_nonneg_left hcurveLe hposC.le
      linarith
    rcases henvelope hchordA hchordB hchordC with h | h | h
    · exact (hneA h).elim
    · exact (hneB h).elim
    · exact (hneC h).elim

end Gtz
