/-
# Concrete Bloch rigidity for one external planar atom

This module instantiates the abstract silent-vertex theorem on actual planar
atoms.  Tight pair minors among three heavy cluster representatives become
the three chord equalities.  Nonpositive pair minors against an external atom
become chord silence.  If the external Bloch square has nonpositive product-
conic defect, its rank-one atom matrix equals one of the three cluster atom
matrices.
-/
import Gtz.Planar.SilentVertexRigidity
import Gtz.Planar.SilenceDictionary

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3200000

namespace Gtz

open Matrix

/-- The unit Bloch direction of a nonzero planar atom. -/
noncomputable def planarBlochDirection (atom : Fin 2 → ℝ) : Fin 2 → ℝ :=
  (atom ⬝ᵥ atom)⁻¹ • blochSquare atom

theorem planarBlochDirection_unit {atom : Fin 2 → ℝ}
    (hleverage : 0 < atom ⬝ᵥ atom) :
    planarBlochDirection atom ⬝ᵥ planarBlochDirection atom = 1 := by
  rw [planarBlochDirection, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, blochSquare_normSq]
  field_simp [hleverage.ne']

theorem leverage_smul_planarBlochDirection {atom : Fin 2 → ℝ}
    (hleverage : atom ⬝ᵥ atom ≠ 0) :
    (atom ⬝ᵥ atom) • planarBlochDirection atom = blochSquare atom := by
  rw [planarBlochDirection, smul_smul, mul_inv_cancel₀ hleverage, one_smul]

/-- Half-angle in normalized Bloch coordinates is raw squared coherence. -/
theorem planarBlochDirection_halfAngle
    {left right : Fin 2 → ℝ}
    (hleft : 0 < left ⬝ᵥ left) (hright : 0 < right ⬝ᵥ right) :
    (1 + planarBlochDirection left ⬝ᵥ planarBlochDirection right)/2
      = (left ⬝ᵥ right)^2 / ((left ⬝ᵥ left)*(right ⬝ᵥ right)) := by
  simp only [planarBlochDirection, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, blochSquare_dotProduct]
  field_simp [hleft.ne', hright.ne']
  ring

/-- A tight pair minor becomes the chord tightness equality. -/
theorem planarBlochDirection_tight
    {left right : Fin 2 → ℝ}
    (hleft : 1 < left ⬝ᵥ left) (hright : 1 < right ⬝ᵥ right)
    (htight : (left ⬝ᵥ right)^2
      = (left ⬝ᵥ left-1)*(right ⬝ᵥ right-1)) :
    (1 + planarBlochDirection left ⬝ᵥ planarBlochDirection right)/2
      = (1-1/(left ⬝ᵥ left))*(1-1/(right ⬝ᵥ right)) := by
  rw [planarBlochDirection_halfAngle (by linarith) (by linarith), htight]
  field_simp [ne_of_gt (show 0 < left ⬝ᵥ left by linarith),
    ne_of_gt (show 0 < right ⬝ᵥ right by linarith)]

/-- A nonpositive external pair minor becomes chord silence. -/
theorem planarBlochDirection_silent
    {external cluster : Fin 2 → ℝ}
    (hexternal : 1 < external ⬝ᵥ external)
    (hcluster : 1 < cluster ⬝ᵥ cluster)
    (hsilent : (external ⬝ᵥ external-1)*(cluster ⬝ᵥ cluster-1)
      ≤ (external ⬝ᵥ cluster)^2) :
    (1-1/(external ⬝ᵥ external))*(1-1/(cluster ⬝ᵥ cluster))
      ≤ (1 + planarBlochDirection external
          ⬝ᵥ planarBlochDirection cluster)/2 := by
  rw [planarBlochDirection_halfAngle (by linarith) (by linarith)]
  have hden : 0 < (external ⬝ᵥ external)*(cluster ⬝ᵥ cluster) := by positivity
  rw [le_div_iff₀ hden]
  calc
    (1-1/(external ⬝ᵥ external))*(1-1/(cluster ⬝ᵥ cluster))
          *((external ⬝ᵥ external)*(cluster ⬝ᵥ cluster))
        = (external ⬝ᵥ external-1)*(cluster ⬝ᵥ cluster-1) := by
            field_simp
    _ ≤ (external ⬝ᵥ cluster)^2 := hsilent

/-- Equality of planar Bloch squares is equality of rank-one atom matrices. -/
theorem atomMatrix_eq_of_blochSquare_eq
    {left right : Fin 2 → ℝ}
    (hbloch : blochSquare left = blochSquare right) :
    atomMatrix left = atomMatrix right := by
  have hnorm := congrArg (fun value => value ⬝ᵥ value) hbloch
  rw [blochSquare_normSq, blochSquare_normSq] at hnorm
  have hleftNonneg : 0 ≤ left ⬝ᵥ left := dotProduct_self_nonneg left
  have hrightNonneg : 0 ≤ right ⬝ᵥ right := dotProduct_self_nonneg right
  have hlev : left ⬝ᵥ left = right ⬝ᵥ right := by nlinarith
  have hzero := congrFun hbloch 0
  have hone := congrFun hbloch 1
  simp only [blochSquare, Matrix.cons_val_zero, Matrix.cons_val_one] at hzero hone
  have hleft : left ⬝ᵥ left = left 0 * left 0 + left 1 * left 1 := by
    simp [dotProduct, Fin.sum_univ_two]
  have hright : right ⬝ᵥ right = right 0 * right 0 + right 1 * right 1 := by
    simp [dotProduct, Fin.sum_univ_two]
  have hzero' : left 0 * left 0 - left 1 * left 1
      = right 0 * right 0 - right 1 * right 1 := by
    simpa [pow_two] using hzero
  have hone' : left 0 * left 1 = right 0 * right 1 := by
    nlinarith [hone]
  have h00 : left 0 * left 0 = right 0 * right 0 := by
    nlinarith [hlev, hzero', hleft, hright]
  have h11 : left 1 * left 1 = right 1 * right 1 := by
    nlinarith [hlev, hzero', hleft, hright]
  ext i j
  fin_cases i <;> fin_cases j
  · change left 0 * left 0 = right 0 * right 0
    exact h00
  · change left 0 * left 1 = right 0 * right 1
    exact hone'
  · change left 1 * left 0 = right 1 * right 0
    simpa [mul_comm] using hone'
  · change left 1 * left 1 = right 1 * right 1
    exact h11

/-- **CONCRETE SILENT-ATOM RIGIDITY.** -/
theorem silent_planarAtom_nonposDefect_atomMatrix_eq_cluster
    {clusterA clusterB clusterC external moment : Fin 2 → ℝ}
    (hheavyA : 1 < clusterA ⬝ᵥ clusterA)
    (hheavyB : 1 < clusterB ⬝ᵥ clusterB)
    (hheavyC : 1 < clusterC ⬝ᵥ clusterC)
    (hheavyExternal : 1 < external ⬝ᵥ external)
    (htightAB : (clusterA ⬝ᵥ clusterB)^2
      = (clusterA ⬝ᵥ clusterA-1)*(clusterB ⬝ᵥ clusterB-1))
    (htightAC : (clusterA ⬝ᵥ clusterC)^2
      = (clusterA ⬝ᵥ clusterA-1)*(clusterC ⬝ᵥ clusterC-1))
    (htightBC : (clusterB ⬝ᵥ clusterC)^2
      = (clusterB ⬝ᵥ clusterB-1)*(clusterC ⬝ᵥ clusterC-1))
    (hgapAB : planarBlochDirection clusterA
        ⬝ᵥ planarBlochDirection clusterB < 1)
    (hgapAC : planarBlochDirection clusterA
        ⬝ᵥ planarBlochDirection clusterC < 1)
    (hgapBC : planarBlochDirection clusterB
        ⬝ᵥ planarBlochDirection clusterC < 1)
    (hindep : planarDet
      (planarBlochDirection clusterA-planarBlochDirection clusterC)
      (planarBlochDirection clusterB-planarBlochDirection clusterC) ≠ 0)
    (hmomentA : 1-1/(clusterA ⬝ᵥ clusterA)
      = 1/2+moment ⬝ᵥ planarBlochDirection clusterA)
    (hmomentB : 1-1/(clusterB ⬝ᵥ clusterB)
      = 1/2+moment ⬝ᵥ planarBlochDirection clusterB)
    (hmomentC : 1-1/(clusterC ⬝ᵥ clusterC)
      = 1/2+moment ⬝ᵥ planarBlochDirection clusterC)
    (hsilentA : (external ⬝ᵥ external-1)*(clusterA ⬝ᵥ clusterA-1)
      ≤ (external ⬝ᵥ clusterA)^2)
    (hsilentB : (external ⬝ᵥ external-1)*(clusterB ⬝ᵥ clusterB-1)
      ≤ (external ⬝ᵥ clusterB)^2)
    (hsilentC : (external ⬝ᵥ external-1)*(clusterC ⬝ᵥ clusterC-1)
      ≤ (external ⬝ᵥ clusterC)^2)
    (hdefect : planarDefect moment (blochSquare external) ≤ 0) :
    atomMatrix external = atomMatrix clusterA
      ∨ atomMatrix external = atomMatrix clusterB
      ∨ atomMatrix external = atomMatrix clusterC := by
  let levA := clusterA ⬝ᵥ clusterA
  let levB := clusterB ⬝ᵥ clusterB
  let levC := clusterC ⬝ᵥ clusterC
  let levP := external ⬝ᵥ external
  let vertexA := planarBlochDirection clusterA
  let vertexB := planarBlochDirection clusterB
  let vertexC := planarBlochDirection clusterC
  let probe := planarBlochDirection external
  have hunitA : vertexA ⬝ᵥ vertexA = 1 := planarBlochDirection_unit (by linarith)
  have hunitB : vertexB ⬝ᵥ vertexB = 1 := planarBlochDirection_unit (by linarith)
  have hunitC : vertexC ⬝ᵥ vertexC = 1 := planarBlochDirection_unit (by linarith)
  have hunitP : probe ⬝ᵥ probe = 1 := planarBlochDirection_unit (by linarith)
  have hconicA : 0 < 1-1/levA := by
    dsimp only [levA]
    have hpos : 0 < clusterA ⬝ᵥ clusterA := by linarith
    rw [sub_pos, div_lt_one hpos]
    linarith
  have hconicB : 0 < 1-1/levB := by
    dsimp only [levB]
    have hpos : 0 < clusterB ⬝ᵥ clusterB := by linarith
    rw [sub_pos, div_lt_one hpos]
    linarith
  have hconicC : 0 < 1-1/levC := by
    dsimp only [levC]
    have hpos : 0 < clusterC ⬝ᵥ clusterC := by linarith
    rw [sub_pos, div_lt_one hpos]
    linarith
  have hopenA : (1-1/levA)^2 < 1 := by
    have hinv : 0 < 1/levA := by positivity
    nlinarith [hconicA]
  have hopenB : (1-1/levB)^2 < 1 := by
    have hinv : 0 < 1/levB := by positivity
    nlinarith [hconicB]
  have hopenC : (1-1/levC)^2 < 1 := by
    have hinv : 0 < 1/levC := by positivity
    nlinarith [hconicC]
  have hlevAeq : levA*(1-(1-1/levA)) = 1 := by
    dsimp only [levA]
    field_simp
    ring
  have hlevBeq : levB*(1-(1-1/levB)) = 1 := by
    dsimp only [levB]
    field_simp
    ring
  have hlevCeq : levC*(1-(1-1/levC)) = 1 := by
    dsimp only [levC]
    field_simp
    ring
  have hresult := silent_heavy_nonposDefect_is_cluster
    (lev := levP) (levA := levA) (levB := levB) (levC := levC)
    (moment := moment) (vertexA := vertexA) (vertexB := vertexB)
    (vertexC := vertexC) (probe := probe)
    (by dsimp only [levP]; linarith) hunitP hunitA hunitB hunitC
    hgapAB hgapAC hgapBC hindep hmomentA hmomentB hmomentC
    hopenA hopenB hopenC hconicA hconicB hconicC
    hlevAeq hlevBeq hlevCeq
    (planarBlochDirection_tight hheavyA hheavyB htightAB)
    (planarBlochDirection_tight hheavyA hheavyC htightAC)
    (planarBlochDirection_tight hheavyB hheavyC htightBC)
    (planarBlochDirection_silent hheavyExternal hheavyA hsilentA)
    (planarBlochDirection_silent hheavyExternal hheavyB hsilentB)
    (planarBlochDirection_silent hheavyExternal hheavyC hsilentC) ?_
  · rcases hresult with h | h | h
    · exact Or.inl (atomMatrix_eq_of_blochSquare_eq (by
        rw [← leverage_smul_planarBlochDirection (by dsimp [levP]; linarith),
          ← leverage_smul_planarBlochDirection (by dsimp [levA]; linarith)]
        exact h))
    · exact Or.inr (Or.inl (atomMatrix_eq_of_blochSquare_eq (by
        rw [← leverage_smul_planarBlochDirection (by dsimp [levP]; linarith),
          ← leverage_smul_planarBlochDirection (by dsimp [levB]; linarith)]
        exact h)))
    · exact Or.inr (Or.inr (atomMatrix_eq_of_blochSquare_eq (by
        rw [← leverage_smul_planarBlochDirection (by dsimp [levP]; linarith),
          ← leverage_smul_planarBlochDirection (by dsimp [levC]; linarith)]
        exact h)))
  · dsimp only [levP, probe]
    rw [leverage_smul_planarBlochDirection (by linarith)]
    exact hdefect

end Gtz
