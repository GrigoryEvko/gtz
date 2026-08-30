/-
# The isolated component of the four-block equality selector

At equality, the heavy-outside selector carries the positive-semidefinite
Z-matrix

```
  Q_ij = <u_i,u_j> - 2 <u_i,z><u_j,z>,   |z|^2 = 1/2.
```

Its positive circuit is a kernel vector.  If one vertex is isolated in the
strict-negative-edge graph, all off-diagonal entries in that row vanish; the
kernel equation then forces the diagonal entry to vanish.  But

```
  Q_ii = |u_i|^2 - 2 <u_i,z>^2,
```

and for a unit `u_i`, vanishing is exactly equality in Cauchy--Schwarz against
the half-energy vector.  Hence `u_i = 2<u_i,z> z`: the block atom is parallel
to the outside atom.

This closes the isolated-vertex (`1+3`) branch of the selector equality graph.
The only equality graph without an immediate parallel pair is a `2+2` cut.
-/
import Gtz.Wave.PositiveKernelZMatrixRigidity

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

open Matrix

/-- The matrix behind the heavy-outside selector. -/
def heavyOutsideDefect (atom : Fin 4 → (Fin 3 → ℝ))
    (outside : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun first second => atom first ⬝ᵥ atom second
    - 2 * (atom first ⬝ᵥ outside) * (atom second ⬝ᵥ outside)

theorem heavyOutsideDefect_transpose
    (atom : Fin 4 → (Fin 3 → ℝ)) (outside : Fin 3 → ℝ) :
    (heavyOutsideDefect atom outside)ᵀ = heavyOutsideDefect atom outside := by
  ext first second
  simp only [heavyOutsideDefect, Matrix.transpose_apply]
  rw [dotProduct_comm (atom second) (atom first)]
  ring

/-- A vanishing atom blend is a kernel vector of every selector defect. -/
theorem heavyOutsideDefect_mulVec_dependency
    (atom : Fin 4 → (Fin 3 → ℝ)) (outside : Fin 3 → ℝ)
    (dependency : Fin 4 → ℝ) (hdependency : atomBlend atom dependency = 0) :
    heavyOutsideDefect atom outside *ᵥ dependency = 0 := by
  have hread : ∑ index, dependency index * (atom index ⬝ᵥ outside) = 0 := by
    have hdot := atomBlend_dot atom dependency outside
    rw [hdependency, zero_dotProduct] at hdot
    exact hdot.symm
  have hgram : ∀ row,
      ∑ col, (atom row ⬝ᵥ atom col) * dependency col = 0 := by
    intro row
    have hdot := atomBlend_dot atom dependency (atom row)
    rw [hdependency, zero_dotProduct] at hdot
    calc
      ∑ col, (atom row ⬝ᵥ atom col) * dependency col
          = ∑ col, dependency col * (atom col ⬝ᵥ atom row) := by
              refine Finset.sum_congr rfl fun col _ => ?_
              rw [dotProduct_comm (atom row) (atom col)]
              ring
      _ = 0 := hdot.symm
  funext row
  change ∑ col, ((atom row ⬝ᵥ atom col)
    - 2 * (atom row ⬝ᵥ outside) * (atom col ⬝ᵥ outside))
      * dependency col = 0
  calc
    ∑ col, ((atom row ⬝ᵥ atom col)
        - 2 * (atom row ⬝ᵥ outside) * (atom col ⬝ᵥ outside))
          * dependency col
        = (∑ col, (atom row ⬝ᵥ atom col) * dependency col)
          - 2 * (atom row ⬝ᵥ outside)
            * (∑ col, dependency col * (atom col ⬝ᵥ outside)) := by
              rw [Finset.mul_sum]
              simp_rw [sub_mul, Finset.sum_sub_distrib]
              congr 1
              exact Finset.sum_congr rfl fun col _ => by ring
    _ = 0 := by rw [hgram row, hread]; ring

/-- An isolated row of a matrix with a positive kernel has zero diagonal. -/
theorem diag_eq_zero_of_posKernel_of_isolated
    (form : Matrix (Fin 4) (Fin 4) ℝ)
    (kernel : Fin 4 → ℝ) (hpos : ∀ index, 0 < kernel index)
    (hkernel : form *ᵥ kernel = 0)
    (index : Fin 4)
    (hisolated : ∀ other, other ≠ index → form index other = 0) :
    form index index = 0 := by
  have hrow := congrFun hkernel index
  change ∑ other, form index other * kernel other = 0 at hrow
  rw [Finset.sum_eq_single index
    (fun other _ hne => by rw [hisolated other hne, zero_mul])
    (fun habsent => absurd (Finset.mem_univ index) habsent)] at hrow
  exact (mul_eq_zero.mp hrow).resolve_right (ne_of_gt (hpos index))

/-- Equality in Cauchy--Schwarz against a half-energy vector, in the exact
normalization used by the selector. -/
theorem eq_two_reading_smul_of_unit_of_halfEnergy
    (vector outside : Fin 3 → ℝ)
    (hunit : vector ⬝ᵥ vector = 1)
    (hhalf : outside ⬝ᵥ outside = 1 / 2)
    (hdiag : vector ⬝ᵥ vector
      - 2 * (vector ⬝ᵥ outside) * (vector ⬝ᵥ outside) = 0) :
    vector = (2 * (vector ⬝ᵥ outside)) • outside := by
  let residue : Fin 3 → ℝ :=
    vector - (2 * (vector ⬝ᵥ outside)) • outside
  have hresidueEnergy : residue ⬝ᵥ residue = 0 := by
    simp only [residue, sub_dotProduct, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    rw [dotProduct_comm outside vector, hunit, hhalf]
    nlinarith
  have hresidueZero : residue = 0 :=
    eq_zero_of_dotProduct_self_eq_zero_fintype hresidueEnergy
  simpa only [residue, sub_eq_zero] using hresidueZero

/-- **AN ISOLATED EQUALITY VERTEX IS A PARALLEL PAIR.** -/
theorem atom_eq_smul_outside_of_isolated_heavyOutsideDefect
    (atom : Fin 4 → (Fin 3 → ℝ)) (outside : Fin 3 → ℝ)
    (dependency : Fin 4 → ℝ) (hdependencyPos : ∀ index, 0 < dependency index)
    (hdependency : atomBlend atom dependency = 0)
    (hunit : ∀ index, atom index ⬝ᵥ atom index = 1)
    (hhalf : outside ⬝ᵥ outside = 1 / 2)
    (index : Fin 4)
    (hisolated : ∀ other, other ≠ index →
      heavyOutsideDefect atom outside index other = 0) :
    atom index = (2 * (atom index ⬝ᵥ outside)) • outside := by
  have hkernel := heavyOutsideDefect_mulVec_dependency
    atom outside dependency hdependency
  have hdiag := diag_eq_zero_of_posKernel_of_isolated
    (heavyOutsideDefect atom outside) dependency hdependencyPos hkernel index hisolated
  change atom index ⬝ᵥ atom index
      - 2 * (atom index ⬝ᵥ outside) * (atom index ⬝ᵥ outside) = 0 at hdiag
  exact eq_two_reading_smul_of_unit_of_halfEnergy
    (atom index) outside (hunit index) hhalf hdiag

/-! ## The same result on the actual outside unit shell -/

/-- The equality defect after undoing the `1 / sqrt 2` normalization. -/
def unitOutsideDefect (atom : Fin 4 → (Fin 3 → ℝ))
    (outside : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun first second => atom first ⬝ᵥ atom second
    - (atom first ⬝ᵥ outside) * (atom second ⬝ᵥ outside)

theorem unitOutsideDefect_mulVec_dependency
    (atom : Fin 4 → (Fin 3 → ℝ)) (outside : Fin 3 → ℝ)
    (dependency : Fin 4 → ℝ) (hdependency : atomBlend atom dependency = 0) :
    unitOutsideDefect atom outside *ᵥ dependency = 0 := by
  have hread : ∑ index, dependency index * (atom index ⬝ᵥ outside) = 0 := by
    have hdot := atomBlend_dot atom dependency outside
    rw [hdependency, zero_dotProduct] at hdot
    exact hdot.symm
  have hgram : ∀ row,
      ∑ col, (atom row ⬝ᵥ atom col) * dependency col = 0 := by
    intro row
    have hdot := atomBlend_dot atom dependency (atom row)
    rw [hdependency, zero_dotProduct] at hdot
    calc
      ∑ col, (atom row ⬝ᵥ atom col) * dependency col
          = ∑ col, dependency col * (atom col ⬝ᵥ atom row) := by
              refine Finset.sum_congr rfl fun col _ => ?_
              rw [dotProduct_comm (atom row) (atom col)]
              ring
      _ = 0 := hdot.symm
  funext row
  change ∑ col, ((atom row ⬝ᵥ atom col)
    - (atom row ⬝ᵥ outside) * (atom col ⬝ᵥ outside))
      * dependency col = 0
  calc
    ∑ col, ((atom row ⬝ᵥ atom col)
        - (atom row ⬝ᵥ outside) * (atom col ⬝ᵥ outside))
          * dependency col
        = (∑ col, (atom row ⬝ᵥ atom col) * dependency col)
          - (atom row ⬝ᵥ outside)
            * (∑ col, dependency col * (atom col ⬝ᵥ outside)) := by
              rw [Finset.mul_sum]
              simp_rw [sub_mul, Finset.sum_sub_distrib]
              congr 1
              exact Finset.sum_congr rfl fun col _ => by ring
    _ = 0 := by rw [hgram row, hread]; ring

theorem eq_reading_smul_of_unit_of_unitEnergy
    (vector outside : Fin 3 → ℝ)
    (hvector : vector ⬝ᵥ vector = 1)
    (houtside : outside ⬝ᵥ outside = 1)
    (hdiag : vector ⬝ᵥ vector
      - (vector ⬝ᵥ outside) * (vector ⬝ᵥ outside) = 0) :
    vector = (vector ⬝ᵥ outside) • outside := by
  let residue : Fin 3 → ℝ := vector - (vector ⬝ᵥ outside) • outside
  have hresidueEnergy : residue ⬝ᵥ residue = 0 := by
    simp only [residue, sub_dotProduct, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    rw [dotProduct_comm outside vector, hvector, houtside]
    nlinarith
  have hresidueZero : residue = 0 :=
    eq_zero_of_dotProduct_self_eq_zero_fintype hresidueEnergy
  simpa only [residue, sub_eq_zero] using hresidueZero

/-- **AN ISOLATED UNIT-SHELL VERTEX IS PARALLEL TO THE OUTSIDE ATOM.** -/
theorem atom_eq_reading_smul_outside_of_isolated_unitOutsideDefect
    (atom : Fin 4 → (Fin 3 → ℝ)) (outside : Fin 3 → ℝ)
    (dependency : Fin 4 → ℝ) (hdependencyPos : ∀ index, 0 < dependency index)
    (hdependency : atomBlend atom dependency = 0)
    (hunit : ∀ index, atom index ⬝ᵥ atom index = 1)
    (houtside : outside ⬝ᵥ outside = 1)
    (index : Fin 4)
    (hisolated : ∀ other, other ≠ index →
      unitOutsideDefect atom outside index other = 0) :
    atom index = (atom index ⬝ᵥ outside) • outside := by
  have hkernel := unitOutsideDefect_mulVec_dependency
    atom outside dependency hdependency
  have hdiag := diag_eq_zero_of_posKernel_of_isolated
    (unitOutsideDefect atom outside) dependency hdependencyPos hkernel index hisolated
  change atom index ⬝ᵥ atom index
      - (atom index ⬝ᵥ outside) * (atom index ⬝ᵥ outside) = 0 at hdiag
  exact eq_reading_smul_of_unit_of_unitEnergy
    (atom index) outside (hunit index) houtside hdiag

end Gtz
