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

/-! ## The complete four-label equality-graph alternative -/

/-- The six-square identity behind a positive-kernel four-label Z-matrix. -/
theorem posKernelZMatrix_scaled_energy_eq_fin_four
    (form : Matrix (Fin 4) (Fin 4) ℝ)
    (hsymm : formᵀ = form)
    (kernel : Fin 4 → ℝ) (hkernel : form *ᵥ kernel = 0)
    (probe : Fin 4 → ℝ) :
    kernel 0 * kernel 1 * kernel 2 * kernel 3
        * (probe ⬝ᵥ (form *ᵥ probe))
      = (-form 0 1) * (kernel 2 * kernel 3)
            * (kernel 1 * probe 0 - kernel 0 * probe 1) ^ 2
        + (-form 0 2) * (kernel 1 * kernel 3)
            * (kernel 2 * probe 0 - kernel 0 * probe 2) ^ 2
        + (-form 0 3) * (kernel 1 * kernel 2)
            * (kernel 3 * probe 0 - kernel 0 * probe 3) ^ 2
        + (-form 1 2) * (kernel 0 * kernel 3)
            * (kernel 2 * probe 1 - kernel 1 * probe 2) ^ 2
        + (-form 1 3) * (kernel 0 * kernel 2)
            * (kernel 3 * probe 1 - kernel 1 * probe 3) ^ 2
        + (-form 2 3) * (kernel 0 * kernel 1)
            * (kernel 3 * probe 2 - kernel 2 * probe 3) ^ 2 := by
  have hcomm : ∀ first second, form second first = form first second := by
    intro first second
    exact congrFun (congrFun hsymm first) second
  have hk0 := congrFun hkernel 0
  have hk1 := congrFun hkernel 1
  have hk2 := congrFun hkernel 2
  have hk3 := congrFun hkernel 3
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Pi.zero_apply]
    at hk0 hk1 hk2 hk3
  rw [hcomm 0 1] at hk1
  rw [hcomm 0 2, hcomm 1 2] at hk2
  rw [hcomm 0 3, hcomm 1 3, hcomm 2 3] at hk3
  have hform : probe ⬝ᵥ (form *ᵥ probe)
      = form 0 0 * probe 0 ^ 2 + form 1 1 * probe 1 ^ 2
        + form 2 2 * probe 2 ^ 2 + form 3 3 * probe 3 ^ 2
        + 2 * form 0 1 * probe 0 * probe 1
        + 2 * form 0 2 * probe 0 * probe 2
        + 2 * form 0 3 * probe 0 * probe 3
        + 2 * form 1 2 * probe 1 * probe 2
        + 2 * form 1 3 * probe 1 * probe 3
        + 2 * form 2 3 * probe 2 * probe 3 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four]
    rw [hcomm 0 1, hcomm 0 2, hcomm 0 3, hcomm 1 2, hcomm 1 3,
      hcomm 2 3]
    ring
  rw [hform]
  linear_combination
    (kernel 1 * kernel 2 * kernel 3 * probe 0 ^ 2) * hk0
      + (kernel 0 * kernel 2 * kernel 3 * probe 1 ^ 2) * hk1
      + (kernel 0 * kernel 1 * kernel 3 * probe 2 ^ 2) * hk2
      + (kernel 0 * kernel 1 * kernel 2 * probe 3 ^ 2) * hk3

/-- A strict edge of a four-label positive-kernel Z-matrix makes every two
kernel vectors have the same normalized value at its endpoints. -/
theorem kernel_ratio_eq_of_offDiag_neg_of_pos_kernel_fin_four
    (form : Matrix (Fin 4) (Fin 4) ℝ)
    (hsymm : formᵀ = form)
    (kernel : Fin 4 → ℝ) (hpos : ∀ index, 0 < kernel index)
    (hkernel : form *ᵥ kernel = 0)
    (hoff : ∀ first second, first ≠ second → form first second ≤ 0)
    (probe : Fin 4 → ℝ) (hprobe : form *ᵥ probe = 0)
    (first second : Fin 4) (hne : first ≠ second)
    (hedge : form first second < 0) :
    probe first / kernel first = probe second / kernel second := by
  have hquadZero : probe ⬝ᵥ (form *ᵥ probe) = 0 := by
    rw [hprobe, dotProduct_zero]
  have hscaled := posKernelZMatrix_scaled_energy_eq_fin_four
    form hsymm kernel hkernel probe
  rw [hquadZero, mul_zero] at hscaled
  have hterm : ∀ {a b c d : Fin 4}, a ≠ b →
      0 ≤ (-form a b) * (kernel c * kernel d)
        * (kernel b * probe a - kernel a * probe b) ^ 2 := by
    intro a b c d hab
    exact mul_nonneg
      (mul_nonneg (neg_nonneg.mpr (hoff a b hab))
        (mul_nonneg (hpos c).le (hpos d).le))
      (sq_nonneg _)
  have h01n := hterm (a := (0 : Fin 4)) (b := 1) (c := 2) (d := 3) (by decide)
  have h02n := hterm (a := (0 : Fin 4)) (b := 2) (c := 1) (d := 3) (by decide)
  have h03n := hterm (a := (0 : Fin 4)) (b := 3) (c := 1) (d := 2) (by decide)
  have h12n := hterm (a := (1 : Fin 4)) (b := 2) (c := 0) (d := 3) (by decide)
  have h13n := hterm (a := (1 : Fin 4)) (b := 3) (c := 0) (d := 2) (by decide)
  have h23n := hterm (a := (2 : Fin 4)) (b := 3) (c := 0) (d := 1) (by decide)
  have h01z : (-form 0 1) * (kernel 2 * kernel 3)
      * (kernel 1 * probe 0 - kernel 0 * probe 1) ^ 2 = 0 := by
    nlinarith [hscaled]
  have h02z : (-form 0 2) * (kernel 1 * kernel 3)
      * (kernel 2 * probe 0 - kernel 0 * probe 2) ^ 2 = 0 := by
    nlinarith [hscaled]
  have h03z : (-form 0 3) * (kernel 1 * kernel 2)
      * (kernel 3 * probe 0 - kernel 0 * probe 3) ^ 2 = 0 := by
    nlinarith [hscaled]
  have h12z : (-form 1 2) * (kernel 0 * kernel 3)
      * (kernel 2 * probe 1 - kernel 1 * probe 2) ^ 2 = 0 := by
    nlinarith [hscaled]
  have h13z : (-form 1 3) * (kernel 0 * kernel 2)
      * (kernel 3 * probe 1 - kernel 1 * probe 3) ^ 2 = 0 := by
    nlinarith [hscaled]
  have h23z : (-form 2 3) * (kernel 0 * kernel 1)
      * (kernel 3 * probe 2 - kernel 2 * probe 3) ^ 2 = 0 := by
    nlinarith [hscaled]
  have hratio : ∀ (a b c d : Fin 4),
      (-form a b) * (kernel c * kernel d)
          * (kernel b * probe a - kernel a * probe b) ^ 2 = 0 →
      form a b < 0 →
      probe a / kernel a = probe b / kernel b := by
    intro a b c d hzero hneg
    have hcoeff : (-form a b) * (kernel c * kernel d) ≠ 0 :=
      ne_of_gt (mul_pos (neg_pos.mpr hneg) (mul_pos (hpos c) (hpos d)))
    have hsquare : (kernel b * probe a - kernel a * probe b) ^ 2 = 0 :=
      (mul_eq_zero.mp hzero).resolve_left hcoeff
    have hcross := sq_eq_zero_iff.mp hsquare
    rw [div_eq_div_iff (ne_of_gt (hpos a)) (ne_of_gt (hpos b))]
    nlinarith
  have hcomm : ∀ a b, form b a = form a b := by
    intro a b
    exact congrFun (congrFun hsymm a) b
  fin_cases first <;> fin_cases second
  all_goals try contradiction
  · exact hratio 0 1 2 3 h01z hedge
  · exact hratio 0 2 1 3 h02z hedge
  · exact hratio 0 3 1 2 h03z hedge
  · exact (hratio 0 1 2 3 h01z (by rw [← hcomm 0 1]; exact hedge)).symm
  · exact hratio 1 2 0 3 h12z hedge
  · exact hratio 1 3 0 2 h13z hedge
  · exact (hratio 0 2 1 3 h02z (by rw [← hcomm 0 2]; exact hedge)).symm
  · exact (hratio 1 2 0 3 h12z (by rw [← hcomm 1 2]; exact hedge)).symm
  · exact hratio 2 3 0 1 h23z hedge
  · exact (hratio 0 3 1 2 h03z (by rw [← hcomm 0 3]; exact hedge)).symm
  · exact (hratio 1 3 0 2 h13z (by rw [← hcomm 1 3]; exact hedge)).symm
  · exact (hratio 2 3 0 1 h23z (by rw [← hcomm 2 3]; exact hedge)).symm

/-- Four labels with no isolated edge component and no `2+2` zero cut are
connected for every edge-flat scalar function. -/
theorem finFour_value_constant_of_no_isolated_no_twoCut
    (edge : Fin 4 → Fin 4 → Prop) [DecidableRel edge]
    (hnoisolated : ∀ first, ∃ second, first ≠ second ∧ edge first second)
    (hcut01 : edge 0 2 ∨ edge 0 3 ∨ edge 1 2 ∨ edge 1 3)
    (hcut02 : edge 0 1 ∨ edge 0 3 ∨ edge 2 1 ∨ edge 2 3)
    (hcut03 : edge 0 1 ∨ edge 0 2 ∨ edge 3 1 ∨ edge 3 2)
    (value : Fin 4 → ℝ)
    (hflat : ∀ first second, edge first second → value first = value second) :
    ∀ index, value index = value 0 := by
  by_cases h1 : value 1 = value 0 <;>
    by_cases h2 : value 2 = value 0 <;>
    by_cases h3 : value 3 = value 0
  · intro index
    fin_cases index <;> simp_all
  · exfalso
    obtain ⟨other, hotherNe, hedge⟩ := hnoisolated 3
    have hEq := hflat 3 other hedge
    fin_cases other <;> simp_all
  · exfalso
    obtain ⟨other, hotherNe, hedge⟩ := hnoisolated 2
    have hEq := hflat 2 other hedge
    fin_cases other <;> simp_all
  · exfalso
    rcases hcut01 with hedge | hedge | hedge | hedge <;>
      have := hflat _ _ hedge <;> aesop
  · exfalso
    obtain ⟨other, hotherNe, hedge⟩ := hnoisolated 1
    have hEq := hflat 1 other hedge
    fin_cases other <;> simp_all
  · exfalso
    rcases hcut02 with hedge | hedge | hedge | hedge <;>
      have := hflat _ _ hedge <;> aesop
  · exfalso
    rcases hcut03 with hedge | hedge | hedge | hedge <;>
      have := hflat _ _ hedge <;> aesop
  · exfalso
    obtain ⟨other, hotherNe, hedge⟩ := hnoisolated 0
    have hEq := hflat 0 other hedge
    fin_cases other <;> simp_all

/-- No isolated strict-edge component and no `2+2` zero cut make the kernel
of a four-label positive-kernel Z-matrix one-dimensional. -/
theorem kernel_eq_smul_of_no_isolated_no_twoCut_fin_four
    (form : Matrix (Fin 4) (Fin 4) ℝ)
    (hsymm : formᵀ = form)
    (kernel : Fin 4 → ℝ) (hpos : ∀ index, 0 < kernel index)
    (hkernel : form *ᵥ kernel = 0)
    (hoff : ∀ first second, first ≠ second → form first second ≤ 0)
    (hnoisolated : ∀ first, ∃ second, first ≠ second ∧ form first second < 0)
    (hcut01 : form 0 2 < 0 ∨ form 0 3 < 0 ∨ form 1 2 < 0 ∨ form 1 3 < 0)
    (hcut02 : form 0 1 < 0 ∨ form 0 3 < 0 ∨ form 2 1 < 0 ∨ form 2 3 < 0)
    (hcut03 : form 0 1 < 0 ∨ form 0 2 < 0 ∨ form 3 1 < 0 ∨ form 3 2 < 0)
    (probe : Fin 4 → ℝ) (hprobe : form *ᵥ probe = 0) :
    ∃ scale : ℝ, probe = scale • kernel := by
  classical
  let value : Fin 4 → ℝ := fun index => probe index / kernel index
  have hflat : ∀ first second, form first second < 0 →
      value first = value second := by
    intro first second hedge
    by_cases hne : first = second
    · subst second
      rfl
    · exact kernel_ratio_eq_of_offDiag_neg_of_pos_kernel_fin_four
        form hsymm kernel hpos hkernel hoff probe hprobe first second hne hedge
  have hconstant : ∀ index, value index = value 0 :=
    finFour_value_constant_of_no_isolated_no_twoCut
      (fun first second => form first second < 0)
      hnoisolated hcut01 hcut02 hcut03 value hflat
  let scale : ℝ := value 0
  refine ⟨scale, funext fun index => ?_⟩
  change probe index = scale * kernel index
  rw [show scale = value 0 from rfl, ← hconstant index]
  simp only [value]
  field_simp [ne_of_gt (hpos index)]

/-- The two possible disconnected shapes of a symmetric four-label form:
an isolated row, or one of the three genuine `2+2` zero cuts. -/
def FourKernelDisconnected (form : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  (∃ index, ∀ other, other ≠ index → form index other = 0) ∨
    (form 0 2 = 0 ∧ form 0 3 = 0 ∧ form 1 2 = 0 ∧ form 1 3 = 0) ∨
    (form 0 1 = 0 ∧ form 0 3 = 0 ∧ form 2 1 = 0 ∧ form 2 3 = 0) ∨
    (form 0 1 = 0 ∧ form 0 2 = 0 ∧ form 3 1 = 0 ∧ form 3 2 = 0)

/-- **TWO KERNEL VECTORS FORCE A DISCONNECTED FOUR-LABEL Z-MATRIX.** -/
theorem fourKernelDisconnected_of_not_kernel_smul
    (form : Matrix (Fin 4) (Fin 4) ℝ)
    (hsymm : formᵀ = form)
    (kernel : Fin 4 → ℝ) (hpos : ∀ index, 0 < kernel index)
    (hkernel : form *ᵥ kernel = 0)
    (hoff : ∀ first second, first ≠ second → form first second ≤ 0)
    (probe : Fin 4 → ℝ) (hprobe : form *ᵥ probe = 0)
    (hnotS : ∀ scale : ℝ, probe ≠ scale • kernel) :
    FourKernelDisconnected form := by
  by_contra hconnected
  have hisolated : ¬ ∃ index, ∀ other, other ≠ index → form index other = 0 := by
    intro h
    exact hconnected (Or.inl h)
  have hcutA : ¬ (form 0 2 = 0 ∧ form 0 3 = 0 ∧
      form 1 2 = 0 ∧ form 1 3 = 0) := by
    intro h
    exact hconnected (Or.inr (Or.inl h))
  have hcutB : ¬ (form 0 1 = 0 ∧ form 0 3 = 0 ∧
      form 2 1 = 0 ∧ form 2 3 = 0) := by
    intro h
    exact hconnected (Or.inr (Or.inr (Or.inl h)))
  have hcutC : ¬ (form 0 1 = 0 ∧ form 0 2 = 0 ∧
      form 3 1 = 0 ∧ form 3 2 = 0) := by
    intro h
    exact hconnected (Or.inr (Or.inr (Or.inr h)))
  have hstrict_of_ne : ∀ first second, first ≠ second →
      form first second ≠ 0 → form first second < 0 := by
    intro first second hne hzero
    exact lt_of_le_of_ne (hoff first second hne) hzero
  have hnoisolated : ∀ first, ∃ second,
      first ≠ second ∧ form first second < 0 := by
    intro first
    by_contra hnone
    push Not at hnone
    apply hisolated
    refine ⟨first, fun other hne => ?_⟩
    exact le_antisymm (hoff first other hne.symm)
      (hnone other hne.symm)
  have hcut01 : form 0 2 < 0 ∨ form 0 3 < 0 ∨
      form 1 2 < 0 ∨ form 1 3 < 0 := by
    by_cases h02 : form 0 2 = 0
    · by_cases h03 : form 0 3 = 0
      · by_cases h12 : form 1 2 = 0
        · exact Or.inr (Or.inr (Or.inr
            (hstrict_of_ne 1 3 (by decide) (fun h13 => hcutA ⟨h02, h03, h12, h13⟩))))
        · exact Or.inr (Or.inr (Or.inl (hstrict_of_ne 1 2 (by decide) h12)))
      · exact Or.inr (Or.inl (hstrict_of_ne 0 3 (by decide) h03))
    · exact Or.inl (hstrict_of_ne 0 2 (by decide) h02)
  have hcut02 : form 0 1 < 0 ∨ form 0 3 < 0 ∨
      form 2 1 < 0 ∨ form 2 3 < 0 := by
    by_cases h01 : form 0 1 = 0
    · by_cases h03 : form 0 3 = 0
      · by_cases h21 : form 2 1 = 0
        · exact Or.inr (Or.inr (Or.inr
            (hstrict_of_ne 2 3 (by decide) (fun h23 => hcutB ⟨h01, h03, h21, h23⟩))))
        · exact Or.inr (Or.inr (Or.inl (hstrict_of_ne 2 1 (by decide) h21)))
      · exact Or.inr (Or.inl (hstrict_of_ne 0 3 (by decide) h03))
    · exact Or.inl (hstrict_of_ne 0 1 (by decide) h01)
  have hcut03 : form 0 1 < 0 ∨ form 0 2 < 0 ∨
      form 3 1 < 0 ∨ form 3 2 < 0 := by
    by_cases h01 : form 0 1 = 0
    · by_cases h02 : form 0 2 = 0
      · by_cases h31 : form 3 1 = 0
        · exact Or.inr (Or.inr (Or.inr
            (hstrict_of_ne 3 2 (by decide) (fun h32 => hcutC ⟨h01, h02, h31, h32⟩))))
        · exact Or.inr (Or.inr (Or.inl (hstrict_of_ne 3 1 (by decide) h31)))
      · exact Or.inr (Or.inl (hstrict_of_ne 0 2 (by decide) h02))
    · exact Or.inl (hstrict_of_ne 0 1 (by decide) h01)
  obtain ⟨scale, hscale⟩ := kernel_eq_smul_of_no_isolated_no_twoCut_fin_four
    form hsymm kernel hpos hkernel hoff hnoisolated hcut01 hcut02 hcut03 probe hprobe
  exact hnotS scale hscale

/-! ## Direct second kernels of the two selector defects -/

/-- A coefficient representation of a half-energy outside vector is a second
kernel vector of the normalized selector defect. -/
theorem heavyOutsideDefect_mulVec_representation_halfEnergy
    (atom : Fin 4 → (Fin 3 → ℝ)) (outside : Fin 3 → ℝ)
    (coefficient : Fin 4 → ℝ)
    (hblend : atomBlend atom coefficient = outside)
    (hhalf : outside ⬝ᵥ outside = 1 / 2) :
    heavyOutsideDefect atom outside *ᵥ coefficient = 0 := by
  have hread : ∑ index, coefficient index * (atom index ⬝ᵥ outside) = 1 / 2 := by
    have hdot := atomBlend_dot atom coefficient outside
    rw [hblend, hhalf] at hdot
    exact hdot.symm
  have hgram : ∀ row,
      ∑ col, (atom row ⬝ᵥ atom col) * coefficient col
        = atom row ⬝ᵥ outside := by
    intro row
    have hdot := atomBlend_dot atom coefficient (atom row)
    rw [hblend] at hdot
    calc
      ∑ col, (atom row ⬝ᵥ atom col) * coefficient col
          = ∑ col, coefficient col * (atom col ⬝ᵥ atom row) := by
              refine Finset.sum_congr rfl fun col _ => ?_
              rw [dotProduct_comm (atom row) (atom col)]
              ring
      _ = outside ⬝ᵥ atom row := hdot.symm
      _ = atom row ⬝ᵥ outside := dotProduct_comm outside (atom row)
  funext row
  change ∑ col, ((atom row ⬝ᵥ atom col)
    - 2 * (atom row ⬝ᵥ outside) * (atom col ⬝ᵥ outside))
      * coefficient col = 0
  calc
    ∑ col, ((atom row ⬝ᵥ atom col)
        - 2 * (atom row ⬝ᵥ outside) * (atom col ⬝ᵥ outside))
          * coefficient col
        = (∑ col, (atom row ⬝ᵥ atom col) * coefficient col)
          - 2 * (atom row ⬝ᵥ outside)
            * (∑ col, coefficient col * (atom col ⬝ᵥ outside)) := by
              rw [Finset.mul_sum]
              simp_rw [sub_mul, Finset.sum_sub_distrib]
              congr 1
              exact Finset.sum_congr rfl fun col _ => by ring
    _ = 0 := by rw [hgram row, hread]; ring

theorem unitOutsideDefect_transpose
    (atom : Fin 4 → (Fin 3 → ℝ)) (outside : Fin 3 → ℝ) :
    (unitOutsideDefect atom outside)ᵀ = unitOutsideDefect atom outside := by
  ext first second
  simp only [unitOutsideDefect, Matrix.transpose_apply]
  rw [dotProduct_comm (atom second) (atom first)]
  ring

/-- A coefficient representation of a unit outside vector is a second kernel
vector of the unit-shell selector defect. -/
theorem unitOutsideDefect_mulVec_representation
    (atom : Fin 4 → (Fin 3 → ℝ)) (outside : Fin 3 → ℝ)
    (coefficient : Fin 4 → ℝ)
    (hblend : atomBlend atom coefficient = outside)
    (hunit : outside ⬝ᵥ outside = 1) :
    unitOutsideDefect atom outside *ᵥ coefficient = 0 := by
  have hread : ∑ index, coefficient index * (atom index ⬝ᵥ outside) = 1 := by
    have hdot := atomBlend_dot atom coefficient outside
    rw [hblend, hunit] at hdot
    exact hdot.symm
  have hgram : ∀ row,
      ∑ col, (atom row ⬝ᵥ atom col) * coefficient col
        = atom row ⬝ᵥ outside := by
    intro row
    have hdot := atomBlend_dot atom coefficient (atom row)
    rw [hblend] at hdot
    calc
      ∑ col, (atom row ⬝ᵥ atom col) * coefficient col
          = ∑ col, coefficient col * (atom col ⬝ᵥ atom row) := by
              refine Finset.sum_congr rfl fun col _ => ?_
              rw [dotProduct_comm (atom row) (atom col)]
              ring
      _ = outside ⬝ᵥ atom row := hdot.symm
      _ = atom row ⬝ᵥ outside := dotProduct_comm outside (atom row)
  funext row
  change ∑ col, ((atom row ⬝ᵥ atom col)
    - (atom row ⬝ᵥ outside) * (atom col ⬝ᵥ outside))
      * coefficient col = 0
  calc
    ∑ col, ((atom row ⬝ᵥ atom col)
        - (atom row ⬝ᵥ outside) * (atom col ⬝ᵥ outside))
          * coefficient col
        = (∑ col, (atom row ⬝ᵥ atom col) * coefficient col)
          - (atom row ⬝ᵥ outside)
            * (∑ col, coefficient col * (atom col ⬝ᵥ outside)) := by
              rw [Finset.mul_sum]
              simp_rw [sub_mul, Finset.sum_sub_distrib]
              congr 1
              exact Finset.sum_congr rfl fun col _ => by ring
    _ = 0 := by rw [hgram row, hread]; ring

/-- **THE UNIT-SHELL EQUALITY GRAPH EXHAUSTION.**  A represented unit outside
vector gives a second kernel direction.  Therefore its nonpositive selector
defect has either an isolated row or one of the three explicit `2+2` cuts. -/
theorem unitOutsideDefect_disconnected
    (atom : Fin 4 → (Fin 3 → ℝ)) (outside : Fin 3 → ℝ)
    (dependency coefficient : Fin 4 → ℝ)
    (hdependencyPos : ∀ index, 0 < dependency index)
    (hdependency : atomBlend atom dependency = 0)
    (hcoefficient : atomBlend atom coefficient = outside)
    (houtside : outside ⬝ᵥ outside = 1)
    (hoff : ∀ first second, first ≠ second →
      unitOutsideDefect atom outside first second ≤ 0) :
    FourKernelDisconnected (unitOutsideDefect atom outside) := by
  have hdepKernel := unitOutsideDefect_mulVec_dependency
    atom outside dependency hdependency
  have hcoeffKernel := unitOutsideDefect_mulVec_representation
    atom outside coefficient hcoefficient houtside
  have hnotS : ∀ scale : ℝ, coefficient ≠ scale • dependency := by
    intro scale hscale
    have hblendScale : atomBlend atom (scale • dependency)
        = scale • atomBlend atom dependency := by
      funext coord
      simp only [atomBlend_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun index _ => by ring
    have houtsideZero : outside = 0 := by
      calc
        outside = atomBlend atom coefficient := hcoefficient.symm
        _ = atomBlend atom (scale • dependency) := by rw [hscale]
        _ = scale • atomBlend atom dependency := hblendScale
        _ = 0 := by rw [hdependency, smul_zero]
    rw [houtsideZero, zero_dotProduct] at houtside
    norm_num at houtside
  exact fourKernelDisconnected_of_not_kernel_smul
    (unitOutsideDefect atom outside) (unitOutsideDefect_transpose atom outside)
    dependency hdependencyPos hdepKernel hoff coefficient hcoeffKernel hnotS

/-- **THE ISOLATED BRANCH IS PARALLEL; ONLY A `2+2` CUT REMAINS.** -/
theorem unitOutsideDefect_parallel_or_twoCut
    (atom : Fin 4 → (Fin 3 → ℝ)) (outside : Fin 3 → ℝ)
    (dependency coefficient : Fin 4 → ℝ)
    (hdependencyPos : ∀ index, 0 < dependency index)
    (hdependency : atomBlend atom dependency = 0)
    (hcoefficient : atomBlend atom coefficient = outside)
    (hatomUnit : ∀ index, atom index ⬝ᵥ atom index = 1)
    (houtside : outside ⬝ᵥ outside = 1)
    (hoff : ∀ first second, first ≠ second →
      unitOutsideDefect atom outside first second ≤ 0) :
    (∃ index, atom index = (atom index ⬝ᵥ outside) • outside) ∨
      (unitOutsideDefect atom outside 0 2 = 0 ∧
        unitOutsideDefect atom outside 0 3 = 0 ∧
        unitOutsideDefect atom outside 1 2 = 0 ∧
        unitOutsideDefect atom outside 1 3 = 0) ∨
      (unitOutsideDefect atom outside 0 1 = 0 ∧
        unitOutsideDefect atom outside 0 3 = 0 ∧
        unitOutsideDefect atom outside 2 1 = 0 ∧
        unitOutsideDefect atom outside 2 3 = 0) ∨
      (unitOutsideDefect atom outside 0 1 = 0 ∧
        unitOutsideDefect atom outside 0 2 = 0 ∧
        unitOutsideDefect atom outside 3 1 = 0 ∧
        unitOutsideDefect atom outside 3 2 = 0) := by
  rcases unitOutsideDefect_disconnected atom outside dependency coefficient
      hdependencyPos hdependency hcoefficient houtside hoff with
    ⟨index, hisolated⟩ | hcut
  · exact Or.inl ⟨index,
      atom_eq_reading_smul_outside_of_isolated_unitOutsideDefect
        atom outside dependency hdependencyPos hdependency hatomUnit houtside
        index hisolated⟩
  · exact Or.inr hcut

/-! ## Geometric meaning of a `2+2` cut -/

/-- Orthogonal projection of one block atom away from a unit outside atom. -/
def unitOutsideShadow (atom : Fin 4 → (Fin 3 → ℝ))
    (outside : Fin 3 → ℝ) (index : Fin 4) : Fin 3 → ℝ :=
  atom index - (atom index ⬝ᵥ outside) • outside

theorem unitOutsideShadow_dot_outside
    (atom : Fin 4 → (Fin 3 → ℝ)) (outside : Fin 3 → ℝ)
    (houtside : outside ⬝ᵥ outside = 1) (index : Fin 4) :
    unitOutsideShadow atom outside index ⬝ᵥ outside = 0 := by
  simp only [unitOutsideShadow, sub_dotProduct, smul_dotProduct, smul_eq_mul,
    houtside, mul_one, sub_self]

theorem unitOutsideShadow_pairing
    (atom : Fin 4 → (Fin 3 → ℝ)) (outside : Fin 3 → ℝ)
    (houtside : outside ⬝ᵥ outside = 1) (first second : Fin 4) :
    unitOutsideShadow atom outside first ⬝ᵥ
        unitOutsideShadow atom outside second
      = unitOutsideDefect atom outside first second := by
  simp only [unitOutsideShadow, unitOutsideDefect, sub_dotProduct,
    dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, houtside]
  rw [dotProduct_comm outside (atom second)]
  ring

theorem tripleBracket_unitOutsideShadow
    (atom : Fin 4 → (Fin 3 → ℝ)) (outside : Fin 3 → ℝ)
    (first second : Fin 4) :
    tripleBracket (unitOutsideShadow atom outside first)
        (unitOutsideShadow atom outside second) outside
      = tripleBracket (atom first) (atom second) outside := by
  simp only [unitOutsideShadow, tripleBracket_eq, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul]
  ring

/-- A zero cross block of the selector defect says that either one of the two
chosen pole shadows vanishes (an actual parallel atom), or both paired block
planes contain the outside vector. -/
theorem parallel_or_pairBrackets_zero_of_unitOutsideDefect_cut
    (atom : Fin 4 → (Fin 3 → ℝ)) (outside : Fin 3 → ℝ)
    (houtside : outside ⬝ᵥ outside = 1)
    (first second third fourth : Fin 4)
    (hfirstThird : unitOutsideDefect atom outside first third = 0)
    (hfirstFourth : unitOutsideDefect atom outside first fourth = 0)
    (hsecondThird : unitOutsideDefect atom outside second third = 0) :
    atom first = (atom first ⬝ᵥ outside) • outside ∨
      atom third = (atom third ⬝ᵥ outside) • outside ∨
      (tripleBracket (atom first) (atom second) outside = 0 ∧
        tripleBracket (atom third) (atom fourth) outside = 0) := by
  let shadow := unitOutsideShadow atom outside
  by_cases hfirstZero : shadow first = 0
  · exact Or.inl (by simpa only [shadow, unitOutsideShadow, sub_eq_zero]
      using hfirstZero)
  by_cases hthirdZero : shadow third = 0
  · exact Or.inr (Or.inl (by simpa only [shadow, unitOutsideShadow, sub_eq_zero]
      using hthirdZero))
  right
  right
  have hshadowOutside : ∀ index, shadow index ⬝ᵥ outside = 0 := by
    intro index
    exact unitOutsideShadow_dot_outside atom outside houtside index
  have hshadowPair : ∀ a b,
      shadow a ⬝ᵥ shadow b = unitOutsideDefect atom outside a b := by
    intro a b
    exact unitOutsideShadow_pairing atom outside houtside a b
  have hdefectComm : ∀ a b, unitOutsideDefect atom outside b a
      = unitOutsideDefect atom outside a b := by
    intro a b
    exact congrFun (congrFun (unitOutsideDefect_transpose atom outside) a) b
  constructor
  · have hzero := tripleBracket_eq_zero_of_pole_orthogonal
        (shadow first) (shadow second) outside
        (dotProduct_self_pos hthirdZero)
        (by rw [hshadowPair, hfirstThird])
        (by rw [hshadowPair, hsecondThird])
        (by rw [dotProduct_comm, hshadowOutside])
    rw [tripleBracket_unitOutsideShadow atom outside first second] at hzero
    exact hzero
  · have hzero := tripleBracket_eq_zero_of_pole_orthogonal
        (shadow third) (shadow fourth) outside
        (dotProduct_self_pos hfirstZero)
        (by rw [hshadowPair, hdefectComm first third, hfirstThird])
        (by rw [hshadowPair, hdefectComm first fourth, hfirstFourth])
        (by rw [dotProduct_comm, hshadowOutside])
    rw [tripleBracket_unitOutsideShadow atom outside third fourth] at hzero
    exact hzero

/-- **THE COMPLETE GEOMETRIC EQUALITY ALTERNATIVE.**  At a represented unit
outside vector, a nonpositive selector defect either gives an actual parallel
block atom, or the outside vector lies in both pair planes of one of the three
partitions of the four block labels. -/
theorem unitOutsideDefect_parallel_or_pairPlanes
    (atom : Fin 4 → (Fin 3 → ℝ)) (outside : Fin 3 → ℝ)
    (dependency coefficient : Fin 4 → ℝ)
    (hdependencyPos : ∀ index, 0 < dependency index)
    (hdependency : atomBlend atom dependency = 0)
    (hcoefficient : atomBlend atom coefficient = outside)
    (hatomUnit : ∀ index, atom index ⬝ᵥ atom index = 1)
    (houtside : outside ⬝ᵥ outside = 1)
    (hoff : ∀ first second, first ≠ second →
      unitOutsideDefect atom outside first second ≤ 0) :
    (∃ index, atom index = (atom index ⬝ᵥ outside) • outside) ∨
      (tripleBracket (atom 0) (atom 1) outside = 0 ∧
        tripleBracket (atom 2) (atom 3) outside = 0) ∨
      (tripleBracket (atom 0) (atom 2) outside = 0 ∧
        tripleBracket (atom 1) (atom 3) outside = 0) ∨
      (tripleBracket (atom 0) (atom 3) outside = 0 ∧
        tripleBracket (atom 1) (atom 2) outside = 0) := by
  rcases unitOutsideDefect_parallel_or_twoCut atom outside dependency coefficient
      hdependencyPos hdependency hcoefficient hatomUnit houtside hoff with
    hparallel | hcut
  · exact Or.inl hparallel
  rcases hcut with hcut | hcut | hcut
  · rcases parallel_or_pairBrackets_zero_of_unitOutsideDefect_cut
      atom outside houtside 0 1 2 3 hcut.1 hcut.2.1 hcut.2.2.1 with
      hpar | hpar | hplanes
    · exact Or.inl ⟨0, hpar⟩
    · exact Or.inl ⟨2, hpar⟩
    · exact Or.inr (Or.inl hplanes)
  · rcases parallel_or_pairBrackets_zero_of_unitOutsideDefect_cut
      atom outside houtside 0 2 1 3 hcut.1 hcut.2.1 hcut.2.2.1 with
      hpar | hpar | hplanes
    · exact Or.inl ⟨0, hpar⟩
    · exact Or.inl ⟨1, hpar⟩
    · exact Or.inr (Or.inr (Or.inl hplanes))
  · rcases parallel_or_pairBrackets_zero_of_unitOutsideDefect_cut
      atom outside houtside 0 3 1 2 hcut.1 hcut.2.1 hcut.2.2.1 with
      hpar | hpar | hplanes
    · exact Or.inl ⟨0, hpar⟩
    · exact Or.inl ⟨1, hpar⟩
    · exact Or.inr (Or.inr (Or.inr hplanes))

/-! ## The two-outside partition collision -/

/-- Two independent outside vectors cannot lie in the same two pair planes
of a positive four-vector total gap. -/
theorem false_of_two_outside_same_pairPlanes
    (a b c d y z : Fin 3 → ℝ)
    (hgap : (atomMatrix a + atomMatrix b + atomMatrix c + atomMatrix d
      - (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosDef)
    (hab : 0 < pairGramDet a b) (hcd : 0 < pairGramDet c d)
    (hyz : 0 < pairGramDet y z)
    (haby : tripleBracket a b y = 0) (habz : tripleBracket a b z = 0)
    (hcdy : tripleBracket c d y = 0) (hcdz : tripleBracket c d z = 0) : False := by
  let nAB := bracketNormal a b
  let nCD := bracketNormal c d
  let nYZ := bracketNormal y z
  have hnABPos : 0 < nAB ⬝ᵥ nAB := by
    simpa only [nAB, bracketNormal_self_dotProduct, pairGramDet] using hab
  have hnCDPos : 0 < nCD ⬝ᵥ nCD := by
    simpa only [nCD, bracketNormal_self_dotProduct, pairGramDet] using hcd
  have hnYZPos : 0 < nYZ ⬝ᵥ nYZ := by
    simpa only [nYZ, bracketNormal_self_dotProduct, pairGramDet] using hyz
  have hnABNe : nAB ≠ 0 := by
    intro hzero
    rw [hzero, zero_dotProduct] at hnABPos
    linarith
  have hnCDNe : nCD ≠ 0 := by
    intro hzero
    rw [hzero, zero_dotProduct] at hnCDPos
    linarith
  have hnYZNe : nYZ ≠ 0 := by
    intro hzero
    rw [hzero, zero_dotProduct] at hnYZPos
    linarith
  have hyAB : y ⬝ᵥ nAB = 0 := by
    rw [dotProduct_comm, ← tripleBracket_eq_bracketNormal_dotProduct]
    exact haby
  have hzAB : z ⬝ᵥ nAB = 0 := by
    rw [dotProduct_comm, ← tripleBracket_eq_bracketNormal_dotProduct]
    exact habz
  have hyCD : y ⬝ᵥ nCD = 0 := by
    rw [dotProduct_comm, ← tripleBracket_eq_bracketNormal_dotProduct]
    exact hcdy
  have hzCD : z ⬝ᵥ nCD = 0 := by
    rw [dotProduct_comm, ← tripleBracket_eq_bracketNormal_dotProduct]
    exact hcdz
  have hresolveAB := smul_eq_smul_crossAxis_of_orthogonal_pair y z nAB hyAB hzAB
  have hresolveCD := smul_eq_smul_crossAxis_of_orthogonal_pair y z nCD hyCD hzCD
  change (nYZ ⬝ᵥ nYZ) • nAB = (nAB ⬝ᵥ nYZ) • nYZ at hresolveAB
  change (nYZ ⬝ᵥ nYZ) • nCD = (nCD ⬝ᵥ nYZ) • nYZ at hresolveCD
  have hcoeffAB : nAB ⬝ᵥ nYZ ≠ 0 := by
    intro hzero
    rw [hzero, zero_smul] at hresolveAB
    have hnABZero : nAB = 0 :=
      (smul_eq_zero.mp hresolveAB).resolve_left (ne_of_gt hnYZPos)
    exact hnABNe hnABZero
  have hcoeffCD : nCD ⬝ᵥ nYZ ≠ 0 := by
    intro hzero
    rw [hzero, zero_smul] at hresolveCD
    have hnCDZero : nCD = 0 :=
      (smul_eq_zero.mp hresolveCD).resolve_left (ne_of_gt hnYZPos)
    exact hnCDNe hnCDZero
  have hdotZero_of_AB : ∀ vector, vector ⬝ᵥ nAB = 0 → vector ⬝ᵥ nYZ = 0 := by
    intro vector hvector
    have hdot := congrArg (fun probe : Fin 3 → ℝ => vector ⬝ᵥ probe) hresolveAB
    simp only [dotProduct_smul, smul_eq_mul, hvector, mul_zero] at hdot
    exact (mul_eq_zero.mp hdot.symm).resolve_left hcoeffAB
  have hdotZero_of_CD : ∀ vector, vector ⬝ᵥ nCD = 0 → vector ⬝ᵥ nYZ = 0 := by
    intro vector hvector
    have hdot := congrArg (fun probe : Fin 3 → ℝ => vector ⬝ᵥ probe) hresolveCD
    simp only [dotProduct_smul, smul_eq_mul, hvector, mul_zero] at hdot
    exact (mul_eq_zero.mp hdot.symm).resolve_left hcoeffCD
  have ha : a ⬝ᵥ nYZ = 0 :=
    hdotZero_of_AB a (dotProduct_bracketNormal_left a b)
  have hb : b ⬝ᵥ nYZ = 0 :=
    hdotZero_of_AB b (dotProduct_bracketNormal_right a b)
  have hc : c ⬝ᵥ nYZ = 0 :=
    hdotZero_of_CD c (dotProduct_bracketNormal_left c d)
  have hd : d ⬝ᵥ nYZ = 0 :=
    hdotZero_of_CD d (dotProduct_bracketNormal_right c d)
  have hgapRead := (Matrix.posDef_iff_dotProduct_mulVec.mp hgap).2 hnYZNe
  rw [star_trivial] at hgapRead
  have hshape : nYZ ⬝ᵥ
      ((atomMatrix a + atomMatrix b + atomMatrix c + atomMatrix d
        - (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ nYZ)
      = -(nYZ ⬝ᵥ nYZ) := by
    simp only [Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_sub,
      dotProduct_add, Matrix.one_mulVec, dotProduct_atomMatrix_mulVec,
      ha, hb, hc, hd]
    norm_num
  rw [hshape] at hgapRead
  linarith

/-- **TWO OUTSIDE EQUALITY DEFECTS MUST CHOOSE DIFFERENT CUTS.**  Under pair
independence and a positive four-block gap, the three same-partition cases are
impossible, while a parallel branch is excluded pointwise. -/
theorem two_unitOutsideDefects_distinct_pairPlanes
    (atom : Fin 4 → (Fin 3 → ℝ)) (left right : Fin 3 → ℝ)
    (dependency leftCoeff rightCoeff : Fin 4 → ℝ)
    (hdependencyPos : ∀ index, 0 < dependency index)
    (hdependency : atomBlend atom dependency = 0)
    (hleftCoeff : atomBlend atom leftCoeff = left)
    (hrightCoeff : atomBlend atom rightCoeff = right)
    (hatomUnit : ∀ index, atom index ⬝ᵥ atom index = 1)
    (hleftUnit : left ⬝ᵥ left = 1) (hrightUnit : right ⬝ᵥ right = 1)
    (hoffLeft : ∀ first second, first ≠ second →
      unitOutsideDefect atom left first second ≤ 0)
    (hoffRight : ∀ first second, first ≠ second →
      unitOutsideDefect atom right first second ≤ 0)
    (hgap : ((∑ index, atomMatrix (atom index))
      - (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosDef)
    (hblockPair : ∀ first second, first ≠ second →
      0 < pairGramDet (atom first) (atom second))
    (hleftPair : ∀ index, 0 < pairGramDet (atom index) left)
    (hrightPair : ∀ index, 0 < pairGramDet (atom index) right)
    (houtsidePair : 0 < pairGramDet left right) :
    ((tripleBracket (atom 0) (atom 1) left = 0 ∧
        tripleBracket (atom 2) (atom 3) left = 0) ∧
      (tripleBracket (atom 0) (atom 2) right = 0 ∧
        tripleBracket (atom 1) (atom 3) right = 0)) ∨
    ((tripleBracket (atom 0) (atom 1) left = 0 ∧
        tripleBracket (atom 2) (atom 3) left = 0) ∧
      (tripleBracket (atom 0) (atom 3) right = 0 ∧
        tripleBracket (atom 1) (atom 2) right = 0)) ∨
    ((tripleBracket (atom 0) (atom 2) left = 0 ∧
        tripleBracket (atom 1) (atom 3) left = 0) ∧
      (tripleBracket (atom 0) (atom 1) right = 0 ∧
        tripleBracket (atom 2) (atom 3) right = 0)) ∨
    ((tripleBracket (atom 0) (atom 2) left = 0 ∧
        tripleBracket (atom 1) (atom 3) left = 0) ∧
      (tripleBracket (atom 0) (atom 3) right = 0 ∧
        tripleBracket (atom 1) (atom 2) right = 0)) ∨
    ((tripleBracket (atom 0) (atom 3) left = 0 ∧
        tripleBracket (atom 1) (atom 2) left = 0) ∧
      (tripleBracket (atom 0) (atom 1) right = 0 ∧
        tripleBracket (atom 2) (atom 3) right = 0)) ∨
    ((tripleBracket (atom 0) (atom 3) left = 0 ∧
        tripleBracket (atom 1) (atom 2) left = 0) ∧
      (tripleBracket (atom 0) (atom 2) right = 0 ∧
        tripleBracket (atom 1) (atom 3) right = 0)) := by
  have hleftPlanes := unitOutsideDefect_parallel_or_pairPlanes atom left
    dependency leftCoeff hdependencyPos hdependency hleftCoeff hatomUnit
    hleftUnit hoffLeft
  have hrightPlanes := unitOutsideDefect_parallel_or_pairPlanes atom right
    dependency rightCoeff hdependencyPos hdependency hrightCoeff hatomUnit
    hrightUnit hoffRight
  rcases hleftPlanes with ⟨index, hparallel⟩ | hleftPlanes
  · have hp := hleftPair index
    rw [hparallel, pairGramDet_comm, pairGramDet_smul_self] at hp
    linarith
  rcases hrightPlanes with ⟨index, hparallel⟩ | hrightPlanes
  · have hp := hrightPair index
    rw [hparallel, pairGramDet_comm, pairGramDet_smul_self] at hp
    linarith
  have hgapExpanded :
      (atomMatrix (atom 0) + atomMatrix (atom 1) + atomMatrix (atom 2)
        + atomMatrix (atom 3) - (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosDef := by
    convert hgap using 1
    rw [Fin.sum_univ_four]
  have hgapB :
      (atomMatrix (atom 0) + atomMatrix (atom 2) + atomMatrix (atom 1)
        + atomMatrix (atom 3) - (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosDef := by
    simpa only [add_assoc, add_left_comm, add_comm] using hgapExpanded
  have hgapC :
      (atomMatrix (atom 0) + atomMatrix (atom 3) + atomMatrix (atom 1)
        + atomMatrix (atom 2) - (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosDef := by
    simpa only [add_assoc, add_left_comm, add_comm] using hgapExpanded
  rcases hleftPlanes with hleftA | hleftB | hleftC <;>
    rcases hrightPlanes with hrightA | hrightB | hrightC
  · exact (false_of_two_outside_same_pairPlanes
      (atom 0) (atom 1) (atom 2) (atom 3) left right hgapExpanded
      (hblockPair 0 1 (by decide)) (hblockPair 2 3 (by decide)) houtsidePair
      hleftA.1 hrightA.1 hleftA.2 hrightA.2).elim
  · exact Or.inl ⟨hleftA, hrightB⟩
  · exact Or.inr (Or.inl ⟨hleftA, hrightC⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hleftB, hrightA⟩))
  · exact (false_of_two_outside_same_pairPlanes
      (atom 0) (atom 2) (atom 1) (atom 3) left right hgapB
      (hblockPair 0 2 (by decide)) (hblockPair 1 3 (by decide)) houtsidePair
      hleftB.1 hrightB.1 hleftB.2 hrightB.2).elim
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hleftB, hrightC⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hleftC, hrightA⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hleftC, hrightB⟩))))
  · exact (false_of_two_outside_same_pairPlanes
      (atom 0) (atom 3) (atom 1) (atom 2) left right hgapC
      (hblockPair 0 3 (by decide)) (hblockPair 1 2 (by decide)) houtsidePair
      hleftC.1 hrightC.1 hleftC.2 hrightC.2).elim

/-- The intersection line of a pair-plane partition is the corresponding
partial sum of any four-vector dependency. -/
theorem partialDependency_eq_smul_outside_of_pairPlanes
    (a b c d outside : Fin 3 → ℝ) (alpha beta gamma delta : ℝ)
    (hgap : (atomMatrix a + atomMatrix b + atomMatrix c + atomMatrix d
      - (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosDef)
    (hab : 0 < pairGramDet a b) (hcd : 0 < pairGramDet c d)
    (hdependency : alpha • a + beta • b + gamma • c + delta • d = 0)
    (houtsideNe : outside ≠ 0)
    (haby : tripleBracket a b outside = 0)
    (hcdy : tripleBracket c d outside = 0) :
    ∃ ratio : ℝ, alpha • a + beta • b = ratio • outside := by
  let partialVec : Fin 3 → ℝ := alpha • a + beta • b
  have hpartialAB : tripleBracket a b partialVec = 0 := by
    simp only [partialVec, tripleBracket_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hpartialOther : partialVec = -(gamma • c + delta • d) := by
    change alpha • a + beta • b = -(gamma • c + delta • d)
    apply eq_neg_of_add_eq_zero_left
    simpa only [add_assoc] using hdependency
  have hpartialCD : tripleBracket c d partialVec = 0 := by
    rw [hpartialOther]
    simp only [tripleBracket_eq, Pi.neg_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  have hpairZero : pairGramDet outside partialVec = 0 := by
    by_contra hnonzero
    have hpairPos : 0 < pairGramDet outside partialVec :=
      lt_of_le_of_ne (pairGramDet_nonneg outside partialVec) (Ne.symm hnonzero)
    exact false_of_two_outside_same_pairPlanes a b c d outside partialVec hgap hab hcd
      hpairPos haby hpartialAB hcdy hpartialCD
  simpa only [partialVec] using
    exists_smul_of_pairGramDet_eq_zero houtsideNe hpairZero

end Gtz
