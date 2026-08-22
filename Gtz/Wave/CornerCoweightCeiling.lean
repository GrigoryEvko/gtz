import Gtz.Wave.OutsideFrameLaws
import Gtz.Wave.CornerReducedSystem
import Gtz.Wave.CorankStratumCollapse
import Gtz.Wave.CoweightedMemberLedger
import Gtz.Design.OneDeterminantReduction

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The co-weight system of a corank-two corner, its ceiling, and the death of the
# floor/ceiling pincer

A **corner** of a `(6,3)` design is a triple `C` whose gap is rank one,
`S_C − 1 = lam · u uᵀ`.  Three laws about it are already in the tree and are
used, not re-proved, here:

* `Gtz.coweighted_member_sum_eq` — Parseval writes the co-weighted members of a
  subset as its gap plus the excluded weighted atoms.  At a corner the gap IS the
  axis, so that identity becomes
  `Σ_{a ∈ C} (1 − t_a) g_a g_aᵀ = lam · u uᵀ + Σ_{d ∈ Cᶜ} t_d g_d g_dᵀ`;
* `Gtz.outside_leverage_adj` — the complement triple is orthonormal in its own
  adjugate metric, `g_dᵀ adj(S_out) g_e = det(S_out)·[d = e]`.  That makes the
  complement a BASIS and gives every vector canonical **outside coordinates**;
* `Gtz.corner_backgroundLaw_of_isTie` — at a tie the gap scale is floored by the
  background, `1 ≤ lam · (u ⬝ᵥ (S_all − 2·1)⁻¹ u)`.

## The co-weight system in outside coordinates

Read the co-weight identity between two outside dual vectors.  The outside block
collapses by the leverage law to a single diagonal entry, and what is left is

  `Σ_{a ∈ C} (1 − t_a) φ_{da} φ_{ea} = lam · ψ_d ψ_e + t_d · det(S_out)² · [d = e]`
  (`Gtz.corner_coweight_reading`),

with `φ_{da} = g_dᵀ adj(S_out) g_a` and `ψ_d = g_dᵀ adj(S_out) u`.  Nothing is
assumed about `S_out`: at a coplanar complement the determinant vanishes and the
identity degenerates rather than fails, so the coplanar branch needs no proviso.
The three inside co-weights, the gap scale and one outside weight are the only
scalars that occur — the six-atom design has been reduced to a `3 × 3` table.

## The ceiling

The off-diagonal part of that table is three equations in the three inside
co-weights whose coefficients come from the atoms alone and whose right side is
linear in `lam`.  Rather than invert a determinant, the ceiling is stated through
an **isolating pair functional**: a `y` vanishing on the diagonal with
`Σ_{d,e} y_{de} φ_{da} φ_{ea} = [a = a₀]`.  Against such a `y` the system reads
off one co-weight exactly,

  `1 − t_{a₀} = lam · Σ_{d,e} y_{de} ψ_d ψ_e`   (`Gtz.corner_coweight_isolate`),

so positivity of `t_{a₀}` and the bound `t_{a₀} < 1` pin the product in the open
unit interval:

  **`0 < lam · Σ_{d,e} y_{de} ψ_d ψ_e < 1`**
  (`Gtz.corner_gapScale_window_isolating`).

An isolating functional exists exactly when the pair coefficient matrix is
invertible, so the degenerate branch of the Cramer solve is not a gap in the
statement — it is the branch where the hypothesis is unsatisfiable and the
theorem says nothing.  The cap comes from ONE weight, so it degrades to nothing
exactly as that weight reaches zero, which is the only shape a bound on this cell
can have.

With one isolating functional for each of the three inside atoms the gap scale
leaves the system altogether (`Gtz.corner_lamFree_positivity`): every outside
label satisfies `ψ_d² < Σ_a Q_a φ_{da}²`, an inequality among readings of the
atoms in their own outside metric with no `lam` anywhere.  What forces the
strictness there is the positivity of the one outside weight `t_d`.

## The compatibility scalar

Summing the diagonal part over the complement replaces every squared coordinate
by an adjugate leverage (`Gtz.sum_outsideCoord_sq`), and the total is exact:

  `Σ_{a ∈ C} (1 − t_a) · (g_aᵀ adj(S_out) g_a − det(S_out)) = lam · uᵀ adj(S_out) u − 2 · det(S_out)`
  (`Gtz.corner_coweight_traceLaw`).

The `2` on the right is the co-rank of the corner read against the whole design.
It is where `Σ_c t_c = 1` enters the corner calculus, and it is the only place a
global weight total appears.  Divided by the determinant the identity reads
`kappa + Σ_a c_a (1 − |φ_a|²) = 2 / lam`.

## The pincer is void

The floor and the ceiling look like a pincer.  The floor says
`lam · (uᵀ P⁻¹ u) ≥ 1` with `P = S_all − 2·1`, the ceiling says `lam · c_a < 1`.
A contradiction would need `c_a ≥ uᵀ P⁻¹ u`.  It never happens, and the reason is
that the two inequalities lie on the SAME side of `1`:

  `lam · c_a < 1 ≤ lam · (uᵀ P⁻¹ u)`,

so `c_a < uᵀ P⁻¹ u` at every corner of every tie, with the quantitative gap

  `uᵀ P⁻¹ u − (1 − t_a)/lam ≥ t_a / lam`   (`Gtz.corner_pincer_gap`).

`Gtz.corner_pincer_void` states this as the impossibility it is.  No certificate
can be built from the background floor together with weight positivity alone: the
pair is consistent at every point of the cell, and the slack it leaves is exactly
one weight divided by the gap scale.  Any closure of the corner must consume the
nine mixed refusals, which neither the floor nor the ceiling mentions.

## The selected inside atom

What the floor throws away is the direction.  A subset that does not dominate
strictly hands back a probe, and Parseval turns the refusal into a comparison of
weighted readings across the split — that is
`Gtz.posDef_subsetSum_sub_one_iff_excessSplit`, already in the tree.  At a corner
whose complement refuses, the comparison names an inside atom that alone carries
the whole co-weighted outside total (`Gtz.exists_inside_reading_ge`).  That floor
is built from the weights themselves and degrades with them, as it must.
-/

namespace Gtz

open Matrix Finset

variable {m k : ℕ}

/-! ## 1. Outside coordinates -/

/-- The **outside coordinate** of a vector against an outside label: the reading of
`v` by the outside atom `d` in the adjugate metric of the complement.  For `v` an
inside atom this is `φ_{da}`, for `v` the corner axis it is `ψ_d`.  The adjugate,
not the inverse, is used so that nothing is assumed about the complement. -/
noncomputable def outsideCoord (D : WeightedDesign m 3) (C : Finset (Fin m)) (d : Fin m)
    (v : Fin 3 → ℝ) : ℝ :=
  D.atom d ⬝ᵥ ((subsetSum D Cᶜ).adjugate *ᵥ v)

/-- The **outside dual vector** of an outside label. -/
noncomputable def outsideDual (D : WeightedDesign m 3) (C : Finset (Fin m)) (d : Fin m) :
    Fin 3 → ℝ :=
  (subsetSum D Cᶜ).adjugate *ᵥ D.atom d

/-- A symmetric form may be moved across a dot product. -/
theorem dotProduct_symm_mulVec_comm {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : Aᵀ = A)
    (x y : Fin 3 → ℝ) : (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (A *ᵥ y) := by
  have hentry : ∀ i j : Fin 3, A j i = A i j := fun i j =>
    congrFun (congrFun hA i) j
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [hentry j i]; ring

/-- The adjugate of the outside atom sum is symmetric. -/
theorem transpose_adjugate_subsetSum (D : WeightedDesign m 3) (C : Finset (Fin m)) :
    ((subsetSum D Cᶜ).adjugate)ᵀ = (subsetSum D Cᶜ).adjugate := by
  rw [Matrix.adjugate_transpose, transpose_subsetSum]

/-- The outside coordinate is the reading against the outside dual vector. -/
theorem outsideCoord_eq_outsideDual (D : WeightedDesign m 3) (C : Finset (Fin m))
    (d : Fin m) (v : Fin 3 → ℝ) :
    outsideCoord D C d v = outsideDual D C d ⬝ᵥ v := by
  rw [outsideCoord, outsideDual,
    dotProduct_symm_mulVec_comm (transpose_adjugate_subsetSum D C) (D.atom d) v]

/-- **The leverage law in coordinate form.**  An outside atom reads its own label
at the determinant and every other outside label at zero. -/
theorem outsideCoord_atom (D : WeightedDesign m 3) (C : Finset (Fin m))
    (hcompl : (Cᶜ : Finset (Fin m)).card = 3) {d e : Fin m} (hd : d ∈ Cᶜ) (he : e ∈ Cᶜ) :
    outsideCoord D C d (D.atom e) = (subsetSum D Cᶜ).det * (if d = e then 1 else 0) :=
  outside_leverage_adj D C hcompl hd he

/-- The sandwich of a rank-one atom between two outside dual vectors is the product
of the two outside coordinates of its generator. -/
theorem outsideDual_atomMatrix (D : WeightedDesign m 3) (C : Finset (Fin m))
    (d e : Fin m) (v : Fin 3 → ℝ) :
    outsideDual D C d ⬝ᵥ (atomMatrix v *ᵥ outsideDual D C e)
      = outsideCoord D C d v * outsideCoord D C e v := by
  rw [atomMatrix, vecMulVec_mulVec_eq, dotProduct_smul, smul_eq_mul,
    outsideCoord_eq_outsideDual, outsideCoord_eq_outsideDual,
    dotProduct_comm (outsideDual D C e) v]
  ring

/-- The sandwich of a scaled atom. -/
theorem outsideDual_smul_atomMatrix (D : WeightedDesign m 3) (C : Finset (Fin m))
    (d e : Fin m) (coef : ℝ) (v : Fin 3 → ℝ) :
    outsideDual D C d ⬝ᵥ ((coef • atomMatrix v) *ᵥ outsideDual D C e)
      = coef * (outsideCoord D C d v * outsideCoord D C e v) := by
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, outsideDual_atomMatrix]

/-- The sandwich of a weighted atom sum. -/
theorem outsideDual_sum_atomMatrix (D : WeightedDesign m 3) (C : Finset (Fin m))
    (d e : Fin m) (S : Finset (Fin m)) (coef : Fin m → ℝ) :
    outsideDual D C d ⬝ᵥ ((∑ c ∈ S, coef c • atomMatrix (D.atom c)) *ᵥ outsideDual D C e)
      = ∑ c ∈ S, coef c
          * (outsideCoord D C d (D.atom c) * outsideCoord D C e (D.atom c)) := by
  rw [Matrix.sum_mulVec, dotProduct_sum]
  exact Finset.sum_congr rfl fun c _ =>
    outsideDual_smul_atomMatrix D C d e (coef c) (D.atom c)

/-- The outside block of the co-weight identity collapses to one diagonal entry. -/
theorem outside_block_collapse (D : WeightedDesign m 3) (C : Finset (Fin m))
    (hcompl : (Cᶜ : Finset (Fin m)).card = 3) {d e : Fin m} (hd : d ∈ Cᶜ) (he : e ∈ Cᶜ) :
    ∑ c ∈ Cᶜ, D.weight c
        * (outsideCoord D C d (D.atom c) * outsideCoord D C e (D.atom c))
      = D.weight d * (subsetSum D Cᶜ).det ^ 2 * (if d = e then 1 else 0) := by
  classical
  rw [Finset.sum_eq_single d]
  · rw [outsideCoord_atom D C hcompl hd hd, outsideCoord_atom D C hcompl he hd,
      if_pos rfl]
    by_cases hde : d = e
    · rw [if_pos hde, if_pos (hde ▸ rfl : e = d)]; ring
    · rw [if_neg hde, if_neg (fun hc => hde hc.symm)]; ring
  · intro c hcmem hcd
    rw [outsideCoord_atom D C hcompl hd hcmem, if_neg (fun hc' => hcd hc'.symm)]
    ring
  · intro hdmem
    exact absurd hd hdmem

/-- **THE CO-WEIGHT SYSTEM IN OUTSIDE COORDINATES.**  Reading the co-weighted
member sum of a corner between two outside dual vectors:

  `Σ_{a ∈ C} (1 − t_a) φ_{da} φ_{ea} = lam · ψ_d ψ_e + t_d · det(S_out)² · [d = e]`.

No positivity, no invertibility and no primitivity is assumed: at a coplanar
complement the determinant is zero and the identity degenerates instead of
failing. -/
theorem corner_coweight_reading (D : WeightedDesign m 3) (C : Finset (Fin m))
    (hcompl : (Cᶜ : Finset (Fin m)).card = 3) {lam : ℝ} {u : Fin 3 → ℝ}
    (hgap : subsetSum D C - 1 = lam • atomMatrix u) {d e : Fin m}
    (hd : d ∈ Cᶜ) (he : e ∈ Cᶜ) :
    ∑ a ∈ C, (1 - D.weight a)
        * (outsideCoord D C d (D.atom a) * outsideCoord D C e (D.atom a))
      = lam * (outsideCoord D C d u * outsideCoord D C e u)
        + D.weight d * (subsetSum D Cᶜ).det ^ 2 * (if d = e then 1 else 0) := by
  have hcow := coweighted_member_sum_eq D C
  rw [hgap] at hcow
  have hmat := congrArg
    (fun M : Matrix (Fin 3) (Fin 3) ℝ => outsideDual D C d ⬝ᵥ (M *ᵥ outsideDual D C e))
    hcow
  rw [outsideDual_sum_atomMatrix D C d e C (fun a => 1 - D.weight a),
    Matrix.add_mulVec, dotProduct_add,
    outsideDual_smul_atomMatrix D C d e lam u,
    outsideDual_sum_atomMatrix D C d e Cᶜ D.weight,
    outside_block_collapse D C hcompl hd he] at hmat
  exact hmat

/-! ## 2. The pair functional and THE CEILING -/

/-- The reading of a pair functional `y` on the outside pairs against a vector, in
outside coordinates. -/
noncomputable def cornerPairForm (D : WeightedDesign m 3) (C : Finset (Fin m))
    (y : Fin m → Fin m → ℝ) (v : Fin 3 → ℝ) : ℝ :=
  ∑ d ∈ Cᶜ, ∑ e ∈ Cᶜ, y d e * (outsideCoord D C d v * outsideCoord D C e v)

/-- The pair functional, unfolded. -/
theorem cornerPairForm_eq (D : WeightedDesign m 3) (C : Finset (Fin m))
    (y : Fin m → Fin m → ℝ) (v : Fin 3 → ℝ) :
    cornerPairForm D C y v
      = ∑ d ∈ Cᶜ, ∑ e ∈ Cᶜ, y d e * (outsideCoord D C d v * outsideCoord D C e v) :=
  rfl

/-- **The off-diagonal part of the co-weight system, contracted.**  A pair
functional that vanishes on the diagonal annihilates the outside weights, and the
system becomes one scalar equation whose right side is `lam` times a quantity
built from the axis alone. -/
theorem corner_coweight_pairForm (D : WeightedDesign m 3) (C : Finset (Fin m))
    (hcompl : (Cᶜ : Finset (Fin m)).card = 3) {lam : ℝ} {u : Fin 3 → ℝ}
    (hgap : subsetSum D C - 1 = lam • atomMatrix u) (y : Fin m → Fin m → ℝ)
    (hdiag : ∀ d ∈ Cᶜ, y d d = 0) :
    ∑ a ∈ C, (1 - D.weight a) * cornerPairForm D C y (D.atom a)
      = lam * cornerPairForm D C y u := by
  classical
  have hexp : ∀ a ∈ C, (1 - D.weight a) * cornerPairForm D C y (D.atom a)
      = ∑ d ∈ Cᶜ, ∑ e ∈ Cᶜ, y d e * ((1 - D.weight a)
          * (outsideCoord D C d (D.atom a) * outsideCoord D C e (D.atom a))) := by
    intro a _
    rw [cornerPairForm_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by ring
  have hleft : ∑ a ∈ C, (1 - D.weight a) * cornerPairForm D C y (D.atom a)
      = ∑ d ∈ Cᶜ, ∑ e ∈ Cᶜ, y d e * ∑ a ∈ C, (1 - D.weight a)
          * (outsideCoord D C d (D.atom a) * outsideCoord D C e (D.atom a)) := by
    rw [Finset.sum_congr rfl hexp]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    conv_lhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun e _ => (Finset.mul_sum _ _ _).symm
  rw [hleft, cornerPairForm_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [corner_coweight_reading D C hcompl hgap hd he]
  by_cases hde : d = e
  · subst hde
    rw [if_pos rfl, hdiag d hd]; ring
  · rw [if_neg hde]; ring

/-- **A pair functional that isolates one inside atom reads off its co-weight.**
The whole content of the Cramer solve, with no determinant: an isolating
functional exists exactly when the pair coefficient matrix is invertible, and
where it exists it pins `1 − t_{a₀}` to `lam` times the axis quantity. -/
theorem corner_coweight_isolate (D : WeightedDesign m 3) (C : Finset (Fin m))
    (hcompl : (Cᶜ : Finset (Fin m)).card = 3) {lam : ℝ} {u : Fin 3 → ℝ}
    (hgap : subsetSum D C - 1 = lam • atomMatrix u) (y : Fin m → Fin m → ℝ)
    (hdiag : ∀ d ∈ Cᶜ, y d d = 0) {a₀ : Fin m} (ha₀ : a₀ ∈ C)
    (hiso : ∀ a ∈ C, cornerPairForm D C y (D.atom a) = if a = a₀ then 1 else 0) :
    1 - D.weight a₀ = lam * cornerPairForm D C y u := by
  classical
  have hsum := corner_coweight_pairForm D C hcompl hgap y hdiag
  have hterm : ∀ a ∈ C, (1 - D.weight a) * cornerPairForm D C y (D.atom a)
      = (1 - D.weight a) * (if a = a₀ then 1 else 0) := fun a ha => by rw [hiso a ha]
  have hcollapse : ∑ a ∈ C, (1 - D.weight a) * cornerPairForm D C y (D.atom a)
      = 1 - D.weight a₀ := by
    rw [Finset.sum_congr rfl hterm]
    refine (Finset.sum_eq_single a₀ ?_ ?_).trans ?_
    · intro b _ hb; rw [if_neg hb, mul_zero]
    · intro h; exact absurd ha₀ h
    · rw [if_pos rfl, mul_one]
  rw [hcollapse] at hsum
  exact hsum

/-- **THE CEILING.**  At a corner of a design, an isolating pair functional caps
the gap scale strictly:

  `lam · Σ_{d,e} y_{de} ψ_d ψ_e < 1`.

The cap comes from the positivity of ONE weight, so it degrades to nothing
exactly as that weight reaches zero — the only shape available on this cell. -/
theorem corner_gapScale_ceiling (D : WeightedDesign m 3) (C : Finset (Fin m))
    (hcompl : (Cᶜ : Finset (Fin m)).card = 3) {lam : ℝ} {u : Fin 3 → ℝ}
    (hgap : subsetSum D C - 1 = lam • atomMatrix u) (y : Fin m → Fin m → ℝ)
    (hdiag : ∀ d ∈ Cᶜ, y d d = 0) {a₀ : Fin m} (ha₀ : a₀ ∈ C)
    (hiso : ∀ a ∈ C, cornerPairForm D C y (D.atom a) = if a = a₀ then 1 else 0) :
    lam * cornerPairForm D C y u < 1 := by
  have hval := corner_coweight_isolate D C hcompl hgap y hdiag ha₀ hiso
  have hpos := D.weight_pos a₀
  linarith

/-- **The isolated axis quantity is strictly positive.**  The other half of the
window: `1 − t_{a₀} > 0` because every weight is under one. -/
theorem corner_gapScale_ceiling_pos (D : WeightedDesign m 3) (hm : 2 ≤ m)
    (C : Finset (Fin m)) (hcompl : (Cᶜ : Finset (Fin m)).card = 3) {lam : ℝ}
    {u : Fin 3 → ℝ} (hgap : subsetSum D C - 1 = lam • atomMatrix u)
    (y : Fin m → Fin m → ℝ) (hdiag : ∀ d ∈ Cᶜ, y d d = 0) {a₀ : Fin m} (ha₀ : a₀ ∈ C)
    (hiso : ∀ a ∈ C, cornerPairForm D C y (D.atom a) = if a = a₀ then 1 else 0) :
    0 < lam * cornerPairForm D C y u := by
  have hval := corner_coweight_isolate D C hcompl hgap y hdiag ha₀ hiso
  have hlt := weight_lt_one D hm a₀
  linarith

/-- **THE WINDOW.**  The two halves together: the isolated axis quantity times the
gap scale lies in the open unit interval, at every corner of every design. -/
theorem corner_gapScale_window_isolating (D : WeightedDesign m 3) (hm : 2 ≤ m)
    (C : Finset (Fin m)) (hcompl : (Cᶜ : Finset (Fin m)).card = 3) {lam : ℝ}
    {u : Fin 3 → ℝ} (hgap : subsetSum D C - 1 = lam • atomMatrix u)
    (y : Fin m → Fin m → ℝ) (hdiag : ∀ d ∈ Cᶜ, y d d = 0) {a₀ : Fin m} (ha₀ : a₀ ∈ C)
    (hiso : ∀ a ∈ C, cornerPairForm D C y (D.atom a) = if a = a₀ then 1 else 0) :
    0 < lam * cornerPairForm D C y u ∧ lam * cornerPairForm D C y u < 1 :=
  ⟨corner_gapScale_ceiling_pos D hm C hcompl hgap y hdiag ha₀ hiso,
    corner_gapScale_ceiling D C hcompl hgap y hdiag ha₀ hiso⟩

/-- **THE GAP SCALE LEAVES THE SYSTEM.**  With one isolating functional per inside
atom the diagonal part of the co-weight system becomes an inequality in which
`lam` does not appear at all:

  `ψ_d² < Σ_{a ∈ C} (Σ_{p,q} Y_a(p,q) ψ_p ψ_q) · φ_{da}²`   for every outside label `d`.

Every scalar is a reading of the atoms in their own outside metric.  What forces
the strictness is the positivity of the ONE outside weight `t_d`, so the margin is
`t_d · det(S_out)² / lam` and it closes as that weight closes. -/
theorem corner_lamFree_positivity (D : WeightedDesign m 3) (C : Finset (Fin m))
    (hcompl : (Cᶜ : Finset (Fin m)).card = 3) {lam : ℝ} (hlam : 0 < lam)
    {u : Fin 3 → ℝ} (hgap : subsetSum D C - 1 = lam • atomMatrix u)
    (Y : Fin m → Fin m → Fin m → ℝ) (hdiag : ∀ a ∈ C, ∀ d ∈ Cᶜ, Y a d d = 0)
    (hiso : ∀ a ∈ C, ∀ b ∈ C,
      cornerPairForm D C (Y a) (D.atom b) = if b = a then 1 else 0)
    (hdet : (subsetSum D Cᶜ).det ≠ 0) {d : Fin m} (hd : d ∈ Cᶜ) :
    (outsideCoord D C d u) ^ 2
      < ∑ a ∈ C, cornerPairForm D C (Y a) u * (outsideCoord D C d (D.atom a)) ^ 2 := by
  classical
  have hread := corner_coweight_reading D C hcompl hgap hd hd
  rw [if_pos rfl, mul_one] at hread
  have hsub : ∀ a ∈ C, (1 - D.weight a)
      * (outsideCoord D C d (D.atom a) * outsideCoord D C d (D.atom a))
      = lam * (cornerPairForm D C (Y a) u * (outsideCoord D C d (D.atom a)) ^ 2) := by
    intro a ha
    rw [corner_coweight_isolate D C hcompl hgap (Y a) (hdiag a ha) ha (hiso a ha)]
    ring
  rw [Finset.sum_congr rfl hsub, ← Finset.mul_sum] at hread
  have hdetsq : 0 < (subsetSum D Cᶜ).det ^ 2 := by positivity
  have hposprod : 0 < D.weight d * (subsetSum D Cᶜ).det ^ 2 :=
    mul_pos (D.weight_pos d) hdetsq
  have hkey : lam
      * ((∑ a ∈ C, cornerPairForm D C (Y a) u * (outsideCoord D C d (D.atom a)) ^ 2)
        - (outsideCoord D C d u) ^ 2)
      = D.weight d * (subsetSum D Cᶜ).det ^ 2 := by linear_combination hread
  by_contra hcon
  push_neg at hcon
  have hnonpos : lam
      * ((∑ a ∈ C, cornerPairForm D C (Y a) u * (outsideCoord D C d (D.atom a)) ^ 2)
        - (outsideCoord D C d u) ^ 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hlam.le (by linarith)
  linarith

/-! ## 3. The moment sum and the compatibility scalar -/

/-- **The squared outside coordinates of any vector total its adjugate leverage,
scaled by the determinant.**  The frame law in second-moment form: the complement
is a basis, so its dual coordinates resolve every vector. -/
theorem sum_outsideCoord_sq (D : WeightedDesign m 3) (C : Finset (Fin m))
    (v : Fin 3 → ℝ) :
    ∑ d ∈ Cᶜ, (outsideCoord D C d v) ^ 2
      = (subsetSum D Cᶜ).det * (v ⬝ᵥ ((subsetSum D Cᶜ).adjugate *ᵥ v)) := by
  have hmul : subsetSum D Cᶜ *ᵥ ((subsetSum D Cᶜ).adjugate *ᵥ v)
      = (subsetSum D Cᶜ).det • v := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hsq := dotProduct_subsetSum_mulVec_sq D Cᶜ ((subsetSum D Cᶜ).adjugate *ᵥ v)
  rw [hmul, dotProduct_smul, smul_eq_mul,
    dotProduct_symm_mulVec_comm (transpose_adjugate_subsetSum D C) v v] at hsq
  rw [show (∑ d ∈ Cᶜ, (outsideCoord D C d v) ^ 2)
      = ∑ d ∈ Cᶜ, (D.atom d ⬝ᵥ ((subsetSum D Cᶜ).adjugate *ᵥ v)) ^ 2 from rfl, ← hsq]

/-- **The moment form of the co-weight system.**  Summing the diagonal entries of
the reading law over the complement replaces every squared coordinate by an
adjugate leverage.  Stated with the determinant still on both sides, so it is
unconditional. -/
theorem corner_coweight_moment (D : WeightedDesign m 3) (C : Finset (Fin m))
    (hcompl : (Cᶜ : Finset (Fin m)).card = 3) {lam : ℝ} {u : Fin 3 → ℝ}
    (hgap : subsetSum D C - 1 = lam • atomMatrix u) :
    (subsetSum D Cᶜ).det
        * ∑ a ∈ C, (1 - D.weight a)
            * (D.atom a ⬝ᵥ ((subsetSum D Cᶜ).adjugate *ᵥ D.atom a))
      = (subsetSum D Cᶜ).det
          * (lam * (u ⬝ᵥ ((subsetSum D Cᶜ).adjugate *ᵥ u))
            + (subsetSum D Cᶜ).det * ∑ d ∈ Cᶜ, D.weight d) := by
  classical
  have hdiag : ∀ d ∈ Cᶜ,
      ∑ a ∈ C, (1 - D.weight a) * (outsideCoord D C d (D.atom a)) ^ 2
        = lam * (outsideCoord D C d u) ^ 2
          + D.weight d * (subsetSum D Cᶜ).det ^ 2 := by
    intro d hd
    have h := corner_coweight_reading D C hcompl hgap hd hd
    rw [if_pos rfl, mul_one] at h
    calc ∑ a ∈ C, (1 - D.weight a) * (outsideCoord D C d (D.atom a)) ^ 2
        = ∑ a ∈ C, (1 - D.weight a)
            * (outsideCoord D C d (D.atom a) * outsideCoord D C d (D.atom a)) :=
          Finset.sum_congr rfl fun a _ => by rw [sq]
      _ = lam * (outsideCoord D C d u * outsideCoord D C d u)
            + D.weight d * (subsetSum D Cᶜ).det ^ 2 := h
      _ = lam * (outsideCoord D C d u) ^ 2
            + D.weight d * (subsetSum D Cᶜ).det ^ 2 := by ring
  have hleft : ∑ d ∈ Cᶜ, ∑ a ∈ C, (1 - D.weight a) * (outsideCoord D C d (D.atom a)) ^ 2
      = (subsetSum D Cᶜ).det
          * ∑ a ∈ C, (1 - D.weight a)
              * (D.atom a ⬝ᵥ ((subsetSum D Cᶜ).adjugate *ᵥ D.atom a)) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.mul_sum, sum_outsideCoord_sq D C (D.atom a)]
    ring
  have hright : ∑ d ∈ Cᶜ, (lam * (outsideCoord D C d u) ^ 2
        + D.weight d * (subsetSum D Cᶜ).det ^ 2)
      = (subsetSum D Cᶜ).det * (lam * (u ⬝ᵥ ((subsetSum D Cᶜ).adjugate *ᵥ u))
          + (subsetSum D Cᶜ).det * ∑ d ∈ Cᶜ, D.weight d) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_outsideCoord_sq D C u,
      ← Finset.sum_mul]
    ring
  rw [← hleft, ← hright]
  exact Finset.sum_congr rfl hdiag

/-- **The moment law, with the determinant divided out.** -/
theorem corner_coweight_moment_of_det_ne_zero (D : WeightedDesign m 3)
    (C : Finset (Fin m)) (hcompl : (Cᶜ : Finset (Fin m)).card = 3) {lam : ℝ}
    {u : Fin 3 → ℝ} (hgap : subsetSum D C - 1 = lam • atomMatrix u)
    (hdet : (subsetSum D Cᶜ).det ≠ 0) :
    ∑ a ∈ C, (1 - D.weight a)
        * (D.atom a ⬝ᵥ ((subsetSum D Cᶜ).adjugate *ᵥ D.atom a))
      = lam * (u ⬝ᵥ ((subsetSum D Cᶜ).adjugate *ᵥ u))
        + (subsetSum D Cᶜ).det * ∑ d ∈ Cᶜ, D.weight d :=
  mul_left_cancel₀ hdet (corner_coweight_moment D C hcompl hgap)

/-- The weights of a subset and of its complement total one. -/
theorem sum_weight_add_compl (D : WeightedDesign m k) (C : Finset (Fin m)) :
    (∑ a ∈ C, D.weight a) + ∑ d ∈ Cᶜ, D.weight d = 1 := by
  classical
  rw [Finset.sum_add_sum_compl]
  exact D.weight_sum_one

/-- **THE COMPATIBILITY SCALAR.**  The inside co-weights, read against the
adjugate leverages shifted by the determinant, total exactly

  `lam · uᵀ adj(S_out) u − 2 · det(S_out)`.

The `2` is the co-rank of the corner inside the whole design, and it is the only
place `Σ_c t_c = 1` enters the corner calculus.  Divided by the determinant this
reads `kappa + Σ_a c_a (1 − |φ_a|²) = 2 / lam`. -/
theorem corner_coweight_traceLaw (D : WeightedDesign m 3) (C : Finset (Fin m))
    (hcard : C.card = 3) (hcompl : (Cᶜ : Finset (Fin m)).card = 3) {lam : ℝ}
    {u : Fin 3 → ℝ} (hgap : subsetSum D C - 1 = lam • atomMatrix u)
    (hdet : (subsetSum D Cᶜ).det ≠ 0) :
    ∑ a ∈ C, (1 - D.weight a)
        * (D.atom a ⬝ᵥ ((subsetSum D Cᶜ).adjugate *ᵥ D.atom a) - (subsetSum D Cᶜ).det)
      = lam * (u ⬝ᵥ ((subsetSum D Cᶜ).adjugate *ᵥ u)) - 2 * (subsetSum D Cᶜ).det := by
  classical
  have hmom := corner_coweight_moment_of_det_ne_zero D C hcompl hgap hdet
  have htot := sum_weight_add_compl D C
  have hcowsum : ∑ a ∈ C, (1 - D.weight a) = 3 - ∑ a ∈ C, D.weight a := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, hcard]
    norm_num
  have hsplit : ∑ a ∈ C, (1 - D.weight a)
        * (D.atom a ⬝ᵥ ((subsetSum D Cᶜ).adjugate *ᵥ D.atom a) - (subsetSum D Cᶜ).det)
      = (∑ a ∈ C, (1 - D.weight a)
          * (D.atom a ⬝ᵥ ((subsetSum D Cᶜ).adjugate *ᵥ D.atom a)))
        - (subsetSum D Cᶜ).det * ∑ a ∈ C, (1 - D.weight a) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  have houtmass : ∑ d ∈ Cᶜ, D.weight d = 1 - ∑ a ∈ C, D.weight a := by linarith
  rw [hsplit, hmom, hcowsum, houtmass]
  ring

/-! ## 4. The floor/ceiling pincer is void -/

/-- **THE PINCER GAP.**  At a corner of a tie the background reading exceeds each
inside co-weight ratio by at least that atom's weight divided by the gap scale.
The floor `1 ≤ lam · uᵀ P⁻¹ u` and the ceiling `lam · c_a < 1` are on the SAME
side of one, so their difference is a positive quantity, not a contradiction. -/
theorem corner_pincer_gap (D : WeightedDesign m k) (htie : IsTie D) (C : Finset (Fin m))
    (hcompl : (Cᶜ : Finset (Fin m)).card = k) (hbg : (cornerBackground D).PosDef)
    {lam : ℝ} (hlam : 0 < lam) {u : Fin k → ℝ}
    (hgap : subsetSum D C - 1 = lam • atomMatrix u) {a : Fin m} (ha : a ∈ C) :
    D.weight a / lam
      ≤ u ⬝ᵥ ((cornerBackground D)⁻¹ *ᵥ u) - (1 - D.weight a) / lam := by
  have hlaw := corner_backgroundLaw_of_isTie D htie C hcompl hbg hlam.le hgap
  have hone : 1 / lam ≤ u ⬝ᵥ ((cornerBackground D)⁻¹ *ᵥ u) := by
    rw [div_le_iff₀ hlam]
    nlinarith [hlaw]
  have hsplit : D.weight a / lam + (1 - D.weight a) / lam = 1 / lam := by ring
  linarith

/-- **THE PINCER IS VOID.**  At every corner of every tie the ceiling quantity is
STRICTLY BELOW the background reading, so no contradiction can ever be extracted
from the background floor together with the positivity of the weights.  A
certificate that combines only those two closes nothing: the pair is consistent
at every point of the cell, and the slack it leaves is one weight over the gap
scale. -/
theorem corner_pincer_void (D : WeightedDesign m k) (htie : IsTie D) (C : Finset (Fin m))
    (hcompl : (Cᶜ : Finset (Fin m)).card = k) (hbg : (cornerBackground D).PosDef)
    {lam : ℝ} (hlam : 0 < lam) {u : Fin k → ℝ}
    (hgap : subsetSum D C - 1 = lam • atomMatrix u) {a : Fin m} (ha : a ∈ C) :
    (1 - D.weight a) / lam < u ⬝ᵥ ((cornerBackground D)⁻¹ *ᵥ u) := by
  have hgapq := corner_pincer_gap D htie C hcompl hbg hlam hgap ha
  have hpos : 0 < D.weight a / lam := div_pos (D.weight_pos a) hlam
  linarith

/-- **The isolated ceiling quantity never reaches the background reading.**  The
pincer stated in the coordinates it was posed in: the axis quantity of ANY
isolating pair functional stays strictly below `uᵀ P⁻¹ u`. -/
theorem corner_isolating_lt_backgroundReading (D : WeightedDesign m 3) (htie : IsTie D)
    (C : Finset (Fin m)) (hcompl : (Cᶜ : Finset (Fin m)).card = 3)
    (hbg : (cornerBackground D).PosDef) {lam : ℝ} (hlam : 0 < lam) {u : Fin 3 → ℝ}
    (hgap : subsetSum D C - 1 = lam • atomMatrix u) (y : Fin m → Fin m → ℝ)
    (hdiag : ∀ d ∈ Cᶜ, y d d = 0) {a₀ : Fin m} (ha₀ : a₀ ∈ C)
    (hiso : ∀ a ∈ C, cornerPairForm D C y (D.atom a) = if a = a₀ then 1 else 0) :
    cornerPairForm D C y u < u ⬝ᵥ ((cornerBackground D)⁻¹ *ᵥ u) := by
  have hval := corner_coweight_isolate D C hcompl hgap y hdiag ha₀ hiso
  have hvoid := corner_pincer_void D htie C hcompl hbg hlam hgap ha₀
  have hrw : (1 - D.weight a₀) / lam = cornerPairForm D C y u := by
    rw [hval, mul_comm, mul_div_assoc, div_self (ne_of_gt hlam), mul_one]
  rw [hrw] at hvoid
  exact hvoid

/-! ## 5. The selected inside atom -/

/-- **ONE INSIDE ATOM CARRIES THE WHOLE OUTSIDE TOTAL.**  At a corner whose
complement refuses, some inside atom reads the refusal direction at least as
strongly as the co-weighted outside total.  This is the selection statement the
corner cell needs: it names an atom, and its floor is built from the weights
themselves. -/
theorem exists_inside_reading_ge (D : WeightedDesign m 3) (C : Finset (Fin m))
    (hne : C.Nonempty) (hrefuse : ¬ (subsetSum D Cᶜ - 1).PosDef) :
    ∃ x : Fin 3 → ℝ, x ≠ 0 ∧ ∃ a ∈ C,
      ∑ d ∈ Cᶜ, (1 - D.weight d) * (D.atom d ⬝ᵥ x) ^ 2 ≤ (D.atom a ⬝ᵥ x) ^ 2 := by
  classical
  rw [posDef_subsetSum_sub_one_iff_excessSplit] at hrefuse
  push_neg at hrefuse
  obtain ⟨x, hx, hle⟩ := hrefuse
  rw [compl_compl] at hle
  obtain ⟨aStar, haStar, hmax⟩ :=
    C.exists_max_image (fun a => (D.atom a ⬝ᵥ x) ^ 2) hne
  refine ⟨x, hx, aStar, haStar, ?_⟩
  have hbound : ∑ a ∈ C, D.weight a * (D.atom a ⬝ᵥ x) ^ 2
      ≤ (∑ a ∈ C, D.weight a) * (D.atom aStar ⬝ᵥ x) ^ 2 := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun a ha =>
      mul_le_mul_of_nonneg_left (hmax a ha) (D.weight_pos a).le
  have hmass : ∑ a ∈ C, D.weight a ≤ 1 := by
    have htot := sum_weight_add_compl D C
    have hnn : 0 ≤ ∑ d ∈ Cᶜ, D.weight d :=
      Finset.sum_nonneg fun d _ => (D.weight_pos d).le
    linarith
  have hsq : (0 : ℝ) ≤ (D.atom aStar ⬝ᵥ x) ^ 2 := sq_nonneg _
  nlinarith [hle, hbound, hmass, hsq]

end Gtz
