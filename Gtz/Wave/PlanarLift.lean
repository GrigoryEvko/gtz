/-
# The planar lift: a triple through an atom, read in the plane of that atom

Fix an atom `e` of a rank-three design.  Every other atom splits into a height
along `g_e` and a part in the plane orthogonal to `g_e`.  The planar parts of
the other atoms, with the weights renormalized by `1 - t_e`, resolve the
identity of the plane (`Gtz.sum_erase_weight_mul_sq_reading_eq_of_orthogonal`).
So the other atoms form a rank-two design in that plane.

## The lift

`Gtz.PlanarDominatesAt D e a b` says that the pair `{a, b}` dominates that
planar design.  The lift theorem
`Gtz.dominates_of_planarDominatesAt_of_pairing_le` says that `{e, a, b}` then
dominates `D` as soon as the two squared pairings with `g_e` obey

  `(1 - t_e) (c_a^2 + c_b^2) <= t_e l_e (l_e - 1)`,  with `c_a = g_a . g_e`.

In height coordinates `h_c = g_c . g_e / sqrt l_e` this reads
`h_a^2 + h_b^2 <= 1 - kappa_e`, with `kappa_e = (1 - t_e l_e) / (1 - t_e)` the
weighted mean of the squared heights of the other atoms.  The proof is one
quadratic in the height of the probe, with the planar domination as the floor
of its constant term and a Cauchy-Schwarz bound on its cross term.

## The status of the two statements

The lift theorem is a LAW: it holds at every design, and the kernel checks it.

The scalar form of the lift is NOT a law.  `planarlift.jl` finds designs where
no planar dominator at any atom obeys the pairing bound, with the excess
`h_a^2 + h_b^2 - (1 - kappa_e)` as large as `0.61`.  So no selection rule built
on the scalar bound alone can close the cell.

`Gtz.PlanarCoveringSixThree` is the EXACT target: every design has an atom `e`
and a planar dominator `{a, b}` at `e` whose lift `{e, a, b}` dominates.  It is
strictly stronger than the cell, because a dominator through `e` gives only the
plain planar reading `|p|^2 <= (g_a . p)^2 + (g_b . p)^2`
(`Gtz.planar_reading_ge_of_dominates`) while planar domination asks for that
reading with the factor `1 - t_e`.  `Gtz.gtzWeighted_six_three_of_planarCovering`
closes the cell from it.  It is a conjecture, not a law: no kernel proof exists.

At the symmetric spike corner, one heavy atom of share near one and three
spikes of share `2/3`, the scalar lift holds with EQUALITY: `kappa_e = 1/3` and
each spike has `h^2 = 1/3`.  So the enemy of the campaign sits exactly on the
boundary of the lift.
-/
import Gtz.Wave.CircuitComplementTransverseFloor
import Gtz.Wave.PairNormalParseval
import Gtz.Wave.PairMinorBudget
import Gtz.Reduction.CertificateBall
import Gtz.LinAlg.SchurRankOne
import Gtz.Design.PairCapEngine
import Gtz.Wave.WeightedDetCapture

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

open Matrix

/-! ## 1. The planar Parseval blocks at an atom -/

/-- **PLANAR PARSEVAL.**  On a probe orthogonal to `g_e`, the other atoms alone
resolve the identity.  With the weights renormalized by `1 - t_e` and the atoms
scaled by `sqrt (1 - t_e)`, this is the Parseval axiom of a rank-two design in
the plane of `e`. -/
theorem sum_erase_weight_mul_sq_reading_eq_of_orthogonal {m : ℕ} (D : WeightedDesign m 3)
    (e : Fin m) (p : Fin 3 → ℝ) (hp : D.atom e ⬝ᵥ p = 0) :
    ∑ c ∈ Finset.univ.erase e, D.weight c * (D.atom c ⬝ᵥ p) ^ 2 = p ⬝ᵥ p := by
  classical
  have hsq : ∀ c : Fin m, D.weight c * (D.atom c ⬝ᵥ p) ^ 2
      = D.weight c * ((D.atom c ⬝ᵥ p) * (D.atom c ⬝ᵥ p)) := fun c => by ring
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ e), Finset.sum_congr rfl fun c _ => hsq c,
    parseval_bilinear D p p, hp]
  ring

/-- **THE CROSS BLOCK VANISHES.**  Heights and planar readings of the other atoms
are weighted-orthogonal. -/
theorem sum_erase_weight_mul_pairing_mul_reading_eq_zero {m : ℕ} (D : WeightedDesign m 3)
    (e : Fin m) (p : Fin 3 → ℝ) (hp : D.atom e ⬝ᵥ p = 0) :
    ∑ c ∈ Finset.univ.erase e,
        D.weight c * ((D.atom c ⬝ᵥ D.atom e) * (D.atom c ⬝ᵥ p)) = 0 := by
  classical
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ e), parseval_bilinear D (D.atom e) p, hp]
  ring

/-- **THE HEIGHT BLOCK.**  The weighted squared pairings of the other atoms with
`g_e` total `l_e (1 - t_e l_e)`. -/
theorem sum_erase_weight_mul_sq_pairing_left_eq {m : ℕ} (D : WeightedDesign m 3) (e : Fin m) :
    ∑ c ∈ Finset.univ.erase e, D.weight c * (D.atom c ⬝ᵥ D.atom e) ^ 2
      = leverageOf (D.atom e) * (1 - D.weight e * leverageOf (D.atom e)) := by
  classical
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ e), sum_weight_mul_sq_pairing_left D e,
    dotProduct_self_eq_leverage]
  ring

/-! ## 2. Planar domination -/

/-- **PLANAR DOMINATION AT AN ATOM.**  The pair `{a, b}` dominates the rank-two
design that the other atoms form in the plane orthogonal to `g_e`. -/
def PlanarDominatesAt {m : ℕ} (D : WeightedDesign m 3) (e a b : Fin m) : Prop :=
  ∀ p : Fin 3 → ℝ, D.atom e ⬝ᵥ p = 0 →
    p ⬝ᵥ p ≤ (1 - D.weight e) * ((D.atom a ⬝ᵥ p) ^ 2 + (D.atom b ⬝ᵥ p) ^ 2)

/-- **A DOMINATOR THROUGH `e` GIVES THE PLAIN PLANAR READING.**  Without the
factor `1 - t_e`, so planar domination is the stronger statement. -/
theorem planar_reading_ge_of_dominates {m : ℕ} (D : WeightedDesign m 3)
    {e a b : Fin m} (hea : e ≠ a) (heb : e ≠ b) (hab : a ≠ b)
    (hdom : Dominates D ({e, a, b} : Finset (Fin m)))
    (p : Fin 3 → ℝ) (hp : D.atom e ⬝ᵥ p = 0) :
    p ⬝ᵥ p ≤ (D.atom a ⬝ᵥ p) ^ 2 + (D.atom b ⬝ᵥ p) ^ 2 := by
  have hform := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hdom).2 p
  rw [star_trivial, gap_form_triple D hea heb hab p, hp] at hform
  linarith

/-! ## 3. The quadratic behind the lift -/

/-- **THE LIFT QUADRATIC.**  A probe of height `gamma` along `g_e` and planar
part `p`.  The planar floor bounds the constant term, Cauchy-Schwarz bounds the
cross term, and the pairing bound closes the discriminant. -/
theorem planar_lift_quadratic {t le ca cb xa xb P2 γ : ℝ} (ht : 0 < t) (ht1 : t < 1)
    (hle : 0 < le) (hplan : P2 ≤ (1 - t) * (xa ^ 2 + xb ^ 2))
    (hpair : (1 - t) * (ca ^ 2 + cb ^ 2) ≤ t * le * (le - 1)) :
    0 ≤ (γ * le) ^ 2 + (xa + γ * ca) ^ 2 + (xb + γ * cb) ^ 2 - (P2 + γ ^ 2 * le) := by
  have hC : 0 ≤ ca ^ 2 + cb ^ 2 := by positivity
  have hq : 0 ≤ xa ^ 2 + xb ^ 2 := by positivity
  have hle1 : 1 ≤ le := by
    by_contra hlt
    push Not at hlt
    have hneg : t * le * (le - 1) < 0 := by
      have := mul_pos ht hle
      nlinarith
    have hnn : 0 ≤ (1 - t) * (ca ^ 2 + cb ^ 2) := mul_nonneg (by linarith) hC
    linarith
  have hcs : (ca * xa + cb * xb) ^ 2 ≤ (ca ^ 2 + cb ^ 2) * (xa ^ 2 + xb ^ 2) := by
    nlinarith [sq_nonneg (ca * xb - cb * xa)]
  have hEnn : 0 ≤ le ^ 2 - le + (ca ^ 2 + cb ^ 2) := by nlinarith
  have hEtq : (ca * xa + cb * xb) ^ 2
      ≤ (le ^ 2 - le + (ca ^ 2 + cb ^ 2)) * t * (xa ^ 2 + xb ^ 2) := by
    have h1 : (1 - t) * (ca ^ 2 + cb ^ 2) * (xa ^ 2 + xb ^ 2)
        ≤ t * le * (le - 1) * (xa ^ 2 + xb ^ 2) := mul_le_mul_of_nonneg_right hpair hq
    nlinarith [hcs, h1]
  have hexpand : (γ * le) ^ 2 + (xa + γ * ca) ^ 2 + (xb + γ * cb) ^ 2 - (P2 + γ ^ 2 * le)
      = γ ^ 2 * (le ^ 2 - le + (ca ^ 2 + cb ^ 2)) + 2 * γ * (ca * xa + cb * xb)
        + (xa ^ 2 + xb ^ 2) - P2 := by ring
  rw [hexpand]
  have hmain : 0 ≤ γ ^ 2 * (le ^ 2 - le + (ca ^ 2 + cb ^ 2)) + 2 * γ * (ca * xa + cb * xb)
      + t * (xa ^ 2 + xb ^ 2) := by
    rcases eq_or_lt_of_le hEnn with hE0 | hEpos
    · have hle2 : 0 ≤ le ^ 2 - le := by nlinarith
      have hC0 : ca ^ 2 + cb ^ 2 = 0 := by linarith
      have hca : ca = 0 := by nlinarith [sq_nonneg ca, sq_nonneg cb]
      have hcb : cb = 0 := by nlinarith [sq_nonneg ca, sq_nonneg cb]
      rw [← hE0, hca, hcb]
      simp only [mul_zero, zero_mul, add_zero, zero_add]
      positivity
    · nlinarith [sq_nonneg (γ * (le ^ 2 - le + (ca ^ 2 + cb ^ 2)) + (ca * xa + cb * xb)),
        hEtq, hEpos]
  nlinarith [hmain, hplan]

/-! ## 4. The lift -/

/-- **THE PLANAR LIFT.**  A planar dominator `{a, b}` at the atom `e` lifts to
the dominator `{e, a, b}` of the whole design as soon as the two squared
pairings with `g_e` obey `(1 - t_e)(c_a^2 + c_b^2) <= t_e l_e (l_e - 1)`.
No tie hypothesis and no primitivity. -/
theorem dominates_of_planarDominatesAt_of_pairing_le {m : ℕ} (D : WeightedDesign m 3)
    {e a b : Fin m} (hea : e ≠ a) (heb : e ≠ b) (hab : a ≠ b)
    (hplanar : PlanarDominatesAt D e a b)
    (hpair : (1 - D.weight e) * ((D.atom a ⬝ᵥ D.atom e) ^ 2 + (D.atom b ⬝ᵥ D.atom e) ^ 2)
      ≤ D.weight e * leverageOf (D.atom e) * (leverageOf (D.atom e) - 1)) :
    Dominates D ({e, a, b} : Finset (Fin m)) := by
  classical
  have hte := D.weight_pos e
  have hte1 : D.weight e < 1 := weight_lt_one_of_ne D hea
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨isHermitian_of_transpose_eq (subsetSum_sub_one_transpose D _), fun w => ?_⟩
  rw [star_trivial, gap_form_triple D hea heb hab w]
  rcases eq_or_lt_of_le (leverageOf_nonneg (D.atom e)) with hzero | hpos
  · have hcs : (D.atom e ⬝ᵥ w) * (D.atom e ⬝ᵥ w) ≤ leverageOf (D.atom e) * (w ⬝ᵥ w) := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (D.atom e) w
      rw [dotProduct, dotProduct_self_eq_sum_sq, leverageOf]
      nlinarith [h]
    rw [← hzero, zero_mul] at hcs
    have hread : D.atom e ⬝ᵥ w = 0 :=
      mul_self_eq_zero.mp (le_antisymm hcs (mul_self_nonneg _))
    have hplan := hplanar w hread
    rw [hread]
    nlinarith [hplan, hte, sq_nonneg (D.atom a ⬝ᵥ w), sq_nonneg (D.atom b ⬝ᵥ w)]
  · obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, D.atom e ⬝ᵥ w = γ * leverageOf (D.atom e) :=
      ⟨(D.atom e ⬝ᵥ w) / leverageOf (D.atom e), by field_simp⟩
    obtain ⟨p, hpdef⟩ : ∃ p : Fin 3 → ℝ, p = w - γ • D.atom e := ⟨_, rfl⟩
    have hp : D.atom e ⬝ᵥ p = 0 := by
      rw [hpdef, dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_self_eq_leverage, hγ]
      ring
    have hplan := hplanar p hp
    have hga : D.atom a ⬝ᵥ w = D.atom a ⬝ᵥ p + γ * (D.atom a ⬝ᵥ D.atom e) := by
      rw [hpdef, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      ring
    have hgb : D.atom b ⬝ᵥ w = D.atom b ⬝ᵥ p + γ * (D.atom b ⬝ᵥ D.atom e) := by
      rw [hpdef, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      ring
    have hww : w ⬝ᵥ w = p ⬝ᵥ p + γ ^ 2 * leverageOf (D.atom e) := by
      rw [hpdef, sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct,
        dotProduct_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, dotProduct_comm w (D.atom e), hγ, dotProduct_self_eq_leverage (D.atom e)]
      ring
    rw [hγ, hga, hgb, hww]
    exact planar_lift_quadratic hte hte1 hpos hplan hpair

/-! ## 5. The covering target -/

/-- **THE PLANAR COVERING.**  Every `(6,3)` design has an atom `e` and a planar
dominator `{a, b}` at `e` whose lift `{e, a, b}` dominates the design.
STRICTLY stronger than the cell.  MEASURED at one hundred and twenty thousand
designs with no failure. -/
def PlanarCoveringSixThree : Prop :=
  ∀ D : WeightedDesign 6 3, ∃ e a b : Fin 6, e ≠ a ∧ e ≠ b ∧ a ≠ b ∧
    PlanarDominatesAt D e a b ∧ Dominates D ({e, a, b} : Finset (Fin 6))

/-- **THE CELL FROM THE PLANAR COVERING.** -/
theorem gtzWeighted_six_three_of_planarCovering (hcover : PlanarCoveringSixThree) :
    GtzWeighted 6 3 := by
  intro D
  obtain ⟨e, a, b, hea, heb, hab, -, hdom⟩ := hcover D
  refine ⟨{e, a, b}, ?_, hdom⟩
  rw [Finset.card_insert_of_notMem (by simp [hea, heb]),
    Finset.card_insert_of_notMem (by simp [hab]), Finset.card_singleton]

end Gtz
