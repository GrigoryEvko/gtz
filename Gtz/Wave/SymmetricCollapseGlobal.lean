/-
# The far region of the Klein-symmetric family: the short-coordinate leaves

The light kill of `SymmetricCollapseFarRegion` needs `ta, tb <= 1/100`.  This
module lands two of its leaves at EVERY weight of the family.  Under the
hypothesis `bq^2 <= 1/2` (the spikes carry at most half of a unit of `q`), the
heavy `q`-coordinate passes one at every weight, because
`tw (wq^2 - 1) = ta + tb - tb bq^2 >= ta + tb/2`.  Then:

* if `bp^2 >= 2` and `2 wn^2 > 1`, the orbit `{w,g,b}` is strict, and its
  `(p,q)` minor is at least `1/2`;
* if `2 wn^2 <= 1` and `2 ap^2 > 1`, the orbit `{w,a,e}` is strict, and its
  `(q,n)` minor times `ta tw` is at least `(ta + tb)/4`.

The margins are linear in the light weight, not quadratic.  The region
`bq^2 <= 1/2` contains none of the pole points of the three faces (ledger
addendum eighty-seven), where `bq^2 = 1`.

The swap `q <-> n` and the 3-cycle of the pairs carry the two leaves to the
other five coordinates (`not_isTie_of_short_coordinate`).

MEASURED, not proved (`scratchpad/fakecrux/logs/qkf_leaf.log`,
`qkf_coarse.log`): the two remaining leaves under `bq^2 <= 1/2`, the corner
leaf `2 wn^2 <= 1, 2 ap^2 <= 1` and the leaf `2 wn^2 > 1, bp^2 < 2`, have no
tie, and their margins vanish linearly with a pair weight.  No weight box beyond
the two-light corners of `SymmetricCollapseRotate` closes: on each face of the
weight simplex the least margin is `64 (t1 t2)^2`, quadratic in the light weight.
-/
import Gtz.Wave.SymmetricCollapseRotate

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000

namespace Gtz

namespace SymmetricCollapseData

variable (d : SymmetricCollapseData)

/-! ## The heavy `q`-coordinate under a short spike -/

/-- **THE HEAVY `q`-EXCESS.**  `tw (wq^2 - 1) = ta + tb - tb bq^2`. -/
theorem tw_mul_wq_sq_sub_one :
    (1/2 - d.ta - d.tb) * (d.wq ^ 2 - 1) = d.ta + d.tb - d.tb * d.bq ^ 2 := by
  have hY := d.parseval_q'
  linear_combination hY

/-- Under `bq^2 <= 1/2` the heavy `q`-excess is at least `ta + tb/2`. -/
theorem tw_mul_wq_sq_sub_one_ge (hQ : d.bq ^ 2 ≤ 1/2) :
    d.ta + d.tb / 2 ≤ (1/2 - d.ta - d.tb) * (d.wq ^ 2 - 1) := by
  rw [d.tw_mul_wq_sq_sub_one]
  have htb := d.tb_pos
  nlinarith

/-- Under `bq^2 <= 1/2` the heavy `q`-coordinate passes one at every weight. -/
theorem one_lt_wq_sq_of_short_q (hQ : d.bq ^ 2 ≤ 1/2) : 1 < d.wq ^ 2 := by
  have htw : 0 < 1/2 - d.ta - d.tb := d.tw_pos
  have hta := d.ta_pos
  have htb := d.tb_pos
  have h := d.tw_mul_wq_sq_sub_one_ge hQ
  by_contra hcon
  push Not at hcon
  have : (1/2 - d.ta - d.tb) * (d.wq ^ 2 - 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos htw.le (by linarith)
  linarith

/-- Under `bq^2 <= 1/2` the doubled heavy `q`-coordinate passes two. -/
theorem one_lt_two_mul_wq_sq_sub_one_of_short_q (hQ : d.bq ^ 2 ≤ 1/2) :
    1 < 2 * d.wq ^ 2 - 1 := by
  have htw : 0 < 1/2 - d.ta - d.tb := d.tw_pos
  have hta := d.ta_pos
  have htb := d.tb_pos
  have hY := d.parseval_q'
  have hkey : (1/2 - d.ta - d.tb) * (2 * d.wq ^ 2 - 1)
      = 1 - 2 * (d.tb * d.bq ^ 2) - (1/2 - d.ta - d.tb) := by
    linear_combination 2 * hY
  have hq : d.tb * d.bq ^ 2 ≤ d.tb / 2 := by nlinarith
  have hmul : (1/2 - d.ta - d.tb) * 1 < (1/2 - d.ta - d.tb) * (2 * d.wq ^ 2 - 1) := by
    rw [hkey]
    nlinarith
  exact lt_of_mul_lt_mul_left hmul htw.le

/-! ## The two leaves at every weight -/

/-- **LEAF `{w,g,b}` AT EVERY WEIGHT.**  A short spike in `q`, a spike that
passes `sqrt 2` in `p`, and a heavy pair that passes one along `n`. -/
theorem gapWGB_posDef_of_short_q (hQ : d.bq ^ 2 ≤ 1/2) (hB : 2 ≤ d.bp ^ 2)
    (hN : 1 < 2 * d.wn ^ 2) : d.gapWGB.PosDef := by
  rw [gapWGB_posDef_iff]
  refine ⟨by linarith, ?_, hN⟩
  have h2 := d.one_lt_two_mul_wq_sq_sub_one_of_short_q hQ
  have hkey : (d.bp ^ 2 - 1) * (2 * d.wq ^ 2 + d.bq ^ 2 - 1) - d.bp ^ 2 * d.bq ^ 2
      = (d.bp ^ 2 - 1) * (2 * d.wq ^ 2 - 1) - d.bq ^ 2 := by ring
  rw [hkey]
  have hB1 : 1 ≤ d.bp ^ 2 - 1 := by linarith
  have hprod : 1 * 1 ≤ (d.bp ^ 2 - 1) * (2 * d.wq ^ 2 - 1) :=
    mul_le_mul hB1 h2.le (by norm_num) (by linarith)
  linarith

/-- **LEAF `{w,a,e}` AT EVERY WEIGHT.**  A short spike in `q`, a heavy pair
that does not pass one along `n`, and a ghost that passes `1/sqrt 2` in `p`. -/
theorem gapWAE_posDef_of_short_q (hQ : d.bq ^ 2 ≤ 1/2) (hN : 2 * d.wn ^ 2 ≤ 1)
    (hA : 1 < 2 * d.ap ^ 2) : d.gapWAE.PosDef := by
  have hta := d.ta_pos
  have htb := d.tb_pos
  have htw : 0 < 1/2 - d.ta - d.tb := d.tw_pos
  have hY := d.parseval_q'
  have hZp := d.parseval_n'
  rw [gapWAE_posDef_iff]
  refine ⟨hA, d.one_lt_wq_sq_of_short_q hQ, ?_⟩
  -- the `(q,n)` minor times `ta tw`, in the shares
  have hkey : d.ta * (1/2 - d.ta - d.tb)
        * ((d.wq ^ 2 - 1) * (d.wn ^ 2 + 2 * d.an ^ 2 - 1) - d.wq ^ 2 * d.wn ^ 2)
      = (d.ta + d.tb - d.tb * d.bq ^ 2) * (2 * (d.ta * d.an ^ 2) - d.ta)
        - d.ta * (1/2 - d.ta * d.an ^ 2) := by
    linear_combination (d.ta * (2 * d.an ^ 2 - 1)) * hY - d.ta * hZp
  -- the ghosts carry at least a quarter plus half the light weights of the `n`-share
  have hZ : 1/4 + (d.ta + d.tb) / 2 ≤ d.ta * d.an ^ 2 := by
    have : (1/2 - d.ta - d.tb) * d.wn ^ 2 ≤ (1/2 - d.ta - d.tb) / 2 := by nlinarith
    linarith
  have hq : d.tb * d.bq ^ 2 ≤ d.tb / 2 := by nlinarith
  have hpos : 0 < (d.ta + d.tb - d.tb * d.bq ^ 2) * (2 * (d.ta * d.an ^ 2) - d.ta)
      - d.ta * (1/2 - d.ta * d.an ^ 2) := by
    have hu : d.ta + d.tb / 2 ≤ d.ta + d.tb - d.tb * d.bq ^ 2 := by linarith
    have hv : 1/2 + d.tb ≤ 2 * (d.ta * d.an ^ 2) - d.ta := by linarith
    have hprod : (d.ta + d.tb / 2) * (1/2 + d.tb)
        ≤ (d.ta + d.tb - d.tb * d.bq ^ 2) * (2 * (d.ta * d.an ^ 2) - d.ta) :=
      mul_le_mul hu hv (by linarith) (by linarith)
    have hrest : d.ta * (1/2 - d.ta * d.an ^ 2) ≤ d.ta * (1/4 - (d.ta + d.tb) / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hta.le
    nlinarith [mul_pos hta htb, sq_nonneg d.ta, sq_nonneg d.tb]
  have hf : 0 < d.ta * (1/2 - d.ta - d.tb) := by positivity
  rw [← hkey] at hpos
  exact pos_of_mul_pos_right hpos hf.le

/-- **THE TWO LEAVES GIVE A STRICT ORBIT.** -/
theorem orbitStrict_of_short_q (hQ : d.bq ^ 2 ≤ 1/2)
    (h : (2 ≤ d.bp ^ 2 ∧ 1 < 2 * d.wn ^ 2) ∨ (2 * d.wn ^ 2 ≤ 1 ∧ 1 < 2 * d.ap ^ 2)) :
    d.OrbitStrict := by
  rcases h with ⟨hB, hN⟩ | ⟨hN, hA⟩
  · exact Or.inl (d.gapWGB_posDef_of_short_q hQ hB hN)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (d.gapWAE_posDef_of_short_q hQ hN hA)))))))

/-- The short-spike leaves exclude a tie. -/
theorem not_isTie_of_short_q (hQ : d.bq ^ 2 ≤ 1/2)
    (h : (2 ≤ d.bp ^ 2 ∧ 1 < 2 * d.wn ^ 2) ∨ (2 * d.wn ^ 2 ≤ 1 ∧ 1 < 2 * d.ap ^ 2)) :
    ¬ IsTie d.design :=
  d.not_isTie_of_orbitStrict (d.orbitStrict_of_short_q hQ h)

/-! ## The five other coordinates, by the swap and the rotation -/

/-- The swap `q <-> n`: a short ghost in `n`. -/
theorem orbitStrict_of_short_n (hQ : d.an ^ 2 ≤ 1/2)
    (h : (2 ≤ d.ap ^ 2 ∧ 1 < 2 * d.wq ^ 2) ∨ (2 * d.wq ^ 2 ≤ 1 ∧ 1 < 2 * d.bp ^ 2)) :
    d.OrbitStrict :=
  (d.orbitStrict_swap_iff).mp (d.swap.orbitStrict_of_short_q hQ h)

/-- The rotation: a short ghost in `p`. -/
theorem orbitStrict_of_short_ghost_p (hQ : d.ap ^ 2 ≤ 1/2)
    (h : (2 ≤ d.an ^ 2 ∧ 1 < 2 * d.bq ^ 2) ∨ (2 * d.bq ^ 2 ≤ 1 ∧ 1 < 2 * d.wn ^ 2)) :
    d.OrbitStrict :=
  (d.orbitStrict_rotate_iff).mp (d.rotate.orbitStrict_of_short_q hQ h)

/-- The double rotation: a short heavy in `n`. -/
theorem orbitStrict_of_short_heavy_n (hQ : d.wn ^ 2 ≤ 1/2)
    (h : (2 ≤ d.wq ^ 2 ∧ 1 < 2 * d.ap ^ 2) ∨ (2 * d.ap ^ 2 ≤ 1 ∧ 1 < 2 * d.bq ^ 2)) :
    d.OrbitStrict :=
  (d.orbitStrict_rotate_iff).mp
    ((d.rotate.orbitStrict_rotate_iff).mp (d.rotate.rotate.orbitStrict_of_short_q hQ h))

/-- The swap and the rotation: a short spike in `p`. -/
theorem orbitStrict_of_short_spike_p (hQ : d.bp ^ 2 ≤ 1/2)
    (h : (2 ≤ d.bq ^ 2 ∧ 1 < 2 * d.an ^ 2) ∨ (2 * d.an ^ 2 ≤ 1 ∧ 1 < 2 * d.wq ^ 2)) :
    d.OrbitStrict :=
  (d.orbitStrict_swap_iff).mp
    ((d.swap.orbitStrict_rotate_iff).mp (d.swap.rotate.orbitStrict_of_short_q hQ h))

/-- The swap and the double rotation: a short heavy in `q`. -/
theorem orbitStrict_of_short_heavy_q (hQ : d.wq ^ 2 ≤ 1/2)
    (h : (2 ≤ d.wn ^ 2 ∧ 1 < 2 * d.bp ^ 2) ∨ (2 * d.bp ^ 2 ≤ 1 ∧ 1 < 2 * d.an ^ 2)) :
    d.OrbitStrict :=
  (d.orbitStrict_swap_iff).mp
    ((d.swap.orbitStrict_rotate_iff).mp
      ((d.swap.rotate.orbitStrict_rotate_iff).mp
        (d.swap.rotate.rotate.orbitStrict_of_short_q hQ h)))

/-- **A SHORT COORDINATE WITH ITS TWO COMPANIONS EXCLUDES A TIE AT EVERY
WEIGHT.**  Each of the six squared coordinates at most `1/2` gives a strict
orbit when one of its two companion conditions holds. -/
theorem not_isTie_of_short_coordinate
    (h : (d.bq ^ 2 ≤ 1/2 ∧ ((2 ≤ d.bp ^ 2 ∧ 1 < 2 * d.wn ^ 2) ∨ (2 * d.wn ^ 2 ≤ 1 ∧ 1 < 2 * d.ap ^ 2)))
      ∨ (d.an ^ 2 ≤ 1/2 ∧ ((2 ≤ d.ap ^ 2 ∧ 1 < 2 * d.wq ^ 2) ∨ (2 * d.wq ^ 2 ≤ 1 ∧ 1 < 2 * d.bp ^ 2)))
      ∨ (d.ap ^ 2 ≤ 1/2 ∧ ((2 ≤ d.an ^ 2 ∧ 1 < 2 * d.bq ^ 2) ∨ (2 * d.bq ^ 2 ≤ 1 ∧ 1 < 2 * d.wn ^ 2)))
      ∨ (d.wn ^ 2 ≤ 1/2 ∧ ((2 ≤ d.wq ^ 2 ∧ 1 < 2 * d.ap ^ 2) ∨ (2 * d.ap ^ 2 ≤ 1 ∧ 1 < 2 * d.bq ^ 2)))
      ∨ (d.bp ^ 2 ≤ 1/2 ∧ ((2 ≤ d.bq ^ 2 ∧ 1 < 2 * d.an ^ 2) ∨ (2 * d.an ^ 2 ≤ 1 ∧ 1 < 2 * d.wq ^ 2)))
      ∨ (d.wq ^ 2 ≤ 1/2 ∧ ((2 ≤ d.wn ^ 2 ∧ 1 < 2 * d.bp ^ 2) ∨ (2 * d.bp ^ 2 ≤ 1 ∧ 1 < 2 * d.an ^ 2)))) :
    ¬ IsTie d.design := by
  apply d.not_isTie_of_orbitStrict
  rcases h with ⟨hQ, h⟩ | ⟨hQ, h⟩ | ⟨hQ, h⟩ | ⟨hQ, h⟩ | ⟨hQ, h⟩ | ⟨hQ, h⟩
  · exact d.orbitStrict_of_short_q hQ h
  · exact d.orbitStrict_of_short_n hQ h
  · exact d.orbitStrict_of_short_ghost_p hQ h
  · exact d.orbitStrict_of_short_heavy_n hQ h
  · exact d.orbitStrict_of_short_spike_p hQ h
  · exact d.orbitStrict_of_short_heavy_q hQ h

end SymmetricCollapseData

/-- **THE SHORT-SPIKE LEAVES OF THE FAMILY**, as a named Prop with explicit
bounds: at every weight, a member with `bq^2 <= 1/2` has a strict orbit when
`bp^2 >= 2` and `2 wn^2 > 1`, or when `2 wn^2 <= 1` and `2 ap^2 > 1`. -/
def SymmetricCollapseShortSpikeLeaves : Prop :=
  ∀ d : SymmetricCollapseData, d.bq ^ 2 ≤ 1/2 →
    ((2 ≤ d.bp ^ 2 ∧ 1 < 2 * d.wn ^ 2) ∨ (2 * d.wn ^ 2 ≤ 1 ∧ 1 < 2 * d.ap ^ 2)) → d.OrbitStrict

/-- **THE SHORT-SPIKE LEAVES HOLD AT EVERY WEIGHT.** -/
theorem symmetricCollapseShortSpikeLeaves_holds : SymmetricCollapseShortSpikeLeaves :=
  fun d hQ h => d.orbitStrict_of_short_q hQ h

end Gtz
