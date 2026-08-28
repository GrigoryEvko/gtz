# GTZ `(6,3)` goal ledger

Updated: 2026-08-28.

Terminal goal: prove `Gtz.GtzWeighted 6 3` with `lake build Gtz Gtz.Audit`
green and the final theorem pinned to exactly
`[propext, Classical.choice, Quot.sound]`; alternatively, stop on an exact
primitive `(6,3)` tie.

## Open surface

- [K] `Gtz.gtzWeighted_six_three_of_pairMinorNonneg_of_coMinorNonneg`
  (`Gtz/Wave/CapturedPlaneAssembly.lean`):
  `PairMinorNonnegSixThree ∧ CoMinorNonnegSixThree -> GtzWeighted 6 3`.
- [C] `Gtz.PairMinorNonnegSixThree`: open pair family.
- [C] `Gtz.CoMinorNonnegSixThree`: open co-minor family.
- [K] `Gtz.coMinorNonnegAt_of_coexistenceEmpty`: the three named
  coexistence Props imply the co-minor conclusion at one primitive tie with
  strict pair minors.
- [K] `Gtz.dominates_fourSet_of_pairMinorNonneg`: the weak pair family alone
  makes every four-set of a primitive `(6,3)` tie dominate.
- [C] Exhaustion: every failure sequence of the pair/co-minor families enters
  one of the analyzed compactification charts.

## Interior spike face

- [K] `Gtz/Wave/SpikeEndpointCirculation.lean`:
  `planarRefusalForm_eq_norm_add_two_det_mul`,
  `cleared_loneSign_refusal_identity`,
  `weighted_shadow_sq_le_half_norm_of_loneSign`,
  `shadowCirculation_column_sum_zero`,
  `shadowCirculation_pairLift_balance_zero`, and
  `shadowCirculation_costSlope`. Full gate green at 10,314 jobs; all six pins
  show exactly `[propext, Classical.choice, Quot.sound]`.
- [H] Canonical limit: after outside sign normalization,
  `sum p_d k_d = 0`, `B = sum p_d k_d k_d^T`, `A + B = I_2`, and the outside
  whitening is the canonical weighted simplex.
- [H] Shadow table `Delta_id = det(s_i,k_d)`, `D_ij = det(s_i,s_j)`:
  `Delta p = 0`, the Pluecker row relation, refusal products
  `|s_i|^2 + 2 Delta_id Delta_ie >= 0`, and the four-set identity
  `2 sum_d Delta_id^2 - (sum_d Delta_id)^2 >= 2 |s_i|^2`.
- [H] Cone aggregate: `b_i := sum p_d Delta_id^2 <=
  a_i := sum_{j != i} D_ij^2`. Hence
  `det A >= trace A / 4`.
- [H] Exact first-order LP: feasibility is `Phi(alpha) >= 1`; PFL is only the
  constant-one-pair subcase.
- [H] Alpha-free minimax:
  `max_alpha Phi(alpha) = min_lambda max_i C_i(lambda)` over the full
  outside-dependent balanced coupling polytope.
- [H] Endpoint reduction: every balanced coupling is a constant pair mixture
  plus one independent column circulation per outside label. Each circulation
  changes all three costs with the sign of
  `Delta_1d Delta_2d Delta_3d`, so an optimum lies at a cost-decreasing endpoint
  in every column. The nine-variable minimax reduces to a two-variable
  piecewise-linear endpoint problem; generic certificates have six edges.
- [H] Sign classes: bijective, `2+1`, and `3-to-1` lone-sign maps are the only
  projective sign patterns. At `det A = trace A / 4`, each row has canonical
  form proportional to `1 - e_f/p_f`; repeated lone-sign labels force
  proportional inside atoms, hence `D_ij = 0`.
- [C] Endpoint coupling inequality: the two-variable endpoint minimum is
  strictly below one throughout the strict interior.

## Measured fixtures and counterexamples

- [M] Strict feasible PFL counterexample: all limiting cone, outside-minor,
  outside-refusal and four-set constraints hold, while `min L_ij > 1`.
- [M] On a moment-corrected reconstruction of that point, the unrestricted
  mixed minimax is about `0.768834`; the endpoint reduction gives about
  `0.768836`.
- [M] The explicit bijective circulation certificate at the same basin has
  all three coordinate costs below one.
- [M] Searches for the full `Phi` criterion found no interior value at or
  above one; records approach one only toward degenerate faces. This is not a
  proof of the endpoint inequality.

## Boundary residuals

- [C] `D_ij -> 0`: nested inside spike / proportional normalized shadows.
- [C] `p_d -> 0`: outside satellite face.
- [C] `alpha_i -> 0`: changed asymptotic scaling, despite the alpha-free
  normalized LP.
- [C] `Delta_id -> 0`: transition between shadow sign classes and zero
  circulation derivative.
- [C] `m_de -> 0`: pair-family / K1 boundary.
- [C] `det X_out -> 0`: outside triple becomes a weak dominator.
- [C] Finite-`tau` stability: uniform error control away from the named faces.

## Closed doors

- [M] PFL / the averaged `L_ij` lemma is false; strict feasible witnesses have
  `min L_ij > 1`.
- [M] The sign of `det(I - 2B)` does not decide the face; verified feasible
  points occur on both sides.
- [M] Constant-in-outside-label mixtures can have optimum above one; a full
  outside-dependent mixture is necessary.
- [M] The proposed large-normalized-atom selection `|s_i|^2 > trace A - 2 det A`
  is false at a strict PFL witness.
- [K] One-sided sharp-duality scalar bounds are not a decision mechanism; the
  involution is used only as a halving/transport device in the landed tree.

## Next action

Falsify or certify the endpoint coupling inequality over the full strict
canonical feasible set, split by the three shadow sign classes. Use the exact
endpoint construction rather than an alpha grid. If it survives, clear the
three endpoint cost inequalities into the shadow variables and land only the
algebraic circulation/endpoint deltas under `Gtz/Wave/`; then treat the
`D_ij = 0` and `p_d = 0` faces separately.
