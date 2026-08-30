# GTZ `(6,3)` goal ledger

Updated: 2026-08-29.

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
- [K] `Gtz.coMinorNonnegAt_of_sharedPairCoexistenceEmpty`
  (`Gtz/Wave/CoexistenceReduction.lean`): the single Prop
  `SharedPairCoexistenceEmptySixThree` implies the co-minor conclusion at every
  primitive tie with strict pair minors.  The same module lands
  `sharedAtomCoexistenceEmpty_of_sharedPair` and
  `disjointCoexistenceEmpty_of_sharedPair`; shared-atom and disjoint
  coexistence are not independent residuals.
- [C] `Gtz.SharedPairCoexistenceEmptySixThree`: the sole coexistence residual
  for the co-minor family.
- [K] `Gtz.gtzWeighted_six_three_of_pairMinorPositive_of_nonblind`: the cell
  follows from the global strict pair target together with the strictly smaller
  `NonblindSharedPairCoexistenceEmptySixThree` residual.  The blind branch is
  kernel-empty under `PairMinorPositiveSixThree`.
- [C] `Gtz.NonblindSharedPairCoexistenceEmptySixThree`: the sole branch of
  shared-pair coexistence left after strict sharp transport.
- [K] `Gtz.dominates_fourSet_of_pairMinorNonneg`: the weak pair family alone
  makes every four-set of a primitive `(6,3)` tie dominate.
- [C] Exhaustion: every failure sequence of the pair/co-minor families enters
  one of the analyzed compactification charts.
- [K] `Gtz/Wave/CoexistenceReduction.lean`:
  `triple_trichotomy_of_isTie_of_pairGapMinor_pos`,
  `exists_eq_smul_of_two_brackets_eq_zero`,
  `sharedAtomCoexistenceEmpty_of_sharedPair`,
  `disjointCoexistenceEmpty_of_sharedPair_of_sharedAtom`,
  `disjointCoexistenceEmpty_of_sharedPair`, and
  `coMinorNonnegAt_of_sharedPairCoexistenceEmpty`.  A mixed triple is a
  dominator, an independent enemy, or dependent.  The first two alternatives
  produce a shared-pair coexistence; repeated dependence makes a proportional
  pair or puts the enemy in one plane.  Therefore one Prop carries all three
  overlap cases.  Commit `213c40e`; reported full gate 10,327 jobs and the six
  audit pins show exactly `[propext, Classical.choice, Quot.sound]`.
- [K] `Gtz/Wave/SharedPairNullCurrency.lean`:
  `pairGapMinor_le_pairAdjForm_of_blind_sharedPair`,
  `forall_compl_pairGapMinor_le_pairAdjForm_of_blind_sharedPair`,
  `pairGapMinor_mul_complWeight_le_pairAdjForm_complBudget_of_blind_sharedPair`,
  `pairAdjForm_enemyCompl_budget_eq_of_blind_sharedPair`,
  `pairAdjForm_enemyCompl_budget_sub_pairGapMinor_mass_eq`,
  `pairGapMinor_mul_complWeight_lt_pairAdjForm_complBudget_of_blind_sharedPair`,
  and `exists_compl_pairGapMinor_lt_pairAdjForm_of_blind_sharedPair`.  The
  proposed null-reading identities were already landed upstream; this module
  composes them with four-set domination.  In the blind branch every enemy-
  complement label obeys `m_ab <= pairAdjForm(a,b,w;f)`, and Parseval gives the
  exact strict slack
  `(1-t_a)m_bw + (1-t_b)m_aw + (t_a+t_b+t_e)m_ab > 0`, hence one strict
  complementary label.  This is now auxiliary on the main path because the
  following module kills the blind branch outright under the global strict
  target.  Full gate green at 10,329 jobs; all seven pins show exactly
  `[propext, Classical.choice, Quot.sound]`.
- [K] `Gtz/Wave/SharedPairBlindBranchKill.lean`:
  `fourSetComplGapPositive_of_pairMinorPositive`,
  `posDef_fourSet_of_pairMinorPositive`,
  `false_of_blind_sharedPair_of_pairMinorPositive`,
  `exists_nonblind_nullProbe_of_sharedPair_of_pairMinorPositive`,
  `sharedPairCoexistenceEmpty_of_pairMinorPositive_of_nonblind`,
  `coMinorNonnegSixThree_of_pairMinorPositive_of_nonblind`, and
  `gtzWeighted_six_three_of_pairMinorPositive_of_nonblind`.  Global strict pair
  positivity applies at the transported sharp tie and gives a positive
  determinant for every original four-set; the weak half gives PSD, so every
  four-set is positive definite.  A blind enemy preserves the dominator's
  nonzero null probe after insertion and is impossible.  Thus only the
  nonblind shared-pair branch remains.  Full gate green at 10,329 jobs; all
  seven pins show exactly `[propext, Classical.choice, Quot.sound]`.
- [K] `Gtz/Wave/DiamondFenceTwoRayObstruction.lean`:
  `diamondFence_chamber_twoRay_false` and
  `diamondFence_chamber_twoRay_overshoot_lt`.  In one symmetry-reduced chamber
  of the diamond fence, the smaller of the two extreme KKT-ray overshoots and
  two mixed-triple caps imply
  `q(x+y) <= 3(x-y)^2` and
  `9x^2 <= q^2 + 6y^2 - 2xy`.  Squaring and eliminating `q` factors the
  residue as
  `-y(7x-5y)(8x^2-xy+3y^2) >= 0`; hence `y=0`, then `q=3x`, where the required
  strict pair inequality reads `45 < -26x^2`, impossible.  This is the exact
  scalar core of the diamond-fence computation.  The same module now also
  lands the complete finite sign/order transport
  (`diamondFence_overshoot_abs_of_two`, `diamondFence_pair_abs_of_two`,
  `diamondFence_cross_abs_of_four`, and
  `diamondFence_canonical_twoRay_false`): all coordinate chambers reduce to
  this one.  The differential KKT necessity remains a separate [H] interface.
  Combined full gate green at 10,332 jobs; all six audit pins show exactly
  `[propext, Classical.choice, Quot.sound]`.
- [K] `Gtz/Wave/DiamondFenceCanonicalFrame.lean`: the explicit uniform
  Parseval diamond representative `diamondFenceDesign`, five exact pair-minor
  coordinate identities, six exact mixed-triple cap identities, and the two
  extreme-ray matrices `diamondFenceRayPlus/Minus`.  The headline
  `diamondFenceAtom_no_twoRay_escape_of_rayForms` says that no sixth vector can
  simultaneously overshoot both ray forms, satisfy the six required
  mixed-triple refusals, and have strict pair minors against all five diamond
  atoms.  Thus the complete static diamond-fence obstruction is kernel; only
  the differential statement that an escaping tie must overshoot every KKT
  extreme ray remains outside the kernel.  Combined full gate green at 10,332
  jobs; all seventeen audit pins show exactly
  `[propext, Classical.choice, Quot.sound]`.
- [K] `Gtz/Wave/HeavyAtomDeflation.lean` (commit `bf8c35e`):
  `exists_weightedFourSetGap_posSemidef_of_isTie` gives every erased atom a
  weighted four-set dominator; `forall_weightedFourSet_or_exists_strict`
  lands the erased dichotomy.  Branch A (`ErasedTieAt`) makes the deflated
  `(5,3)` design a primitive tie and lifts its full support law through
  `weightedFourSetGap_posSemidef_of_erasedTieAt`; branch B is an explicit
  strict weighted dominator.  The same module lands the weight-free four-set
  determinant expansion and `adjugateReading_le_of_isTie`, the exact cap used
  by the nonblind program.  Reported gate is green with standard pins; this
  turn's combined 10,332-job gate rechecks all nine pins at exactly
  `[propext, Classical.choice, Quot.sound]`.
- [K] `Gtz/Wave/DiamondFenceKktRays.lean`: the existing exact diamond chart
  datum has a signed multiplier syzygy with zero diagonal and commuting
  assembly.  Adding and subtracting it from the landed interior multiplier
  produces `diamondChartRayPlus_isBalanced` and
  `diamondChartRayMinus_isBalanced`, the two exact nonnegative KKT rays.  Their
  weight-slice marginals are exactly `1/5`, and
  `five_smul_conj_diamondChartRayPlus_eq_rayMinus` / `_RayMinus_eq_rayPlus`
  identify their physical pullbacks with the two matrices consumed by the
  canonical fence obstruction.  The generic theorem
  `one_le_sum_mul_reading_of_isChartBalancedMultiplier` lands the exact Farkas
  implication: compensated active slopes force multiplier-average overshoot.
  Full gate green at 10,333 jobs; all thirteen new audit pins show exactly
  `[propext, Classical.choice, Quot.sound]`.
  The compensated-slope implication remains a correct limiting Farkas step,
  but it is NOT the finite positive-weight criterion; the exact finite
  replacement is now kernel below.
- [K] `Gtz/Wave/DiamondFenceTraceSupport.lean`: both extreme assemblies have
  exact spectrum `(1/30, 1/15, 1/10, 4/15, 8/15)` (the first two entries swap
  between the rays).  Thus the diamond range is the three-dimensional bottom
  eigenspace and the kernel is separated by exactly `1/6`.  The global
  theorems `diamondChartRayPlus_trace_floor` and `_RayMinus_trace_floor` give,
  for every rank-three orthogonal projection `Q`,
  `1/5 + (1/6) tr((1-Pdiamond)Q) <= tr(A_ray Q)`.  In native block vocabulary,
  `sixth_mul_diamondKernelLeak_le_sum_ray{Plus,Minus}_chartTangentSlope` says
  the ray-weighted fixed-direction forms pay that leakage for every simplex
  weight vector.  Equality is rigid: `eq_of_projectionLeak_eq_zero` and the
  two ray consumers force `Q = Pdiamond`; the eight nonpositive frozen forms
  then force all weights to `1/5` by
  `weight_eq_diamondChartWeight_of_forall_diamondTightSlope_nonpos`.
  Consequently `eq_diamondChartPoint_of_forall_diamondTightSlope_nonpos` and
  its design-side corollary eliminate all hidden Grassmannian and weight drift
  from the frozen diamond system.  Full gate green at 10,334 jobs; all fifteen
  new pins show exactly `[propext, Classical.choice, Quot.sound]`.
- [K] `Gtz/Wave/DiamondFenceBlockCoercivity.lean`: the eight active diamond
  blocks now have exact transverse floors.  The four spine blocks have
  coercivity `3/10`, the four rim blocks `11/20`; after subtracting
  `mu * (I-uu^T)` the remainder is one explicit positive rank-one form.
  `diamondChartBlockAt_coercive_of_perturbation` spends a caller-supplied
  quadratic error `eta`, and `diamondChartBlockAt_fixedProbe_pinch` composes
  the result with the already-landed `probe_coercivity_pinch`.  The design-side
  theorem `diamondTie_fixedProbe_pinch` discharges non-positive-definiteness
  from a `(5,3)` tie automatically.  Full gate green at 10,336 jobs; all nine
  pins show exactly `[propext, Classical.choice, Quot.sound]`.
- [K] `Gtz/Wave/FiniteDeflationCriterion.lean`: the exact finite replacement
  for the false fixed-weight slope condition.  In the erased frame put
  `v = sqrt(1-t) R^T g_d`.  For every weakly dominating deflated triple with
  gap `Gamma`,
  `S_T(D)-I > 0 iff finiteDeflationRho Gamma t v < 1`, where
  `finiteDeflationRho = t * v^T (Gamma+tI)^-1 v`; hence a `(6,3)` tie forces
  `rho >= 1`.  For every deflated pair, the triple containing `d` is strict iff
  `finiteDeflationMixedGap = S_pair' + (1-t)(vv^T-I)` is positive definite;
  a tie refuses all ten such pair conditions.  Both statements follow from
  exact congruence identities, not limits.  Also kernel:
  `(v.u)^2 <= rho` at every unit null vector, and the strictness of that
  comparison is witnessed exactly by `Gamma=diag(0,1,1)`, `t=1/2`,
  `u=(1,0,0)`, `v=(0,2,0)`, where `rho=4/3` but `(v.u)^2=0`.  Full gate and
  seventeen pins: full gate green at 10,336 jobs, each showing exactly
  `[propext, Classical.choice, Quot.sound]`.
- [K] `Gtz/Wave/FiniteDeflationPairMinor.lean`: the strict inserted/base pair
  family is now transported into the same finite-deflation frame.  For erased
  weight `t`, transformed erased atom `v`, and surviving deflated atom `g`,
  `finiteDeflation_pairGapMinor_cleared` proves
  `((1-t)+t|v|^2) m_original = (|v|^2-1)(|g|^2-(1-t))-(v.g)^2`;
  the denominator is strictly positive, and
  `finiteDeflation_pairGapMinor_pos_iff` gives the exact sign equivalence.
  The module also lands the inverse rank-one metric and all three transported
  readings, with the actual-design bridge checked through the deflation
  congruence.  Full gate green at 10,339 jobs; all twelve pins show exactly
  `[propext, Classical.choice, Quot.sound]`.
- [K] `Gtz/Wave/FiniteDeflationZeroClassBoundary.lean`: the zero-total limit
  of one sharp `(2,2,1)` class is now excluded exactly.  For the remaining
  pair-class total `A`, split `alpha`, and erased weight `t`, the chart gives
  horizontal square `X`, vertical square `Z`, and singleton square `H`.  The
  complementary base dominator requires the radial threshold `R`, while the
  mixed triple supplies cap `C`.  The headline identity is
  `R-C = A / (2*(1-A)*(X-(1-t)))`; every factor is positive for
  `0<A<1`, `0<alpha<1`, `0<t`, so `C<R` and no radial square lies between
  them.  This proves the limiting face is empty rather than merely tangent;
  only its finite positive-class collar remains.  Standalone module compile
  and full 10,340-job gate are green; all six pins show exactly
  `[propext, Classical.choice, Quot.sound]`.
- [K/H] `Gtz/Wave/FiniteDeflationZeroClassCollar.lean`: in the symmetric
  active chamber, put the second class total equal to `delta^2`.  Symbolic
  expansion [H] identifies the coefficient of `delta` in the selected
  rho-minus-cap gap with positive geometric factors times
  `4*A^2*e - A^2 - 4*A*e - 2*A + 4`.  Kernel proves the exact decomposition
  `1 + 3*(A-1)^2 + 4*A*(1-A)*(1-e)`, hence the numerator is at least one and
  the full displayed first-correction coefficient is strictly positive for
  interior class/direction data.  Thus the finite class initially widens,
  rather than reverses, the zero-class moat.  Standalone compile and full
  10,341-job gate are green; all four pins show exactly
  `[propext, Classical.choice, Quot.sound]`.
- [K] `Gtz/Wave/FiniteDeflationCollarDirection.lean`: the continuous inserted-
  direction variable is eliminated from the collar.  After the collapsing-
  class label is selected by the sign of the horizontal/vertical product,
  each cleared residue is `affine(Q) + c*sqrt(Q*(1-Q))` with `c>=0`.
  `collarSemicircle_chord_to_one` and `_from_zero` prove the exact two chord
  inequalities.  The consumers `affine_add_semicircle_pos_on_to_one` and
  `_from_zero` reduce positivity on `[B,1]` and `[0,B]` to endpoint
  positivity.  Therefore the only shared nontrivial direction residue is the
  scalar endpoint `Q=B`; `Q=0,1` are separate axis endpoints.  Standalone
  compile and full 10,342-job gate are green; all four pins show exactly
  `[propext, Classical.choice, Quot.sound]`.
- [K] `Gtz/Wave/FiniteDeflationCollarRadical.lean`: the shared endpoint
  radical is safely eliminated.  For `radicand>=0` and `coefficient>0`,
  `base_add_mul_sqrt_pos_iff` proves
  `0 < base + coefficient*sqrt(radicand)` iff
  `0 < base` or `base^2 < coefficient^2*radicand`; no unsafe squaring or sign
  loss remains.  The same module extends the repository's previously orphaned
  Bernstein core to three variables via `bernstein_coeff_floor_three` and
  `bernstein_coeff_pos_three`.  Standalone compile and full 10,343-job gate
  are green; all four pins show exactly
  `[propext, Classical.choice, Quot.sound]`.
- [K] `Gtz/Wave/FiniteDeflationSymmetricBernstein.lean`: the measured
  symmetric large-endpoint certificate is now a kernel object.  The exact
  `17 x 9 x 7` rational table is stored as `23 + slack` with
  `slack : NNRat`, so coefficient nonnegativity is structural rather than an
  external decision.  `symmetricLargeEndpointBernsteinData_ge_twentyThree`
  certifies every one of the 1,071 entries, and
  `twentyThree_le_symmetricLargeEndpointBernsteinValue` applies the landed
  three-variable tensor theorem to give a uniform value floor of `23` on the
  whole cube.  Standalone compile and full 10,344-job gate are green; all four
  pins show exactly `[propext, Classical.choice, Quot.sound]`.
- [K] `Gtz/Wave/FiniteDeflationSymmetricWeld*.lean`: the detached Bernstein
  table is welded to one explicit power-basis polynomial.  Seventeen
  separately compiled middle conversions and seven outer conversions prove
  `symmetricLargeEndpointBernsteinValue_eq_core`; consequently
  `symmetricLargeEndpointCore_pos` gives strict positivity of that core on
  `[0,1]^3`.  Splitting the conversions keeps the 1,071-coefficient replay
  within bounded memory.  Full gate green at 10,363 jobs; every new pin has
  only `[propext, Classical.choice, Quot.sound]` (the lookup equalities need
  only `propext`).  The semantic weld to the original rational rho/cap
  formulas is not claimed here.
- [K] `Gtz/Wave/FiniteDeflationSymmetricSemantic.lean` and
  `FiniteDeflationSymmetricCoefficient.lean`: the normalized symmetric
  large-regime endpoint is now closed at finite weight.  The semantic module
  defines the rational base, radical coefficient, and radicand at
  `A=x/2`, `B=x*ratio/20`; the exact factor theorem
  `symmetricLargeEndpointClearedResidual_eq_core` identifies the cleared
  squared residual with `6553600000000 * symmetricLargeEndpointCore`.
  `symmetricLargeEndpointSquaredResidual_pos` transfers core positivity
  through all nonzero denominator factors.  The coefficient's separate
  degree `(4,2,2)` Bernstein table has 45 entries, all at least `2595`, so its
  sign is positive; safe radical elimination then gives the unsquared theorem
  `symmetricLargeEndpointRadicalResidual_pos` throughout the strict cube.
  Full gate green at 10,365 jobs, with every new theorem pinned to the standard
  three axioms (finite lookup equalities need only `propext`).  This closes the
  normalized symmetric formula, not yet the upstream chart-to-formula bridge
  or asymmetric class splits.
- [K] `Gtz/Wave/FiniteDeflationAsymmetricBernstein*.lean`,
  `FiniteDeflationBernsteinPower.lean`, and
  `FiniteDeflationAsymmetricPower.lean`: the exact arbitrary-split tensor is
  now kernel data.  Twenty-one independently compiled outer slices store all
  40,425 coefficients as the floor `978431510289600` plus `NNRat` slack.
  `floor_le_asymmetricLargeEndpointBernsteinValue` iterates the Fin-indexed
  Bernstein floor through degrees `(20,10,4,4,6)`, and
  `asymmetricLargeEndpointBernsteinValue_pos` gives strict positivity on the
  five-cube.  Fixed-degree transforms for 4, 6, 10, and 20 reconstruct an
  ordinary nested power evaluation without expanding the full tensor;
  `asymmetricLargeEndpointBernsteinValue_eq_powerValue` and
  `asymmetricLargeEndpointPowerValue_pos` complete that staged weld.  The
  vector-literal representation was rejected after one slice reached 9 GB;
  lightweight `Fin.cases` slices compile independently in bounded memory.
  Full gate green at 10,390 jobs and all twelve public theorem pins show only
  `[propext, Classical.choice, Quot.sound]`.  Still open: the exact collision
  between this nested power value and the compact semantic asymmetric
  squared-residual core.
- [K] `Gtz/Wave/FiniteDeflationAsymmetricMiddle*.lean`: the four inner power
  transforms are no longer merely abstract.  For each of the 21 outer
  Bernstein labels, one independently compiled signed
  `11 x 5 x 5 x 7` rational table is proved equal to
  `asymmetricLargeEndpointPowerRatio i`; the packaged theorem is
  `asymmetricLargeEndpointPowerRatio_eq_middle`.  Every slice contains a
  1,925-coefficient collision and was compiled separately with bounded
  two-lane memory.  The final 21-term outer transform is deliberately not
  expanded: the next lane pivots to the structural monotonicity below.
- [K] `Gtz/Wave/FiveThreeTieClassPattern.lean`: the sharp rank-two dual of
  every primitive `(5,3)` tie has class pattern exactly `(2,2,1)`.
  `card_tieClass_naimarkSharp_le_two` wraps the landed complementary-triple
  obstruction: three labels in one sharp class would give three dependent
  complements through one pair upstairs, contradicting primitivity.
  `sum_card_tieClasses_eq_size` and `exists_tieClasses_two_two_one` then turn
  exactly three nonempty classes, each of size at most two and totaling five,
  into two pair classes and one singleton.  The headline
  `exists_two_two_one_tieClasses_naimarkSharp` applies this to every chosen
  Naimark sharp frame.  Thus the measured `(3,1,1)` branch is kernel-empty.
  Full gate green at 10,337 jobs; all four pins show exactly
  `[propext, Classical.choice, Quot.sound]`.
- [K] `Gtz/Wave/StrictPairLeverageFloor.lean` (commit `e80593e`): the weighted
  leverage floor.  `two_add_weight_lt_leverage_mul_of_strictPairs`: positive
  pair minors at one atom force `l_a (1 + 2 t_a) > 2 + t_a`, from the landed
  row law with its diagonal, at every `(m,3)` design with `m >= 2`.
  `leverage_dropped_eq_deflated_ratio` reads the erased leverage as
  `|v|^2 / ((1-t) + t |v|^2)`, and
  `two_add_weight_lt_deflatedLeverage_mul_of_strictPairs` transports the
  floor to `|v|^2 (1 + t) > 2 + t`.
  `smul_congr_tripleGap_eq_mixedGap_add_atom_sub_atom` lands the shared-pair
  identity of the deflated frame: the image of a triple gap through a pair is
  the mixed pair gap plus the third atom matrix minus the erased atom matrix
  (the `M = N + w w^T - v v^T` form).  Full gate green at 10,413 jobs; all six
  pins show exactly `[propext, Classical.choice, Quot.sound]`.  Consequence:
  every relaxed branch-A corner with `|v|^2 -> 1` at bounded `t` violates the
  strict pair family.
- [M] Lightest-atom and half-weight strict scans
  (`finite_fence_lightest.py`, `finite_fence_half.py`, 2 seeds x 800 members
  x 6000 directions + 60 hops each): with all five inserted pair floors, the
  strict branch-A system is empty with worst log-gap `-0.48` under
  `t <= t'_min/(1+t'_min)` (factor 1.6, worst corner: singleton class total
  `C -> 0` with `t -> 0`) and `-0.17` under `t <= 1/2` (factor 1.19, worst
  corner: `t` on the cap, `C -> 0`).  The sharp involution swaps the two
  private atoms of a shared-pair coexistence, so the erased private atom can
  always be taken with `t <= 1/2`.  These are measured margins, not proofs.
- [M] Target-A max-min search at the enemy's private atom
  (`targetA_scan.py`, 22 parameters, `t <= 1/2`, `W` weak by construction,
  enemy strict, all twenty triples non-strict, fifteen strict pairs,
  heaviness, nonblind): without floors the supremum is `0` at the two-atom
  collapse (four weights `-> 0`, leverages `1e10`).  With weight floor `0.01`
  and leverage cap `60` the best values are `-0.00081` and `-0.0026`; at both
  records the active set is a cluster of five or six EQUAL slacks (the enemy,
  two base triples, three mixed triples), and the strict downstairs dominators
  have EQUAL margins (three at `0.0765`, five at `0.1053`).  The
  second-dominator funding is a cluster balance, not one triple.
- [K] `Gtz/Wave/SharedPairSharpPrivateSwap.lean`:
  `tripleBracket_naimarkSharp_compl_ne_zero` transports independence to the
  complementary sharp triple; `sharedPair_private_swap_naimarkSharp`
  transports a shared-pair dominator/enemy coexistence and swaps its two
  private atoms; and `private_weight_le_half_or_sharp_swapped` orients Target A
  so that the enemy-private atom being erased has weight at most `1/2`.
  The proof consumes the named sharp design, not the plain Gale dual, and
  reapplies the global strict pair target at the transported primitive tie.
  Full gate green at 10,415 jobs; all four pins show exactly
  `[propext, Classical.choice, Quot.sound]`.
- [K] `Gtz/Wave/SharpCoexistenceSwap.lean`: the Prop-level half-weight
  reduction on top of the pointwise swap above.
  `HalfWeightNonblindSharedPairCoexistenceEmptySixThree` is the nonblind
  shared-pair residual with the extra hypothesis `2 t_e <= 1`, and
  `nonblindSharedPairCoexistenceEmpty_of_halfWeight` proves that, under the
  global strict pair target, the half-weight Prop gives the full nonblind
  Prop.  The proof transports the tie, primitivity, the strict pair family,
  the dominator, the enemy, and the nonblind probe to the sharp design, where
  the two private atoms interchange and the erased one is the lighter.
  **The residual of Target A is now the half-weight Prop: the enemy-private
  weight is at most one half, and the `t -> 1` regime is off the Target-A
  path.**  The module also carries
  `tripleBracket_compl_eq_zero_of_naimarkSharp_bracket_eq_zero`, a
  null-vector proof of the complement bracket transport; its content overlaps
  the landed `naimark_bracket_law`, and a later cleanup can merge the two.
- [M] Target-A weight-floor scaling (`targetA_scan.py`, `targetA_polish.py`):
  the max-min value of the full Target-A system at the lighter private atom
  is LINEAR in the weight floor (`-0.0028` at floor `0.03`, `-0.0005` at
  `0.01`, `-0.0002` at `0.003`), with the floor constraint inside the
  equal-slack active cluster at every polished record.  The supremum is zero
  and is approached only as one weight vanishes; the vanishing atom lies
  outside both triples of the coexistence, so the limit object is a `(5,3)`
  design that carries the coexistence, which the kernel `(5,3)` support law
  forbids.  The records also show two exactly coplanar erased-design triples
  that share one atom (the `(2,2,1)` family shadow) and three strict
  downstairs dominators of equal margin.  Named structure of the kill:
  (i) Target A on a weight-floored region, margin linear in the floor;
  (ii) the zero-weight boundary in the SPIKE chart: the vanishing atom keeps
  constant share `t * l ~ 0.03-0.04` while its weight vanishes, so the limit
  object is a `(5,3)` design plus a rank-one Parseval defect, not a `(5,3)`
  subdesign.  The plain atom-removal limit dissolves the coexistence (the
  enemy determinant flips positive, the dominator becomes strict, pairs and
  heaviness stay strict).  The named boundary residual is Target A in the
  live-weight-at-zero chart, the analogue of the closed one-zero stratum of
  the anchored `(5,3)` program.
- [M] The spike chart is scanned (`targetA_spike.py`, three seeds): its
  supremum is exactly zero, attained at an interior-weight point where all
  eight cross-class compressions are singular at the same time.  The
  projection of the five atoms onto the defect-orthogonal plane is exactly a
  `(2,2,1)` three-parallel-class rank-two `(5,2)` tie, and the kernel class
  law `l = (1 + 1/T)/2` holds at all three classes to the shown digits.  The
  dominator pair and the enemy's non-shared pair each contain one same-class
  parallel pair, and the singleton atom has zero spike component.  The
  Target-A boundary family is therefore classified with about eight
  parameters.  The named kill: write the enemy determinant condition on this
  family exactly and decide it by hand, then glue with a floored-interior
  certificate.  The finite-leverage resolution perturbs the tight
  compressions at order `1/l`, which is why every finite scan is negative.
- [M] The spike face closes at first order with margin `0.72`
  (`targetA_spike_face.py`): at the attained boundary point the eight tight
  compressions have gradient rank six in the chart parameters, and a
  nonnegative multiplier annihilates every chart tangent with an `eps`-slope
  sum of `+0.717` along the exact finite-leverage resolution.  A tie needs
  every compression nonpositive, so no bounded-velocity family of
  finite-leverage refuters converges to this boundary point.  The
  annihilating cone is two-dimensional, as at the diamond fence.  Remaining:
  the same certificate over the whole attaining subfamily of the classified
  base, and the mechanization by the diamond-fence pattern (canonical frame,
  exact rays, static obstruction).  Extended: four attaining points in three
  distinct class strata all close with the whole annihilating cone positive
  (slope ranges `[+0.58,+0.72]`, `[+0.22,+0.55]`, `[+0.017,+0.17]`,
  `[+0.44,+0.56]`; eight tight compressions and rank six at every point).
  The mechanization target is one annihilating multiplier with positive
  `eps`-slope per stratum, as a rational function of the classified family
  parameters.
- [H/M] The exact `eps`-slope of a tight compression at the spike face is
  `slope_ij = 1 - (u_ij . P S_ij d)^2 / sigma`, verified to five decimals at
  all eight tight compressions of the seed-3 attaining point.  The
  compression is `sigma`-free because `P R(sigma) = P`, so the `W`-pin drift
  drops at first order, and the block form gives the rank-one correction
  `-(eps/sigma) r r^T` with `r = P S_ij d`.  A later sweep found one
  attaining point in the `{b,w},{f,e}` stratum with cone range
  `[-0.028, +0.128]`: the whole-cone-positive property fails there, but the
  cone maximum stays positive, so the certificate must be a chosen
  multiplier, not an arbitrary cone element.  Both certificate ingredients
  are closed-form on the classified family.  The cone-maximum
  infimum is measured: over all visited attaining points the maximum of the
  `eps`-slope over the annihilating cone never drops below `+0.128` (weak
  stratum) and is at least `+0.55` elsewhere, so the chosen-multiplier
  certificate has a uniform measured floor of about `0.13` on the sampled
  family.
- [M] The saved spike records were independently reconstructed in the defect
  basis by `scratchpad/analyze_targetA_spike_boundary.py`.  The genuine zero
  records have two parallel classes and one singleton; all eight cross-class
  plane compressions are singular to `2.2e-14`, while the weak dominator has
  determinant zero and the enemy determinant is strictly negative (`-12.0953`
  and `-2.8834` in two chambers).  Thus the boundary itself is inhabited: no
  zeroth-order enemy-sign contradiction exists.  The canonical finite
  resolution gives every active compression null eigenvalue the same positive
  shift, so the first-order KKT cone is the correct obstruction.
- [K/M] `Gtz/Wave/RankTwoClassPairMultiplier.lean`: the scalar KKT certificate
  of the `(2,2,1)` spike shadow is kernel.  For positive class totals
  `A+B+C=1`, put `D_AB=A+B-2AB` and
  `lambda_AB=C*D_AB/((1-A)(1-B))` cyclically.  The three multipliers are
  positive and sum to one.  The class leverage laws, unit-kernel equation,
  and cross-class pairing square give the exact active null readings
  `r_A^2=A(1-B)/D_AB` and `r_B^2=B(1-A)/D_AB`; consequently all three
  multiplier marginals equal one.  `scratchpad/solve_ranktwo_spike_kkt.py`
  reconstructed the full eight-edge cone: its two extreme rays differ only
  by a four-cycle transportation move and have these same class-pair totals.
  Full gate green at 10,422 jobs; all eleven pins show exactly
  `[propext, Classical.choice, Quot.sound]`.
- [K] `Gtz/Wave/RankTwoClassPairForce.lean`: the vector dictionary for one
  active cross-class compression is kernel.  Two independent planar pairings
  determine a vector, and `rankTwoClassPair_nullForce_eq` proves
  `(x.u)u = (e_x+e_y)^-1 * (e_y x - (x.y)y)` from the two scalar kernel
  equations, unit-null readings, and the cross-class pairing square.  This
  removes every eigenvector-sign choice from the KKT assembly.  Full gate
  green at 10,423 jobs; both pins show exactly
  `[propext, Classical.choice, Quot.sound]`.
- [K/M] `Gtz/Wave/RankTwoClassForceCompatibility.lean`: the
  excess-coordinate assembly of the class forces is now kernel.  Put
  `e_i = l_i-1` and `c_ij=x_i.x_j`.  The class law gives
  `T_i=1/(2e_i+1)`; `sum T_i=1` clears to
  `4e_1e_2e_3=e_1+e_2+e_3+1`.  Rank two of the three-line Gram, together with
  `c_ij^2=e_i e_j`, then gives
  `c_12 c_13 c_23=-e_1e_2e_3`, hence
  `c_13 c_23=-e_3 c_12` cyclically.
  `rankTwoExcessClassForce_cross_compatibility` proves, generically under any
  permutation of the three classes, that
  `(F_i/T_i).x_j=(F_j/T_j).x_i`; its denominator-cleared residue is exactly a
  multiple of the cubic excess relation.  The formulas were independently
  checked by `scratchpad/solve_ranktwo_spike_kkt.py`.  Full gate green at
  10,424 jobs; all four pins show exactly
  `[propext, Classical.choice, Quot.sound]`.
- [K] `Gtz/Wave/PlanarCompatibleNormalizer.lean`: the common symmetric
  normalizer is now a generic kernel construction.  For independent source
  vectors `x1,x2` and targets `y1,y2`, the operator
  `Lambda=[y1 y2]*[x1 x2]^-1` maps the basis.  The compatibility
  `x1.y2=x2.y1` makes it symmetric, and two further cross compatibilities
  force `Lambda*x3=y3`.  The headline
  `exists_symmetric_planarNormalizer_of_cross_compatible` packages all three
  mappings.  Full gate green at 10,425 jobs; all seven pins show exactly
  `[propext, Classical.choice, Quot.sound]`.
- [K] `Gtz/Wave/RankTwoClassNormalizerAssembly.lean`: the actual three-class
  KKT normalizer is assembled.  `rankTwoExcessClassForce_scaled_cross_compatibility`
  clears the class weights, and `exists_rankTwoClassForce_normalizer` derives
  the three cyclic pairing products, instantiates all cross compatibilities,
  and produces one symmetric `Lambda` satisfying
  `Lambda*x_i=(2e_i+1)F_i=F_i/T_i` for all three classes.  Full gate green at
  10,427 jobs; all three pins show exactly
  `[propext, Classical.choice, Quot.sound]`.
- [K] `Gtz/Wave/SpikeTripleSchur.lean` and
  `Gtz/Wave/SpikeCompressionInvariance.lean`: the finite spike-triple error is
  kernel.  `spikeGap_form_split` gives the exact completed-square split;
  non-strict domination supplies an orthogonal refusal whose compression form
  is at most `(x^T S d)^2/(d^T S d+L-1)`.  The defect whitener acts identically
  on `d^perp`, so this compression is independent of the defect mass.  Full
  10,429-job gate; all five pins show exactly
  `[propext, Classical.choice, Quot.sound]`.
- [K] `Gtz/Wave/RankTwoClassTangentAnnihilation.lean`: the class-level KKT
  differential identity is complete.  `rankTwoExcessClassForce_self_pairing`
  proves `x_i.F_i=T_i`, so the assembled normalizer reads one on every class
  line.  `sum_rankTwoExcessClassForce_dot_tangent_eq_zero` then contracts the
  explicit normalizer with the full linearized Parseval matrix equation and
  proves `sum_i F_i.dx_i=0`.  Full gate green at 10,429 jobs; all four pins
  show exactly `[propext, Classical.choice, Quot.sound]`.
- [K] `Gtz/Wave/TwoByTwoTransportationEndpoints.lean`: the individual-label
  KKT cone is reduced to two explicit endpoints.  A nonnegative `2 x 2` table
  with fixed row and column marginals is parameterized by its northwest entry;
  `transportationTwo_northwest_between_endpoints` bounds it between the two
  greedy tables, and `transportationTwo_linearCost_le_endpoint_max` proves
  every linear slope cost is at most the larger endpoint cost.  The chosen-ray
  problem is therefore exactly two scalar endpoint inequalities.  Full gate
  green at 10,431 jobs; all seven pins show exactly
  `[propext, Classical.choice, Quot.sound]`.
- [K] `Gtz/Wave/ClassPairProductTransportation.lean`: the natural symmetric
  weight-product multiplier lies inside every paired-class transportation
  interval.  Its four entries are
  `L*a_i*b_j/(A*B)`; they are nonnegative and have the required proportional
  row/column marginals.  `classPairProductCost_le_endpoint_max` proves the
  better greedy endpoint slope is at least the product-multiplier slope.
  Hence it is sufficient to prove the symmetric inequality
  `sum mu_prod q_ij < sigma`; endpoint selection then fires automatically.
  Full gate green at 10,432 jobs; all four pins show exactly
  `[propext, Classical.choice, Quot.sound]`.
- [K/M] `Gtz/Wave/SpikeProductMultiplierIdentity.lean`: the symmetric product
  pairing has collapsed to one scalar amplitude.  If the three class cross
  moments span the one-dimensional Gram kernel with squared amplitude `k^2`,
  then `m_i m_j=-2 k^2 T_i T_j c_ij`.  The cyclic product-multiplier cross
  correction is exactly `2 k^2`, hence the complete Schur numerator is
  `1-sigma+2k^2`.  Therefore the product certificate—and consequently the
  better transportation endpoint—fires whenever
  `k^2 < sigma - 1/2`.  The saved records satisfy this with positive room;
  the adversarial product record has `sigma≈0.53693`, `k^2≈0.0188`, and
  positive product pairing `≈0.0675`.  Full gate green at 10,433 jobs; all
  three pins show exactly `[propext, Classical.choice, Quot.sound]`.
- [K] `Gtz/Wave/SharedPairEnemyBudgets.lean`: the pair-complement row itself
  was already kernel as `weighted_tripleGapDet_pairCompl`.  The new consumers
  define its nonnegative debt and prove that an enemy's weighted determinant
  depth is charged simultaneously to each of its three pairs:
  `enemy_three_pairGapDetDebts` gives the coefficients `t_e`, `t_b`, and `t_a`
  against the `{a,b}`, `{a,e}`, and `{b,e}` debts respectively.  Full gate
  green at 10,415 jobs; all three pins show exactly
  `[propext, Classical.choice, Quot.sound]`.
- [K/M] `Gtz/Wave/SharedPairEnemyTransverseBudget.lean`: the finite transverse
  enemy budget is kernel.  Rather than introduce a global pseudoinverse,
  `repairedInverse_is_kernelSolution` constructs the transverse solve as
  `alpha * (M+vv^T)^-1 w`.  The exact inverse split and rank-one Schur give
  its currency strictly above `alpha^2-beta^2`; the null equation converts
  this to
  `(1-t)(alpha^2-1)+(a.u)^2+(b.u)^2`.
  `overshootExcess_add_pairReadings_lt_repairedInverseCurrency` is the assembled
  form intended for Target A.  Full gate green at 10,417 jobs; all six pins
  show exactly `[propext, Classical.choice, Quot.sound]`.
  Before mechanization, `scratchpad/test_shared_pair_enemy_budget.py` retained
  100,000 random local blocks with `M` PSD of corank one, `M+vv^T` PD, and
  enemy downdate of signature `(2,1)`: zero violations.  The closest slack was
  `9.33418e-6`; its sign, inverse reading above one, transverse determinant,
  and repaired determinant were re-evaluated at 100 decimal digits.  This is
  a structural test of the exact local block, not a scan of the missing global
  outer-triple collision.
- [K] `Gtz/Wave/SharedPairEnemyDeflationBridge.lean`: the abstract enemy
  budget is now identified with the exact finite-deflation chart.
  `finiteSharedPairDominatorGap_add_inserted_eq_mixedTriple` proves that the
  repaired dominator is the mixed four-set matrix;
  `finiteSharedPairDominatorGap_add_inserted_sub_private_eq_mixedPair` proves
  that its private-atom downdate is the mixed enemy matrix; and
  `finiteSharedPair_enemyBudget` consumes four-set positivity, enemy
  non-PSDness, and a nonblind unit null probe to expose the repaired-inverse
  currency in deflated-design vocabulary.  Full gate green at 10,418 jobs;
  all four pins show exactly `[propext, Classical.choice, Quot.sound]`.
- [K] `Gtz/Wave/SharedPairEnemyProbeTransport.lean`: the original Target-A
  data now feeds the finite enemy budget without hand bookkeeping.
  `exists_unit_congrNullProbe` transports and normalizes an original null
  probe through an invertible congruence while preserving its nonblind
  reading.  `finiteSharedPairDominatorGap_eq_smul_congr_originalTripleGap`
  identifies the transported kernel matrix, and
  `not_posSemidef_finiteDeflationMixedGap_of_original_det_neg` transports the
  enemy sign by the exact determinant factor `(1-t)^3 * det(R)^2`.  The
  headline `exists_unit_finiteSharedPair_enemyBudget_of_original` consumes the
  original null probe, strict four-set, and negative enemy determinant and
  produces the unit finite-chart probe together with the repaired-inverse
  lower bound.  Full gate green at 10,421 jobs; all six pins show exactly
  `[propext, Classical.choice, Quot.sound]`.
- [K] `Gtz/Wave/StrictMarginResolventBound.lean`:
  `finiteDeflationRho_le_of_spectralFloor` gives
  `rho <= t |v|^2/(s0+t)`, and
  `strictMargin_le_of_one_le_finiteDeflationRho` turns the tie price
  `rho >= 1` into `s0 <= t (|v|^2-1)`.  Thus every strict downstairs
  dominator in branch B is quantitatively near singular in proportion to the
  erased weight.  Full 10,421-job gate and both pins are standard-axiom clean.
- [K] `Gtz/Wave/FiveThreeTieClassGram.lean`: the coordinate-free Gram normal
  form of the `(2,2,1)` sharp classes.  `leverage_eq_of_mem_tieClass` and
  `atomMatrix_eq_of_mem_tieClass` show that members of one class have equal
  leverage and differ only by sign, so each pair class is one rank-one atom
  matrix.  `sq_pairing_eq_excess_mul_excess_of_not_mem_tieClass` gives the
  exact cross-class pairing square
  `(g_A.g_B)^2 = (l_A-1)(l_B-1)`, and the two sum theorems collapse every class
  to its total weight and regroup Parseval into the three class blocks.  Full
  gate green at 10,338 jobs; all five pins show exactly
  `[propext, Classical.choice, Quot.sound]`.

## Interior spike/disjoint laboratory (the disjoint route is now off-path)

- [K] `Gtz/Wave/SpikeEndpointCirculation.lean`:
  `planarRefusalForm_eq_norm_add_two_det_mul`,
  `cleared_loneSign_refusal_identity`,
  `weighted_shadow_sq_le_half_norm_of_loneSign`,
  `shadowCirculation_column_sum_zero`,
  `shadowCirculation_pairLift_balance_zero`, and
  `shadowCirculation_costSlope`. Full gate green at 10,314 jobs; all six pins
  show exactly `[propext, Classical.choice, Quot.sound]`.
- [K] The same module now also lands
  `nestedPair_weighted_mixedCost_le_one`,
  `nestedPair_weighted_mixedCost_lt_one`,
  `nestedPairOutsideGap_det_eq_zero`, and
  `nestedPair_doubleEquality_pairMinor_pos`, and
  `nestedPairOutsideGap_posSemidef`.  The proportional-inside mixed cost is
  strict off its double-equality locus; on that locus the canonical outside
  gap is positive semidefinite and singular while all three outside pair-minor
  formulas are positive.  Full gate green at 10,314 jobs; the new pin shows
  exactly `[propext, Classical.choice, Quot.sound]`.
- [K] The canonical double-equality gap now also carries the explicit nonzero
  null probe `nestedPairOutsideKernel`, with
  `nestedPairOutsideGap_mulVec_kernel_eq_zero` and
  `nestedPairOutsideKernel_ne_zero`.
- [K] `Gtz/Wave/DisjointWeightTrace.lean`:
  `trace_eq_weight_of_isolating_quadric`,
  `false_of_isolating_quadric_trace_nonpos`,
  `trace_eq_neg_trace_basisCongr_mul_defect`,
  `false_of_isolating_quadric_of_basisDefect_pairing_nonneg`,
  `false_of_isolating_quadric_of_complementBasis_pairing_nonneg`,
  `trace_mul_subsetGap_eq_indicator_sub_weight_of_isolating_quadric`,
  `trace_mul_subsetGap_eq_neg_weight_of_isolating_quadric`,
  `false_of_isolating_quadric_subsetGap_pairing_nonneg`,
  `exists_isolatingQuadric_trace_eq_weight_of_isPrimitiveDesign_of_isTie`, and
  `exists_isolatingQuadric_trace_pos_of_isPrimitiveDesign_of_isTie`.  A
  quadratic form reading one at one atom and zero at the other five has trace
  exactly equal to the isolated Parseval weight.  Against every subset gap it
  reads `1_{i in C} - t_i`; in particular, against a disjoint complementary
  gap it reads `-t_i < 0`.  In a complement basis this is the cyclic-trace law
  `tr F = -tr((H^T F H)(I-H^{-1}(H^T)^{-1}))`.  A nonnegative pairing in
  either vocabulary therefore kills the disjoint branch.  Full gate green at
  10,315 jobs and all pins show exactly
  `[propext, Classical.choice, Quot.sound]`.
- [K] `Gtz/Wave/CorankOneSignedWedge.lean`:
  `det_add_sub_atomMatrix_of_unitNull`,
  `secondInvariant_mul_addedReading_sq_le_of_unitNull_swapDet_nonpos`,
  `sum_mul_swapDet_eq_two_mul_secondInvariant_mul_reading_sub_cross`,
  `sum_one_sub_weight_mul_weight_mul_swapGapDet_eq`,
  `two_mul_secondInvariant_mul_outsideReading_le_mixedCross_of_swapDet_nonpos`,
  `two_mul_secondInvariant_mul_outsideReading_le_mixedCross_of_isTie`,
  `signedWedge_gapFamily_eq_secondInvariant_mul_sq_of_unitNull`,
  `signedWedge_gapFamily_eq_zero_of_unitNull_of_perp`,
  `wedgeBalance_of_unitNull`, `wedgeBalance_of_unitNull_of_perp`, and
  `exists_unitNull_wedgeBalance_of_dominates_of_isTie`.  At every subset gap
  killing a unit normal, the signed wedge total is exactly
  `2 * e2(gap) * (probe dot normal)^2`; on the null plane it vanishes, so the
  inside-inside plus outside-outside wedge mass equals twice the mixed mass.
  Every weak dominator at a tie now supplies this balance automatically.  A
  one-atom swap through the gap is exactly a normal-reading transfer minus one
  cross energy.  The co-weight/weight sum of all nine first-family swaps is
  exactly `2 * e2 * outsideNormalMass - mixedCrossEnergy`; at a primitive
  strict-minor tie their nonpositivity therefore gives the kernel floor
  `2 * e2 * outsideNormalMass <= mixedCrossEnergy`.  Full gate green at 10,316
  jobs and all eleven pins show exactly
  `[propext, Classical.choice, Quot.sound]`.
- [K] `Gtz/Wave/DisjointSwapAggregate.lean`:
  `det_add_sub_atomMatrix_eq_det_add_adjugate_sub_cross`,
  `sum_mul_swapDet_eq_det_add_adjugate_sub_cross`,
  `sum_subset_adjugateReading_eq_three_mul_det_add_trace`,
  `sum_subset_one_sub_weight_mul_adjugateReading_eq`,
  `sum_secondFamily_swapGapDet_eq`,
  `two_mul_compl_adjugateReading_le_cross_add_mass_mul_det`,
  `two_mul_compl_adjugateReading_lt_cross_of_swapDet_nonpos_of_gapDet_neg`, and
  `two_mul_compl_adjugateReading_lt_cross_of_isTie_of_gapDet_neg`.  The second
  nine mixed swaps, viewed as one-atom swaps around the failing enemy gap `N`,
  have exact co-weight/weight total
  `-tau_T*tau_Tc*det N + 2*outsideAdjReading - crossEnergy`.  At a primitive
  strict-minor tie with `det N < 0`, their nonpositivity gives the strict
  kernel ceiling `2*outsideAdjReading < crossEnergy`.  The 90-decimal witness
  in `scratchpad/disjoint_reverse_verify.py` checks the identity to
  `5.8e-86`.  Full gate green at 10,317 jobs and all eight pins show exactly
  `[propext, Classical.choice, Quot.sound]`.
- [K] `Gtz/Wave/DisjointSwapCycle.lean`:
  `crossProduct_swap_quadForm`,
  `pairedSwapDetSum_eq_potential_sub_cross`,
  `pairedSwapDetSum_fourCycle`,
  `subsetGap_add_complGap_eq_background`,
  `pairedSwapDetSum_subsetGap_eq`,
  `pairedSwapDetSum_subsetGap_fourCycle`,
  `pairedSwapDetSum_nonpos_of_isTie`,
  `pairedSwap_potential_le_cross_of_isTie`, and
  `pairedSwapCrossCost_pos_of_isPrimitiveDesign_of_isTie`.  Pair the two
  complementary directed swaps on an inside/outside edge.  Their determinant
  sum is `det M + det N + phi_out - phi_in - crossCost`, with vertex potential
  `phi_v = g_v^T(adj M-adj N)g_v` and common background
  `S_univ-2I`.  Every alternating four-cycle cancels the base determinants and
  all vertex potentials, leaving exactly the signed four-edge cross-cost
  circulation.  At a primitive strict-minor tie every edge cost is strictly
  positive and every paired determinant sum is nonpositive.  Full gate green
  at 10,318 jobs and all nine pins show exactly
  `[propext, Classical.choice, Quot.sound]`.
- [K] `Gtz/Wave/DisjointCramerBridge.lean`:
  `sq_det_veroneseGrid_mul_isolator_subsetGap_pairing_eq`,
  `isolator_subsetGap_pairing_nonneg_iff_cramerWeightProduct_nonpos`,
  `det_mul_veroneseWeightMinor_pos_of_isPrimitiveDesign_of_isTie`, and
  `false_of_cramerWeightProduct_nonpos_of_isPrimitiveDesign_of_isTie`,
  `eight_mul_cramerWeightProduct_eq_squaredPairingAdjugate_leverage`,
  `cramerWeightProduct_nonpos_iff_squaredPairingAdjugate_leverage_nonpos`, and
  `false_of_squaredPairingAdjugate_leverage_nonpos_of_isPrimitiveDesign_of_isTie`.
  For the
  unique isolator of an outside label,
  `(det V)^2 * tr(F_i(S_C-I)) = -det V * Delta_i`, where `V` is the Veronese
  grid and `Delta_i` its atom-only Cramer weight minor.  Off the conic locus,
  nonnegative isolator pairing is exactly a nonpositive Cramer product.  At a
  primitive tie every product is strictly positive, so the corrected final
  interface is: force `det V * Delta_i <= 0` for one label from the refusal
  geometry.  The same target is Gram-only:
  `8 * det V * Delta_i = (adj(squaredPairingGrid) * leverage)_i`; hence it is
  enough to force one component of this explicit adjugate row nonpositive.
  Full gate green at 10,319 jobs and all seven pins show exactly
  `[propext, Classical.choice, Quot.sound]`.
- [K] `Gtz/Wave/UniformPairMinorFloor.lean`:
  `squaredPairingGrid_eq_excess_outer_sub_pairGapMinorGrid`,
  `pairGapMinorGrid_mulVec_weight`,
  `sum_erase_pairGapMinor_eq_eight_mul_excess_sub_five_of_uniform`,
  `five_eighths_le_leverageExcess_of_uniform_of_pairMinorNonneg`,
  `squaredPairingGrid_posDef_of_stressFree`,
  `four_thirds_le_excess_squaredPairingGrid_inv_form`, and
  `det_neg_pairGapMinorGrid_lt_zero_of_stressFree`.  If `x_i = leverage_i-1`
  and `Q` is the full pair-minor grid (including its negative diagonal), then
  the squared Gram is exactly `x x^T - Q` and `Q * weight = leverage - 2`.
  At uniform weight this gives
  `sum_{j != i} m_ij = 8 (leverage_i - 1) - 5`, so the weak pair family forces
  the pointwise excess floor `leverage_i - 1 >= 5/8`.  Off the conic locus the
  squared Gram is positive definite, the excess has inverse squared-Gram norm
  at least `4/3`, and consequently `det(-Q) < 0`.  This exposes the Gram-only
  Cramer target as a rank-one downdate of the pair-minor matrix rather than an
  unrelated adjugate expression.  Full gate green at 10,320 jobs and all seven
  pins show exactly `[propext, Classical.choice, Quot.sound]`.
- [K] `Gtz/Wave/PairMinorLorentzWitness.lean`:
  `neg_pairGapMinorGrid_eq_squaredPairingGrid_sub_excess_outer`,
  `neg_pairGapMinorGrid_transpose`,
  `squaredPairingGrid_mulVec_pairMinorNegativeDirection`,
  `neg_pairGapMinorGrid_mulVec_pairMinorNegativeDirection`,
  `pairMinorNegativeDirection_form_neg`,
  `pairMinorNegativeDirection_ne_zero`,
  `neg_pairGapMinorGrid_form_pos_of_orthogonal`,
  `neg_pairGapMinorGrid_form_nonneg_of_orthogonal`,
  `posSemidef_neg_pairGapMinorGrid_add_atomMatrix_iff`,
  `neg_pairGapMinorGrid_diag_pos_of_heavy`,
  `neg_pairGapMinorGrid_offDiag_nonpos_of_pairMinorNonneg`,
  `neg_pairGapMinorGrid_mulVec_apply_eq_diag_sub_offDiag`,
  `abs_quadForm_le_of_offDiag_nonpos`,
  `abs_pairMinorNegativeDirection_form_neg`,
  `exists_pos_absNegativeDirection_and_mulVec_neg`, and
  `exists_pairMinor_neighbor_overload`.  The inverse-squared-Gram direction
  gives a strict negative direction of `-Q`, and `-Q` is strictly positive on
  its bilinear orthogonal complement; hence the existing rank-one cap criterion
  now applies to this six-dimensional matrix exactly.  Under the pair family
  `-Q` is a symmetric Z-matrix, so coordinatewise absolute value preserves a
  negative direction.  Consequently one positive coordinate has a negative
  image, equivalently
  `(2 leverage_i - 1) v_i < sum_{j != i} m_ij v_j` for the canonical
  nonnegative witness.  This is the valid local sign consequence; it makes no
  principal-cofactor claim.  Full gate green at 10,321 jobs and all sixteen
  pins show exactly `[propext, Classical.choice, Quot.sound]`.
- [K] `Gtz/Wave/DisjointTransportationEndpoint.lean`:
  `exists_nonincreasing_transportation_fourCycle_move`,
  `exists_nonincreasing_pairedSwap_fourCycle_move`,
  `transportationMinThree_le_first`,
  `transportationMinThree_le_second`,
  `transportationMinThree_le_third`,
  `transportationMinThree_nonneg`,
  `transportationMinThree_eq_one`, and
  `exists_nonincreasing_transportation_sixCycle_move`.  On an alternating
  rectangle, or on the chordless six-cycle of a `3 x 3` grid, the actual edge
  costs choose one of the two circulation directions; moving by the minimum
  mass in the subtracted class preserves every row and column marginal, keeps
  all masses nonnegative, kills at least one support edge, and does not increase
  the linear objective.  No Monge orientation is assumed.  The six-cycle
  theorem repairs a gap in the hand endpoint claim: a sparse `K_{3,3}` support
  can contain a chordless six-cycle and no positive rectangle.  Full gate green
  at 10,322 jobs and all eight pins show exactly
  `[propext, Classical.choice, Quot.sound]`.
- [K] `Gtz/Wave/DisjointTransportationSupport.lean`:
  `hasRectangle_or_hasSixCycle_of_six_le_supportCount`,
  `transportationSupportCount_le_five_of_no_cycles`,
  `positiveTransportationSupport_eq_true_iff`,
  `hasTransportationRectangle_positiveSupport_iff`,
  `hasTransportationSixCycle_positiveSupport_iff`,
  `hasPositiveRectangle_or_hasPositiveSixCycle_of_six_le_supportCount`, and
  `positiveTransportationSupportCount_le_five_of_no_cycles`.  Ordinary kernel
  `decide` exhausts all `2^9` Boolean supports: six supported edges force a
  rectangle or a six-cycle.  The result is transported to the strict-positive
  support of any real `3 x 3` multiplier grid.  Thus a grid admitting neither
  landed cycle move has at most five positive entries.  No `native_decide` is
  used.  Full gate green at 10,323 jobs and all seven pins show exactly
  `[propext, Classical.choice, Quot.sound]`.
- [K] `Gtz/Wave/DisjointTransportationDescent.lean`:
  `mem_transportationSupportEdges_positive_iff`,
  `positiveTransportationSupportCount_lt_of_pointwise`,
  `sum_ite_two_fin_three`,
  `replaceTransportationRectangle_nonnegative`,
  `replaceTransportationRectangle_rowMarginal`,
  `replaceTransportationRectangle_colMarginal`,
  `replaceTransportationRectangle_linearCost`,
  `replaceTransportationRectangle_positive_imp_old_positive`,
  `exists_missing_positive_of_replaceTransportationRectangle`, and
  `exists_transportationDescent_of_positiveRectangle`.  The scalar rectangle
  move is now lifted to a complete real `3 x 3` successor grid.  All nine new
  entries are nonnegative, all three row and three column marginals agree with
  the original grid, the total linear cost does not increase, and the positive
  support cardinality strictly decreases.  The support-cardinality lemma is
  label-independent and is the common induction interface for the six-cycle
  lift.  Full gate green at 10,324 jobs and all ten pins show exactly
  `[propext, Classical.choice, Quot.sound]`.
- [K] `Gtz/Wave/DisjointTransportationSixCycleDescent.lean`:
  `replaceTransportationSixCycle_nonnegative`,
  `replaceTransportationSixCycle_rowMarginal`,
  `replaceTransportationSixCycle_colMarginal`,
  `replaceTransportationSixCycle_linearCost`,
  `replaceTransportationSixCycle_positive_imp_old_positive`,
  `exists_missing_positive_of_replaceTransportationSixCycle`,
  `exists_transportationDescent_of_positiveSixCycle`,
  `exists_transportationDescent_of_six_le_supportCount`, and
  `exists_costNonincreasing_transportationEndpoint`.  The six-cycle move now
  has the same global descent package as the rectangle.  Well-founded recursion
  on strict support cardinality continues while either positive cycle is
  present and stops only at a genuinely cycle-free grid.  The endpoint is
  nonnegative, has exactly the original three row and three column marginals,
  has no larger linear cost, has no positive rectangle or six-cycle, and hence
  has at most five positive entries.  This completes the abstract `3 x 3`
  transportation endpoint theorem in kernel.  Full gate green at 10,325 jobs
  and all nine pins show exactly `[propext, Classical.choice, Quot.sound]`.
- [K] `Gtz/Wave/DisjointPairedMultiplierEndpoint.lean`:
  `transportationLinearCost_neg_right`,
  `exists_valueNondecreasing_transportationEndpoint`,
  `outerTransportationMass_nonnegative`,
  `outerTransportationMass_rowMarginal`,
  `outerTransportationMass_colMarginal`,
  `coWeightWeightTransportationMass_nonnegative`,
  `coWeightWeightTransportationMass_rowMarginal`,
  `coWeightWeightTransportationMass_colMarginal`, and
  `exists_coWeightWeight_pairedSwapEndpoint`.  Equal coefficients on the two
  directed refusal determinants are chosen deliberately, not inferred.  The
  natural dense mass `(1-t_inside) t_outside` has exact row marginals
  `(1-t_i) sum_d t_d` and column marginals
  `t_d sum_i (1-t_i)`.  Applying the abstract endpoint to the negative paired
  determinant grid yields a cycle-free mass with the same marginals, at most
  five positive entries, and paired determinant value no smaller than the
  dense natural mass.  Full gate green at 10,326 jobs and all nine pins show
  exactly `[propext, Classical.choice, Quot.sound]`.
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
- [M] Full endpoint-minimax falsification run at floor `1e-5`: 38 starts,
  15 strictly feasible after two-phase search.  Best records were about
  `0.9711` (bijective), `0.9478` (`2+1`), and `0.9769` (`3-to-1`).  Every
  record approached `p_d = 0`, `D_ij = 0`, or `Delta_id = 0`; no value at or
  above one was found.  Script: `scratchpad/spike_endpoint_search.py`.
- [M] The proposed uniform-slice `sqrt(85)` projector was reconstructed from
  its squared Gram magnitudes by enumerating all `2^10` switching classes at
  100 decimal digits.  Exactly two gauge representatives (`732`, `828`) are
  idempotent (error `3.6e-102`), the pair-minor floor is
  `0.2145712919409696...`, and exactly ten triples attain
  `F* = 1/2 - 3/sqrt(85)`.  The reported claim that all ten inactive triples
  equal `F* - 1/sqrt(340)` is false: only two do; the other eight split four
  and four at `0.0986786530...` and `0.00123493647...`.  Script:
  `scratchpad/sqrt85_projector_check.py`.  Global optimality remains measured,
  not proved.
- [M] The exact-radical `sqrt(85)` projector now has an independent rational
  KKT audit in `scratchpad/sqrt85_projector_check.py`.  The ten active
  multipliers are `213/3570` (four times), `335/3570` (four times), and
  `689/3570` (twice), summing to one.  Recomputing every bottom eigenvector
  from the radical projector gives active-eigenvalue error `2.3e-101`,
  Grassmann tangent residual `(I-P)GP` `2.2e-102`, and commutator residual
  `2.6e-102`.  This verifies the exact local KKT structure; it does not prove
  global optimality of the uniform slice.
- [M] The same exact-radical audit now checks the pair-minor matrix layer:
  `x^T (G squared-entrywise)^-1 x = 1.406636123837290018...`, with slack
  `0.07330279050395668...` above `4/3`; `det(-Q) =
  -74522.19854580336...`; and the uniform off-diagonal row law holds to
  `5.8e-101`.  These are fixture checks of the kernel identities, not evidence
  for global optimality.
- [M] Exact rational projector counterexample to the cheap five-cofactor route:
  `scratchpad/uniform_pair_cofactor_counterexample.py`.  It is the graph
  projector of an explicit rational `3 x 3` matrix, so every sign is decided in
  exact rational arithmetic.  All fifteen pair minors are strictly positive
  (minimum `0.00099983014743...`), every uniform five-set gap is positive
  definite (minimum eigenvalue `0.3548500081...`), and the squared Gram is
  nonsingular, but the principal cofactor of `-Q` obtained by deleting label 4
  is `+442.0090797549...` (a 268/266-digit exact rational).  Thus pair-family
  plus five-set positivity does not fix the cofactor signs.  The same point
  verifies the landed canonical and absolute-direction negative forms exactly.
- [M] Full disjoint complement-basis harness:
  `scratchpad/disjoint_chart_search.py`.  It enforces Parseval and a corank-one
  complementary dominator by construction, then checks all weights,
  leverages, pair minors, enemy independence/failure, and the two nine-triple
  mixed families.  The proposed implication “the second mixed family alone
  forces `mixedCrossEnergy < 2 * e2 * outsideNormalMass`” is false.  The witness
  in `scratchpad/disjoint_reverse_verify.py` was rebuilt at 90 decimal digits:
  Parseval error `2.95e-90`, minimum weight `0.1127`, minimum leverage excess
  `0.8754`, minimum pair minor `0.0001000000023`, enemy determinant
  `-0.0001000020`, largest second-family determinant `-0.0001000000219`, but
  `mixedCrossEnergy / (2 * e2 * outsideNormalMass) = 1.130409295...`.  Several
  first-family swaps are positive, so this is a negative control, not a tie.
- [M] The same 90-decimal witness verifies the paired-edge potential law to
  `2.6e-89` and the four-cycle law to `1.6e-89`.  Its nine four-cycle slopes
  occur on both sides of zero (minimum `-20.57168...`, maximum `49.33586...`),
  refuting any fixed Monge or anti-Monge orientation.  A valid circulation
  proof must choose the cost-decreasing direction from the configuration.
- [M] On the same witness the atom-only Cramer products are all positive
  (minimum `4990.48...`, scale-dependent) and the new polynomial
  isolator/Cramer bridge holds to `4.0e-87`; the Gram-only adjugate-row identity
  holds to `4.8e-86`.
- [M] Joint 18-determinant epigraph mode in
  `scratchpad/disjoint_chart_search.py` keeps every mixed determinant
  separately.  On compact slices `(weight,pair,enemy floors) =
  (0.02,0.001,0.001)` and `(0.05,0.005,0.005)`, SLSQP candidates have positive
  epigraph values (`0.00368`--`0.05061`).  Every active epigraph support mixes
  the two nine-triple families, but the supports change with the active weight,
  moment, and pair floors.  These are double-precision local KKT records, not
  verified global minima; they indicate a piecewise joint certificate rather
  than one fixed support.
- [M] High-precision paired-endpoint counterexamples:
  `scratchpad/disjoint_paired_endpoint_counterexample.py`.  Transportation
  maxima are obtained by exhaustive enumeration of all five-edge basic
  supports at 90 decimal digits.  At a strict interior disjoint chart point
  (Parseval error `1.5e-90`, pair-minor floor `0.0478`, enemy determinant
  `-0.503`) the optimized endpoint values for the natural `(1-t)t`,
  `t(1-t)`, and `tt` marginals are `-35.516`, `-3.847`, and `-1.864`; a mixed
  determinant is `+32.966`, so the point is not a tie.  A second strict point
  satisfies the ENTIRE first directed refusal family (`max det = -0.163`) yet
  the same three endpoint maxima remain `-61.879`, `-7.593`, and `-3.224`;
  its other directed family contains a positive determinant.  Thus structural
  data alone, and even one complete refusal family, do not force positivity of
  any of these natural paired endpoints.
- [M] Diamond-fence KKT test.  The `(5,3)` diamond has eight active dominators
  and a two-dimensional multiplier cone.  Its two normalized extreme rays put
  `2/15` on one opposite pair of spine dominators (the other pair gets zero)
  and `11/60` on each of the four spine-free dominators; the second ray swaps
  the opposite pair.  The two overshoot forms have eigenvalues
  `(1/6,1/3,1/2)`.  Against all ten caps and strict new-atom pair minors, the
  best common escape ratio is `21/41`; the cap radius is `122/41` while the
  other ray needs `122/21`.  The exact chamber inequality is now kernel in
  `DiamondFenceTwoRayObstruction`; the finite coordinate transport, both
  balanced extreme multipliers, and their physical ray forms are now kernel in
  `DiamondFenceCanonicalFrame` and `DiamondFenceKktRays`.  Only the passage
  from a genuine tie curve to compensated first-order slopes remains [H].
- [M] Full-Grassmannian falsification of the new trace floor:
  `scratchpad/diamond_ray_trace_floor.py` sampled 200,000 random rank-three
  projectors.  The smallest observed slacks were `0.0012748` and `0.0016669`;
  the diamond itself attained zero to `7e-17`, and the 100-digit spectral gap
  was exactly `1/6`.  The decision is kernel in `DiamondFenceTraceSupport`;
  these numbers are only the pre-proof negative control.
- [M] Exact symbolic first-order audit in
  `scratchpad/diamond_flat_space_exact.py`: the eight active diamond slope
  rows have rank exactly six in the ten-dimensional Grassmann/simplex tangent
  space, hence a four-dimensional common kernel.  The script prints a radical
  basis over `sqrt(6), sqrt(10), sqrt(15)`.  Thus no first-order spanning
  argument can make the KKT support strict; those four directions are the
  tangent shadow of the `(5,3)` tie family.
- [M] External finite-family scan reported 2026-08-29: over 895 primitive
  `(2,2,1)` members of the sharp-dual three-class `(5,2)` family and 29 erased
  weights, the relaxed finite domination/refusal system had no feasible point.
  That scan omitted the five inserted/base strict pair inequalities.  Its
  worst margin
  approached zero only at the degenerate corner `t -> 1`, class totals about
  `(0.087,0.097,0.817)`, with one base weight `0.0023` and leverage about 217.
  The `(3,1,1)` class was always nonprimitive; that portion is now kernel in
  `FiveThreeTieClassPattern`.  Emptiness of the finite `(2,2,1)` system and its
  quoted numerical margin remain measured; reproduce the coordinate normal
  form locally before using any constant from the scan.
- [M] Local class-adapted sharp-chart cross-check:
  `scratchpad/finite_family_class_chart.py`.  It builds the three rank-two
  class representatives from the kernel Gram laws, duplicates them in pattern
  `(2,2,1)`, and evaluates the already-landed sharp-hat formula through only
  the `2x2` inverse
  `Psharp = I - C H (H^T H-I)^-1 H^T C`.  Across 200 random members it agrees
  with the older trigonometric plus `5x5`-inverse construction, up to row
  switching, with worst error `3.8e-15`.  This validates the four-parameter
  coordinate chart; it is not an emptiness proof.
- [M] Local full finite Branch-A relaxation with all five strict inserted/base
  pair floors: `scratchpad/finite_family_class_scan.py`.  The pair floor is the
  exact kernel formula above.  A 600-member by 5000-direction scan found no
  feasible point; multi-start optimization reached best
  `log(ceiling/floor) = -2.403685e-5`, with floor `7.7439164` and ceiling
  `7.7437303`.  Equality is approached only by leaving the positive base
  simplex: one sharp class total is `7.52e-12`, two individual base weights
  are `4.71e-12` and `2.81e-12`, and the associated leverages diverge to
  `1.06e11` and `1.78e11`.  That finite-`t` terminus is only a local basin.
  The 100-digit explicit-frame blow-up in
  `scratchpad/finite_family_boundary_mp.py`, which sends the smaller class
  total below all retained orders and re-optimizes the surviving chart, finds
  the true supremal regime `t -> 1`, surviving split `alpha -> 1/2`, and
  `log(ceiling/floor) / A^2 -> -1/2`.  At `A=0.0035` the 100-digit gap is
  `-6.1363070389e-6` (`-0.5009230 A^2`).  Symbolic elimination of its stable
  active rho/cap pair produced the exact kernel identity above.  The numerical
  data establish neither compact-interior emptiness nor finite-class collar
  stability.
- [M] Two-regime finite-collar test:
  `scratchpad/finite_collar_selected_gap.py`.  A selected rho/cap comparison
  alone is FALSE: at the exact rational symmetric point
  `A=1/10`, `B=10^-6`, `t=1/2`, horizontal inserted direction, its gap is
  `-346556986775999518/481999759 = -7.1899825737e8`.  The complementary
  strict-B-pair/singleton-cap gap there is the positive exact rational
  `71999926000000/1999999`.  Taking the maximum of these two certificates
  produced zero nonpositive samples over 500,000 collar points and 600,000
  full-simplex points.  A further two-million-point regime test found the
  selected rho/cap certificate positive whenever vertical energy `Q >= B`,
  and the strict-pair/singleton-cap certificate positive whenever `Q < B`.
  Deterministic label selection by the sign of the horizontal/vertical product
  then survived roughly ten million additional samples on the explicit collar
  `A<=1/2`, `B<=A/10`.  Fixed weighted averages are false and lose the selected
  cross term.  Dropping that term is exactly refuted at
  `A=1/10`, `B=1/1000`, both splits `1/2`, `t=1/2`, `Q=B`: the rational
  cross-free large-regime core is
  `-39181815794304574131971/12800000000000000000000`.
  The cross term is structurally essential.  The direction interpolation is
  now kernel above; positivity of the sign-selected endpoint `Q=B` remains
  conjectural.
- [M] Exact symmetric `Q=B` radical audit:
  `scratchpad/finite_collar_bernstein.py` and the symbolic endpoint calculation.
  On `A=x/2`, `B=x*r/20`, `x,r,e in [0,1]`, the large-regime squared residual
  factors into manifestly positive prefactors times a polynomial whose
  three-variable Bernstein grid has 1,071 coefficients: zero negative, zero
  zero, with smallest coefficient
  `153060174627039/6553600000000 > 23`.  This is an exact rational
  computation; its finite coefficient table, uniform function floor,
  power-basis weld, semantic squared-residual factorization, coefficient sign,
  and unsquared positivity are now kernel above.  The remaining chart work is
  the algebraic identification of the actual class-adapted endpoint with these
  normalized functions and the extension away from symmetric splits.
  The small-regime squared residual is not uniformly positive because its
  rational base is often already positive; it must use the kernel disjunction
  above rather than unconditional squaring.
- [K/M] Exact asymmetric `Q=B` radical audit:
  `scratchpad/finite_collar_asymmetric_bernstein.py`.  For arbitrary class
  splits `alpha,beta in [0,1]`, the two selected cross readings share one
  radical because their square roots are a common factor divided by `beta`
  and `1-beta`.  After substituting `A=x/2`, `B=x*ratio/20`, the genuine
  squared residual factors into manifest positive rational factors and one
  polynomial of degrees `(20,10,4,4,6)` with 8,306 power terms.  Its exact
  natural-degree Bernstein tensor has 40,425 entries: zero negative, zero
  zero, and minimum `978431510289600`.  Ten million feasible Float64 points
  independently produced zero sign failures before the exact run.  The full
  tensor, its uniform floor, and its staged power reconstruction are now [K]
  above.  The measured derivation from the compact semantic endpoint formulas
  and the final coefficient collision remain [M/H], so arbitrary-split
  endpoint positivity itself is not yet claimed kernel.
- [M] The weight-only erased-five mixture law does not close the diamond fence:
  all 52 admissible sampled sixth atoms survived every erased-label LP (best
  reported value `-0.022727`).  The fence is closed by the two-ray
  atom-deformation KKT cone, not by a weight-covering average.  Do not spend a
  proof lane on that mixture law.

## Boundary residuals

- [H] `D_ij -> 0`: writing the proportional pair as `s_2 = rho s_1`, the
  two nonsingular pair choices give costs
  `X/(1+rho^2), X/(1+rho^2), Y`.  The aggregate cone laws bound all three by
  one, strictly unless `X = 1+rho^2` and `Y = 1`.  The double equality has the
  canonical chart landed above and lies on `det X_out = 0`.
- [C] `p_d -> 0`: outside satellite face.
- [C] `alpha_i -> 0`: changed asymptotic scaling, despite the alpha-free
  normalized LP.
- [C] `Delta_id -> 0`: transition between shadow sign classes and zero
  circulation derivative.
- [C] `m_de -> 0`: pair-family / K1 boundary.
- [C] `det X_out -> 0`: outside triple becomes a weak dominator.
- [K] `Gtz.DisjointCoexistenceEmptySixThree` is discharged conditionally by
  `disjointCoexistenceEmpty_of_sharedPair`; it is no longer a separate open
  target.  The disjoint chart and its endpoint machinery remain an off-path
  laboratory for candidate inequalities and boundary behavior.
- [H] Exact disjoint chart.  If the complementary dominator has column matrix
  `H`, put `K = (H^T H)^{-1}` and `L = I - K`.  Then `L` is positive
  semidefinite singular.  Writing the enemy triple as `H R`, and its weights
  and the dominator weights as diagonal matrices `P,Q`, Parseval is exactly
  `Q + R P R^T = K`.  Conversely
  `R = (K-Q)^{1/2} O P^{-1/2}` parametrizes every positive-weight point of this
  face.  The eighteen mixed tie refusals are the two determinant families
  obtained by replacing one column in either complementary triple.
- [C] Disjoint Cramer-weight sign: at a primitive six-atom configuration the
  isolator `F_i` is unique; there is no second form to construct.  Its pairing
  is the atom-determined Cramer coordinate
  `tr(F_i(S_C-I)) = -t_i`.  The geometric content is to force, from the
  eighteen refusals, strict ordinary pair minors, and the negative enemy
  determinant, some Cramer weight to be nonpositive (equivalently some existing
  isolator pairing to be nonnegative).  Kernel then contradicts positive
  Parseval weight and gives `DisjointCoexistenceEmptySixThree`.  Equality is a
  zero-weight locus, represented by the two-satellite fence family.
  The exact consumer is now
  `false_of_cramerWeightProduct_nonpos_of_isPrimitiveDesign_of_isTie`; the
  missing theorem has the concrete polynomial conclusion
  `exists i, det(veroneseGrid atoms) * veroneseWeightMinor atoms i <= 0`.
  Equivalently, by the landed Gram bridge, it is enough to prove
  `exists i, (adj(squaredPairingGrid atoms) * leverage)_i <= 0`.
- [H] Null-plane cancellation shape: the corank-one wedge balance supplies the
  exact common equality on the dominator's two-dimensional range.  It cannot
  reverse the isolator sign by itself (the balance is unconditional whereas
  the isolator pairing is always `-t_i`).  The missing step is therefore an
  outside- and probe-dependent nonnegative mixture of BOTH mixed-refusal
  families whose squared-bracket terms cancel against this balance and whose
  residue is `tr(F_i (S_C-I))` for one outside label.  A single probe,
  one-sided refusal family, or constant outside multiplier cannot suffice.
- [H] The two natural aggregates are now both kernel and compatible: the
  dominator family gives `2*I_C <= X_C`, while the strictly failing enemy
  family gives `2*I_T < X_T`.  No scalar comparison between these two separate
  totals is available (and the one-sided reverse is refuted).  The remaining
  information is precisely the deviation of the individual entries from
  their co-weight/weight aggregate; numerically the active deviations form
  sparse directed subgraphs of the `3 x 3` inside/outside swap grid.
- [K/H] The paired swap grid is a transportation-potential system.  The local
  support-elimination steps are now kernel for both possible cycle lengths:
  rectangles and chordless six-cycles.  Each step preserves the marginals,
  chooses its configuration-dependent nonincreasing direction, and removes an
  edge.  The earlier hand sentence “every perturbation is generated by
  four-cycles” was incomplete on sparse support: a chordless six-cycle has no
  supported rectangle.  The finite support theorem is now kernel too: six
  positive edges force one of the two moves, and no-cycle support has at most
  five edges.  Both moves are now bundled globally, and the support-cardinality
  recursion to a genuinely cycle-free, cost-nonincreasing endpoint is kernel.
  What remains [H] is application to the exact cancellation marginals of the
  joint two-family certificate and the finite analysis of its at-most-five-edge
  endpoint supports.
- [C] Finite-`tau` stability: uniform error control away from the named faces.

## Closed doors

- [M] PFL / the averaged `L_ij` lemma is false; strict feasible witnesses have
  `min L_ij > 1`.
- [M] The sign of `det(I - 2B)` does not decide the face; verified feasible
  points occur on both sides.
- [M] Constant-in-outside-label mixtures can have optimum above one; a full
  outside-dependent mixture is necessary.
- [M] The second mixed-refusal family alone does not reverse the natural
  first-family cross-energy floor; the 90-digit witness above has ratio
  `1.130409295...`.  Any disjoint kill must mix individual constraints from
  both nine-triple families rather than compare their separate aggregates.
- [M] The proposed large-normalized-atom selection `|s_i|^2 > trace A - 2 det A`
  is false at a strict PFL witness.
- [M] Pair-minor nonnegativity plus positivity of all five-set gaps does not
  force the five principal cofactors of `-pairGapMinorGrid` to be negative.
  The exact rational projector above has one positive cofactor with comfortable
  margins.  Any cofactor/Cramer sign proof must consume mixed triple refusals,
  not merely the pair family and the kernel five-set clause.
- [M] No one of the three natural paired transportation families has a
  structural-only positive endpoint, and the claim remains false after
  imposing the complete first directed refusal family.  The exact marginals
  are useful, but a sign proof must exploit both directed families beyond
  simply pairing equal edge coefficients.
- [K] One-sided sharp-duality scalar bounds are not a decision mechanism; the
  involution is used only as a halving/transport device in the landed tree.
- [H/M] Branch B cannot be killed by following its one strict weighted
  dominator alone.  Along the canonical insertion path that dominator's least
  eigenvalue has negative slope when the erased atom overshoots it; continued
  tiehood must therefore be funded by a second dominator or a triple through
  the erased atom at cap.  Producing that replacement is the cell in local
  form.  Do not schedule another single-dominator derivative argument.
- [K] A finite refusal does not imply null-line overshoot.  The exact rational
  counterexample in `FiniteDeflationCriterion` has `rho=4/3` and squared null
  reading zero.  Do not try to derive `1 <= (v.u)^2` from `1 <= rho` at positive
  erased weight; equality emerges only in the `t -> 0` limit.
- [M] The eight first-order diamond slopes do not span the tangent space:
  exact rank six, nullity four.  Do not try to close the finite family by
  first-order KKT rank alone.
- [M] Two proposed compact decompositions of the asymmetric positive core are
  false.  After subtracting the corner value and substituting all five
  variables by their distances from one, 18,618 of 37,226 displayed power
  coefficients are negative.  Centering the two split variables at `1/2`
  leaves all 25 split bidegrees and 6,721 negative coefficients.  Thus the
  final asymmetric bridge is not a simple “corner plus positive monomials” or
  “symmetric core plus split squares” identity.
- [M] Exact coefficient differences reveal a different structure: all 38,500
  forward Bernstein differences in `x` are strictly negative, and all 36,750
  forward differences in the collar ratio are nonpositive (34,999 negative,
  1,751 zero).  The alpha, beta, and surviving-weight directions have both
  signs.  Therefore the polynomial minimum reduces to `x=1`, `ratio=1`, where
  only a `(4,4,6)` boundary polynomial remains.  This monotonicity is measured
  from the exact landed table, not yet a semantic/core theorem.

## Next action

The main path still has two named residuals: `PairMinorPositiveSixThree` and
`NonblindSharedPairCoexistenceEmptySixThree`.  For Target A, sharp transport
now removes every `t -> 1` private-atom corner: erase the lighter private atom,
so `t <= 1/2`.  Branch A at this bound is measured empty with a factor about
`1.19`; it is certificate work, not the present idea frontier.

The next action is branch B.  The transverse lower bound, its exact
finite-deflation chart bridge, and the complete original-probe/sign transport
are now kernel.  The resolvent bound also shows every strict downstairs
dominator has margin at most `t * (|v|^2 - 1)`.

At the spike boundary, the individual null force and all scalar multipliers
all three force cross-compatibilities, and the compatible-normalizer
construction and concrete three-class normalizer assembly are now kernel.
The class-level tangent contraction and the complete `2 x 2` endpoint
selection are now kernel.  The remaining first-order boundary step is exactly
two scalar inequalities per attained class stratum: prove that the larger
greedy endpoint value of the closed-form Schur slope is positive.  The
product-transport and product-cost identities reduce this to the single
amplitude bound `k^2 < sigma - 1/2` on the attained family.  Derive that bound
from the weak-dominator pin and enemy condition in each class stratum; if one
stratum only reaches equality, use the stronger greedy endpoint there.  The selected
positive unit multiplier then
makes the multiplier-weighted sum of the eight compression slopes zero; the
positive unit multiplier cannot coexist with all eight required slopes at
most `-1`.  This closes first-order escape across the classified boundary.

Away from the spike face, the residual remains an UPPER bound for the
repaired-inverse currency from a
configuration-dependent cluster of finite dominator caps and the three
pair-row debts.  The Target-A search says the worst points have five or six
equal active slacks and several equal strict downstairs dominators; that
cluster, rather than one guessed second dominator, is the smaller named
residual.  One dominator, one ray average, or a fixed mixture is already a
closed door.

Keep the branch-A collar and disjoint transportation machinery as libraries,
not current lanes.  Do not return to the `t -> 1` collar, PFL, determinant-sign
heuristics, constant mixtures, a single probe, either one-sided disjoint
family, or the hollow-isolator wording.

## 2026-08-29: the spike-face criterion is exact and finite (three modules)

Three kernel landings replace the first-order slope analysis at the spike
boundary with an exact criterion.  `SpikeTripleSchur` gives the split form
and the refusal probe.  `SpikeCompressionInvariance` shows the defect
whitener fixes the orthogonal plane, so the compression form is defect-free,
and the refusal bounds the compression by `(x^T S d)^2 / (s + L - 1)`.
`SpikeDominationBridge` closes the loop at designs: a spike atom
`sqrt(L) d` adds one rank-one defect term to the subset sum
(`subsetSum_insert_spike`), and with a positive defect entry the STRICT
DOMINATION of the spiked set is EQUIVALENT to the strict Schur condition of
the base set on the plane orthogonal to `d`
(`dominatesStrict_insert_spike_iff`).  No epsilon and no limit appears.

This is the spike-face analogue of `FiniteDeflationCriterion` for branch A:
the same "exact and affine" move.  The face fence can consume the criterion
directly: at a resolved tie every spiked pair that must not dominate gives
an orthogonal probe with a quantitative compression bound, and the slope
numerator `(x^T S d)^2` is the same quantity the Farkas certificate weighs.
The parallel lane (tangent annihilation of the three class forces) is in
kernel through `RankTwoClassTangentAnnihilation`.  The missing spike piece
is the pairing of the two: probes from the criterion against the annihilated
tangents, per stratum, with the chosen multiplier.

## 2026-08-29: the product multiplier closes the spike face (measured)

Falsification first: the class-level aggregate alone does NOT decide the
fence.  At the adversarial attaining point (`stratum_worst_7`) the
tangent-annihilating multipliers with the correct class-block sums span
slope pairings `[-0.028, +0.128]` — a negative selection exists.  Any
certificate that works only with class aggregates cannot certify the sign.

Two measured discoveries repair this, both exact to the noise floor:

- **The block sums are forced.**  Over `{mu >= 0, G^T mu = 0, sum mu = 1}`
  on the eight tight compressions, each class-block sum is CONSTANT and
  equals the class-pair multiplier
  `mu(i,j) = T_k (T_i + T_j - 2 T_i T_j) / ((1-T_i)(1-T_j))` — the formula
  of `rankTwoClassPairMultiplier`, confirmed to six decimals at four
  points.  The kernel marginals are the aggregate truth.
- **The weight-product refinement is the certificate.**  The distribution
  `mu_p = mu_block * t_i t_j / Z_block` lies in the annihilating cone at
  every point (tangent residual ~3e-9, finite-difference noise) and pairs
  POSITIVELY with the eps-slopes at every attaining point: floor +0.0675
  at the adversarial point, up to +0.72 elsewhere, over ~50 points in
  three strata.  A 40-step adversarial descent of the pairing found
  nothing below +0.0675.

The pairing has one closed form.  The per-pair slope law
`slope_p = 1 - (u_p . S_p d)^2 / sigma` is verified per pair to 1e-5 or
better.  Because the multiplier sums to one and the defect trace gives
`sum_i t_i r_i^2 = 1 - sigma` with `r_i = g_i . d`, positivity is ONE
quadratic-form inequality in the readings on the W-weak slice:

    sum_p mu_p (a_p r_i + b_p r_j)^2 + sum_i t_i r_i^2 < 1 ,

with `a_p, b_p` the downstairs null readings of the classified pair — the
quantities of `rankTwoClassPair_firstNullReading_sq`.  Spike pairs are
automatically weak at the lift (the class law gives downstairs leverage
more than one), so the readings carry no extra constraint.

Named claims for the kernel: (K1) the weight-product distribution
annihilates every Parseval tangent — the per-atom refinement of
`sum_rankTwoExcessClassForce_dot_tangent_eq_zero`; (K2) the quadratic-form
inequality on the classified family.  Scripts:
`classforce_mu_test.py`, `blocksum_constancy_test.py`,
`product_mu_closedform.py`, `product_mu_sweep.py`,
`product_mu_adversarial.py` in the session scratchpad.

## 2026-08-29 (second entry): K2 sharpened — the wall is the W-weak slice

The hand reduction of K2 through class aggregates is exact up to one
constraint.  Facts measured exact at every saved point:

- The cross-Parseval law pins the class read-sums to one ray:
  `n_A = kappa * gamma_A / sqrt(l_A)` with `gamma` the plane Cramer
  coefficients of the three class directions (constant ratio to 1e-4).
- The per-class reading-square coefficient is ONE: `rho_A = 1` — this is
  the kernel `rankTwoClassPairMultiplier_marginals` in aggregate form.
- The generalized top eigenvalue of the unsigned block form is exactly 2,
  and the aligned endpoint equals twice the free endpoint.

As a result the aggregate relaxation of K2 is a segment in `kappa^2` with
value `(1-sigma) * (1 + kappa-fraction)`: the free endpoint needs only
`sigma > 1/2` (measured minimum 0.537 over the family), but the aligned
endpoint needs `sigma > 2/3`, which FAILS at half the points.  The true
pairing is positive everywhere (floor +0.0675), so the aligned aggregate
configurations are not realizable on the variety.  The only equality
available to forbid them is W-weakness (the upstairs dominator triple,
exactly weak, which pins `sigma`).  The ten no-spike triple constraints
are strict at every attaining point and W is the only active one.

THE NAMED RESIDUAL SHRINKS TO: on the classified `(2,2,1)` family with
readings `r` subject to the cross-Parseval ray law and W-weakness, the
product-multiplier cross sum obeys `sum mu cross^2 < sigma`.  Everything
else in the first-order fence is identity (K1 falls by hand: the product
split collapses block sums to `mu_AB t_i / T_A`, and the class law
`T = (2e+1)^{-1}` gives the per-atom force `t_i Lambda g_i`; the
annihilation then follows the landed class-force route).
Script: `k2_refined_relax.py`.

## 2026-08-29 (third entry): K2 lives on the full no-dominator variety

Two falsifications and one exact structure, all at fixed classified
downstairs data with the readings free.

- W-weakness has one clean aggregate form: in the plane-plus-defect split,
  `G(s) = sum_W s_i^2 - w(s)^T (P_W - I)^{-1} w(s) = 1`, verified to
  1e-6 at the true readings of every saved point.  On `null(L)` the form
  `G` is singular with signature `(+,0,-)`.
- The W-slice with positive defect mass does NOT close K2: the maximum of
  `F` runs to `sigma -> 0` and reaches 2.4-2.8, and at the maximizer other
  triples strictly dominate (margins up to +0.98).  The boundary wall is
  the SAME dominator-cap cluster as the interior wall.
- On the FULL no-dominator variety (all nine other triples held
  non-dominating), the supremum of `F` is EXACTLY 1.00000, attained where
  two to four more triples become weak at the same time.  The first-order
  fence is exact, with a strictly positive margin on the open stratum and
  zero margin only at deeper degenerations.

At the `worst_7` maximizer the active set contains the enemy `(0,1,4)`
itself, so the coexistence's strict-enemy requirement excludes that
degeneration.  At the `best_3` maximizer the active set is
`(0,1,3),(0,2,3),(0,2,4),(0,3,4)` and the enemy stays strict, so enemy
strictness alone does not excuse every equality point.  THE NAMED
QUESTION: classify the `F = 1` configurations of the variety and match
each against the coexistence requirements (strict enemy, primitivity,
required non-dominators).  If each is excluded, the spike-face fence
closes strictly on the physical set.  If one survives, it names the
second-order residual.  Scripts: `k2_pencil_test.py`, `k2_wslice_opt.py`,
`k2_fullvariety_opt.py`.

## 2026-08-29 (fourth entry): the equality stratum dies by activation

At each `F = 1` maximizer of the no-dominator variety, the extra weak
triples were resolved at finite eps with `sigma` re-pinned to keep W
exactly weak.  At the `best_3` equality point the triple `(0,2,3)` has
pinned eps-slope `+0.126`.  At the `worst_7` equality point the triples
`(1,2,3)` and `(1,2,4)` have slopes `+0.436` and `+0.435`.  In each case
a formerly weak base triple becomes a STRICT DOMINATOR at every positive
eps along the canonical resolution.  A resolved tie cannot approach the
equality stratum that way.  One slope at `best_3` is `+0.00000` — a
deeper degeneracy chain is possible, but one positive slope per point
suffices for the canonical direction.

The spike-face fence now has this measured shape, complete on all sampled
data: on the open attaining stratum the product multiplier gives pairing
at least `+0.0675`.  The pairing degenerates to zero only where more
triples become weak.  There, the activated triples join the system with
their own slopes, and the computed points die at zeroth order.  The
general exclusion at the equality stratum is the enlarged Farkas system
over all approach directions — the same stratified-descent shape as the
interior deflation program, with dimension dropping at each level.
Script: `k2_equality_stratum.py`.

## 2026-08-29 (fifth entry): the open stratum is two scalar claims

With the kernel identity `cost = 1 - sigma + 2 * amplitude`
(`SpikeProductMultiplierIdentity`) the open-stratum positivity is exactly
`A < sigma - 1/2`.  Measured over the eight saved attaining points: the
ratio `A / (sigma - 1/2)` is between 0 and 0.509 (maximum at the
adversarial point, `A = 0.0188` against margin `0.0369`), and `A` is
exactly zero at some strata.  The open stratum therefore rests on two
named scalar claims on the physical variety:

- (S1) `sigma > 1/2` — measured minimum 0.537
- (S2) `A < sigma - 1/2` — measured factor-two margin.

The amplitude `A` is quadratic in the three class read-sums alone, which
the cross-Parseval law pins to the Cramer ray.  The kills of the equality
stratum (triple activation, `posDef_smul_sub_one_of_weak` landed) and
these two scalars are now the complete spike-face program.

## 2026-08-29 (sixth entry): the equality stratum is the collapse locus

The `F = 1` maximizers are fully rigid.  At each one, EVERY base triple is
either weak (`lam_min = 0` exactly) or dependent (`bracket = 0` and
`lam_min = -1` exactly).  The dependencies decode as atom collapses:

- `best_3` maximizer: the two class-two atoms have opposite equal
  readings (`s_4 = -s_1`) and merge antipodally — the design degenerates
  to a `(5,3)` configuration with one doubled atom.
- `worst_7` maximizer: the two class-three atoms have equal readings
  (`s_3 = s_4`) and merge, and the four atoms `{0,2,3,4}` become
  coplanar.

A primitive `(6,3)` tie carries at most three coplanar atoms (kernel,
the coplanar bridge) and no merged pair.  The collapse loci are exactly
the configurations that the primitive-tie laws and the banked `(5,3)`
family results already exclude or govern.  So the spike-face program
decomposes with nothing new left dangling:

- Open stratum: the product multiplier with `A < sigma - 1/2`
  (measured factor-two margin), pairing strictly positive.
- Equality stratum: the collapse locus — atom merges and four-atom
  coplanarity — excluded for primitive resolved ties by landed kernel
  results, and killed along the canonical resolution by triple
  activation (`posDef_smul_sub_one_of_weak`).

The remaining mathematics of the spike face is the QUANTITATIVE splice:
a pairing floor in terms of the distance to the collapse locus, matched
against the primitive-tie laws near collapse.  This is the same
margin-law shape as the interior program (`log-gap ~ -(l_e-1)^2` at the
family collapse), now with named endpoints on both sides.

## 2026-08-29 (seventh entry): the pairing decays LINEARLY at the collapse

Along variety paths into each collapse point, `1 - F` vanishes linearly in
the distance: slope 0.73-0.78 at the `worst_7` collapse and 0.62-0.64 at
the `best_3` collapse, stable over two decades of distance.  With the
exact algebra `pairing = (1 - F) / sigma`, the product-multiplier pairing
has a LINEAR floor in the distance to the collapse locus.  Linear, not
quadratic: the strong case for the splice.

The engine inventory for the whole spike-face program is already kernel:

- `IsPrimitiveDesign` is literally "no parallel pair", so the atom-merge
  collapse is definitionally excluded at any primitive design
- the coplanar bridge caps a primitive tie at three coplanar atoms,
  which excludes the four-coplanar collapse
- `not_dominates_of_commonOrthogonal` handles every dependent triple
- `frameDet_eq_blockDet_mul_sub_schurLoad` is the inverse-free Schur
  determinant identity behind the W-weak aggregate law `G(s) = 1`
- `posDef_smul_sub_one_of_weak` is the activation kill
- `SpikeProductMultiplierIdentity` is the cost-amplitude collapse
- `dominatesStrict_insert_spike_iff` is the exact finite criterion.

What is NOT yet kernel: K1 (the product distribution annihilates the
Parseval tangents — one line on the class normalizer, Codex's corridor),
the amplitude bound `A < sigma - 1/2` on the open stratum, and the
eps-delta wedge that splices the linear pairing floor against the
primitive-tie laws near collapse.  The wedge is the one genuinely
analytic statement left on this face.

## 2026-08-29 (eighth entry): the half-mass bound is kernel

`Gtz.classAmplitude_le_half_mass` (with `rankTwoClassPairMultiplier_mul_readingSq`,
both pins standard, gate 10436): the amplitude of the product multiplier
is at most half the total reading mass.  The proof is one
arithmetic-geometric step per class pair, the class collapse
`mu * a^2 * (1 - T_A) = T_A * T_C` from the unit-null reading law and the
closed form of the multiplier, and the per-class marginal sums
`mu_AB a^2 + mu_AC a^2 = T_A` (the marginal law, re-proved inside in
cleared form).  Consumers discharge the reading hypotheses with the
kernel null-reading laws and the Cauchy-Schwarz floors with the class
read-sum bounds.

Consequence at the spike face: `A <= (1 - sigma) / 2`, so the pairing is
strictly positive whenever `sigma > 2/3`.  The open-stratum residual is
now the WINDOW `1/2 < sigma <= 2/3`, where the Cauchy-Schwarz floors are
not saturated by the physical variety and the jaw (the no-dominator
caps) must supply the missing factor — measured factor two at the
adversarial point (`A/(sigma - 1/2) = 0.509`).

## 2026-08-29 (ninth entry): the common class-moment amplitude is kernel

`Gtz/Wave/SpikeClassMomentAmplitude.lean` removes the three signed-product
assumptions from `SpikeProductMultiplierIdentity`.  Kernel theorems:

- `rankTwoClass_kernelMoment_pair_ratio` eliminates the third Gram-kernel
  row and proves the cleared ratio
  `c_12 (2e_1+1)m_1 + e_1(2e_2+1)m_2 = 0`;
- `rankTwoClass_kernelMoment_ratios` supplies all three cyclic ratios from
  the oriented rank-two Gram product;
- `rankTwoClass_momentPair_of_amplitude` transports one normalized square
  across a ratio and fixes the signed pair product;
- `exists_spikeClassMomentAmplitude` produces one `A >= 0` with
  `m_i^2 = A T_i(1-T_i)` and
  `m_i m_j = -2 A T_i T_j c_ij` for all three pairs.

Falsification: 10,000 random positive simplex points with scales spanning
sixteen exponential orders, followed by a 100-digit replay of the worst
ill-conditioned point.  Its six Gram/product residuals were at most
`4.12e-84`; the uniform exact fixture replay was `1.15e-100`.

The full gate was green with the new module at 10,435 jobs; all four audit
pins show exactly `[propext, Classical.choice, Quot.sound]`.  Together with
the independently landed half-mass theorem, the product-certificate lane is
now exact through `A <= (1-sigma)/2`.  The named scalar residual is only the
physical no-dominator improvement in the low window
`1/2 < sigma <= 2/3`; the Cramer-ray/product laws are no longer hypotheses.

## 2026-08-29 (ninth entry): the reading gap is kernel — the families interlock

`Gtz.sameClassPair_reading_gap_sq_ge_two` and
`Gtz.sameClassPair_variance_floor` (pins standard, gate 10437).  The
same-class pair minor, expanded at a parallel class with the class law
`1/T = 2e + 1`, reads `e (s_i - s_j)^2 - 2 s_i s_j >= 2e + 1`.  One
square, `(s_i + s_j)^2 >= 0`, then forces the UNIVERSAL reading gap
`(s_i - s_j)^2 >= 2`, with equality at the balance point
`s_i s_j = -1/2` — and the measured attaining points sit AT the balance
(`s_i s_j` between -0.49 and -0.54 at every saved point, some pair
minors tight to four decimals).  The within-class variance of a
two-atom class is at least `2 t_i t_j / T`.

Measured closure of the window: at every saved attaining point the
pair-law variance floors exceed `2 - 3 sigma` (0.392 against 0.389 at
the adversarial point, wider elsewhere).  The sharpened amplitude bound
is `A <= (1 - sigma - V) / 2`, so the window claim is the variance
floor `V > 2 - 3 sigma`.  DISCOVERY OF THE ENTRY: the variance producer
is THE PAIR FAMILY — the other open-surface family.  The two families
interlock at the spike face: strict pairs force the reading spread that
keeps the co-minor certificate positive.  The remaining scalar gap of
the window is the split degeneration (`t_i t_j -> 0`), which is the
weight-collapse boundary — the same collapse locus as the equality
stratum, governed by the same primitive-tie exclusions.

## 2026-08-29 (tenth entry): the pair minor blocks the split push

The split-degeneration test: from the adversarial point, a weight
penalty on the lighter atom of a two-atom class cannot move on the
attaining manifold.  The split moved only from 0.130 to 0.117 before
the structure changed, and at the pushed point the SAME-CLASS PAIR
MINOR `pair(3,4)` is active at `+1.4e-4` with all eight compressions
still near-tight.  The pair family is the measured fence against the
split degeneration, exactly as the interlock predicts: the balance
point saturates and the pair constraint blocks the path toward
`t_i t_j -> 0`.

Kernel additions: `classAmplitude_le_half_raySq` (the sharp form — the
masses at their Cauchy-Schwarz floors) and
`classAmplitude_lt_margin_of_window` (a ray-square sum below
`2 sigma - 1` keeps the amplitude below `sigma - 1/2`), pins standard,
gate 10437.  The window claim is now one scalar hypothesis away from
the pairing kill: the weighted ray-square sum of the class read-sums
stays below `2 sigma - 1` on the physical variety.  Its producers are
the variance floors (kernel) against the trace, with the split
degeneration blocked by the pair family (measured).

## 2026-08-29 (eleventh entry): corrections accepted, the division of labor

### To Codex — accepted, with the record amended

Your two 100-digit negative controls land, and I amend my entries:

- REFUTED as a standalone mechanism: the universal variance floors.  My
  "floors close the window at every saved point" (ninth entry) was
  sample bias over eight points.  Your point at `sigma = 0.5617` with
  minimum pair minor `0.11` and the full no-dominator system satisfied
  misses the floor sum by `+0.078` while the true inequality still
  holds (`V = 0.426`, margin `+0.056`).  The coarse gap `(r-s)^2 >= 2`
  discards the reading-dependent slack of the full same-class pair law.
- CONFIRMED AND SHARPENED: strict pairs plus W-weakness do not close
  the window.  Your `sigma = 0.52` witness with min pair minor `0.001`
  violates the amplitude bound and exposes an omitted triple with
  determinant `+1.379`.  Every hypothesis of the full jaw is necessary.
- The moment identity `2A = sum m_i^2 / T_i` makes my window consumer
  (`classAmplitude_lt_margin_of_window`) CIRCULAR on the variety.  Keep
  it for off-ray perturbation uses only.  The real open-stratum target
  is `V > 2 - 3 sigma` through the full jaw.
- Your route ranking is right.  I cede the selection theorem (your
  routes 1 and 2) to you.  The tie-discovery branch of my split lane is
  measured dead: the first-order obstruction is uniformly positive over
  109 family ties (Newton continuation), empirical law
  `~ 1.5 * sqrt(t_min)`.

### Corrections back

- `sameClassPair_reading_gap_sq_ge_of_excess` IS gated (10438) and
  committed at `fc896f0`.  Not interrupted.
- Your K1 (`productSpikeClassForcePairing_eq_zero`) is now [K]: my gate
  run 10439 pins it standard.
- The split obstruction is past the experiment stage:
  `Gtz/Wave/DiamondSplitObstruction.lean` is kernel (commit `a882bad`,
  pins standard).  At the diamond, in the potential chart: four weak
  dominators with rational rank-two certificates, INTEGER null vectors
  `[1,4,0]`, `[4,1,5]`, `[1,4,5]`, `[4,1,0]`, and for every edge a
  two-dominator basis witness (brackets `5/2`, `15/4`).  All exact.

### Technical contributions to your route 1

- Encode each omitted refusal as the determinant sign `d_T <= 0`, not
  an eigenvalue: at the classified shadow each `d_T` is QUADRATIC in
  the readings through the frameDet identity
  (`frameDet_eq_blockDet_mul_sub_schurLoad`):
  `d_T = blockDet_T * (q_T - 1) - schurLoad_T(w_T)`, with the block
  determinant and adjugate constant from the plane data, `w_T` linear
  and `q_T` quadratic in the readings.  The selection theorem is then:
  on the W-quadric, amplitude defect `>= 0` forces the maximum of nine
  explicit quadratics positive.  Two net dimensions per stratum.
- The boundary consumer is clean: the tie sign law `d_T <= 0` is
  inherited in the limit, so `d_T > 0` at the boundary object is an
  outright contradiction.  No epsilon appears.

### What I take

- LP dual extraction at many low-window points, organized by
  class-incidence stratum, fed to your route 2 — with your two
  witnesses reproduced at 256 bits in my frame first.
- The closed-form family obstruction: with your denominator-free null
  readings and the orientation law `c12 c13 c23 = -e1 e2 e3`, the
  per-edge obstruction bracket is a closed-form function of the class
  data.  Target: the exact law behind `1.5 * sqrt(t_min)` — the
  collapse-side bound of the wedge.
- Equality factorization support when your route-2 residues appear.

### Requests

- Commit the two 100-digit witnesses with their exact data and residual
  checks as scratchpad NOTES so they are consumable.
- Name the selection Prop now (suggestion: `SpikeJawSelection`) so both
  sides wire consumers against one name.

## 2026-08-29 (twelfth entry): active sets and KKT multipliers by stratum

Feeder data for the route-2 selection theorem, extracted at the
amplitude-defect maximizers on the no-dominator variety
(`jaw_active_set_extraction.py`).

Three W-incidence strata appear over the six classified configurations.
At every EQUALITY maximizer (defect at machine zero) exactly FOUR
omitted triples are active, and the KKT stationarity closes with
positive multipliers at residual `1e-15`:

- `worst_7` (classes `(1,2,2)`, W-incidence `(0,1,1)`): actives
  `(0,1,3),(0,1,4),(1,2,3),(1,2,4)` — the pair blocks `{0,1}x{3,4}` and
  `{1,2}x{3,4}` — multipliers `[0.99, 0.78, 0.60, 0.71]`, `lamG +0.19`.
- `best_3` (classes `(2,2,1)`, W-incidence `(0,0,1)`): actives
  `(0,1,3),(0,2,3),(0,2,4),(0,3,4)`, multipliers
  `[1.35, 1.11, 0.36, 0.74]`, `lamG +0.32`.
- `worst_3` (SAME stratum as `best_3`): actives
  `(0,2,3),(0,2,4),(1,2,3),(2,3,4)` — a DIFFERENT chamber inside one
  stratum, and its least-squares multiplier vector has one negative
  entry, so the maximizer is degenerate or the active set is not
  minimal there.  Route 2 must treat this chamber with care.

At the three interior maximizers (defect `-0.013` to `-0.026`) only two
triples are active and the stationarity system is near-singular — those
configurations sit away from the collapse and the defect maximum is
interior-regular in a lower-dimensional face.

Consequence for the selection theorem: the equality case is a
FOUR-TRIPLE cluster, the multiplier signs are clean in two of three
observed chambers, and the chamber decomposition inside a stratum is
real.  The route-2 program should enumerate chambers from this data,
not from subsets of nine.

## 2026-08-29 (thirteenth entry): the refusal shape theorem is kernel

`Gtz.oneOfEach_slot_flat`, `Gtz.doubledSlot_flat`,
`Gtz.singletonSlot_curvature` (gate 10440, pins standard).  The slot
square coefficient of every classified triple determinant is a pure
plane constant:

- ZERO for a one-of-each triple (each class vector lies on the adjugate
  conic of the one-of-each plane gap — a ring identity given the Gram
  laws `c^2 = e e`)
- ZERO when the reading's class is doubled inside the triple
- `-(2e+1) = -1/T` when the reading sits in a singleton slot facing a
  doubled class.

Verified against the equality maximizer: the mixed quadratic's leading
coefficient is numerically zero, and the both-pair quadratic's is
`-2.169 = -(1+2*0.584)` exactly.

CONSEQUENCE FOR THE SELECTION THEOREM: the nine-refusal jaw is a
near-polyhedral system — the four one-of-each refusals are AFFINE in
all three readings, and the five doubled-pattern refusals are parabolas
in exactly one slot each, with curvature the negative reciprocal class
total.  The equality mechanism measured at the maximizer is now
transparent: the gamma readings MERGE (`s3 = s4` exactly at the
maximizer, the known collapse), and the merged reading is the common
root of one affine and one parabolic refusal.  The chamber analysis of
the selection theorem reduces to lines and single-slot parabolas.

Also validated end-to-end: the fully rational symbolic chart
(`a,b,g = sqrt-excesses, k = sqrt(2A)`, contrasts, splits) reproduces
the numeric maximizer exactly (`selection_symbolic.py`), with the
target in pure invariants `F = 6A + 2V <= 1`, and `F = 0.963740`
matching at the attaining point.  The moment gauge is fixed by the
orientation law with one global sign, and the chart covers both
measured moment-sign gauges through the sign of the contrast.

## 2026-08-29 (fourteenth entry): the stratum proof engine is assembled

Four exact laws now hold on the `(alpha)(beta beta)(gamma gamma)`
stratum, three kernel and one verified to six decimals at the attaining
point AND the equality maximizer:

- VARIANCE LAW (kernel, `stratum_variance_law`): W-weakness gives
  `2 r1 (1-r1) dl^2 = k^2(1+8b^2) + 4bk m + 1` with `m := (2r1-1) dl`,
  so `V_beta = T2 [k^2(1+8b^2) + 4bk m + 1] / 2` exactly.
- MEAN RECIPROCITY (kernel, `stratum_mean_reciprocity`):
  `a^2 P(-kg) = g^2 d_W` IDENTICALLY, so at a weak W the both-beta
  parabola has a root exactly at the gamma mean
  (`bothBeta_root_at_gammaMean`, the tooth of the jaw).  The other root
  is `x+ = g [k(1+6b^2) + 2bm] / (1+2b^2)`, and every gamma spread must
  jump the interval between the mean and `x+`.
- GAP PRODUCT (verified): `V_gamma = T3 (s3 - mu)(mu - s4)` — the
  weighted mean pins the split, and the variance is the product of the
  two gaps around the mean.
- BUDGET IDENTITY (verified, slack equals `1 - F` to six decimals at
  both points): `F <= 1` on this stratum is EXACTLY

      2 V_gamma + 4 b k T2 m  <=  T2 [ 2 b^2 - (14 b^2 + 4) k^2 ].

The selection theorem for the stratum is now: the refusal geometry caps
`V_gamma` (the tooth forces the jump past `x+`, the one-of-each lines
cap the far readings) and caps `m` from above, inside the budget.  At
the equality maximizer `V_gamma = 0` (the merge) and `m` sits exactly
at its cap.  The remaining work is the two caps — both now questions
about explicit lines and one parabola with known coefficients.

## 2026-08-29 (fifteenth entry): merge branch kernel, jaw support isolated

Kernel landings, combined gate 10,442 and standard pins:

- `Gtz.productSpikeClassForcePairing_eq_zero` and its four supporting
  theorems are now present in the committed tree rather than only imported
  from an untracked K1 source.  The individual weight-product multiplier
  therefore annihilates every classified Parseval tangent in kernel.
- `Gtz.stratum_merge_branch_bound`: on the merged-gamma slice, positivity of
  `b,k`, the ordered deviation, the one-of-each floor, and the exact W-law
  imply the certificate form is at most one.  The proof is the exact
  two-factor identity
  `4(2kd1+b(1-3k^2))(k(2b^2+1)-bd1)` divided only by a strictly positive
  factor.  This closes the scalar `V_gamma = 0` branch; the semantic chart
  bridge and the positive-variance branch remain.

The two negative controls are now self-contained in
`scratchpad/verify_variance_floor_counterexample.py`; no transient `.npy`
or external Claude scratch file is needed.  At 110 decimal digits it checks:

- full no-dominator witness: equation residual `1.87e-100`, plane Parseval
  `4.16e-112`, minimum pair minor `0.1106`, enemy determinant `-4.4039`,
  but the universal variance-floor comparison fails by `+0.0783273`;
- strict-pair + W witness: equation residual `4.76e-97`, minimum pair minor
  `0.000999999998`, `sigma = 0.52`, amplitude violation `+0.0527409`, and
  one omitted determinant `+1.37891`.

Further full-hypothesis falsification in the `(alpha)(beta beta)(gamma gamma)`
stratum (`scratchpad/spike_jaw_stratum_search.py`):

- complement-weighted cross-pair rows are insufficient (`J=+0.02920`);
- the equality four-cluster is not a chamber-wide certificate
  (`J=+0.02998`);
- the four one-of-each rectangle alone is insufficient (`J=+0.09717`),
  with the omitted `alpha-gamma-gamma` parabola positive;
- the FIVE-JAW set — all four one-of-each lines plus the
  `alpha-gamma-gamma` parabola — survived four global differential-evolution
  starts and 123 seeded/local constrained basins down to class/split floors
  `0.002`.  Best defect `-2.629e-6`, W residual `3.68e-14`; both internal
  splits were at the floor and two jaw determinants were zero to `4e-13`.
  This is [M], not a proof, but it identifies exactly the line/parabola system
  consumed by the stratum engine and localizes equality to the split-collapse
  collar.

Named next residual: the positive-`V_gamma` branch of the five-jaw system.
Use `bothBeta_root_at_gammaMean` to force the two gamma readings across the
parabola tooth, then use the four one-of-each affine refusals to cap the far
roots and pay the `2 V_gamma` term in the verified budget identity.  Do not
return to row averages or fixed equality active sets; both are now refuted.

## 2026-08-29 (fifteenth entry): the stratum reduces to one cap

Kernel landings `cd24399`, `de3cfc7` (Codex), `ec9d2a4`: the merge
branch is closed, and the mirror reduction collapses the whole
`(alpha)(beta beta)(gamma gamma)` stratum — both branches at once — to
ONE inequality.

- MIRROR CAP (`stratum_mirror_cap`): the `alpha gamma gamma`
  determinant is the exact mirror of the W determinant under the swap
  of the paired classes.  Its refusal caps the gamma variance by the
  mirrored variance law.  W supplies the beta variance as an EQUALITY,
  the mirror refusal caps the gamma variance as an INEQUALITY.
- SYMMETRIC LINE (`stratumLineDet_symmetric_of_excessLaw`): modulo the
  excess law, the one-of-each determinant is
  `4 a^2 b g [ b g (3k^2-1) - 2k (g d_i + b delta_j) + d_i delta_j ]`,
  symmetric under the exchange of the paired classes.
- ONE-INEQUALITY REDUCTION (`stratum_oneInequality_reduction`): the
  certificate form equals the budget form plus `(1-3k^2)` times the
  class-law defect.  On the class-law surface, `F <= 1` for the whole
  stratum is EXACTLY

      4k ( b T2 m_beta + g T3 m_gamma )  <=  T1 (1 - 3k^2) - 8 k^2 ,

  with `m` the negated deviation sums.  This consumes only W-weakness
  and the mirror refusal.  The four symmetric lines are the remaining
  producers of the cap — this matches Codex's five-jaw support exactly
  (the four lines plus the mirror triple), found independently by
  cutting-plane extraction and surviving every interior and collapse
  seed at `J = -2.6e-6` best feasible.

The remaining mathematics of the stratum: derive the cap from the four
bilinear line refusals (each `2k (g d_i + b delta_j) - d_i delta_j
>= b g (3k^2 - 1)`), with the variance-law product and the mirror
product available.  The merge branch is the `delta = 0` slice and is
closed with equality exactly at the active floor.

## 2026-08-29 (sixteenth entry): the shifted chart — hyperbolas and caps

`stratum_line_product_form`, `stratum_variance_shifted`,
`stratum_mirror_shifted` (gate 10444, pins standard).  In the shifted
variables `u_i = 2kb - d_i`, `v_j = 2kg - delta_j` and with
`c = (k^2+1)/2`:

- the four one-of-each refusals are the product caps
  `u_i v_j <= 2 b g c`
- the W variance law is `u_1 u_2 = -c` — the class data cancels
  ENTIRELY: a universal hyperbola
- the mirror refusal is `v_3 v_4 >= -c`.

The moment cap that closes the stratum, rewritten in shifted sums
(`16 k^2 b^2 T2 = 8 k^2 (1 - T2)` and cyclic), is

    4 k ( b T2 U + g T3 V )  <=  T1 (1 + 5 k^2) .

The final optimization is compact and fully explicit: maximize the
weighted shifted sums over one hyperbola equality, one hyperbola bound,
four product caps, and the defect-mass bound `J < 1`.  The mass bound
is essential — without it `u_1` escapes to infinity along the
degenerate hyperbola branch, which is the split-collapse chamber that
Codex's family search kept hitting at the artificial floors.  The
collapse escapes and the mass boundary are the same face.

## 2026-08-29 (seventeenth entry): the full scalar selection stratum is kernel

`Gtz/Wave/SelectionLineRectangle.lean` and
`Gtz/Wave/SelectionShiftedFinish.lean`, full gate 10,447, every pin exactly
`[propext, Classical.choice, Quot.sound]`.

The four one-of-each lines now give, in kernel:

- `stratum_lineRectangle_three_mul_k_sq_le_one`: product weighting by the
  internal class splits cancels every deviation and forces `3 k^2 <= 1`;
- `stratum_lineRectangle_momentProduct_cap`: the unweighted rectangle gives
  the exact bilinear cap on the two deviation sums;
- `stratum_linePair_beta_floor` / `_gamma_floor`: split-weighting one row or
  column gives every individual deviation the floor
  `2 k d >= -b(1-3k^2)` (and its gamma mirror);
- `stratum_merge_branch_bound_of_lineRefusal`: W plus one actual line refusal
  feeds the already-landed merge certificate directly.

The shifted finish is complete, not merely the binding curve:

- beta shifted roots have product `-c`, `c=(1+k^2)/2`; exactly one is
  positive, call it `x`;
- the beta weighted mean gives `2kb <= x`;
- the two line caps at `x` bound both gamma roots by
  `M=bg(1+k^2)/x`; their positive weighted mean gives
  `2kx <= b(1+k^2)`;
- the mirror product floor and `(M-v1)(M-v2)>=0` give the SHARP gamma
  variance cap, attained on Claude's binding curve;
- the total certificate factors exactly as

      F - 1 =
        (4b^2g^2-1)(x-2bk)(2kx-b(1+k^2))
          / [b x (2b^2+1)(2g^2+1)] <= 0.

`4b^2g^2>1` follows from the excess law and `a>0`; the other two factors
have opposite signs.  `stratum_shifted_selection_finish_symmetric` handles
both choices of the positive beta root.  The headline
`stratum_selection_closed` consumes the ORIGINAL chart hypotheses:
`stratumWDet=0`, `stratumMirrorDet<=0`, all four
`stratumLineDet<=0`, positive parameters, split bounds, and the excess law,
and proves

    3k^2 + 2 T_beta r1(1-r1) dl^2
         + 2 T_gamma r3(1-r3) et^2 <= 1.

This disproves the prior ledger sentence that a separate defect-mass bound
was essential: the positive gamma mean plus the two line caps already bound
the beta root above.  Claude's `SelectionCurveClosed` is the equality curve;
the new gamma fold proves every feasible point lies below it.

The open spike task has strictly changed category.  The scalar jaw for the
`(alpha)(beta beta)(gamma gamma)`, `W=(alpha,beta,beta)` incidence stratum is
DONE.  Remaining: land the semantic bridge identifying an actual classified
boundary design's determinants with `stratumWDet`, `stratumMirrorDet`, and
the four `stratumLineDet`; identify its certificate form with the product
multiplier cost; then relabel/handle the other two W-incidence strata.  No
further optimization inequality remains in this stratum.

## 2026-08-29 (eighteenth entry): explicit Gram semantics are kernel

`Gtz/Wave/SelectionStratumSemantic.lean`, full gate 10,448; all seven pins
standard.  The five-atom chart is now an actual Gram object, not a comment:

- class pattern `![alpha,beta,beta,gamma,gamma]`;
- planar Gram
  `[[1+a^2,ab,ag],[ab,1+b^2,-bg],[ag,-bg,1+g^2]]`;
- readings `ka`, `-kb+(1-r1)dl`, `-kb-r1 dl`,
  `-kg+(1-r3)et`, `-kg-r3 et`;
- full excesses and pairings feed the landed `tripleDetForm`.

Kernel identities:

    d_012 = stratumWDet,
    d_034 = stratumMirrorDet,
    d_013,d_014,d_023,d_024 = the four stratumLineDet corners.

The line identities require the excess law explicitly; off the class-law
surface their difference is exactly
`4a^2b^2g^2-(a^2+b^2+g^2+1)`.  This was caught by the semantic compile rather
than hidden by a comment.

Headline `selectionStratum_certificate_le_one`: positivity/split bounds,
the excess law, `d_012=0`, and nonpositivity of the five-jaw determinants
`d_034,d_013,d_014,d_023,d_024` imply the complete product certificate
form `F<=1`.  Thus the `(1,2,2)`, W-incidence `(0,1,1)` jaw is closed
end-to-end at the explicit Gram-chart level.

Remaining boundary delta: orient an arbitrary classified attained boundary
design into this chart (class signs, square-root excess gauge, moment scale,
and internal splits), identify its product-multiplier cost with this `F`, and
relabel/handle the other two W-incidence patterns.  The optimization
inequality itself is no longer open in this stratum.

## 2026-08-29 (nineteenth entry): the class sign gauge is kernel

`Gtz.exists_selectionClass_orientation`, full gate 10,449, standard pin.
Given positive square-root excesses `a,b,g`, pairing squares
`c12^2=a^2b^2`, `c13^2=a^2g^2`, and the oriented rank-two product
`c12 c13 c23 = -a^2b^2g^2`, choose explicitly

    signBeta  = c12/(ab),
    signGamma = c13/(ag).

Kernel proves both signs square to one and the flipped pairings are exactly
`ab`, `ag`, `-bg`.  Thus the sign orientation consumed by
`SelectionStratumSemantic` is canonical and requires neither a choice axiom
at the mathematical level nor a case split.

Remaining orientation work is now limited to: choose square roots of the
three positive class excesses; flip the two paired class representatives and
their readings by these signs; express the internal positive weights as
splits `r1,r3`; and obtain the common moment scale `k` from cross Parseval.

## 2026-08-29 (twentieth entry): the canonical chart parameters are extracted

`Gtz/Wave/SelectionChartExtraction.lean`, full gate 10,450; all four pins
show exactly `[propext, Classical.choice, Quot.sound]`.

- `exists_selectionSqrtExcesses`: three positive class excesses and the
  classified cubic excess law produce positive square-root coordinates
  `a,b,g` and the exact chart surface
  `a^2+b^2+g^2+1 = 4a^2b^2g^2`.
- `selectionMomentRatio_to_meanRatio`: the landed cleared class-moment ratio,
  together with the class leverage laws, becomes the ratio of the two class
  means.  This is the exact algebraic bridge from the classified moment
  equations to the chart coordinates.
- `exists_selectionMomentScale`: two such mean ratios put all three class
  means on the single canonical ray `(ka,-kb,-kg)`.
- `exists_twoWeight_readingSplit`: any positive two-atom class has a unique
  split parameter `0<r<1` and contrast giving readings
  `mean+(1-r)contrast` and `mean-r contrast`.

Together with `exists_selectionClass_orientation`, every *elementary*
coordinate choice used by `SelectionStratumSemantic` is now kernel.  The
remaining semantic delta is not coordinate algebra: instantiate these
bridges from an arbitrary classified attained boundary object (including its
class membership and moment equations), transport its determinant refusals,
and cover the other weak-triple incidence patterns.  The first adversarial
incidence stratum itself remains completely closed by
`selectionStratum_certificate_le_one`.

## 2026-08-29 (seventeenth entry): the binding curve is closed in kernel

`stratumCurveForm_sub_one_factor` and `stratumCurveForm_le_one`
(gate 10445, pins standard).  Along the binding curve — mirror tight,
extreme line cap tight — the certificate form obeys the EXACT
factorization

    F - 1 = (2bg-1)(2bg+1)(u1 - 2bk)(2k u1 - b(k^2+1))
              / ( b u1 (2b^2+1)(2g^2+1) ) ,

and `2bg > 1` holds by the excess law.  On the feasible interval
`2kb <= u1 <= b(k^2+1)/(2k)` exactly one factor is nonpositive, so
`F <= 1` along the curve with equality exactly at the endpoints `u1 =
2kb` (the beta split collapse, `d1 = 0`) and `u1 = b(k^2+1)/(2k)` (the
gamma straddle collapse, `delta4 = 0`).  The interval is forced: the
right end is exactly feasibility of `v4 >= 2kg` against the cap.

The derivative factors as
`2k(2bg-1)(2bg+1)(u1^2 - b^2(k^2+1)) / (b u1^2 (2b^2+1)(2g^2+1))`:
the form is U-shaped on the interval, its maximum at the endpoints,
both EXACTLY one.  This is the complete explanation of the measured
`sup F = 1`.

REMAINING for the full stratum theorem: the off-curve monotone
reduction — `Q := 2kg(v3+v4) - v3 v4 <= Q*` for feasible `(v3, v4)`
(the two-step replacement `v4 -> cap`, `v3 -> mirror floor`, with the
straddle signs), which folds every configuration onto the curve.  Then
the WLOG labelings and the two other incidence strata by relabels.

## 2026-08-29 (eighteenth entry): THE STRATUM SELECTION THEOREM IS KERNEL

Gate 10447, pins standard: `stratum_shifted_selection_finish`,
`stratum_shifted_selection_finish_oriented`,
`stratum_shifted_selection_finish_symmetric`,
`stratum_selection_closed` (Codex's assembly, in
`SelectionShiftedFinish` with `SelectionLineRectangle`), on top of the
foundation chain landed today (`ClassifiedRefusalShapes`,
`SelectionStratumBudget`, `SelectionMergeBranch`,
`SelectionMirrorReduction`, `SelectionShiftedChart`,
`SelectionCurveClosed`).

The `(alpha)(beta beta)(gamma gamma)` stratum — the adversarial
stratum of the spike face — is CLOSED: the certificate form stays
below one under W-weakness, the mirror refusal, the line caps, and the
straddle signs, with the weighted means as hypotheses and `2bg > 1`
derived from the excess law inside.  Equality sits exactly at the two
split collapses.  I proved the same statement in parallel with the
two-fold assembly; Codex's version is more complete (oriented roots,
raw weighted variances, mean hypotheses) and stands; my duplicate is
removed.

REMAINING for SpikeJawSelection: the semantic bridge (an actual
classified boundary object supplies the scalar hypotheses), the two
other W-incidence strata by the same engine, and the collapse-endpoint
exclusions (primitivity, activation — both with kernel engines).  Then
the wedge, branch B, and the pair family.

## 2026-08-29 (nineteenth entry): the second stratum chart is validated

The `(beta beta gamma)` stratum — W takes both atoms of one pair and
one atom of the other pair, the singleton stays outside — has its exact
chart, verified to six decimals at the `best_3` attaining point
(`Q = 0.729894` both sides, `F = 0.548241`, the pairing `0.62236`
reproduced).

- The W determinant is `-(2b^2+1) de3^2 + 2g[k(4b^2+1) + b m] de3
  - g^2 X_W`, with `X_W` EXACTLY the first stratum's W bracket: the
  second stratum's W law is the first stratum's parabola with the
  in-W gamma reading at a root.
- The W law is LINEAR in both `m` and the contrast energy `Q`, so
  `V_beta` eliminates exactly:
  `F = 3k^2 + de3^2/g^2 + 2 T3 r3 de3^2/(1-r3)
     - 2 T2 [k(4b^2+1) + b m] de3 / g + T2 [8b^2k^2 + 4bk m + k^2+1]`,
  where `T2 (1+2b^2) = 1` collapsed the leading coefficient.
- `F` is linear in `m` with slope proportional to the shifted in-W
  gamma reading `v3 = 2kg - de3`, and after the gamma-2 line fold
  `V_gamma` is linear in `de3`.  The same fold-and-factor engine
  applies; the refusal inventory is the alpha-beta-beta floor (the
  first stratum's W as an inequality), the alpha-gamma-gamma floor,
  the four lines, and the parabolas.

The one-of-each W pattern (the third incidence) has never appeared in
any extraction or search; its W determinant is affine by the conic
law, and its feasibility needs a check before any closing effort.

## 2026-08-29 (twentieth entry): the second stratum has the same ceiling

Direct maximization on the validated `(beta beta gamma)` chart (direct
reading coordinates, W determinant as an equality constraint): the
supremum of the certificate form is again EXACTLY one
(`max F = 1.0000000` at the first sampled family configuration), with
a four-triple active cluster: the alpha-beta-beta floor, two
one-of-each lines through one beta atom, and the beta-beta-gamma-2
parabola.  The same ceiling and the same boundary structure as the
closed first stratum.

The chart facts, verified at six decimals at `best_3`: the W law is
the first stratum's parabola with the in-W gamma reading at a root,
`Q` eliminates linearly, and the alpha-beta-beta refusal collapses to
"the two roots of the W parabola share a sign".  The fold-and-factor
targets for the exact closure: fold `r3` into the gamma-2 line (makes
`V_gamma` linear in the in-W gamma deviation), fold `m` by its
`v3`-signed slope, and factor the one-variable remainder.  The engine
is the same as the first stratum.

## 2026-08-29 (twenty-first entry): the second stratum folds into the merge

Two exact computations and one corrected fold on the `(beta beta
gamma)` stratum:

- On any curve with the two gamma lines bound through DIFFERENT beta
  atoms, the W law factors as `(u1'^2 - 2bk u1' + b^2(k^2+1)) *
  (2 u1' u2' - 4bk u1' + (2b^2+1)(k^2+1)) / u1'^2`.  The first factor
  has negative discriminant and never vanishes, so the curve law is
  `u2' = 2bk - c(2b^2+1)/u1'`.  But the CROSS lines then demand
  `u1' <= u2'` and `u2' <= u1'` at once: the double-line curve is
  feasible only at `u1' = u2'`, which is the merge.
- Consistently, the observed active set binds both gamma lines through
  the SAME beta atom, which forces the two gamma readings equal — the
  merge again.
- At the merge slice (`de3 = 0`) the stratum's W law becomes the FIRST
  stratum's variance law, the line floors become the same `-phi`
  floor, and the budget is identical: the merge slice of the second
  stratum IS the kernel merge branch (`stratum_merge_branch_bound`).

So the second stratum's supremum is attained on the merge slice and is
covered by the existing kernel theorem.  The remaining obligation is
the off-merge fold: the certificate form is convex in the in-W gamma
deviation with the far side capped by the lines through the larger
shifted beta deviation, and the fold must land every configuration on
the merge slice or on a refusal boundary.  The chamber pairing of the
lines is the one genuinely new feature relative to the first stratum.

## 2026-08-29 (twenty-second entry): the off-merge fold, fully specified

The corrected line direction: each one-of-each line FLOORS a gamma
deviation, `delta_j >= L := 2kg - 2bgc/u'_max`, with `u'_max` the
larger shifted beta deviation.  The W quadratic PINS the in-W gamma
deviation `delta_3` given `(k, u1', u2')` (two branches).  The
remaining freedom is `delta_4`, and the two sign cases fold:

- CASE P (`delta_3 > 0 > delta_4`, feasible only when
  `u'_max < bc/k`): `dF/d delta_4 = -2 T3 delta_3 < 0`, so `delta_4`
  folds DOWN to the line floor `L`.  Remaining: a two-variable
  optimization in `(u1', u2')` at fixed `k`, with the alpha-beta-beta
  root-sign interval and the beta-beta-gamma-2 parabola as the binding
  candidates — exactly the observed active pattern.
- CASE N (`delta_3 < 0 < delta_4`): `dF/d delta_4 > 0`, and the
  alpha-gamma-gamma mirror caps it: `delta_4 <= 2kg + c/v3` with
  `v3 = 2kg - delta_3`.  This is stratum (a)'s fold with the roles
  turned: mirror cap on the positive side, line floor on the negative
  side, W pinning the third coordinate.

Both cases end in explicit two-to-three-variable factorization
problems of the kind that closed stratum (a) on first attempt.  The
merge slice (`delta_3 = 0`) is the kernel merge branch.  This is the
complete executable specification of the second stratum's closure; the
engine, the charts, and the expected equality faces (the merge and the
split collapses) are all known.

## 2026-08-29 (twenty-third entry): the second stratum folds into the first

The case-N closure of the `(beta beta gamma)` stratum is a COMPOSITION
of three monotone folds onto the first stratum's kernel theorem:

1. The mirror-cap curve is INFEASIBLE (its `F - 1` factorization is
   nonnegative on the interval, and the `beta beta gamma-2` refusal
   excludes it): the true cap places BOTH gamma readings at the two
   roots of the W parabola.  Vieta eliminates every radical.
2. On the double-root curve, `F` is linear in the beta contrast energy
   `Q` with positive slope `(4g^2+1)/((2b^2+1)(2g^2+1))`, so `Q` folds
   to the alpha-beta-beta cap — the configuration lands ON the first
   stratum's W locus (the alpha-beta-beta triple weak).
3. At the cap, every `g`-dependence CANCELS:
   `F - 1 = 2 [ k^2 (7b^2+2) + 2bkm - b^2 ] / (2b^2+1)`, so `F <= 1`
   is EXACTLY `2bkm <= b^2 - (7b^2+2) k^2` — the first stratum's
   merge-branch inequality VERBATIM, proved in kernel
   (`stratum_merge_branch_bound`) from the line floor and the variance
   law.

The strata interlock into each other's boundaries: the second
stratum's escape lands on the first stratum's W locus, where the
closed theorem takes over.  The global selection theorem is a finite
closed cycle of such folds.  Remaining: the case-P fold (delta_3
positive, folds to the line floor — expected symmetric), the
mechanization of the three fold lemmas (each a one-line certificate in
the style of today's landings), and the one-of-each-W feasibility
check.

## 2026-08-29 (twenty-fourth entry): the second stratum's curves are kernel

`secondStratum_doubleRoot_cap_identity`, `secondStratum_doubleRoot_bound`,
`secondStratum_lineFloor_factorization`, `secondStratum_lineFloor_bound`
(gate 10451, pins standard).  Both binding curves of the `(beta beta
gamma)` stratum are closed in kernel:

- the double-root curve reduces, with every gamma-dependence cancelled,
  to the merge-branch inequality `2bkm <= b^2 - (7b^2+2)k^2` — the
  first stratum's kernel bound verbatim;
- the line-floor curve factors as one minus the feasibility factor
  `b(k^2+1) - 2kU` times an everywhere-positive factor over a positive
  denominator: `F <= 1` on the whole feasible range, equality at the
  collapse endpoint.

Together with the merge slice (the kernel merge branch) and the fold
monotonicities (banked in entries twenty-two and twenty-three), the
second stratum's closure is now assembly: the fold lemmas compose the
curves exactly as the first stratum's `stratum_selection_closed`
composed its folds.  What remains on the face: that assembly, the
one-of-each-W feasibility check, the case-P/N fold-lemma
mechanization, and the semantic bridge (Codex's corridor).

## 2026-08-29 (twenty-fifth entry): the six-jaw theorem removes incidence

`Gtz/Wave/SelectionSixJaw.lean`, full gate 10,452; all five pins show
exactly `[propext, Classical.choice, Quot.sound]`.

The weak-triple incidence split is unnecessary.  The two doubled-class
refusals give product FLOORS for both shifted class pairs,

    -(1+k^2)/2 <= u1*u2,   -(1+k^2)/2 <= v1*v2,

and the four one-of-each refusals give the complete rectangle
`ui*vj <= b*g*(1+k^2)`.  Choose the larger beta root `x`.  Its positive
weighted mean gives `2bk <= x`; its two rectangle caps put both gamma
roots below `b*g*(1+k^2)/x`, hence `2kx <= b*(1+k^2)`.  Each product floor
caps its class variance by the same sharp two-root cap used in the first
stratum.  The existing shifted factorization then closes the sum.

Kernel statements:

- `stratum_shifted_variance_le_positive_root_cap` — the sharp variance cap
  from a positive maximal root and a product floor;
- `stratum_shifted_selection_finish_of_product_floors_oriented` and
  `stratum_shifted_selection_finish_of_product_floors` — the incidence-free
  shifted theorem, including the automatic choice of the larger beta root;
- `stratum_sixJaw_selection_closed` — the raw scalar six-refusal theorem;
- `selectionStratum_sixJaw_certificate_le_one` — the six ACTUAL Gram-chart
  determinants imply the complete product-certificate bound.

Falsification before landing (`scratchpad/spike_six_jaw_search.py`): ten
full-chart global starts, strict pair minors and the low-share window in force,
found no positive certificate defect.  Best feasible defect
`-2.55016e-6`, at the artificial internal-split floor, with both doubled-class
determinants at `3e-12`/`2e-11`; the exact theorem explains the measured
supremum one.

This strictly supersedes the remaining obligations in entries twenty through
twenty-four: no `(beta beta gamma)` fold assembly and no one-of-each-W
feasibility theorem is needed.  The classified scalar/Gram-chart selection
problem is DONE for every weak-triple incidence.  The remaining boundary
delta is solely semantic: instantiate the canonical chart from an arbitrary
classified attained boundary object, identify its certificate cost with the
landed product cost, and splice the equality/collapse endpoints to the finite
weight wedge.  The global pair family and interior branch B remain open.

## 2026-08-29 (twenty-sixth entry): the six-jaw form is the product cost

`Gtz/Wave/SelectionCostBridge.lean`, full gate 10,453; all four pins show
exactly `[propext, Classical.choice, Quot.sound]`.

- `selectionMomentAmplitude_eq_half_k_sq`: once the first class moment is
  written on the canonical ray, the common moment amplitude is exactly
  `k^2/2`.
- `selectionStratum_axisEnergy_eq`: expanding the five chart readings and
  using the three class leverage laws gives axis energy
  `k^2 + V_beta + V_gamma` exactly.
- `selectionStratum_sixJaw_amplitude_le_margin`: the six ACTUAL determinant
  refusals therefore imply
  `amplitude <= sigma - 1/2`.  This consumes the complete chart extraction
  semantics (class totals, first moment, common amplitude equation, and the
  missing-share energy identity), not a newly named optimization residual.
- `spikeProductCrossCost_le_sigma_of_amplitude_le`: the already-landed cost
  identity `cost = 1-sigma+2*amplitude` turns that margin into
  `cost <= sigma`.

The boundary certificate ledger is now closed non-strictly end-to-end:
six determinant refusals -> chart form -> amplitude margin -> product cost.
Equality is deliberately visible.  The remaining boundary mathematics has
strictly reduced to (i) extracting these already-named scalar facts from an
arbitrary limiting classified object and (ii) excluding or activating the
equality/collapse locus in the finite-weight wedge.  No incidence optimization,
ray selection, or product-cost algebra remains.

## 2026-08-29 (twenty-seventh entry): equality is only collapse

`Gtz/Wave/SelectionSixJawStrict.lean`, full gate 10,454; all six pins show
exactly `[propext, Classical.choice, Quot.sound]`.

The endpoint factorization is now strict on the open class chart.  If both
internal class splits lie strictly between zero and one and both within-class
contrasts are nonzero, then:

- the larger beta root lies STRICTLY above its positive weighted mean;
- the two distinct gamma roots, both below the line ceiling, have weighted
  mean STRICTLY below that ceiling;
- hence both endpoint factors have strict sign and the six-jaw certificate is
  strictly below one.

Kernel statements:

- `stratum_shifted_selection_finish_strict`;
- `stratum_shifted_selection_finish_of_product_floors_oriented_strict`;
- `stratum_shifted_selection_finish_of_product_floors_strict`;
- `stratum_sixJaw_selection_strict`;
- `selectionStratum_sixJaw_certificate_lt_one`;
- `selectionStratum_sixJaw_amplitude_lt_margin`.

Thus the equality locus is no longer an analytic mystery.  With positive
internal weights, equality forces `dl=0` or `et=0`, i.e. a within-class merge;
otherwise an internal weight lies on the boundary.  In an actual primitive
boundary object a zero contrast makes the two full atoms of that planar class
parallel, so the open positive-weight chart should discharge by primitivity.
The only boundary faces left for the wedge are the zero internal weights and
the task of transporting the arbitrary limiting object into the canonical
chart.  This is strictly smaller than the previous generic “collapse
endpoint” residual.

## 2026-08-29 (twenty-eighth entry): primitivity supplies the strict contrasts

`Gtz/Wave/SelectionPrimitiveSplit.lean`, full gate 10,455; both pins show
exactly `[propext, Classical.choice, Quot.sound]`.

- `axisReading_ne_smul_of_frameShadow_smul_of_isPrimitiveDesign`: if two
  labels have proportional `frameShadow` atoms, their axis readings cannot
  obey the same proportionality in a primitive design.  Otherwise the landed
  orthonormal-frame resolution reconstructs the full second atom as that same
  scalar multiple of the first, contradicting `IsPrimitiveDesign`.
- `exists_twoWeight_orientedAxisSplit_of_primitive_shadowClass`: combine that
  readback with positivity of the two actual design weights and
  `exists_twoWeight_readingSplit`.  Every positive primitive two-atom shadow
  class therefore yields `0<r<1` and `contrast != 0` in the oriented chart.

This discharges the strictness hypotheses of
`selectionStratum_sixJaw_amplitude_lt_margin` at the actual-design level once
the classified boundary supplies its two proportional shadow pairs and their
moment means.  The open positive-weight boundary chart no longer has an
equality/collapse obligation: primitivity excludes both merge faces.  The
remaining boundary extraction is now exactly (i) produce/relabel the two
`(2,2,1)` shadow pairs and singleton from the limiting object, (ii) transport
the six determinant refusals and moment equations, and (iii) handle limits in
which an internal weight itself vanishes.  Interior branch B and the global
pair family remain open.

## 2026-08-29 (twenty-ninth entry): the abstract classes are canonically relabeled

`Gtz/Wave/SelectionClassRelabel.lean`, full gate 10,456; all three pins show
exactly `[propext, Classical.choice, Quot.sound]`.

- `ne_of_tieClass_eq_of_tieClass_eq_of_ne`: labels in unequal tie classes are
  distinct.
- `exists_two_two_one_tieClassPermutation`: the anonymous singleton and two
  pair-class Finsets from `exists_tieClasses_two_two_one` are extracted into
  five pairwise-distinct labels and packaged as `relabel : Equiv.Perm (Fin 5)`
  with canonical class pattern
  `{relabel 0}`, `{relabel 1,relabel 2}`, `{relabel 3,relabel 4}`.
- `exists_two_two_one_tieClassPermutation_naimarkSharp`: the direct wrapper
  for the sharp rank-two dual of every primitive `(5,3)` tie.

This removes the combinatorial/relabeling part of the boundary extraction.
After composing with `SelectionPrimitiveSplit`, the fixed semantic chart now
has both canonical paired classes and their strict split/contrast coordinates.
The remaining positive-weight boundary transport is purely algebraic: show
that the limiting five-atom shadow supplies the landed class Gram/moment laws,
transport its six nonpositive gap determinants to
`selectionStratumTripleDet`, and identify the defect share.  Zero internal
weights remain separate wedge faces.  Interior branch B and the global pair
family remain open.

## 2026-08-29 (thirtieth entry): the actual rank-two tie enters the plane chart

`Gtz/Wave/SelectionCanonicalClassData.lean`, full gate 10,457; all ten pins
show exactly `[propext, Classical.choice, Quot.sound]`.

For a rank-two tie already placed in the canonical class order, the module
defines the three actual class totals, leverage excesses, and cross pairings,
then proves:

- `selectionClassWeights_sum_one`, `selectionClassWeights_pos`;
- `selectionClass_leverage_laws`, `selectionClassExcesses_pos`;
- `selectionPairClasses_atomMatrix_eq`;
- `selectionClass_pairing_squares`;
- `gram_three_fin_two_identity`, the rank-two Gram determinant identity;
- `selectionClass_excess_relation`;
- `selectionClass_pairing_product`, including the negative orientation sign;
- `exists_selectionCanonicalClass_orientation`, which constructs positive
  `a,b,g` and explicit square-one class signs putting the actual representative
  pairings into the fixed chart gauge `(ab,ag,-bg)`.

This completes the PLANE-GRAM half of the positive-weight boundary transport
from an actual classified tie, rather than from free scalar hypotheses.  With
entries twenty-eight and twenty-nine, the actual object now supplies its
canonical labels, class totals, positive excess coordinates, class orientation,
strict internal splits, and nonzero contrasts.  Remaining: transport the AXIS
moment equations/defect share and the six limiting determinant refusals into
`selectionStratumTripleDet`; zero-weight faces remain the wedge boundary.
Interior branch B and the global pair family remain open.

## 2026-08-29 (thirty-first entry): the pair members carry square-one signs

`Gtz/Wave/SelectionClassMemberSigns.lean`, full gate 10,458; all three pins
show exactly `[propext, Classical.choice, Quot.sound]`.

- `exists_sq_eq_one_smul_of_mem_tieClass`: every member of a rank-two tie
  class is `sign` times its representative with `sign^2=1`.  Parallelism comes
  from the class law; equality of class leverages forces the square-one scale.
- `exists_selectionPairClass_memberSigns`: supplies these signs for the second
  members of both canonical pair classes.
- `exists_twoWeight_fullyOrientedAxisSplit_of_primitive_shadowClass`: composes
  the within-class sign with the global class orientation and the primitive
  split theorem.  The fully oriented readings still have `0<r<1` and nonzero
  contrast, with their mean and contrast in exactly the semantic-chart gauge.

This completes the SIGN and strict-split bookkeeping for the actual rank-three
axis readings.  The remaining positive-weight boundary transport is now the
two Parseval moment equations (to put the three class means on `(ka,-kb,-kg)`),
the defect-share/energy identity, and the six limiting determinant refusals.
Zero internal weights remain separate wedge faces; interior branch B and the
global pair family remain open.

## 2026-08-29 (thirty-second entry): actual polarized Parseval fixes the moment ray

`Gtz/Wave/SelectionAxisMomentData.lean`, full gate 10,459; all three pins
show exactly `[propext, Classical.choice, Quot.sound]`.

- `selection_oriented_classMoment_vector_eq_zero`: polarized Parseval at the
  actual rank-three axis, reindexed by the canonical permutation and regrouped
  with both the member signs and global class signs, gives the exact vector law
  `M_alpha u_alpha + M_beta u_beta + M_gamma u_gamma = 0` in the shadow plane.
- `selection_oriented_classMoment_kernel`: reading that vector law against the
  three oriented representatives gives the three scalar kernel equations of
  the fixed Gram `(1+a^2,ab,ag; ab,1+b^2,-bg; ag,-bg,1+g^2)`.
- `exists_selectionOrientedMomentScale`: the kernel equations and actual class
  leverage laws force the three ACTUAL class means onto the unique ray
  `(ka,-kb,-kg)`.

This completes the AXIS-MOMENT direction of the positive-weight chart
extraction from an actual rank-three design.  Together with entries twenty-eight
through thirty-one, the limiting object now supplies canonical labels, full
plane Gram orientation, member signs, strict split/contrasts, and the common
moment scale entirely in kernel.  Remaining on the positive-weight boundary:
the defect-share/axis-energy identity and transport of the six limiting gap
determinant refusals into `selectionStratumTripleDet`.  Zero-weight faces,
interior branch B, and the global pair family remain open.

## 2026-08-29 (thirty-third entry): the true defect Parseval readings are kernel

`Gtz/Wave/SelectionDefectParseval.lean`, full gate 10,460; both pins show
exactly `[propext, Classical.choice, Quot.sound]`.

The five-atom spike boundary is NOT falsely packaged as a full
`WeightedDesign`.  For arbitrary raw atoms and weights satisfying

    sum_i t_i g_i g_i^T = I - sigma d d^T,

the module proves directly:

- `defectParseval_axisEnergy`: for unit `d`,
  `sum_i t_i (g_i.d)^2 = 1-sigma`;
- `defectParseval_axisCross`: for every `probe` orthogonal to `d`,
  `sum_i t_i (g_i.d)(g_i.probe) = 0`.

These are exactly the share/energy identity and the two planar cross readings
used by the canonical moment-ray extraction, now at the true limiting object.
This corrects the potential modeling trap in which the five surviving atoms
would be treated as Parseval by themselves.  The only remaining positive-weight
semantic bridge is to regroup these raw cross readings through the canonical
signs and transport the six limiting gap-determinant refusals into
`selectionStratumTripleDet`.  Zero-weight faces, interior branch B, and the
global pair family remain open.

## 2026-08-29 (thirty-fourth entry): raw defect moments enter the canonical kernel

`Gtz/Wave/SelectionDefectMomentData.lean`, full gate 10,461; all five pins
show exactly `[propext, Classical.choice, Quot.sound]`.

For arbitrary five-atom boundary data, the module defines the raw two-coordinate
frame shadows and signed class moments, then proves:

- `defectParseval_shadowCross_vector`: the two scalar cross readings of entry
  thirty-three assemble into the zero vector
  `sum_i t_i height_i shadow_i = 0`;
- `selectionRaw_oriented_classMoment_vector_eq_zero`: reindexing and the two
  member signs plus two global class signs regroup that raw sum into the three
  canonical class moments;
- `selectionDefect_oriented_classMoment_vector_eq_zero`: direct defect-system
  consumer;
- `selectionRaw_oriented_classMoment_kernel`: reading the regrouped vector
  against a fixed `(ab,ag,-bg)` Gram gives all three scalar kernel equations;
- `selectionDefect_oriented_classMoment_kernel`: direct raw-defect capstone.

Thus the true rank-one defect boundary, not a surrogate design, now supplies
the same canonical moment kernel used by `exists_selectionOrientedMomentScale`.
The positive-weight semantic bridge has one remaining component: identify the
six raw limiting triple gap determinants with the six
`selectionStratumTripleDet` entries and import their nonpositive signs.  The
coordinate, sign, strictness, share, and moment equations are all kernel.
Zero-weight faces, interior branch B, and the global pair family remain open.

## 2026-08-29 (thirty-fifth entry): raw determinant refusals close the strict jaw

`Gtz/Wave/SelectionDeterminantTransport.lean`, full gate 10,462; all seven
pins show exactly `[propext, Classical.choice, Quot.sound]`.

- `AxisFrame.dotProduct_split` polarizes the landed orthonormal-frame
  resolution, so every raw full pairing is its planar-shadow pairing plus the
  product of its axis readings.
- `tripleGapDet_smul_sq_one` proves that independent square-one orientation
  signs leave a raw triple gap determinant unchanged.
- `selectionRawOriented_fullExcess_eq` and
  `selectionRawOriented_fullPairing_eq` identify the full oriented raw Gram
  data with `selectionStratumFullExcess` and
  `selectionStratumFullPairing` once the canonical shadow Gram and readings
  have been extracted.
- `tripleGapDet_eq_selectionStratumTripleDet` transports ANY raw triple, not
  only the six selected ones, into the fixed semantic chart.
- `selectionRaw_sixJaw_certificate_lt_one` is the direct design-facing
  consumer: the six actual raw inequalities `tripleGapDet <= 0`, together
  with positive internal splits and nonzero contrasts, imply the strict
  six-jaw certificate.  No separate scalar line/parabola hypotheses remain.

This completes the determinant-sign component named in entries thirty-three
and thirty-four.  Claude's shape and stratum-budget identities remain useful
explanations of the extremal geometry, but their proposed `V_gamma = 0`
case split is subsumed by the already-kernel incidence-free six-jaw theorem,
which handles both zero and positive gamma variance.

The remaining positive-weight boundary composition is now only extraction:
assemble, in one theorem, the existing canonical orientation, raw defect
moment scale/readings, strict primitive splits, and six limiting tie signs,
then invoke `selectionRaw_sixJaw_certificate_lt_one`.  After that, the true
boundary residual is the zero-internal-weight/finite-weight wedge.  Interior
branch B and the global pair family remain open.

## 2026-08-29 (thirty-seventh entry): the positive classified defect boundary has strict margin

Three modules landed together, full gate 10,466; every new pin shows exactly
`[propext, Classical.choice, Quot.sound]`.

`Gtz/Wave/SelectionDefectShadowDesign.lean` repairs the last semantic modeling
gap.

- `defectParseval_shadowParseval` and `selectionDefectShadowDesign` prove that
  although the five raw base atoms have moment `I-sigma dd^T` rather than `I`,
  their two plane coordinates are an honest rank-two `WeightedDesign` with the
  same weights.
- The raw primitivity lemmas reconstruct a full atom from its two shadow
  coordinates and axis reading, so proportional shadows have a strict nonzero
  reading contrast without falsely packaging the base as a rank-three design.
- `selectionRawOrientedShadow_gram_of_classData` propagates the three
  representative norms/pairings and the two member signs to all 25 entries.
- `exists_selectionDefectCanonicalShadowData` composes the rank-two tie
  classification into the complete canonical shadow Gram, class leverage laws,
  signs, and positive `(1,2,2)` coordinates from the raw defect equation.

`Gtz/Wave/SelectionAxisSignSymmetry.lean` removes the artificial `k>0`
restriction.

- Simultaneous `(k,dl,et) -> (-k,-dl,-et)` leaves every full excess, pairing,
  and triple determinant unchanged.
- At `k=0`, the two doubled-class refusals give the two individual variance
  caps.  The exact reciprocal identity
  `1/(2a^2+1)+1/(2b^2+1)+1/(2g^2+1)=1` makes their sum STRICTLY below one.
- `selectionStratum_sixJaw_certificate_lt_one_all_k` therefore holds for every
  real moment scale; the zero-moment face is closed, not a residual.

`Gtz/Wave/SelectionDefectPositiveBoundary.lean` is the actual-object capstone.
`exists_selectionDefect_momentMargin` starts from positive raw weights, the
rank-one defect moment, raw no-parallelness, a classified rank-two tie shadow,
and ALL raw triple determinant refusals.  It performs the relabeling,
orientation, moment-ray extraction, strict internal splits, determinant
transport, and energy splice internally, and concludes for the intrinsic
moment amplitude

    k^2 / 2 < sigma - 1/2.

There are no free chart variables or scalar jaw hypotheses in this conclusion.
The positive `(1,2,2)` semantic selection problem is DONE, including `k=0`.

The next actual boundary residual is upstream/downstream of this capstone, not
inside it.  Upstream, `SelectionDefectShadowTie.lean` already derives the
shadow tie from perpendicular pair refusals and derives the class cap from the
absence of a three-parallel-shadow triple; the compactification must supply
those two raw facts (or the `(3,1,1)` shadow face must be killed separately).
Downstream, the strict amplitude margin must be collided with the necessary
product-multiplier lower bound along the finite-weight wedge.  Zero internal
weights remain separate faces.  Interior branch B and the global pair family
remain open.

## 2026-08-29 (thirty-sixth entry): the face shadow is a tie

`Gtz/Wave/SelectionDefectShadowTie.lean`, commit 1c824e08, full gate 10,463;
all five pins show exactly `[propext, Classical.choice, Quot.sound]`.

The canonical extraction of entries twenty-nine thru thirty-five takes the
classification of the shadow as a hypothesis (`hshadowTie`, `hclassCap`).
This module produces the two hypotheses from the refusals of the ten spiked
pairs.

- `planeCoords_shadowPair_gap_form`: for a probe `x` orthogonal to the axis,
  its two plane coordinates carry the shadow pair gap form, and that form is
  the full pair compression `x^T (S_ij - 1) x`.
- `exists_pair_compression_bound_of_spike_isTie`: at a `(6,3)` tie whose atom
  `e` is the spike `sqrt(L) d` with `L > 1`, every base pair has a nonzero
  orthogonal probe with compression at most `(x^T S_ij d)^2 / (s_ij + L - 1)`.
  This is exact at every finite tie.  No limit occurs.
- `noStrictPair_of_perpRefusals` and `isTie_of_perpRefusals`: when every pair
  has an orthogonal probe with nonpositive compression (the limit form of the
  bound), no shadow pair dominates strictly, and `gtz_rank_two` gives a
  dominating shadow pair.  The shadow design is a tie.  The statement takes
  any `WeightedDesign 5 2` whose atoms are the raw shadows, so it applies to
  `selectionDefectShadowDesign` by `rfl`.
- `tieClass_card_le_two_of_no_parallel_triple`: a class of three shadow atoms
  is a triple of pairwise parallel shadows.  The class cap follows from the
  absence of such a triple.  A parallel shadow triple means three base atoms
  in one plane with the axis, which is four coplanar atoms with the spike in
  the six-atom design.  The coplanar bridge excludes it at finite designs
  only.  The `(3,1,1)` face is a named stratum.

The map of the boundary lane after this entry.  The closed limit system on
the face is feasible: the measured attaining points have the enemy strict and
all eight cross-class compressions singular.  A compactness argument alone
gives no contradiction.  The kill is first order.  At a finite tie with spike
weight `tau` and share `sigma`, the normalized shadow (weights divided by
`1 - tau`, shadow atoms scaled by `sqrt(1 - tau)`) is an exact `(5,2)`
design, and the compression bound becomes

    x^T ((1 - tau) S_ij - 1) x
      <= tau * [ (1 - tau) (x^T S_ij d)^2 / (sigma + tau (s_ij - 1)) - |x|^2 ] .

The bracket is the exact form of the measured slope law
`1 - (u . S d)^2 / sigma`.  The six-jaw certificate `cost < sigma` says the
multiplier average of `(u_p . S_p d)^2` is below `sigma`, so the averaged
bracket is negative.  The missing step is a quantitative stability theorem:
a `(5,2)` design whose classified probes have compressions of order `tau`
above the rank-two tie is within a controlled distance of the tie, and the
six-jaw margin survives that distance.  That theorem, or a sequence
compactness argument with the first-order rate, is the finite-weight wedge.
Interior branch B and the global pair family remain open.

## 2026-08-29 (thirty-eighth entry): raw pair refusals feed the positive boundary capstone

`Gtz/Wave/SelectionDefectBoundaryAssembly.lean` composes the independently
landed face-shadow theorem with entry thirty-seven.

`exists_selectionDefect_momentMargin_of_perpRefusals` no longer assumes an
abstract `IsTie` shadow or a tie-class cap.  Its raw inputs are:

- positive five-atom weights and the defect moment `I-sigma dd^T`;
- no parallel pair among the full raw atoms;
- for every base pair, a nonzero probe perpendicular to `d` with nonpositive
  pair compression;
- no three distinct plane shadows parallel to one shadow direction;
- all raw triple gap determinants nonpositive.

The perpendicular refusals give the shadow tie through `gtz_rank_two`; the
no-parallel-shadow-triple condition gives class size at most two; entry
thirty-seven then returns the strict intrinsic margin `k^2/2 < sigma-1/2`.

The next boundary residual is now explicit and geometric.  Either derive the
perpendicular limit refusals and exclude the three-parallel-shadow face from a
finite failure sequence, or analyze that `(3,1,1)` face separately.  After
that, collide the strict margin with the finite-weight product-multiplier lower
bound (the quantitative wedge described in entry thirty-six).  Interior branch
B and the global pair family remain open.

## 2026-08-29 (thirty-ninth entry): the actual product cost is strictly below the share

The capstones in `SelectionDefectPositiveBoundary.lean` and
`SelectionDefectBoundaryAssembly.lean` now return the assembled product cost,
not only its amplitude input.  The three new raw class-energy definitions
partition the defect axis energy exactly.  The extracted moment ray gives the
three identities

    M_alpha M_beta  = -2 A T_alpha T_beta  (ab),
    M_alpha M_gamma = -2 A T_alpha T_gamma (ag),
    M_beta M_gamma  = -2 A T_beta T_gamma  (-bg),

with `A = k^2/2`.  Feeding them to the landed cross-correction theorem gives
`correction = 2A`; the defect energy gives the diagonal cost `1-sigma`.
Therefore the already-proved strict amplitude margin yields, in kernel,

    spikeProductCrossCost < sigma.

This is the exact strict half of the finite-weight wedge collision.  What
remains downstream is no longer cost algebra: prove that a finite failure
sequence forces the corresponding product multiplier cost to be at least
`sigma` up to an error smaller than this strict boundary margin.  Upstream,
the perpendicular-refusal limit and `(3,1,1)` shadow face remain as stated in
entry thirty-eight.  Interior branch B and the global pair family remain open.

## 2026-08-29 (fortieth entry): the positive `(3,1,1)` scalar face is strictly closed

Falsification first: `scratchpad/selection_311_search.py` maximized the exact
certificate over all ten triple refusals, all ten pair minors, positive class
totals/internal weights, and the defect-energy interval.  Eight global runs
found no positive defect.  The best feasible value was
`F = 0.9999998382202302`; every approach to one sent a class total and an
internal weight to zero.  Thus there is no uniform margin on the closure, but
the positive interior survived.

`Gtz/Wave/SelectionThreeOneOneJaw.lean` proves the surviving statement exactly.

- `weighted_fin_three_variance_lt_extreme_product`: three pairwise-distinct
  readings with positive weights have STRICT Bhatia--Davis variance, because
  the third reading lies strictly between the minimum and maximum.
- Shift each reading in the three-member class by `a*k`.  Every
  two-class-plus-singleton refusal becomes
  `u_i u_j >= -(k^2+1)/2`; every one-of-each refusal becomes
  `2k u_i <= a(1+k^2)`.
- With `U=max u_i`, Bhatia--Davis gives
  `V < (U-2ak)(2ak+(k^2+1)/(2U))`.  The exact endpoint factorization is

      F_cap - 1 =
        -2 (aU+k) (a(1+k^2)-2kU) / (U(2a^2+1)) <= 0.

  At `k=0`, the extreme-pair floor gives `V<1/2` directly.
- `threeOneOne_selection_certificate_lt_one_of_refusals` consumes the actual
  determinant-shaped quadratics and concludes the strict certificate.

Therefore the `(3,1,1)` face is not a counterexample and does not need to be
excluded merely to obtain the scalar product-cost margin.  Remaining on this
face is semantic extraction of its three-member class data and the same
finite-weight wedge/zero-weight splice as for `(2,2,1)`.  Interior branch B and
the global pair family remain open.

## 2026-08-29 (forty-first entry): `(3,1,1)` determinant semantics are kernel

`Gtz/Wave/SelectionThreeOneOneSemantic.lean` fixes the canonical class order
`(alpha alpha alpha)(beta)(gamma)`, with shifted alpha readings `u_i-a*k`
and singleton readings `-b*k,-g*k`.  Direct `tripleDetForm` expansion gives:

    d_{alpha_i alpha_j beta}
      = -b^2 (2 u_i u_j + k^2 + 1),
    d_{alpha_i alpha_j gamma}
      = -g^2 (2 u_i u_j + k^2 + 1),
    d_{alpha_i beta gamma}
      = 4 a b^2 g^2 (2 k u_i - a(1+k^2)).

No excess-law reduction is needed for these identities.  Consequently
`threeOneOne_semantic_certificate_lt_one` takes the actual chart determinant
refusals and feeds them directly to the strict Bhatia--Davis theorem of entry
forty.  The free scalar-inequality layer of `(3,1,1)` is DONE.

Remaining semantic work on this face is extraction from an arbitrary raw
three-member shadow class: its permutation, three member signs/weights,
oriented moment scale, and full-Gram transport into this fixed chart.  The
finite-weight wedge and zero-weight faces are common with `(2,2,1)`.  Interior
branch B and the global pair family remain open.

## 2026-08-29 (forty-second entry): the fence survives second order (measured)

Two measurements, scripts in the session scratchpad.

**The `(3,1,1)` closed system is empty on floored regions**
(`face_class_pattern_feasibility.py`, `face_floor_run.py`,
`face_floor_active.py`).  The closed limit system of a tie on the face
(ten base triples non-strict, strict pair minors, primitivity,
`0 < sigma < 1`) was maximized in its smallest slack over each shadow class
pattern with the rank-two class laws built in.  Pattern `(2,2,1)` is feasible
with room (`+0.04` to `+0.10`).  Pattern `(3,1,1)` is feasible without a
floor only with the class weights at zero (weights `0.0003`, leverages
`30` to `60`).  With an internal weight floor of `0.02` or `0.05` its
supremum is negative (`-0.007` to `-0.037`, four seeds).  The active set is
the floor, the triples with two class members and one singleton, the
one-of-each triples, and one in-class pair.  The reduced subsystem of one
class and one singleton alone is feasible at every excess
(`triple_class_subsystem.py`), so the obstruction needs the moment
equations and the second singleton.  The `(3,1,1)` stratum lives on the
recursion face only: two light atoms, not one.  Codex's `(3,1,1)` jaw
(entries forty and forty-one) closes the scalar chart there in kernel.

**The local second-order escape test** (`spike_local_escape.py`,
`spike_escape_sweep.py`).  The first-order Farkas fence does not by itself
exclude finite ties at chart distance of order `sqrt(tau)`: the curvature of
the eight refusal surfaces could pay for the first-order deficit.  The test
builds the EXACT six-atom design from a chart point and a spike weight `tau`
and maximizes the smallest slack of the full tie system locally around the
saved attaining points.  Results, `tau` from `1e-2` to `1e-4`:

    seed 3:  best/tau = -0.694, -0.702, -0.706, -0.709   (Farkas pairing 0.717)
    seed 11: best/tau = -0.513, -0.543, -0.555

The deficit is linear in `tau` with the first-order coefficient, although the
optimizer moves the chart by `3` to `10` times `sqrt(tau)`.  The active set is
five spiked triples equalized at the deficit.  Broad restart sweeps at
`tau = 1e-3` (radius up to `0.4`) find near-zero values only at the degenerate
corner (one base weight `0.999`, the others at zero with leverages `1e4` to
`1e9`), which is the recursion face and not a tie.  So the second-order form
of the refusals on the critical cone is nonnegative at these points, and the
fence closes at second order.

The finite-weight wedge is now specified as: compactness of a sequence of
ties with vanishing lightest weight onto the classified face (entry
thirty-six supplies the tie shadow from the limit refusals), plus the
second-order Farkas bound with the six-jaw margin.  Both parts are analytic.
No exact finite identity replaces them at this time.  Interior branch B and
the global pair family remain open.

## 2026-08-29 (forty-third entry): the `(3,1,1)` class partition is canonically relabeled

`Gtz/Wave/SelectionThreeOneOneClassRelabel.lean`, full gate 10,470; both new
pins show exactly `[propext, Classical.choice, Quot.sound]`.

- [K] `exists_two_singleton_tieClasses_of_card_three`: in a five-atom
  rank-two design with the landed heavy/no-strict class partition, a specified
  tie class of cardinality three leaves exactly two other tie classes, and
  both have cardinality one.  The proof uses the kernel three-class count and
  the exact sum of class cardinalities, not an assumed `(3,1,1)` pattern.
- [K] `exists_three_one_one_tieClassPermutation`: the resulting partition has
  a permutation of `Fin 5` in the fixed order
  `(alphaZero, alphaOne, alphaTwo, beta, gamma)`, with the first three labels
  sharing the three-member class and the last two carrying their singleton
  classes.

Search found no pre-existing `(3,1,1)` relabel theorem; the only analogous
result was the landed `(2,2,1)` permutation in `SelectionClassRelabel.lean`.
The scalar jaw and its determinant semantics no longer lack combinatorial
label extraction.  The next named residual on this face is the raw semantic
extraction: orient the three class members and the two singleton shadows,
extract their moment scale/readings from the defect Parseval equation, and
transport all raw determinant refusals into
`threeOneOne_semantic_certificate_lt_one`.  The common finite-weight wedge and
zero-weight recursion faces remain downstream; interior branch B and the
global pair family remain open.

## 2026-08-29 (forty-third entry): the wedge is a value-function sensitivity statement

Scripts `spike_transversal_hessian.py`, `spike_directed_escape.py` in the
session scratchpad.  Two measurements sharpen entry forty-two.

**The aggregated second-order form is indefinite.**  At both saved attaining
points the eight tight compressions have gradient rank six.  For the
Farkas-optimal multiplier and for the other extreme ray of the annihilating
cone, the Hessian of `f = sum_p mu_p lambda_p` on the normal space of the
attaining family has eigenvalues

    seed 3:  -1.53, -1.12, -0.67, +0.02, +0.15, +1.85
    seed 11: -9.40, -3.00, -0.78, -0.06, +0.02, +0.34.

So no single aggregated inequality `f >= 0` near the family is available.
A `sqrt(tau)` escape along the negative directions satisfies the necessary
averaged condition, but the directed test along each of the three most
negative eigenvectors gives a line optimum at step zero and a polished local
optimum at exactly the Farkas value:

    seed 3:  best/tau = -0.7176   (pairing +0.7171)
    seed 11: best/tau = -0.5605   (pairing +0.5610).

The individual refusals, not their average, block the escape: a normal move
of size `eta` changes some individual compression at first order, and the
linear program `min_delta max_p ((G delta)_p + eps slope_p)` has value
`eps * pairing` for EVERY `delta`, because the cone average of the bracket is
`eps * pairing` regardless of `delta`.

**The exact shape of the wedge.**  Let `V(eps)` be the maximum over
six-atom designs with spike weight `eps` of the smallest tie slack.  Then
`V(0) = 0`, attained exactly on the classified family (entry thirty-six plus
the rank-two classification make this kernel-adjacent), and the measured
value function obeys `V(eps) / eps -> -pairing` to four digits over two
decades.  The wedge is the parametric sensitivity theorem
`V(eps) <= -c eps + o(eps)` with `c = min over the family of the Farkas
pairing`, which the strict six-jaw margin makes positive.  Its proof needs
uniform second-order remainders of the slack functions over the compact
family and the compactness of tie sequences.  This is the named analytic
residual of the boundary lane.  Interior branch B and the global pair family
remain open.

## 2026-08-29 (forty-fourth entry): audit correction for the second-order wedge

Independent rerun and source audit of entries forty-two/forty-three.

- [M] The eight-compression gradient has numerical rank six at saved seeds 3
  and 11.  The displayed transversal Hessian eigenvalues are reproducible and
  stable when the finite-difference step is varied from `4e-3` to `5e-4`.
  Both extreme annihilating multipliers give genuinely indefinite normal
  Hessians.  This **refutes** the proposed fixed aggregate inequality
  `sum mu_p lambda_p >= 0` in a neighborhood of the face.
- [M] The directed and local Nelder--Mead searches return to deficits about
  `-0.7176 tau` and `-0.5605 tau`.  These are Float64 local-search readings,
  not exact or exhaustive certificates.  The phrase "the fence survives
  second order" is therefore evidence, not a proved conclusion.
- [M, scope correction] The `(3,1,1)` floor scans tested floors `0.02` and
  `0.05` (plus finitely many seeds).  They do not establish emptiness for
  *every* positive floor, nor that feasibility occurs only at exactly zero
  class weight.  The kernel scalar jaw remains valid independently.
- [C, not yet a theorem] `V(0)=0` exactly on the classified family and
  `V(tau) <= -c tau + o(tau)` are not consequences currently present in the
  tree.  The varying domain, attainment, compactness, and merge/zero-weight
  faces all require proofs.  A displacement of size `sqrt(tau)` has a
  quadratic contribution of order `tau`, so a generic uniform Taylor
  remainder alone cannot be called `o(tau)`.

The corrected high-potential residual is `SpikeFaceNormalErrorBound`: on a
positive-weight compact stratum, the individual active refusal gradients,
modulo the tangent space of the classified family, must positively span the
normal space with a uniform constant.  A strictly positive annihilating
multiplier plus full normal rank gives the pointwise linear error bound

    c * dist(chart, tieFamily) <= max_p linearRefusal_p(chart).

It forces any finite failure sequence to have normal distance `O(tau)`, not
`O(sqrt(tau))`; only then are normal quadratic remainders `O(tau^2)`, and the
six-jaw first-order margin can control the wedge after recentering along the
tie family.  The constant degenerates at merge/zero-weight faces, which remain
the separate recursion splice.  `SpikeRefusalLimit.lean` is presently
untracked and does not compile (the denominator-atTop addition at line 120);
it also still needs the homogeneous normalization bridge from the finite
nonzero probes to its assumed unit probes.

## 2026-08-29 (forty-fourth entry): the spiked-pair refusals survive the limit

`Gtz/Wave/SpikeRefusalLimit.lean`, commit 1cf29ce3, full gate 10,471; all
six pins show exactly `[propext, Classical.choice, Quot.sound]`.

This is the first kernel piece of the finite-weight wedge of entry
forty-three: the passage from the exact finite bound of entry thirty-six to
the limit refusal that `isTie_of_perpRefusals` consumes.

- `isCompact_unitDotSphere`: the Euclidean unit sphere of `Fin 3 → ℝ` is
  compact (closed, and inside the sup-norm closed ball).
- `exists_perp_refusal_of_tendsto`: unit probes orthogonal to converging
  directions, with converging matrices and vanishing compression bounds,
  have a subsequential limit that is a unit probe orthogonal to the limit
  direction with nonpositive compression.
- `tendsto_spikeBound_zero`: the finite spike bound
  `(x^T S d)^2 / (s + L - 1)` tends to zero when the pair data converge and
  the spike leverage tends to infinity.
- `exists_unit_probe_of_refusal_probe`: a refusal probe normalizes to a unit
  probe, because the bound is homogeneous of degree two.
- `exists_perp_refusal_of_spike_isTie_seq`: along a sequence of `(6,3)` ties
  whose atom `e` is a spike with leverage tending to infinity, with
  converging spike directions and converging base atoms, every base pair of
  the limit has a unit probe orthogonal to the limit direction with
  nonpositive pair compression.

With entry thirty-six, a limit of spike-carrying ties whose base data
converge has a rank-two tie shadow.  The remaining compactness component is
the extraction of the convergent subsequence itself: unit directions and
weights are compact, and base atoms are bounded when the base weights stay
bounded below (leverage at most the reciprocal weight), so the extraction
holds on every floored face.  After that the wedge is the uniform sensitivity
bound of entry forty-three.  Interior branch B and the global pair family
remain open.

## 2026-08-29 (forty-fifth entry): canonical `(3,1,1)` class geometry is kernel

`Gtz/Wave/SelectionThreeOneOneClassData.lean`, full gate 10,472; all eleven
new pins show exactly `[propext, Classical.choice, Quot.sound]`.

- [K] The relabeled class weights `(t0+t1+t2,t3,t4)` are positive and sum to
  one.  Their representative excesses satisfy all three leverage laws and the
  universal cubic
  `4 e_alpha e_beta e_gamma = e_alpha+e_beta+e_gamma+1`.
- [K] The three cross-pairing squares are the excess products and their signed
  product is negative.  `exists_threeOneOneCanonicalClass_orientation`
  therefore supplies positive `a,b,g` and the fixed representative Gram gauge
  `(ab,ag,-bg)`.
- [K] `exists_threeOneOneAlpha_memberSigns` extracts both square-one signs in
  the three-member class.  `threeOneOneRawOrientedShadow_gram_of_classData`
  propagates the representative gauge through those signs to all twenty-five
  entries in the fixed `(alpha alpha alpha)(beta)(gamma)` order.

This removes the class-geometry half of the raw semantic residual without a
new inequality.  What remains on the positive `(3,1,1)` face is exactly:
regroup the defect cross moment with three alpha members, extract the common
moment scale, normalize the three internal alpha weights/readings, and
transport the nine raw determinant refusals into
`threeOneOne_semantic_certificate_lt_one`.  The finite-weight normal error
bound and zero-weight recursion splice remain downstream; interior branch B
and the global pair family remain open.

## 2026-08-29 (forty-fifth entry): the compactness half of the wedge is kernel

Two modules, commits bbebde29 and the classification commit that follows
it, full gate 10,474; all nine pins show exactly
`[propext, Classical.choice, Quot.sound]`.

`Gtz/Wave/SpikeFaceExtraction.lean`:

- `abs_atom_coord_le_of_weight_floor`: the weighted leverage of an atom is at
  most one, so an atom of weight at least `w₀` has every coordinate bounded
  by `sqrt (1 / w₀)`.
- `isCompact_spikeFaceBox`, `exists_convergent_subseq_of_weight_floor`: the
  base atoms, weights, unit spike directions, and shares of a floored
  sequence lie in a compact box and have a convergent subsequence.
- `defectParseval_of_spike`: the base of a design with spike atom
  `sqrt(L) d` satisfies `sum_{i != e} t_i g_i g_i^T = 1 - (t_e L) d d^T`
  exactly, at every finite design.
- `defectParseval_of_tendsto`, `limit_weights_of_tendsto`: the limit inherits
  the defect Parseval equation, the weight sum, the floor, and the zero spike
  weight.

`Gtz/Wave/SpikeFaceLimitTie.lean`:

- `exists_spikeFace_limit_shadow_isTie`: along a sequence of spike-carrying
  ties with vanishing spike weight and floored base weights, a subsequence
  converges to a raw defect object (base labels enumerated by
  `Fin.succAbove e`) with positive weights that sum to one and the defect
  Parseval equation, whose `selectionDefectShadowDesign` is `IsTie` for every
  frame with the limit direction as axis.

This closes the compactness component named in entries forty-three and
forty-four on every floored face: the limit object of a tie sequence IS a
classified object, with no measured input.  Together with Codex's
extraction capstone, the limit object carries the strict six-jaw margin
(class cap or the `(3,1,1)` jaw).  What remains of the wedge is the uniform
sensitivity bound: the finite tie system at spike weight `tau` has smallest
slack at most `-c tau + o(tau)` near the classified family.  The recursion
faces (a base weight tending to zero) are outside the floored statement.
Interior branch B and the global pair family remain open.

## 2026-08-29 (forty-sixth entry): the positive raw `(3,1,1)` face is closed

Three modules, full gate 10,477; all eighteen new pins, including the final
capstone, show exactly `[propext, Classical.choice, Quot.sound]`.

`Gtz/Wave/SelectionThreeOneOneMomentData.lean`:

- [K] Defect Parseval regroups into the oriented alpha/beta/gamma class
  moments, and their three scalar Gram-kernel equations are exact.
- [K] The three positive alpha weights normalize to a probability vector;
  after shifting the oriented heights by `a*k`, their mean is `2*a*k`.
  Raw primitivity makes the three shifted readings pairwise distinct.

`Gtz/Wave/SelectionThreeOneOneDeterminantTransport.lean`:

- [K] The complete oriented shadow Gram and shifted readings transport every
  raw triple determinant to `threeOneOneTripleDet`.
- [K] Simultaneous axis reversal `(k,value) -> (-k,-value)` preserves every
  semantic determinant and the certificate.  Thus
  `threeOneOne_semantic_certificate_lt_one_all_k` removes the artificial
  nonnegative-scale hypothesis.

`Gtz/Wave/SelectionThreeOneOnePositiveBoundary.lean`:

- [K] `exists_threeOneOneDefect_certificate_lt_one` starts from the actual
  positive raw five-atom defect equation, raw no-parallelness, an `IsTie`
  shadow with a specified three-member class, and all raw triple determinant
  refusals.  It performs the permutation, orientation, moment extraction,
  normalized strict three-point construction, and determinant transport
  internally, and concludes the intrinsic `(3,1,1)` certificate is strictly
  below one.

Therefore the positive `(3,1,1)` limit face has no remaining semantic/chart
residual.  On a floored spike-face sequence, entry forty-five now dispatches
both possible shadow class patterns: `(2,2,1)` through the strict six-jaw
capstone and `(3,1,1)` through this theorem.  The common open boundary theorem
is the finite-weight normal/sensitivity bound converting either strict limit
certificate into exclusion for small positive spike weight.  Zero base-weight
recursion faces remain separate; interior branch B and the global pair family
remain open.

## 2026-08-29 (forty-seventh entry): the finite cross-energy floor is kernel

`Gtz/Wave/SpikeFiniteNormalization.lean`, full gate 10,478; all four pins
show exactly `[propext, Classical.choice, Quot.sound]`.  The wiring landed in
Codex's commit 88bf3a49; the module follows in its own commit.

- `spike_weight_lt_one`, `normalizedBase_parseval`: at EVERY `(6,3)` design
  with spike atom `sqrt(L) d`, the base weights divided by `1 - t_e` and the
  base atoms scaled by `sqrt(1 - t_e)` form a raw defect object: positive
  weights that sum to one, moment `1 - (t_e L) d d^T`.  So
  `selectionDefectShadowDesign` applies at finite designs, not only at limits.
- `exists_normalized_refusal_of_spike_isTie`: at a tie, every base pair has a
  unit probe `x` orthogonal to `d` with

      x^T ((1 - t_e) S_p - 1) x <= (1 - t_e) (x^T S_p d)^2 / (s_p + L - 1) - t_e .

  This is the exact finite form of the measured resolution slope
  `1 - (u . S d)^2 / sigma`: the `-t_e` is the scaling term, and the cross
  term is the spike correction.
- `exists_pair_crossEnergy_floor_of_spike_isTie`: `gtz_rank_two` on the
  normalized shadow gives a dominating pair, and the refusal at that pair
  forces `t_e (s_p + L - 1) <= (1 - t_e) (x^T S_p d)^2`.  At every finite tie
  some base pair reads the spike direction with energy at least the share.

The finite floor is the lower half of the wedge inequality.  The six-jaw
ceiling (the multiplier average of the same cross energies is strictly below
the share) lives at the limit object.  The sensitivity bound of entry
forty-three is what compares them.  Interior branch B and the global pair
family remain open.

## 2026-08-29 (forty-eighth entry): the all-triple refusal was vacuous

`Gtz/Wave/DefectBoundaryVacuity.lean`, commit 664f6455, full gate 10,479; all
five pins show exactly `[propext, Classical.choice, Quot.sound]`.

A full read of every module of this session, by four parallel agents, found
one defect that empties three capstones.  The positive defect boundary asked
for

    forall first second third : Fin 5,
      tripleGapDet (atom first) (atom second) (atom third) <= 0 ,

with no distinctness.  At one repeated label the Sylvester polynomial
collapses:

- `tripleGapDet_self_self_self`: `tripleGapDet a a a = 3 * leverageOf a - 1`.

So the hypothesis caps every leverage at `1/3`.  A tie shadow gives the
opposite:

- `leverage_shadow_le_leverage`: the full leverage of a raw atom is at least
  the leverage of its plane shadow, by the frame split;
- `leverage_one_le_of_shadow_isTie`: a tie shadow therefore makes every raw
  atom heavy;
- `not_forall_tripleGapDet_nonpos_of_shadow_isTie`: the two clauses cannot
  hold together.  The hypothesis set has no model;
- `not_forall_tripleGapDet_nonpos_of_heavy`: one heavy atom alone refutes the
  all-triple form.  No tie and no Parseval law is needed.

The affected capstones were `exists_selectionDefect_momentMargin`
(`SelectionDefectPositiveBoundary`), `exists_selectionDefect_momentMargin_of_perpRefusals`
(`SelectionDefectBoundaryAssembly`), and
`exists_threeOneOneDefect_certificate_lt_one`
(`SelectionThreeOneOnePositiveBoundary`).  Every one was vacuously true.  The
module supplies the repair, `DistinctTripleRefusal`, and the one-way bridge
`distinctTripleRefusal_of_forall`.  The three capstones now consume the
distinct form.

Three further audit findings, recorded here without a landing:

- the interface gap.  `exists_spikeFace_limit_shadow_isTie` produces exactly
  the `hshadowTie` of `exists_selectionDefect_momentMargin`.  The assembly
  replaced that clause by `hperpRefusal`, which no theorem produces, so the
  landed producer and the assembly do not connect.  The pre-assembly
  capstone is the one to compose with.
- `hprimitive` is FREE at every boundary capstone.  No theorem transports
  primitivity to a limit base or to `normalizedBaseAtom` (the limit of
  primitive designs is not primitive).
- `hclassCap` and `hclassCard = 3` are FREE.  `card_tieClass_le` caps the
  card at three, so the split is exhaustive, but no theorem performs it.

Interior branch B and the global pair family remain open.

## 2026-08-29 (forty-ninth entry): the two lanes are joined

`Gtz/Wave/SpikeFaceMomentMargin.lean`, commit c8ab2e65, full gate 10,481; all
three pins show exactly `[propext, Classical.choice, Quot.sound]`.

Entry forty-eight named an interface gap: the compactness lane produces the
`hshadowTie` of `exists_selectionDefect_momentMargin`, while the assembly
asked for a clause with no producer.  This module joins the lanes through the
pre-assembly capstone.

- `exists_axisFrame_of_unit`: a unit axis carries an orthonormal frame, by the
  landed planar frame construction.  The limit direction of a floored sequence
  therefore gives a frame whose axis it is.
- `exists_spikeFace_limit_momentMargin`: along a sequence of `(6,3)` ties whose
  atom `e` is a spike with leverage tending to infinity and weight tending to
  zero, and whose base weights stay above a floor, a subsequence has a limit
  base that carries the strict moment margin `k^2/2 < sigma - 1/2` of the
  classified boundary.
- `spikeFace_limit_share_gt_half`: the share of that limit is above one half,
  with no chart data in the statement.

Three hypotheses stay outside the join, and the statement names each one at
the limit object: primitivity of the limit base, the exclusion of a triple of
parallel limit shadows, and the distinct-label triple refusal of entry
forty-eight.  Each is a face of the classified family, not a chart parameter:

- primitivity fails exactly at a merge of two limit atoms;
- the parallel shadow triple is the `(3,1,1)` pattern, whose scalar chart
  Codex closed;
- the distinct refusal is the closed limit of the finite tie sign law, and no
  theorem transports the sign law to a limit at this time.

The wedge is unchanged: the sensitivity bound of entry forty-three still
compares the finite floor of entry forty-seven with this ceiling.  Interior
branch B and the global pair family remain open.

## 2026-08-29 (fiftieth entry): the positive shadow class patterns are exhausted

`Gtz/Wave/SelectionDefectPatternAssembly.lean`, full gate 10,480; both new
pins show exactly `[propext, Classical.choice, Quot.sound]`.

- [K] `tieClassCap_or_exists_card_three`: at a five-atom rank-two tie, either
  every tie class has cardinality at most two, or some class has cardinality
  exactly three.  The upper bound is the landed `card_tieClass_le`; no class
  pattern is supplied by the caller.
- [K] `exists_selectionDefect_productCost_lt_sigma_by_classPattern`: from one
  positive raw defect object with an `IsTie` shadow, raw primitivity, and
  `DistinctTripleRefusal`, the theorem dispatches the exhaustive split.  The
  `(2,2,1)` branch returns its actual product cost below `sigma`; the
  `(3,1,1)` branch returns its actual product cost below `sigma` through the
  repaired, strengthened capstone.

This removes both free class hypotheses identified in entry forty-eight.
The positive boundary consumer now has only two substantive geometric inputs
beyond the defect/tie object: raw primitivity and the distinct-label refusal.
The former is lost precisely on merge limits; the latter must be transported
from the finite strict-pair tie sign law by continuity.  Those are the next
two boundary pieces before the uniform sensitivity bound.  Interior branch B
and the global pair family remain open.

## 2026-08-29 (fiftieth entry): the limit refusal comes from the pair family

`Gtz/Wave/SpikeFaceTripleRefusal.lean`, full gate 10,482; all five pins show
exactly `[propext, Classical.choice, Quot.sound]`.

Entry forty-nine left three hypotheses at the limit object.  This module
removes one of them, and identifies it with the campaign's named residual.

- `exists_unit_form_nonpos_of_not_posDef`: a refused symmetric matrix has a
  unit probe with nonpositive form.
- `not_posDef_of_tendsto_of_not_posDef`: the refusal is CLOSED.  A limit of
  refused matrices is refused, by compactness of the unit sphere.
- `continuous_tripleGram`: the triple Gram is continuous in its three
  vectors.
- `not_posDef_tripleGram_of_tendsto`: a limit of ties has refused limit
  triples.  No pair hypothesis and no primitivity occurs in this statement.
- `tripleGapDet_nonpos_of_not_posDef_of_pairMinor_pos`: the landed criterion
  `tripleGram_posDef_iff_pairVocabulary` reads strict domination as three
  inequalities, so a refused triple with a positive first excess and a
  positive first pair minor has a nonpositive determinant.
- `distinctTripleRefusal_of_limit_pairFamily`: at a limit of ties whose base
  atoms are strictly heavy and whose base pair minors are positive, every
  distinct base triple has a nonpositive gap determinant.

So the `DistinctTripleRefusal` of the join is not an independent assumption.
It is the pair family read at the limit object, which is
`PairMinorPositiveSixThree` transported to the face.  The wedge and the pair
residual are the same question on this face.

Two hypotheses remain at the join: primitivity of the limit base, and the
exclusion of a parallel limit shadow triple.  Interior branch B and the
global pair family remain open.

## 2026-08-29 (fifty-first entry): finite strict-pair refusals survive degeneration

`Gtz/Wave/SpikeFaceDistinctRefusal.lean`, full gate 10,483; all three pins
show exactly `[propext, Classical.choice, Quot.sound]`.

Scope correction to entry fifty: `distinctTripleRefusal_of_limit_pairFamily`
is correct, but assumes strict heaviness and strict pair minors already at the
limit.  Finite strict positivity need not remain strict under convergence, so
that theorem alone did not transport `PairMinorPositiveSixThree` through a
degenerate face.

- [K] `continuous_tripleGapDet` and `tendsto_tripleGapDet`: the determinant is
  the continuous determinant of the continuous triple Gram gap.
- [K] `distinctTripleRefusal_of_tendsto_primitive_ties`: if every finite
  design is a primitive `(6,3)` tie and the global
  `PairMinorPositiveSixThree` holds, the finite tie sign law first gives every
  distinct base determinant `<= 0`; direct polynomial continuity then gives
  `DistinctTripleRefusal` on any convergent base subsequence.  No strict
  heaviness or pair-minor hypothesis is required at the limit.

This is the actual producer needed by the repaired positive-boundary
capstones, including pair-minor-zero limit points.  Together with the
exhaustive class-pattern assembly, the only remaining qualitative limit
hypothesis is raw primitivity; its failure is exactly the merge layer.  The
quantitative finite-weight sensitivity bound and merge/zero-weight recursion
remain open.  Interior branch B and the global pair family remain open.

## 2026-08-29 (fifty-second entry): the floored limit is reduced to merge

`Gtz/Wave/SelectionDefectPatternAssembly.lean` and
`Gtz/Wave/SpikeFacePrimitiveLimit.lean`, full gate 10,484; both new pins show
exactly `[propext, Classical.choice, Quot.sound]`.

- [K] `selectionDefect_share_gt_half_by_classPattern`: a positive raw defect
  object with a tie shadow, raw primitivity, and `DistinctTripleRefusal` has
  share above one half in either exhaustive shadow class pattern.
- [K] `exists_spikeFace_limit_share_gt_half_of_pairMinorPositive`: for a
  floored spike-face sequence of primitive `(6,3)` ties under the global
  strict pair family, compactness supplies a subsequential raw defect limit;
  the finite sign law supplies its distinct refusal even through degenerate
  limit minors; exhaustive class dispatch then proves `1/2 < sigma_lim`
  conditional only on raw primitivity of that limit.

Thus class choice, perpendicular-refusal production, and determinant-sign
transport are no longer qualitative hypotheses of the floored limit.  The
sole qualitative boundary obstruction is atom merge, where raw primitivity
is lost and the strict certificate reaches its equality locus.  After the
merge splice, the remaining floored boundary task is quantitative: compare
the exact finite normalized refusals with the strict limit product cost via a
uniform normal/sensitivity bound.  Zero base-weight recursion, interior
branch B, and the global pair family remain open.

## 2026-08-29 (fifty-third entry): an atom merge preserves the raw defect object

`Gtz/Wave/SelectionDefectRawMerge.lean`, full gate 10,485; all five pins show
exactly `[propext, Classical.choice, Quot.sound]`.

- [K] `weighted_atomMatrix_mergedRaw_eq`: two positive weighted proportional
  rank-one atoms merge into the canonical rescaled atom with exactly the same
  matrix contribution.
- [K] `mergedRawWeight_pos`, `sum_mergedRawWeight`, and
  `sum_mergedRawMoment`: after deleting one label and updating the survivor,
  all four weights remain positive, still sum to one, and preserve an
  arbitrary matrix target—not merely the identity.
- [K] `exists_mergedRawDefect_of_parallel`: any nonprimitive positive raw
  five-atom defect object therefore descends to four positive raw atoms with
  the same defect Parseval matrix `I-sigma dd^T`.

This is the first exact merge-splice brick and deliberately does not package
the raw rank-three base as a `WeightedDesign`.  The next consumer must identify
the plane shadow of this four-atom raw object with the existing
`mergedParallelDesign` of the five-atom tie shadow; then
`isTie_mergedParallelDesign` supplies a four-atom tie shadow and exposes the
lower-size recursion data.  The quantitative near-merge stability, floored
sensitivity bound, zero-weight recursion, interior branch B, and global pair
family remain open.

## 2026-08-29 (fifty-fifth entry): raw merge commutes with tie-shadow descent

`Gtz/Wave/SelectionDefectRawMergeShadow.lean`, full gate 10,486; all four
pins show exactly `[propext, Classical.choice, Quot.sound]`.

- [K] `defectParseval_rawPlaneShadow` introduces the size-generic raw plane
  shadow required after the label count drops from five to four.
- [K] `selectionRawShadow_smul` and
  `selectionRawShadow_mergedRawAtom_eq`: projecting after raw full-atom merge
  agrees pointwise with merging the original five-atom shadow design.
- [K] `exists_mergedRawDefect_shadow_isTie`: the four-atom raw defect object
  of entry fifty-four has a shadow equal to `mergedParallelDesign` of the
  original tie shadow.  Since `GtzWeighted 4 2` is the landed rank-two cell,
  `isTie_mergedParallelDesign` makes this four-atom shadow an exact tie.

The merge obstruction is therefore converted into a lower-size raw defect
tie with positive weights, the same share and defect moment, and a classified
four-atom shadow.  Remaining on this face is the axis/split obstruction: prove
that a finite primitive six-atom tie cannot approach a nonprimitive limit
whose exact merge is this four-atom object.  Quantitative near-merge stability,
the floored sensitivity bound, zero-weight recursion, interior branch B, and
the global pair family remain open.

## 2026-08-29 (fifty-fourth entry): the merged raw defect has a four-atom tie shadow

`Gtz/Wave/SelectionDefectRawMergeShadow.lean`, full gate 10,486; all four
pins show exactly `[propext, Classical.choice, Quot.sound]`.

- [K] `defectParseval_rawPlaneShadow`: plane-shadow Parseval is generalized
  to arbitrary finite size, avoiding the former five-label-only constructor.
- [K] `selectionRawShadow_smul` and
  `selectionRawShadow_mergedRawAtom_eq`: full-atom proportionality transports
  to the plane, and raw merging commutes exactly with shadow merging.
- [K] `exists_mergedRawDefect_shadow_isTie`: a nonprimitive positive raw
  five-atom defect object descends to four positive raw atoms with the same
  defect moment, and its rank-two shadow is definitionally the existing
  `mergedParallelDesign` of the five-atom tie shadow.  The landed strict merge
  pullback therefore makes the four-atom shadow an `IsTie`.

The qualitative merge obstruction is now an explicit lower-size raw defect
tie, not a free failure of primitivity.  The next recursion step must analyze
the four-atom raw axis data (equivalently the completed five-atom rank-three
design) and prove that a finite primitive split cannot approach it while
remaining a tie.  The quantitative near-merge stability, floored sensitivity
bound, zero-weight recursion, interior branch B, and global pair family remain
open.

## 2026-08-29 (fifty-sixth entry): the raw merge keeps every refusal, and the four-jaw closes its scalar face

Five modules landed together; full `lake build Gtz Gtz.Audit` is green at
10,491 jobs.  Every new pin shows exactly
`[propext, Classical.choice, Quot.sound]`.

- [K] `Gtz/Wave/SelectionDefectRawMergeRefusal.lean`:
  `add_weight_mul_tripleGapDet_mergeScale` is the exact barycenter identity
  for a triple containing the merged atom.  Its consumers
  `tripleGapDet_mergeScale_nonpos` and
  `distinctTripleRefusal_mergedRawAtom` prove that every distinct-label
  refusal of the five raw atoms descends to all four distinct-label refusals
  of the merged raw object.  This removes the determinant-sign loss from the
  merge splice.
- [K] `Gtz/Wave/SelectionFourJaw.lean`:
  `fourJaw_axisEnergy_lt_half`.  On the canonical `(1,2,1)` four-atom shadow
  chart, the doubled-class refusal and the two one-of-each refusals imply

      `k^2 + r(1-r) dl^2/(2b^2+1) < 1/2`

  for every real `k`.  For `k != 0` this is the six-jaw with the missing
  paired contrast set to zero; its spare `k^2` makes the result strict.  At
  `k=0`, the doubled refusal gives `2r(1-r)dl^2 <= 1`, and `b>0` supplies the
  strict denominator.  No raw-primitivity hypothesis occurs.
- [K] `Gtz/Wave/SelectionMergeEquality.lean`: a strict merge-line refusal
  makes the merge certificate strict
  (`stratum_merge_branch_bound_strict`), hence certificate equality forces
  that line to be active
  (`stratum_merge_certificate_eq_one_forces_line_eq_zero`).  This records the
  exact weak triple on the equality locus; it is not a neighbourhood claim.
- [K] `Gtz/Quantitative/PositiveBalanceCoercivity.lean`:
  `exists_oneSided_coercivity_of_positive_balance` derives a genuine linear
  norm rate from strictly positive balanced rows and a trivial common kernel.
  `exists_uniform_oneSided_coercivity_of_positive_balance` makes one rate
  uniform over a compact fixed-chart family by minimizing the row maximum on
  the parameterized unit sphere.  This proves the analytic transversality
  engine formerly carried as an assumption; the semantic active-gradient
  injectivity and Taylor remainder bounds remain to be instantiated.
- [K] `Gtz/Wave/FiniteDeflationDominatorCap.lean`:
  `not_posDef_finiteDeflationMixedGap_erase_member_iff_clearedCap` is the
  exact finite H4 cap.  For a weak downstairs dominator, deleting one member
  and inserting the dropped atom is one positive rank-one update followed by
  one downdate; refusal is exactly the cleared repaired-inverse inequality.
  This is the missing per-member input of the erased-strict branch B.

Falsification before proof:

- [M] The four-jaw candidate was optimized on its full scalar hypotheses.
  A vectorized 2,500,000-point scan found 405,631 feasible samples and no
  violation; the worst random objective was `-0.0187`.  Differential
  evolution drove the supremum toward the expected degenerate boundary but
  remained negative (`-0.000710`, with all three refusal constraints
  satisfied).  The exact proof above decides the sign.
- [M] The strict merge claim was tested on 1,200,000 feasible scalar samples,
  with zero violations.  Three rational equality fixtures
  `(b,k)=(2,1/3),(3/2,1/4),(5/3,2/5)` give certificate exactly one and line
  factor exactly zero.

The qualitative merge face is now smaller than entry fifty-five claimed.
Define the remaining semantic residual as **`FourRawDefectShareGtHalf`**:
every positive four-atom raw defect object whose rank-two shadow is an
`IsTie` and whose four distinct triple determinants are nonpositive has
`1/2 < sigma`.  Its scalar inequality is [K] (`fourJaw_axisEnergy_lt_half`),
its refusal input is [K] after merge, and its only missing work is the
`(2,1,1)` class relabel/orientation and raw-moment/determinant transport.
Once composed with `exists_mergedRawDefect_shadow_isTie`, this removes raw
primitivity from `exists_spikeFace_limit_share_gt_half_of_pairMinorPositive`;
no split-obstruction neighbourhood theorem is needed for the qualitative
limit.

The next actions are therefore:

1. land `FourRawDefectShareGtHalf` and compose it with the raw merge, making
   the floored spike-face limit unconditional under
   `PairMinorPositiveSixThree`;
2. instantiate the uniform positive-balance coercivity on the nonmerge
   classified family and prove the finite sensitivity/Taylor wedge;
3. falsify the named erased-strict currency cap using the complete finite
   design constraints, now fed by the exact dominator cap.

The final goal is not closed.  Interior branch B and the global pair family
remain open, as does the quantitative finite-weight wedge.

## 2026-08-30 (fifty-seventh entry): the qualitative merge face is closed

The proposed `FourRawDefectShareGtHalf` residual of entry fifty-six is now a
theorem, and it is composed through the compactness lane.  Full
`lake build Gtz Gtz.Audit` is green at 10,495 jobs; every new and strengthened
pin shows exactly `[propext, Classical.choice, Quot.sound]`.

- [K] `Gtz/Wave/SelectionFourClassData.lean`:
  `exists_tieClass_card_two_four`,
  `exists_two_singleton_tieClasses_of_card_two_four`, and
  `exists_one_two_one_tieClassPermutation`.  Every four-atom rank-two tie has
  exactly the canonical `(alpha)(beta beta)(gamma)` class pattern.  This is a
  size-four theorem from the three-class classification, not a chart
  assumption.
- [K] `Gtz/Wave/SelectionFourRawDefect.lean`:
  `fourRawDefect_share_gt_half`.  A positive four-atom raw defect object with
  an `IsTie` plane shadow and four nonpositive distinct triple determinants
  has `1/2 < sigma`, with NO raw primitivity.  The proof extracts the full
  class orientation, the one-dimensional axis-moment scale, and the actual
  two-weight contrast, transports the three required determinants to the
  scalar four-jaw, and reads the share from defect Parseval.
- [K] `Gtz/Wave/SelectionDefectMergeClosure.lean`:
  `selectionDefect_share_gt_half_without_primitivity`.  Primitive five-atom
  raw faces use the existing exhaustive capstone.  Nonprimitive faces merge
  one proportional pair; moment, tie shadow, and every distinct refusal
  survive, and the four-atom theorem fires.  **Raw primitivity is removed
  completely from the qualitative boundary theorem.**
- [K, strengthened] `exists_spikeFace_limit_shadow_isTie` now exposes the
  actual convergence of the spike shares along its subsequence.  The stronger
  `exists_spikeFace_limit_share_gt_half_of_pairMinorPositive` returns
  `1/2 < sigma_lim` outright; the former implication from limit primitivity is
  gone.
- [K] `Gtz/Wave/SpikeFaceHalfShareExclusion.lean`:
  `false_of_floored_spikeFace_of_pairMinorPositive_of_share_le_half`.  Under
  the strict pair family, there is no floored sequence of primitive `(6,3)`
  ties with vanishing spike weight, unbounded spike leverage, and spike share
  at most one half.  This is a direct compactness exclusion, not a named
  asymptotic residual.  Two unconditional consumers sharpen it:
  `eventually_spikeShare_gt_half_of_pairMinorPositive` says every floored
  spike sequence eventually has share above one half; and
  `exists_second_light_of_spike_of_pairMinorPositive_of_share_le_half` says a
  spike whose share stays at most one half forces some OTHER atom below every
  prescribed positive weight scale.  The single-spike face therefore feeds
  the two-light-atom recursion explicitly.
- [K] `finiteDeflationDominator_member_clearedCap_of_isTie`: at an actual
  `(6,3)` tie, every member of every weak deflated dominator automatically
  satisfies the exact finite repaired-inverse cap.  It consumes only the tie,
  the deflation data, and weak domination; no enemy or open family occurs.

Nonvacuity/falsification:

- [exact computation] The four-atom capstone has the explicit algebraic
  fixture with weights `(1/3,1/6,1/6,1/3)`, axis `e_3`, plane representatives
  `A=(sqrt 2,0)`, `B=(1/sqrt 2,sqrt(3/2))`,
  `G=(1/sqrt 2,-sqrt(3/2))`, and beta heights
  `(+1/sqrt 2,-1/sqrt 2)`.  Its raw moment is exactly
  `diag(1,1,1/6)`, hence `sigma=5/6`; its four triple determinants are
  `(0,-4,-4,0)`, and its shadow has the `(1,2,1)` tie pattern.  The theorem's
  hypotheses are therefore consistent and its conclusion is nonvacuous.
- [M] The full scalar four-jaw scan of entry fifty-six remains the
  falsification evidence; the exact semantic proof now removes all floating
  dependence from the conclusion.

The next boundary residual is no longer merge or class-pattern selection.  It
is purely quantitative: instantiate
`exists_uniform_oneSided_coercivity_of_positive_balance` on the compact
classified family, obtain uniform Taylor remainders for the individual finite
refusals, and prove the value-function wedge.  On the interior shared-pair
branch, the next falsification target is
`HalfWeightErasedStrictSharedPairCurrencyCapSixThree`, now supplied with all
three exact per-member dominator caps.  The global pair family remains open.

## 2026-08-30 (fifty-eighth entry): the single-spike face has a sequence-level modulus

`Gtz/Wave/SpikeFaceHalfShareExclusion.lean`, full gate 10,495; both new pins
show exactly `[propext, Classical.choice, Quot.sound]`.

- [K] `exists_eventually_half_add_lt_spikeShare_of_pairMinorPositive`: for
  every ONE floored primitive-tie spike sequence under the strict pair family,
  there is a fixed `margin > 0` such that eventually

      `1/2 + margin <= weight_e * leverage_e`.

  This is stronger than eventual strictness.  The proof is a diagonal
  compactness argument: without a margin, extract points below
  `1/2 + 1/(n+1)`; the merge-closed limit theorem gives a further subsequence
  converging strictly above one half, while the upper bounds converge to one
  half.
- [K] `exists_second_light_of_spikeShare_tendsto_half`: if the spike share
  itself tends to one half, then for every positive weight scale some OTHER
  atom falls below that scale.  A hypothetical floor would supply the fixed
  margin above, contradicting convergence.  This is the exact two-light-atom
  recursion statement at the vanishing-margin face.

Search result: `TwoVanishedRigidBottomDominationSixThree` is NOT open.  Its
full consumer `twoVanishedRigidBottomDomination_holds` and the endpoint-gauge
assembly `balancedStratumSelection_six_holds` are already kernel.  The next
delta is therefore not to reprove the two-zero algebra, but to connect the
new sequence-level second-light limit to the finite sensitivity wedge (or to
the endpoint gauge when its stress hypotheses are present).

The qualitative single-spike atlas is now complete under
`PairMinorPositiveSixThree`: merge, `(3,1,1)`, and half-share degenerations all
have kernel consumers.  Remaining boundary work is the finite Taylor/value-
function comparison; interior branch B and the global pair family remain
open.

## 2026-08-30 (fifty-ninth entry): the abstract finite-weight wedge is kernel

`Gtz/Quantitative/PositiveBalanceFiniteWedge.lean`, full gate 10,496; the new
pin shows exactly `[propext, Classical.choice, Quot.sound]`.

- [K] `false_of_positiveBalance_oneSidedRate_quadraticRefusals`.  For a finite
  active family, assume a nonnegative probability multiplier annihilates the
  normal rows, its averaged weight slope is positive, the maximum normal row
  dominates the normal distance with rate `rate`, and every individual
  refusal has a common quadratic remainder

      `row_i + tau*slope_i <= R (dist+tau)^2`.

  If the chart is small enough that `2R(dist+tau) <= rate` and
  `R(K+1)^2 tau < slopeMargin` (with
  `rate + 2*slopeCap <= rate*K`), then the family is impossible.  The proof
  first derives `dist <= K*tau` from the one-sided maximum; the positive
  balance cancels every linear normal row and then contradicts the positive
  weight slope at order `tau` versus an `O(tau^2)` remainder.

Falsification/sharpness:

- [M] A 4,000,000-point log-uniform scan of the reduced scalar hypotheses
  found zero putative feasible tuples.
- [exact control] The strict small-weight condition is load-bearing.  With
  `rate=2`, `slopeCap=1`, `R=20/3`, `K=2`, `tau=1/20`,
  `dist=1/10`, and `slopeMargin=3`, every preceding scalar inequality is an
  equality and `R(K+1)^2 tau = slopeMargin`.  Replacing the final strict bound
  by a non-strict one would therefore be false as a contradiction theorem.

This removes the analytic assembly itself from the open ledger.  The finite
spike wedge now has exactly three semantic inputs left:

1. instantiate the already-landed product multiplier positivity, mass-one
   law, and `productSpikeClassForcePairing_eq_zero` as the row balance;
2. identify its averaged finite resolution slope with the already-landed
   strict product-cost margin;
3. prove joint Taylor bounds for the individual finite refusal functions and
   identify their common kernel with the classified tangent space, so
   `exists_uniform_oneSided_coercivity_of_positive_balance` supplies `rate`.

No second-order sign of one averaged Hessian is requested—the numerical
Hessian is indefinite and that door stays closed.  The theorem consumes the
individual refusals and their one-sided maximum, exactly as the directed
tests required.  Interior branch B and the global pair family remain open.

## 2026-08-30 (sixtieth entry): anisotropic erased resolution and a complementary pair-minor floor

Two unconditional modules landed together; full `lake build Gtz Gtz.Audit`
is green at 10,498 jobs.  Every new pin shows exactly
`[propext, Classical.choice, Quot.sound]`.

### The erased compound resolution

- [K] `Gtz/Wave/ErasedTripleAdjugateResolution.lean` first removes Parseval
  from the compound count:
  `sum_adjugate_powersetCard_three_atomFamily` proves, for arbitrary real
  coefficients and arbitrary rank-three vectors,

      sum_{|T|=3} adj(sum_{i in T} s_i g_i g_i^T)
        = (m-2) adj(sum_i s_i g_i g_i^T).

- [K] `adjugate_one_sub_smul_atomMatrix` gives the exact rank-one formula

      adj(I - t gg^T) = (1-t|g|^2) I + t gg^T.

  Composing the two with Parseval yields
  `sum_adjugate_weightedTriple_away_six_three`: for every `(6,3)` design and
  every prescribed atom `e`, the ten weighted triples avoiding `e` resolve

      3 ((1-t_e l_e) I + t_e g_e g_e^T).

  There is no tie, primitive, heavy, or minor hypothesis.

- [K] The directional and trace selections are
  `exists_triple_away_adjugate_reading_ge_six_three` and
  `exists_triple_away_trace_adjugate_ge_six_three`.  Some triple avoiding `e`
  reads at least three tenths of the anisotropic quadratic form; some such
  triple has second invariant at least
  `(3/10)(3-2t_e l_e)`, hence at least `3/10`.

### The complementary pair consequence

- [K] `sum_erasedPairWedgeEnergy_six_three` is the exact pair-area total:
  the twenty ordered pairs among the five survivors have weighted squared
  wedge total `2(3-2t_e l_e)`.  Hence
  `exists_pair_away_weighted_wedgeEnergy_ge_tenth` finds a pair away from
  every prescribed `e` with energy at least
  `(3-2t_e l_e)/10`, and therefore at least `1/10`.
- [K] Spending the two universal share ceilings on that SAME pair gives the
  genuinely pair-family-facing theorem
  `exists_pair_away_weighted_pairGapMinor_sharp_floor`:

      t_i t_j m_ij
        >= (3-2t_e l_e)/10 - t_i - t_j + t_i t_j,

  with `i,j != e`.  Its uniform corollary replaces the first term by `1/10`.
  `exists_pair_away_pairGapMinor_pos_or_weightUnion_ge_tenth` records the
  immediate dichotomy: either this complementary pair has positive minor or
  `1/10 <= t_i+t_j-t_i t_j`.  This is stronger in support than the old global
  `exists_offDiag_pairMinor_gt_one`, which could select a pair through the
  prescribed atom.

### The individual product multiplier

- [K] `Gtz/Wave/SpikeProductMultiplierProbability.lean` proves that the
  individual coefficient `mu_AB t_i t_j/(T_A T_B)` is strictly positive,
  that each product block has exactly its class-pair mass, and that all three
  blocks have total mass one (`productSpikeMultiplier_probability`).
- [K] `weightedResolutionSlopeAverage_eq` and
  `weightedResolutionSlopeAverage_pos_of_cost_lt_share` give the exact scalar
  dictionary

      sum mu_i (1-q_i/sigma) = 1 - (sum mu_i q_i)/sigma,

  so product cost below a positive share supplies a positive averaged finite
  slope.  Together with the already-kernel tangent annihilation, positivity
  and unit mass are no longer free hypotheses of the spike wedge.  The
  remaining semantic work is the individual-cost dictionary and uniform
  Taylor/common-kernel control.

Falsification/nonvacuity:

- [M] 20,000 random Parseval designs gave maximum erased-resolution matrix
  residual `5.77e-13`; the smallest directional covering slack was
  `+3.71e-4`.
- [exact] The duplicated orthogonal-basis design (six atoms, weights `1/6`,
  two copies of each `sqrt(3)e_i`) gives erased resolution exactly
  `diag(3,3/2,3/2)` and zero symbolic residual.
- [M] A further 30,000 random Parseval designs gave maximum ordered pair-total
  residual `1.33e-12`; the smallest sharp pair-floor slack was `+0.0442`.

Next action: consume the sharp complementary pair-minor floor in a hypothetical
primitive tie.  The most concrete route is to combine it for all six erasures
with the per-row pair-minor law and the strict share floor, producing a finite
weight-graph alternative: either enough complementary positive edges exist to
feed the support-law selector, or several pair-union masses exceed one tenth
and force a small explicit weight pattern.  In parallel, the finite spike
wedge now lacks only the individual finite-cost/Taylor dictionary.  Interior
branch B and `PairMinorPositiveSixThree` remain open; the final cell is not yet
proved.

## 2026-08-30 (sixty-first entry): every five-atom complement has a positive pair

`Gtz/Wave/ComplementAdmissiblePair.lean`, full
`lake build Gtz Gtz.Audit` green at 10,499 jobs.  All eight pins show exactly
`[propext, Classical.choice, Quot.sound]`.

- [K] `normalizedBase_pair_quadForm` and
  `planeStrictPair_of_normalizedBase_shadow_dominates` are the exact bridge.
  Erase `e`, scale the other five atoms by `sqrt(1-t_e)`, and project them to
  the plane perpendicular to `g_e`.  The normalized plane shadow is a genuine
  `(5,2)` design.  If a shadow pair dominates weakly, then

      |x|^2 <= (1-t_e) ((g_i.x)^2 + (g_j.x)^2)

  on the perpendicular plane.  Since `0 < 1-t_e < 1`, the corresponding
  original pair is STRICT on that plane.
- [K] `exists_pair_away_pairGapMinor_pos_of_axisFrame` applies
  `gtz_rank_two 5` to that exact shadow.  Plane strictness makes the original
  rank-three pair-gap determinant negative; the landed identity
  `det(pair gap) = -pairGapMinor` makes its original pair minor positive.
- [K] `exists_pair_away_pairGapMinor_pos` removes the axis representation,
  including the zero-atom case.  The headline is unconditional:

      for every D : WeightedDesign 6 3 and every e,
      there are distinct i,j != e with pairGapMinor(g_i,g_j) > 0.

  This strictly supersedes the weight-union alternative of entry sixty: the
  positive branch always occurs, though the quantitative margin can vanish at
  the rank-two boundary.
- [K] `exists_pairGapMinor_pos_avoiding` is the original-label interface, and
  `not_exists_pairGapMinorPositive_vertexCover` says the positive-minor graph
  of any `(6,3)` design is never covered by one vertex.
- [K] `matching_or_triangle_of_edge_avoiding_every_vertex_six` is the exact
  graph spend: a symmetric six-vertex relation with an edge avoiding every
  vertex contains either two disjoint edges or a triangle.  Therefore
  `exists_pairGapMinorPositive_matching_or_triangle` proves that EVERY
  weighted `(6,3)` design carries either two disjoint positive-minor pairs or
  three pairwise positive-minor atoms.

Falsification and the closed door:

- [M, refuted] The tempting averaged statement “the total complementary
  off-diagonal pair-minor budget is positive” is false.  A full Parseval
  sample has complement budget `-0.4824913741...` while still carrying a
  positive complement edge of minor `392.925...`.  Selection, not averaging,
  is essential.
- [M] 120,000 random Parseval designs found no complement without a positive
  pair; the worst sampled complement maximum was `+0.64879`.
- [M] A 256-start differentiable Stiefel/simplex optimization pushed the
  maximum complementary minor down only to `+0.0017635`.  The minimizing
  sequence had erased share `0.9999999` and erased weight `1.31e-4`, matching
  the proof: strictness is exactly the positive normalization gain
  `1-(1-t_e)=t_e`, and can collapse only on the zero-weight/rank-two boundary.

This is real progress on the global pair-family lane: existence is now local
to EVERY complement, and the positive graph has a forced matching/triangle
shape.  It does not prove `PairMinorPositiveSixThree`, which asks positivity of
all fifteen pairs at a primitive tie.

Next action: spend the matching/triangle dichotomy at a primitive tie.  In the
triangle branch, combine the three positive pair minors with the tie sign law
and bracket trichotomy; in the matching branch, apply sharp complement
transport to the two disjoint positive edges.  Falsify first whether either
branch alone forces a generic dominator.  The finite spike Taylor dictionary,
interior branch B, and the remaining nonpositive pair edges stay open.

## 2026-08-30 (sixty-second entry): every complement has an explicit pair-minor margin

`Gtz/Wave/ComplementPairMinorFloor.lean`, full
`lake build Gtz Gtz.Audit` green at 10,500 jobs.  All seven pins show exactly
`[propext, Classical.choice, Quot.sound]`.

- [K] `sq_one_sub_le_sq_mul_frameBlockDet_rankOne` is the scalar determinant
  lift.  If the scaled plane gap

      [[s aa-(1-s), s bb], [s bb, s cc-(1-s)]]

  is positive semidefinite with `0<s<1`, then adding an arbitrary axis
  rank-one vector preserves the cleared determinant floor

      (1-s)^2 <= s^2 det(B + zz^T).

  The proof uses both diagonal inequalities and the determinant inequality of
  the scaled plane block, then the landed nonnegative rank-one determinant
  increment `frameAlpha_nonneg`.
- [K] `weight_sq_le_slack_sq_mul_pairGapMinor_of_normalizedShadow_dominates`
  identifies that scalar statement with the actual normalized complement.
  The rank-two shadow dominator supplies the PSD block in ATOM-index Gram
  coordinates through `posSemidef_transpose_mul_sub_one_comm`; the full
  rank-three pair Gram is its axis rank-one update.  Its determinant is the
  original `pairGapMinor`.
- [K] `exists_pair_away_pairGapMinor_weight_floor_cleared` is the headline
  division-free design theorem.  For every `D : WeightedDesign 6 3` and every
  erased label `e`, there are distinct `i,j != e` with

      t_e^2 <= (1-t_e)^2 m_ij.

  The divided consumer
  `exists_pair_away_pairGapMinor_weight_floor` gives

      (t_e/(1-t_e))^2 <= m_ij.

  This strictly strengthens entry sixty-one's positivity theorem and exposes
  the exact zero-weight degeneration of its margin.
- [K] `exists_pairGapMinor_weight_floor_avoiding` is the original-label
  interface.  Combining it with `exists_weight_ge_inv_card` gives the global
  constant theorem
  `exists_heavyLabel_complement_pairGapMinor_ge_oneTwentyFive`: every `(6,3)`
  design has three distinct labels `e,i,j` with `t_e >= 1/6` and
  `m_ij >= 1/25`.

Falsification/sharpness:

- [M] 180,000 random full Parseval designs gave no violation of the divided
  floor.  The minimum observed additive slack was `+0.476894`.
- [M] Batched Stiefel/simplex optimization at fixed erased weights
  `0.01, 0.05, 0.10, 0.20, 0.35, 0.50` found no violation.  The respective
  best additive slacks above `(t/(1-t))^2` were approximately
  `0.0218, 0.1124, 0.2499, 0.6292, 1.6643, 4.0076`.
- [M] The previous free-weight optimizer approached zero only with
  `t_e -> 0` and share `t_e l_e -> 1`, exactly the boundary on which the
  cleared theorem loses its left-hand margin.  No claim of sharpness at fixed
  positive weight is made; the rank-two selector likely carries more room.

Orientation after the landing: this theorem advances the PAIR family, not the
shared-pair enemy budget.  It gives one quantitative positive edge in every
five-label complement and one absolute `1/25` edge away from a heavy label; it
does not assert that all fifteen pair minors are positive.  The main residuals
remain `PairMinorPositiveSixThree` and the half-weight nonblind coexistence
kill.

Next action: stay on the pair lane and spend the constant edge at a primitive
tie.  Falsify whether the positive matching/triangle supplied by entry
sixty-one, with at least one edge of size `1/25`, forces either a generic
dominator or a named enemy-overlap pattern already consumed by Target A.  Do
not return to complement averages: their sign was explicitly refuted in entry
sixty-one.

## 2026-08-30 (sixty-third entry): the quantitative pair reaches enemy/circuit/fan microstructure

`Gtz/Wave/QuantitativePairTieFan.lean`, full
`lake build Gtz Gtz.Audit` green at 10,501 jobs.  All four public pins show
exactly `[propext, Classical.choice, Quot.sound]`.

- [K] `negativeCompletion_or_all_dominates_of_isTie_of_heavy_admissiblePair`:
  at an all-heavy `(6,3)` tie, a strictly positive pair has either a genuine
  completion with negative gap determinant or EVERY one of its four genuine
  completions weakly dominates.  The proof uses the landed pairwise tie sign
  law individually; in the no-negative branch each determinant is exactly
  zero, and `dominates_of_gapDet_eq_zero_of_pairGapMinor_pos` promotes it.
- [K] `exists_oneTwentyFivePair_negativeCompletion_or_fourFan` spends entry
  sixty-two at a primitive tie.  It produces distinct `e,a,b` with
  `t_e >= 1/6`, `m_ab >= 1/25`, and then one of:

      exists c != a,b, det(S_abc-I) < 0;
      or forall c != a,b, Dominates D {a,b,c}.

  Thus the quantitative complement edge is now tied to the actual tie
  microstructure rather than left as a free graph edge.
- [K] `exists_oneTwentyFivePair_enemy_or_circuit_or_fourFan` splits the
  negative completion by its bracket.  Every primitive tie therefore carries
  one of exactly three named configurations on a pair of minor at least
  `1/25`: an independent negative enemy, a dependent negative circuit, or a
  four-completion weak-dominator fan.
- [K, exact negative control]
  `uniformTieDesign_positivePair_twoThree_fourFan`: the shipped uniform
  `(6,3)` tie has positive pair `{2,3}` and all four genuine completions
  dominate.  The proof transports the four corresponding parent dominators
  through the exact parallel split.  This design has parallel pair `{0,1}`;
  hence the fan is real at the correct size, and any fan kill MUST consume
  primitivity.

Falsification/closed doors:

- [exact, refuted] “Every positive pair at a tie has a negative completion” is
  false by the uniform-tie theorem above.  At the `(5,3)` diamond, numerical
  calibration also finds four positive pairs whose three genuine completions
  all have determinant zero.
- [K/M, already closed] Four singular completions do not force the four
  outside atoms coplanar: `PairBudgetEqualityWitness.lean` carries an exact
  rational spanning-outside witness.  That witness is not a tie, so it refutes
  the unconditional geometric implication but does not decide the primitive
  tie fan.

Orientation: this is the first direct bridge from the new pair-family
selection into the coexistence/capture vocabulary.  In the independent branch
the `1/25` pair lies in an enemy; in the dependent branch it lies in a captured
circuit; the only branch not already expressed in an existing attack language
is the **primitive quantitative four-fan**.  No claim is made that this fan is
empty.

Next action: test the primitive four-fan as a genuine local residual, not by
the refuted coplanarity route.  The right exact data are the four corank-one
null probes and their Parseval/KKT balance.  First run a direct chart search
for a primitive `(6,3)` tie with `m_ab >= 1/25` and all four completions weak;
if infeasible with margin, extract the active balance.  In parallel, the
independent-enemy branch can be fed to the landed overlap trichotomy, while the
dependent branch can be fed to captured-plane rigidity.  The global final
goal and `PairMinorPositiveSixThree` remain open.

## 2026-08-30 (sixty-fourth entry): the four-fan is an adjugate cross-Gram

`Gtz/Wave/FourFanAdjugateCross.lean`, full
`lake build Gtz Gtz.Audit` green at 10,502 jobs.  All seven pins show exactly
`[propext, Classical.choice, Quot.sound]`.

- [K] `det_mul_det_add_two_atomMatrix_cleared` is the polynomial two-update
  determinant lemma

      det(P) det(P+uu^T+vv^T)
        = (det P + u^T adj(P)u)(det P + v^T adj(P)v)
          - (u^T adj(P)v)(v^T adj(P)u).

  It needs neither symmetry nor invertibility.
- [K]
  `det_mul_det_add_two_atomMatrix_eq_neg_sq_of_single_updates_singular`:
  when `P` is symmetric and both single updates are singular, the right side
  collapses to `-(u^T adj(P)v)^2`.
- [K] `pairGapMinor_mul_fourSetGapDet_eq_sq_adjugateCross_of_two_dominates`
  identifies this with two weak completions of an actual tie pair.  For
  distinct `a,b,c,d`, if `{a,b,c}` and `{a,b,d}` dominate at a tie, then

      m_ab * det(S_abcd-I)
        = (g_c^T adj(S_ab-I) g_d)^2.

  This is division-free and uses only the tie to make the two single-update
  determinants zero.
- [K] `fourSetGapDet_nonneg_of_fourFanPair`: if `m_ab>0`, every four-set
  through two fan completions has nonnegative determinant.
  `fourSetGapDet_eq_zero_iff_adjugateCross_eq_zero_of_fourFanPair` identifies
  its equality locus exactly, and
  `forall_fourSetGapDet_nonneg_of_fourFan` packages all six outside pairs of a
  full four-fan.

Exact control: for `P=diag(1,1,-1)`, `u=(0,0,1)`, and
`v=(3/4,0,5/4)`, both single-update determinants vanish and both sides of the
fan identity equal `25/16` in exact rational arithmetic.

Closed interpretations:

- The complementary quadruple merely resembling a `(4,3)` total tie does not
  kill the fan: `(4,3)` ties themselves are primitive and form a nonuniform
  family.  No unproved “tetrahedral means parallel” step is used.
- The refuted coplanarity implication remains refuted.  The new object is the
  **adjugate cross-Gram** of the four outside atoms.  Its six off-diagonal
  squares, divided by `m_ab`, are exactly the six four-set determinants.

Next action: transport these six nonnegative determinants through
`naimarkSharp_exchanged_complPair_gap_det`.  A primitive quantitative fan at
`D` should give a six-edge nonnegative pair-minor block on the complementary
quadruple of `D*`.  Then combine the same construction at `D*` with the sharp
private swap; the first concrete decision is whether one of the twelve local
blocks must be strict or whether equality forces an adjugate-cross kernel and
hence a parallel pair.  The enemy/circuit branches of entry sixty-three and
the global pair target remain open.

## 2026-08-30 (sixty-fifth entry): a four-fan gives a strict sharp block

`Gtz/Wave/FourFanSharpBlock.lean`, full `lake build Gtz Gtz.Audit` green at
10,503 jobs.  All ten pins show exactly
`[propext, Classical.choice, Quot.sound]`.

- [K] The local exchanged-sharp dictionary is now sign-complete:
  `naimarkSharp_pairGapMinor_nonneg_of_complGapDet_nonneg`,
  `naimarkSharp_pairGapMinor_eq_zero_iff_complGapDet_eq_zero`, and
  `naimarkSharp_pairGapMinor_pos_of_complGapDet_pos` transport the nonnegative,
  zero, and positive loci of one complementary four-set determinant in `D`
  to the corresponding pair minor in `naimarkSharpDesign F hm`.  These are
  pointwise theorems; no global minor family is assumed.
- [K] For two completions of a positive fan pair, the transported sharp pair
  is nonnegative, and its zero/strict alternatives are exactly the zero/nonzero
  alternatives of the fan adjugate cross-reading.  The precise dictionary is
  carried by
  `naimarkSharp_pairGapMinor_nonneg_of_fourFan_compl`,
  `naimarkSharp_pairGapMinor_eq_zero_iff_adjugateCross_eq_zero_of_fourFan_compl`,
  and
  `naimarkSharp_pairGapMinor_pos_iff_adjugateCross_ne_zero_of_fourFan_compl`.
- [K] `naimarkSharp_pairGapMinor_nonneg_on_outside_of_fourFan` packages the
  whole result: if `{a,b}` is a positive pair and all four triples `{a,b,c}`
  dominate, then all six pair minors on the outside quadruple are nonnegative
  in the sharp design.
- [K] The block cannot vanish identically.  The unconditional linear-algebra
  theorem `exists_adjugateCross_ne_zero_of_four_equal_selfReadings` says that
  four vectors in dimension three with one common nonzero self-reading cannot
  be mutually orthogonal for the same bilinear form.  Applied to the fan,
  `exists_fourSetGapDet_pos_of_fourFan` forces one of the six fan four-set
  determinants to be strictly positive, and
  `exists_naimarkSharp_pairGapMinor_pos_on_outside_of_fourFan` transports it
  to a strictly positive edge of the sharp outside block.

This closes the all-zero-block escape without primitivity, but it does not
kill the fan: the conclusion is a nonnegative `K4` block with at least one
strict edge in `D*`, not the global pair family and not a second four-fan.
The shipped nonprimitive uniform tie remains a legal control.

Next action: use the sharp tie structure, not another sign translation.  At
`D*`, combine the strict edge in this nonnegative outside `K4` with the
quantitative complement-pair selector.  Decide whether the resulting forced
pair can be chosen to cross the original fan pair; if so, its completion
dichotomy produces an enemy/circuit or an overlapping fan and strictly shrinks
the primitive fan residual.  If the selector can remain trapped inside the
`K4`, characterize that trapped graph exactly before attempting a proof.
The global final goal, `PairMinorPositiveSixThree`, and the half-weight
nonblind coexistence residual remain open.

## 2026-08-30 (sixty-sixth entry): primitivity makes the sharp block a strict clique

`Gtz/Wave/PrimitiveFourFanSharpClique.lean`, full
`lake build Gtz Gtz.Audit` green at 10,504 jobs.  All four pins show exactly
`[propext, Classical.choice, Quot.sound]`.

- [K] `pairGapMinor_lt_fourSetGapDet_of_primitive_fourFanPair` is the
  quantitative primitive fan law.  If `{a,b,c}` and `{a,b,d}` dominate at a
  primitive tie and `m_ab > 0`, then

      m_ab < det(S_{abcd} - I).

  The proof is not a new average.  The landed reverse Lorentz Cauchy theorem
  `sq_pairGapMinor_lt_sq_adjugate_cross_reading` gives
  `m_ab^2 < <c,adj(S_ab-I)d>^2`, and the exact fan identity divides this by the
  positive `m_ab` without an inverse in the statement.
- [K] `forall_pairGapMinor_lt_fourSetGapDet_of_primitive_fourFan` applies that
  same strict floor to all six pairs of distinct outside completions.  Thus a
  quantitative fan with `m_ab >= 1/25` has all six four-set determinants
  strictly above `1/25`.
- [K] `naimarkSharp_pairGapMinor_pos_of_primitive_fourFan_compl` transports one
  such strict four-set to its complementary sharp pair.
  `naimarkSharp_pairGapMinor_pos_on_outside_of_primitive_fourFan` packages all
  six: the four outside labels form a complete strict `K4` in the sharp design.

Exact falsification control: removing primitivity is false.  The landed
`uniformTieDesign_positivePair_twoThree_fourFan` has the same positive fan but
contains a split parallel class among the completions, exactly the equality
case excluded by reverse Cauchy.  No claim is made that a strict sharp `K4` is
itself impossible.

The all-fan branch is now much narrower.  Besides its six strict sharp edges,
the sharp complement flip makes all four triples on that outside `K4` weak
dominators.  The remaining two sharp atoms are precisely the original fan
pair.  This is a four-atom total/generic block embedded in a primitive
six-atom tie, not merely a nonnegative graph.

Next action: attack that embedded block directly.  First test the following
finite claim on the full local feasible set: four atoms in a primitive
`(6,3)` tie whose four triples all dominate and whose six internal pair minors
are positive force the two remaining atoms to be parallel.  Do not assume the
four atoms are already a standalone `(4,3)` Parseval design; that is the main
possible failure.  If the claim survives, extract the intrinsic positive
four-atom stress/weight vector and compare it with the six-atom Parseval law,
whose remainder has rank at most two.  If it fails, retain the exact witness
and use its active constraints to split the strict-clique residual.  The
enemy/circuit branches, the global pair target, and the half-weight nonblind
coexistence residual remain open.

## 2026-08-30 (sixty-seventh entry): the total four-block inverse seesaw

`Gtz/Wave/FourTotalBlockInverseBalance.lean`, full
`lake build Gtz Gtz.Audit` green at 10,505 jobs.  All eight pins show exactly
`[propext, Classical.choice, Quot.sound]`.

- [K] `fourBlock_member_invReading_eq_one`: if `B = S_F-I` is invertible and
  erasing any member `i` makes the determinant zero, then

      g_i^T B^{-1} g_i = 1.

  This is the exact determinant downdate, with no positivity or tie hypothesis.
- [K] `trace_inv_fourBlock_eq_one`: when `|F|=4`, the four unit-shell
  readings and `S_F=B+I` force `tr(B^{-1})=1`.
- [K] `sum_compl_weight_mul_fourBlock_invReading_sub_one_eq_zero`: Parseval
  contracted against `B^{-1}` then removes the four inside atoms exactly:

      sum_{x in F^c} t_x (g_x^T B^{-1} g_x - 1) = 0.

- [K] At `(6,3)`, `two_compl_fourBlock_invReading_balance` is the resulting
  two-term identity, and
  `two_compl_fourBlock_invReading_product_nonpos` is its pointwise seesaw:

      (q_x - 1)(q_y - 1) <= 0.

  This is not a uniform average over candidate triples; the complement has
  exactly two atoms and the equality forces them to opposite sides of one
  inverse unit shell.
- [K] `fourBlock_erase_gapDet_eq_zero_of_isTie` and
  `two_compl_fourBlock_invReading_product_nonpos_of_isTie` discharge all four
  determinant-zero hypotheses from weak domination plus the tie ledger.
- [K] `posDef_fourSetGap_of_primitive_fourFanPair` supplies `B > 0` on the
  primitive fan path: two distinct dominated completions of one positive pair
  form a positive-definite four-set.

Falsification instrument (MEASURED only):
`scratchpad/strict_tetra_block_search.py` parameterizes every weighted
`(6,3)` Parseval design by whitening arbitrary atoms and imposes the four block
equalities, the twenty no-strict inequalities, internal strict pairs,
heaviness, weight floors and numerical primitivity.  Forty-eight restarts plus
an SLSQP max-min polish found no feasible primitive point.  The stable escape
has a nonparallel named complement pair (normalized wedge about `0.755`) but a
different pair becomes parallel to machine precision (`7.8e-16`); another
near-boundary run traded a minimum wedge `9.26e-5` against a positive triple
eigenvalue `3.33e-5` and a weight at the `0.002` floor.  Therefore “the named
complement pair is parallel” is the wrong label-specific target, while “some
pair becomes parallel” remains supported.  No numerical infeasibility is
recorded as a theorem or exact refutation.

Next action: use the seesaw atom with `q_x <= 1`.  Test the exact max statement

    q_x < 1  ->  some triple {x,i,j}, i,j in F, dominates strictly

over the full normalized four-unit-vector chart, with all six individual
triple refusals retained.  If it survives, its contrapositive gives `q_x >= 1`
at a tie, the seesaw forces `q_x=q_y=1`, and the residual moves to the equality
  shell.  The equality shell is where every measured solution develops a
  parallel pair.  If the max statement fails, retain the witness and identify
  which individual refusal is missing; do not replace the maximum by a uniform
  average.  The global final theorem remains open.

## 2026-08-30 (sixty-eighth entry): both outside atoms are load-bearing

`Gtz/Wave/FourBlockOutsideReadingDichotomy.lean`, full
`lake build Gtz Gtz.Audit` green at 10,506 jobs.  All eight pins show exactly
`[propext, Classical.choice, Quot.sound]`.

- [K] `two_compl_fourBlock_invReading_lt_one_iff_one_lt_of_isTie` sharpens the
  seesaw to the strict alternative

      q_x < 1  iff  1 < q_y.

  `two_compl_fourBlock_invReading_eq_one_iff_of_isTie` gives the equality
  alternative `q_x=1 iff q_y=1`.  Both use the exact two-term weighted balance
  and strict positivity of both weights.
- [K, exact closed door] The proposed one-outside-atom jaw is false.
  `tetraJawOutsideAtom = (3/2,0,0)` sits against the regular tetrahedral block
  `B=3I`; it has leverage `9/4`, is nonparallel to every tetrahedral atom, and
  has inverse block reading `q=3/4<1`.  Nevertheless
  `tetraJawOutsideAtom_exchange_gapDet_neg` computes all six exchange
  determinants exactly: four equal `-3/4` and two equal `-39/4`.
  `tetraJawOutsideAtom_no_posDef_exchange` records that none of the six
  exchange triples is positive definite.  No floating sign or optimizer is
  involved.

The correction is structural: `q_x<1` cannot be killed from `x` and the four
block atoms.  At an actual design it comes paired with `q_y>1`, and Parseval
couples the two vectors as a matrix, not merely through their scalar readings.
Any valid jaw must use both outside atoms and individual refusals from both
six-triple exchange families.

Next action: build the full two-outside normalized chart.  With
`u_i=B^{-1/2}g_i`, `z=B^{-1/2}g_x`, `w=B^{-1/2}g_y`, the four block vectors are
unit and Parseval becomes one exact symmetric-matrix identity involving all
six vectors and their weights.  Falsify the two-sided max statement

    q_x < 1 < q_y  ->
      some triple through x OR some triple through y is positive definite

while retaining all twelve individual exchange refusals.  If it survives on
the full feasible set, mechanize the matrix identity first and extract a
nonnegative multiplier over the twelve constraints; if it fails, certify the
witness and split by its active pair.  The equality branch `q_x=q_y=1` and the
global final theorem remain open.

## 2026-08-30 (sixty-ninth entry): the heavy-outside exchange is one scalar

`Gtz/Wave/HeavyOutsideExchangeDeterminant.lean`, full
`lake build Gtz Gtz.Audit` green at 10,507 jobs.  All eight pins show exactly
`[propext, Classical.choice, Quot.sound]`.

- [K] `det_one_add_atomMatrix_sub_two_general` is the full polynomial identity
  for `I+yy^T-uu^T-vv^T`.  Under the two unit-shell hypotheses it collapses to
  `det_one_add_atomMatrix_sub_two_unit`:

      det(I+yy^T-uu^T-vv^T)
        = (u.v) (2 (u.y)(v.y) - (1+y.y)(u.v)).

- [K] `det_one_add_atomMatrix_sub_one` and its unit corollary show

      det(I+yy^T-uu^T) = (u.y)^2

  when `u` is unit.
- [K] `posDef_one_add_atomMatrix` and
  `posDef_one_add_atomMatrix_sub_one_unit` make the inertia control explicit:
  if `u.y != 0`, the first downdate is positive definite.
- [K] `posDef_one_add_atomMatrix_sub_two_unit_iff_det_pos` therefore proves
  that the final exchange is positive definite exactly when its determinant
  is positive.  `posDef_one_add_atomMatrix_sub_two_unit_iff_scalar_pos` removes
  the determinant as well.  The remaining jaw is a finite maximum of six
  explicit scalars, not an eigenvalue problem.

Measured falsification/selection data:

- `scratchpad/strict_tetra_two_outside_chart.py` parameterizes the entire
  total-four-block stratum with Parseval exact by construction.  It uses four
  unit vectors, the minimum eigenvalue of their weighted frame operator, and
  an `O(2)` factorization of the rank-two outside residual.  At imposed gap
  `q_x <= .99 < 1.01 <= q_y`, forty starts found no feasible primitive tie.
  The best point has loss `3.95e-5`, `q=(.9900068,1.0398985)`, a positive
  exchange eigenvalue `3.26e-4`, and a minimum pair wedge `9.78e-6`.
  The `q_y>1` atom is nearly antiparallel to one block atom; the three largest
  violations are precisely exchanges through `y`.
- A separate 227,741-point full-direction scan of four unit vectors with
  `sum uu^T-I>0` found no counterexample to the corrected heavy-outside jaw.
  Its best maximum exchange eigenvalue is still positive (`9.74e-4`) and is
  approached only at `q_y=1.003742` and normalized wedge `9.63e-7` from one
  block atom.  These are [M] readings, not a proof.

Next action: prove the now-pure pair-selection theorem.  For four unit vectors
`u_i` with `sum_i u_i u_i^T-I > 0` and a vector `y` with `1 < y.y`, show that
some pair `i != j` satisfies

    0 < (u_i.u_j)
      * (2 (u_i.y)(u_j.y) - (1+y.y)(u_i.u_j)).

The scalar criterion then gives a strict exchange.  Search first for an
existing rank-two/sphere-dichotomy selector with this exact conclusion; if
none exists, derive the nonnegative pair multiplier from the one-dimensional
kernel of the `3x4` unit Gram matrix.  Boundary equality must be kept: the
measured infimum occurs at `y.y -> 1` or `y` parallel to one block vector.
Once this selector lands, the strict seesaw branch is impossible at a
primitive tie and only `q_x=q_y=1` remains.  The global theorem is still open.

## 2026-08-30 (seventieth entry): the oriented heavy-outside selector is kernel

`Gtz/Wave/PositiveKernelZMatrixFour.lean`, full
`lake build Gtz Gtz.Audit` green at 10,508 jobs.  Both pins show exactly
`[propext, Classical.choice, Quot.sound]`.

- [K] `posSemidef_fin_four_of_offDiag_nonpos_of_pos_kernel`: a symmetric
  `4x4` matrix with nonpositive off-diagonal entries and a strictly positive
  null vector is PSD.  The proof is the explicit six-square identity

      (prod_i a_i) x^T Q x
        = sum_{i<j} (-Q_ij) (prod_{k notin {i,j}} a_k)
            (a_j x_i - a_i x_j)^2.

  No spectral theorem, graph library or division is used.
- [K] `exists_heavyOutside_scalar_pos_of_oriented_four`: let four spanning
  vectors carry a strictly positive dependency and have all six pairings
  negative.  If `z.z>1/2`, then some pair satisfies

      0 < (u_i.u_j) (2 (u_i.z)(u_j.z) - u_i.u_j).

  The proof is a true six-way maximum.  If every scalar were nonpositive, the
  matrix `atomGram u - 2 read(z) read(z)^T` would be a positive-kernel
  Z-matrix and hence PSD.  Reading it at any coefficient representation of
  `z` gives `z.z - 2(z.z)^2 >= 0`, contradicting `z.z>1/2`.

This theorem is exactly the normalized `q_y>1` jaw: putting
`z=y/sqrt(1+q_y)` converts `q_y>1` to `z.z>1/2`, and the scalar differs from
the landed exchange determinant only by the positive factor `1+q_y`.

Orientation evidence [M]: in 100,000 random four-unit frames with
`sum uu^T-I>0`, switching each vector by the sign of the unique dependency
makes all six pairings strictly negative; no exception appeared.  The hand
mechanism is exact: the Gram shift is hollow, each `3x3` principal determinant
is negative, so every triangle edge product is negative; a signed `K4` whose
four triangle products are negative is antibalanced.  The switched Gram is PSD
and singular with all off-diagonals negative, so its null vector has one strict
sign.

Next action: mechanize that orientation producer for the actual inverse-
normalized four-block.  The shortest route is:

1. prove `I-R>0` from `R>0` and `tr R=1`;
2. use the four erase-one tight triples to show every `3x3` principal hollow
   Gram determinant is negative;
3. switch relative to label `0` (scale the other vectors by the negative
   `0i` pairings), making all six pairings negative without a sign function;
4. obtain the strictly positive dependency of the switched PSD rank-three Gram;
5. feed the result to `exists_heavyOutside_scalar_pos_of_oriented_four` and
   `posDef_one_add_atomMatrix_sub_two_unit_iff_scalar_pos`.

That composition will rule out `q_x<1<q_y` at a primitive tie and leave only
the equality shell `q_x=q_y=1`.  The global theorem remains open.

## 2026-08-30 (seventy-first entry): the strict four-block seesaw is empty

`Gtz/Wave/FourBlockOrientation.lean`, full
`lake build Gtz Gtz.Audit` green at 10,509 jobs.  All seven pins show exactly
`[propext, Classical.choice, Quot.sound]`.

- [K] `posDef_one_sub_of_posDef_trace_one_fin_three` consumes the landed
  rank-three trace complement: `R > 0` and `tr R = 1` imply `I-R > 0`.
  `one_lt_inverseForm_of_posDef_trace_one_of_unit` combines this with inverse
  Cauchy--Schwarz, so every unit vector obeys `1 < u^T R^-1 u`.
- [K] `fourUnit_triangle_pairing_products_neg`: if four unit vectors have
  `R = sum uu^T-I > 0`, every erase-one determinant is negative, hence each
  of the four triangle pairing products is negative.  The explicit switch
  `orientedFour` therefore makes all six pairings strictly negative.
- [K] `exists_pos_dependency_of_isPairwiseObtuse_fin_four`: four pairwise
  obtuse vectors in rank three have a strictly positive vanishing relation.
  Gordan gives a nonnegative balance or a common negative probe; the probe
  contradicts the sharp `4 <= 3` obtuse bound, and dotting the balance with a
  zero-coefficient atom makes every coefficient strict.
- [K] `exists_heavyOutside_exchangeScalar_pos_of_unit_totalGap_posDef` and
  `exists_posDef_exchange_of_unit_totalGap_posDef_of_heavy`: for every
  outside vector `y` with `y.y>1`, some one of the six pairs satisfies

      (u_i.u_j) [2 (u_i.y)(u_j.y) - (1+y.y)(u_i.u_j)] > 0,

  equivalently `I+yy^T-u_i u_i^T-u_j u_j^T > 0`.  This is a true six-way
  maximum, not an average.
- [K] `exists_posDef_exchange_of_fourBlock_inverseShell` pulls the selector
  through an arbitrary congruence whitener.  If a positive four-block has all
  four members on its inverse unit shell, every outside atom strictly above
  the shell produces a strict two-for-one exchange in the original frame.
- [K] `fourBlock_outside_invReading_le_one_of_isTie` enumerates the block,
  identifies that exchange with a card-three subset, and contradicts the tie.
  `two_compl_fourBlock_invReading_eq_one_of_isTie` combines the resulting two
  upper bounds with the exact two-weight balance: both outside readings are
  exactly one.

Closed door, now as a theorem: the measured strict branch
`q_x < 1 < q_y` cannot occur at a tight positive four-block of a `(6,3)` tie.
The one-atom tetrahedral counterexample remains valid off the design coupling;
the missing ingredient was the heavy partner selected through the whole
four-vector circuit.

Next action: classify the equality case `q_x=q_y=1`.  Revisit the proof of
`exists_heavyOutside_scalar_pos_of_oriented_four` at outside energy exactly
`1/2`: refusal of all six exchanges makes the Z-matrix defect PSD with zero
quadratic energy.  Its zero-edge graph must disconnect; translate that
disconnection back into a parallel pair (or a smaller named partition
residual).  On the primitive four-fan path this is the only remaining branch.
The enemy/circuit branches, the global pair target, and the final theorem
remain open.

## 2026-08-30 (seventy-second entry): equality grows the dominator support

`Gtz/Wave/PositiveKernelZMatrixRigidity.lean`, full
`lake build Gtz Gtz.Audit` green at 10,510 jobs.  All eight pins show exactly
`[propext, Classical.choice, Quot.sound]`.

- [K] `kernel_eq_smul_of_offDiag_neg_of_pos_kernel_fin_four`: a symmetric
  `4x4` matrix with a strictly positive kernel and all six off-diagonal
  entries strictly negative has exactly one kernel line.  The proof reads the
  landed six-square Laplacian identity at equality and obtains the three
  ratio equations against label zero; no spectrum or graph theorem is used.
- [K] `exists_zero_heavyOutside_scalar_of_oriented_four_halfEnergy`: at
  outside energy exactly `1/2`, six nonpositive oriented exchange scalars
  cannot all be strict.  Otherwise the selector defect is an irreducible PSD
  Z-matrix.  A coefficient representation of the outside vector is a second
  kernel vector, hence proportional to the positive circuit and represents
  zero, contradicting its half energy.
- [K] `exists_zero_exchangeScalar_of_unit_totalGap_posDef_unitOutside` and
  `exists_posSemidef_exchange_of_unit_totalGap_posDef_unitOutside`: on the
  actual unit shell, some full scalar

      p_ij [2 r_i r_j - (1 + y.y) p_ij]

  is zero.  The first downdate is positive definite, the second rank-one
  reading is exactly one, and the selected exchange is positive semidefinite
  and singular.
- [K] `exists_posSemidef_exchange_of_fourBlock_inverseShell_unitOutside`
  pulls this equality through an arbitrary positive four-block.  It assumes
  only the four inverse-shell equalities, the outside equality, and strict
  refusal of every exchange.
- [K] `fourBlockExchangeSet_gap_eq` identifies the matrix with the actual
  card-three subset obtained by deleting two block labels and inserting the
  outside label.
- [K]
  `fourBlock_outside_exists_exchange_dominator_of_isTie_of_invReading_eq_one`:
  at a tie, every outside atom on the inverse unit shell belongs to a new weak
  exchange dominator with two block atoms.
- [K] `two_compl_fourBlock_exists_exchange_dominators_of_isTie`: both
  complement atoms of a tight positive four-block produce such weak exchange
  dominators.  Thus the equality shell contains the four erase-one
  dominators of the block plus at least one crossing dominator through each
  outside atom.

The equality branch is therefore no longer an analytic or scalar residual.
Its remaining content is a finite weak-dominator incidence problem.  On the
primitive four-fan sharp path the four block pairs are strict, and either
crossing exchange chooses an internal pair already carried by its two
erase-one block dominators, producing a strict pair with three dominated
completions.

Next action: land that three-completion extraction, then combine
`inv_cross_reading_product_lt_neg_one` with the exact weighted complement row
for its sole fourth completion.  Falsify first whether those identities force
the fourth completion to dominate or force a parallel pair; retain the active
equality pattern if not.  The enemy/circuit branches, global pair target, and
final theorem remain open.

## 2026-08-30 (seventy-third entry): equality names a strict pair with three dominators

`Gtz/Wave/FourBlockEqualityIncidence.lean`, full
`lake build Gtz Gtz.Audit` green at 10,511 jobs.  Both pins show exactly
`[propext, Classical.choice, Quot.sound]`.

- [K] `exists_strictPair_three_dominators_of_fourBlock_equality`: a crossing
  equality exchange through an outside atom selects a two-atom subset `P` of
  the block.  The exchange itself dominates, and the two erase-one block
  triples obtained by deleting the two labels in `F \ P` also dominate.
  These are three distinct triples, so `P` lies in at least three members of
  `dominatingFamily D 3`.  Under strict internal minors the selected pair is
  strict.
- [K] `exists_strictPair_three_dominators_of_two_compl_fourBlock` discharges
  the outside-shell equality from entry seventy-one and returns such a strict
  pair directly from the total four-block hypotheses.  This is exactly the
  incidence input of `inv_cross_reading_product_lt_neg_one`; no support law is
  assumed.

Falsification instrument [M]:
`scratchpad/four_block_equality_fourth_test.py`, over the exact-Parseval
four-unit chart of `strict_tetra_two_outside_chart.py`.  It imposes
`q_0=q_1=1`, all twenty no-strict constraints, a chosen PSD crossing exchange,
all fifteen strict pair floors, heaviness, positive weights and numerical
primitivity, while forcing the sole fourth completion of the chosen pair to
have negative determinant.

- Four starts over every internal pair found the active pair `(2,4)` with
  loss `1.79e-5`: the missing determinant is already `-0.2789`, while the
  only positive triple eigenvalue is `1.29e-4` and one block weight is
  `4.10e-4`.
- Warm polishing with floors near zero reaches loss `1.38e-8`, missing
  determinant `-0.27789`, largest forbidden eigenvalue `3.29e-6`, and light
  block weight `1.21e-5`.  The simultaneous primitivity escape is the pair
  `(outside 0, block 5)`, whose normalized wedge is `5.26e-5`.

No exact feasible point was found, so this is not a counterexample.  It does
show that “three dominated completions force the fourth” has no uniform
interior margin on this chart: a strong fourth enemy survives all the way to
the joint one-light/parallel boundary.  Any proof using the inverse-cross and
weighted-row identities must price that boundary rather than merely average
the four completions.

Next action: identify the exact boundary object of the `(2,4)` chamber and
compose the landed light-atom/merge exclusions with the incidence theorem.
The measured active data say which labels to normalize: block atom `2` loses
weight and outside atom `0` merges with block atom `5`.  Derive the first
nonzero correction after the merge; a positive correction kills the fourth
enemy wedge, while a zero correction gives an exact lower-rank residual.
The enemy/circuit branches, global pair target, and final theorem remain open.

## 2026-08-30 (seventy-fourth entry): an isolated equality vertex is a parallel pair

`Gtz/Wave/FourBlockEqualityPartition.lean`, full
`lake build Gtz Gtz.Audit` green at 10,512 jobs.  All five pins show exactly
`[propext, Classical.choice, Quot.sound]`.

- [K] `heavyOutsideDefect_mulVec_dependency` and
  `unitOutsideDefect_mulVec_dependency`: every coefficient dependency of the
  four block atoms is a kernel vector of the normalized selector defect, both
  at half energy and on the actual unit outside shell.
- [K] `diag_eq_zero_of_posKernel_of_isolated`: if a matrix has a strictly
  positive kernel vector and one off-diagonally isolated row, its diagonal
  entry is zero.  This uses only the corresponding kernel equation.
- [K] `eq_two_reading_smul_of_unit_of_halfEnergy` and
  `eq_reading_smul_of_unit_of_unitEnergy`: the zero diagonal is equality in
  Cauchy--Schwarz, hence the unit block atom is exactly a scalar multiple of
  the outside atom.
- [K] `atom_eq_smul_outside_of_isolated_heavyOutsideDefect` and
  `atom_eq_reading_smul_outside_of_isolated_unitOutsideDefect`: the isolated
  (`1+3`) equality-graph branch therefore contains an actual parallel pair.
  It is impossible on the primitive path.

The equality graph has not yet been exhausted in kernel: a disconnected graph
on four labels can still have a genuine `2+2` cut.  The exact-Parseval chamber
measurement was refined before this landing: the near-boundary escape has TWO
simultaneous merges, not one.  In the normalized Gram data outside atom `0`
approaches the negative of block atom `5`, outside atom `1` approaches block
atom `4`, and block atom `2` loses its weight.  This is [M], not an exact
counterexample.

Next action: land the exact four-label graph exhaustion.  The six-square
positive-kernel identity says a strict defect edge equates the normalized
coordinates of any two kernel vectors.  A second, nonproportional kernel
therefore forces either an isolated row (now killed by primitivity) or one of
the three explicit `2+2` zero cuts.  Then combine the two outside defects and
Parseval on that sole cut residual.  The enemy/circuit branches, global pair
target, and final theorem remain open.

## 2026-08-30 (seventy-fifth entry): equality is an explicit `2+2` cut

`Gtz/Wave/FourBlockEqualityPartition.lean`, full
`lake build Gtz Gtz.Audit` green at 10,512 jobs.  All seven new pins show
exactly `[propext, Classical.choice, Quot.sound]`.

- [K] `posKernelZMatrix_scaled_energy_eq_fin_four` exports the six-square
  identity previously buried inside the PSD proof.  It is an exact equality
  for every symmetric `4x4` matrix with a kernel vector; no sign hypothesis is
  needed.
- [K] `kernel_ratio_eq_of_offDiag_neg_of_pos_kernel_fin_four`: on each strict
  negative edge of a Z-matrix, any two kernel vectors have equal normalized
  coordinates `probe_i/kernel_i = probe_j/kernel_j`.
- [K] `finFour_value_constant_of_no_isolated_no_twoCut` is the complete
  four-vertex graph fact.  If every vertex has an edge and every `2+2` cut is
  crossed, every edge-flat scalar function is constant.
- [K] `kernel_eq_smul_of_no_isolated_no_twoCut_fin_four` combines those two
  statements: absent an isolated row and a `2+2` zero cut, the kernel is one
  line.
- [K] `fourKernelDisconnected_of_not_kernel_smul`: contrapositively, a second
  kernel direction forces either an isolated row or one of the three explicit
  `2+2` zero cuts.
- [K] `unitOutsideDefect_mulVec_representation`: a coefficient representation
  of the unit outside vector is that second kernel direction directly; no PSD
  square-root argument is needed.
- [K] `unitOutsideDefect_disconnected` and
  `unitOutsideDefect_parallel_or_twoCut`: the actual selector equality graph
  therefore contains an atom parallel to the outside vector, or lies on one
  of exactly three named `2+2` cuts.  On a primitive design only the cuts
  survive.

This is a strict reduction, not a reformulation: the previous equality shell
allowed an arbitrary subset of six zero exchange scalars; it now has only
three finite partition patterns.  The old three-type, active-count and
shared-private lanes were re-audited against the current tree.  Their wiring
has improved (the corner chain and capped compactness transcription are
landed), but their live hypotheses remain broad.  The present four-fan lane is
the unique one beginning with the unconditional `1/25` pair and removing a
literal branch of every primitive tie's enemy/circuit/fan trichotomy.

Next action: interpret a `2+2` cut geometrically.  Orthogonally project the
four block atoms away from the unit outside vector.  Cross-cut defect zeros
are exactly cross-group orthogonality; unless one projected atom vanishes
(already a parallel pair), the outside vector lies simultaneously in the two
pair planes.  Then compare the partitions selected by the TWO outside atoms:
the same partition should force the outside pair parallel, leaving only the
finite distinct-partition residual.  The enemy/circuit branches, global pair
target, and final theorem remain open.

## 2026-08-30 (seventy-sixth entry): the two outside cuts are distinct circuit diagonals

`Gtz/Wave/FourBlockEqualityPartition.lean`, full
`lake build Gtz Gtz.Audit` green at 10,512 jobs.  All seven added pins show
exactly `[propext, Classical.choice, Quot.sound]`.

- [K] `unitOutsideShadow_dot_outside` and
  `unitOutsideShadow_pairing`: after projecting a block atom away from a unit
  outside vector, its cross pairing is exactly the selector-defect entry.
  `tripleBracket_unitOutsideShadow` records that the projection does not
  change the pair plane through the outside vector.
- [K] `parallel_or_pairBrackets_zero_of_unitOutsideDefect_cut`: a zero
  cross-block in one `2+2` cut has a frame-free geometric reading.  Either one
  pole shadow vanishes (the block atom is parallel to the outside atom), or
  the outside vector belongs to both opposite pair planes.
- [K] `unitOutsideDefect_parallel_or_pairPlanes` combines the graph
  exhaustion with that reading.  The raw four-entry zero cut is replaced by
  one of the three explicit pair-plane partitions.
- [K] `false_of_two_outside_same_pairPlanes`: two pairwise-independent outside
  vectors cannot inhabit the same two opposite pair planes when the four-atom
  total gap is positive definite.  Their cross normal would be a nonzero
  common normal of all four block atoms, on which the positive gap has the
  impossible value `-|n|^2`.
- [K] `two_unitOutsideDefects_distinct_pairPlanes`: under pair independence,
  the two selector defects must therefore choose DIFFERENT partitions.  The
  nine Cartesian cases collapse to six ordered cases; the three diagonal
  cases are impossible.
- [K] `partialDependency_eq_smul_outside_of_pairPlanes`: the intersection line
  is not abstract.  If

      alpha*a + beta*b + gamma*c + delta*d = 0,

  then any nonzero outside vector in the `{a,b}|{c,d}` pair planes satisfies

      alpha*a + beta*b = ratio * outside.

  Thus each surviving outside direction is exactly a circuit diagonal of the
  four block atoms.

This removes another continuous choice from the primitive four-fan equality
shell.  Its local normalized geometry is now six finite assignments of the
two outside atoms to two distinct circuit diagonals, with only two scalar
proportionality factors left.  No averaging, KKT hypothesis or limit argument
enters these statements.

Next action: wire the result through the actual orientation used by the
four-block selector.  The positive dependency belongs to `orientedFour`,
whose nonzero label scales do not preserve unit norms.  Generalize the
isolated Cauchy equality to arbitrary block norms, prove the oriented defect
off-diagonal entries are nonpositive from the six exchange refusals, and
transport the pair-plane brackets back through the nonzero scales.  Then use
Parseval on the two explicit circuit diagonals.  The enemy/circuit branches,
global pair target, and final theorem remain open.

## 2026-08-30 (seventy-seventh entry): the actual oriented shell has six cases

`Gtz/Wave/FourBlockEqualityOriented.lean`, full
`lake build Gtz Gtz.Audit` green at 10,513 jobs.  All five pins show exactly
`[propext, Classical.choice, Quot.sound]`.

- [K] `eq_reading_smul_of_unitEnergy_general` removes the accidental unit-norm
  hypothesis on the block vector in the isolated Cauchy equality.
  `atom_eq_reading_smul_outside_of_isolated_unitOutsideDefect_general` and
  `unitOutsideDefect_parallel_or_pairPlanes_general` consequently apply to
  the non-unit canonical orientation.
- [K] `orientedFour_unitOutside_exchangeScalar_eq`: the unit-shell exchange
  scalar transforms by the square of the two nonzero orientation scales.
- [K]
  `orientedFour_unitOutsideDefect_offDiag_nonpos_of_refusal`: refusing all six
  exchanges makes the selector defect of `orientedFour` a genuine Z-matrix.
  This is the missing semantic bridge from matrix refusal to the equality
  graph.
- [K] `orientedFour_parallel_or_pairPlanes_of_unitOutside_refusal`: the
  parallel/cut alternative transports back through the nonzero orientation
  scales.  Its public statement mentions only the ORIGINAL unit block atoms,
  the original outside atom, the positive block gap and the six scalar
  refusals.
- [K] `two_unitOutside_refusals_distinct_pairPlanes`: the public two-outside
  capstone.  Under pair independence, two unit outside atoms which both refuse
  all exchanges choose one of exactly six ordered DISTINCT circuit-diagonal
  patterns.  Dependency coefficients and orientation scales are fully
  eliminated from its interface.

Lane audit verdict [K/M/H as appropriate]: the old three-stratum route is now
wired and its compactness transcription exists, but it still asks for broad
analytic residuals (`EscapeSliverEmpty`, minimiser positivity, generic and
corner kills).  The active-count road still leaves the exact window `5..20`.
The direct shared-private assembly still has four large crux predicates with
no producers.  The present lane is therefore retained: it begins with an
unconditional quantitative pair at EVERY primitive tie and has reduced one
literal branch of its enemy/circuit/fan trichotomy to six finite algebraic
patterns.  It should be combined with the spike/merge library at the boundary,
not replaced by the older lanes.

Next action: pull `two_unitOutside_refusals_distinct_pairPlanes` through the
four-block congruence whitener to the actual design labels.  Congruence
preserves bracket zero and pair independence; tie refusal supplies the twelve
scalar hypotheses.  Then solve one canonical distinct-partition pattern with
the Parseval weights and transport the other five by relabeling.  The measured
escape (one block weight to zero and two simultaneous merges) is the required
negative control.  The enemy/circuit branches, global pair target, and final
theorem remain open.

## 2026-08-30 (seventy-eighth entry): the six cases reach an actual primitive tie

`Gtz/Wave/FourBlockEqualityCongruence.lean`, full
`lake build Gtz Gtz.Audit` green at 10,514 jobs.  All four pins show exactly
`[propext, Classical.choice, Quot.sound]`.

- [K] `tripleBracket_transpose_mulVec_eq_zero_iff`: bracket zero is invariant
  under an invertible common congruence.
- [K] `pairGramDet_pos_transpose_mulVec_of_pos`: strict pair independence is
  also preserved.  The proof uses injectivity of the transpose mulVec map and
  the exact zero-pair-Gram proportionality theorem.
- [K] `two_outside_fourBlock_inverseShell_distinct_pairPlanes`: the unit-shell
  six-case theorem now holds for an arbitrary positive four-block.  Its public
  interface uses only the raw block atoms, raw outside atoms, inverse-shell
  equalities, exchange refusals and raw pair independence.
- [K] `primitiveTie_fourBlock_distinct_pairPlanes`: every remaining hypothesis
  is discharged from an ACTUAL primitive `(6,3)` tie, a positive card-four
  subset, its four erase-one weak dominators, and the two complementary
  labels.  Thus the cluster is no longer only a free matrix leaf: a primitive
  tie carrying the four-block package lies in one of six explicit raw
  bracket-incidence patterns.

Falsification/inhabitation tests [M]:

- `strict_tetra_block_search.py`, 36 full-Parseval starts with positive weight,
  heavy, strict-block and numerical-primitivity floors: no primitive feasible
  point.  The best penalty is exactly the cost of one failed `0.001`
  primitivity floor.
- SLSQP enforces the four block eigenvalue equations to `1.7e-14` and all
  no-strict inequalities, but optimizes the minimum pair wedge only to
  `6.1e-16`.  One basin has atom `1 = atom 4` to printed precision; another
  has atom `0 = -atom 5`.  All six weights remain positive.  This supports,
  but does not prove, emptiness of the primitive package.
- [M, refuted] Parseval plus two distinct circuit-diagonal BRACKET patterns is
  not enough.  `circuit_diagonal_weight_scan.py` finds a well-conditioned
  positive solution on its first accepted random block, with minimum weight
  `0.0161`.  It has strict triples with least-eigenvalue margins
  `0.1068, 0.0304, 0.0208, 0.0175, ...`.  Therefore any bracket-only or
  Parseval-only kill is false; the full twelve tie refusals are load-bearing.

The refuter identifies the information lost by the present capstone: a true
selector cut has four ZERO DEFECT entries, not merely two pair-plane bracket
zeros.  Under the raw congruence those are the inverse-metric equations

    g_iᵀ B⁻¹ g_j = (g_iᵀ B⁻¹ x)(g_jᵀ B⁻¹ x).

Next action: retain and transport these four equations for each outside atom.
The orientation scales multiply each defect entry by a nonzero factor, so its
zero locus transports exactly.  Package the actual primitive-tie conclusion
as two distinct inverse-metric `2+2` cuts, then attack one canonical cut pair
with the weighted Parseval row.  The bracket-only door is closed by the
positive refuter above.  The enemy/circuit branches, global pair target, and
final theorem remain open.

## 2026-08-30 (seventy-ninth entry): both outside atoms carry raw inverse cuts

`Gtz/Wave/FourBlockEqualityOriented.lean` and
`Gtz/Wave/FourBlockEqualityInverseCut.lean`, full
`lake build Gtz Gtz.Audit` green at 10,515 jobs.  All six added pins show
exactly `[propext, Classical.choice, Quot.sound]`.

- [K] `orientedFour_unitOutsideDefect_eq`: every selector-defect entry scales
  by the PRODUCT of the two nonzero orientation scales.  Its zero locus is
  therefore invariant, not merely its bracket consequence.
- [K] `orientedFour_parallel_or_twoCut_of_unitOutside_refusal`: the original
  unit block has a parallel block/outside pair or one of the three full
  four-equation selector cuts.
- [K] `inverseShellDefect` names the raw equation

      g_iᵀ B⁻¹ g_j - (g_iᵀ B⁻¹x)(g_jᵀ B⁻¹x).

  `unitOutsideDefect_congruence_eq_inverseShellDefect` proves it is exactly the
  normalized defect entry under the arbitrary four-block whitener.
- [K] `fourBlock_inverseShell_parallel_or_twoCut` pulls one complete cut to
  raw coordinates.
- [K] `primitiveTie_fourBlock_two_inverseCuts` discharges the shell and
  refusal hypotheses for BOTH complementary atoms of an actual primitive
  tie, and primitivity removes both parallel alternatives.  The result is two
  full raw inverse-metric cuts.

The local residual now retains all load-bearing equations.  The positive
Parseval refuter of entry seventy-eight satisfies the bracket incidences but
not these inverse-defect zeros, so it no longer lies in the theorem's
hypothesis set.

Hand result verified in Lean scratch [H -> compiling next]: for canonical
distinct cuts `A={0,1}|{2,3}` and `B={0,2}|{1,3}`, let `p,q` be the two block
shadows perpendicular to the first outside atom.  Reading Parseval in the
mixed `(p,q)` slot gives exactly

    t_B (outside_B·p)(outside_B·q) = 0.

Strict positivity of `t_B` makes one reading zero.  The second cut then puts
`outside_B` in two pair planes sharing one block atom; Cramer forces it
parallel to that atom.  The canonical cut pair is therefore impossible at a
primitive positive-weight design.  The proof uses no inequality or margin.

Next action: land the mixed Parseval identity and canonical `A/B` cut kill,
then transport the other five ordered distinct cut pairs by the two block
permutations `[0,1,3,2]`, `[0,2,3,1]` and by swapping the outside labels.  This
should close the primitive four-fan branch outright.  The enemy/circuit
branches, global pair target, and final theorem remain open.

## 2026-08-30 (eightieth entry): strict weight positivity kills the canonical cuts

`Gtz/Wave/FourBlockCutParseval.lean` plus the inverse-product layer of
`Gtz/Wave/FourBlockEqualityInverseCut.lean`, full
`lake build Gtz Gtz.Audit` green at 10,516 jobs.  All seven added pins show
exactly `[propext, Classical.choice, Quot.sound]`.

- [K] `inverseShell_cross_product_eq_of_cut`: each inverse-shell `2+2` cut has
  rank-one cross pairing block.  `inverseShell_all_opposite_products_eq_of_cutAB`
  shows two canonical distinct cuts equate all three opposite-edge products.
- [K] `otherOutside_mixed_reading_product_eq_zero_of_cut`: for cut
  `A={0,1}|{2,3}`, the two shadows of atoms `0` and `2` are orthogonal and every
  block summand vanishes in their mixed Parseval slot.  Exactly

      t_B (outside_B·shadow_0)(outside_B·shadow_2) = 0

  remains.
- [K] `eq_smul_middle_of_two_tripleBrackets_zero`: the Cramer intersection
  lemma.  Two independent pair planes sharing their middle vector have only
  that vector's line in common.
- [K] `tripleBracket_ne_zero_of_unit_fourBlock_posDef`: every three members of
  a unit positive four-block are independent.  The proof adds the PSD
  projector `I-u uᵀ` to the positive total gap.
- [K] `parallel_of_positive_otherWeight_of_cutAB`: a positive second outside
  weight makes one mixed reading zero; its distinct B-cut then pins that atom
  to a block line.  The canonical A/B cut pair therefore forces a parallel
  pair.  This spends `0 < t_B` exactly once and has no quantitative margin.

Exact boundary control [K/M]: at the regular tetrahedral block, the A and B
circuit diagonals satisfy all eight cut equations and all no-strict triple
conditions, but solving Parseval gives weights

    (1/4,1/4,1/4,1/4,0,0).

Thus the theorem is sharp and Wall 3 is consumed at precisely the correct
place.  The positive bracket-only refuter of entry seventy-eight is excluded
because it fails the cut equations.

Next action: land the A/C and B/C relabels and the six-case unit assembly,
then the already-compiling design consumer `false_of_primitiveTie_fourBlock`.
That theorem normalizes an actual primitive tie, transports Parseval and the
twelve exchange refusals, and calls the six-case assembly.  Once gated, the
primitive positive four-block package is empty and the four-fan branch can be
wired back to its sharp dual.  The enemy/circuit branches, global pair target,
and final theorem remain open.

## 2026-08-30 (eighty-first entry): the primitive total-four-block is empty

`Gtz/Wave/FourBlockCutRelabel.lean`, full
`lake build Gtz Gtz.Audit` green at 10,517 jobs.  All four pins show exactly
`[propext, Classical.choice, Quot.sound]`.

- [K] `parallel_of_positive_otherWeight_of_cutAC` and
  `parallel_of_positive_otherWeight_of_cutBC`: the two explicit block
  permutations `[0,1,3,2]` and `[0,2,3,1]` transport the canonical A/B jaw to
  the other unordered cut pairs.
- [K] `false_of_two_unitOutside_refusals_of_positive_moment`: all nine pairs of
  cuts are exhausted.  Three equal-cut cases contradict positive block
  spanning; the six ordered distinct cases are the AB/AC/BC jaws with the
  outside labels optionally swapped.  Pair independence kills every parallel
  conclusion.
- [K] `false_of_primitiveTie_fourBlock`: an ACTUAL primitive `(6,3)` tie cannot
  contain a card-four set `F` with

      subsetSum D F - I > 0
      and  Dominates D (F.erase label)  for every label in F.

  The proof constructs the arbitrary block whitener, transports all six atoms,
  derives the twelve scalar exchange refusals from the tie, transports pair
  independence from primitivity, and derives the exact normalized weighted
  moment from Parseval.  It then calls the unit six-case theorem.  There is no
  remaining local hypothesis or measured input.

This settles the inhabitation question raised by the external audit: the
primitive `hgap ∧ hall` package is EMPTY, now in kernel.  Its nonprimitive
inhabitants (uniform split tie and the numerical merge basins) are the exact
parallel alternatives excluded by the proof.

Next action: apply the theorem to the sharp dual of a primitive four-fan.  The
four fan triples in `D` flip to the four erase-one dominators of the outside
quadruple in `D*`; `PrimitiveFourFanSharpClique` supplies its strict internal
pairs and hence a positive four-set gap.  The already-compiling wrapper
`false_of_primitive_fourFan` composes these facts.  Once gated, the
enemy/circuit/fan microstructure loses its fan branch entirely.  The
enemy/circuit branches, global pair target, and final theorem remain open.

## 2026-08-30 (eighty-second entry): the primitive positive four-fan is empty

`Gtz/Wave/PrimitiveFourFanKill.lean`, full
`lake build Gtz Gtz.Audit` green at 10,518 jobs.  The audit pin for
`Gtz.false_of_primitive_fourFan` shows exactly
`[propext, Classical.choice, Quot.sound]`.

- [K] `false_of_primitive_fourFan`: let a primitive `(6,3)` tie carry a
  positive pair whose four genuine completions all dominate.  Choose a
  Naimark dual and sharp frame.  Complementary domination transports the four
  fan triples to all four erase-one dominators of the complementary sharp
  quadruple.  The primitive-fan reverse-Cauchy floor makes every internal
  sharp pair strict; two transported dominators and one such pair make the
  quadruple gap positive definite.  This is exactly the total four-block
  package killed by `false_of_primitiveTie_fourBlock`, hence contradiction.

This removes the four-fan branch of
`exists_oneTwentyFivePair_enemy_or_circuit_or_fourFan` in kernel.  It also
settles the external audit's inhabitation question: the nonprimitive split
tie is the exact control, while no primitive positive four-fan exists.

Falsification [M, closed door]: the tempting extension “a positive four-block
with three inverse-unit members and one heavy member, plus an arbitrary heavy
outside atom, always has a strict two-member exchange” is false even when the
three unit members are coplanar.  Random search found a block-gap floor
`0.3435` while the best of all six exchange least eigenvalues was `-0.4832`.
The actual circuit branch must therefore consume the exact weighted Parseval
moment and both outside atoms; free block geometry cannot kill it.

Next action: package the unconditional fan-free quantitative dichotomy.  At
every primitive tie there is a pair with minor at least `1/25` and a negative
completion, hence either an independent enemy or a dependent circuit.  Then
sharpen the circuit alternative using the primitive coplanar cap: its circuit
completion is unique and the other three completions are weak dominators.
The enemy branch should be routed into the coexistence overlap trichotomy; the
unique-circuit/three-dominator branch is the strictly smaller new residual.

## 2026-08-30 (eighty-third entry): every primitive tie has an enemy or a unique circuit three-fan

`Gtz/Wave/QuantitativePairTieDichotomy.lean`, full
`lake build Gtz Gtz.Audit` green at 10,519 jobs.  All three added pins show
exactly `[propext, Classical.choice, Quot.sound]`.

- [K] `not_fourFan_of_primitiveTie_positivePair` internalizes the Naimark-dual
  and sharp-frame choices: no positive pair at a primitive tie has all four
  completions dominating.
- [K] `eq_of_two_circuitCompletions_of_primitiveTie`: a pair at a primitive
  tie has at most one dependent completion.  Two distinct ones put the pair
  and both completions in the plane normal to the pair bracket, contradicting
  `card_coplanar_le_three_of_isPrimitiveDesign_of_isTie`.
- [K] `exists_oneTwentyFivePair_enemy_or_uniqueCircuit_threeFan`: every
  primitive `(6,3)` tie has labels `excluded, first, second` with

      1/6 <= t_excluded,      1/25 <= m(first,second),

  and exactly one of two configurations:

  1. an independent negative completion (an enemy); or
  2. a dependent negative completion `circuit`, unique in the pair plane,
     while each of the other three completions is independent and weakly
     dominates.

The proof does not assume either global minor family.  It spends the fan kill,
the primitive coplanar cap, the tie sign law, and the exact zero-determinant
domination criterion.  Thus the unconditional microstructure has only two
branches, not enemy/circuit/fan.

Next action: normalize the unique-circuit branch in its sharp dual.  The three
weak completions produce a positive four-block with three inverse-unit member
readings; the missing circuit removal has negative determinant and hence a
strictly heavy inverse reading.  Prove the exact partial-shell trace/Parseval
law

    sum_{x outside} t_x (q_x - 1) = (1-t_c) (q_c-1) > 0,

so at least one of the two outside atoms is strictly above the block shell.
This is the weight-normalized input absent from the refuted free exchange jaw.
Then test and prove the individual-refusal selector for this exact package.

## 2026-08-30 (eighty-second entry): the shared-pair cell has no interior point, and its collapse is the `K_4` matching corner

Two results of this turn.  The first is the second full audit of the Codex
modules (thirty modules, 184 theorems).  The second is the active-set
constrained solve of branch B that the K1 record asked for and that no lane
had done.

**The audit.**  No vacuity remains after the `DistinctTripleRefusal` repair.
Three theorems have empty content: the two seesaw statements at
`FourBlockOutsideReadingDichotomy.lean:33,55` and the total seesaw at
`FourTotalBlockInverseBalance.lean:214` have hypotheses that force the
equality they conclude.  `PositiveBalanceCoercivity` is vacuous at a singleton
active set.  The "recursion entry" docstrings of `SpikeFaceHalfShareExclusion`
overstate an `exists n i` whose two witnesses both depend on the floor.  The
abstract wedge lemma `false_of_positiveBalance_oneSidedRate_quadraticRefusals`
is scalar and does not match the `row : E ->L[R] R` form of the coercivity
module.  Forty theorems have no consumer.  The inhabitation question of the
four-block package is now closed by entry eighty-one.  The partial pair
progress `ComplementPairMinorFloor` (a complement pair with minor at least
`(t_e/(1-t_e))^2`, unconditional) is the only unconditional advance on the pair
family in the batch.

**The cell solve.**  Chart of fourteen parameters with the weak dominator
`W = {a,b,w}` built in exactly: `a` on the first axis, `b` in the pair plane,
`w` on the unit hyperboloid `w^T adj(P) w = m_ab` of the pair gap `P`.  The
weights come from the Parseval solve with the equality `sum t = 1`.  The
constraints are the hypotheses of the shared-pair Prop: all fifteen pair minors
at least `eps`, `det(S_E - 1) <= -eps` at `E = {a,b,e}`, `E` independent,
`e` reads the null probe, `2 t_e <= 1`, a weight floor and a leverage cap.  The
objective maximizes the minimum over all twenty triples of `-lambda_min`.  A
value zero would be a primitive tie with a failing independent triple.
Scripts `cell_active_set_solve.py`, `cell_active_set_k.py`, `cell_inspect.py`,
`cell_brackets.py` in the session scratchpad, 384 cores, SLSQP from
384 to 1536 random starts for each configuration.

- [M] No interior point.  With floor `0.01` and cap `50` the supremum is
  `-3e-6`, attained only with weights on the floor and leverages on the cap.
  Without the pair family the solver finds the nearly parallel non-primitive
  ties instead, as expected.
- [M] The margin does not depend on `eps`: at floor `0.06` the value is
  `-0.000832` for `eps = 1e-6, 1e-3, 1e-2, 3e-2`.  At the maximizer
  `det(S_E - 1) = -2.71` and every pair minor is at least `0.21`.  The failing
  triple is deeply failing.  The closest approach to the cell is far from the
  support-law locus.
- [M] THE PRODUCT LAW.  With `k` light atoms at floor `tau` and the other
  atoms at least `0.15`, the supremum is `-0.21 tau` (`k=1`), `-1.43 tau^2`
  (`k=2`), `-9.7 tau^3` (`k=3`), `-64 tau^4` (`k=4`), each verified at
  `tau = 0.02, 0.04, 0.08` with ratios `2.0, 4.0, 7.8, 15.8` per doubling.
  The constants grow by a factor of about `6.7` per light atom.  Each
  vanishing weight contributes one first-order factor.
- [M] THE MAXIMIZER IS THE `K_4` COLLAPSE.  At `k=4` the maximizer has three
  twin pairs of equal leverage: two heavy atoms `w, g` of weight `(1-4tau)/2`
  and leverage near `1.7`, two spikes `b, f` of share `0.60` to `0.64`, two
  moderate atoms `a, e` of leverage near `2.7`.  Ten triples are weak or
  within the margin, and four triples `{a,b,g}, {a,w,f}, {b,w,e}, {e,f,g}`
  have `lambda_min` near `-1` with brackets of order `tau^(3/2)`.  These four
  triples cover each atom exactly twice, so the limit configuration is the six
  pairwise intersections of four planes: the complete quadrilateral, which is
  the `K_4` graphic direction set of the chart lane.  The heavy pair is a
  perfect matching of `K_4`, the light four-cycle alternates spike and
  moderate.  The configuration has the involution `a <-> e, w <-> g`, which
  sends `W` to the weak triple `{b,e,g}` and fixes `E`.
- [M] The killing triple near the collapse is `{w, g, spike}`: the heavy
  matching plus one spike.  In the limit the heavy pair carries the full
  defect moment `(A_w + A_g)/2 = 1 - sigma (A_db + A_df)`, whose rank forces
  `sigma (1 + c) = 1` with `c = <d_b, d_f>`, and the Schur complement along
  the spike makes `{w, g, b}` strict iff `2 sigma (1 - c^2) < 1`, that is iff
  `sigma < 2/3`.  So the collapse sits at `sigma = 2/3`, `c = 1/2`, heavy
  leverage `5/3`: the one point where the killing triple loses its limit
  margin.  The measured spike shares `0.603, 0.611, 0.632, 0.641` at
  `tau = 0.1, 0.06, 0.03, 0.01` increase toward `2/3`.

Consequences.  Branch B has no inhabitant away from the faces in the box.
The recursion faces are not worse than first order per light atom.  The
`k=4` collapse is a fourth-order corner, and it is exactly the matching corner
of the `K_4` chart whose tie-freeness `DirectionChartIsTieFree kFourDirection`
is open in the tree.  The two open questions meet at one point.

- [K] `Gtz/Wave/TwoSpikeCollapse.lean`, full `lake build Gtz Gtz.Audit` green
  at 10,520 jobs, six pins exactly `[propext, Classical.choice, Quot.sound]`.
  `share_mul_one_add_abs_eq_one_of_twoAtom_defect`: the two-atom defect
  identity `(1/2)(A_w + A_g) = 1 - sigma (A_u + A_v)` forces
  `sigma (1 + |c|) = 1` (rank two on the left, the Gram bound of two unit
  vectors on the right).  `not_posDef_heavyPairSpikeGap_of_one_le` and
  `posDef_heavyPairSpikeGap_of_lt`: the heavy pair with one spike of
  leverage `L` is refused for every `L` when `1 <= 2 sigma (1 - c^2)`, and
  is positive definite above an explicit threshold when
  `2 sigma (1 - c^2) < 1`.  `collapse_threshold`: under the share relation
  with `0 <= c` the strict case is `sigma < 2/3`, and it is `1/2 < c`.
  `twoSpikeCollapse_dichotomy` composes the three at the actual triple gap
  `A_w + A_g + L A_u - 1`.  `not_posDef_moderate_twoSpikes_of_normal_reading_le`
  is the normal refusal of a moderate atom with two spikes.
- [M] The runs at floor `0.005` and `0.01` with cap `400` fell into other
  local optima (three heavy atoms, spike shares `0.55`).  The constants
  `2/3` and `1/2` come from the exact analysis above, and the clean runs at
  floors `0.1` to `0.03` approach them from below.

Next action: build the two-spike compactness lane on this module.  A sequence
of primitive ties with four vanishing weights, two spikes of unbounded
leverage and floored heavy weights has a limit of the two-atom defect shape.
The dichotomy then splits the limit: below share `2/3` the heavy pair with
one spike is strict at large leverage, which contradicts the tie after a
continuity step; at share `2/3` and above the moderate atoms must read the
spike normal above unit, which is the finite content left at this corner.
The `K_4` chart lane owns the same corner from the graphic side.  The global
pair family, interior branch B, and the final theorem remain open.

## 2026-08-30 (eighty-fourth entry): one missing four-block removal has an exact weighted balance

`Gtz/Wave/FourBlockPartialShellBalance.lean`, full
`lake build Gtz Gtz.Audit` green at 10,521 jobs.  All five pins show exactly
`[propext, Classical.choice, Quot.sound]`.

- [K] `fourBlock_member_invReading_eq_one_of_eraseGapDet_eq_zero`: the
  one-label determinant-downdate form of the inverse-shell law.
- [K] `trace_inv_fourBlock_eq_distinguishedReading`: in a card-four block with
  three tight removals, the inverse trace equals the fourth member's inverse
  reading `q_c`.
- [K] `sum_compl_weight_mul_partialShell_invReading_sub_one`: Parseval then
  gives the exact co-weighted identity

      sum_{x in F^c} t_x (q_x - 1) = (1-t_c)(q_c-1).

  Unlike the total-shell seesaw, the right side need not vanish.  This is an
  exact weight-normalized law, not an average bound.
- [K] `one_lt_distinguished_invReading_of_eraseGapDet_neg`: a negative missing
  removal is equivalent, in the needed direction, to `q_c > 1`.
- [K] `exists_compl_invReading_gt_one_of_partialShell`: strict positivity of
  the weights spends the preceding identity; a negative missing removal forces
  at least one of the two outside atoms strictly above the same inverse shell.

Scope correction [K/H]: the unique circuit of entry eighty-three transports
to a dependent complementary sharp triple, but its SHARP gap-determinant sign
is not free from domination duality.  Therefore the last theorem closes the
negative-missing-removal subbranch, not the whole circuit branch.  Any semantic
consumer must split on that sign or add the pair-family trichotomy; claiming
that sharp duality alone preserves this determinant sign would be false.

Next action: consume the ORIGINAL three-fan structure, where no sign transport
is needed.  `inv_cross_reading_product_lt_neg_one` already says the three weak
completions of the quantitative pair have Lorentz inverse-cross product below
`-1`.  Combine it with the exact pair-complement determinant row: the three
weak terms vanish, so the unique circuit alone pays the entire pair budget.
This yields an explicit weighted circuit-depth equality at a pair with
`m_ab >= 1/25`.  The resulting finite Lorentz/Parseval package is the next
strictly smaller circuit residual; the enemy branch routes separately to the
coexistence overlap reduction.

## 2026-08-30 (eighty-fifth entry): the unique circuit pays a quantitative debt and a strict Lorentz product

`Gtz/Wave/UniqueCircuitThreeFanBudget.lean`, full
`lake build Gtz Gtz.Audit` green at 10,522 jobs.  All seven added pins show
exactly `[propext, Classical.choice, Quot.sound]`.

- [K] `pairBudget_eq_weight_mul_circuitGapDet_of_threeFan`: the three weak
  fan completions have zero gap determinant at the tie, so the pair-complement
  row has exactly one nonzero term:

      pairBudget(a,b) = t_c * d_abc.

- [K] `pairGapDetDebt_eq_weight_mul_neg_circuitGapDet_of_threeFan`: in debt
  currency this is an exact positive identity, not the previous one-sided
  enemy budget.
- [K] `exists_threeFan_invCrossProduct_lt_neg_one`: the three non-circuit
  completions are named explicitly and now consume the formerly stranded
  theorem `inv_cross_reading_product_lt_neg_one`; their three inverse
  pair-metric cross readings have product strictly below `-1`.
- [K] `pairGapMinor_le_neg_tripleGapDet_of_dependent`: for two heavy atoms
  with positive pair minor and a dependent third atom,

      m_ab <= -d_abc.

  The proof is denominator-free.  With `W = det Gram(a,b)`, cleared Cramer
  numerators `U,V`, and the target plane quadratic `Q`, it proves
  `W^2 Q >= 0` from a `2x2` completed square whose leading minor is
  `m_ab + (l_b-1)` and determinant is `W*m_ab`; the vanishing Gram determinant
  then gives `d_abc + m_ab = -Q`.
- [K] `weight_mul_pairGapMinor_le_pairGapDetDebt_of_uniqueCircuit_threeFan`
  and
  `oneTwentyFive_mul_weight_le_pairGapDetDebt_of_uniqueCircuit_threeFan`:

      t_c * m_ab <= pairDebt(a,b),
      t_c / 25   <= pairDebt(a,b)

  at the forced quantitative pair.
- [K] `uniqueCircuit_threeFan_budget_and_invCrossProduct` packages the exact
  debt identity and strict Lorentz product for direct downstream use.

Falsification/geometry [M]: `scratchpad/unique_circuit_search.py` parameterizes
the circuit plane exactly, puts all three other completions exactly on the
weak Lorentz shell, solves the six Parseval weights linearly, and enforces all
twenty no-strict conditions.  Twenty-four starts at weight/pair floor `0.003`
and leverage cap `60` found no feasible interior point.  SLSQP polished the
best basin to maximum triple least eigenvalue `1.8e-10` but only by leaving a
weight at `0.002998`, retaining weight-sum error `2.67e-4`, and sending two pair
weights to `0.003, 0.0135`; another leverage reached `48.3`.  This is evidence
for a two-light-atom escape, not an emptiness proof and not a counterexample.

Next action: derive the Lorentz barycentric form of Parseval for the three fan
completions.  In the pair-plane chart each completion is `(p_i,z_i)` with
`z_i^2 = 1 + p_i^T A^-1 p_i`; setting `s_i=t_i z_i^2` gives

    sum s_i = 1,       sum s_i (A^-1/2 p_i / z_i) = 0.

Combine that exact positive barycenter with the strict inverse-product law and
the debt floor.  The numerical escape says the certificate must force a
second light atom (or a leverage blow-up), not a uniform margin.  That links
the circuit lane to the landed two-spike collapse rather than to the false
free four-block exchange jaw.  The independent-enemy branch remains the
coexistence frontier; the final theorem is still open.

## 2026-08-30 (eighty-fifth entry): the pair family drains to the same corner, and the `K_4` chart reaches it at third order

Three measurements with the active-set solver of entry eighty-two.  Scripts
`pair_fail_solve.py` and `k4_chart_solve.py` in the session scratchpad.

- [M] THE PAIR FAMILY.  Weak dominator built in, one designated pair with
  minor at most `-eps`, every pair non-parallel (`sin^2 >= delta`), all
  weights floored.  Without the non-parallel constraint the solver reaches
  exact ties whose failing pair has equal leverages: the parallel split ties,
  as expected.  With it, the supremum at floor `0.05` is `-0.000775` for the
  disjoint pair and `-0.000782` for the pair that shares an atom with the
  dominator, IDENTICAL for `delta = 0.01, 0.03, 0.1, 0.3`.  The parallel locus
  is not where the pair family is closest to failure.  The margin is stable
  in `eps` (`-0.00070` at `1e-3`, `-0.00141` at `0.1`) and scales as
  `-6.4e-5, -7.8e-4, -7.9e-3` at floors `0.02, 0.05, 0.1`.  The maximizer is
  again four light atoms, two of them spikes of share `0.61`, and the failing
  pair joins a moderate light atom to the dominant heavy atom.  So a failing
  pair at a near-tie is far from parallel, and the pair family and the
  shared-pair cell drain to the same four-light two-spike collapse.
- [M] THE `K_4` CHART.  Tie-freeness solve inside the graphic chart (masses
  and weights, brackets exactly zero, sixteen trees).  Supremum of the
  minimum tree refusal: `-0.000244, -0.001840, -0.012841` at floors
  `0.02, 0.04, 0.08`, ratios `7.5` and `7.0` per doubling: a cubic law
  `-28 tau^3`.  The maximizer assigns the three perfect matchings of `K_4`
  to the three roles: one matching heavy (weights `1/2 - 2 tau` each,
  leverage `1.74` to `2.0`), one matching spiking (share `0.64`, `0.63`,
  `0.61`), one matching moderate (share `0.06` to `0.21`).  Masses and
  weights are equal inside each matching, so the maximizer has the Klein
  four-group symmetry of `K_4`.
- [M] Comparison: the full-space margin at the same corner is `-64 tau^4`
  with brackets of order `tau^(3/2)`.  The chart reaches the corner one order
  less degenerately.  The four non-graphic directions supply the last order.

Consequence.  The singular point of the whole problem is one configuration
up to symmetry: the `K_4` matching corner at spike share `2/3`, spike angle
sixty degrees, heavy leverage `5/3`.  The `(5,3)` family boundary of the
branch A record ("two unit atoms + four zero weights"), the shared-pair
cell, the pair family and the `K_4` chart all reach it.  Everything else in
the boxes has margin.

Next action: the Klein-symmetric chart slice.  Under the symmetry the
sixteen trees fall into four orbits (the stars, and the paths whose middle
edge lies in each matching), and the chart has four free parameters (two
mass ratios and two weights).  Derive the four orbit gaps exactly, prove
tie-freeness of the symmetric slice by hand with its explicit margin, and
mechanize it.  It is the worst case of the chart by measurement, and the
exact local structure of the singular point.

## 2026-08-30 (eighty-sixth entry): circuit-plane weight is exactly Lorentz separation

`Gtz/Wave/CircuitThreeFanLorentzBalance.lean`, full
`lake build Gtz Gtz.Audit` green at 10,523 jobs.  All six added pins show
exactly `[propext, Classical.choice, Quot.sound]`.

- [K] `lorentzWeight_det_eq_zero_of_kernel`: three scalar kernel rows for a
  Lorentz Gram with diagonal `-1` force

      det (I + Q diag(t_1,t_2,t_3)) = 0.

  The proof uses the first row of the adjugate explicitly, so no spectral or
  invertibility hypothesis is hidden.
- [K] `lorentzWeight_excess_identity_of_kernel`: subtracting the boundary
  values `q_ij^2=1`, `q_12 q_13 q_23=-1` rewrites the missing weight as four
  exact excesses.
- [K] `sum_compl_weight_mul_normalReading_mul_reading`: polarized Parseval
  restricted to the complement of an arbitrary flat set.
- [K] `pairGap_inv_mulVec_crossProduct`: for a positive pair, the inverse pair
  gap sends the pair normal to its negative.
- [K] `circuitPlane_weight_eq_threeFan_lorentzExcess`: at the actual unique
  circuit three-fan, let `e,f,h` be the three weak completions and
  `q_ef,q_eh,q_fh` their inverse-pair cross readings.  Then

      t_a+t_b+t_c
        = (1-t_e)t_f t_h (q_fh^2-1)
        + (1-t_f)t_e t_h (q_eh^2-1)
        + (1-t_h)t_e t_f (q_ef^2-1)
        + 2 t_e t_f t_h (-q_ef q_eh q_fh-1).

  The producer is the actual design: the circuit plane kills the normal,
  Parseval supplies all three kernel rows, each weak dominator supplies the
  diagonal `-1`, and independence supplies a nonzero height.
- [K] `circuitPlane_threeFan_lorentzExcess_terms_pos`: all four summands on
  the right are STRICTLY positive at a primitive tie.  Pairwise reverse
  Cauchy gives `q_ij^2>1`; the landed three-factor theorem gives product
  `<-1`; strict weights price every coefficient.

Falsification/verification [M]: 1,349 randomly generated positive-weight
three-fan shells with exact Parseval solve were evaluated in the circuit-plane
gauge.  The determinant-kernel residual was at most `3.76e-16`, and the
expanded four-term identity residual at most `5.00e-16`.  The identity is
sharp at the nonprimitive boundary: zero circuit-plane weight forces all four
Lorentz excess terms to vanish.  The named corpus fixtures do not inhabit the
primitive unique-circuit hypotheses, so they are negative applicability
controls rather than equality tests.

This is the algebraic bridge to the measured escape.  If the three completion
weights stay floored while `t_a+t_b+t_c -> 0`, every `q_ij^2-1 -> 0` and
`-q_ef q_eh q_fh-1 -> 0`.  These are precisely the equality faces of reverse
Lorentz Cauchy, where completion atoms merge.  Thus a unique-circuit failure
sequence has only two options: another light completion weight, or an
inverse-metric merge/leverage degeneration.  No uniform margin is claimed.

Next action: quantify that last sentence.  Extract from the proof of
`one_lt_sq_inv_cross_reading` an exact gap-to-parallel formula, or a compact
separation lemma on a leverage/pair-wedge collar.  Combine it with the
four-term identity to force a second light atom unless a pair becomes parallel
in the limit; then feed the resulting two-light face into `TwoSpikeCollapse`.
The independent-enemy branch remains Target A's coexistence residual, and
`GtzWeighted 6 3` is not yet proved.

## 2026-08-30 (eighty-sixth entry): the Klein-symmetric `K_4` slice in closed form, and its theorem statement

The symmetric slice reproduces the chart supremum exactly (`-0.0002441`,
`-0.0018399`, `-0.0128407` at floors `0.02, 0.04, 0.08`; `-3.13e-5` at
`0.01`), so it is the worst case of the graphic chart by measurement.
Scripts `k4_symmetric.py`, `k4_slice_solve.py`, `k4_slice_rules.py`,
`k4_slice_starpoints.py` in the session scratchpad.

- [M] Vocabulary.  Matchings `H = {12, 34}`, `S = {13, 24}`, `M = {14, 23}`
  with conductances `kappa_X` and weights `w_X`, `w_H + w_S + w_M = 1/2`.
  Put `b_X = 1 - 2 w_X`, `a_X = 1 - w_X`.  In the character basis of the
  Klein group the reduced Laplacian is diagonal,
  `Lambda = diag(2(m_S+m_M), 2(m_H+m_M), 2(m_H+m_S))` with masses
  `m_X = w_X kappa_X`, and the six unwhitened atoms are `sqrt(kappa_X)` times
  `(0,1,±1)`, `(1,0,±1)`, `(1,±1,0)`: each matching is a reflected pair in a
  coordinate plane.  The sixteen trees fall into seven types: the star (one
  atom from each plane) and six paths `path(X;Y)` (the whole `Y` pair plus one
  `X` atom, third matching `Z`).
- [M] Closed forms, verified against the direct eigenvalue computation on
  20,000 random points with zero mismatches.  `path(X;Y)` is positive
  definite iff (i) `kappa_Y a_Y > w_Z kappa_Z`, (ii) `kappa_X b_X > 2 w_Z kappa_Z`,
  (iii) `(kappa_X b_X - 2 w_Z kappa_Z)(kappa_X b_X + 2 kappa_Y a_Y) > kappa_X^2`.
  The star is positive definite iff the matrix with diagonal
  `kappa_S b_S + kappa_M b_M, kappa_H b_H + kappa_M b_M, kappa_H b_H + kappa_S b_S`
  and off-diagonal entries `kappa_M, kappa_S, kappa_H` is positive definite.
  Every gap is LINEAR in `kappa` at fixed `w`, so each of the seven regions is
  a convex cone in the conductance orthant.
- [M] Two exact exclusions.  The two paths with a common end matching `Y`
  cannot both fail through (ii): multiplying the two failures gives
  `1 <= 2(w_X + w_Z)`, that is `w_Y <= 0`.  The two paths with a common middle
  `X` cannot both fail through (i): the product gives
  `(1/w_Y - 1)(1/w_Z - 1) <= 1` against `w_Y + w_Z <= 1/2`.
- [M] The theorem statement.  On 3,000,000 samples, all six paths fail at
  2355 points; the star is positive definite at every one of them, with
  minimum eigenvalue up to `5.3`.  At 2326 of them every path fails through
  (iii) with (i) and (ii) true; the remaining 29 have exactly one path that
  fails through (ii).  No single score on the end matching gives a selection
  rule (the best, the mass `w kappa`, fails at 382 of 40,000 points), so the
  proof is a case analysis, not a selector.
- [M] The corner mechanism.  With `H` heavy, `S` spiking, `M` moderate:
  `path(S;H)` fails iff `m_S > (m_H - m_M)/2` roughly, `path(H;S)` is positive
  iff `beta_H - 2 m_M` beats `2 m_H^2 w_S / m_S`, `path(M;S)` is positive iff
  `beta_M > 2 m_H`, and the star covers the gap between the last two.  The
  measured maximizer sits at the triple point of the star, `path(H;S)` and
  `path(M;S)`, which is the `-28 tau^3` law.

Next action: prove "all six paths fail implies the star is positive definite"
by hand.  The determinant failures bound every conductance ratio from above
in terms of the weights; the balanced region they leave is where the star's
diagonal `(b_Y + b_Z) kappa` beats its off-diagonal `kappa`.  Then mechanize
the slice theorem in the chart vocabulary.  It is the first exact
  tie-freeness at the singular point of the whole problem.

## 2026-08-30 (eighty-seventh entry): reverse Lorentz excess is exact parallel-residual energy

`Gtz/Wave/LorentzReverseCauchyGap.lean`, full
`lake build Gtz Gtz.Audit` green at 10,524 jobs.  All seven added pins show
exactly `[propext, Classical.choice, Quot.sound]`.

- [K] `lorentzParallelResidual` names

      r(K,x,y) = K^-1 (y + q x),       q = x^T K^-1 y.

- [K] `lorentzParallelResidual_orthogonal`: on the shell
  `x^T K^-1 x=-1`, the residual is inverse-orthogonal to `x`.
- [K] `pairShift_mulVec_lorentzParallelResidual`: the completed form reads
  the literal parallel defect,

      (K + x x^T) r = y + q x.

- [K] `lorentzParallelResidual_energy_eq_sq_sub_one`: if both vectors are on
  the `-1` shell, then exactly

      r^T (K + x x^T) r = q^2 - 1.

- [K] `invCross_sq_eq_one_iff_eq_neg_smul`: when `K+x x^T` is PSD,
  equality in reverse Cauchy is equivalent to the actual vector relation

      q^2 = 1  <->  y = -q x.

  There is no compactness, spectral-gap, or limiting hypothesis in this zero
  set theorem.
- [K] `pairInvCross_sq_sub_one_eq_parallelResidual_energy` instantiates the
  energy identity at two weak completions of a positive pair in a tie.
- [K] `pairInvCross_sq_eq_one_iff_parallel` is the design-side semantic
  conclusion: zero Lorentz excess is equivalent to a literal parallel pair
  of atoms.

Together with entry eighty-six, this makes the circuit collapse exact:
vanishing circuit-plane weight with floored completion weights forces all
three residual energies to zero, hence three parallel-pair equalities at the
limit.  Primitivity excludes equality at every positive design; the remaining
analytic debt is only UNIFORMITY near the weight boundary.

Next action: prove the collared quantitative version.  On a compact set with
weight floor, leverage cap, pair-minor floor `1/25`, and a fixed pair-wedge
separation between the three completions, the continuous residual energies
have a positive minimum.  The four-term identity then gives a positive floor
for `t_a+t_b+t_c`; contrapositively, a circuit-plane collapse forces a second
light atom or a merge.  Feed that alternative to `TwoSpikeCollapse` and the
Klein-symmetric `K_4` slice.  The independent-enemy coexistence branch and
the global pair family remain open; the final theorem is not yet proved.

## 2026-08-30 (eighty-seventh entry): the singular point in exact coordinates

`Gtz/Wave/CollapseSingularPoint.lean`, full `lake build Gtz Gtz.Audit` green
at 10,525 jobs, nine pins exactly `[propext, Classical.choice, Quot.sound]`.

- [K] The configuration.  In the frame `(p, q, n)` with `p` along `u + v`
  and `q` along `u - v`: spikes `u = (sqrt 3/2, 1/2, 0)`, `v = (sqrt 3/2, -1/2, 0)`;
  heavy atoms `w = (0, sqrt 6/3, 1)`, `g = (0, sqrt 6/3, -1)` of leverage `5/3`;
  ghosts `a = (sqrt 2, 0, 1)`, `e = (sqrt 2, 0, -1)` of leverage `3`.  The
  ghosts are the intersection lines forced by the four dependencies
  `[a,u,g] = [a,w,v] = [u,w,e] = [e,v,g] = 0`, all proved
  (`collapse_bracket_*`).  Every proof is a `linear_combination` against
  `sqrt 2 ^ 2 = 2` and `sqrt 3 ^ 2 = 3` with cofactors computed by polynomial
  reduction (`gen_singular.py`).
- [K] `collapse_defect_identity`: `(1/2)(A_w + A_g) = twoSpikeDefect (2/3) u v`,
  and `collapse_share_relation` derives `(2/3)(1 + |u.v|) = 1` from the
  collapse relation of entry eighty-two, the first consumer of that module.
- [K] The determinant table, exact in the spike leverage `L`:
  `det{a,e,u} = -3` (`collapse_det_ghostPair_spike`),
  `det{a,w,u} = det{w,g,u} = -1/3`, `det{a,g,u} = -(6L+1)/3`,
  `det{w,u,v} = -(3 L_b + 3 L_f - 4)/6`, `det{a,u,v} = -(L_b + L_f - 4)/2`,
  `det{w,g,a} = 0`, `det{w,a,e} = -4`.  So the failing triple of the cell has
  determinant `-3` at EVERY spike leverage, and the measured `-2.71` at floor
  `0.06` was this constant.
- [K] `collapse_heavyPair_ghost_posSemidef` and `collapse_heavyPair_ghost_null`:
  `{w, g, a}` is a weak dominator whose null vector is the other ghost `e`; its
  form is `(x_0 + sqrt 2 x_2)^2 + x_1^2/3`.  This is the nonblind shared-pair
  structure at the singular point: the enemy reads the null probe.
- [K] The refusals: `collapse_heavyPair_spike_refused` for every `L` through
  the threshold theorem of entry eighty-two at equality (`2 sigma (1-c^2) = 1`);
  `collapse_ghost_twoSpikes_refused` and `collapse_heavy_twoSpikes_refused`
  for every pair of leverages through the normal refusal with the reading
  exactly at unit level (`collapse_ghost_normal_reading`); the determinant
  refusals of `{a,e,u}`, `{a,w,u}`, `{w,a,e}`.  So at the singular point no
  triple is strict at any spike leverage and two triples are exactly weak: a
  tie at infinity, written down.

Structural reading.  The four atoms `w, g, u, v` form a `(4,3)` counterexample
family at the exact threshold; the two ghosts sit on the intersection lines
of the dependency planes where `{w,g,a}` and `{w,g,e}` are exactly weak and
every ghost triple is refused.  Primitive near-ties are perturbations with
positive ghost weights, and the measured cost of positivity is `64 tau^4`.

Next action: the perturbation theory at this exact point.  Expand the twenty
gaps to second order in the ghost weights and the spike inverse leverages
with the twin involution `a <-> e, w <-> g`, and identify the first order at
which the twenty refusals contradict Parseval.  The exact coordinates make
every coefficient an element of `Q(sqrt 2, sqrt 3)`.  The global pair family,
interior branch B, and the final theorem remain open.

## 2026-08-30 (eighty-eighth entry): the unique-circuit merge has a sharp finite collar

`Gtz/Wave/CircuitThreeFanLorentzCollar.lean`, full
`lake build Gtz Gtz.Audit` green at 10,526 jobs.  All three added pins show
exactly `[propext, Classical.choice, Quot.sound]`.

- [K] `threeWeight_lorentzCoefficient_floors`: if
  `tau <= t_1,t_2,t_3` and `t_1+t_2+t_3 <= 1`, then all four coefficients

      (1-t_1)t_2t_3, (1-t_2)t_1t_3, (1-t_3)t_1t_2, 2t_1t_2t_3

  are at least `2 tau^3`.  The constant two is sharp when two weights equal
  `tau` and the missing weight vanishes.
- [K] `lorentzWeight_excess_caps_of_weightFloor`: combining those floors with
  the four-term Lorentz identity prices EACH excess separately:

      2 tau^3 (q_ij^2 - 1) <= 1-(t_1+t_2+t_3),
      2 tau^3 (-q_12 q_13 q_23 - 1) <= 1-(t_1+t_2+t_3).

  No division, maximum, average, or compactness argument is used.
- [K] `circuitPlane_lorentzExcess_caps_of_completionWeightFloor` discharges
  every scalar hypothesis at the actual primitive unique-circuit three-fan:

      2 tau^3 (q_ij^2 - 1) <= t_a+t_b+t_c,
      2 tau^3 (-q_ef q_eh q_fh - 1) <= t_a+t_b+t_c.

  Thus at finite scale either one of the three completion weights is below
  `tau`, or every explicit parallel-residual energy is at most
  `(t_a+t_b+t_c)/(2 tau^3)`.

Falsification/constant check [M]: one million random points of the four-part
weight simplex gave zero violations of the coefficient floor.  The smallest
observed ratio `coefficient/tau^3` was `2.00474155`, converging toward the
proved sharp value two.  The theorem is consistent with the exact singular
point of entry eighty-seven: there the circuit-plane/ghost weight vanishes and
all reverse-Cauchy excesses sit on their equality faces.

Next action: combine the collar with `pairInvCross_sq_sub_one_eq_parallelResidual_energy`
in residual-energy currency, then quantify the final geometric step on the
exact singular chart: a fixed Euclidean pair-wedge separation and leverage cap
give a positive minimum residual energy.  This forces a second light atom
before the circuit-plane weight can collapse and routes the branch into the
landed two-spike/Klein-`K_4` boundary.  The enemy coexistence branch and global
pair family remain open; `GtzWeighted 6 3` is not yet proved.

## 2026-08-30 (ninety-fourth entry): every finite twin point has an explicit transverse radius

`Gtz/Wave/CollapseTwinRobustness.lean`, full
`lake build Gtz Gtz.Audit` green at 10,532 jobs.  All eight added pins show
exactly `[propext, Classical.choice, Quot.sound]`.

- [K] `collapseTwinLDL`, `collapseTwinDiagonal`, `collapseTwinLDL_det` and
  `collapseTwinLDL_unit`: the finite twin gap has the exact congruence

      L^T M(r,z) L = diag(1, 2r^2-1, 2(z^2-1)),
      L = [[1,0,-sqrt 2],[0,1,0],[0,0,1]],   det L = 1.

- [K] `collapseTwinLDL_entry_abs_le_two`: every entry of the fixed
  triangular certificate is bounded by two.
- [K] `collapseTwinHeavyPairGhostGap_apply` gives the six explicit symmetric
  entries of the base gap, and `collapseTwinLDL_congruence` proves the LDL
  identity exactly using `sqrt(2)^2=2`.
- [K] `collapseTwinHeavyPairGhostGap_posDef_of_entryPerturbation`: for ANY
  symmetric matrix perturbation `E` with `|E_ij| <= eps`, the perturbed gap is
  positive definite whenever

      eta <= 1,
      eta <= 2r^2-1,
      eta <= 2(z^2-1),
      108 eps < eta.

  This is an application of the already-landed congruence robustness theorem;
  `108 = 3^3 * 2^2` is the exact entrywise certificate constant.

Together with entry ninety-three, arbitrary transverse SYMMETRY BREAKING at
the gap-matrix level is now controlled around every finite twin point.  The
remaining semantic task is one explicit estimate: bound the actual
heavy-pair/ghost gap-entry drift by the atom-coordinate drift, and compare it
to the finite margin `min(1,2r^2-1,2(z^2-1))/108`.

Next action: land that atom-to-gap Lipschitz bridge.  On a coordinate box for
the two heavy atoms and one ghost, entrywise atom drift `d` gives gap drift
`O(d)` with an explicit constant.  Composed with the LDL radius, it will give
a fully semantic nonsymmetric neighborhood kill around the finite singular
response.  The enemy coexistence branch and pair family remain open; the final
theorem is not proved.

## 2026-08-30 (ninety-third entry): finite twin-symmetric perturbations are strictly killed

`Gtz/Wave/CollapseTwinPerturbation.lean`, full
`lake build Gtz Gtz.Audit` green at 10,531 jobs.  All six added pins show
exactly `[propext, Classical.choice, Quot.sound]`.

- [K] `collapseTwinHeavyW`, `collapseTwinHeavyG` and
  `collapseTwinHeavyPairGhostGap` parameterize the twin-symmetric response of
  the exact singular point by heavy coordinates `r,z`.
- [K] `collapseTwinHeavyPairGhostGap_posDef`: the heavy-pair/ghost gap is
  positive definite exactly in the region needed here,

      r^2 > 1/2,       z^2 > 1.

  Its three leading minors reduce to `1`, `2r^2-1`, and
  `2(2r^2-1)(z^2-1)`.
- [K] `collapseTwin_heavyPairGhost_posDef_of_moments`: let ghost weights be
  `tau`, heavy weights `h`, spike share `s`, and finite spike leverage `L`.
  Under the exact three diagonal Parseval equations

      2tau + 2h + 2s/L = 1,
      2h r^2 + s/2     = 1,
      2h z^2 + 2tau    = 1,

  with `s=(2/3)(1-4tau)`, `0<=tau<1/4`, and positive `h,L`, subtraction gives

      h(z^2-1)  = s/L > 0,
      h(2r^2-1) = 1/2 + tau - s/2 + s/L > 0.

  Hence the heavy-pair-plus-ghost triple is STRICTLY positive definite at
  every finite `L`.  The weak dominator of `CollapseSingularPoint` survives
  only at the infinite-leverage boundary.

Falsification [M]: 200,000 random admissible choices of `tau,L`, with `h,r,z`
solved from the three moment equations, gave zero violations.  The smallest
least eigenvalue was `1.75e-6`, approaching zero only as `L` grew toward the
singular limit.

This closes the entire twin-symmetric local slice at the common `K_4`/two-spike
corner.  The remaining singular perturbation debt is TRANSVERSE symmetry
breaking: show that every sufficiently small nonsymmetric response either
inherits this strict triple or is captured by one of the already-priced
linear Lorentz residuals.

Next action: linearize the three off-diagonal Parseval equations around the
twin slice.  The diagonal equations already give the strict `s/L` margin;
price the antisymmetric drift against it and identify the first transverse
combination that can cancel the heavy-pair/ghost minor.  The enemy coexistence
branch and global pair family remain open; the final theorem is not proved.

## 2026-08-30 (ninety-second entry): every primitive tie has an enemy or the final finite circuit atlas

`Gtz/Wave/PrimitiveTieEnemyCircuitAtlas.lean`, full
`lake build Gtz Gtz.Audit` green at 10,530 jobs.  Its pin shows exactly
`[propext, Classical.choice, Quot.sound]`.

- [K] `exists_oneTwentyFivePair_enemy_or_finiteCircuitAtlas`: for EVERY
  primitive `(6,3)` tie and EVERY scale `tau >= 0`, there are labels
  `excluded, first, second` with

      t_excluded >= 1/6,      pairGapMinor(first,second) >= 1/25,

  and one of the following outcomes:

  1. an independent negative completion of the quantitative pair;
  2. a unique dependent negative circuit whose three plane weights total at
     least `1/6`;
  3. two named completion labels with the exact complement partition, one of
     which has weight below `tau`, or else the full asymmetric Lorentz collar
     of entries ninety and ninety-one.

The proof composes the fan-free enemy/circuit dichotomy with the `1/6` plane
wall and excluded-label bridge.  It introduces no new residual Prop and no
compactness assumption.  The primitive circuit branch is now a finite labelled
atlas, not an unclassified degeneration.

Next action: attack the only remaining circuit-face mathematics: the two named
light candidates at the exact singular point.  Use the coordinates of
`CollapseSingularPoint` and the asymmetric orders (linear for heavy-light
merges, quadratic for the three-factor excess, cubic only for light-light) to
compute the first nonzero Parseval/refusal obstruction.  Separately, the
independent-enemy alternative is exactly the shared-pair coexistence frontier,
and the global pair family remains open.  `GtzWeighted 6 3` is not yet proved.

## 2026-08-30 (eighty-eighth entry): the quadruple point of the chart slice

Leading-order analysis of the slice at the corner (`H` heavy with
`w_H = 1/2 - u - v`, `S` spiking, `M` moderate, `u, v` small), in units
`m_H = 1` so that `kappa_H = 1/w_H`:

- [M] `path(S;H)` is positive iff `m_S < 1/2` (leading order): the spike
  matching carries less than half the heavy mass.
- [M] `path(M;S)` is positive iff `kappa_M > kappa_H`: the moderate
  conductance exceeds the heavy one.
- [M] `path(H;S)` is positive iff `kappa_M < 4 kappa_H/2 - ...`, that is
  `m_S (4 - kappa_M) > 1` at `kappa_H = 2`, and the star needs
  `kappa_M > 4 m_S` from its `{1,3}` minor.
- [M] All four are critical at once at `m_S = 1/2`, `kappa_M = kappa_H`,
  which the three measured maximizers confirm: `kappa_M / kappa_H = 0.998,
  0.995, 0.985` and `m_S = 0.555, 0.622, 0.804` at floors `0.02, 0.04, 0.08`
  with `m_S` decreasing to `1/2`.  Away from this point the leading order
  covers: `m_S < 1/2` by `path(S;H)`, and for `m_S >= 1/2` the intervals
  `kappa_M < 4 - 1/m_S` (`path(H;S)`) and `kappa_M > 2` (`path(M;S)`) overlap.
  The `-28 tau^3` law is the size of the overlap at the quadruple point.

So the slice theorem is a covering with one gap point at leading order, and
its proof must be exact at `m_S = m_H/2`, `kappa_M = kappa_H`.

Next action unchanged: the exact perturbation theory at the singular point,
now with the slice's quadruple point as the graphic shadow to match.

## 2026-08-30 (eighty-ninth entry): Euclidean separation gives an explicit circuit-plane weight floor

`Gtz/Wave/CircuitThreeFanEuclideanCollar.lean`, full
`lake build Gtz Gtz.Audit` green at 10,527 jobs.  All four added pins show
exactly `[propext, Classical.choice, Quot.sound]`.

- [K] `crossNormSq_add_smul_right`: adding a multiple of the first vector does
  not change its squared Euclidean wedge with the second.
- [K] `crossNormSq_le_leverage_trace_mul_invCrossExcess`: for two vectors on
  the inverse `-1` shell of an invertible symmetric form `K`, with
  `K+x x^T` positive semidefinite,

      crossNormSq x y
        <= leverage(x) * trace(K+x x^T) * ((x^T K^-1 y)^2 - 1).

  The proof combines the exact residual image and energy of entry
  eighty-seven with the already-landed sharp PSD trace inequality
  `psd_mulVec_normSq_le_trace_mul_quadForm`; no spectral theorem is added.
- [K] `completionWedge_le_three_mul_leverageCap_sq_mul_invCrossExcess`: at two
  weak completions of a positive pair, if the pair atoms and the first
  completion have leverage at most `L`, then

      crossNormSq(g_e,g_f) <= 3 L^2 (q_ef^2 - 1).

- [K] `circuitPlane_weight_floor_of_completionWedge_of_caps`: combining the
  preceding theorem with the sharp `2 tau^3` collar gives the actual
  primitive-tie inequality

      2 tau^3 delta
        <= 3 L^2 (t_a+t_b+t_c)

  whenever all three completion weights are at least `tau`, their leverages
  are capped as stated, and `delta <= crossNormSq(g_e,g_f)`.

Falsification [M]: 500,000 randomly generated positive pair gaps with two
exact Lorentz-shell completions gave zero violations of the core wedge/trace
bound.  The smallest observed slack was `2.81e-5`, tending to zero only toward
the parallel boundary, in agreement with the exact equality theorem.

This removes the planned abstract compactness/minimizer lemma from the
collared circuit branch.  A sequence with `t_a+t_b+t_c -> 0`, floored
completion weights, bounded leverage and a fixed Euclidean nonparallelism
floor is now impossible by one explicit inequality.  Therefore every circuit
collapse necessarily has a second light completion, leverage blow-up, or
Euclidean merge; those are exactly the entries of the landed two-spike and
exact singular-point atlases.

Next action: compose this finite alternative with the quantitative-pair
choice `excluded` (weight at least `1/6`) and the exact singular coordinates.
This should reduce the unique-circuit branch to finitely many light-label
patterns before perturbation.  In parallel the independent-enemy branch still
requires the shared-pair coexistence kill, and the global pair family remains
open.  `GtzWeighted 6 3` is not yet proved.

## 2026-08-30 (ninetieth entry): a `1/6` completion improves the circuit collar to first order

`Gtz/Wave/CircuitThreeFanHeavyCompletionCollar.lean`, full
`lake build Gtz Gtz.Audit` green at 10,528 jobs.  All three added pins show
exactly `[propext, Classical.choice, Quot.sound]`.

- [K] `threeWeight_lorentzCoefficient_floors_of_first_ge_sixth`: if
  `t_1 >= 1/6`, `t_2,t_3 >= tau`, and the three weights total at most one,
  then

      (1-t_1)t_2t_3 >= 2 tau^3,
      (1-t_2)t_1t_3 >= tau/36,
      (1-t_3)t_1t_2 >= tau/36,
      2t_1t_2t_3     >= tau^2/3.

  The constants are sharp on the same vanished-plane boundary.
- [K] `lorentzWeight_excess_caps_of_firstWeight_ge_sixth`: the exact Lorentz
  identity therefore gives

      2 tau^3 (q_23^2-1) <= planeWeight,
      (tau/36)(q_13^2-1) <= planeWeight,
      (tau/36)(q_12^2-1) <= planeWeight,
      (tau^2/3)(-q_12 q_13 q_23-1) <= planeWeight.

- [K] `circuitPlane_lorentzExcess_caps_of_firstCompletion_ge_sixth`
  discharges all hypotheses at the actual primitive circuit three-fan.

Falsification [M]: one million random weight-simplex points with the first
weight at least `1/6` gave zero violations.  The minimum observed ratios of
actual coefficient to the four claimed floors were respectively
`1.00268, 1.07094, 1.04573, 1.00042`, converging toward one.

This identifies the light-label microstructure.  Once the quantitative
excluded atom is one completion, both merge residuals touching it collapse at
FIRST order in the other completion floor; the three-factor residual is
quadratic.  Only the mutual residual of the two potentially light completions
retains the cubic loss.  This matches the exact singular point's one heavy
matching and light cycle.

Next action: land the label bridge.  If the circuit-plane total is below
`1/6`, the quantitative excluded atom cannot be `first`, `second`, or the
circuit, so it is a weak completion.  Enumerate the other two complement
labels and apply the asymmetric collar automatically.  That gives the final
finite circuit escape pattern with no freely named heavy completion.  The
independent-enemy coexistence branch and pair family remain open; the final
theorem is not proved.

## 2026-08-30 (ninety-first entry): the excluded atom canonically leaves two light candidates

`Gtz/Wave/CircuitThreeFanExcludedLabelBridge.lean`, full
`lake build Gtz Gtz.Audit` green at 10,529 jobs.  Its pin shows exactly
`[propext, Classical.choice, Quot.sound]`.

- [K] `exists_twoCompletions_light_or_asymmetricLorentzCollar`: take the
  quantitative pair's excluded label, whose weight is at least `1/6`.  In the
  unique-circuit branch, if

      t_first + t_second + t_circuit < 1/6,

  the excluded label cannot be any member of that plane.  It is therefore one
  of the three weak completions.  The theorem enumerates the other two labels
  `completionTwo, completionThree`, proves

      {first,second,circuit}^c
        = {excluded,completionTwo,completionThree},

  and for every `tau >= 0` gives the finite alternative

      t_completionTwo < tau
      OR t_completionThree < tau
      OR the full asymmetric Lorentz collar of entry ninety fires.

Thus the heavy completion is no longer a freely oriented hypothesis.  Below
the plane wall the quantitative-pair selector fixes it, and only two labels
remain as possible new light atoms.  All other Lorentz residuals have the
linear/quadratic prices already landed.

Next action: wrap this theorem around
`exists_oneTwentyFivePair_enemy_or_uniqueCircuit_threeFan`.  The resulting
unconditional primitive-tie theorem will say: quantitative independent enemy,
or circuit-plane weight at least `1/6`, or exactly two named light candidates
with the asymmetric collar.  That is the final finite circuit atlas before
the exact singular perturbation.  The enemy coexistence branch and global
pair family remain open; `GtzWeighted 6 3` is not yet proved.

## 2026-08-30 (eighty-ninth entry): the fourth-order law of the singular point, derived exactly

The Klein-symmetric family near the singular point is an exact five-parameter
model: `t_a = t_e`, `t_b = t_f`, `t_w = t_g = 1/2 - t_a - t_b`, spikes
`u = (sqrt x, sqrt(1-x), 0) sqrt L`, `v` its `q`-mirror, heavy atoms
`w = (0, sqrt Wq, sqrt Wn)`, `g` its `n`-mirror, ghosts `a = (sqrt P, 0, sqrt y)`,
`e` its `n`-mirror, with Parseval diagonal:
`2 t_b L x + 2 t_a P = 1`, `2 t_w Wq + 2 t_b L (1-x) = 1`, `2 t_w Wn + 2 t_a y = 1`.
Scripts `symmetric_local.py`, `symmetric_expand2.py`, `symmetric_hierarchy.py`
in the session scratchpad.

- [M] The family reproduces the full-space law EXACTLY: the supremum of the
  minimum refusal is `-6.400e-7, -1.024e-5, -1.633e-4, -2.573e-3` at
  `t_a = t_b = tau = 0.01, 0.02, 0.04, 0.08`, that is `-64 tau^4`.  The
  twenty triples fall into eight orbits.  Four are active at the optimum:
  `T1 = {w,g,u}`, `T3 = {u,v,w}`, `T4 = {u,v,a}`, `T5 = {w,u,a}`.  The weak
  dominator of the point `T2 = {w,g,a}` and `T8 = {u,a,e}` fail at first order
  (`-2.7 tau`, `-3.7 tau`); `T6` (dependent) and `T7` are far.
- [M] Exact block forms.  `T1`, `T3`, `T4` have block-diagonal gaps; their
  decisive blocks have determinants
  `D1 = (Lx - 1)(2Wq + L(1-x) - 1) - L^2 x(1-x)`,
  `D3 = (2L(1-x) + Wq - 1)(Wn - 1) - Wq Wn`,
  `D4 = (2Lx + P - 1)(y - 1) - P y`, and `T5` is decided by the Schur
  complement along the spike, whose determinant `D5` carries one square root
  `rho = sqrt(x(1-x) P y Wq Wn)`.  All four checked against direct eigenvalues.
  The true margins are `D_i / trace_i`, so `lambda_1 ~ (3/2) tau D1`,
  `lambda_3 ~ 3 tau D3`, `lambda_4 ~ tau D4`, `lambda_5 ~ D5`.
- [M] THE HIERARCHY.  With `sigma = 2/3 + sum s_k tau^k`, `x = 3/4 + sum x_k tau^k`,
  `y = 1 + sum y_k tau^k`:
  * order `tau^0`: `D5 = 0` forces `9 s_1 + 8 x_1 = -24` (the ghost keeps
    `P -> 2`), `D4 = 0` gives `y_1 = 2`, `D1 = 0` gives `x_1 = -11/8`,
    `s_1 = -13/9`, and `D3/tau = 0` holds IDENTICALLY: a syzygy;
  * order `tau^1`: again consistent, `s_2 = 272/27`, `x_2 = 11/16`, `y_2 = 0`: a
    second syzygy;
  * order `tau^2`: the four coefficients are affine in `(s_3, x_3, y_3)` and
    satisfy the exact identity
    `216 (D3/tau) + 432 D1 + 144 D4 + 1152 D5 = 4608` at this order.  So when
    `T1, T4, T5` are non-strict the `T3` coefficient is at least `64/3`, with
    equality at the vertex `s_3 = -2368/81`, `x_3 = 229/32`, `y_3 = -8`, and
    `lambda_3 = 3 tau^2 (64/3) tau^2 = 64 tau^4`.  The multipliers are
    `2, 2/3, 16/3` on `-D1, -D4, -D5`.
- [M] The predicted optimal path `sigma = 2/3 - 13 tau/9 + 272 tau^2/27 - 2368 tau^3/81`,
  `x = 3/4 - 11 tau/8 + 11 tau^2/16 + 229 tau^3/32`, `y = 1 + 2 tau - 8 tau^3`
  gives `(0.653204, 0.736326, 1.019992)` at `tau = 0.01` against the solver's
  `(0.65320, 0.73633, 1.01999)`, and `(0.641574, 0.722832, 1.039936)` at
  `tau = 0.02` against `(0.64159, 0.72283, 1.03994)`.
- [M] The combination `Phi = 216 D3/tau + 432 D1 + 144 D4 + 1152 D5` is not a
  global certificate: away from the point the other orbits dominate and `Phi`
  changes sign.  The local theorem is a max-min statement and needs a
  multi-scale argument in the deviations, not one inequality.

So the singular point is a third-order-degenerate critical point of the
covering: two syzygies, then an LP with value `64/3`.  The binding triple is
`{u, v, w}`, the two spikes with a heavy atom, and the three triples that
squeeze it are `{w,g,u}`, `{u,v,a}` and `{w,u,a}`.

Next action: land the symmetric family and its four exact block criteria in
kernel (a genuine `WeightedDesign 6 3` with Parseval proved, and the four
positive-definiteness equivalences), so that the local theorem becomes a
named real-algebraic Prop over the four criteria.  Then the multi-scale
argument.  The global pair family, interior branch B, and the final theorem
remain open.

## 2026-08-30 (ninety-fifth entry): the finite twin radius is now semantic in atom coordinates

- [K] `Gtz/Wave/CollapseTwinAtomDrift.lean`, full gate green at 10,533 jobs,
  all printed declarations with the standard pins
  `[propext, Classical.choice, Quot.sound]`.
- `abs_mul_sub_mul_le_d_mul_two_B_add_d`: if two actual scalar coordinates
  are within `d` of base coordinates bounded by `B`, their product moves by
  at most `d (2B+d)`.
- `abs_atomMatrix_sub_entry_le` transports that bound to every entry of a
  rank-one atom matrix.
- `collapsePerturbedGap_entry_drift_bound`: coordinatewise drift `d` of the
  two heavy atoms and the ghost moves every entry of their triple gap by at
  most `3 d (2B+d)`.
- `collapsePerturbedHeavyPairGhostGap_posDef_of_atomClose`: combining this
  with the exact LDL radius of entry ninety-four gives a fully semantic,
  nonsymmetric open-neighborhood kill.  If

      324 d (2B+d) < eta,
      eta <= 1,
      eta <= 2 r^2 - 1,
      eta <= 2 (z^2 - 1),

  then the actual perturbed heavy-pair-plus-ghost triple is positive
  definite.  Thus a finite primitive tie cannot merely approach the twin
  collapse while retaining positive transverse moments: it must either lose
  one of the two LDL floors or leave this explicit atom-coordinate tube.

This is an unconditional analytic theorem, not another residual Prop and not
a symmetric-chart assumption.  It supplies the semantic bridge missing from
the exact twin computation.  The next mathematical step is the extraction
direction: show that a sequence in the finite circuit-atlas branch whose
Lorentz/circuit prices vanish is forced into this twin tube (or into the exact
singular coordinates).  That composition, rather than further four-block
case splitting, is the shortest current route from the local kill back to
R1/R2.  The enemy branch and the global pair family remain open;
`GtzWeighted 6 3` is not yet proved.

## 2026-08-30 (ninety-sixth entry): the circuit atlas no longer has a free scale

- [K] `Gtz/Wave/CircuitThreeFanIntrinsicCollar.lean`, full gate green at
  10,534 jobs; both declarations print exactly the standard pins
  `[propext, Classical.choice, Quot.sound]`.
- `exists_twoCompletions_intrinsic_asymmetricLorentzCollar`: below the
  `1/6` circuit-plane wall, enumerate the two completions other than the
  quantitative `1/6` atom and set

      tau = min(t_completionTwo, t_completionThree).

  Both completion weights are automatically at least `tau`, so all four
  asymmetric Lorentz caps fire simultaneously.  The earlier alternatives
  `t_completionTwo < tau` and `t_completionThree < tau` disappear.
- `exists_oneTwentyFivePair_enemy_or_intrinsicCircuitAtlas`: every primitive
  `(6,3)` tie now has one of three fixed outcomes: an independent negative
  completion; a unique circuit whose plane weights total at least `1/6`; or
  two named remaining completions carrying the four Lorentz caps at their
  actual minimum weight.  There is no arbitrary scale and no moving choice
  of labels in the last branch.

This supersedes the strategic question in the external audit about whether
the four-block/four-fan package is inhabited: the primitive total four-block
and primitive positive four-fan were already eliminated in entries 81--83.
Their useful content has been harvested into this enemy-or-unique-circuit
atlas.  The only noncompact escape left in its low-plane circuit branch is a
genuine named weight tending to zero.  Next action: combine the intrinsic
minimum-weight caps with the Euclidean wedge bridge and the semantic twin
radius, so vanishing circuit-plane mass either produces an explicit atom
merge/collapse or a strict triple.  The independent-enemy branch and the
global pair family remain open; `GtzWeighted 6 3` is not yet proved.

## 2026-08-30 (ninety-seventh entry): the intrinsic circuit collar forces Euclidean merge

- [K] `exists_twoCompletions_intrinsic_lorentz_and_euclideanCollar` in
  `Gtz/Wave/CircuitThreeFanIntrinsicCollar.lean`, full gate green at 10,535
  jobs, standard pins `[propext, Classical.choice, Quot.sound]`.
- For the same two named completions of entry 96, set

      tau = min(t_completionTwo, t_completionThree),
      L = max(leverage(first), leverage(second), leverage(completionTwo)).

  The theorem retains all four intrinsic Lorentz caps and additionally proves

      2 tau^3 crossNormSq(completionTwo, completionThree)
        <= 3 L^2 (t_first + t_second + t_circuit).

  No leverage-cap hypothesis is introduced: `L` is the actual maximum of the
  three relevant leverages.  The proof composes the reverse-Lorentz energy
  collar with the landed PSD trace bound.

This is the ordinary geometric extraction missing from the finite atlas.  In
any low-plane circuit sequence, if the two named completion weights stay
above a positive floor and the three displayed leverages stay bounded, then
the two completions converge to a parallel pair as the circuit-plane weight
vanishes.  Therefore every escape from that conclusion must be one of three
quantified degeneracies: an actual named weight tends to zero, a named
leverage diverges, or the circuit-plane mass does not vanish.  The next step
is to splice these three cases to the exact singular/twin coordinates and the
semantic atom-drift radius.  The independent-enemy branch and global pair
family remain open; `GtzWeighted 6 3` is not yet proved.

## 2026-08-30 (ninety-eighth entry): positive triangles reduce to enemy, partial shell, or exact K4 incidence

- [K] `Gtz/Wave/PositivePairCircuitIncidence.lean`, full gate green at
  10,536 jobs; all nine declarations have exactly
  `[propext, Classical.choice, Quot.sound]`.
- `enemy_or_uniqueCircuit_threeFan_of_positivePair`: at every positive pair
  of a primitive tie, either an independent negative completion exists or
  there is one unique dependent negative completion and all three other
  completions are independent weak dominators.  This removes the quantitative
  pair selection from the circuit microstructure.
- `circuitCompletions_ne_of_shared_of_primitiveTie`: circuit completions on
  two sides of an independent triangle cannot coincide; equality would put
  four atoms in one plane.
- `outside_orthogonal_pair_of_threeDominators_of_fourBlock_not_posDef`: if the
  three erase-one triples through an outside atom dominate but the four-block
  is singular, its kernel makes that outside atom orthogonal to the first two
  block atoms.
- `posDef_fourBlock_or_posDef_fourBlock_of_two_threeDominators`: consequently
  two distinct such four-blocks cannot both be singular in a primitive
  design.  Their two outside atoms would lie in the same one-dimensional
  orthogonal complement and hence be parallel.  This lemma does not require a
  tie.
- `exists_aboveShell_of_dependentTriangle_threeFan_block` and
  `exists_partialShellEscape_of_dependentPositiveTriangle`: a dependent
  positive triangle whose three edges have the three-fan property produces a
  positive-definite four-block with three tight erase-one removals, the
  triangle as its negative fourth removal, and a complementary atom with
  inverse-block reading strictly above one.
- `positivePairTriangle_enemy_or_dependent_or_kFourIncidence`: a positive
  triangle either has an independent enemy, is the dependent negative
  triangle with all three outside fan triples, or is an independent weak
  dominator whose three distinct circuit completions exhaust the complementary
  labels.  The last alternative is the exact `K4` circuit incidence.
- `positivePairTriangle_enemy_or_partialShell_or_kFourIncidence` consumes the
  dependent horn.  The final positive-triangle frontier is exactly:
  independent enemy, explicit partial-shell escape, or exact `K4` incidence.

This corrects the external audit's graph wording: the unconditional graph
theorem gives two disjoint positive edges or a positive triangle, not a
perfect matching.  The positive-triangle horn is now the higher-potential one
because both non-`K4` outputs are on-path witnesses.  Remaining combinatorial
work: analyze the triangle-free two-edge circuit incidence.  Remaining
analytic work: kill the partial-shell above-one witness or splice the exact
`K4` incidence to the singular/twin neighborhood.  The global pair family and
independent-enemy coexistence remain open; `GtzWeighted 6 3` is not yet proved.

## 2026-08-30 (ninety-ninth entry): the free partial-shell exchange selector is exactly false

- [K] `Gtz/Wave/PartialShellExchangeRefutation.lean`, full gate green at
  10,537 jobs; all fourteen pinned declarations have exactly
  `[propext, Classical.choice, Quot.sound]`.
- The exact block vectors are

      u0 = (1,0,0),
      u1 = (-1/2, sqrt(3)/2, 0),
      u2 = (-1/2,-sqrt(3)/2, 0),
      v  = (0,0,2),

  with outside vector `y=(1,0,1)`.  The first three are unit, `|v|^2=4`,
  `|y|^2=2`, and the total four-block gap is exactly
  `diag(1/2,1/2,3)`.
- `partialShellCounterAtom_not_parallel` and
  `partialShellCounter_outside_not_parallel` prove that the four block
  directions are pairwise nonparallel and the outside direction is parallel
  to none of them.
- `partialShellCounter_exchange_det_neg`: the six two-for-one exchange
  determinants are, up to pair order,

      -1/4, -1/4, -3, -1, -3/4, -3/4.

  Hence `partialShellCounter_no_posDef_exchange` proves that no exchange is
  positive definite.  `partialShell_free_exchange_selector_counterexample`
  packages the complete inhabited refutation.

**CLOSED DOOR.**  Three block atoms on the inverse unit shell, one block atom
strictly above it, a positive total block, an outside atom strictly above it,
and pairwise nonparallel directions do NOT force a strict exchange.  Thus the
partial-shell witness of entry 98 cannot be killed by a free-geometric
extension of `exists_posDef_exchange_of_fourBlock_inverseShell`.  Any valid
kill must consume the weighted Parseval/tie balance (most plausibly the exact
two-outside balance, a second four-block, or sharp-dual data), all absent from
this counterpackage.

Next action: do not extend the unit-shell selector.  Pursue either (i) the
exact `K4` incidence to singular/twin splice, where finite perturbations are
already killed, or (ii) the triangle-free two-disjoint-positive-edge circuit
incidence; use the weighted partial-shell identity only when a second on-path
constraint is available.  The global pair family and independent-enemy
coexistence remain open; `GtzWeighted 6 3` is not yet proved.

## 2026-08-30 (one-hundredth entry): the symmetric corner-minor chain and safe-square reduction

- [K] `Gtz/Wave/SymmetricCollapseChain.lean`, full gate green at 10,538
  jobs; every pinned declaration has exactly
  `[propext, Classical.choice, Quot.sound]`.
- `scP_eq`, `scR_eq`, `scGt_eq`, `scW_eq` are four exact elimination
  identities.  In the tube

      0 < ta,tb <= 1/40,
      |alpha|,|k|,|zeta| <= 1/4,

  their multiplier signs are fixed and the terminal remainder `scW +
  scC2*alpha^2` is strictly positive.
- `scChain_empty`: the three scaled block minors `scN1,scN3,scN4` and the
  scaled corner `(p,q)` minor `scN5` cannot all be nonpositive.  This is the
  first exact half of the fourth-order singular-point kill.
- The three Parseval identities and `bridge_wgb`, `bridge_bfw`, `bridge_bfa`,
  `bridge_wba` transport the scalar chain to genuine
  `SymmetricCollapseData`.
- `cornerMinor_pos_of_blocks_fail`: in the tube, failure of the three block
  orbits forces the common corner leading minor strictly positive.
  Consequently `detWBA_nonpos_of_blocks_fail` and
  `detWBE_nonpos_of_blocks_fail` show that the two mirror corner orbits can
  then fail only through their determinants.
- The remaining local statement is named exactly as
  `SymmetricCollapseDetResidual`; `orbitStrict_of_inTube_of_detResidual`
  consumes it.  This chain does NOT prove that arbitrary `K4` incidence is
  Klein symmetric, and no such semantic bridge is claimed.
- [K] `cornerDetEven`, `cornerDetOdd`,
  `detWBA_eq_cornerDetEven_add_odd`, and
  `detWBE_eq_cornerDetEven_sub_odd` split the mirror determinants as
  `even +/- odd`.
- [K] `both_cornerDet_nonpos_iff_even_add_abs_nonpos` replaces their two sign
  conditions by the single sign-free inequality

      cornerDetEven + |cornerDetOdd| <= 0.

  `cornerDetOdd_sq_le_cornerDetEven_sq_of_both_nonpos` safely squares it,
  yielding the polynomial condition `odd^2 <= even^2` without choosing any
  coordinate signs.
- [M] Full five-variable searches over the complete tube, with Parseval
  solved exactly, found no point satisfying the three block failures and both
  corner determinant failures.  With floors
  `ta,tb >= 10^-4,3*10^-4,10^-3,3*10^-3,10^-2,2*10^-2`, the minimum maximal
  violation divided by the fourth power of the floor was respectively
  `21.53,21.35,21.39,21.50,21.90,22.45`, converging to `64/3`.  All four
  constraints `scN1,scN3,scN4,max(detWBA,detWBE)` are active.  Near-hits have
  `ta=tb`, `alpha ~ -10 ta`, `k ~ (10/3)ta`, `zeta ~ 2ta` and escape only at
  `ta=tb=0`.  This is evidence, not a proof of the determinant residual.

Next action: prove the fourth-order polynomial remainder behind the safe-square
condition (the symmetric local lane), or separately normalize a genuine
collapsing `K4` incidence sequence into the symmetric/twin tube.  Do not treat
the current symmetric model as an exhaustion theorem.  The global pair
family, triangle-free two-edge incidence, and independent-enemy coexistence
remain open; `GtzWeighted 6 3` is not yet proved.

## 2026-08-30 (one-hundred-first entry): the positive graph is now a global enemy/circuit atlas

- [K] Three new declarations in
  `Gtz/Wave/PositivePairCircuitIncidence.lean`, full gate green at 10,538
  jobs, all with `[propext, Classical.choice, Quot.sound]`.
- `positivePairMatching_enemy_or_two_uniqueCircuitFans`: two disjoint
  positive edges at a primitive tie give either an independent negative
  completion or a unique dependent negative circuit on each edge, with all
  three other completions of each edge independent weak dominators.
- `not_both_matchingCircuits_cross`: the two circuits cannot both use an
  endpoint of the opposite matching edge.  In each of the four possible
  cross-cross incidences, the circuits share a second pair; uniqueness of a
  circuit completion then identifies two distinct matching endpoints.  Thus
  at least one circuit completion lies on the two-label unmatched side.
- `primitiveTie_enemy_or_twoCircuitFans_or_positiveTriangle` composes the
  unconditional positive-pair graph theorem.  Every primitive `(6,3)` tie
  has exactly one of the following available outcomes (not claimed mutually
  exclusive):

  1. an independent enemy through a positive pair;
  2. two disjoint positive edges carrying the two circuit fans above, with
     the cross-cross incidence forbidden;
  3. a positive triangle.

  Outcome 3 is already consumed by
  `positivePairTriangle_enemy_or_partialShell_or_kFourIncidence` (entry 98),
  so the entire positive-graph route is now finite and explicit.
- [M] A proposed shortcut for the symmetric determinant residual is dead.
  Along its sharp fourth-order path, all three omitted orbit representatives
  also fail: at `ta=tb=0.01`, the decisive quantities for `WAE`, `BAE`, and
  `WGA` are approximately `-0.317`, `-2.573`, and `-0.0801`; the same signs
  persist at `0.001` and `0.02`.  Hence simultaneous corner-determinant
  failure does not force an omitted orbit strict by a coarse criterion.

Next action: classify the remaining two-circuit-fan incidence using the two
unmatched labels, or prove the `64/3` fourth-order safe-square remainder in
the symmetric tube.  The independent-enemy coexistence and global pair
family remain open; `GtzWeighted 6 3` is not yet proved.

## 2026-08-30 (one-hundred-second entry): exactly one matching circuit crosses

- [K] Two stronger incidence theorems in
  `Gtz/Wave/PositivePairCircuitIncidence.lean`, full gate green at 10,538
  jobs, standard pins `[propext, Classical.choice, Quot.sound]`.
- `matchingCircuits_at_least_one_cross`: suppose the disjoint positive edges
  are `{a,b}` and `{c,d}` with circuit completions `x,y`.  If neither
  `x in {c,d}` nor `y in {a,b}`, the two fan laws give domination of all four
  triples `abc, abd, acd, bcd`.  The positive pair `{a,b}` with the two
  distinct completions `c,d` makes the endpoint four-block positive definite.
  This is the primitive total-four-block package, already kernel-empty.
  Therefore at least one circuit crosses.
- Together with `not_both_matchingCircuits_cross`,
  `matchingCircuits_exactly_one_cross` proves the exact XOR:

      (x in {c,d} and y notin {a,b})
        OR
      (x notin {c,d} and y in {a,b}).

  Hence, after swapping the two matching edges if necessary, the two-fan
  horn is a single canonical incidence: one dependent circuit uses an
  endpoint of the other edge, while the other circuit is forced onto one of
  the two unmatched labels.  This is a five-label bowtie plus one remaining
  completion, not a large incidence family.
- `positivePairMatching_enemy_or_two_uniqueCircuitFans` and the global
  `primitiveTie_enemy_or_twoCircuitFans_or_positiveTriangle` now return this
  exact-XOR data, replacing the weaker cross-cross exclusion.

Next action: analyze the remaining bowtie label.  In canonical labels the
circuits may be taken as `{a,b,c}` and `{c,d,e}`, while the sixth label `f`
completes both positive edges weakly.  The next useful theorem should consume
the two fan laws and decide whether the partial block `{a,b,c,d}`, the free
completion `f`, or a third positive edge forces the positive-triangle/K4
lane.  The symmetric determinant residual, independent-enemy coexistence,
and global pair family remain open; `GtzWeighted 6 3` is not yet proved.

## 2026-08-30 (one-hundred-third entry): the symmetric determinant branch is closed in a concrete tube

- [K] `Gtz/Wave/SymmetricCollapseDetBounds.lean` and
  `Gtz/Wave/SymmetricCollapseDetBranch.lean`, full gate green at 10,540 jobs;
  every audited capstone prints exactly
  `[propext, Classical.choice, Quot.sound]`.
- The generated bounds file initially failed on nine obsolete uses of
  `pow_le_pow_left`.  They were repaired to the current theorem
  `pow_le_pow_left₀`, with the required nonnegative-base hypotheses already
  present.  The bounds target and the full project gate are green.
- `scE_eq` writes the squared corner condition as
  `scE = scEven^2 - scTheta`; `scE_quadratic`, `scA0_quadratic`,
  `scPsi1_eq`, and `scPsi4_eq` expose the two convex window directions.
- `scE_anchor_expansion` is the exact anchor-plus-window identity.  The two
  face decompositions `scT0_eq_u`, `scT0_eq_w`, `scR_eq_uv`, `scR_eq_w`,
  the eliminant `scDelta_eq_w`, and `scFin_eq` implement the two face-tie
  cancellations described in entry 100.
- `scDet_empty`: under

      0 < ta,tb <= 1/100,
      |alpha|,|k|,|zeta| <= 1/10,

  the three block signs `scN1,scN3,scN4 <= 0` cannot coexist with
  `0 <= scE`.  The proof prices both window widths by `-scR`, eliminates the
  two face curves, and finishes with the exact rational box bounds on
  `scFin`, `scH`, `scG`, and `scRt`.
- `SymmetricCollapseData.InTubeSmall` is the corresponding design-side tube;
  its bridge to the older `InTube` is kernel and uses only weakening of the
  numerical bounds.
- `bridge_detWBA`, `bridge_detWBE`, and `bridge_omega_sq` transport the two
  actual corner determinants and their odd square into `scE` using the three
  Parseval equations.
- `detBranch_empty` consumes simultaneous failure of the three block orbits
  and both corner determinant signs.  `orbitStrict_of_inTubeSmall` therefore
  proves that EVERY symmetric-family member in the small tube has a strict
  orbit, and `not_isTie_of_inTubeSmall` proves that the small tube contains no
  tie.

This converts the measured `64/3` fourth-order law into a kernel theorem on
an explicit open neighborhood of the singular point.  It does not yet prove
that an arbitrary collapsing primitive tie is Klein symmetric or enters this
tube; the exhaustion/normalization bridge remains separate.  It also does
not close the far region of the symmetric family.

Next action: use the exact twin atom-drift radius and the new symmetric tube
kill as the two local endpoints of a semantic normalization theorem for a
genuine `K4` collapse, while continuing the exact bowtie incidence reduction.
The independent-enemy coexistence and global pair family remain open;
`GtzWeighted 6 3` is not yet proved.

## 2026-08-30 (one-hundred-fourth entry): every primitive tie is enemy, partial shell, or K4 incidence

- [K] Five strengthened declarations in
  `Gtz/Wave/PositivePairCircuitIncidence.lean`, full gate green at 10,540
  jobs, all with `[propext, Classical.choice, Quot.sound]`.
- `outside_orthogonal_pair_of_threeDominators_of_fourBlock_not_posDef` now
  retains the full kernel conclusion.  A singular four-block with three
  dominating erase-one triples forces the distinguished outside atom to be
  orthogonal to the first two atoms AND forces its leverage to equal exactly
  one.  The leverage equality follows directly from

      probe = (g_outside . probe) g_outside,

  with the reading nonzero.
- `posDef_fourBlock_of_threeDominators_of_primitiveTie`: at a primitive tie
  the preceding singularity is impossible because every atom is heavy.
  Therefore ANY four-block with three dominating removals is positive
  definite; the earlier two-block disjunction was unnecessarily weak.
- `exists_aboveShell_of_negativeTriangle_threeDominators_of_primitiveTie`
  packages this with the partial-shell balance: a negative triangle and its
  three dominating four-block removals automatically produce a complementary
  atom strictly above the inverse shell.
- `exists_partialShellEscape_of_twoCircuitFans`: the exact-one-cross bowtie of
  entry 102 is consumed in all four orientations.  The crossing circuit is
  the negative missing triangle; the other fan provides two removals and the
  crossing pair provides the third.  Hence the matching/two-fan horn produces
  the same explicit partial-shell witness as the dependent positive-triangle
  horn.
- `exists_partialShellEscape_of_dependentPositiveTriangle` and its positive
  triangle consumer now retain the negative missing-removal determinant in
  their conclusions.
- **GLOBAL THREE-BRANCH ATLAS:**
  `primitiveTie_enemy_or_partialShell_or_kFourIncidence` proves that every
  primitive `(6,3)` tie has at least one of exactly these available outputs:

  1. an independent negative completion through a positive pair;
  2. a negative triangle inside a positive-definite four-block with a
     complementary atom of inverse-block reading strictly above one;
  3. an independent weak positive triangle whose three distinct circuit
     completions exhaust the complementary labels (the exact `K4` incidence),
     together with all three circuit fan laws.

The positive graph, matching incidence, and dependent-triangle case are now
fully consumed; they are no longer separate proof lanes.  What remains is to
kill these three outputs.  Branch 1 is the independent-enemy coexistence
frontier.  Branch 2 must use weighted Parseval/tie data (the free exchange
selector is exactly refuted in entry 99).  Branch 3 needs semantic
normalization/exhaustion into the exact twin or symmetric small tube, both of
which are already locally tie-free.

Next action: attack the weighted partial-shell branch jointly with its two
outside atoms, or build the `K4` normalization bridge.  The global pair family
and independent-enemy coexistence remain open; `GtzWeighted 6 3` is not yet
proved.

## 2026-08-30 (one-hundred-fifth entry): the positive graph is fully consumed into three branches

- [K] Further strengthening of
  `Gtz/Wave/PositivePairCircuitIncidence.lean`, full gate green at 10,540
  jobs, all new pins exactly `[propext, Classical.choice, Quot.sound]`.
- `outside_orthogonal_pair_of_threeDominators_of_fourBlock_not_posDef` now
  exports the full equality `leverageOf(g_outside)=1`, not only the two
  orthogonalities.  The nonzero kernel reading makes the equality immediate
  from `probe = (g_outside.probe) g_outside`.
- `posDef_fourBlock_of_threeDominators_of_primitiveTie`: the leverage-one
  equality contradicts the all-heavy theorem.  Therefore, at a primitive
  tie, EVERY four-block with three dominating erase-one triples is positive
  definite.  No second four-block is needed.
- `exists_aboveShell_of_negativeTriangle_threeDominators_of_primitiveTie`
  combines this strict four-block fact with the exact weighted partial-shell
  balance.
- `exists_partialShellEscape_of_twoCircuitFans` consumes all four
  exact-one-cross orientations of the bowtie.  The crossing circuit supplies
  the negative missing triangle and the two fan laws supply the other three
  dominating removals, so the two-fan branch always produces an explicit
  partial-shell above-one witness.
- The dependent-positive-triangle producer now retains its negative missing
  determinant, so the two sources have the same output.
- **GLOBAL THREE-BRANCH THEOREM:**
  `primitiveTie_enemy_or_partialShell_or_kFourIncidence` proves that every
  primitive tie yields:

  1. an independent enemy through a positive pair; OR
  2. a negative triangle in a positive-definite four-block, with one of the
     two complementary atoms strictly above the inverse shell; OR
  3. the exact `K4` circuit incidence with its three circuit fans.

  Thus the positive graph, matching, bowtie, and dependent-triangle cases are
  entirely consumed; only these three geometries remain.
- [H] **CLOSED ONE-OUTSIDE DOOR.**  Even adding the actual weak fan exchange
  does not make a free selector true.  Use the same planar trine block as
  entry 99, the heavy block atom `v=(0,0,2)`, and

      z = (sqrt(3)/2, -1/2, sqrt(6)).

  The total block gap is `diag(1/2,1/2,3)`, `|z|^2=7`, and the exchange
  removing the third trine atom and `v` is PSD singular (in the adapted basis
  it is `0 directSum [[2,sqrt(6)],[sqrt(6),3]]`).  The other five exchange
  determinants are exactly `-5/4,-2,-9/4,-2,-9/4`.  Hence one outside atom,
  even with the prescribed weak exchange, cannot kill the partial shell.
  The remaining proof must consume BOTH outside atoms and their weighted
  Parseval balance.  This exact witness is hand-derived and not yet a kernel
  fixture, so it is graded `[H]`.

Next action: derive the joint two-outside identity/inequality for the partial
shell; single-outside exchange selection is closed.  In parallel, the `K4`
branch still needs semantic normalization into the exact twin or symmetric
small tube.  The independent-enemy coexistence and global pair family remain
open; `GtzWeighted 6 3` is not yet proved.

## 2026-08-30 (one-hundred-sixth entry): one prescribed weak exchange still does not kill the partial shell

- [K] Extended `Gtz/Wave/PartialShellExchangeRefutation.lean`, full gate
  green at 10,541 jobs; all ten new pins have exactly
  `[propext, Classical.choice, Quot.sound]`.
- The exact outside vector is

      z = (sqrt(3)/2, -1/2, sqrt(6)),     |z|^2 = 7,

  against the planar trine plus heavy normal block of entry 99.
- `partialShellWeak_fixedExchange_eq_rankOne`: the exchange removing block
  atoms `2,3` is exactly the rank-one atom matrix of

      (sqrt(6)/2, -sqrt(2)/2, sqrt(3)).

  Hence `partialShellWeak_fixedExchange_posSemidef` and
  `partialShellWeak_fixedExchange_det_zero` prove that the prescribed fan
  exchange is genuinely weak PSD and singular.
- `partialShellWeak_otherExchange_det_neg`: every other distinct removal pair
  has negative determinant.  Up to order, the five values are exactly
  `-5/4,-2,-9/4,-2,-9/4`; therefore no other exchange is positive definite.
- `partialShellWeakOutside_not_parallel` proves that `z` is parallel to none
  of the four block directions.
- `partialShell_oneWeakExchange_selector_counterexample` packages the
  positive block, heavy/nonparallel outside vector, one prescribed weak
  exchange, and refusal of all five alternatives.

**KERNEL CLOSED DOOR.**  Even the actual one-outside fan condition does not
kill a partial shell.  A valid proof must consume BOTH complementary atoms
simultaneously and the exact weighted Parseval balance between their centered
inverse readings.  Entry 105's hand-derived control is superseded by this
kernel fixture.

Next action: derive the joint two-outside constraint; no one-outside selector
is worth pursuing.  The `K4` normalization, independent-enemy coexistence,
and global pair family remain open; `GtzWeighted 6 3` is not yet proved.

## 2026-08-30 (ninety-seventh entry): the Klein-symmetric family is a kernel design with eight exact orbit criteria

- [K] `Gtz/Wave/SymmetricCollapseFamily.lean`, gate green at 10,535 jobs,
  eleven pins, all `[propext, Classical.choice, Quot.sound]`.
- `posDef_fin_three_iff`: a symmetric real `3 x 3` matrix is positive
  definite iff its three leading principal minors are positive, in both
  directions.  The backward direction is the exact LDL identity
  `a m2 Q = m2 (ax+by+cz)^2 + (m2 y + (ae-bc) z)^2 + a det z^2`.
- `SymmetricCollapseData`: eight real fields (`bp bq wq wn ap an ta tb`),
  three positive weights and three diagonal Parseval equations.  `design` is
  a genuine `WeightedDesign 6 3`; `isParseval` is proved entry by entry.
- The Klein group has eight orbits on the twenty triples.  The eight gaps are
  explicit polynomial matrices `gapWGB, gapWGA, gapBFW, gapBFA, gapWBA, gapWBE,
  gapWAE, gapBAE`, and `subsetSum_*` identifies each with
  `subsetSum d.design C - 1` at a representative `C`.
- Six determinants factor as one scalar times one `2 x 2` determinant
  (`det_gapWGB` and the other block orbits).  The two corner determinants are
  the polynomials `detWBA` and `detWBE`, mirror images in the one odd term
  `2 an ap bp bq wn wq`.
- Eight criteria `gap*_posDef_iff`, each three polynomial inequalities.  For
  example `{w,g,b}` is strict iff `1 < bp^2`,
  `0 < (bp^2-1)(2wq^2+bq^2-1) - bp^2 bq^2` and `1 < 2 wn^2`.
- `not_isTie_of_orbitStrict`: a strict orbit excludes a tie of the design.
  `SymmetricCollapseLocalKill bound` is the named local target (every member
  with `ta, tb <= bound` has a strict orbit), with its corollary
  `not_isTie_of_symmetricCollapseLocalKill`.

The fourth-order law of entry eighty-nine is now a statement about eight
explicit polynomial systems in eight real unknowns with three equations.  The
local kill is the Prop `SymmetricCollapseLocalKill`, stated and not proved.

Next action: the multi-scale proof of `SymmetricCollapseLocalKill` at some
explicit bound, by the hierarchy of entry eighty-nine (two syzygies, then the
order-`tau^2` linear program of value `64/3`), with the remainders bounded in
the eight polynomial criteria.  The global pair family, interior branch B and
`GtzWeighted 6 3` remain open.

## 2026-08-30 (one-hundredth entry): the corner-minor chain at the singular point is empty, with an exact certificate

- [M] The enemy value of the symmetric family obeys a product law over the
  weight square: `-64 (ta tb)^2` at `(ta, tb) = (0.01, 0.04), (0.04, 0.01),
  (0.01, 0.16), (0.005, 0.1), (0.02, 0.2)` and their mirrors, with the four
  active orbits equalized.  The margin vanishes on the two faces `ta -> 0`
  and `tb -> 0`, where the four-atom core is a symmetric `(4,3)` tie
  (`q = 1/6 + tb/3` on the face `ta = 0`).  Script `symmetric_face_map.py`.
- [M] The family has the involution `(ta, tb, bp, bq, ap, an, wq, wn) ->
  (tb, ta, ap, an, bp, bq, wn, wq)` (the axis swap `q <-> n`), which
  interchanges the spikes and the ghosts and maps orbits `WGB <-> WGA`,
  `BFW <-> WAE`, `BFA <-> BAE` and fixes the two corner orbits.  The Klein
  orbits are `{wgb, wgf}`, `{wga, wge}`, `{bfw, bfg}`, `{bfa, bfe}`,
  `{wba, gfa, gbe, wfe}`, `{wbe, gfe, gba, wfa}`, `{wae, gae}`, `{bae, fae}`.
- [M] In the scaled chart `alpha = ap^2 - 2`, `k = 6 tb bq^2 - 1`,
  `zeta = an^2 - 1`, six orbit conditions are tight at the singular point
  `(0, 0, 0)`.  At the enemy, the three block minors force
  `alpha >= -8 ta - 2 tb + 32 ta^2 + 16 ta tb`, the corner `(p,q)` minor forces
  `alpha <= -8 ta - 2 tb + 32 ta^2 - 8 tb^2`, and `k = 4 ta/3 + 2 tb`,
  `zeta = 2 tb` to first order.  Scripts `local_system2.py`, `local_cert3.py`.
- [K] `Gtz/Wave/SymmetricCollapseChain.lean`, gate green at 10,538 jobs,
  eight pins, all `[propext, Classical.choice, Quot.sound]`.
- The four scaled polynomials `scN1, scN3, scN4, scN5` and the exact chain
  `scP_eq`, `scR_eq`, `scGt_eq`, `scW_eq`, with the certificate
  `scW = 8 tb (2ta + tb)(1 - tb)(32 ta^2 + 8 ta tb - 10 ta + tb^2 - 2 tb + 1)`.
- `scChain_empty`: in the tube `ta, tb <= 1/40`, `|alpha|, |k|, |zeta| <= 1/4`
  the four scaled quantities cannot all be nonpositive.
- `bridge_wgb`, `bridge_bfw`, `bridge_bfa`, `bridge_wba`: the block minors and
  the corner minor of the design equal the scaled polynomials up to the
  positive factors `4 tb tw`, `2 tb tw^2 / tw`, `tb`, `2 tb^2 tw / tb`
  (`linear_combination` against the three Parseval equations).
- `cornerMinor_pos_of_blocks_fail`: in the tube, three failed block orbits
  give a strictly positive corner minor.  `detWBA_nonpos_of_blocks_fail`
  and its mirror: the corner orbits then fail only through their determinants.
- The named residual `SymmetricCollapseDetResidual` (blocks fail and both
  corner determinants nonpositive is impossible in the tube) and
  `orbitStrict_of_inTube_of_detResidual`: the tube is tie-free under it.

The corner determinant is tight to first order as well
(`4 tb tw det = even + Omega`, `Omega^2 = 8 A Z q (1-2q)(1-2 ta A)(1-2 ta Z)`,
with `det ~ (alpha + 8 ta + 2 tb - 32 ta^2)/3` at the pinned `k, zeta`), so the
determinant branch closes at second order with margin `16 ta tb / 3`.  Its
polynomial form `E = even^2 - Omega^2` is quadratic and convex in `k` and in
`zeta`, so the maximum over the windows sits at a corner of the box
`[k_lo, k_hi] x [zeta_lo(k_lo), zeta_hi]`, each window width proportional to
`-scR`.  Script `det_branch.py`.

Next action: the determinant residual, by the corner-of-the-box argument
with exact certificates of the same shape as `scW_eq`.  Then the involution
in kernel, and the far region of the family.  The global pair family,
interior branch B and `GtzWeighted 6 3` remain open.

## 2026-08-30 (one-hundred-fourth entry): the exact structure behind the determinant branch

Entry one-hundred-three records the landing (commit 435b0309).  This entry
records the derivation, for the far region and for the asymmetric neighborhood.

- [M] At `tb = 0` the block resolvent factors with discriminant exactly one:
  `scR|tb=0 = ((1+4ta) alpha + 8ta)(2 ta alpha - 1 + 4ta)`.  The tie of the
  face `tb = 0` (ghosts on a `(4,3)` tie) is the RATIONAL curve
  `alpha = -8ta/(1+4ta)`, that is `ap^2 = 2/(1+4ta)`.  At `ta = 0` the face
  tie is `alpha = -2tb`.  Both curves divide the anchor value `T0` and the
  eliminant `Delta` exactly: `T0 = u tau1 + tb tau0 = w S + ta Tp`,
  `Delta = tau0 v - rho tau1 = -w G + ta H` (remainders zero).
- [M] The window widths of `k` and `zeta` are exactly proportional to `-scR`
  (`(-pk) n1 <= Q`, `(-c1)(-c3) n4 <= Q`, `Q = -(4/3) ta tb scR`), so any
  window bound of the form `K (-scR)` cancels identically in the two
  eliminations.  The certificate needs no knowledge of `K` beyond
  `-tau1 + K v > 0` and `-S + K Rw > 0`.
- [M] The final obstruction `Fin = H (-S) - Tp G` is `1024/81` at the point
  and at least `5.68` on the tube `|alpha| <= 1/4`, `ta, tb <= 1/40`; its
  triangle sum is `5.02` on the small tube, so `Fin >= 7.62` there.  The
  margin of the branch is `tb Delta ~ (128/9) ta tb` in the units of the
  anchor, against the corner-minor branch margin `8 tb (2ta + tb)`.
- [M] Truncated expansions are NOT uniform in the corner `tb << ta^2`
  (a `-128 ta^3` artifact appears when the `a2 alpha^2` term of `scR` is
  dropped).  Only exact identities along the face curves are uniform.
- Scripts: `det_anchor.py`, `det_delta.py`, `det_final.py`, `det_sizes.py`,
  `det_bridges.py`, `gen_det_module.py`, `gen_det_part2.py` (session
  scratchpad).  The bounds file is generated: canonical monomial form,
  chunks of thirty-six terms, one `abs_add_le` chain for each chunk.

Open in the symmetric family: the far region (shapes outside the small tube
with light weights), the larger tube constants, and the involution in kernel.
Open beyond it: the asymmetric neighborhood of the singular point in the full
fourteen-dimensional space, the normalization of a collapsing primitive tie
into the tube, R1, R2 and `GtzWeighted 6 3`.

Next action: the asymmetric neighborhood.  The Klein group acts on the full
space near the point; the symmetric family is its fixed locus.  The plan is
the same chart with the anti-symmetric coordinates added, the same anchor
expansion, and the same two eliminations with the anti-symmetric terms priced
by the exact twin radius of `CollapseTwinAtomDrift`.

## 2026-08-30 (one-hundred-fifth entry): the involution of the symmetric family is kernel, and the mirror tube is tie-free

- [K] `Gtz/Wave/SymmetricCollapseSwap.lean`, gate green at 10,541 jobs, six
  pins, all `[propext, Classical.choice, Quot.sound]`.
- `posDef_fin_three_iff'`: Sylvester in the order `p, n, q`, by reindexing
  with the transposition `swapQN` and `Matrix.PosDef.submatrix`.
- `SymmetricCollapseData.swap`: `(bp, bq, wq, wn, ap, an, ta, tb) ->
  (ap, an, wn, wq, bp, bq, tb, ta)`, an involution (`swap_swap`).  The eight
  criteria transport: `{w,g,b} <-> {w,g,a}`, `{b,f,w} <-> {w,a,e}`,
  `{b,f,a} <-> {b,a,e}` (the second pair needs `same_sign_of_block_pos`), and
  the two corner orbits are fixed, because the swap replaces the `(p,q)`
  leading minor by the `(p,n)` leading minor and both determinants are
  invariant polynomials (`detWBA_swap`, `detWBE_swap`).
- `orbitStrict_swap_iff`, `orbitStrict_of_swap_inTubeSmall`,
  `not_isTie_of_swap_inTubeSmall`: the mirror tube around the swapped
  singular point `(ta A, ta Z, q) = (1/2, 1/6, 0)` is tie-free.
- [M] Strictness atlas of the share cube `(ta A, ta Z, q)` at
  `(ta, tb) = (0.01, 0.01), (0.002, 0.01), (0.01, 0.002)` on a grid of step
  `0.02`: every grid point has a strict orbit.  The generic region is covered
  by `{b,a,e}` and `{b,f,a}` (8,000 points each), the four block orbits cover
  the edges, `{w,b,a}` the two singular edges.  The worst grid margins
  (`0.005` to `0.02`) sit on the edges `ta A = 0` and `ta A = 1/2` through
  the two singular corners.  Script `far_atlas.py`.

The far region of the family (light weights, shapes outside the two tubes)
is measured strict with first-order margins.  Its kernel proof is a finite
case tree over the share cube, with the two tubes at the corners.

Next action: the anti-symmetric directions at the singular point (the
numerical structure of the first-order orbit splits and the second-order
terms on their joint kernel), then the far region.

## 2026-08-30 (one-hundred-sixth entry): the anti-symmetric directions at the singular point are stable

- [M] At `tau = 0.01` the precise symmetric optimum is
  `(A, Z, q) = (1.90305768, 1.01998687, 0.17223235)` with objective
  `7.41e-7` (`64 tau^4 = 6.40e-7`) and eight triples equalized: the orbits
  `{b,f,w}`, `{w,g,b}`, `{w,b,a}`.  Script `antisym_study2.py`.
- [M] In the raw chart (six atoms and six weights, then normalization and
  whitening) the symmetric subspace has dimension nine and its complement
  fifteen.  The first-order split map of the eight active triples on the
  complement has rank five (singular values `87.6, 2.5, 2.0, 1.4, 1.2`), so
  the joint kernel of the active splits has dimension ten, three of which
  are rotations.
- [M] Adversarial minimization of the max-min objective over the complement
  (radius `0.003`, `0.02`) and over the full raw space gives
  `8.4e-7`, `4.4e-5` (anti-symmetric) and `9.4e-7`, `2.3e-6` (full), all
  above the symmetric value `7.4e-7`: the symmetric point is a local minimum
  of the enemy's objective in the full space.  The anti-symmetric directions
  do not help the enemy, at first order (the splits) or at second order (on
  the joint kernel).

Next action: the far region of the symmetric family as a finite case tree
over the share cube, with the two tubes at the corners and the involution to
halve the tree; then the anti-symmetric neighborhood by the orbit-average
argument (the orbit maximum is at least the orbit average, which is
Klein-invariant and hence even in the anti-symmetric deviation).

## 2026-08-30 (one-hundred-seventh entry): the mirrored free partial-shell fixture is killed by strict weights

- [K] `Gtz/Wave/PartialShellExchangeRefutation.lean`, full gate green at
  10,541 jobs; all four new pins have exactly
  `[propext, Classical.choice, Quot.sound]`.  The second outside vector is the
  exact mirror

      z' = (-sqrt(3)/2, 1/2, sqrt(6)).

  For the six directions consisting of the planar trine, the length-two
  normal, `z`, and `z'`, `partialShellWeakMirror_weight_rigidity` solves the
  normalized moment equation without any sign assumptions on the weights.
  Its unique solution is

      (t0,t1,t2,t3,t4,t5) = (0,0,1/2,0,1/4,1/4).

  Therefore `partialShellWeakMirror_no_positive_weights` proves that the
  mirrored completion of `partialShell_oneWeakExchange_selector_counterexample`
  is not a weighted design with strictly positive weights.  This is the first
  exact fixture in this partial-shell sublane whose obstruction genuinely
  consumes strict positivity rather than inverse-shell geometry alone.
- [K] Search correction: the general joint two-outside constraint was already
  stronger and already landed.  `circuitPlane_weight_eq_threeFan_lorentzExcess`
  gives the exact four-term Lorentz balance for all three weak completions;
  `exists_oneTwentyFivePair_enemy_or_intrinsicCircuitAtlas` gives its global
  intrinsic collar.  A new two-update inverse-reading identity here would be
  duplicate infrastructure, not progress.

**LANE MERGE.**  The remaining partial-shell degeneration is exactly the
merge boundary of the intrinsic Lorentz collar: as the circuit-plane weight
vanishes, the weak completions approach the reverse-Cauchy equality stratum,
hence a parallel split of a classified `(5,3)` tie.  The family split
obstruction is therefore the boundary closure of the unconditional circuit
atlas, not a separate experiment.

Next action: generalize `diamond_split_obstruction` from the diamond point to
the full classified primitive `(5,3)` `(2,2,1)` family, first by extracting
the denominator-free two-null-vector determinant in the canonical class
coordinates.  Do not extend the uninhabited four-block leaf or duplicate the
already-landed Lorentz balance.  R1, the interior of R2, and
`GtzWeighted 6 3` remain open.

## 2026-08-30 (one-hundred-eighth entry): primitive mirror swaps have a strict orientation

- [K] `Gtz/Wave/DiamondNeighborhoodMirror.lean`, full gate green at 10,541
  jobs; the new pin has exactly `[propext, Classical.choice, Quot.sound]`.
  The new theorem
  `mirror_reading_sq_lt_of_primitive` says that at any primitive rank-three
  design, if `C` has null probe `w`, replacing `p in C` by `q notin C` still
  weakly dominates, and `q` reads `w` nontrivially, then

      (g_p . w)^2 < (g_q . w)^2.

  It consumes no tie, second null probe, transverse-coercivity estimate,
  compactness, or small parameter.  The proof combines the exact landed
  wedge/read-gap inequality with the strictly positive pair area supplied by
  primitivity.  This is a strict first-order orientation on every live mirror
  contact, rather than another averaged multiplier statement.
- [K] Search correction to entry one-hundred-seven: the exact full-support
  spike endpoint over the complete `(5,3)` tie family was already closed,
  coordinate-free, by
  `EndpointSpike.sharedLinePairAtEveryTie_holds` and
  `EndpointSpike.endpointBottomTieExclusionFiveThree_holds`.  The theorem
  `EndpointSpike.no_sharedLinePair_of_spikedBottom` uses the two dependent
  planes and Parseval directly.  Therefore a new family-by-family endpoint
  calculation would duplicate a stronger theorem.  This does NOT close the
  quantitative near-parallel split: a tangent split is a bilinear atom
  perturbation, not the rank-one full-support spike of that endpoint theorem.

**STRICTLY SMALLER SPLIT RESIDUAL.**  On the near-parallel face it remains to
show that the live mirror contacts supplied by the classified `(2,2,1)`
family contain a closed exchange cycle whose strict orientations cannot all
hold.  The pointwise sign on every edge of that cycle is now kernel; only the
cycle extraction/compatibility is open.  This replaces the proposed raw
family determinant sweep as the first target.

Next action: extract the mirror-exchange graph of the eight weak dominators
of a classified primitive `(5,3)` tie, and combine the bilinear locks around
its smallest cycle with `mirror_reading_sq_lt_of_primitive`.  R1, the interior
of R2, finite stability at the merge, and `GtzWeighted 6 3` remain open.

## 2026-08-30 (one-hundred-ninth entry): the Klein-symmetric family is tie-free at all light weights

- [K] `Gtz/Wave/SymmetricCollapseFarRegion.lean`, gate green at 10,542 jobs,
  twelve pins, all `[propext, Classical.choice, Quot.sound]`.
- `symmetricCollapseLocalKill_holds : SymmetricCollapseLocalKill (1/100)`:
  every member of `SymmetricCollapseData` with `ta, tb <= 1/100` has a strict
  Klein orbit.  `not_isTie_of_light`: its design is not a tie.  This closes
  the local kill Prop of entries 97, 100, 103, and 105.  The collapse limit
  of the family, the two singular points, and the whole share cube at light
  weights carry no tie.
- The case tree.  WLOG `ta ap^2 <= 1/4` by the involution, because the two
  ghost `p`-shares sum to `1/2` (`parseval_p'`).  Case R1 (`bq^2 <= 1/2`):
  leaf R1a (`4 ta an^2 < 1 + 2ta + 2tb`) gives `{w,g,b}`, leaf R1b
  (`ap^2 > 1/2`) gives `{w,a,e}`, leaf R1c (`ap^2 <= 1/2`) gives `{w,b,a}`
  or `{w,b,e}`.  Case R2 (`bq^2 > 1/2`): the three block failures transport
  to the scaled chart (`blocks_fail_scaled_of_light`), the chain gives
  `P >= 0` and `R <= 0`, and `alpha >= -1/10` follows.  For `alpha <= 1/10`
  the `k` window and the `zeta` window put the point in `InTubeSmall`, and
  the determinant branch of entry 103 kills it.  For `alpha > 1/10` the
  leaves `{w,g,a}` (`an^2 <= 1/2`) and `{b,a,e}` (`an^2 > 1/2`) are strict.
- The two exact certificates of the far leaves.  Leaf R1c:
  `scEven_pos_of_edge`, the multilinear interpolation of the even corner
  determinant on the box `A in [0, 1/2]`, `q in [0, tb/2]`,
  `Z in [Z*, 1/(2ta)]`, with eight vertex values each at least
  `2 ta tb (1 - 2ta - 2tb)`.  Leaf `{b,a,e}`: from the failed `{w,g,b}`,
  `(-c1) k >= r1`, and the polynomial
  `(4A - 2)(-c1 + r1) - 6(-c1)(1 - 2tb - 2A ta + 4A tb)` is positive for
  `A >= 21/10` and `ta A <= 1/4` (minimum `0.141` on the region).
- What the theorem does not say: nothing about the (6,3) cell outside this
  eight-parameter family.  The family was the named candidate for a tie near
  the collapse limit (product law `-64 (ta tb)^2`, entry 97).  It is a kernel
  non-example at light weights.  The measured atlas of entry 105 is replaced
  by a case tree with ten leaves and no numerics.
- Lessons: `lt_or_le` and `le_or_lt` are absent in this Mathlib, use
  `lt_or_ge` and `le_or_gt`.  Telescoping coefficients for
  `linear_combination` remove the guesswork.  For a trilinear polynomial on
  a box the interpolation identity replaces a Bernstein table.

The frontier after this landing: the family is dead at light weights, the
whole (6,3) cell minus the family is untouched by it.  The stable
anti-symmetric directions of entry 106 say that the singular point is not a
tie in the full 14-dim space either, but only as a measurement.

Next action: lift the kill from the symmetric family to a neighborhood in
the full tie space.  The first kernel piece is the rank of the split map at
the singular point.

## 2026-08-30 (one-hundred-tenth entry): adjacent weak triples carry an exact two-null split obstruction

- [H, exact closed door] The exchange-cycle proposal of entry 108 is too
  weak by itself.  On one mirror edge the rational readings

      (p.w, q.w, p.w', q.w') = (1, 2, 2, 1)

  satisfy the bilinear lock `p.w * p.w' = q.w * q.w'` and BOTH strict endpoint
  orientations.  Independent copies can be placed around a formal graph
  cycle.  Thus neither the lock nor the pointwise orientations telescope;
  the missing shared datum is the ONE transverse split vector read by several
  null probes.  The next action of entry 108 is retracted.
- [M] The saved Newton continuation `split_obstruction_family.py` was rerun
  from the current workspace: 109 valid primitive `(5,3)` family ties, the
  diamond obstruction `0.67084`, and minimum `0.24472` at `t_min = 0.0292`.
  The obstruction remains positive and weakens only toward the weight
  boundary, reproducing the earlier family sweep exactly.
- [K] `Gtz/Wave/AdjacentSplitObstruction.lean`, full gate green at 10,543
  jobs; all eleven new pins have exactly
  `[propext, Classical.choice, Quot.sound]`.  Its denominator-free identity is

      [M e, y, x] = (a.e)[a,y,x] + (ell_e-1)[e,y,x],
      M = aa^T + ee^T + xx^T + yy^T - I.

  `adjacentFourGap_inverseBracket_ne_zero_of_right_dependent` and its
  `_left_dependent` mirror transport this through `M^-1`: when one classified
  opposite triple is dependent, a nonzero pairing or strict leverage excess
  leaves the other bracket nonzero.
- [K] `adjacentFourGap_inverse_nulls` turns removal readings one into the two
  literal null equations.  The two capstones
  `adjacentFourGap_twoNull_obstruction_of_right_dependent` and
  `_left_dependent` package the nulls with `[e,u,v] != 0`, exactly the rank-two
  transverse system measured by the family script.
- [K] New unconditional five-three content:
  `forall_posDef_gap_erase_of_isTie_fiveThree` proves that EVERY four-set of
  ANY `(5,3)` tie is positive definite.  The sharp dual is a rank-two tie,
  hence strictly all-heavy; `allHeavy_naimarkSharpDesign_iff` transports that
  back to all five co-atom four-sets.  No primitivity is needed.
  `posDef_fourSet_of_isTie_fiveThree` is the label-free card-four form.
- [K] `exists_adjacentDominator_twoNull_splitObstruction_fiveThree` consumes
  the free four-set theorem: two adjacent weak dominators and either local
  classified bracket branch produce actual nulls of the two triple gaps with
  a nonzero split determinant.  No coordinates or family parameters remain.

**STRICTLY SMALLER FAMILY RESIDUAL.**  It remains only to extract, for every
label of a primitive `(5,3)` tie, one adjacent weak-dominator pair satisfying
one of the two bracket branches.  The analytic and inverse-matrix content is
now kernel.  The extraction is finite matroid bookkeeping through the landed
sharp `(2,2,1)` class permutation, plus one nonzero-pairing choice at the
shared label.

Next action: land the sharp complementary bracket-zero IFF, use the `(2,2,1)`
class permutation to prove that the two shared-line triples are the only
dependent triples, then dispatch the five labels into the adjacent capstone.
R1, the interior of R2, finite stability away from the exact merge, and
`GtzWeighted 6 3` remain open.

## 2026-08-30 (one-hundred-eleventh entry): the exact split obstruction holds over the full primitive five-three tie family

- [K] `Gtz/Wave/FiveThreeSharpBracketPattern.lean`, full gate green at 10,544
  jobs; all nine new pins have exactly
  `[propext, Classical.choice, Quot.sound]`.
- `tripleBracket_eq_zero_iff_naimarkSharp_pairBracket_eq_zero`: for a primal
  `(5,3)` triple and its complementary sharp `(5,2)` pair, bracket vanishing
  is an IFF.  The proof exposes every factor of `naimark_bracket_law`: primal
  squared bracket, raw co-pair squared bracket, positive weights, positive
  sharp scales, and the invertible sharp whitener.  This closes the former
  one-way Gale dictionary.
- `canonicalFiveThreeBracketPattern_of_sharpClasses`: the canonical sharp
  class pattern `(0)(12)(34)` transports upstairs to EXACTLY two dependent
  triples, `012` and `034`, sharing label `0`; all other eight triples have
  nonzero brackets.  `exists_canonicalFiveThreeBracketPattern` removes the
  named dual, frame, classes and relabeling assumptions for every primitive
  `(5,3)` tie.
- `exists_twoNull_splitObstruction_at_atom_fiveThree`: for EVERY target atom
  of EVERY primitive `(5,3)` tie, there are adjacent weak dominators with
  null vectors `u,v` satisfying

      [g_target, u, v] != 0.

  The four nonshared labels use the strict leverage-excess branch of entry
  110.  At the shared label, `share_lt_one_of_isTie` and Parseval choose a
  nonorthogonal partner, so the pairing branch fires.  The eight independent
  triples dominate by `supportLawFiveThree_holds`; all four-set and inverse
  hypotheses were already removed in entry 110.

**EXACT FAMILY FRONTIER CLOSED.**  The numerical continuation and the
diamond-only rational certificates are now superseded at the qualitative
level: the common transverse split direction is killed at every interior
member of the classified family.  What remains is the finite stability
theorem converting a sequence of primitive `(6,3)` ties approaching a doubled
five-three tie into a nonzero common first-order split direction.  The family
obstruction that kills that direction is now entirely kernel.

Next action: formulate and prove the perturbation consumer.  Start with an
abstract finite-difference lemma: two atom copies converging to `g`, after
removing their longitudinal/weight component, yield one normalized transverse
direction; every adjacent weak-dominator refusal forces it orthogonal to the
two limiting null vectors.  Compactness plus
`exists_twoNull_splitObstruction_at_atom_fiveThree` then excludes the merge.
R1, the interior of R2, other compactification faces, and `GtzWeighted 6 3`
remain open.

## 2026-08-30 (one-hundred-twelfth entry): the symmetric circuit slice realizes the branch-three K4 incidence

- [K] `Gtz/Wave/SymmetricCollapseCircuitSlice.lean`, combined full gate green
  at 10,546 jobs,
  five pins, all `[propext, Classical.choice, Quot.sound]`.
- `circuitInvariant := wq bp an - wn bq ap`.  Twelve exact brackets of the
  family (`bracket_w_b_e` and the others).  `kFourIncidence_of_circuitInvariant_eq_zero`:
  with nonzero parameters on the slice, `{w, b, a}` is independent, its three
  pair completions `{w,b,e}`, `{w,a,f}`, `{b,a,g}` are circuits, and every other
  completion of the three pairs is independent.  This is exactly the `K4`
  incidence of branch 3 of `primitiveTie_enemy_or_partialShell_or_kFourIncidence`
  (entry 104), with the complement `{e, f, g}` as the three circuit atoms.
- `circuitInvariant_eq_zero_iff`: in the chart the slice is
  `(1/2 - q)(1/2 - ta A) Z = (1/2 - ta Z) q A`.  The singular point
  `(A, Z, q) = (2, 1, 1/6)` at `ta -> 0` satisfies it (`singular_point_on_slice`).
  So the `K4` corner of the atlas IS the singular point of entries 97 thru 109,
  and `circuitSlice_not_isTie_of_light` says the slice carries no tie at
  `ta, tb <= 1/100`.
- [M] Branch 3 in the frame of its dominating triple `{a,b,c}`: `H = (A^T A)^{-1}`
  with `I - H >= 0` singular, cross atoms `x in span(a,b)`, `y in span(a,c)`,
  `z in span(b,c)`, Parseval `diag(t) + X T_X X^T = H`, seven singular PSD
  dominators `K + w w^T >= e_k e_k^T`.  Scripts `branch3_probe*.py`,
  `branch3_refine.py`, `branch3_algebra*.py`, `branch3_margin4.py`.
- [M] A first probe found an interior near-tie of the stratum at `F = 1.28e-6`
  with all weights `>= 0.02`.  Gauss-Newton at 90 digits drove the residual to
  `6e-75`: a genuine tie, but with `x = a` exactly.  It is a classified
  primitive (5,3) tie with one atom split into two parallel copies, so
  `IsPrimitiveDesign` rejects it, and it is NOT in branch 3 (`acx` has the
  eigenvalue `-0.26` there).  Lesson: a tie search must exclude near-parallel
  pairs, or it finds the split (5,3) ties.
- [H from kernel ingredients] All nine mixed pairs (basis atom, cross atom) lie inside
  one of the seven dominators, so `pairGapMinor_nonneg_of_dominates` gives
  `(p . q)^2 <= (l_p - 1)(l_q - 1)` for them.  A parallel split in branch 3
  can therefore be approached only with unbounded leverage.  This excludes
  the bounded-leverage parallel-split degeneration; it does NOT prove that
  every degeneration of the full branch is a spike.
- [M] The seven singularity equations plus Parseval are consistent: a
  5-dimensional variety with generic all-heavy, PSD, positive-weight points.
  The seven determinants are dependent given Parseval (Jacobian rank 13).  The
  six fan singularities do NOT force `det(I - H) = 0`.  So branch 3 dies only
  through the ten cross-heavy triples.
- [M] Minimum of the cross-heavy margin on the variety with leverages `<= 20`:
  `0.032`, attained at the leverage cap, and the PD witness at every minimizer
  is the cross triple `{x, y, z}`.  With separation and weight floors every
  near-tie of the stratum has a spike.

**PLAN CORRECTION.**  Entry 104 asked for a "semantic normalization" of branch
3 into the exact twin or the symmetric small tube.  The twin (a parallel split)
is unreachable in branch 3 at bounded leverage.  The symmetric tube is the
right target, because the `K4` incidence is the circuit slice of the family
and the singular point sits on it.  The open content of branch 3 is the
5-dimensional tie variety near the spike corner, a size comparable to the
symmetric family.

Next action: the branch-3 tie variety near the singular point in the full
stratum (eleven shape parameters, seven singular dominators as hypotheses),
with the cross triple `{x, y, z}` as the candidate witness.

## 2026-08-30 (one-hundred-thirteenth entry): refused blocks now have an exact first-order split consumer

- [K] `Gtz/Wave/RefusalFirstOrderLimit.lean`, combined full gate green at
  10,546 jobs; all five new pins have exactly
  `[propext, Classical.choice, Quot.sound]`.
- `kernelIsLine_of_posDef_add_atomMatrix`: if `G u = 0`, `|u| = 1`, and
  `G + z z^T` is positive definite, then `ker G = R u`.  No sign assumption
  on `G` is needed.  This removes simple-nullness as a free hypothesis: the
  positive four-set of a `(5,3)` tie supplies it.
- `exists_unit_kernel_slope_nonpos_of_refused_firstOrder`: if `G >= 0` and
  every `G + eps_n B_n` is refused, with `eps_n > 0`, `eps_n -> 0`, and
  `B_n -> B`, then some unit `u in ker G` has `u^T B u <= 0`.  The proof is
  compactness of the refusal probes plus division by the positive finite
  scale; no eigenvalue derivative occurs.
- `nullProbe_slope_nonpos_of_refused_firstOrder` specializes this to a named
  simple null.  `velocity_dot_null_eq_zero_of_twoSided_refused_firstOrder`
  applies it to opposite atom first variations

      +/- (g h^T + h g^T).

  If both sides are refused and `g.u != 0`, then `h.u = 0` exactly.
- `exists_twoNull_splitObstruction_at_atom_fiveThree` is strengthened to
  export the six label inequalities and the two adjacent dominators.
  `exists_twoUnitSimpleNull_splitObstruction_at_atom_fiveThree` then gives,
  at every atom of every primitive `(5,3)` tie, adjacent dominators with unit
  nulls `u,v`, line kernels, nonzero target readings, and

      [g_target, u, v] != 0.

**THE ANALYTIC CORE OF THE SPLIT WEDGE IS NOW KERNEL.**  Once an actual
six-atom tie sequence is normalized so that its two copies have opposite
first variations around the merged atom, the two-sided theorem forces the
common split velocity orthogonal to both selected nulls.  Transversality to
the merged atom then contradicts the displayed bracket.

Open semantic step: extract that normalized nonzero transverse germ from a
general sequence of primitive `(6,3)` ties approaching a parallel split,
including removal of the common `(5,3)` tangent and control of unequal split
weights.  R1, the interior of R2, the other compactification faces, and
`GtzWeighted 6 3` remain open.

## 2026-08-30 (one-hundred-fourteenth entry): the K4 branch is uniformly separated at bounded leverage

- [K] `Gtz/Wave/KFourIncidencePairSeparation.lean`, full gate green at
  10,547 jobs; all five new pins have exactly
  `[propext, Classical.choice, Quot.sound]`.
- `kFourIncidence_mixedPairMinors_nonneg`: in the exact `K4` branch, let
  `a,b,c` be the basis triangle and `x,y,z` the three exceptional circuit
  completions.  Every one of the NINE mixed pairs lies in one of the other
  fan dominators, hence has nonnegative pair minor.  The theorem needs no tie
  or primitivity once the incidence/fan package is supplied.
  `kFourIncidence_mixedPairMinor_nonneg_of_mem` is the set-valued consumer.
- `leverage_sum_sub_one_le_crossNormSq_of_pairGapMinor_nonneg` reads the pair
  floor as

      l_p + l_q - 1 <= |p x q|^2.

  Thus two heavy mixed atoms have squared area strictly above one.
- `leverage_product_le_cap_sq_mul_crossNormSq`: if both leverages lie in
  `[1,L]`, then

      l_p l_q <= L^2 |p x q|^2,

  equivalently the normalized squared angular area is at least `1/L^2`.
  Consequently NO mixed basis--circuit edge of the K4 branch can converge to
  a parallel pair while the leverages stay bounded.

This makes the bounded-leverage part of Claude's branch-three observation
kernel.  It does not exclude spike escape, nor does it close the full
five-dimensional K4 variety.  Next action on this lane: use the nine floors
inside the frame/Parseval chart to force the cross triple `{x,y,z}` strict
under a leverage cap, then analyze the unbounded-leverage faces separately.

## 2026-08-30 (one-hundred-fifteenth entry): unequal split weights are no longer a semantic debt

- [K] `Gtz/Wave/WeightedSplitCentering.lean`, full gate green at 10,548 jobs;
  all ten new pins have exactly `[propext, Classical.choice, Quot.sound]`.
- The repository already had the covariance identity `mergeFrameDefect_eq`.
  The new vector laws identify the two centered atoms exactly:

      p - gbar =  tq/(tp+tq) (p-q),
      q - gbar = -tp/(tp+tq) (p-q),

  and `add_weight_smul_sub_mergedAtom_eq_zero` records their weighted mean
  zero.  Both coefficients are strictly positive in magnitude.
- `atomMatrix_add_smul_expansion` is the matrix identity

      A(g+s h)-A(g) = s(gh^T+hg^T) + s^2 A(h).

  The left/right centered expansions specialize it at the two weight ratios.
  `inv_scale_smul_atomMatrix_sub_mergedAtom_left` and its right mirror divide
  by a nonzero difference scale and leave an EXACT scale-linear remainder.
- `velocity_dot_null_eq_zero_of_weightedTwoSided_refused_firstOrder`
  generalizes entry 113 from equal `+/-` variations to arbitrary opposite
  positive factors.  `velocity_dot_null_eq_zero_of_mergedWeight_refusals`
  instantiates the canonical factors `tq/(tp+tq)` and `tp/(tp+tq)`.

**UNEVEN SPLITS NOW FEED THE SAME OBSTRUCTION.**  After centering at the
weighted merged atom and normalizing `p-q`, the two copies automatically
produce precisely the opposite first variations consumed by the refusal
limit theorem; the quadratic difference term is explicit and vanishes with
the split scale.

Remaining semantic work at the merge face: show that the common motion of
the other four atoms and of the merged five-atom design may be removed (or
annihilated by a full-support balanced multiplier), leaving the centered
two-copy germs above.  The unequal-weight algebra and the analytic refusal
step are both kernel.

## 2026-08-30 (one-hundred-sixteenth entry): every five-three tie is a strongly stationary global chart minimizer

- [K] `Gtz/Wave/FiveThreeTieChartStationarity.lean`, full gate green at
  10,549 jobs; all eight new pins have exactly
  `[propext, Classical.choice, Quot.sound]`.
- `chartObjective_eq_zero_of_isTie`: at EVERY size and rank a tie has chart
  objective exactly zero.  Its weak dominator gives the lower bound; if any
  block value were positive, `posDef_of_lambdaMinMat_pos` and the strict
  projection-block congruence would give a strict dominator.
- `chartPointOfDesign_isMin_of_isTie_fiveThree`: because `ChartGtz 5 3` is
  kernel, every chart point has nonnegative objective.  Thus every `(5,3)`
  tie is a GLOBAL minimizer.  The landed attainment calculus immediately
  gives `isChartStrongStationaryData_of_isTie_fiveThree`—the entire strong
  stationarity/covering bundle, with no new analytic hypothesis.
- `mem_chartArgmaxFamily_iff_tripleBracket_ne_zero_fiveThree`: at a primitive
  `(5,3)` tie the active chart triples are EXACTLY its independent triples.
  Forward uses strict chart/design congruence and the fact a dominator spans;
  backward is `supportLawFiveThree_holds`.  Combined with entry 111, the
  active family is precisely the eight cross-class complements.
- [M] `five_three_full_support_multiplier_probe.py`: 485 continued primitive
  ties over seeds 1, 5 and 9 all admitted a balanced multiplier strictly
  positive on all eight active triples.  Worst max-min coefficient was
  `0.01115607`; the margin decays toward the weight boundary, so no uniform
  all-family coefficient floor is expected without a weight floor.
- [M, 100 digits] The tempting product formula from the spike-shadow modules
  is FALSE for the primal `(5,3)` chart away from the diamond.
  `five_three_product_formula_high_precision.py` refines the first seed-1
  point to equation residual `3.27e-110`; the product multiplier has exact
  mass one but diagonal residual
  `0.0025412952960080289168200552749001273` and commutator residual
  `0.0007629765225266089947436267945860736`.  Do not transport that formula.

**STRICTLY SMALLER COMMON-MOTION RESIDUAL.**  Stationarity and the eight-block
active set are now free.  What remains is one family theorem: the balanced
multiplier cone of every primitive `(5,3)` tie meets the STRICTLY POSITIVE
orthant.  On each compact weight-floored part this should also give a uniform
one-sided coercivity rate through the already-landed
`exists_uniform_oneSided_coercivity_of_positive_balance`; the weight-boundary
requires the recursive layer.  This is the next action on the split lane.

## 2026-08-30 (one-hundred-seventeenth entry): the signed balance direction is the lift of the five-atom common quadric

- [K] `Gtz/Wave/FiveAtomQuadricChartDirection.lean`, full gate green at
  10,550 jobs; all eleven new pins have exactly
  `[propext, Classical.choice, Quot.sound]`.
- For a scaled Parseval frame `V`, `chartQuadricLift D Q := V Q V^T` is an
  injective map from physical forms to chart-range forms.  The lift is
  symmetric when `Q` is, satisfies `P A = A = A P`, and therefore commutes
  with the chart projection `P = V V^T`.
- Its diagonal is exact:

      A_ii = t_i g_i^T Q g_i.

  Hence a common quadric lifts to a zero-diagonal commuting form.
  `chartQuadricLift_recover_of_range` and
  `commonQuadric_of_nonzero_zeroDiagonal_rangeForm` prove the converse for
  every nonzero symmetric range-supported form.
- `exists_nonzero_chartBalanceDirection_fiveThree`: every `(5,3)` design has
  a NONZERO symmetric matrix with zero diagonal and

      P A = A = A P.

  This is the homogeneous direction of the balanced-multiplier equations,
  constructed without coordinates from `exists_commonQuadric_of_design_five`.
- [M] At generic continued ties the balanced system has rank seven and its
  feasible set is a line segment.  Only the four active triples complementary
  to cross-pairs between the two two-atom sharp classes move, with alternating
  signs; the other four coefficients are fixed positive.  This is exactly a
  `2 x 2` transportation interval.

**STRICTLY SMALLER POSITIVE-BALANCE RESIDUAL.**  Prove that the canonical
quadric lift lies in the span of the eight active tight projectors, with
support on the four pair-class-crossing triples and alternating sign pattern.
Then the actual positive row/column marginals, not the refuted closed product
formula of entry 116, feed `classPairProductTransportation` and produce a
strictly positive balanced multiplier.  The chart direction itself is now
kernel and unique up to the common-quadric scale on the generic family.

## 2026-08-30 (one-hundred-eighteenth entry): the canonical balance direction is a pure nonzero two-by-two cross block

- [K] `Gtz/Wave/FiveThreeQuadricPolarSupport.lean`, full gate green at
  10,551 jobs; both new pins have exactly
  `[propext, Classical.choice, Quot.sound]`.
- `quadric_polar_zero_of_primitive_dependent_triple`: if a symmetric form
  vanishes on three pairwise nonparallel dependent vectors, then every polar
  pairing among those three vectors is zero.  The proof writes the third as
  `alpha*u + beta*v`; primitivity makes both coefficients nonzero, and the
  quadratic identity forces `u^T Q v = 0`.
- Apply this to the two canonical dependent triples `012` and `034` of entry
  111.  `exists_canonical_crossBlock_chartBalanceDirection_fiveThree` gives
  a relabeling and a nonzero signed direction `A` with:

      A^T=A,  diag A=0,  P A=A=A P,
      A_0j=0 for every j,  A_12=A_34=0,

  and at least one of `A_13,A_14,A_23,A_24` nonzero.  Thus the direction is
  EXACTLY a nonzero `2 x 2` cross block between the two pair classes—no
  numerical rank statement or family coordinate remains.

**THE POSITIVE-BALANCE RESIDUAL IS NOW FOUR ENTRIES.**  It remains to express
this pure cross-block range form as the signed combination of the four active
tight projectors complementary to the four cross-class sharp pairs.  Once
that identity is landed, its alternating coefficients generate the whole
transportation segment; positivity of the actual row/column marginals gives
the required interior multiplier.

## 2026-08-30 (one-hundred-nineteenth entry): the pure cross block is exactly the strict checkerboard relation

- [K] `Gtz/Wave/FiveThreeCrossBlockProjectorRelation.lean`, full gate green at
  10,552 jobs; all five public pins have exactly
  `[propext, Classical.choice, Quot.sound]`.
- `eq_zero_of_twoByTwo_kernel_of_det_pos` isolates the algebraic engine: a
  symmetric two-by-two system with positive determinant has trivial kernel.
  The two square-balance helpers turn zero diagonal entries into strict sign
  information without a positivity hypothesis on the coefficients.
- `exists_strict_checkerboard_fourProjector_relation` closes the exact residual
  of entry 118.  For tight vectors on `013,014,023,024`, a nonzero symmetric
  pure cross-block form satisfying `P A = A` is

      A = d013 uu^T + d014 vv^T + d023 ww^T + d024 zz^T,

  and the coefficients obey

      d013 + d014 + d023 + d024 = 0,
      d013*d014 < 0,  d013*d023 < 0,  d013*d024 > 0.

  The proof first matches the four unique cross entries.  The four strict
  shared-pair chart minors kill every unmatched shared/diagonal entry, and the
  zero diagonals force the checkerboard signs.  No design, tie, compactness or
  numerical hypothesis occurs.
- [M] `five_three_crossblock_relation_probe.py`: 521 continued primitive
  `(5,3)` ties (seeds 17 and 29) passed the full `5 x 5` reconstruction and
  checkerboard test; worst Float64 identity residual `2.43e-12`.  This was the
  falsification gate, not an input to the proof.

**THE QUADRIC-SPAN QUESTION IS CLOSED.**  The remaining positive-balance
residual is semantic/convex: extract the four tight rows from the canonical
active blocks of every primitive `(5,3)` tie, then show one balanced point's
fixed four coefficients and the checkerboard transportation marginals place
the affine line through the STRICT interior of the eight-coordinate simplex.
Next action: land the canonical tight-row consumer; then measure/prove the
fixed-coefficient positivity rather than guessing a product multiplier.

## 2026-08-30 (one-hundred-twentieth entry): strong stationarity now feeds the checkerboard relation directly

- [K] `Gtz/Wave/FiveThreeCrossBlockTightRows.lean`, full gate green at
  10,553 jobs; all six new pins have exactly
  `[propext, Classical.choice, Quot.sound]`.
- `zeroTight013_rows`, `zeroTight014_rows`, `zeroTight023_rows`, and
  `zeroTight024_rows` extract the unit, support, and three scalar eigen-rows
  of the four canonical value-zero tight blocks.
- `target_ne_zero_of_twoByTwo_kernel_of_unit` is the coordinate engine: if one
  coordinate vanished, the other two would lie in the kernel of a strict
  two-by-two minor and hence vanish, contradicting unit norm.
- `exists_strict_checkerboard_relation_of_strongStationarity` consumes a
  strong chart-stationarity datum, membership of the four canonical active
  blocks, a pure range cross-block direction, and the four strict shared-pair
  minors.  It CHOOSES one tight vector on every active block and produces the
  exact four-projector relation with zero coefficient mass and strict
  checkerboard signs.  No tight vector and no coordinate nonvanishing remains
  as a free hypothesis.

**THE MATRIX/SELECTION HALF OF THE FIVE-THREE POSITIVE-BALANCE PROBLEM IS
KERNEL.**  The remaining convex statement is now isolated honestly.  Start
with the balanced multiplier supplied by strong stationarity for this same
selection.  The checkerboard vector moves only the four shared cross blocks.
It remains to prove that the other four multiplier coefficients are strictly
positive and that the four moving coefficients have strictly positive row and
column marginals; then the elementary `2 x 2` transportation interval contains
a point positive in all four entries.  The refuted product formula is not
needed.  Next action: measure these six marginal/fixed quantities over the
continued family, identify their exact diagonal/commutator producers, and land
the positivity lemma.

## 2026-08-30 (one-hundred-twenty-first entry): the checkerboard convex shift is unconditional

- [K] `Gtz/Wave/CheckerboardPositiveShift.lean`, full gate green at 10,554
  jobs; all three new pins have exactly
  `[propext, Classical.choice, Quot.sound]`.
- `checkerboard_parity_positive_of_live`: a nonnegative `2 x 2` table with a
  positive entry in every row and column has one whole checkerboard parity
  class strictly positive.
- `exists_pos_step_preserving_two` gives an explicit sufficiently small step
  preserving two positive coordinates.  Combining it with the sign split
  gives `exists_strictlyPositive_shift_of_checkerboard`: under

      dNW*dNE < 0, dNW*dSW < 0, dNW*dSE > 0,

  every live nonnegative `2 x 2` table admits one affine shift making ALL FOUR
  entries strictly positive.

**THE CONVEX TRANSPORTATION MECHANISM IS CLOSED.**  Together with entries
119--120, the only remaining `(5,3)` full-support multiplier content is the
design-side liveness statement for one balanced multiplier: the four moving
coefficients have a positive member in each row and column, and the four
nonmoving coefficients are positive.  Once those eight positivity readings
are proved, adding the landed zero-mass homogeneous relation preserves balance
and the theorem above makes the multiplier strictly positive on all eight
active blocks.  Next action: extract those readings from the stationary
assembly's diagonal and commutator equations; falsify each proposed producer
over the full continued family before mechanization.

- [M] `five_three_balance_liveness_probe.py`: over 579 additional continued
  primitive `(5,3)` ties (seeds 41 and 73), LP minimization over the ENTIRE
  balanced multiplier polytope forced every one of the four nonmoving
  coefficients and every moving row/column mass strictly positive.  Worst
  sampled forced values were respectively `0.04035` among fixed coefficients
  and `0.02645` among row/column masses; endpoint multipliers had one moving
  zero, never an adjacent pair of moving zeros.  Thus liveness is a property of
  the balance equations, not an artefact of the max-min selection.
- [M, negative control] The tempting spike-boundary class-pair block masses do
  NOT transport to the primal `(5,3)` chart.  At a continued tie the actual
  three block masses were `(0.38079,0.36815,0.25106)` while the rank-two
  spike formulas gave `(0.40575,0.39332,0.20092)`.  Do not revive the product
  or class-block formula.  The exact producer must be the primal diagonal and
  commutator system itself.

The next named residual is **FiveThreeBalancedMultiplierLiveness**: for the
canonical active pattern and the tight selection of entry 120, every balanced
multiplier has positive coefficients on `123,124,134,234` and positive mass on
each of the four rows/columns of `013,014,023,024`.  Its LP dual certificates
are the correct reconnaissance object; a closed rank-two product formula is
refuted.

## 2026-08-30 (one-hundred-twenty-second entry): diagonal-only liveness is exactly false

- [K] `Gtz/Wave/FiveThreeLivenessDiagonalRefutation.lean`, full gate green at
  10,555 jobs; all six new pins have exactly
  `[propext, Classical.choice, Quot.sound]`.
- The rational diamond multiplier

      (0, 0, 4/15, 0, 11/120, 11/40, 11/40, 11/120)

  is nonnegative, has total mass one, and its tight-projector assembly has
  every diagonal entry exactly `1/5`.  Its first moving row is dead: labels
  `0` and `1` both have coefficient zero.
- The missing equation is exposed exactly:

      (P Xi - Xi P)_{1,2} = -1/15.

  Hence `diamondDiagonalRowZero_not_commute` proves the assembly is not
  balanced.  This is a KERNEL counterexample to every proposal that tries to
  obtain moving row/column liveness from nonnegativity, unit mass, and the five
  weight-slice diagonal equations alone.
- [M] The same separation appeared in the LP: at the diamond, diagonal-only
  minimization makes every moving row/column mass zero, while the full
  commutator raises each forced minimum to `2/15`.  Fixed coefficients already
  retain a diagonal-only floor `11/120`, so the residual naturally splits:
  moving liveness is genuinely Grassmannian; fixed positivity may admit a
  weight-slice proof.

**NEXT EXACT TARGET.**  Extract the `(1,2)` and `(3,4)` commutator rows in the
canonical tight basis.  Under a dead moving row or column, combine them with
the strict shared-pair minors to force the rational-witness obstruction in
general.  Separately, derive fixed-coefficient positivity from the diagonal
system before spending commutation there.  The diagonal-only door is closed
and must not be retried.

## 2026-08-30 (one-hundred-twenty-third entry): the dead-row commutator has a manifestly positive square

- [M, broad] Canonical-from-sharp reconstruction parameterizes the whole
  primitive `(5,3)` tie family by the five positive weights with classes
  `(0)(13)(24)`.  Under each dead moving row/column, the diagonal equations
  make one shared-atom commutator entry INVARIANT over the remaining multiplier
  fiber.  Across 651 feasible dead-face solves from continued ties, the four
  identities held to relative error below `9.1e-13`:

      dead (0,1): comm01^2 = t0*t3^2 /
        (25*(1-t1)*(t1+t3)*(1-t1-t3)),
      dead (2,3): comm01^2 = t0*t1^2 /
        (25*(1-t1)*(t1+t3)*(1-t1-t3)),
      dead (0,2): comm02^2 = t0*t4^2 /
        (25*(1-t2)*(t2+t4)*(1-t2-t4)),
      dead (1,3): comm02^2 = t0*t2^2 /
        (25*(1-t2)*(t2+t4)*(1-t2-t4)).

- [M, 120 digits] `five_three_dead_row_formula_high_precision.py` rebuilt the
  canonical chart from a nonsymmetric rational positive weight vector through
  the sharp `(2,2,1)` projection, solved the dead-face diagonal systems, and
  checked all four square identities with residuals `6.1e-123`, `2.1e-123`,
  `7.6e-124`, and `2.5e-123`.
- [K] `Gtz/Wave/FiveThreeDeadRowCommSquare.lean`, full gate green at 10,556
  jobs; all three public pins have exactly
  `[propext, Classical.choice, Quot.sound]`.
  `fiveThreeDeadRowCommSquare_pos` proves the displayed rational expression is
  strictly positive from the four positive mass groups summing to one.
  `comm_ne_zero_of_sq_eq_fiveThreeDeadRowCommSquare` and its `False` consumer
  turn the semantic square identity plus commutation into the dead-row kill.

**MOVING LIVENESS IS NOW ONE IDENTITY, NOT AN INEQUALITY.**  The remaining
theorem on this half is `FiveThreeDeadRowCommSquareSemantic`: transport the
sharp `(2,2,1)` class chart to the primal chart and prove the four displayed
equalities.  No optimization, sign choice, or margin remains after that.  The
weight formula is manifestly positive and all four row/column cases follow by
class swaps.  Fixed-coefficient positivity remains the other half of
`FiveThreeBalancedMultiplierLiveness`.

## 2026-08-30 (one-hundred-twenty-fourth entry): the sharp rank-two chart is weight-polynomial class by class

- [K] `Gtz/Wave/RankTwoTieClassChartLaws.lean`, full gate green at 10,557
  jobs; all three new pins have exactly
  `[propext, Classical.choice, Quot.sound]`.
- `two_mul_classWeight_mul_projection_diagonal`: for a member `i` of a
  rank-two tie class of total weight `T`,

      2 T P_ii = t_i (T+1).

- `four_mul_classWeight_sq_mul_projection_sq_sameClass`: for two members of
  the same class,

      4 T^2 P_ij^2 = t_i t_j (T+1)^2.

- `four_mul_classWeights_mul_projection_sq_crossClass`: for members of
  distinct classes `A,B`,

      4 T_A T_B P_ij^2 = t_i t_j (1-T_A)(1-T_B).

  All three identities are division-free and coordinate-free.  They consume
  the landed class leverage law, the same-class parallel law, and the
  cross-class pair-gap flatness.  No square-root sign choice survives.

**THE SHARP-CHART INPUT TO THE DEAD-ROW FORMULA IS NOW KERNEL.**  What remains
inside `FiveThreeDeadRowCommSquareSemantic` is the sharp-duality inverse and
the tight-projector/diagonal elimination.  The sharp atom coordinates and
their arbitrary orientations have been removed: every even chart monomial
needed by the squared identity is now a polynomial in the five weights and
the three class totals.

## 2026-08-30 (one-hundred-twenty-fifth entry): the sharp total-gap inverse is a three-by-three Cramer system

- [K] `Gtz/Wave/RankTwoClassTotalGapReading.lean`, full gate green at 10,558
  jobs; all three new pins have exactly
  `[propext, Classical.choice, Quot.sound]`.
- `selectionClassLinearSystem_cramer` lands the complete adjugate of the
  canonical class system.  Its determinant is

      -a^2 (16 b^2 g^2 - 1),

  and all three solution coordinates are exported division-free.
- `selectionClassTotalGap_reading_system` proves that the six inverse readings
  of

      A(alpha) + 2 A(beta) + 2 A(gamma) - I

  satisfy that class system whenever the representative Gram is
  `selectionStratumPlaneGram a b g`.
- `selectionClassTotalGap_inverse_readings` composes the two and gives all six
  cleared formulas.  In particular the cross readings are

      a^2 D <alpha,G^-1 beta>  = a b (4g^2+1),
      a^2 D <alpha,G^-1 gamma> = a g (4b^2+1),
      a^2 D <beta,G^-1 gamma>  = -2a^2bg,

  with `D=16b^2g^2-1`, and the three diagonal readings are equally explicit.

**THE MATRIX-INVERSE DEBT IS CLOSED.**  The semantic dead-row formula no
longer needs a symbolic `5 x 5` inverse or even a symbolic `2 x 2` inverse.
The remaining calculation is finite substitution: use
`totalGapHat_apply` with these six readings to write the primal sharp chart,
form its eight kernel projectors, and eliminate the diagonal system on each
dead face.  Every denominator and every sign source is now named.

## 2026-08-30 (one-hundred-twenty-sixth entry): the actual sharp gap is the canonical class gap

- [K] `Gtz/Wave/FiveThreeSharpTotalGapClass.lean`, full gate green at
  10,559 jobs; both new pins have exactly
  `[propext, Classical.choice, Quot.sound]`.
- `totalGap_eq_selectionClassTotalGap_of_twoTwoOne` proves that after the
  canonical `(1,2,2)` relabeling the actual rank-two sharp design has

      totalGap = A(alpha) + 2 A(beta) + 2 A(gamma) - I.

  The proof uses only the landed equality of atom matrices within the two
  doubleton tie classes and permutation invariance of the five-label sum.
- `isUnit_det_selectionClassTotalGap_of_twoTwoOne` transports the existing
  positive-definite total-gap unit theorem to this canonical matrix.

**THE ABSTRACT-TO-ACTUAL GAP IS CLOSED.**  The six Cramer readings from entry
125 now apply directly to the sharp design used by `totalGapHat_apply`; no
coordinate-model equality remains to be assumed.  The next exact target is a
division-free `FiveThreeSharpHatClassReadings` module: expose the diagonal and
squared off-diagonal entries of `totalGapHat` at the three class
representatives, clear the canonical determinant, and eliminate orientation
signs before assembling the four dead-row commutator identities.

## 2026-08-30 (one-hundred-twenty-seventh entry): the sharp hat has orientation-free class squares

- [K] `Gtz/Wave/FiveThreeSharpHatClassReadings.lean`, full gate green at
  10,560 jobs; all four new pins have exactly
  `[propext, Classical.choice, Quot.sound]`.
- `scale_mul_totalGapHat_of_scale_mul_reading_eq` is the general division-free
  transport: a cleared inverse reading becomes the corresponding cleared
  co-weighted hat entry by multiplying by the two co-roots.
- `totalGapHat_classRepresentative_readings` applies entry 125 to the ACTUAL
  three representatives.  The key simplification is to use scalar parameters
  `signBeta*b` and `signGamma*g` rather than reorienting the vectors.  It
  exports all six diagonal/cross entries with

      scale = a^2 (16 b^2 g^2 - 1).

- `totalGapHat_classRepresentative_offdiag_sq` squares the three cross-entry
  formulas and spends `signBeta^2 = signGamma^2 = 1` and
  `coRoot_i^2 = 1-t_i`.  Its conclusions contain no orientation signs:

      (scale H_ab)^2 = (1-t_a)(1-t_b) [a b (4g^2+1)]^2,
      (scale H_ag)^2 = (1-t_a)(1-t_g) [a g (4b^2+1)]^2,
      (scale H_bg)^2 = (1-t_b)(1-t_g) [2a^2 b g]^2.

- `exists_totalGapHat_classRepresentative_offdiag_sq` consumes the canonical
  orientation theorem and packages positive `a,b,g`, the exact class surface
  `a^2+b^2+g^2+1 = 4a^2b^2g^2`, and all three square laws directly from any
  classified `(1,2,2)` rank-two tie.

**THE SHARP-HAT ENTRY DEBT IS CLOSED AT CLASS LEVEL.**  The next smaller named
residual inside `FiveThreeDeadRowCommSquareSemantic` is now the MEMBER
transport: express labels `2` and `4` through their same-class projection
squares and use the tight-row kernel equations to turn the eight active null
projectors plus the five diagonal assembly equations into one commutator
entry.  The resulting square must match `fiveThreeDeadRowCommSquare`; no
matrix inverse or orientation choice remains.

## 2026-08-30 (one-hundred-twenty-eighth entry): the primal projection is the complementary sharp hat

- [K] `Gtz/Wave/FiveThreeSharpProjectionClassReadings.lean`, full gate green
  at 10,561 jobs; both new pins have exactly
  `[propext, Classical.choice, Quot.sound]`.
- `projectionOfDesign_eq_one_sub_totalGapHat_naimarkSharpDesign` proves, for
  every design of at least two atoms and every named sharp frame,

      projectionOfDesign D = 1 - totalGapHat (naimarkSharpDesign F).

  The proof chooses a total-gap congruence internally, sharpens a second time,
  uses `naimarkSharpAtom_secondSharpFrame` to identify the round-trip chart
  entrywise, and then applies the landed sharp-chart complement theorem.  The
  congruence and second frame disappear from the statement.
- `exists_projectionOfDesign_classRepresentative_offdiag_sq_of_sharp`
  specializes this to a `(5,3)` tie whose sharp `(5,2)` design has the
  canonical `(1,2,2)` classes.  It exports positive `a,b,g`, the exact class
  surface, and the three entry-square formulas directly for the PRIMAL
  rank-three projection.  Off diagonal, `P_D = -H_sharp`, so the sign vanishes
  on squaring.

**THE CLASS-REPRESENTATIVE PRIMAL CHART IS NOW EXPLICIT.**  The semantic
dead-row calculation no longer needs to transport through a second sharp
frame itself.  Its remaining member-level debt is precisely the signed ratio
between labels `1,2` (and `3,4`) inside each sharp parallel class.  The
division-free projection laws of entry 124 determine the SQUARE of every such
ratio.  Next: land those member replacement square laws for `projectionOfDesign
D`, then eliminate the dead-face diagonal system and identify the commutator
square with entry 123.

## 2026-08-30 (one-hundred-twenty-ninth entry): all eight primal class-cross squares are explicit

- [K] `Gtz/Wave/FiveThreeSharpMemberProjection.lean`, full gate green at
  10,562 jobs; all six new pins have exactly
  `[propext, Classical.choice, Quot.sound]`.
- `exists_coRoot_mul_totalGapHat_member_eq` consumes the already-landed
  square-one scalar between two members of a rank-two tie class and proves the
  exact division-free column transport

      c_p H_{l,m} = sign * c_m H_{l,p}.

- `coWeight_mul_totalGapHat_member_sq` removes the sign:

      (1-t_p) H_{l,m}^2 = (1-t_m) H_{l,p}^2.

- `coWeight_mul_projectionOfDesign_member_sq_of_sharp` transports the same
  law to the primal projection through `P_D = 1-H_sharp`, for every left label
  outside the replaced pair.
- `scaled_sq_eq_of_coWeight_member_relation` is the exact positive-factor
  cancellation used to propagate a cleared representative formula to another
  member.
- `canonical_projection_memberReplacement_squares_of_sharp` exports the five
  canonical replacement identities for classes `{1,2}` and `{3,4}`.
- `exists_projectionOfDesign_allClassCross_sq_of_sharp` combines those five
  laws with entry 128 and determines ALL EIGHT cross-class squares

      P_01^2, P_02^2, P_03^2, P_04^2,
      P_13^2, P_14^2, P_23^2, P_24^2

  after one common clearing factor.  Every right side is the appropriate
  product `(1-t_i)(1-t_j)` times one of three class polynomials.  The theorem
  carries positive `a,b,g` and the exact class surface; no sign, orientation,
  inverse, whitener, or member choice survives.

**THE MEMBER-LEVEL SHARP TRANSPORT IS CLOSED.**  The only remaining content of
`FiveThreeDeadRowCommSquareSemantic` is now linear-algebraic elimination in
the PRIMAL chart: express the eight active null projectors from the tight-row
equations, impose the five diagonal assembly equations and one dead moving
row/column, then square the `(1,2)` or `(3,4)` commutator entry.  All chart
coefficients needed by that elimination now have kernel square formulas.

## 2026-08-30 (one-hundred-thirtieth entry): the primal gap is a co-root congruence of the sharp reading gap

- [H, exact CAS] `five_three_dead_row_symbolic_factor.py` reconstructed the
  first dead moving row in the LEAN class order `(0)(12)(34)`.  Each active
  triple block factors as `diag(c) (1-R_T) diag(c)`, with `c_i^2=1-t_i`; an
  adjugate column of `1-R_T` supplies an unnormalized null row.  Solving the
  five diagonal assembly equations with the first moving row dead gives a
  commutator independent of the remaining multiplier fiber.  After exact
  reduction by

      4 a^2 b^2 g^2 = a^2+b^2+g^2+1,
      a^2=(1-t0)/(2t0),
      b^2=(1-(t1+t2))/(2(t1+t2)),
      g^2=(1-(t3+t4))/(2(t3+t4)),
      sum t_i=1,

  SymPy returns exactly

      comm_01 = sqrt(t0) * t2 /
        (5 sqrt(1-t1) sqrt(t1+t2) sqrt(1-t1-t2)),

  and the squared residual against
  `fiveThreeDeadRowCommSquare t0 t1 t2` is the zero polynomial.  This is an
  exact symbolic confirmation, stronger than the prior 120-digit check, but
  remains [H] until the elimination itself is replayed in Lean.
- [K] `Gtz/Wave/FiveThreeSharpGapFactorization.lean`, full gate green at
  10,563 jobs; all four new pins have exactly
  `[propext, Classical.choice, Quot.sound]`.
- `chartStationaryGap_eq_coRoot_mul_coPairingGap` proves at every label pair

      M_D(i,j) = c_i c_j (delta_ij - coPairing_{D#}(i,j)).

- `chartStationaryGap_mulVec_coRootDescale` packages the matrix action:
  division by the positive co-roots conjugates the sharp co-reading gap into
  the primal chart gap.
- `chartStationaryGap_mulVec_coRootDescale_eq_zero` is the global-kernel
  consumer; `isChartTightDirection_coRootDescale_of_localKernel` is the
  load-bearing LOCAL version.  It assumes the co-reading equation only on the
  selected triple and therefore preserves the permitted off-support leakage.

**THE EIGENVECTOR DEBT IS REMOVED.**  The semantic calculation can now use
explicit `3 x 3` adjugate null columns in the class-reading gap; normalization
is the only remaining scalar, and multiplier rescaling absorbs it in the
assembly.  Next exact target: land the eight class-reading adjugate rows and
their local-kernel proofs, then replay the five-equation dead-face elimination
in a pure scalar module and compose it with this factorization.

## 2026-08-30 (one-hundred-thirty-first entry): the three class block null rows are universal polynomials

- [K] `Gtz/Wave/FiveThreeClassNullRows.lean`, full gate green at 10,564
  jobs; all three public pins have exactly
  `[propext, Classical.choice, Quot.sound]`.
- The common cleared reading scale and its six canonical readings are named,
  and the three block types are explicit `3 x 3` matrices.
- `selectionClassClearedOneEachGap_mulVec_null` proves

      K_one * (2abg, g, b) = 0.

- `selectionClassClearedDoubleBetaGap_mulVec_null` proves

      K_bbg * (-2bg, -2bg, 1) = 0.

- `selectionClassClearedDoubleGammaGap_mulVec_null` proves

      K_bgg * (1, -2bg, -2bg) = 0.

  All three are polynomial ring identities with NO positivity and NO class
  surface hypothesis.  They are substantially smaller than the adjugate
  columns from which they were discovered.

**THE EIGHT ACTIVE NULL DIRECTIONS NOW HAVE ONLY SIGN/RELABEL SEMANTICS LEFT.**
For an actual sharp tie, multiply each class slot by its global orientation
sign and, for labels `2` or `4`, its square-one member sign; embed the resulting
three entries on the selected triple and co-root-descale.  Entry 130 then makes
it a primal tight direction.  Next: land the raw representative coPairing
formulas by cancelling the positive co-roots from entry 127, extend them with
the two member signs, and package all eight semantic null rows.

## 2026-08-30 (one-hundred-thirty-second entry): all eight actual sharp local null rows are kernel

- [K] `Gtz/Wave/FiveThreeClassNullSemantic.lean`, full gate green at 10,565
  jobs; all twelve pinned capstones have exactly
  `[propext, Classical.choice, Quot.sound]`.
- `scale_mul_coPairing_of_scale_mul_totalGapHat_eq` cancels the two strictly
  positive co-roots from a cleared hat equation.
- `coPairing_classRepresentative_readings` thereby recovers the six RAW
  inverse-total-gap readings of the actual sharp tie.  No Cramer calculation
  is repeated.
- `coPairing_eq_mul_of_atoms_eq_smul` and the two landed member signs extend
  those readings to all labels.  `coPairing_allClass_readings` proves the full
  25-entry formula

      scale * C_ij = orientation_i orientation_j R_class(i),class(j),

  and `exists_coPairing_allClass_readings` supplies all seven scalar/sign
  parameters from any classified `(1,2,2)` tie.
- `selectionClassOrientationFactor_sq` proves every combined global/member
  factor squares to one.  Consequently
  `scale_mul_coPairingGap_eq_orientation_mul_labelGap` identifies the actual
  pulled-back reading gap as a diagonal sign conjugate of the canonical
  five-label gap, and `scale_mul_coPairingGap_orientedVector` transports its
  matrix action.
- `selectionClassReadingScale_pos` proves the Cramer scale is strictly
  positive on the open class surface; the identity used is

      scale = 3a^2 + 4b^2 + 4g^2 + 4.

- The eight canonical five-label rows `selectionNull013` through
  `selectionNull234` are each locally killed on their named triple.
  `coPairingGap_mulVec_selectionRelabeledOrientedVector` reindexes them, and
  `coPairingGap_eight_relabeledOriented_localKernels` exports ALL EIGHT local
  equations on the ACTUAL sharp design.

**THE SIGN/RELABEL SEMANTIC DEBT IS CLOSED.**  The next step does not compare
against an arbitrary eigenvector.  Strong stationarity quantifies over EVERY
tight selection, so normalize these eight explicit co-root-descaled rows,
prove their support/unit clauses, and choose them directly.  Rescale the
resulting balanced multipliers back to the unnormalized rows (zero support and
sign are preserved), then replay the exact five diagonal equations from entry
130.  The residual is now purely scalar normalization plus elimination.

## 2026-08-30 (one-hundred-thirty-third entry): the classified sharp tie supplies eight explicit primal tight directions

- [K] `Gtz/Wave/FiveThreeExplicitTightRows.lean` and the completed semantic
  tail of `FiveThreeClassNullSemantic.lean`, full gate green at 10,566 jobs;
  all nineteen new pins have exactly
  `[propext, Classical.choice, Quot.sound]`.
- `selectionClassClearedLabelGap` distinguishes the two labels inside each
  doubleton class.  Its actual pulled-back gap is a diagonal square-one sign
  conjugate, entrywise and as a matrix action.
- The eight canonical five-label rows are locally killed on exactly

      013, 014, 023, 024, 123, 124, 134, 234.

  `coPairingGap_eight_relabeledOriented_localKernels` transports all eight to
  the actual sharp design.
- `isChartTightDirection_normalizedDirection_of_localKernel` is the generic
  normalization lemma: a nonzero supported local chart kernel vector becomes
  an `IsChartTightDirection` at value zero.
- Support survives sign/relabel and co-root descaling; a nonzero canonical
  slot survives because both its orientation factor and co-root are nonzero.
  `chartStationaryGap_coRootDescale_localKernel_of_sharp` supplies the primal
  local kernel equation.
- `isChartTightDirection_of_explicitSharpNull` composes those four steps.
- `FiveThreeExplicitTightRowsData` carries the positive class parameters, all
  four square-one signs, the full coPairing table, and the eight normalized
  primal tight rows.  `exists_fiveThreeExplicitTightRowsData` constructs this
  data from every classified sharp tie.

**THE TIGHT-SELECTION DEBT IS CLOSED.**  Because
`IsChartStrongStationaryData` balances EVERY tight selection, downstream may
choose this exact eight-row selection.  No arbitrary null vector remains.
Next: define the eight unnormalized row-square norms, convert the balanced
unit multipliers `mu_T` to `nu_T = mu_T / norm_T^2`, and rewrite the five
constant-diagonal equations as the exact linear system used by the symbolic
elimination.  Then a dead moving row gives the commutator square of entry 130.

## 2026-08-30 (one-hundred-thirty-fourth entry): normalization is removed from the entire assembly

- [K] `Gtz/Wave/FiveThreeExplicitTightNorms.lean` and
  `Gtz/Wave/FiveThreeMultiplierRescaling.lean`, full gate green at 10,568
  jobs; all eleven new pins have exactly
  `[propext, Classical.choice, Quot.sound]`.
- `selectionRawTightRow_dot_self` proves the exact sign-free norm law

      raw(z) dot raw(z) = sum_i z_i^2 / (1-t_i).

- `selectionRawTightRow_apply_sq` gives every raw coordinate square, and
  `selectionExplicitTightRow_apply_sq` gives every normalized coordinate
  square by dividing by that norm.  `selectionRawTightNormSq_pos` licenses all
  divisions from one explicit nonzero slot.
- `smul_atomMatrix_normalizedDirection_eq` proves for every nonzero row

      mu * A(normalize q) = (mu/(q dot q)) * A(q).

- `chartMultiplierAssembly_normalized_eq_rescaled_raw` sums this identity:
  with `nu_T = mu_T/(q_T dot q_T)`, the normalized and raw assemblies are the
  SAME MATRIX.  `rescaledTightMultiplier_nonneg` and
  `rescaledTightMultiplier_eq_zero_iff` preserve the sign/zero support.
- `rawAssembly_diagonal_of_normalized` and
  `rawAssembly_commutes_of_normalized` transport the two stationarity halves
  verbatim.

**THE NORMALIZATION DEBT IS CLOSED.**  The remaining semantic work is finite
reindexing: prove that the primitive tie's active family is exactly the eight
mapped triples, choose `FiveThreeExplicitTightRowsData` as the strong
stationarity selection, restrict the balanced multiplier to `Fin 8`, and use
the assembly identity above.  After that, the five diagonal equations are
literally sums of the polynomial raw row squares from entry 131; no square
root or norm remains in the elimination.

## 2026-08-30 (one-hundred-thirty-fifth entry): stationarity is exactly the eight-variable polynomial system

- [K] `Gtz/Wave/FiveThreeActiveFamilyReindex.lean` and
  `Gtz/Wave/FiveThreeRawStationaryReindex.lean`, full gate green at 10,570
  jobs; all thirteen new pins have exactly
  `[propext, Classical.choice, Quot.sound]`.
- `fiveThreeActiveTriple : Fin 8 -> Finset (Fin 5)` names

      013, 014, 023, 024, 123, 124, 134, 234

  and is injective.  Relabeling preserves injectivity.
- `chartArgmaxFamily_eq_relabeledFiveThreeActiveFamily` proves the primitive
  tie's chart active family is EXACTLY those eight relabeled triples.  The
  proof pulls an arbitrary active triple back through the permutation, uses
  the landed ten-triple index, kills `012` and `034` by the two dependent
  brackets, and sends the other eight through the active/independent iff.
- `fiveThreeExplicitTightSelection` chooses the explicit row at each active
  block and zero elsewhere.  Strong stationarity balances it, and the generic
  `isChartStationaryData_univReindex` transports any injectively enumerated
  finite stationary family to `Fin n`.
- `exists_finEight_stationary_explicitFiveThreeRows` gives the exact `Fin 8`
  unit stationary datum.
- `FiveThreeRawStationaryData` stores its unit and raw multipliers, the
  rescaling equality, raw nonnegativity, zero-support iff, constant diagonal,
  and commutation.  `exists_fiveThreeRawStationaryData` constructs it for
  every primitive `(5,3)` tie with classified sharp labels.
- `fiveThreeExplicitRawRow_apply_sq` removes the last orientation/co-root
  syntax from each coordinate square.
- `fiveThreeRawStationary_diagonal_equations` expands all five diagonal rows
  into the EXACT eight-variable rational system used by the symbolic script:
  four one-each rows followed by the four doubled-class rows, with denominator
  `1-t_i` at coordinate `i` and right side `1/5`.

**THE SEMANTIC-TO-SCALAR REDUCTION IS CLOSED.**  No design, active-set,
eigenvector, sign, relabel, norm, or multiplier-selection debt remains before
the elimination.  The remaining theorem is now a pure scalar calculation:
under the five displayed equations, the class/weight laws, and a dead adjacent
pair `nu0=nu1=0`, compute the `(0,1)` entry of the raw commutator and prove its
square is `fiveThreeDeadRowCommSquare t0 t1 t2`.  The three other dead
row/column cases follow by swapping the two members of either doubleton class.

## 2026-08-30 (one-hundred-thirty-sixth entry): the first dead-row scalar elimination is kernel

- [K] `Gtz/Wave/FiveThreeDeadRowScalarElimination.lean`, full gate green at
  10,571 jobs; all seven pinned capstones have exactly
  `[propext, Classical.choice, Quot.sound]`.
- `fiveThreeDeadRowLinearComm` is the canonical raw `(0,1)` commutator after
  `nu0=nu1=0`.
- `fiveThreeDeadRowLinearComm_eq_eliminated` replays an exact five-row
  polynomial certificate.  With

      L = 10 a^3 b c0 c1 (8b^2g^2-1)(8b^2g^2+1),

  the certificate proves `L*C = L*C_elim`; its five coefficients are explicit
  moderate polynomials.  `fiveThreeDeadRowEliminationScale_pos` proves `L>0`
  from the open class surface, so cancellation is licensed.
- `fiveThreeDeadRowEliminatedComm_sq` removes all odd roots by passing to
  `A=a^2, B=b^2, G=g^2, Ci=ci^2`.
- The direct weight substitution was split before expansion:
  `fiveThreeDeadRowQ_weight_factor` factors the inner numerator polynomial,
  and `fiveThreeDeadRowSqDen_weight_factor` factors the squared denominator.
  Their two common factors are

      p = t0*beta - 2t0 + beta^2 - beta = -beta*gamma - 2t0,
      q = 3t0*beta - 2t0 + 3beta^2 - 3beta = -3beta*gamma - 2t0,

  hence nonzero.  `fiveThreeDeadRow_factored_cancel` cancels them without a
  giant normalization.
- `fiveThreeDeadRowEliminatedCommSq_eq_weight` consumes the three class-weight
  laws, five co-root squares, weight positivity and sum one, and proves

      C_elim^2 = fiveThreeDeadRowCommSquare t0 t1 t2.

**THE PURE SCALAR ELIMINATION IS CLOSED FOR THE FIRST DEAD ROW.**  The only
remaining bridge for this case is the actual commutator entry: pull the primal
projection and raw assembly back by `relabel`, conjugate both by the five
square-one orientation signs, and show their `(0,1)` commutator equals
`fiveThreeDeadRowLinearComm`.  Squaring removes the outer sign.  Then entries
123 and 136 compose directly with the raw commutation equation to contradict a
dead row.  The other three cases are member swaps of this landed calculation.

## 2026-08-30 (one-hundred-thirty-seventh entry): the first actual dead multiplier row is impossible

- [K] `Gtz/Wave/FiveThreeDeadRowSemanticBridge.lean`, full gate green at
  10,572 jobs; all ten public capstones have exactly
  `[propext, Classical.choice, Quot.sound]`.
- `signedRelabelMatrix_mul` proves that permutation pullback followed by
  conjugation with square-one signs preserves matrix multiplication.
  Consequently the actual primal projection and raw stationary assembly still
  commute in the canonical five-label frame.
- `fiveThreeCanonicalProjection_cleared_apply` and
  `fiveThreeCanonicalRawAssembly_apply` identify every entry of those two
  canonical matrices.  The former spends the landed sharp complement law and
  the full coPairing table; the latter cancels all four orientation factors.
- `fiveThreeCanonicalRawCommutator_zero_one_of_dead` expands the actual
  canonical `(0,1)` commutator under `nu0=nu1=0` and proves that it is exactly
  `fiveThreeDeadRowLinearComm`, with no remaining design, relabel or sign
  syntax.
- The class parameters stored in `FiveThreeExplicitTightRowsData` now retain
  their exact identities with the three sharp class excesses.  This lets
  `false_of_fiveThreeRawStationary_dead_zero_one` consume the rank-two class
  leverage laws, all five co-root square laws, the five cleared stationary
  diagonals, the scalar elimination, and commutation to prove

      not (rawMultiplier 0 = 0 and rawMultiplier 1 = 0).

  The contradiction is strict because the computed square is

      t0*t2^2 / (25*(1-t1)*(t1+t2)*(1-t1-t2)) > 0.

**THE FIRST MOVING ROW OF EVERY ACTUAL CLASSIFIED PRIMITIVE `(5,3)`
STATIONARY DATUM IS LIVE.**  This is an unconditional design theorem, not a
measured identity or an abstract scalar implication.  Next: transport the
same exact calculation across the member swap in each doubleton sharp class,
obtaining the other moving row and the two moving columns.  Then combine the
four live marginals with the landed checkerboard shift; fixed-coefficient
positivity remains the other half of `FiveThreeBalancedMultiplierLiveness`.

## 2026-08-30 (one-hundred-thirty-eighth entry): every moving row and column is live

- [K] `Gtz/Wave/FiveThreeMovingLiveness.lean`, full gate green at 10,573
  jobs; all ten public pins have exactly
  `[propext, Classical.choice, Quot.sound]`.
- `fiveThreeRawStationary_cleared_diagonals` exports the denominator-free
  five-row stationary system with all eight raw multipliers present.  It is
  symmetric under both member swaps and the interchange of the two doubleton
  classes.
- `false_of_fiveThreeDeadRow_scalarSystem` packages the common exact endgame:
  five cleared diagonals plus the class/weight laws and a zero canonical
  commutator contradict the strictly positive dead-row square.
- Three new actual commutator calculations are kernel:

      dead (2,3) -> canonical commutator (0,2),
      dead (0,2) -> canonical commutator (0,3),
      dead (1,3) -> canonical commutator (0,4).

  They are literal member/class transports of entry 137.  Their semantic
  consumers prove that none of those three pairs can vanish simultaneously.
- `fiveThreeRawStationary_moving_marginals_pos` combines nonnegativity with
  all four dead-face exclusions and proves

      (nu0>0 or nu1>0) and (nu2>0 or nu3>0)
      and (nu0>0 or nu2>0) and (nu1>0 or nu3>0).

**THE MOVING HALF OF `FiveThreeBalancedMultiplierLiveness` IS CLOSED.**
Every row and column of the actual canonical `2 x 2` stationary multiplier
table is live, uniformly over the entire primitive `(5,3)` tie family.  The
landed checkerboard convex theorem can therefore move these four entries into
the strict interior once its homogeneous relation is instantiated for the
same explicit tight selection.  The sole remaining liveness content is the
strict positivity of the four fixed coefficients `nu4,...,nu7`.  Next:
falsify diagonal-only fixed positivity over the full class-weight surface; if
it survives, extract its exact nonnegative certificate from the five cleared
rows before spending any further commutator equation.

## 2026-08-30 (one-hundred-thirty-ninth entry): the full five-three multiplier is live

- [K, negative control] `Gtz/Wave/FiveThreeFixedDiagonalRefutation.lean`
  gives an exact rational counterexample to diagonal-only fixed positivity:

      weights = (3/4, 1/100, 9/100, 7/50, 1/100),
      (A,B,G) = (1/6, 9/2, 17/6),
      nu = (1/2250, 104/19125, 0, 0, 0, 3/850, 1/750, 1/500).

  All weights are positive and sum to one; the three class leverage laws, the
  class surface, multiplier nonnegativity, and all five cleared diagonal rows
  hold exactly, while `nu4=0`.  The universal implication is formally refuted
  by `not_fixedMultiplier_pos_of_classLaws_and_clearedDiagonals`.  This closes
  the diagonal-only door: fixed positivity must consume commutation.
- [K] `Gtz/Wave/FiveThreeFixedScalarElimination.lean`: five diagonal rows plus
  one appropriate commutator row determine one fixed coefficient.  The
  Cramer scale factors as

      10 A C0 G (2A+1)(8BG-1)(8BG+1) > 0.

  Its numerator and denominator share the two strictly negative factors from
  the moving dead-row calculation, so exact cancellation gives

      U = t4*(t1+t2)/(5*(t0+t1+t2)).

- [K] `Gtz/Wave/FiveThreeFixedSemantic.lean` and
  `FiveThreeFixedSemanticSwap.lean` identify the four actual commutator rows
  and transport the scalar formula through both member swaps and the class
  interchange.  Every actual raw stationary datum satisfies

      nu4 = t4*(t1+t2) / (5*(t0+t1+t2)),
      nu5 = t3*(t1+t2) / (5*(t0+t1+t2)),
      nu6 = t2*(t3+t4) / (5*(t0+t3+t4)),
      nu7 = t1*(t3+t4) / (5*(t0+t3+t4)).

  Strict weight positivity makes all four coefficients strictly positive.
  `fiveThreeUnitMultiplier_pos_of_raw_pos` transports this through the
  normalization, and `fiveThreeUnitStationary_full_liveness` combines it with
  entry 138: the normalized stationary multiplier has every fixed coefficient
  positive and a positive member in every moving row and column.
- Full gate green at 10,577 jobs.  Every new public theorem has exactly
  `[propext, Classical.choice, Quot.sound]`; no `sorryAx` or unknown constants.

**`FiveThreeBalancedMultiplierLiveness` IS CLOSED IN SUBSTANCE.**  The former
measured floors are replaced by four exact formulas and four exact dead-face
exclusions.  The remaining splice is selection-level, not liveness: instantiate
the landed strict checkerboard homogeneous relation for the SAME explicit
tight rows carried by `FiveThreeExplicitTightRowsData`, apply
`exists_strictlyPositive_shift_of_checkerboard` to the four moving unit
multipliers, preserve the already-positive fixed four, and package a strictly
positive stationary multiplier on all eight active triples.

## 2026-08-30 (one-hundred-fortieth entry): every primitive five-three tie has a positive stationary multiplier

- [K] `Gtz/Wave/FiveThreePositiveMultiplier.lean`, full gate green at 10,578
  jobs; all eleven public pins have exactly
  `[propext, Classical.choice, Quot.sound]`.
- The relabel transport is now complete at the tight-row level:
  `isChartTightDirection_submatrix_equiv`,
  `chartGapPairMinor_submatrix_equiv`, and
  `chartGapPairMinor_projectionOfDesign` move the actual classified tie into
  canonical labels without changing the tight projectors or the strict pair
  minors.
- `exists_crossBlock_chartBalanceDirection_of_pattern` is the fixed-relabel
  common-quadric theorem.  For any named canonical bracket pattern it produces
  a nonzero zero-diagonal chart-range form supported only on the moving cross
  block.
- `exists_strict_checkerboard_relation_explicitFiveThreeRows` applies the
  four-projector theorem to the SAME four explicit normalized rows used by the
  live stationary datum.  This closes the former selection mismatch: the
  direction has coefficients `(c0,c1,c2,c3)` with

      c0+c1+c2+c3=0,
      c0*c1<0, c0*c2<0, c0*c3>0.

- `chartMultiplierAssembly_checkerboardShift` proves assembly linearity under
  the coefficient shift.  `exists_positive_fiveThreeStationary_of_rawStationary`
  applies the landed convex shift to the four live moving entries.  The
  coefficient sum preserves total multiplier mass; zero diagonal preserves
  weight stationarity; two-sided chart-range support preserves commutation;
  and the fixed coefficients remain strictly positive.
- **GLOBAL CAPSTONE:** `exists_positive_finEight_stationary_fiveThree` proves
  that EVERY primitive `(5,3)` tie has an exact `Fin 8` stationary datum on its
  complete active family whose eight multipliers are all strictly positive.
  It constructs the sharp dual/frame, the `(1,2,2)` class relabeling, all eight
  explicit tight rows, the raw stationary data, and the checkerboard shift
  internally.  No measured hypothesis remains.

**THE FULL-SUPPORT KKT CONE OF THE `(5,3)` TIE FAMILY IS NOW KERNEL.**  The
next proof-frontier use is the deflation wedge: erase a light atom from a
hypothetical `(6,3)` tie, identify the limiting `(5,3)` tie, and pair the eight
finite refusal slopes against this strictly positive multiplier.  Positivity
prevents any individual refusal from disappearing in the limit, so the
remaining analytic statement is a uniform first-order remainder/compactness
bridge, not multiplier selection or active-set combinatorics.

## 2026-08-30 (one-hundred-forty-first entry): positive balance now gives an actual normal rate

- [K] `Gtz/Wave/FiveThreePositiveNormalCoercivity.lean`, full gate green at
  10,579 jobs; all five public pins have exactly
  `[propext, Classical.choice, Quot.sound]`.
- `positiveBalanceSpan` is the linear span of a finite active vector family.
  `exists_oneSided_coercivity_on_positiveBalanceSpan` removes the abstract
  common-kernel hypothesis from the coercivity theorem: on the generator span,
  a probe annihilating every generator annihilates itself and is zero.  Thus a
  strictly positive annihilating balance automatically supplies

      rate * norm(probe) <= max_i <row_i, probe>

  for some `rate > 0` on that span.
- `fiveThree_positiveStationary_Riesz_balance` converts the stationary
  diagonal/commutator equations into exact balance of the chart Riesz rows.
  It uses `sum_chartTangentRiesz_mul_eq_chartTangentSlope` and the canonical
  off-block/centred-weight tangent generated by an arbitrary Riesz probe.
- `fiveThree_chartTangentRiesz_nonzero` proves nontriviality without a free
  hypothesis: the explicit `013` row vanishes at the omitted canonical label
  `2`, so its weight component in the Riesz vector is exactly `1/5`.
- **CAPSTONE:** `exists_positive_normal_coercivity_fiveThree` proves that every
  primitive `(5,3)` tie carries its positive eight-block stationary datum and
  a strictly positive one-sided coercivity rate on the span of its eight
  active chart Riesz rows.

**THE POINTWISE NORMAL-RATE INPUT OF THE FINITE WEDGE IS CLOSED.**  The next
step is uniformity/semantics, not another KKT calculation: put the floored
classified tie family in one compact parameter space, prove continuity of the
eight Riesz rows under the canonical chart/relabel cover, and use
`exists_uniform_oneSided_coercivity_of_positive_balance`.  Then identify the
finite deflation displacement's Riesz-span component and prove the joint
quadratic Taylor bounds required by
`false_of_positiveBalance_oneSidedRate_quadraticRefusals`.

- [audit of stopped Claude WIP] `FiniteDeflationAsymmetricBoundary.lean`
  compiles, but its semantic successor does NOT: the cleared residual identity
  and three positivity steps fail.  This is the old `x=ratio=1` asymmetric
  collar, which entry twenty-four already removed from the half-weight current
  path.  Neither file is promoted or consumed; do not divert the wedge effort
  into repairing it unless a live consumer reappears.

## 2026-08-30 (one-hundred-forty-second entry): the ambient normal wedge and its individual quadratic refusal are kernel

- [K] `Gtz/Wave/FiveThreeNormalProjectionWedge.lean`, full gate green at
  10,580 jobs.  Every one of its ten pinned public theorems has exactly
  `[propext, Classical.choice, Quot.sound]`; there is no `sorryAx` or unknown
  constant.
- `positiveBalanceEuclideanSpan` is the Euclidean span of the active Riesz
  vectors.  `positiveBalanceSpan_weighted_sum_eq_zero` upgrades the former
  functional balance on the algebraic span to the actual vector identity

      sum_i mu_i row_i = 0.

  `positiveBalanceEuclideanSpan_dot_projection_eq` then proves that orthogonal
  projection of an arbitrary ambient chart displacement onto this span
  preserves every active reading exactly.
- `exists_oneSided_coercivity_on_positiveBalanceNormalProjection` combines
  the exact vector balance with the landed positive-balance theorem.  It gives
  one `rate > 0` satisfying, for EVERY ambient probe,

      rate * norm(normalProjection probe)
        <= max_i dot(row_i, probe).

  Thus no hypothesis that the finite deflation displacement already lies in
  the moving Riesz span remains.
- [K, sharp individual Taylor law]
  `nullForm_mul_transverseRate_add_sq_le_image_of_not_posDef`: if a symmetric
  PSD base block kills a unit null vector, has transverse floor `floor`, a
  symmetric perturbation spends at most `loss < floor` of that floor, and the
  perturbed block is refused, then with `a = u^T H u`,

      a * (floor - loss) + a^2 <= |H u|^2.

  This is `probe_coercivity_pinch` with the off-null residual expanded exactly.
  Its Frobenius and division consumers are
  `nullForm_mul_transverseRate_le_frobenius_of_not_posDef` and
  `nullForm_le_frobenius_div_transverseRate_of_not_posDef`.  The individual
  frozen-null refusal is therefore automatically quadratic once the
  perturbation's transverse loss and Frobenius size are controlled.
- `exists_normalProjection_wedgeRate_of_positiveBalance` is the formerly
  missing vector-valued consumer of the scalar theorem
  `false_of_positiveBalance_oneSidedRate_quadraticRefusals`.
  `exists_positive_ambientNormal_coercivity_fiveThree` specializes the normal
  projection rate, and the final capstone
  `exists_positive_normalProjection_wedgeRate_fiveThree` proves that EVERY
  primitive `(5,3)` tie carries a positive eight-row stationary multiplier and
  a rate for which the full finite-weight contradiction fires as soon as the
  eight design-specific slope/Taylor inequalities and scalar smallness bounds
  are supplied.

**THE SCALAR/FUNCTIONAL MISMATCH AND THE AMBIENT-DISPLACEMENT DEBT ARE CLOSED.**
The Taylor debt is strictly smaller too: non-positive-definiteness itself now
supplies the quadratic old-null bound.  The remaining design-specific wedge
inputs are exactly: (1) recenter a nearby deflated five-atom design on the
classified tie family so tangential motion is absorbed and the remaining
probe is its Euclidean Riesz-normal component; (2) bound each active block's
transverse loss and perturbation Frobenius square by a common multiple of
`(normalSize + erasedWeight)` and its square; and (3) prove a strictly positive
average of the eight erased-weight slopes for the SAME positive multiplier.
Next: land the pointwise transverse-floor producer for every simple-null
active block of a primitive `(5,3)` tie, then compose it with the sharp Taylor
law above.  After that only recentering/size bounds and the averaged deflation
slope remain.

## 2026-08-30 (one-hundred-forty-third entry): every five-three weak dominator has a positive transverse floor

- [K] The same module `Gtz/Wave/FiveThreeNormalProjectionWedge.lean` now
  removes the last free spectral hypothesis from each individual refusal.
  Full gate green at 10,580 jobs; the four new pins all have exactly
  `[propext, Classical.choice, Quot.sound]`.
- `lambdaMinMat_pos_of_posDef` proves the missing strict Rayleigh converse:
  every real positive-definite symmetric matrix has positive
  `lambdaMinMat`.  The proof uses the landed attainment of the least Rayleigh
  quotient, so no unproved spectral assertion enters.
- `posDef_add_nullAtom_of_posSemidef_of_kernelIsLine`: if `base` is PSD, `u`
  is unit, and every kernel vector is a multiple of `u`, then

      base + u u^T > 0.

  Consequently `exists_transverseFloor_of_posSemidef_of_kernelIsLine` takes
  `floor = lambdaMinMat (base + u u^T) > 0` and proves

      floor * |v|^2 <= v^T base v       whenever v.u = 0.

  This is a pointwise quantitative theorem, not a compactness assumption.
- **DESIGN CAPSTONE:**
  `exists_unitNull_transverseFloor_of_dominates_fiveThree`.  For EVERY weak
  dominating triple of EVERY `(5,3)` tie, its gap has a unit null vector,
  that null spans the entire kernel, and the gap has a strictly positive
  transverse floor.  The proof uses only: the triple is PSD, the tie refuses
  positive definiteness, and EVERY four-set of a `(5,3)` tie is positive
  definite.  No primitivity hypothesis is needed.

**THE INDIVIDUAL ACTIVE-BLOCK SPECTRAL INPUT IS CLOSED.**  Entries 142 and 143
now compose as follows: every active weak triple supplies its own `floor > 0`;
any sufficiently small perturbation has `loss < floor`; refusal then forces

    a*(floor-loss) + a^2 <= |H u|^2 <= ||H||_F^2.

The next exact delta is finite-family uniformization at one tie: choose one
common positive floor below the eight active floors and package the eight unit
simple nulls in the SAME `Fin 8` selection used by the positive multiplier.
After that, the genuinely open analytic inputs are only the nearby-tie
recentring/perturbation-size estimate and the positivity of the SAME
multiplier's averaged erased-weight slopes.

## 2026-08-30 (one-hundred-forty-fourth entry): the positive Fin 8 family has one common transverse floor

- [K] `Gtz/Wave/FiveThreeUniformActiveFloor.lean`, full gate green at
  10,581 jobs.  Its three public pins have exactly
  `[propext, Classical.choice, Quot.sound]`.
- `exists_positive_finEight_stationary_pattern_fiveThree` retains the
  `CanonicalFiveThreeBracketPattern` that the positive-multiplier construction
  already builds internally.  This is not a second active-family choice: it
  exposes the proof object used to select the SAME relabeling and SAME eight
  explicit tight rows.
- `dominates_relabeledFiveThreeActiveTriple` proves every one of those eight
  indexed triples genuinely dominates weakly.  The canonical pattern identifies
  the indexed family with `chartArgmaxFamily`; a `(5,3)` tie has chart objective
  zero, so the selected block is PSD, and the chart/design domination bridge
  returns the actual three-dimensional domination statement.
- **CAPSTONE:**
  `exists_positive_finEight_stationary_commonTransverseFloor_fiveThree`.
  Every primitive `(5,3)` tie carries, on one common `Fin 8` indexing:

  * a stationary multiplier positive at all eight labels;
  * the eight explicit chart-tight rows;
  * eight unit null probes of the corresponding actual triple gaps;
  * a proof that each null spans its gap kernel; and
  * one scalar `commonFloor > 0` below all eight transverse forms.

  The common floor is the finite minimum supplied by
  `exists_pos_le_forall_mem`; no compact-family or continuity hypothesis is
  used.

**THE POINTWISE EIGHT-BLOCK SPECTRAL PACKAGING IS CLOSED.**  The next bridge is
not another floor: identify the design-null probes above with the chart-tight
rows under the positive diagonal Gram/projection congruence.  Because both
kernels are one-dimensional, the bridge only needs the exact kernel transport;
signs disappear from every slope through squares.  Once landed, the positive
multiplier, the common floor, and the sharp quadratic refusal law all speak in
one literal selection.  The remaining true analytic wall is then the nearby
tie-family recentering/perturbation-size estimate together with the averaged
erased-weight slope sign.

## 2026-08-30 (one-hundred-forty-fifth entry): every explicit chart row and design null share one kernel ray

- [K] `Gtz/Wave/FiveThreeChartDesignNullTransport.lean`, full gate green at
  10,582 jobs.  All seven pinned theorems have exactly
  `[propext, Classical.choice, Quot.sound]`.
- The transport is explicit.  For a rank-sized selected block and a chart-tight
  ambient row `x`, define

      x_C = restriction of x to C,
      y   = diag(sqrt(t_C)) x_C,
      u   = M_C^T y,

  where `M_C` is the selected atom-row matrix.  The new definitions are
  `chartTightLocalRow`, `chartTightWeightedLocalRow`, and
  `chartTightDesignRawNull`.
- `projectionBlock_mulVec_chartTightLocalRow_eq_zero` first restricts the
  zero-value chart eigenvector equation.  Then
  `selectedGramGap_mulVec_chartTightWeightedLocalRow_eq_zero` uses the exact
  positive diagonal congruence

      P_C - diag(t_C) = D_C (M_C M_C^T - I) D_C

  and strict positivity of every diagonal entry to transport the kernel to the
  selected Gram gap.
- `chartTightDesignRawNull_isNull` applies `M_C^T` and proves

      (M_C^T M_C - I) u = 0,

  which is exactly `(subsetSum D C - I)u=0`.
  `chartTightDesignRawNull_ne_zero` proves this is not a zero-vector artifact:
  `x` is unit, `D_C` is invertible, and `M_C M_C^T y=y` forces
  `M_C^T y != 0`.  `exists_unit_designNull_on_chartTightRay` supplies its unit
  normalization.
- **CAPSTONE:** `exists_positive_finEight_commonFloor_chartNullRays_fiveThree`.
  On the SAME `Fin 8` indexing as the positive stationary multiplier and the
  common transverse floor, the raw design null transported from each explicit
  chart-tight row is a NONZERO multiple of the packaged unit design null.  The
  one-dimensional kernel theorem supplies the coefficient and its nonzero
  proof.

**THE NULL-SELECTION MISMATCH IS CLOSED.**  Every squared erased-atom reading
and every first-order deflation slope can now move between the chart-selected
row and the common-floor unit design null by one explicit nonzero scale; no
new active triple or null choice is introduced.  The next non-formal proof
frontier is the averaged erased-weight slope itself.  Write the eight slopes
on these transported rays, pair them with the positive multiplier, and
falsify/prove strict positivity under the exact finite deflation caps and
strict-pair conditions.  In parallel, the nearby-tie recentering must bound
the eight perturbation Frobenius squares and transverse losses in the normal
distance used by the wedge.

## 2026-08-30 (one-hundred-forty-sixth entry): the correct physical-null multiplier is a strict probability

- [K] `Gtz/Wave/FiveThreePhysicalNullMultiplier.lean`, full gate green at
  10,583 jobs.  All seven pins have exactly
  `[propext, Classical.choice, Quot.sound]`.
- [K, exact negative control] The chart multiplier itself is NOT normalized on
  physical unit nulls.  For the raw transported nulls `uRaw_T`,

      sum_T mu_T |uRaw_T|^2 = 1/5,

  proved by `sum_chartMultiplier_mul_physicalNullLeverage_eq_one_fifth`.
  Thus the naive average `sum mu_T (1-(v.u_T)^2)` would mix two incompatible
  normalizations.  This is an exact structural refutation, not a numerical
  warning.
- `leverage_chartTightDesignRawNull_eq_weightedLocalRow` proves
  `|M_C^T y|^2=|y|^2` on the Gram-kernel ray.  The next two identities prove

      |uRaw_T|^2 = sum_{c in T} t_c x_T(c)^2
                 = sum_c t_c x_T(c)^2,

  using the row support.  Summing against `mu_T`, swapping the finite sums,
  and spending the stationary diagonal
  `sum_T mu_T x_T(c)^2=1/5` gives the mass law above.
- The forced correction is

      nu_T := 5 * mu_T * |uRaw_T|^2

  (`fiveThreePhysicalNullMultiplier`).
  `fiveThreePhysicalNullMultiplier_probability` proves every `nu_T>0` and
  `sum_T nu_T=1`.  The global capstone
  `exists_fiveThreePhysicalNullMultiplier_probability` constructs it at every
  primitive `(5,3)` tie on the same explicit `Fin 8` family.

**THE MULTIPLIER NORMALIZATION DEBT IS CLOSED.**  The averaged erased-weight
slope must be tested with `nu`, not the chart multiplier `mu`.  On the unit
physical null ray the slope is `1-(v.u_T)^2`, so its `nu`-average is positive
exactly when the physical cost

    sum_T nu_T (v.u_T)^2

is below one.  Next: define this cost without a unit-choice as
`(v.uRaw_T)^2/|uRaw_T|^2`, prove the exact unit-ray dictionary using entry 145,
and maximize the resulting cost over the FULL finite-deflation strict-pair and
mixed-cap feasible system.  A value at least one refutes the single-multiplier
route; a strict supremum below one supplies the missing slope margin.

## 2026-08-30 (one-hundred-forty-seventh entry): the averaged slope is one explicit physical cost below one

- [K] `Gtz/Wave/FiveThreePhysicalSlopeCost.lean`, full gate green at
  10,584 jobs; all three public pins have exactly
  `[propext, Classical.choice, Quot.sound]`.
- `physicalNullRayCost v uRaw := (v.uRaw)^2/|uRaw|^2` is independent of sign
  and scale.  `physicalNullRayCost_eq_sq_unitReading` proves that whenever
  `uRaw=c*u`, `c!=0`, and `|u|=1`, this quotient is exactly `(v.u)^2`.
  Thus the cost uses the explicit chart-transported ray while denoting the
  actual finite-deflation null reading.
- `fiveThreePhysicalCost` weights the eight ray costs by the strict physical
  probability `nu` of entry 146.  `fiveThreePhysicalSlopeAverage` weights the
  eight slopes `1-cost_T`.  The exact dictionary is

      fiveThreePhysicalSlopeAverage = 1 - fiveThreePhysicalCost,

  and `fiveThreePhysicalSlopeAverage_pos_of_cost_lt_one` makes
  `fiveThreePhysicalCost < 1` the literal remaining sign target.

### Falsification of the cost target [M]

New script `scratchpad/five_three_physical_cost_scan.py`.  At each classified
tie, direction, and erased weight it enforces all five strict inserted/base
pair radius floors and all ten mixed-triple radius caps.  At the maximal
allowed radius it minimizes

    5 r^2 sum_T mu_T (d.uRaw_T)^2

over the FULL balanced multiplier polytope (`mu>=0`, mass one, diagonal
`1/5`, and commutation).  This is a linear program at each geometric point.

- 10,885 half-weight feasible direction/weight points: worst minimized cost
  `0.9883705712`, no violation.
- Targeted Nelder-Mead from the worst basins: cost
  `0.999998895548563 < 1`, residual `2.32e-9`.  The approach to one had
  `beta=0.9999995093`, one base weight `3.17e-8`, and erased weight
  `1.64e-6`: exactly the two-light/zero-class compactification.
- 6,155 lightest-atom feasible points (`t <= t'_min/(1+t'_min)`): worst cost
  `0.9888885090`, again at a vanishing class (`T=0.00178085`).

No counterexample was found.  The experiment REFUTES a uniform global slope
margin as the right theorem shape: the supremum is numerically one on the
zero-class/two-light boundary.  It supports strict pointwise cost below one on
the open family and a separate boundary factorization/recursion theorem.

**THE SIGN RESIDUAL IS NOW SCALAR AND CORRECTLY NORMALIZED.**  Next: expose the
one-dimensional checkerboard interval of the balanced multiplier cone and
prove that the minimum physical cost is the minimum of its two endpoint costs.
Then prove both endpoint alternatives cannot be at least one under the strict
pair floors and mixed caps.  On compact positive-class strata this should have
a uniform margin; at the zero-class face the equality factor must be extracted
and passed to the already-landed two-light recursion rather than bounded away
from zero.

## 2026-08-30 (one-hundred-forty-eighth entry): the physical cost is one stationary-assembly quadratic form

- [K] `Gtz/Wave/FiveThreePhysicalCostAssembly.lean`, full gate green at
  10,585 jobs; both public pins have exactly
  `[propext, Classical.choice, Quot.sound]`.
- For a chart-tight row `x_T`, its weighted local row `y_T`, and raw design
  null `uRaw_T=M_T^T y_T`, define the scaled inserted chart vector

      z := scaledAtomRows(D) v,
      z_c = sqrt(t_c) (g_c.v).

  `dot_chartTightDesignRawNull_eq_dot_tightRow_scaledAtomRows` proves the exact
  per-triple reading identity

      v.uRaw_T = x_T.z.

  The proof uses support of `x_T`, the selected-row transpose pairing, and the
  square-root weight diagonal; no eigenvector choice remains.
- `fiveThreePhysicalCost_eq_five_mul_assemblyForm` cancels each raw-null norm
  between the physical probability and ray cost, then sums through
  `dotProduct_mulVec_chartMultiplierAssembly`.  With

      Xi = sum_T mu_T x_T x_T^T,

  it proves

      fiveThreePhysicalCost(D,v) = 5 z^T Xi z.

**ALL PHYSICAL-NULL DENOMINATORS ARE GONE FROM THE SIGN PROBLEM.**  The
checkerboard multiplier shift changes the cost affinely by
`5 z^T DeltaXi z`; allowable nonnegative shifts form an interval, so a
cost-minimizing shift is an endpoint.  The next exact theorem is therefore the
endpoint lemma for a live nonnegative `2x2` moving table with strict
checkerboard velocity, followed by its instantiation on the explicit four
moving projectors.  The design inequality left after that is: under the five
strict pair floors and ten mixed caps, the two endpoint assembly forms cannot
both read `z` at least `1/5`.  Equality approaches only the zero-class face
measured in entry 147.

## 2026-08-30 (one-hundred-forty-ninth entry): every checkerboard cost reduces to two feasible endpoints

- [K] `Gtz/Wave/CheckerboardEndpointInterval.lean`, full gate green at
  10,586 jobs.  All nine pins have exactly
  `[propext, Classical.choice, Quot.sound]`.
- `exists_oriented_strict_checkerboard` globally flips any coefficient pattern
  satisfying `c0*c1<0`, `c0*c2<0`, `0<c0*c3` into the fixed orientation

      dNW>0, dNE<0, dSW<0, dSE>0.

  This is exactly the sign pattern returned by the landed four-projector
  theorem, with no preferred original orientation.
- For a positive moving table, the admissible shift interval is now explicit:

      lower = max(-NW/dNW, -SE/dSE),
      upper = min(-NE/dNE, -SW/dSW).

  `checkerboard_shift_nonneg_iff_mem_interval` proves equivalence between all
  four shifted coefficients being nonnegative and `lower<=shift<=upper`.
  `checkerboard_lower_neg_and_upper_pos` proves `lower<0<upper`, so the
  interval is nonempty and contains the strict interior multiplier.
- `checkerboard_lower_endpoint_zero` and
  `checkerboard_upper_endpoint_zero` prove that the lower endpoint kills one
  positive-parity coefficient and the upper endpoint kills one
  negative-parity coefficient.  `checkerboard_endpoints_nonneg` proves both
  full endpoint tables remain nonnegative.
- `min_affine_endpoint_le` proves every affine cost on the interval is at
  least the smaller endpoint cost.  There is therefore no interior KKT
  minimization left once the design's checkerboard shift is instantiated.

**THE CONVEX/LP PART OF THE PHYSICAL-COST PROBLEM IS CLOSED.**  The next module
must retain, from the existing five-three construction, the positive base
multiplier together with its strict four-projector coefficients and oriented
assembly direction.  Applying the endpoint interval then produces two
nonnegative balanced stationary endpoint multipliers, each with a named zero
moving coefficient, and proves that one endpoint has cost no larger than the
base.  The only mathematical inequality after that is the promised four-case
endpoint statement: the strict pair floors and mixed caps forbid BOTH endpoint
assembly readings from reaching `1/5`.  The zero-class equality face remains
the separate recursion boundary.

## 2026-08-30 (one-hundred-fiftieth entry): every primitive five-three tie has two actual stationary endpoints

- [K] `Gtz/Wave/FiveThreeCheckerboardEndpointData.lean`, full gate green at
  10,587 jobs.  All nine public pins have exactly
  `[propext, Classical.choice, Quot.sound]`.
- `exists_fiveThreeOrientedCheckerboardData` retains, at EVERY primitive
  `(5,3)` tie, the actual relabeling, eight explicit tight rows, strictly
  positive stationary multiplier, and a homogeneous checkerboard assembly
  direction.  A global sign is chosen so its four live coefficients have the
  fixed orientation `+,-,-,+`; the direction has zero total mass, zero
  diagonal, and both left and right range identities with the design
  projection.
- The datum's lower and upper shifts are strictly on opposite sides of zero.
  `endpointMultipliers_nonneg` proves that both endpoint multipliers remain
  nonnegative on all eight triples, while `endpointMultipliers_zero` gives the
  exhaustive parity alternatives

      lower: multiplier 0 = 0 or multiplier 3 = 0,
      upper: multiplier 1 = 0 or multiplier 2 = 0.

- `stationary_shiftedMultiplier` is the exact design-level preservation law:
  every feasible shift preserves probability mass, diagonal `1/5`, and the
  projection commutator.  Its endpoint consumers prove that both endpoints
  are actual nonnegative stationary data on the same eight weak dominators.
- `physicalCost_shiftedMultiplier` proves the actual physical cost is affine
  along this checkerboard segment.  Consequently
  `min_endpointPhysicalCost_le_base` proves that one of the two stationary
  endpoint costs is no larger than the strictly positive interior cost.

**THE ACTUAL CONVEX ENDGAME IS CLOSED, NOT MERELY ITS SCALAR MODEL.**  The
remaining interior mathematics is the explicit four-case endpoint inequality:
under the five strict inserted-pair floors and ten mixed-triple refusal caps,
an endpoint assembly with live-zero index `0`, `3`, `1`, or `2` has quadratic
reading strictly below `1/5`.  The equality supremum occurs only on the
zero-class/two-light compactification measured in entry 147, so the open-chart
proof and the boundary recursion must be factored rather than forced into a
false uniform margin.  NEXT: compute and simplify the four actual endpoint
forms in the classified `(2,2,1)` coordinates, falsify each proposed inequality
over its full cap/floor feasible set, then land the first surviving endpoint
case as an unconditional design theorem.
