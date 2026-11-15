/-
# GTZ -- the Goreinov-Tyrtyshnikov-Zamarashkin problem, formalized

Root module: imports the whole development, layer by layer.  The layers below
are a strict hierarchy -- every import points downward, never up -- so the
directory an file sits in is exactly its depth in the dependency order.  See
README.md for the problem, the architecture, and the status ledger.
-/

-- Core: the problem: designs, domination, the two statements
import Gtz.Core.Basic
import Gtz.Core.Sanity

-- LinAlg: design-free matrix kit: rank-one Schur, PSD transfer, 2x2, completion
import Gtz.LinAlg.BernsteinPositivity
import Gtz.LinAlg.Completion
import Gtz.LinAlg.CongruenceRobustness
import Gtz.LinAlg.EigenvalueSubdifferential
import Gtz.LinAlg.ElliptopeInterval
import Gtz.LinAlg.GordanAlternative
import Gtz.LinAlg.ProjectionForm
import Gtz.LinAlg.PsdKit
import Gtz.LinAlg.ResolventPerturbation
import Gtz.LinAlg.SchurRankOne
import Gtz.LinAlg.SignForcing
import Gtz.LinAlg.TwoByTwo

-- Design: WeightedDesign facts: trace identity, leverage, margins, compactness
import Gtz.Design.BhatiaDavis
import Gtz.Design.CapSlack
import Gtz.Design.ClosureObtuse
import Gtz.Design.CollaredCompact
import Gtz.Design.CorankThreeHinge
import Gtz.Design.DeflationCertificate
import Gtz.Design.DiamondPrimitive
import Gtz.Design.DominationGates
import Gtz.Design.DowndateInterlacing
import Gtz.Design.FrameConservation
import Gtz.Design.LeverageBound
import Gtz.Design.MarginTransfer
import Gtz.Design.MultiLineSeven
import Gtz.Design.RhoNormalForm
import Gtz.Design.RigidityBridge
import Gtz.Design.SignSelectedAggregate
import Gtz.Design.SpGraphicCap
import Gtz.Design.StressCertificate
import Gtz.Design.SymmetryReduction
import Gtz.Design.TraceIdentity
import Gtz.Design.WhiteningDistortion

-- Reduction: the ladder: crystallization, Naimark duality, deflation, the lifting lemma
import Gtz.Reduction.ExchangeInvariant
import Gtz.Reduction.KFourDetFloor
import Gtz.Reduction.KFourMixtureLaw
import Gtz.Reduction.KFourSosCore
import Gtz.Reduction.KFourTreeAlgebra
import Gtz.Reduction.KFourUniversalFace
import Gtz.Reduction.MaximalVolume
import Gtz.Reduction.BranchTransferConstants
import Gtz.Reduction.ChargeSelection
import Gtz.Reduction.Compression
import Gtz.Reduction.Crystallization
import Gtz.Reduction.Deflation
import Gtz.Reduction.DescentLadder
import Gtz.Reduction.LiftingLemma
import Gtz.Reduction.Naimark
import Gtz.Reduction.RankFourWindow
import Gtz.Reduction.RankTwo
import Gtz.Reduction.RatCertificate
import Gtz.Reduction.CertificateBall
import Gtz.Reduction.RatCertificateInstance
import Gtz.Reduction.BranchTwoRational
import Gtz.Reduction.BranchTwoMinimal
import Gtz.Reduction.BranchTwoCompleteness
import Gtz.Reduction.PsdCongruenceConsumer
import Gtz.Reduction.PrincipalMinorsThree
import Gtz.Reduction.RayleighCertificate
import Gtz.Reduction.Reductions

-- Corner: the exact (k+1)-cycle corner and its cap dictionary
import Gtz.Corner.AggregatePushoff
import Gtz.Corner.CapCriterion
import Gtz.Corner.CapDictionary
import Gtz.Corner.CornerFiber
import Gtz.Corner.CornerPerturbation
import Gtz.Corner.CornerResolvent
import Gtz.Corner.CoveringMargin
import Gtz.Corner.IdempotentSplitting
import Gtz.Corner.QuantitativeCorner
import Gtz.Corner.TiedQuadruple

-- Planar: the planar shadow: pushoff, the GAP-S master, tight graphs, stress
import Gtz.Planar.BallPerturbation
import Gtz.Planar.BlochDictionary
import Gtz.Planar.CertificateFrame
import Gtz.Planar.ChordTheorem
import Gtz.Planar.CollinearStratum
import Gtz.Planar.Completeness
import Gtz.Planar.DustControl
import Gtz.Planar.EulerPairing
import Gtz.Planar.LawCounterexample
import Gtz.Planar.LeafTangency
import Gtz.Planar.LocalLaw
import Gtz.Planar.MomentBound
import Gtz.Planar.MomentCovector
import Gtz.Planar.PThreeStratum
import Gtz.Planar.PlanarPlatform
import Gtz.Planar.Pushoff
import Gtz.Planar.Seam
import Gtz.Planar.SilenceDictionary
import Gtz.Planar.SplittingRule
import Gtz.Planar.StressFrame
import Gtz.Planar.TightGraph
import Gtz.Planar.WedgeChain

-- Certificates: Nullstellensatz payloads and their geometric consumption
import Gtz.Certificates.CFiveCertificate
import Gtz.Certificates.CertificateAnchor
import Gtz.Certificates.CollarChartSoundness
import Gtz.Certificates.CollarChartSoundnessChart43210
import Gtz.Certificates.CollarDictionaryIdentities
import Gtz.Certificates.CollarLinePositivity
import Gtz.Certificates.CollarMarginIdentities
import Gtz.Certificates.CollarRealClosure
import Gtz.Certificates.CollarWindowComposite
import Gtz.Certificates.CollarWindowCriterion
import Gtz.Certificates.CyclicStress
import Gtz.Certificates.FrameBridge
import Gtz.Certificates.FrameEncoding
import Gtz.Certificates.GeometricExclusion
import Gtz.Certificates.LawEquivalence
import Gtz.Certificates.PFourCertificate
import Gtz.Certificates.PositivstellensatzObstruction
import Gtz.Certificates.ResidueDissolution
import Gtz.Certificates.TriangleClosure

-- Quantitative: the analytic layer -- collar rates, gates, constants (partly open)
import Gtz.Quantitative.CapArgmax
import Gtz.Quantitative.CapBoundaryConstant
import Gtz.Quantitative.CauchyBinetValueFloor
import Gtz.Quantitative.ChartEmptinessCertificate
import Gtz.Quantitative.CheapAtomGate
import Gtz.Quantitative.ClassRouteCost
import Gtz.Quantitative.CollarFloor
import Gtz.Quantitative.CollarRate
import Gtz.Quantitative.ComplexRankThreeFloor
import Gtz.Quantitative.DiscriminantSystem
import Gtz.Quantitative.ElementaryValueFloor
import Gtz.Quantitative.EqualShareSixThree
import Gtz.Quantitative.EqualShareSixThreeMargin
import Gtz.Quantitative.ExtremalBasisActivity
import Gtz.Quantitative.FirstOrderLaw
import Gtz.Quantitative.FlooredSpreadRegion
import Gtz.Quantitative.GTransformGate
import Gtz.Quantitative.GapStabilityFacts
import Gtz.Quantitative.HeavyAtomDichotomy
import Gtz.Quantitative.HollowInvolution
import Gtz.Quantitative.Interface
import Gtz.Quantitative.MarginContinuity
import Gtz.Quantitative.MinorSumIdentities
import Gtz.Quantitative.MirrorLaw
import Gtz.Quantitative.OddRankDeterminantUpgrade
import Gtz.Quantitative.OneObjectNarrowing
import Gtz.Quantitative.PhaseFreeNoGo
import Gtz.Quantitative.PlanarTightFrameRigidity
import Gtz.Quantitative.ProjectionBasisCoordinates
import Gtz.Quantitative.ProjectionGapQuadratic
import Gtz.Quantitative.ProjectionChartLegs
import Gtz.Quantitative.ProjectionOnePointMarginal
import Gtz.Quantitative.RankTwoRealnessCount
import Gtz.Quantitative.RealnessEngine
import Gtz.Quantitative.SevenThreeCBFloor
import Gtz.Quantitative.SevenThreeCapsGates
import Gtz.Quantitative.SevenThreeConservation
import Gtz.Quantitative.SevenThreeInvolution
import Gtz.Quantitative.SevenThreeMaxVolume
import Gtz.Quantitative.SevenThreeMiddleBand
import Gtz.Quantitative.SevenThreeNoGo
import Gtz.Quantitative.SevenThreeRigidity
import Gtz.Quantitative.SignReadingCell
import Gtz.Quantitative.StrictDomination
import Gtz.Quantitative.SubsetDeterminantBound
import Gtz.Quantitative.TauOrderStatistics
import Gtz.Quantitative.TripleCubicCriterion
import Gtz.Quantitative.TwoBlockEliminationCertificate
import Gtz.Quantitative.TwoMomentCertificate
import Gtz.Quantitative.VolumeAverageLaw
import Gtz.Quantitative.VolumeSelectionFailure
import Gtz.Quantitative.WeightProductFloor
import Gtz.Quantitative.WeightedBandCovering
import Gtz.Quantitative.WeightedTripleCriterion
import Gtz.Ties.StratumFirstOrder
import Gtz.Ties.StratumSharpMaximum
import Gtz.Reduction.MixedCharPolynomial

-- Complex: the complex refutations: weighted (4,2) and (6,3) are false over C
import Gtz.Complex.ComplexPadding
import Gtz.Complex.ComplexWitness

-- Ties: exact ties and the corank-one classification
import Gtz.Ties.CorankOneTieCriterion
import Gtz.Ties.CorankOneTieExistence
import Gtz.Ties.DiamondTie
import Gtz.Ties.DominationWithoutCertificate
import Gtz.Ties.NonTetrahedralTie
import Gtz.Ties.NonUniformLeverageTie
import Gtz.Ties.RepeatedAtomExclusion
import Gtz.Ties.SelectionObstruction
import Gtz.Ties.SplitTetraLocalBalance
import Gtz.Ties.SplitClassTieFamily
import Gtz.Ties.SplitTetrahedronTie
import Gtz.Ties.TetrahedronCertifiedTie
import Gtz.Ties.TetrahedronTie
import Gtz.Ties.TieEigenvector

-- the axiom ledger for everything above
import Gtz.Design.GraphicInstance
import Gtz.Quantitative.CollarExponent
import Gtz.Reduction.RankInductionStep
import Gtz.Design.LeverageCapDecision
import Gtz.Quantitative.DecisionAtlasSevenThree
import Gtz.Ties.SevenThreeTieLocus
import Gtz.Complex.SharpConstantLedger
import Gtz.Reduction.ExchangeRepair
import Gtz.Quantitative.GoodTripleGraph
import Gtz.Reduction.StrengthenedInductionHypothesis
import Gtz.Complex.PerRankConstantLedger
import Gtz.Reduction.RealVolumeFloor
import Gtz.Reduction.DiagonalRungs
import Gtz.Quantitative.GlobalMinimumRankThree
import Gtz.Design.EqualityLocus
import Gtz.Complex.AtomSplitting
import Gtz.Reduction.SplitTransfer
import Gtz.Reduction.WeightFloorWindow
import Gtz.Reduction.HeavyTraceFrame
import Gtz.Ties.StratumLocalCovering
import Gtz.Complex.HesseMarginAttained
import Gtz.Complex.AttainmentRankThree
import Gtz.Complex.SpikePaddingLadder
import Gtz.Ties.TotalTieCorankOne
import Gtz.Design.PrimitiveTightClassification
import Gtz.Quantitative.SpreadCertificateSixThree
import Gtz.Ties.CriticalTieMultiplier
import Gtz.Design.NearPencilStrictDomination
import Gtz.Design.NearPencilTransport
import Gtz.Design.StratumEmptinessLedger
import Gtz.Field.WeightedDesign
import Gtz.Design.ProjectionChart
import Gtz.Field.CorankOne
import Gtz.Complex.SizeAxis
import Gtz.Quantitative.CriticalQuadric
import Gtz.Design.VolumeSamplingAverage
import Gtz.Quantitative.ExpectedCharPolynomial

-- the axiom ledger for everything above
import Gtz.Audit
import Gtz.Quantitative.PositivstellensatzRankThree
import Gtz.Reduction.CompactnessReduction
import Gtz.Quantitative.InteriorExclusion

-- the chart stationarity arc: the first-order system in projection-chart coordinates,
-- its range/kernel multiplier split, the unconditional chart identities, the two-block
-- branch, the witnesses that make the bundle inhabited, the strengthening that quantifies
-- over every tight selection, and that strengthening's covering form
import Gtz.Quantitative.ChartStationary
import Gtz.Quantitative.ChartMultiplierSplit
import Gtz.Quantitative.ChartHadamard
import Gtz.Quantitative.ChartTwoBlock
import Gtz.Quantitative.ChartInstances
import Gtz.Quantitative.ChartStrongStationary
import Gtz.Quantitative.ChartCovering

-- the chart scaffolding under that arc: the descent lemma deriving the covering condition
-- from minimality along a Cayley curve, the compactness of the closed chart domain with
-- attainment of the chart objective on it, and the spectral factorisation discharging
-- ChartPointHasDesign.  Scaffolding only -- no cell is closed by any of the three
import Gtz.Quantitative.ChartDescentFromMinimality
import Gtz.Reduction.ChartAttainment
import Gtz.Reduction.ChartPointFactorisation

-- the July 2026 sweep: nine lanes attacking the residuals that block rank three, plus
-- the isolated-block leaf.  Appended rather than filed into the layer blocks above
-- because two of them import upward out of their own directory, so their position in
-- this list would misstate the hierarchy the header describes.  Grouped by directory,
-- alphabetical within it.  Read each file's own PROVED / NOT PROVED header before
-- citing it: MOST OF THESE LAND A WEAKENING OR A NAMED WALL, NOT THE TARGET.
-- Design: the line-pattern hinge -- (a) the pattern enumeration and the two hinge
-- assemblies, whose completeness rests on an enumeration verified OUTSIDE Lean;
-- (b) the tie-free stratum classes, WALLED with zero of the 32 classes discharged
import Gtz.Design.LinePatternEnumeration
import Gtz.Design.StratumTieFreeClasses
-- Quantitative: two new decision cells (no advance on covering); PARTITION-BELOW-ONE
-- discharged; the uniform max-volume Gram floor 31/150 -> 37/150, clearing the
-- field-blind ceiling but short of 1/3; the metric reformulation with its Veronese
-- no-go and exact extremal; the (7,3) syzygy bricks, walled by counting at a factor
-- five; the (6,3) pen ledger, walled on a Radon interval of length 1/4; the nu-coordinate
-- reformulation, which REFUTES the quarter conjecture; the spread-floor region, whose
-- (7,3) target is vacuous above the Welch ceiling
import Gtz.Quantitative.DecisionAtlasCellsSevenThree
import Gtz.Quantitative.IsolatedBlockExclusion
import Gtz.Quantitative.SevenThreeM7March
import Gtz.Quantitative.SevenThreeMetricBound
import Gtz.Quantitative.SevenThreeSyzygy
import Gtz.Quantitative.SixThreeNuCovering
import Gtz.Quantitative.SixThreePenLedger
import Gtz.Quantitative.SpreadFloorRegionSevenThree

-- the attainment cluster: the all-heavy minimising counterexample, UNCONDITIONAL at (6,3)
-- because both smaller rungs are gtzWeighted_of_le_five; the deflation floors 3/5 and 2/3
-- with the lane's exact ceiling (below one on the whole all-heavy class, so the lane is
-- structurally spent at the frontier); and the weld joining Gtz.chartObjective to
-- Gtz.HasChartDominatingSubsetAtValue, which occurred in disjoint files, so the shipped
-- attainment theorem and the shipped descent theorems could not compose.  NO CELL IS
-- CLOSED: every (7,3) statement still carries the open GtzWeighted 6 3.  Both files
-- import upward out of Gtz/Quantitative/, hence their position here rather than in the
-- layer blocks above.
import Gtz.Reduction.AllHeavyMinimiser
import Gtz.Reduction.ChartAttainmentWeld

-- the dual-leverage cluster: Gtz.exists_naimarkDual_loewnerEquiv was GENERALISED IN PLACE
-- (Gtz/Reduction/SplitTransfer.lean) to also return the leverage dictionary, rather than
-- landing a third copy of the Naimark construction; a downstream module cannot derive that
-- conjunct, because the complement flip is stated only for subsets of size k and is
-- therefore silent about co-singletons whenever m > k + 1.  What the dictionary buys is
-- UNCONDITIONAL and does not depend on the open GtzWeighted 6 3: a design with a failing
-- co-singleton already has a dominating k-subset, because the DUAL deflation lands at
-- (6,4) resp. (5,3) -- corank two, a theorem -- where the primal deflation would land on
-- the open (6,3).  The residual (7,3) and (6,3) obligations are correspondingly narrowed
-- to the doubly-heavy stratum, and lonelyAxisDesign shows that narrowing is PROPER.
-- NEITHER CELL IS CLOSED.
import Gtz.Reduction.NaimarkLeverage

-- the line-count cluster: HasAtMostLines, the iterated parallel merge, and the two (7,3)
-- tie strata it swallows.  UNCONDITIONAL -- the ladder bottoms out at corank one and
-- corank two, both theorems, so nothing here consumes the open GtzWeighted 6 3.  But it
-- also does not approach it: gtzWeightedAll_three_of_hasAtMostLines_rankAddThree proves
-- that raising the free line count by one, uniformly in the rank, IS the conjecture, so
-- the merge ladder is FINISHED at rank + 2 and the residual is the generic case.  The
-- diamond leverages (2 and 13/4 four times) give the first strict all-heaviness of the
-- diamond primitive, which the tree had only in non-strict form; that in turn REFUTES the
-- conjecture that every all-heavy (7,3) tie is a split simplex, and shows that narrowing
-- the (5,3) hinge to all-heavy designs does not restore it.  NO CELL IS CLOSED.
-- LineCountReduction imports upward out of Gtz/Reduction/, hence its position here.
import Gtz.Design.DiamondLeverage
import Gtz.Reduction.LineCountReduction

-- the argmax/floor and private-atom cluster.  ArgmaxFloorDictionary proves that the floor
-- statement and the unconditional lower bound on argmax-dominated values are the SAME
-- statement, so deleting the GtzWeighted premise from the shipped argmax theorem and
-- quantifying over designs IS the conjecture -- a NO-GO promoting to theorem what
-- Gtz/Quantitative/InteriorExclusion.lean asserted twice in prose.  Note the scope: the
-- equivalence is ARGMAX-ONLY, so it does not close the bundled interior lane, and the best
-- unconditional replacements it yields are 1/3 strictly at (7,3) and 3/5 at (6,3), the
-- latter from the landed deflation floor and therefore free of the open GtzWeighted 6 3.
-- PrivateAtomLocalisation weakens the shipped isolated-BLOCK localisation to a per-ATOM
-- privacy condition and derives the cross-mass inequality it generalises to.  Its below-one
-- consumers are DEAD: a nonempty private part already forces 1 <= value, so the (7,3)
-- two-private-atom bound and the three-triple PATH classification of the source scratch are
-- VACUOUS and are deliberately not landed -- see that file's header.  NO CELL IS CLOSED.
import Gtz.Quantitative.ArgmaxFloorDictionary
import Gtz.Quantitative.PrivateAtomLocalisation

-- the equal-share and traceless-chart cluster.  PairRungAggregate carries the shipped chart
-- pair conservation law across the weight congruence into the atom coordinates the
-- compatibility predicates are stated in -- the two layers had no bridge -- and reads off
-- that every all-heavy rank-three design owns a STRICTLY positive pair minor, stronger than
-- the shipped positive-triple-SUM statement.  EqualShareSevenThree closes, on the (7,3)
-- equal-share stratum only, the refutation channel of
-- Gtz.not_gtzWeightedAll_three_of_no_compatibleTriangle: a compatible triangle always
-- exists there.  BOTH ARE EDGE-HALF RESULTS AND NEITHER SETTLES ANYTHING -- compatibility
-- is NECESSARY for domination, the cubic tie leg is untouched, and the stratum is a measure
-- zero slice.  VeroneseRankFiveNoGo strengthens the shipped Veronese barrier
-- Gtz.not_abstractMetricTripleBound_sevenThree by adding the rank bound every real Y-Gram
-- satisfies for free: the shipped refuting witness has rank six, this one has rank at most
-- five, so the obvious escape from that barrier is closed.  It is a NO-GO about routes and
-- advances no cell.
import Gtz.Quantitative.EqualShareSevenThree
import Gtz.Quantitative.PairRungAggregate
import Gtz.Quantitative.VeroneseRankFiveNoGo

-- the BARRIER corpus: seven modules, every one of them a NEGATIVE result naming a family of
-- proof strategies that cannot work.  NONE OF THEM ADVANCES ANY CELL; they exist so that no
-- future agent re-attempts a lane this campaign has already paid for.  Read each file's own
-- PROVED / NOT PROVED header before citing it, and note in particular:
--   LiftedCoveringPresentation removes scope caveat (i) from the shipped Positivstellensatz
--     obstruction by lifting the two-leg disjunction, and calibrates the lifted support
--     notion to GtzWeightedAll 3 exactly.  It does NOT recover the degree reading, caveat
--     (ii), and its support floor is FOUR, not the five the source scratch conjectured.
--   TieRowLaw supplies the e_3 pair row law the shipped ChartHadamard header says is
--     missing, then shows the rung it opens points the WRONG WAY: pair-conditioned averaging
--     of the tie leg is strictly negative under AllHeavy at every weight and size.
--   DominationMatroidRefutation kills greedy/exchange/basis-augmentation selection outright.
--   GraphicRankThreeCap caps the graphic slice at six directions above size six.
--   TiltConcentration proves the tilt family is a CONSEQUENCE of strict GTZ -- the lane is
--     circular -- and TiltLevelOneSignLaw reduces its fate to the campaign's OPEN
--     non-total-tie question, so neither settles EcpStar.
--   ClassicalConstantAttained is FRAME-SIDE ONLY and constructs no WeightedDesign; its
--     bridge from a symmetric trace-k idempotent to a Parseval frame is NOT mechanized, and
--     cannot be made rational.  Its "attainment" is of the CLASSICAL constant 1/13 and is
--     unrelated to the chart-minimiser sense of Gtz/Reduction/ChartAttainment.lean.
-- TiltConcentration must precede TiltLevelOneSignLaw; the other five are independent.
import Gtz.Certificates.LiftedCoveringPresentation
import Gtz.Design.GraphicRankThreeCap
import Gtz.Ties.DominationMatroidRefutation
import Gtz.Quantitative.ClassicalConstantAttained
import Gtz.Quantitative.TieRowLaw
import Gtz.Quantitative.TiltConcentration
import Gtz.Quantitative.TiltLevelOneSignLaw

-- Crux assembly: the (6,3) counterexample NORMAL FORM.  SixThreeCrux bundles eight
-- constraints on one design and is inhabited IF AND ONLY IF GtzWeighted 6 3 fails, with no
-- open hypothesis on either side; the whole first-order layer (strong stationarity bundle,
-- argmax field, tight covering) is DERIVED in its namespace rather than carried as fields.
-- Read three things before citing it.
--   It is a REFORMULATION.  An equivalence cannot decide the cell it reformulates; what it
--     buys is that all eight constraints may be assumed at once without re-derivation.
--   The carrier is the DESIGN and the bundle is derived on its CHART point.  The objective
--     mismatch of Gtz/Reduction/CompactnessReduction.lean stands: a design-margin minimiser
--     is NOT a chart-objective minimiser, so this file's material does not transfer to
--     Gtz.exists_collared_allHeavy_minimiser_sevenThree.
--   The chart-side coverage combinatorics STOPS at two argmax blocks.  Three is reached on
--     the QUADRIC side by the shipped Gtz.three_le_card_activeSubsetImage_sixThree, from a
--     datum no crux carries -- the file header names why.
-- SevenThreeCrux has SEVEN fields, not eight: the equal-share exclusion has no (7,3) source,
-- and its production theorem carries the open GtzWeighted 6 3.
import Gtz.Quantitative.SixThreeCrux

-- Fourth-moment realness: the projective-2-design floor on the share-weighted fourth
-- moment of the direction Gram, sum_{c,d} s_c s_d gamma_cd^4 >= 3k/(k+2), UNCONDITIONAL at
-- every rank and size (no all-heavy, no uniform share, no nondegeneracy).  At rank three
-- the constant is 9/5.  Landed beside it is the FIELD-BLIND floor 2k/(k+1) -- the same
-- certificate with one summand deleted -- and the strict gap between the two for rank >= 2.
-- Read three things before citing it.
--   Realness is consumed at exactly ONE step, Gtz.sum_veroneseMomentTensor_swap, which holds
--     because the atom u u^T is a SYMMETRIC matrix.  The file header names it.
--   NOTHING over the complex numbers is formalised.  What is proved is the cost of deleting
--     the swap summand; identifying 2k/(k+1) as THE complex constant is a citation.
--   Sharpness is NOT proved, and there is no domination consequence -- this is substrate.
-- The constant is guarded: specialised to (7,3) uniform share it re-derives the shipped
-- Gtz.fourth_moment_ge_of_uniformShare with the SAME 49/5, by an independent route.
import Gtz.Quantitative.FourthMomentRealness

-- The switching / two-graph layer: the SECOND quantum of realness, after the fourth moment.
-- Gtz.switchedDesign is the action of per-atom sign flips on WeightedDesign at every rank
-- (Parseval survives because atomMatrix is quadratic), and domination is invariant under it
-- -- the legitimacy lemma that makes the sign pattern a GAUGE rather than data.  On top of
-- it: Gtz.edgeSign, Gtz.tripleParity, and the bridge
--   discriminantTie = excessGap + 2 * tripleParity * |p_ab p_ac p_bc|,
-- which isolates the ENTIRE non-sign-blind content of the tie leg in one +-1 bit, and prices
-- it at 4|product| (Gtz.abs_discriminantTie_sub_excessGap).  The two-graph axiom
-- Gtz.tripleParity_fourSet_product holds with NO hypothesis.
-- Read three things before citing it.
--   The vector-level switching invariance was ALREADY SHIPPED as Gtz.triangleProduct_smul in
--     Gtz/LinAlg/SignForcing.lean; what is new here is the DESIGN-level action and the
--     dictionary to discriminantTie.  Nothing there is re-derived.
--   NO CLAIM IS MADE ABOUT THE COMPLEX CASE.  The realness is argued in prose only; the
--     mechanized measure of it in this repo is SignForcing's field door (obtuse bound 4 over
--     R^3 against 7 over C^3), not anything proved here.
--   The SHARP COUNT of negative triangles at six and seven lines is NOT reached and is
--     WALLED in the file header with the two declined routes.  Section 8 proves only that no
--     single atom can have all of its triangles incoherent.
-- Guarded at four reference points in exact rational arithmetic: the (4,3) and (7,3) tie
-- strata both return discriminantTie = 0 EXACTLY at parity -1, and at the icosahedron the
-- parity decides domination outright.
import Gtz.Quantitative.SwitchingTwoGraph

-- The sign layer at the (6,3) crux, plus the realness law of a real Gram.  Two independent
-- pieces of substrate for the sign-side rungs.
--   THE PARITY-FREE GATE.  Gtz.dominates_of_excessGap_nonneg_of_discriminantTie_nonneg drops
--     the parity hypothesis of Gtz.dominates_of_coherent_of_excessGap_nonneg for what the
--     parity was only ever used to supply, so the coherent cell becomes one special case and
--     the vanishing-pairing cell Gtz.dominates_of_excessGap_nonneg_of_exists_atomPairing_eq_zero
--     a second, disjoint one.  Against Gtz.SixThreeCrux.hasNoDominatingTriple it contraposes to
--     THE SQUEEZE, Gtz.SixThreeCrux.discriminantTie_neg_of_excessGap_nonneg: at a crux a
--     nonnegative sign-blind gap forces a strictly negative tie leg.  Unwound
--     (Gtz.SixThreeCrux.isIncoherent_of_excessGap_nonneg) that single inequality says the
--     triple is incoherent, ALL THREE of its pairings are nonzero, and its gap is capped by
--     twice the pairing magnitude.  X0's disjunction, the coherent reading, the
--     vanishing-pairing reading and the quantitative cap are all corollaries of it.
--   THE REALNESS LAW.  Gtz.atomBracket_sq is Cauchy-Binet at rank three -- the Gram
--     determinant is the SQUARE of the bracket -- and Gtz.atomBracket_sq_eq_discriminantTie_add
--     shifts it onto the discriminant system's own six scalars.  Squaring returns the
--     campaign's E2 (Gtz.four_mul_atomPairingProduct_sq_eq) with its coplanar specialisation.
-- Read four things before citing it.
--   X0'S THIRD DISJUNCT IS VACUOUS.  Gtz.dominates_of_coherent_of_excessGap_nonneg carries NO
--     nonzero-pairing hypothesis, so the dichotomy needs no zero-pairing escape clause; the
--     vanishing-pairing case lands in the gap disjunct outright.
--   THE REALNESS INEQUALITY Gtz.two_mul_abs_atomPairingProduct_le_of_incoherent IS SLACK.  It
--     is an equality EXACTLY on the coplanar locus and nowhere else -- at the tetrahedron it
--     reads 2 <= 18 and at the icosahedron 54/(5*sqrt 5) <= 54/5.  A true constraint, NOT a
-- The chart reading law and the covering criterion. The total mass reading is
-- a weighted mean of the kappa readings, so no probe is negative for every
-- selection, a maximal selection of two or more labels is pointwise strict,
-- and a selection that reaches the maximal kappa reading at every probe is
-- positive definite outright. The three-lines instance reduces the chart
-- obligation to a covering selection about six explicit quadratic forms.
import Gtz.Design.ChartReadingLaw

-- The vertex cover cell.  The covering criterion asks a selection to hold a
-- maximal reading at every probe.  A join label bounded by a nonnegative
-- combination of two selected labels, and paid at complementary shares, never
-- beats the larger of the two.  Six scalar inequalities then force the vertex
-- triple of the three-lines chart and the star triple of the K4 chart, and the
-- axis probes plus the diagonal probe say exactly where the criterion is blind.
import Gtz.Design.ThreeLinesVertexCover
--     finished lever.
--   NOTHING OVER THE COMPLEX NUMBERS IS FORMALISED.  The prose records that the same expansion
--     carries 2*Re(p_ab p_bc p_ca) over C, so the two-valuedness of a real Gram determinant is
--     the realness content; that identification is a citation, not a theorem here.
--   NO COUNT AND NO GLOBAL CONTRADICTION.  Every statement about the crux is PER-TRIPLE.
--     Nothing here bounds how many triples can be incoherent, nothing bounds the pairing
--     magnitude at a crux beyond the cap above, and nothing transports to the Naimark dual.
-- Guarded at both ends: at the icosahedron X0's disjunction is satisfied by its GAP leg at all
-- twenty triples (Gtz.icosaDesign_excessGap_neg), so coherence forcing alone constrains the
-- icosahedral sign pattern NOT AT ALL; and at the (4,3) tie the parity-free gate FIRES on an
-- INCOHERENT triple (Gtz.dominates_tetraDesign_of_parityFreeGate), which the coherent cell
-- cannot reach, with the squeeze's conclusion failing there by exactly zero.
import Gtz.Quantitative.SixThreeCruxSigns

-- The disjoint two-block branch, KILLED on the chart side.  Gtz.SixThreeCrux.three_le_card_chartArgmaxFamily
-- collapses the shipped disjunction three_le_card_chartArgmaxFamily_or_disjoint_partition onto
-- its left branch: the argmax family of a (6,3) crux carries at least THREE triples, matching
-- the (7,3) floor that counting already gave.  Stated generally: at size = 2 * rank the argmax
-- family of a strictly interior global minimiser whose chart is a DESIGN's, at a NEGATIVE value,
-- is never contained in {C, C-complement} -- so it never has two members, and no set of rank
-- atoms is isolated from it.
-- THIS SUPERSEDES A STANDING OPENNESS CLAIM.  The SixThreeCrux header, and this file's own
-- SixThreeCrux cluster above, say the branch is open chart-side and reachable only from
-- Gtz.IsQuadricStationaryData.  It was already closed, by
-- Gtz.not_isChartStationaryData_of_isChartTwoBlockFamily_of_design_of_negativeValue in
-- Gtz.Quantitative.TwoBlockEliminationCertificate, which is phrased as TWO COMPLEMENTARY BLOCKS
-- and never says "disjoint" or "isolated" -- which is why a grep for either word missed it.
-- Nothing here ports the quadric chain; what was missing was the WELD, that at size = 2 * rank
-- a two-member argmax family IS a complementary pair.
-- Landed beside it, and NEW: the chart-side SATURATED-ATOM law, which
-- Gtz.Quantitative.ClassRouteCost records as absent.  A saturated atom's multiplier row is a
-- chart eigenvector of eigenvalue value + t_c, idempotence makes that 0 or 1, and negativity
-- picks 0 -- so the atom's weight is EXACTLY -value and it is a lightest atom.  It is an
-- EQUATION, sharper in form than the quadric 1 <= value, and it EXCLUDES NOTHING on its own:
-- -value <= t_c holds everywhere already.  What DOES cost blocks is having two of them: the
-- ClassRouteCost double count leaves only rank*|family| - size above the coverage floor, so at
-- (6,3) two saturated atoms force a FOURTH argmax triple, and a three-member family carries at
-- most one saturated atom.
-- Read two things before citing any of it.
--   ADMISSIBILITY IS LOAD-BEARING.  Gtz.chartTwoBlockUniformProjection_isChartStationaryData is
--     a (4,2) two-block datum with uniform weights at value = -1/4 = -1/size, NEGATIVE.  It is
--     inadmissible, and that is the only reason it does not refute the theorems here.
--   THREE IS A FLOOR, NOT A CONTRADICTION.  The (6,3) covering census has 2069 classes with two
--     or more members; this closes ONE of them.
import Gtz.Quantitative.ChartDisjointBlockExclusion

-- Gtz.Quantitative.CoherentCountFloor -- THE SHARP COHERENT COUNT.  The switching layer's own
-- header records, as a wall rather than an omission, that it "does not produce a NUMBER" for how
-- many triangles at a vertex must be coherent, and names two declined routes.  Route (i) is
-- executed here.  The mechanism is one identity: read at the design level the shipped gauge
-- Gtz.switchSign is MINUS the shipped Gtz.edgeSign (Gtz.switchSign_eq_neg_edgeSign, no
-- hypothesis, the vanishing pairing included), so after switching at a base the sign of an
-- off-base edge IS the parity of its triangle through that base
-- (Gtz.edgeSign_baseSwitchedDesign).  The coherence-through-base graph is then literally the
-- positive-edge graph of an honest design, a totally incoherent neighbourhood is pairwise obtuse
-- with the base, and the real obtuse cap 3 + 1 in R^3 bounds it by THREE
-- (Gtz.card_le_three_of_forall_incoherent_through_base, sharp at the tetrahedron).  Greedy
-- independence over a bare Finset of ordered pairs (Gtz.exists_independent_of_edges) turns the
-- cap into the count: Gtz.card_coherentPairsThroughBase_ge gives m - 4 coherent triangles through
-- EVERY atom of a rank-three design with nonzero pairings -- 2 at m = 6, 3 at m = 7 -- and the
-- family form Gtz.card_coherentPairsThroughBase_ge_of_family degrades gracefully, an orthogonality
-- costing one triangle rather than the whole count.  Composed with the substrate squeeze:
-- Gtz.SixThreeCrux.two_le_card_coherentPairsThroughBase_and_forall_negative -- two coherent
-- triangles through every crux atom, each with a strictly POSITIVE oriented product, a strictly
-- NEGATIVE sign-blind gap, and a tie leg strictly below twice that product; the (7,3) sibling
-- sits at three.  The vanishing-pairing branch is content, not caveat:
-- Gtz.SixThreeCrux.pairMinor_neg_of_common_orthogonalPartner says an atom orthogonal to two
-- others forces those two to span an INCOMPATIBLE edge, because excessGap collapses to
-- heavyExcess * pairMinor when two pairings vanish.  Landed alongside, and reusable far beyond
-- this rung: Gtz.tripleParity_eq_product_through_base, the four-set axiom SOLVED -- the parity of
-- any triangle is the product of the three parities joining it to any base, so the whole
-- two-graph is determined by its star at one vertex.
-- Read three things before citing any of it.
--   NO GLOBAL COUNT IS CLOSED.  Only the summed form Gtz.sum_card_coherentPairsThroughBase_ge is
--     landed.  Dividing by three -- each triangle counted once per vertex, hence m(m-4)/3, i.e. 4
--     of the 20 at m = 6 -- needs a three-to-one fibre count that is NOT performed.
--   THE COUNT DOES NOT NARROW THE TWO-GRAPH.  The recorded enumeration at six points leaves eight
--     isomorphism classes surviving every combinatorial constraint, the icosahedral one at five
--     coherent triangles per vertex, comfortably inside any band this route reaches.
--   THE NONVANISHING HYPOTHESIS IS REAL.  A crux is not known to have all pairings nonzero, and
--     Gtz.IsPairwiseObtuse is STRICT, so the cap genuinely breaks at a zero pairing.  The honest
--     statement without hypotheses is the dichotomy
--     Gtz.SixThreeCrux.two_le_card_coherentPairsThroughBase_or_exists_orthogonalPair.
import Gtz.Quantitative.CoherentCountFloor

-- Gtz.Quantitative.CoherentCountFloor, ADDENDUM: THE GLOBAL COUNT IS NOW CLOSED TOO, so the
-- first caveat of the cluster above -- "NO GLOBAL COUNT IS CLOSED" -- is SUPERSEDED and should
-- not be cited.  Section 8 of the module carries the three-to-one fibre count the caveat said was
-- not performed: Gtz.coherentFlags (a base together with a coherent pair through it) fibres over
-- Gtz.coherentTripleSets with at most three flags per triangle, one per vertex
-- (Gtz.card_filter_flagAtoms_le_three, whose determinacy step is the ordered-pair lemma
-- Gtz.orderedPair_eq_of_pairFinset_eq), so Gtz.card_coherentTripleSets_ge divides the summed count
-- and gives m(m-4) <= 3 * card -- at least FOUR of the twenty triangles at (6,3)
-- (Gtz.four_le_card_coherentTripleSets_sixThree) and SEVEN of the thirty-five at (7,3).  The other
-- two caveats stand unchanged: the count does not narrow WHICH two-graph a crux carries, and the
-- nonvanishing hypothesis is real.  A third is added here -- the global count is a bare
-- CARDINALITY and says nothing about how the coherent triangles are distributed, so it is not a
-- covering statement and produces no dominating triple.

-- Gtz.Quantitative.ActiveOverlapPatternsSixThree: the OVERLAP CLASSIFICATION of a three-member
-- active family.  Gtz.SixThreeCrux.three_le_card_chartArgmaxFamily put a floor of three under the
-- argmax family of a (6,3) crux; this module says what three covering triples of six atoms can be.
-- Three-set inclusion-exclusion (Gtz.card_union_three_add_pairwiseOverlapSum) plus the fact that
-- distinct equal-card blocks cannot overlap fully leaves EXACTLY THREE SHAPES, and
-- Gtz.overlapPattern_trichotomy_sixThree is the disjunction, stated in ordering-free invariants so
-- that no relabelling is needed at the point of use:
--   TRIANGLE  overlaps 1,1,1, empty core, private parts 1,1,1;
--   CHAIN     overlaps 2,1,0, empty core, private parts 0,1,2 -- and the disjoint pair is a
--             COMPLEMENTARY pair (Gtz.eq_compl_of_card_inter_eq_zero_sixThree);
--   STAR      overlaps 2,1,1, core one atom, private parts 1,1,2 -- and the core IS
--             Gtz.HasSaturatedAtom (Gtz.hasSaturatedAtom_triple_iff).
-- The private counts come from one identity, Gtz.card_privateParts_eq_pairwiseOverlapSum_sixThree:
-- TOTAL PRIVATE MASS EQUALS TOTAL OVERLAP MASS, three at the core-free patterns and four at the
-- star.  Its corollary Gtz.exists_nonempty_blockPrivatePart_sixThree says every pattern has a
-- private atom, which is what makes Gtz.Quantitative.PrivateAtomLocalisation applicable at all;
-- Gtz.private_of_mem_blockPrivatePart_of_isActiveFamily is the bridge to that file's quantifier and
-- Gtz.overlapAbsSum_ge_of_isActiveFamily_triple the cross-mass inequality it yields.
-- The crux weld is Gtz.SixThreeCrux.exists_overlapPattern_of_card_chartArgmaxFamily_eq_three, with
-- Gtz.SixThreeCrux.le_pairwiseOverlapSum_chartArgmaxFamily as the unconditional floor that survives
-- inside a larger family.  At (7,3) the identity drops to 2 + core and the shapes become PATH,
-- SPLIT and CORE; below one the outer two die -- the split's third block is ISOLATED and the core
-- is SATURATED -- leaving Gtz.pathPattern_of_isActiveFamily_of_value_lt_one_sevenThree, the PATH
-- CLASSIFICATION the header of Gtz.Quantitative.PrivateAtomLocalisation records as dropped.
-- Read four things before citing any of it.
--   THE STAR IS NOT EXCLUDED AT A CRUX.  The chart-side saturation law is an EQUATION, not an
--     exclusion: Gtz.SixThreeCrux.weight_eq_neg_chartObjective_of_starPattern pins the core atom's
--     weight to -chartObjective and closes NOTHING, since six weights at or above -chartObjective
--     summing to one are consistent for every value in the window.  The crux statement therefore
--     keeps the star as an explicit third disjunct.
--   THE TWO SIDES ARE NOT INTERCHANGEABLE.  The star DOES die below one on the QUADRIC side, by
--     Gtz.one_le_value_of_hasSaturatedAtom_of_isActiveFamily -- that is
--     Gtz.triangle_or_chain_of_isActiveFamily_of_value_lt_one_sixThree.  A Gtz.SixThreeCrux carries
--     Gtz.IsChartStationaryData and never Gtz.IsQuadricStationaryData, so that theorem does NOT
--     apply to a crux and the private-atom kit does not reach one either.
--   NON-VACUITY OF THE BELOW-ONE QUADRIC COROLLARIES IS OPEN.  The header of
--     Gtz.Quantitative.PrivateAtomLocalisation records, as a verified-but-UNLANDED fact, that a
--     nonempty private part already forces 1 <= value -- and every pattern here has one.  If that
--     is right the three-member below-one hypothesis is contradictory and those two corollaries are
--     vacuously true.  The CLASSIFICATION itself carries no such hypothesis and is not vacuous.
--   NOTHING HERE EXCLUDES A TRIANGLE OR A CHAIN, on either side, and NOTHING HERE CONSTRAINS AN
--     ARGMAX FAMILY OF FOUR OR MORE MEMBERS beyond the unconditional overlap floor: three distinct
--     members of a larger family need not cover, and the classification consumes covering.
import Gtz.Quantitative.ActiveOverlapPatternsSixThree

-- Gtz.Quantitative.ChartDuality: THE CHART DUAL, and the exact boundary of what transports
-- across it.  The campaign ledger's TIER D asked for a dual design whose atom pairings are the
-- NEGATIVES of the primal's (D1), whose leverages are 1/t_c - l_c (D2), whose two-graph is the
-- COMPLEMENT of the primal's (D3), and whose chart gap adds to the primal's to give a diagonal
-- (D5).  All four are proved here at every size and rank from ONE construction:
-- 1 - Gtz.projectionOfDesign is symmetric, idempotent, of trace m - k, so
-- Gtz.exists_orthonormalFrame_of_symmetric_idempotent factors it and
-- Gtz.designOfOrthonormalFrame reattaches the ORIGINAL weights.  Gtz.IsChartDual names the
-- relation, Gtz.exists_isChartDual builds it, Gtz.IsChartDual.symm makes it an involution, and
-- at (6,3) the dual rank is again three -- the cell is literally self-dual.
-- The load-bearing readings: Gtz.dotProduct_chartDual_of_ne (D1, SAME zero set),
-- Gtz.leverageOf_chartDual and Gtz.atomShare_chartDual (D2, s' = 1 - s),
-- Gtz.tripleParity_chartDual (D3, THE ANTI-PARITY LAW), Gtz.chartPointGap_add_chartDual (D5).
-- Read three things before citing any of it.
--   THERE ARE NOW TWO DUALS AND THEY ARE DIFFERENT DESIGNS.  Gtz.dualDesign of
--     Gtz/Reduction/SplitTransfer.lean is built from a different isometry precisely so that the
--     LOEWNER FLIP Gtz.exists_naimarkDual_loewnerEquiv holds; it does NOT have negated pairings.
--     The chart dual has negated pairings and does NOT satisfy the flip -- proved, not conjectured,
--     by Gtz.exists_naimarkDual_dominates_and_chartDual_not_dominates at the new rational
--     all-heavy (6,3) witness Gtz.orthoSplitDesign.  ALWAYS SAY WHICH DUAL YOU MEAN.
--   THE LEDGER'S D4 BAND IS THEREFORE UNAVAILABLE.  Its antecedent asked one object to carry both
--     the parity flip and the crux's allHeavy / non-dominating transport; no object does.
--   THE ANTI-PARITY LAW NEEDS NONVANISHING PAIRINGS, because the shipped edgeSign convention sends
--     zero to +1.  The sign-blind half, Gtz.atomPairingProduct_chartDual, is hypothesis-free.
--     Gtz.exists_antiParityPartner_sixThree is the repaired form of the anti-parity partner: it
--     quantifies over PAIRWISE DISTINCT triples, because Gtz.tripleParity_degenerate makes the
--     unrestricted version UNSATISFIABLE.
import Gtz.Quantitative.ChartDuality

-- Gtz.Quantitative.ActiveOverlapPatternsSixThree, ADDENDUM: the private-mass identity now has a
-- SET-LEVEL form.  The three private parts are pairwise disjoint
-- (Gtz.disjoint_blockPrivatePart_first_second and its two siblings), so
-- Gtz.card_union_blockPrivateParts_eq_pairwiseOverlapSum_sixThree upgrades the counting identity to
-- a statement about the union, and Gtz.card_union_blockPrivateParts_of_trianglePattern_sixThree
-- reads off that AT THE TRIANGLE THE PRIVATE ATOMS THEMSELVES FORM A TRIPLE -- by coverage exactly
-- the complement of the triple of meeting points, so the triangle splits the six atoms into two
-- triples canonically.  NEITHER OF THOSE TWO TRIPLES IS KNOWN TO BE AN ARGMAX BLOCK, and nothing
-- here says it is; the split is a structural refinement of the pattern, not a new active family.

-- Gtz.Quantitative.ExcessGapCensus -- the excess-gap census at the (6,3) crux.  The rung was
-- commissioned to produce a LOWER bound on #(triples with excessGap >= 0); it does not exist, and
-- the refutation is a theorem here rather than prose.  What the cluster proves:
--   THE CENSUS OF THE ICOSAHEDRON IS EMPTY, Gtz.censusTripleSets_icosaDesign_eq_empty -- every one
--     of its twenty triples has sign-blind gap exactly -14/5.  Gtz.icosaDesign_allHeavy and the new
--     Gtz.icosaDesign_hasNoParallelPair give it two of the crux's sign-blind fields, and excessGap
--     reads ONLY the three heavy excesses and the three squared pairings, so no hypothesis
--     expressible in sign-blind data can force a census triple to exist.
--   THE QUARTER WINDOW, Gtz.SixThreeCrux.excessGap_lt_quarter_mul_heavyExcess_prod -- at a crux
--     excessGap < u_a u_b u_c / 4 at EVERY triple with no hypothesis, i.e. the normalized edge sum
--     q_ab + q_ac + q_bc exceeds 3/4 everywhere.  Sharp: the chain closes with equality at
--     q = 1/4 on all three edges, the split-tetrahedron tie.
--   THE CENSUS CEILING, Gtz.SixThreeCrux.card_censusTripleSets_le_sixteen and its per-atom form at
--     eight of ten, by composing the substrate squeeze with the shipped coherent floors.
--   THE TWO-SIDED SIGN BAND -- the upper halves are new.  For ANY (6,3) design with nonvanishing
--     pairings the coherent triples number between four and sixteen
--     (Gtz.card_coherentTripleSets_mem_band_sixThree) and between two and eight through every atom
--     (Gtz.card_coherentPairsThroughBase_mem_band_sixThree).  The ceilings run the shipped floors
--     on the ANTI-PARITY PARTNER, whose coherent triples are exactly this design's incoherent ones.
--   THE SET-LEVEL INVARIANCE, Gtz.tripleParity_congr_of_eq_triple and
--     Gtz.excessGap_congr_of_eq_triple -- both sign-blind scalars are functions of the
--     three-element SET, which is what the existentially-ordered triple families needed.
-- WHAT THIS CLUSTER DOES NOT CLOSE:
--   NO CENSUS FLOOR AT ANY THRESHOLD.  The icosahedral theorem says none is available from
--     sign-blind data at all, so a sector table keyed on the census runs at threshold T = 0 and
--     gains nothing.  A floor is reachable only to an argument consuming two-graph realizability.
--   NO TWO-GRAPH CLASS IS EXCLUDED.  The band [2,8] is SHARP at both ends and leaves twelve of the
--     sixteen isomorphism classes standing; the icosahedron sits at five coherent per vertex,
--     comfortably inside it.
--   NOTHING ABOUT IsEmpty for either crux, and no bound on the census from below at any atom.
--   Gtz.IsCoSingletonSpreadLemma IS STATED, NOT PROVED.  The co-singleton cap
--     Gtz.SixThreeCrux.not_posSemidef_coSingleton_sub_five is CONDITIONAL on it.
import Gtz.Quantitative.ExcessGapCensus

-- Gtz.Quantitative.ExcessGapCensus, ADDENDUM: THE D6 OBLIGATION IS DISCHARGED, so the caveat above
-- is superseded and must not be cited.  Gtz.isCoSingletonSpreadLemma is a THEOREM and
-- Gtz.SixThreeCrux.not_posSemidef_coSingleton_sub_five is UNCONDITIONAL: no co-singleton of a (6,3)
-- crux reaches five times the identity.  The route needs no square root -- whiten the co-singleton
-- ALREADY SCALED by the uniform weight 1/5, which is positive definite, so
-- Gtz.exists_congruence_to_one supplies the congruence directly; re-index the five surviving atoms
-- by the order isomorphism of {c}^c and read them through Gtz.whitenedFamilyDesign as a genuine
-- Gtz.WeightedDesign 5 3, where Gtz.gtzWeighted_corank_two 3 applies; transport the floor back with
-- Gtz.posSemidef_congr_right.  With the crux field hasStrictlyDominatingCoSingletons this is the
-- two-sided window Gtz.SixThreeCrux.coSingletonWindow.
-- STILL NOT CLOSED: the window EXCLUDES NOTHING BY ITSELF.  It constrains each of the six
-- co-singletons separately and is consistent with every weight vector a crux could carry; the
-- upper end is genuinely attained at the (6,3) diamond ties, so it is a true constraint with no
-- slack rather than a contradiction in waiting.

-- Gtz.Quantitative.TwoGraphCollision: THE SIGN LAYER OF THE (6,3) CELL, AS ONE DECIDABLE OBJECT,
-- WITH EVERY KNOWN CONSTRAINT PROVED AND APPLIED.  A two-graph on six atoms is its LINK at atom 0
-- -- ten parities, a Nat below 1024 -- because Gtz.tripleParity_eq_product_through_base is
-- hypothesis-free, so the four-set cocycle law holds DEFINITIONALLY and no switching gauge has to
-- be fixed at the design level.  Gtz.sectorIncoherent decodes an arbitrary triple as the
-- exclusive-or of three link bits and Gtz.sectorIncoherent_linkWordOf proves the decode agrees with
-- Gtz.tripleParity at EVERY triple of every design, degenerate ones included.
--   THE THREE LEVERS, ALL PROVED.  L1 is the shipped Gtz.card_le_three_of_forall_incoherent_through_base.
--     L2, NEW, is Gtz.card_le_three_of_forall_coherent_through_base: the same cap with the parities
--     reversed, obtained by running L1 on the anti-parity partner Gtz.exists_antiParityPartner_sixThree.
--     L3, NEW and the deepest, rests on Gtz.sum_erasePair_weight_mul_atomPairing -- THE EDGE LAW,
--     the Parseval identity read at an off-diagonal entry with the two diagonal terms split off,
--     sum_e t_e p_ce p_ed = p_cd (1 - s_c - s_d).  Multiplying by p_cd makes each summand the
--     oriented triple product of {c,d,e}, whose sign IS the parity, so a uniformly signed edge
--     forces s_c + s_d off one (Gtz.atomShare_add_atomShare_lt_one_of_coherentEdge and
--     Gtz.one_lt_atomShare_add_atomShare_of_incoherentEdge) and three such edges in a perfect
--     matching contradict Gtz.sum_atomShare_eq_rank.
--   THE RESIDUE.  Gtz.card_residualSectors: 842 OF THE 1024 TWO-GRAPHS SURVIVE, in eight of the
--     sixteen isomorphism classes; Gtz.card_leverOneSectors records 948 for L1 alone and
--     Gtz.card_leverOneAndTwoSectors 872 for L1 and L2, so the two new levers are worth 76 and 30
--     patterns.  Gtz.SixThreeCrux.linkWord_mem_residualSectors puts every crux with nonvanishing
--     pairings inside Gtz.residualSectors, ONE explicit decidable object for X7 and for any later
--     campaign.
-- THIS DOES NOT CLOSE THE (6,3) CELL, AND THE RESIDUE IS SHARP RATHER THAN MERELY BEST-KNOWN.
--   THE SECTOR TABLE DOES NOT EMPTY: 842 of 1024 survive, and this is now the WHOLE known
--     combinatorial lane, not a stage of it -- all three levers are proved above.
--   EVERY ONE OF THE EIGHT SURVIVING CLASSES IS REALISED BY A DESIGN, by an explicit six-tuple of
--     integer directions with exact positive rational Parseval coefficients, so NO CORRECT
--     SIGN-ONLY ARGUMENT CUTS ANY OF THEM.  Representatives are pinned both ways by
--     Gtz.sectorSurvives_survivingClassRepresentatives and
--     Gtz.not_sectorSurvives_killedClassRepresentatives.
--   NO SURVIVING CLASS HAS A MAGNITUDE MARGIN: the per-class infimum of the domination margin is
--     exactly one, measured to eighty digits, so there is no per-class inequality to mechanize.
--   THE WHOLE TABLE LIVES IN THE NONVANISHING BRANCH.  All three levers need pairings that do not
--     vanish and a crux is NOT known to satisfy that; two DISJOINT orthogonal pairs block all
--     thirty L1 tests at once and revert the table to all 1024 patterns.  The hypothesis is carried
--     explicitly and is not removable by anything here.
--   THE COMPLEMENT FILTER IS NOT APPLIED: it would need the complement two-graph to be carried by
--     another CRUX, and Gtz.exists_naimarkDual_dominates_and_chartDual_not_dominates says the chart
--     dual is not the Naimark dual.
--   NOTHING ABOUT IsEmpty for either crux.
import Gtz.Quantitative.TwoGraphCollision

-- Gtz.Quantitative.TwoGraphCollision, ADDENDUM (section 8): ONE PIECE OF THE VANISHING-PAIRING
-- BRANCH IS REACHED, so the caveat above is sharpened rather than superseded.  At an ORTHOGONAL
-- edge the edge law's right-hand side is identically zero, so the four star products must CANCEL
-- and the edge CANNOT BE SIGN-SATURATED AT ALL, in either parity --
-- Gtz.not_forall_coherent_of_orthogonalEdge and Gtz.not_forall_incoherent_of_orthogonalEdge,
-- strictly stronger than the share inequalities the nonvanishing case gives.  So L3's obstruction
-- survives an orthogonality ON a matching edge.
-- STILL NOT CLOSED: L1 and L2 genuinely FAIL at a vanishing pairing rather than merely resisting
-- proof, because Gtz.card_le_succ_of_isPairwiseObtuse_on demands STRICT obtuseness and the
-- non-strict cap in R^3 is six, not four.  Gtz.SixThreeCrux.linkWord_mem_residualSectors therefore
-- still carries the global nonvanishing hypothesis, and nothing here removes it.

import Gtz.Quantitative.SixThreeExclusionFrontier

-- Gtz/Quantitative/SixThreeExclusionFrontier.lean -- THE TERMINAL MODULE OF THE (6,3)
-- EXCLUSION CAMPAIGN.  It contracts Gtz.SixThreeCrux as far as the landed material allows
-- and names what survives.  Four things land here.  (1) THE SHARP WINDOW: the crux's chart
-- value lies in [-4/27, 0), not the shipped [-1/6, 0) -- free from data the crux already
-- carries, via Gtz.neg_four_div_twentySeven_le_value_of_isChartStationaryData, with the
-- (7,3) sibling at -10/77 against -1/7.  (2) THE UNIFIED STAR LAW: an edge whose four
-- triples all carry the SAME parity has its own pairing nonzero AND its two shares off one,
-- under STAR-nonvanishing alone -- where the shipped saturated-edge lemmas asked for GLOBAL
-- nonvanishing and the shipped orthogonal-edge lemmas covered only the vanishing edge.  One
-- statement subsumes all four.  (3) THE ZERO-PAIRING BRANCH, given content: at a crux an
-- orthogonal edge with nonvanishing star carries BOTH parities among its four triples.
-- (4) THE FRONTIER Gtz.SixThreeCrux.frontier, hypothesis-free, and the design-level
-- REFUTATION TARGET Gtz.IsSixThreeRefutationCandidate, whose emptiness SUFFICES for the
-- wall cell and -- with the (7,3) half -- for GtzOriginal n 3 at every positive n.
-- WHAT THIS DOES NOT CLOSE, AND THE CAPITALS ARE THE POINT: IsEmpty Gtz.SixThreeCrux IS
-- STILL OPEN, AND NOTHING HERE APPROACHES IT.  The frontier is a CONJUNCTION THAT IS NOT
-- CONTRADICTORY.  THE SIGN LANE IS CLOSED IN BOTH DIRECTIONS: all three levers are proved
-- and they leave Gtz.card_residualSectors = 842 of the 1024 two-graphs in eight isomorphism
-- classes, each realised by an explicit design, so no correct sign-only argument cuts any of
-- them.  THE CENSUS LANE IS EMPTY BY THEOREM (Gtz.censusTripleSets_icosaDesign_eq_empty).
-- THE ZERO-PAIRING BRANCH IS NOT CLOSED EITHER -- it is merely no longer a black hole.
-- THE SINGLE HIGHEST-VALUE MISSING INEQUALITY IS A LOWER BOUND ON |chartObjective| AT A
-- CRUX; without it the domination margin's constrained infimum is exactly one in every
-- surviving sign class, so there is NO per-sector magnitude inequality to mechanize.

import Gtz.Reduction.StressWalk

-- Gtz/Reduction/StressWalk.lean -- CRYSTALLIZATION ONE ATOM BELOW THE SHIPPED CAP, AND WITH
-- IT THE ARROW THE TREE WAS MISSING.  Gtz.exists_null_direction asks its perturbation to
-- annihilate SEVEN functionals -- the six upper-triangle Parseval coordinates AND the total
-- mass -- so Gtz.crystallization stops at M(k) = k(k+1)/2 + 1 and at rank three cannot reach
-- (7,3).  Gtz.exists_parsevalNullDirection DROPS THE MASS FUNCTIONAL by composing
-- Gtz.momentMap with LinearMap.fst: six functionals on seven unknowns always have a kernel,
-- so EVERY (7,3) design carries a stress and the hypothesis relaxes to k(k+1)/2 < m.  The
-- price is that the mass drifts, and the whole content is that the drift is AFFINE -- along
-- w(s) = t + s*stress the mass is exactly 1 - s*A with A = sum stress -- so after normalising
-- the sign of A the walk that terminates is also the walk that does not gain mass, landing at
-- W in (0,1].  Parseval is preserved EXACTLY along the whole line.  A mass BELOW one is a
-- GIFT, not a loss: Gtz.Dominates reads the WEIGHT-FREE Gtz.subsetSum, so a triple dominating
-- the shrunken atoms gives W*S >= I hence S >= (1/W)*I >= I --
-- Gtz.posSemidef_sub_one_of_smul_sub_one, which is where W <= 1 is spent.
--   THE FLAGSHIP: Gtz.gtzWeighted_seven_three_of_six_three, demanding nothing beyond (6,3)
--     where the pre-existing Gtz.gtzWeighted_seven_three_of_six_three_of_heavy still demanded
--     Gtz.GtzWeightedHeavy 7 3.  With the shipped converse the two cells are EQUIVALENT
--     (Gtz.gtzWeighted_six_three_iff_seven_three), so the campaign may fight at whichever
--     carries more structure -- and RANK THREE IS NOW ONE OBJECT AS AN IFF,
--     Gtz.rank_three_iff_six_three, sharpening Gtz.rank_three_iff_the_two_residuals from a
--     conjunction of two cells to a single cell.  Gtz.liftingLemma_two_iff_six_three does the
--     same for Gtz.liftingLemma_two_iff_the_two_residuals.
--   THE CAP DROPS AT EVERY RANK: Gtz.crystallizationSharp at M'(k) = k(k+1)/2, so rank four's
--     single object falls from (11,4) to (10,4) (Gtz.gtzWeightedAll_four_of_ten) and
--     Gtz.gtzWeightedAll_of_veroneseTop states one object per rank at the Veronese dimension.
--     At rank two M'(2) = 3 and every size at or below three is already a theorem, so
--     Gtz.gtzWeightedAll_two_of_walk reproves weighted rank two from the pigeonhole -- and a
--     transitive walk over ConstantInfo.value? (allowOpaque := true) confirms its proof term
--     never reaches Gtz.gtz_rank_two, against a POSITIVE CONTROL in which
--     Gtz.rank_three_of_the_two_residuals correctly does.
--   THE ALL-HEAVY WINDOW DROPS BY THE SAME ATOM, and this is the STRONGEST rank-three
--     reduction in the tree: Gtz.gtzWeightedAll_of_heavy_bounded reaches its cap through
--     Gtz.crystallization and that call is the ONLY place the cap enters -- the deflation
--     induction beneath it merely DECREASES the size -- so running it under
--     Gtz.crystallizationSharp gives Gtz.gtzWeightedAll_of_heavyVeroneseWindow and hence
--     Gtz.rank_three_of_heavy_six_three: rank three from the ALL-HEAVY (6,3) cell ALONE.
--     That is STRICTLY STRONGER than the plain arrow, because Gtz.GtzWeightedHeavy 6 3 is a
--     weaker hypothesis than Gtz.GtzWeighted 6 3, and it sharpens all three of
--     Gtz.rank_three_of_heavy_residuals (heavy at six AND seven), Gtz.rank_three_of_heavy_top
--     (heavy at seven) and Gtz.gtz_original_rank_three_of_heavy.  So the AllHeavy conjunct of
--     Gtz.IsSixThreeRefutationCandidate is not a restriction of the search but a property of
--     it: the whole rank-three conjecture now sits on all-heavy (6,3) designs.
--     AND THAT CHAIN IS INDEPENDENT OF SENGUPTA-PAUTOV.  Its size-five rung is discharged by
--     Gtz.gtzWeightedAll_two_of_walk rather than by the shipped Gtz.gtz_rank_two, so the
--     transitive walk from Gtz.rank_three_of_heavy_six_three reaches 39692 constants and
--     NEITHER Gtz.gtz_rank_two NOR Gtz.exists_dominating_pair_of_heavy, where the same walk
--     from Gtz.rank_three_of_the_two_residuals reaches both (POSITIVE CONTROL).
-- THIS PROVES NOTHING ABOUT (6,3).  It deletes the SECOND open cell of the rank-three
-- frontier and leaves the first exactly as open as it was: IsEmpty Gtz.SixThreeCrux is
-- untouched and remains the wall.  The frontier shrinks in COUNT, from two objects to one,
-- not in difficulty.
-- THERE IS NO ALL-HEAVY VARIANT OF THE ARROW ITSELF, and it should not be attempted -- which
-- is NOT in tension with the heavy WINDOW result above, since that one reruns the shipped
-- deflation induction under the sharper cap and never transports all-heaviness ALONG the
-- walk.  What fails is Gtz.GtzWeightedHeavy 6 3 -> Gtz.GtzWeightedHeavy 7 3: the reduced
-- atoms are scaled by sqrt(W) <= 1, so leverages SHRINK and all-heaviness is destroyed.  A
-- measured (7,3) design of three axis spikes and four whitened planar atoms, all leverages
-- above one, walks to W = 6/7 with support five and a reduced atom of leverage EXACTLY one
-- [exact rational, outside Lean].  So Gtz.gtzWeighted_seven_three_of_six_three_of_heavy is
-- not subsumed.
-- THE ARGUMENT HAS NO COMPLEX ANALOGUE, BY A DIMENSION COUNT: the stress exists because seven
-- rank-one symmetric matrices cannot be independent in Sym_3(R), of dimension six, whereas
-- Herm_3(C) has real dimension nine and 7 < 9 leaves seven complex atoms with NO stress at
-- all.  Same mechanism as Gtz.hermitianMomentFloor_lt_realMomentFloor, and consistent with
-- Gtz.complexGtzWeighted_six_three_fails: the arrow proved here is a REAL theorem and cannot
-- transport a false complex (6,3) into a complex (7,3).

import Gtz.Quantitative.SixThreeCruxPropagation

-- Gtz/Quantitative/SixThreeCruxPropagation.lean -- IsEmpty Gtz.SevenThreeCrux IS NOW DERIVED
-- RATHER THAN ASSUMED, so every terminus of the exclusion campaign loses its second open
-- antecedent.  Gtz.isEmpty_sevenThreeCrux_of_gtzWeighted_six_three does the work; the two
-- termini Gtz.gtzWeightedAll_three_of_forall_not_isSixThreeRefutationCandidate_sharp and
-- Gtz.gtzOriginal_rank_three_of_forall_not_isSixThreeRefutationCandidate_sharp then stand on
-- the (6,3) BOX SEARCH ALONE, and Gtz.gtzWeightedAll_three_of_isEmpty_sixThreeCrux is the
-- two-crux assembly Gtz.gtzWeightedAll_three_of_isEmpty_cruxes on ONE crux.
-- NOTHING HERE APPROACHES IsEmpty Gtz.SixThreeCrux, which is still the wall and still open.
-- The (7,3) crux is not refuted either -- it is shown to be a CONSEQUENCE of the (6,3) cell,
-- so a counterexample hunt may now run at (6,3) exclusively and lose nothing.

import Gtz.Reduction.RankThreeFromSixThree

-- Gtz/Reduction/RankThreeFromSixThree.lean -- WHAT THE DELETED ANTECEDENT BUYS DOWNSTREAM.
-- Gtz/Quantitative/SixThreeCruxPropagation.lean spent the arrow on the two termini; this
-- spends it on everything else the tree had phrased at (7,3), at a PAIR of cells, or at a
-- DICHOTOMY.  Every theorem is a composition and every original is left untouched.
--   THE ALL-HEAVY MINIMISER DICHOTOMY COLLAPSES.  Gtz.exists_allHeavy_minimiser_of_not_rank_three
--     offers a minimising counterexample at (6,3) OR at (7,3); its (7,3) branch was reachable
--     only through the missing arrow, so Gtz.exists_allHeavy_minimiser_of_not_rank_three_sharp
--     hands back the (6,3) branch alone.  A counterexample hunt no longer has two shapes.
--   A THIRD CELL JOINS THE EQUIVALENCE CLASS, AND IT IS AT ANOTHER RANK.
--     Gtz.gtzWeighted_six_three_iff_seven_four: Naimark duality at m = 7 sends rank three up
--     to (7,4) via Gtz.gtzWeighted_seven_four_of_seven_three, and Gtz.gtzWeighted_of_spike
--     sends (7,4) back down to (6,3).  That loop did not close before.  The tree's lowest
--     rank-four entry into rank three was Gtz.gtzWeightedAll_three_of_eight_four; it is now
--     Gtz.gtzWeightedAll_three_of_seven_four, one size lower and an iff rather than an arrow.
--   THE DOUBLY-HEAVY AND LINE-COUNT RESIDUALS MOVE TO SIZE SIX.
--     Gtz.gtzWeightedAll_three_of_doublyHeavy_six_three and Gtz.gtzWeightedAll_three_of_sixLines
--     pose their narrowings on TWENTY triples instead of thirty-five.  Both ride
--     Gtz.rank_three_of_heavy_six_three; Gtz.gtzWeightedHeavy_six_three_of_doublyHeavy was
--     already in the tree at size six and had nowhere to go, because the only heavy-to-rank
--     arrow, Gtz.rank_three_of_heavy_top, starts at seven.
--   CRUXES DESCEND.  Gtz.isEmpty_sevenThreeCrux_of_isEmpty_sixThreeCrux and its contrapositive
--     Gtz.nonempty_sixThreeCrux_of_nonempty_sevenThreeCrux: any (7,3) crux is accompanied by a
--     (6,3) crux.  THE CONVERSE IS NOT PROVED and does not follow -- 
--     Gtz.nonempty_sevenThreeCrux_of_not_gtzWeighted_seven_three carries GtzWeighted 6 3 as a
--     hypothesis, so it cannot be run at a design that refutes it.  One direction only.
-- NOTHING HERE TOUCHES IsEmpty Gtz.SixThreeCrux.

import Gtz.Quantitative.OrthogonalEdgeSectors

-- Gtz/Quantitative/OrthogonalEdgeSectors.lean -- THE SIGN LAYER WITH ONE PAIRING ALLOWED TO
-- VANISH.  Gtz.residualSectors and Gtz.SixThreeCrux.linkWord_mem_residualSectors need all
-- FIFTEEN pairings nonzero and a crux supplies none of them; the vanishing branch had the
-- mathematics (Gtz.not_forall_coherent_of_orthogonalEdge and its sibling) but no aggregate,
-- and Gtz/Quantitative/SixThreeExclusionFrontier.lean recorded the consequence as PROSE --
-- "measured on the sector table outside Lean, one orthogonal edge leaves 840".  It is now a
-- theorem, Gtz.card_residualSectorsOrthEdgeZeroOne, and the branch is one decidable object.
--   WHAT MADE IT WORK WAS RELOCALIZING L2.  L1's cap
--     Gtz.card_le_three_of_forall_incoherent_through_base already took PER-EDGE nonvanishing;
--     L2's went through Gtz.exists_antiParityPartner_sixThree, whose hypothesis is GLOBAL.
--     Gtz.card_le_three_of_forall_coherent_through_base_local unpacks it --
--     Gtz.exists_isChartDual_sixThree is hypothesis-free and the two transport laws consume
--     one edge each -- and that is the step the branch was missing.  A base and a four-set
--     span five of six atoms, so a configuration avoids the edge exactly when the OMITTED
--     atom is 0 or 1: TEN of the thirty.  ORTH needed no repair; it was already local.
--   THE LEDGER, ALL BY decide +kernel: L1 alone 994, L2 alone 994, both 964, ORTH alone 896,
--     all three 840 -- against 842 in the nonvanishing branch.
--   L3 IS ABSENT AND MUST BE.  A matching edge carries the third lever only where
--     Gtz.atomShare_add_atomShare_lt_one_of_coherentEdge applies, and that needs the edge's OWN
--     pairing nonzero, not merely its star; every perfect matching either contains {0,1} or
--     matches 0 elsewhere and then THAT edge's star runs through {0,1}, so the honest count of
--     usable matchings here is ZERO.  Nothing is lost --
--     Gtz.sectorCount_orthEdgeZeroOne_matchingThroughEdge_redundant grants L3 at the three
--     matchings through the vanishing edge anyway and finds it removes NO two-graph, a count
--     of zero and hence set containment rather than a cardinality coincidence.  But the FULL
--     fifteen-matching test must not be imported: Gtz.sectorCount_orthEdgeZeroOne_not_hasNoSaturatedMatching
--     counts 24 branch survivors it would exclude on matchings whose edges have a star through
--     {0,1}, so an unexamined reuse of the generic lever would report 816 instead of 840.
--   THE TWO RESIDUES ARE INCOMPARABLE, so 840 against 842 is a coincidence of size and NOT a
--     containment: Gtz.sectorCount_orthEdgeZeroOne_not_residual counts 72 two-graphs the
--     vanishing branch admits and the generic one forbids, and
--     Gtz.sectorCount_residual_not_orthEdgeZeroOne counts 74 the other way.
--   THE AGGREGATE.  Gtz.linkWordOf_mem_residualSectorsEdgeZeroOneFree places EVERY (6,3)
--     design inside one explicit 914-element object under FOURTEEN nonvanishing hypotheses
--     instead of fifteen, the pairing at {0,1} left completely free.  Dropping one hypothesis
--     costs 72 patterns and does not cost the lane.
-- THE EDGE IS NAMED and nothing here quantifies over WHICH pairing vanishes; the link word is
-- read at atom 0, so relabelling moves it and the fifteen sets are not translates inside one
-- encoding.  Two or more vanishing pairings are out of scope.  Like the generic branch, this
-- one DOES NOT EMPTY, so no sign-only argument cuts it either.

-- Gtz/Quantitative/OrthogonalEdgeSectors.lean, ADDENDUM -- DO NOT DO THE OTHER FOURTEEN.
-- The strength of the branch is in the edge being NAMED, and quantifying over which pairing
-- vanishes destroys almost all of it.  Measured outside Lean on the same encoding this module
-- mechanizes: all fifteen single-edge branches have cardinality exactly 840, as S(6)-equivariance
-- of the constraint set predicts, so one representative determines every count -- but the fifteen
-- SETS are pairwise distinct and their UNION is 992 of 1024, which also swallows
-- Gtz.residualSectors whole (992 again with the generic branch thrown in).  So the unconditional
-- reading, "exactly one pairing vanishes, at an unknown edge", would exclude 32 two-graphs where
-- the named-edge statement excludes 184, and the fourteen further clause sets it would cost are
-- not worth spending.  Their INTERSECTION is 192, and that is not a new object either: it is
-- exactly the two-graphs with no saturated star at any of the fifteen edges, the 192 already in
-- this campaign's ledger.  Proving edge-independence INSIDE Lean rather than measuring it needs
-- an ingredient the tree does not have -- an action of Equiv.Perm (Fin 6) on
-- Gtz.WeightedDesign 6 3 with transport of Gtz.tripleParity along it; Equiv.Perm appears in
-- Gtz/Design/LinePatternEnumeration.lean only as an abstract relabelling of PATTERNS.

import Gtz.Quantitative.ChartValueZeroLocus
-- Gtz/Quantitative/ChartValueZeroLocus.lean -- THE CHART-VALUE-ZERO LOCUS, and route C as ONE
-- named obligation.  Chart value zero is the ONLY level at which the chart-to-quadric bridge of
-- Gtz/Quantitative/ChartMultiplierSplit.lean is exact, so it is the only level at which the
-- design-side quadric machinery is even addressable from chart data.  This module mechanizes
-- what is true there.
--   THE HEADLINE, Gtz.not_saturatedAtom_of_chartValueZero: NO ATOM OF A VALUE-ZERO CHART
--     STATIONARITY DATUM IS SATURATED, at every size above one and every rank.  This completes a
--     trichotomy the tree had two thirds of.  The shipped Gtz.sq_value_add_weight_of_saturatedAtom
--     makes a saturated atom's eigenvalue value + t_c idempotent, hence 0 or 1.  At a NEGATIVE
--     value the root 0 survives, giving the shipped EQUATION
--     Gtz.weight_eq_neg_value_of_saturatedAtom_of_negativeValue, which
--     Gtz/Quantitative/ChartDisjointBlockExclusion.lean's header correctly calls rigidity and not
--     exclusion.  At value 1/2 the root 1 survives, which is that file's own two-atom witness.  At
--     value ZERO the root 0 asks for t_c = 0 against strict interiority and the root 1 asks for
--     t_c = 1 against any second positive weight, so BOTH die.  Both hypotheses are needed and the
--     tree witnesses each root elsewhere, so the exclusion is a property of the level and not of
--     the shape of the datum.  The census-facing form Gtz.not_hasSaturatedAtom_of_chartValueZero
--     removes from a covering class census exactly the classes with a saturated atom.
--     READ THE HYPOTHESIS.  This does NOT close the recorded chart-side saturated-atom wall, which
--     is a statement about a CRUX and a crux has value strictly NEGATIVE, never zero.  There the
--     four recorded attempts stand refuted exactly as before: the law is an equation, the weight is
--     -chartObjective, and Gtz.SixThreeCrux.weight_mem_window_of_saturatedAtom below only reads it
--     against the sharp window.  What is new is a DIFFERENT regime, the one the bridge is exact on.
--   THE TIE HALF, Gtz.not_posDef_subsetSum_sub_one_of_chartValueZeroAdmissible: admissibility at
--     level zero -- every rank-subset carrying a supported unit probe of nonpositive chart
--     quotient -- forbids a STRICT dominator, at every size and rank, with no stationarity bundle.
--     A strict dominator makes the projection block positive semidefinite (it dominates) with
--     nonzero determinant (Gtz.det_projectionBlock_sub_weightDiagonal rescales the design gap's
--     determinant by the positive weight product, and Gtz.det_gramGap_eq_det_transposeGap
--     identifies the two Gram gaps through Matrix.det_one_sub_mul_comm), hence positive definite,
--     hence strictly positive on the probe's nonzero restriction.
--   ROUTE C IS NOW ONE NAMED OBLIGATION.  Gtz.IsChartValueZeroLimit is the object a deformation
--     argument must produce -- a (6,3) design with a value-zero stationarity datum, admissible at
--     level zero, carrying a dominating triple, all-heavy and parallel-free -- and the two leaves
--     Gtz.HasChartValueZeroLimitAtEveryCrux and Gtz.HasNoChartValueZeroLimit compose into
--     IsEmpty Gtz.SixThreeCrux and hence Gtz.GtzWeighted 6 3.
--   AND THE SECOND LEAF IS THE SHIPPED HINGE.  Gtz.isTie_of_isChartValueZeroLimit shows the limit
--     object is an EXACT TIE -- its domination field is one half, the admissibility exclusion above
--     is the other -- and it has no parallel pair, so Gtz.hasNoChartValueZeroLimit_of_hingeHoldsAtSize
--     empties the class from Gtz.HingeHoldsAtSize 6 3.  Route C's second leaf is therefore not a
--     new question; it is the hinge, which is OPEN at six and which
--     Gtz.not_hingeHoldsAtSize_five_three proves FALSE at (5,3), so no size-generic argument
--     reaches it.
--   AND THE OBSTRUCTION IS LOCATED, Gtz.exists_isTie_allHeavy_not_hasParallelPair_fiveThree: one
--     size down the class "exact tie, all-heavy, no parallel pair" is INHABITED by the shipped
--     diamond, all three properties being theorems of the tree.  So any argument emptying
--     Gtz.IsChartValueZeroLimit from those three properties alone would prove something false at
--     (5,3), and whatever strength the leaf has beyond the plain hinge must come from the two
--     fields the diamond is not known to carry -- the value-zero stationarity datum and
--     admissibility at level zero.  That is where the next attempt should be aimed.
--   WHAT THE BRIDGE DOES AND DOES NOT BUY.  Gtz.exists_multiplier_of_chartValueZero packages the
--     three shipped bridge conclusions plus the gap-trace law, and
--     Gtz.one_le_leverageOf_of_chartValueZero derives NON-STRICT all-heaviness for free, so at value
--     zero Gtz.AllHeavy carries only the strict upgrade -- exactly the absence of unit-length atoms,
--     by Gtz.allHeavy_iff_forall_leverageOf_ne_one_of_chartValueZero.  But the quadric-side kills
--     Gtz.one_le_value_of_saturatedAtom, Gtz.rank_le_value_of_disjointPair_activeSubsetImage and
--     Gtz.three_le_card_activeSubsetImage_sixThree all consume the full
--     Gtz.IsQuadricStationaryData bundle, and the bridge manufactures only three of its
--     CONCLUSIONS -- never atomStationarity, activeSubset_card, tightDir_isEigenvector or
--     activeWeight_sum_one.  Gtz.exists_chartValueZero_bridge_and_dominates records the consequence
--     as a theorem: a genuine (6,3) design carries a value-zero datum, receives the whole package,
--     and DOMINATES.  Value zero plus the bridge contradicts nothing, and the value-zero class is
--     not a counterexample class -- it is the boundary.
--   PARALLEL-FREENESS IS INDISPENSABLE, Gtz.exists_chartValueZero_stationary_allHeavy_hasParallelPair:
--     delete it and the interface's other demands are met by the shipped split-tetrahedron datum,
--     whose atoms 2 ~ 3 and 4 ~ 5 repeat a tetrahedron direction.
--   THE NEGATIVE-VALUE READING, Gtz.SixThreeCrux.weight_mem_window_of_saturatedAtom and its (7,3)
--     twin: composing the shipped saturated-atom equation with the shipped sharp windows puts a
--     saturated crux atom's weight in (0, 4/27] at (6,3) and (0, 10/77] at (7,3).  The value-zero
--     exclusion is the limiting case, where the window closes on the endpoint interiority forbids.
--   NOT PROVED, AND IT IS THE HARD LEAF.  Nothing here produces a value-zero limit.  Every crux is
--     a global minimiser of the SAME Gtz.chartObjective over the SAME compact domain, so all cruxes
--     carry one value in [-4/27, 0) and no minimising sequence has values tending to zero: leaf one
--     is a deformation statement, not a subsequence extraction.  IsEmpty Gtz.SixThreeCrux is
--     untouched.

import Gtz.Reduction.StressConditionalWalk
-- Gtz/Reduction/StressConditionalWalk.lean -- THE STRESS-CONDITIONAL WALK, and the conic that
-- manufactures a stress.  Gtz.exists_rescaledReducedDesign spends its size hypothesis
-- rank*(rank+1)/2 < size in exactly ONE place -- manufacturing a Parseval-preserving direction out
-- of a finrank count -- so Gtz.exists_rescaledReducedDesign_of_stress takes that direction as a
-- HYPOTHESIS and runs at EVERY size, in particular at (6,3), where 3*4/2 = 6 leaves the count
-- nothing to say.
--   THE PAYOFF, Gtz.exists_dominating_sixThree_of_stress: a (6,3) design carrying ANY nonzero
--     stress is DOMINATED, with no open hypothesis.  The walk lands at size at most five and
--     Gtz.gtzWeighted_of_le_five closes it.  This is the transport of the reduction tool from the
--     cell it was built for onto the terminal cell of rank three.
--   THE GEOMETRY, Gtz.exists_stress_of_commonQuadric.  A stress is a dependency among the six
--     Veronese images inside the SIX-dimensional Sym_3(R); dually six vectors of a six-dimensional
--     space are dependent as soon as they all annihilate one functional, and the functionals are
--     the symmetric forms under the Frobenius pairing <g g^T, Q> = g^T Q g.  So a conic through all
--     six directions manufactures a stress, and Gtz.exists_dominating_of_commonQuadric turns it
--     into a dominating triple.  The proof never mentions hyperplanes: it appends Q to the six
--     images, applies the seven-in-six count Gtz.exists_dependency_of_symmetric_family, and pairs
--     the relation with Q, whose own coefficient dies against its nonzero Frobenius norm.
--   THE DEGENERATE CASE WITH NO CONIC VOCABULARY, Gtz.exists_dominating_of_twoPlanes: if every atom
--     is orthogonal to one of two fixed nonzero normals -- in particular if the six atoms split
--     into two COPLANAR TRIPLES -- the design is dominated.  The atoms may be pairwise
--     non-parallel, so Gtz.HasParallelPair does not see this; Gtz.not_hasParallelPair_of_no_stress
--     records the converse containment, that a parallel pair IS a stress.
--   NO COMPLEX ANALOGUE, and this is orientation prose rather than a theorem of the module.  Over C
--     the Veronese images are Hermitian and live in a NINE-dimensional real space, so six of them
--     carry no forced dependency -- the same dimension gap 6 = dim Sym_3(R) against
--     9 = dim Herm_3(C) that powers Gtz.hermitianMomentFloor_lt_realMomentFloor.

import Gtz.Quantitative.SixThreeStressExclusion
-- Gtz/Quantitative/SixThreeStressExclusion.lean -- A (6,3) CRUX CARRIES NO STRESS: the new crux
-- field, in three vocabularies.  A crux is not dominated, so
-- Gtz.exists_dominating_sixThree_of_stress gives Gtz.SixThreeCrux.stress_eq_zero at once, and its
-- six Veronese images are linearly independent in Sym_3(R) -- hence, there being exactly six of
-- them, a BASIS of it (Gtz.SixThreeCrux.linearIndependent_veronese).
--   GEOMETRIC, Gtz.SixThreeCrux.no_commonQuadric: THE SIX DIRECTIONS OF A (6,3) CRUX LIE ON NO
--     CONIC OF RP^2.  Strictly stronger than the shipped field hasNoParallelPair, which it reproves
--     as Gtz.SixThreeCrux.not_hasParallelPair_via_stress, and strictly stronger again by
--     Gtz.SixThreeCrux.not_twoPlanes, whose line-pair configurations carry no parallel pair at all.
--   ALGEBRAIC, Gtz.SixThreeCrux.det_hadamardSquareGram_ne_zero and .rank_hadamardSquareGram_eq_six:
--     the shipped cap Gtz.rank_hadamardSquareGram_le_six is ATTAINED at a crux.  A nonvanishing
--     determinant is a legitimate saturation polynomial for an elimination run.
--   PARAMETRIC, Gtz.SixThreeCrux.weight_unique: Parseval has a UNIQUE solution at a crux, so the
--     weights are DETERMINED by the atoms and six unknowns leave any search over the crux locus.
--   THE BRIDGE BETWEEN THE VOCABULARIES is the Frobenius identity
--     Gtz.trace_transpose_mul_self_momentCombination, which reads the Hadamard-square Gram's
--     quadratic form as a squared Frobenius norm and upgrades the shipped one-way
--     Gtz.hadamardSquareGram_mulVec_eq_zero to the equivalence
--     Gtz.hadamardSquareGram_mulVec_eq_zero_iff: the kernel of the Hadamard square IS the syzygy
--     space, not merely a superset.
--   WHERE REALNESS IS SPENT, and this is orientation prose rather than a theorem.  The exclusion is
--     inherited from the walk, whose landing theorem Gtz.gtzWeighted_of_le_five is FALSE over C --
--     Gtz.complexGtzWeighted_iff_size_le_rank_add_one pins the complex rank-three threshold at size
--     at most four.  The complex refuting witness DOES carry a stress (its antipodal spike pair has
--     equal Hermitian images), so the walk RUNS over C and concludes nothing.

import Gtz.Quantitative.ChartSecondOrder
-- Gtz/Quantitative/ChartSecondOrder.lean -- SECOND-ORDER DATA AT A CHART MINIMISER, the first in
-- the tree.  Everything previously extracted from Gtz.SixThreeCrux.isChartMinimiser was FIRST
-- order; a crux is a GLOBAL minimiser, so every feasible curve carries a second-order inequality
-- too, and this module extracts the weight-slice half of that family.
--   WHY THE WEIGHT SLICE.  Gtz.chartDomain is a PRODUCT, so at a fixed chart the weights range over
--     the whole simplex and Gtz.chartPointGap is AFFINE there; the perturbed block is M - step * D
--     with D the direction's restricted diagonal.  The Grassmannian directions are NOT touched --
--     the projection variety contains no line, so they carry curvature this module never sees.
--   THE MECHANISM IS MARGIN-FREE, Gtz.not_posSemidef_sub_smul_of_mulVec_ne_zero: if the first-order
--     effect vanishes at a tight vector but the perturbation MOVES that vector, then
--     M - step * D fails to be positive semidefinite for EVERY nonzero step, both signs, every
--     size.  Exact algebraic non-definiteness, not a Taylor estimate, so no inequality carrying
--     slack appears anywhere in the chain.
--   THE OTHER BLOCKS ARE HELD BY RAYLEIGH ALONE, Gtz.lambdaMinMat_sub_smul_lt_of_lt: an INACTIVE
--     block sits strictly below the value already and stays there as long as the step does not eat
--     its own gap.  That is an explicit finite family of strict inequalities, satisfied for every
--     small enough step but SUPPLIED as the hypothesis hstepSmall rather than derived -- turning it
--     into an existential over the step is the one analytic step this module does not take.  So
--     Gtz.chartObjective_lt_of_perturbedWeight uses no continuity anywhere, and the ACTIVE half
--     carries no margin at all.  Gtz.lambdaMinMat_sub_smul_le_of_dotProduct_zero records the flat
--     special case, where the condition collapses to inactivity itself.
--   THE DERIVED FACT AT A CRUX, Gtz.SixThreeCrux.exists_tight_annihilated_of_flatDirection: no
--     feasible weight direction can be flat at every ARGMAX block AND move every active tight
--     vector -- some argmax block has its tight vector ANNIHILATED, vanishing at first order not
--     being enough.  This is the weight-slice second-order condition, mechanized.
--   THE TIE-RIGIDITY CERTIFICATE route C consumes, Gtz.eq_zero_of_flatDirection_of_span_top: when
--     the first-order functionals SPAN there is no flat direction at all, the condition above is
--     vacuous and the point is weight-slice rigid.  The check is a rank computation on the
--     eigen-square rows.  Its contrapositive Gtz.span_ne_top_of_card_add_one_lt, and the count
--     Gtz.exists_flatDirection_of_card_add_one_lt behind it, supply a flat direction from the
--     member count alone -- the all-ones vector consuming the extra dimension.
--   NOT PROVED, and recorded rather than hidden: an unconditional floor on the argmax family beyond
--     the shipped Gtz.SixThreeCrux.three_le_card_chartArgmaxFamily.  Turning the derived fact into
--     5 <= |A| needs, on top of what is here, that a real vector space is not a finite union of
--     proper subspaces, plus the support analysis of the tight vectors.
--   THE MECHANISM IS FIELD-BLIND, again orientation prose: every step runs verbatim over C with
--     u u^* in place of u u^T, so nothing here can close the cell alone.

import Gtz.Quantitative.DesignQuadraticFloors
-- Gtz/Quantitative/DesignQuadraticFloors.lean -- THE MOMENT DICTIONARY, and two quadratic-form
-- floors.  Gtz.dominates_iff_forall_moment_ge turns Gtz.Dominates into "the moment image MISSES the
-- open half-space sum_{c in C} y_c < |x|^2", and Gtz.not_dominates_iff_exists_moment_lt exhibits
-- the failure witness as a single probe direction.  Pinning the reading down as a theorem also
-- settles what it can see: each condition is the minimum of a LINEAR functional over the moment
-- body, hence a condition on its CONVEX HULL alone -- never on the image's topology, its
-- self-intersections, or the dimension of the domain it came from.
--   THE UNIFORM LOEWNER FLOOR, Gtz.posSemidef_bound_smul_subsetSum_sub_one: if every weight is at
--     most bound, the full unweighted atom sum dominates (1/bound) . 1.  Sharpens the shipped
--     Gtz.posDef_fullExcess from "positive definite" to an explicit constant, and its equality case
--     is the shipped Gtz.subsetSum_univ_eq_size_smul_one_of_weight_eq_sizeInv.
--   THE PAIRING-MASS FLOOR, Gtz.leverage_lt_sum_sq_atomPairing_compl: wherever the co-singleton at
--     an atom STRICTLY dominates, that atom's leverage is outweighed by the squared pairings from
--     it to all the others.  Feed the atom itself into its co-singleton's positive-definite gap.
--     Strictly stronger than what Parseval alone gives -- the shipped bilinear identity
--     Gtz.sum_weight_mul_atomPairing_mul_atomPairing yields the same bound discounted by one minus
--     the atom's share -- and the hypothesis cannot be dropped: an orthogonal design has vanishing
--     off-diagonal pairings and positive leverages, and there the co-singleton is singular.  A
--     (6,3) crux carries Gtz.HasStrictlyDominatingCoSingletons, so the floor holds at all six of
--     its atoms.  Both floors are degree two in the Gram entries, hence usable by an algebraic
--     search.

import Gtz.Quantitative.SixThreeFrontierSharp
-- Gtz/Quantitative/SixThreeFrontierSharp.lean -- THE SHARPENED (6,3) FRONTIER, and the campaign's
-- one-antecedent terminus.  Gtz.gtzOriginal_rank_three_of_forall_not_isSixThreeRefutationCandidateSharp
-- takes a SINGLE open hypothesis -- that no (6,3) weighted design satisfies an explicit design-level
-- predicate -- and returns GtzOriginal atomCount 3 for every positive atomCount.  The shipped
-- Gtz.gtzOriginal_rank_three_of_forall_not_isSixThreeRefutationCandidate needed that search AND
-- IsEmpty Gtz.SevenThreeCrux; the stress walk deleted the second, and Gtz.rank_three_iff_six_three
-- states the collapse as an iff.  Read plainly the terminus quantifies over ALL rank-three
-- configurations of ANY size; what is NOT proved, here or anywhere in this tree, is that the box is
-- empty.  GtzWeighted 6 3 and IsEmpty Gtz.SixThreeCrux remain OPEN, and every conjunct below is a
-- necessary condition on a hypothetical counterexample, never an exclusion of one.
--   Gtz.SixThreeCrux.frontierSharp -- the layer Gtz.SixThreeCrux.frontier did not have, EXTENDING it
--     rather than replacing it, so the full frontier is the two theorems conjoined.  The stress layer
--     (a crux carries no stress, so its six Veronese images are a BASIS of Sym_3(R)) with its
--     algebraic face det(hadamardSquareGram) != 0 -- a single polynomial NONVANISHING, hence a
--     saturation variable an algebraic search can use -- and its geometric face, no conic of RP^2
--     through the six directions.  The quadratic floor at every atom.  All-heaviness as a strictly
--     positive chart gap diagonal, and the first characteristic coefficient strictly positive at all
--     twenty triples, which cuts admissibility to two branches per triple rather than three.
--   Gtz.IsSixThreeRefutationCandidateSharp -- the shipped box plus the new DESIGN-LEVEL conjuncts,
--     no chart in any of them.  THE TWO BOXES ARE THE SAME BOX, and
--     Gtz.isSixThreeRefutationCandidateSharp_iff proves it, so that nobody reads the sharpened
--     frontier as a reduction of the search space: every new conjunct is a CONSEQUENCE of the
--     shipped box, a stress or a common conic each producing a dominating triple that the box's own
--     no-domination clause forbids, and the quadratic floor following from all-heaviness with the
--     strictly dominating co-singletons.  What it buys is a reduction of the WORK at each point of
--     an unchanged box -- four extra facts made explicit, one a polynomial nonvanishing -- and
--     Gtz.gtzWeighted_six_three_of_forall_not_isSixThreeRefutationCandidateSharp shows emptying it
--     still suffices.
--   THE ROUTE-BY-ROUTE LEDGER lives in the module docstring: A landed as a reduction; B walled
--     structurally, the chart-KKT variety being positive-dimensional so real solving never starts;
--     C landed in part with leaf two identified as the shipped Gtz.HingeHoldsAtSize 6 3 and leaf one
--     open and NOT a compactness extraction; D refuted as a cell, its tool surviving as the stress
--     layer; E killed, every domination condition being the minimum of a LINEAR functional and hence
--     blind to everything but a contractible convex hull; F landed in part, open, and field-blind.
--   THE SINGLE NEXT QUESTION IS UNCHANGED: a positive lower bound on |chartObjective| at a crux.
--     What this run adds is where NOT to look -- the stress layer is SLACK at the wall, the
--     closest-to-crux all-heavy configuration being stress-free with a healthy margin while the
--     exact ties are the stress-carrying objects.  Measured outside Lean, and recorded as such.

import Gtz.Quantitative.ChartDiamondValueZero
-- Gtz/Quantitative/ChartDiamondValueZero.lean -- THE DIAMOND CHART DATUM AT VALUE ZERO, five atoms.
-- Gtz.IsChartStationaryData is a HYPOTHESIS bundle of thirteen fields, and which SIZES inhabit it is
-- decided by none of them.  Before this file the bundle was known inhabited at four atoms
-- (Gtz.chartTetraProjection, Gtz.chartCorankOneProjection) and at six (Gtz.chartSplitSixProjection,
-- Gtz.chartTwoBlockTripleProjection); at FIVE it was measured outside Lean and never mechanized.
--   Gtz.diamondChart_isChartStationaryData -- all thirteen fields at five atoms, rank three, value
--     exactly zero, eight active triples, chart exact in Q(sqrt 6), every atom strictly heavy
--     (leverages 2 and 13/4).  Gtz.exists_isChartStationaryData_five_value_eq_zero is the size-five
--     inhabitation as an existence statement, the sibling of the shipped
--     Gtz.exists_isChartStationaryData_weight_ne at four atoms.
--   WHY IT MATTERS.  A value-zero obligation is size-non-generic exactly when a five-atom object can
--     already satisfy it, and this is that object.  Any strengthening of the value-zero leaves that
--     hopes to be size-generic has to survive it.
--   THE MULTIPLIER IS NOT TRIVIAL.  Its five eigenvalues are 1/20, 1/20, 1/10 on the chart's range
--     and 8/15, 4/15 on its kernel, so Gtz.diamondChartProjection_mul_multiplier_comm is a genuine
--     commutation rather than an artefact of a scalar assembly -- unlike the (6,3) octahedron, whose
--     assembly is I/6.  Nor is the multiplier family determined by the point: a whole segment of
--     multipliers satisfies all thirteen fields, and Gtz.diamondChartMultiplierWeight is the unique
--     member whose ratio multiplier/normSquare is the constant 1/120.
--   THE ARITHMETIC IS SPECTRAL, NOT TABULAR, and that is reusable.  The chart is a sum of rank-one
--     atoms of PAIRWISE-ORTHOGONAL explicit directions, never an entry table, so symmetry,
--     idempotence, the trace and the commutation carry no matrix index at all --
--     Gtz.mul_atomMatrix_of_mulVec_smul and Gtz.atomMatrix_mul_of_mulVec_smul turn "this vector is an
--     eigenvector" into "this matrix absorbs that atom" on either side.  The entry-table definition
--     was tried first and abandoned: inside this import environment its ext/fin_cases idempotence
--     proof does not finish at four million heartbeats, where the same proof over plain Mathlib costs
--     sixteen seconds.
--   ADMISSIBILITY TOO.  Gtz.diamondChart_isChartArgmaxValue proves the second chart-side field: no
--     triple beats the value.  Eight of the ten triples attain zero exactly, carrying their own tight
--     direction, and the two triangles sit at -1/5.  So the diamond is the COMPLETE chart-side
--     value-zero object at five atoms, and both size-five facts a size-generic value-zero obligation
--     would have to survive are theorems rather than measurements.
--   ONE SIZE- AND RANK-GENERIC BRICK RIDES ALONG.  Gtz.dotProduct_chartStationaryGap_mulVec_tightDir:
--     a tight direction's Rayleigh quotient against the gap IS the value.  The bundle gives the
--     eigen-equation coordinatewise ON the subset and vanishing OFF it; together they pin the
--     quotient, and nothing in Gtz.ChartStationary said so.  It is the pointwise content behind
--     trace (Xi * W) = value, and this campaign adds by extension only, so it is stated here.
--   CONIC VACUITY AT FIVE ATOMS.  Gtz.exists_commonQuadric_of_five_atoms: dim Sym_3(R) = 6 > 5, so
--     EVERY five-atom family in R^3 lies on a conic.  Strengthening a value-zero or tie-freeness
--     obligation by "the atoms admit no common quadric" therefore makes it unfalsifiable at (5,3) --
--     the diamond's refutation of the plain hinge would evaporate, and so would every scrap of
--     evidence FOR the strengthened form.  A conic-strengthened hinge is a SIZE-SIX question.
--     Contrast Gtz.SixThreeCrux.no_commonQuadric, where the same count is 6 = 6 and the conclusion
--     reverses.
--   WHAT IS NOT HERE.  The bridge to Gtz.projectionOfDesign Gtz.diamondDesign, which needs
--     whitener * whitenerᵀ = (fullLaplacian)⁻¹; without it the three DESIGN-side fields of
--     Gtz.IsChartValueZeroLimit -- a dominating triple, AllHeavy, no parallel pair -- are not reached.

-- SECOND ORDER: THE STEP, THE CURVATURE, AND THE COMPRESSION FORM.  Gtz.ChartSecondOrder names
-- three things it does not carry; this module carries all three.
--   THE STEP, DERIVED.  Gtz.exists_pos_step_feasible_and_gapPreserving manufactures, at any chart
--     point with strictly positive weights, a strictly positive step that keeps the weights
--     nonnegative AND leaves every inactive block's own gap unspent.  Those are exactly the slots
--     that Gtz.chartObjective_lt_of_perturbedWeight and
--     Gtz.SixThreeCrux.exists_tight_annihilated_of_flatDirection SUPPLY rather than derive -- the
--     shipped docstring says so in as many words.  The construction is a finite minimum and nothing
--     else: the shipped Gtz.exists_pos_le_forall_mem for the two floors, the shipped
--     Gtz.chartWeightCap for one cap covering every block and every unit vector at once.  No
--     continuity, no compactness, no limit.
--   THE CONSUMER FORM.  Gtz.SixThreeCrux.exists_tight_annihilated_of_flatWeightDirection: a flat
--     weight direction at a crux annihilates the tight vector of SOME argmax block, with no side
--     condition beyond flatness.  Gtz.eigenSquareRow_dotProduct joins it to the shipped
--     flat-direction producer Gtz.exists_flatDirection_of_card_add_one_lt, whose functionals are
--     plain vectors.  Distinct from Gtz.exists_chartTangentCurve_descent, which is FIRST order and
--     needs every active slope strictly negative; this is the complementary flat case.  Read
--     through full support, Gtz.SixThreeCrux.exists_argmax_direction_eq_zero_of_flatWeightDirection
--     says a flat direction VANISHES on some argmax block -- the shape an index argument consumes,
--     but NOT the index theorem, which additionally needs that a real vector space is not a finite
--     union of proper subspaces.  The shipped floor stays Gtz.SixThreeCrux.three_le_card_chartArgmaxFamily.
--   THE GRASSMANNIAN HALF.  Gtz.trace_mul_grassmannAcceleration computes the curvature
--     Gtz.ChartSecondOrder declares out of scope: trace (Xi A) = -2 trace (Xi (2P - 1) B B) for any
--     curve of projections, so it depends on the VELOCITY alone and the free part of the
--     acceleration cancels (Gtz.trace_assembly_mul_acceleration_eq_of_sameVelocity).
--     Gtz.trace_assembly_mul_chartStationaryGap is a COROLLARY of the shipped
--     Gtz.trace_projection_mul_multiplier_of_isChartStationaryData, not a second proof of it.
--     HONEST SIGN: at a crux the value is negative, so the averaged curvature trace is POSITIVE --
--     the Grassmannian directions are stabilising and cannot by themselves contradict minimality.
--     NON-VACUITY, discharged before anything is built on the identity:
--     Gtz.blockDiagonal_velocitySquare_of_grassmannTangent plus
--     Gtz.exists_acceleration_of_blockDiagonal_velocitySquare solve the curve constraint at EVERY
--     Grassmannian tangent velocity, and Gtz.exists_grassmannCurvature_datum_nontrivial exhibits an
--     explicit instance with nonzero velocity and nonzero conclusion.
--   THE COMPRESSION FORM.  Gtz.tightCompression is the right first-order object at a MULTIPLE least
--     eigenvalue, where the scalar test u . D u is wrong (the Gtz.icosaDesign trap).
--     Gtz.mulVec_eq_zero_of_posSemidef_of_tightCompression_eq_zero generalises
--     Gtz.mulVec_eq_zero_of_posSemidef_of_dotProduct_zero to a frame and asks nothing of it --
--     not orthonormality, not injectivity.  Gtz.tightCompression_replicateCol_eq_zero_iff is the
--     simple-case equivalence.
--   FIELD-BLIND, as the whole second-order layer is: every step runs verbatim over C.
import Gtz.Quantitative.ChartSecondOrderStep

-- THE INDEX FLOOR ON THE ARGMAX FAMILY.  Gtz.Quantitative.ChartSecondOrder states, in its own
-- words, that turning its second-order condition into 5 <= |A| "needs, on top of what is here,
-- that a real vector space is not a finite union of proper subspaces, plus the support analysis
-- of the tight vectors", and Gtz.Quantitative.ChartSecondOrderStep repeats the reservation twice.
-- This module supplies both ingredients and lands the floor.
--   THE UNION-OF-SUBSPACES LEMMA WAS NOT MISSING, ONLY UNLOCATED.  It is Mathlib's
--     Subspace.exists_eq_top_of_iUnion_eq_univ (Mathlib/GroupTheory/CosetCover.lean), stated over
--     any INFINITE division ring.  Gtz.exists_le_of_forall_exists_mem packages it in the form a
--     covering argument consumes -- a submodule each of whose members lies in one of finitely many
--     submodules lies wholly inside one of them -- by transporting the cover into the submodule.
--   THE COUNT.  Gtz.exists_flatPair_of_card_add_one_lt produces two flat directions separated by a
--     pivot coordinate, so their independence is exhibited rather than computed;
--     Gtz.SixThreeCrux.exists_argmax_le_vanishingSubmodule upgrades the shipped escape from "each
--     flat direction vanishes SOMEWHERE" to "they all vanish on ONE common argmax block"; and
--     Gtz.eq_zero_of_vanishing_of_sumZero_of_rowFlat kills the pair on the three atoms left over,
--     using a THIRD argmax block whose eigen-square row is non-constant there.  The third block
--     exists because Gtz.SixThreeCrux.three_le_card_chartArgmaxFamily already puts three in the
--     family and {C, C complement} has only two members, so the proof CONSUMES the shipped floor.
--   WHAT THE MULTIPLIER LAYER BUYS, PRICED EXACTLY.  A constant assembly diagonal exhibits the
--     all-ones vector as a multiplier combination of the eigen-square rows, so a flat direction is
--     automatically feasible for the simplex (Gtz.sum_eq_zero_of_flat_of_assemblyDiagonal).  That
--     frees one functional and is the whole difference between the two landed floors:
--     Gtz.SixThreeCrux.four_le_card_chartArgmaxFamily_of_fullSupport without it, and
--     Gtz.SixThreeCrux.five_le_card_chartArgmaxFamily_of_assemblyDiagonal with it.
--   THE HYPOTHESES, AND WHY THEY ARE HYPOTHESES.  Both floors carry what the shipped escape
--     carries: a unit tight eigenvector at EVERY one of the twenty triples, and FULL SUPPORT.
--     Full support is what turns annihilation into vanishing; the honest ladder is |A| >= 2 + s
--     with s the smallest tight support, and only s = 3 is proved here.  The SUPPORT-TWO rung
--     needs a different proof -- three independent flat directions and a rank-two kill -- and is
--     not built.  The assembly identity is a hypothesis because the shipped
--     Gtz.SixThreeCrux.exists_multiplier_isChartStationaryData supplies a constant diagonal for ITS
--     OWN tight directions at the argmax blocks only, while the escape needs one at every triple;
--     Gtz.assemblyDiagonal_of_isChartStationaryData_of_rowEq and
--     Gtz.eigenSquareRow_eq_mul_self_of_support say exactly which compatibility closes that gap,
--     and it can fail at a MULTIPLE least eigenvalue.
--   NON-VACUITY, discharged before the floors are built:
--     Gtz.exists_twoAtomKill_datum_nontrivial satisfies every side condition of the kill together
--     with a NONZERO direction, and Gtz.exists_assemblyDiagonal_datum_nontrivial realises the
--     constant assembly diagonal at a two-block (6,3)-shaped family.
--   THE MEASURED FLOOR IS NOT ASSUMED.  Numerical campaigns report no admissible chart-stationary
--     point below eight argmax blocks; that is a measurement with a known component bias and is
--     proved nowhere.  It appears only as the explicit, undischarged hypothesis of
--     Gtz.SixThreeCrux.six_le_card_chartArgmaxFamily_of_assemblyDiagonal_of_ne_five.
--   FIELD-BLIND, as the whole second-order layer is: every step runs verbatim over C.
import Gtz.Quantitative.ChartArgmaxIndexFloor

-- Gtz/Reduction/ConverseBridge.lean -- THE MISSING ARROW: classical GTZ implies the weighted form,
-- so the campaign's frame is an EQUIVALENCE rather than a one-way reduction.
--   WHAT WAS MISSING.  Gtz.original_of_weighted and Gtz.original_of_weighted_single run one way,
--     weighted ==> original, via Gtz.rowDesign at the uniform weight 1/n.  Nothing ran the other
--     way: no theorem in the tree took Gtz.GtzOriginal as a HYPOTHESIS.  So a weighted (6,3)
--     counterexample did not, in the kernel, refute the 1997 conjecture.  It does now.
--   THE HEADLINE.  Gtz.gtzWeightedAll_iff_forall_gtzOriginal : GtzWeightedAll k is EQUIVALENT to
--     "for every positive n, GtzOriginal n k".  In counterexample form,
--     Gtz.exists_not_gtzOriginal_of_forall_not_dominates turns any failing (m,k) design into an
--     explicit size N at which the literal 1997 statement fails.
--   THE FOUR STEPS.  (1) ROUNDING, the only analytic step: non-domination is a STRICT inequality
--     at a witness probe, there are finitely many subsets, and ONE archimedean choice of scale
--     preserves all of them at once under rounding the weights to floor(scale*t_c).  No continuity,
--     no compactness, no Lipschitz constant -- Gtz.continuous_designMargin and the MarginContinuity
--     machinery are NOT used, and whether a topological route would also close is untested.
--     (2) WHITENING: rounded weights break Parseval, and one invertible congruence repairs it;
--     because Gtz.Dominates is a congruence statement the congruence cancels on both sides, so
--     domination of the repaired design is exactly the RAW Loewner comparison S_C >= F and no
--     matrix square root is built.  (3) REPLICATION to the flat weight, where a k-subset either
--     repeats an atom -- killed by the shipped Gtz.not_dominates_of_repeated_atom_general -- or is
--     a faithful copy of a k-subset of the original.  (4) READING OFF THE MATRIX on the uniform
--     slice, where Gtz.scaledAtomRows inverts Gtz.rowDesign.
--   DOWNSTREAM, three rank-three termini stop being sufficient conditions and become
--     CHARACTERISATIONS of the 1997 conjecture: Gtz.isEmpty_sixThreeCrux_iff_gtzOriginal_rank_three,
--     Gtz.nonempty_sixThreeCrux_iff_not_gtzOriginal_rank_three, and
--     Gtz.forall_not_isSixThreeRefutationCandidateSharp_iff_gtzOriginal_rank_three.
--   AND AT EVERY RANK.  Gtz.gtzWeighted_veroneseTop_iff_forall_gtzOriginal composes the arrow with
--     the crystallization Gtz.gtzWeightedAll_of_veroneseTop: the single cell k(k+1)/2 decides the
--     1997 conjecture at rank k both ways.  Its rank-three instance IS the six-three statement
--     (3*(3+1)/2 = 6 on Nat), so those two are not independent facts; rank four is new.
--   REUSE RATHER THAN RE-PROOF.  The whitened design is the shipped Gtz.whitenedFamilyDesign with
--     Gtz.whitenedDesign_subsetSum_eq and Gtz.sum_atomMatrix_conj; the atom count is the shipped
--     Gtz.size_pos_of_design.  Only the domination EQUIVALENCE is new, and its hypothesis is bare
--     positive definiteness where Gtz.exists_whitenedDesign_of_framePinched demands the pinch.
--   HONEST SCOPE.  The construction is SIZE-CHANGING: a counterexample at (m,k) produces one at
--     (N,k) with only N >= m guaranteed, and N is not effective -- it comes from exists_nat_gt off
--     the per-gate ratios slack/gapValue.  NOTHING here proves or disproves a fixed-size arrow
--     GtzOriginal n k ==> GtzWeighted n k.  That is all the equivalence needs, since both sides
--     quantify over all sizes.
--   NON-VACUITY (P4) is checked at build time by five unnamed examples, two of which reprove
--     shipped weighted theorems by the NEW route off the ORIGINAL rank-one and rank-two statements.
import Gtz.Reduction.ConverseBridge

-- Gtz/Quantitative/EdgeOrbitSectors.lean -- THE VANISHING PAIRING AT AN UNKNOWN EDGE: the
-- named-edge sign branch becomes edge-independent by relabelling, not by fifteen case sets.
--   WHAT THE NAMED-EDGE BRANCH ASKED FOR.  Gtz/Quantitative/OrthogonalEdgeSectors.lean proves
--     the vanishing branch only at the NAMED edge {0,1}, and its header says the general case
--     "needs an ingredient the tree does not have: an action of Equiv.Perm (Fin 6) on
--     Gtz.WeightedDesign 6 3 together with the transport of Gtz.tripleParity along it", while
--     warning that a successor "should not spend the fourteen further clause sets it would take".
--     That sentence is half STALE and half superseded, and the halves are worth separating.
--     The ACTION half was already FALSE WHEN WRITTEN: Gtz.relabelDesign is in the TRACKED HEAD
--     version of Gtz/Ties/SelectionObstruction.lean, while OrthogonalEdgeSectors.lean is one of
--     the modules written on top of that HEAD, so its companion claim that Equiv.Perm "appears
--     in Gtz/Design/LinePatternEnumeration.lean only as an abstract relabelling of PATTERNS,
--     never as an action on designs" was already wrong -- the action was one directory away.
--     The TRANSPORT half was accurate: no sign-layer transport existed anywhere, and that is
--     what is supplied here.  Either way no clause set is spent.
--   THE ACTION WAS ALREADY SHIPPED.  Gtz.relabelDesign (Gtz/Ties/SelectionObstruction.lean) has
--     carried Gtz.subsetSum_relabelDesign and Gtz.dominates_relabelDesign_iff since before this
--     campaign, and Gtz/Design/PrimitiveTightClassification.lean already transports
--     Gtz.atomBracket, Gtz.IsTie and Gtz.HasLinePattern along it.  Only the SIGN layer was
--     missing, and Gtz.atomPairing_relabelDesign, Gtz.edgeSign_relabelDesign and
--     Gtz.tripleParity_relabelDesign are each `rfl` -- those three functions are built from one
--     another by formulas that never mention an index.  Gtz.allHeavy_relabelDesign_iff completes
--     the layer on the design side: a consumer of the orbit form receives a RELABELLED design,
--     and that is what says the crux field Gtz.SixThreeCrux.isAllHeavy survives the move.
--   THE HEADLINE, in orbit form.  Gtz.exists_relabel_linkWord_mem_residualSectorsOrthEdgeZeroOne:
--     a design whose pairings are nonzero away from ONE edge, wherever that edge is, relabels
--     into the SAME 840-element object the named-edge branch produces.  The witness is explicit
--     (Gtz.pairPerm, two transpositions) and the statement returns it together with the two
--     equations that identify it.  Gtz.exists_pairPerm is the two-point transitivity behind it.
--   WHY RELABELLING BEATS FORGETTING.  In the relabelled frame 184 two-graphs stay forbidden; in
--     the design's own frame only 32 do.  Relabelling does not forget WHERE the pairing vanishes,
--     which the named-edge header identifies as where all the information sits -- it moves the
--     label instead.
--   THE EDGE-FORGETTING FORM, for a consumer who cannot relabel.  Gtz.relabelLinkWord moves a
--     two-graph rather than a design and Gtz.linkWordOf_relabelDesign says the two agree, so the
--     fifteen branches and the generic branch have a computable union:
--     Gtz.card_unionEdgeBranchSectors = 992 by decide +kernel, and
--     Gtz.linkWordOf_mem_unionEdgeBranchSectors places every design with at most one vanishing
--     pairing inside it WITH NO RELABELLING IN THE CONCLUSION.  This mechanizes two measurements
--     of the named-edge header at once -- the fifteen-fold union is 992, and it is still 992 with
--     the generic branch thrown in, which is how the definition here is written.
--   SELF-TEST OF THE ENCODING.  Gtz.relabelLinkWord_pairPerm_zero_one: at the canonical edge the
--     relabelling is the identity and so is the induced action, over all 1024 two-graphs; hence
--     Gtz.edgeBranchSectors_zero_one identifies the canonical branch with the shipped set.
--   WHAT IS NOT HERE.  The UNIFORM per-edge cardinality over all thirty ordered edges is NOT
--     landed: it was built and measured at over two minutes of kernel time, and was dropped
--     rather than charged to every future build.  Gtz.card_edgeBranchSectors_zero_two and
--     Gtz.card_edgeBranchSectors_two_three confirm the measured 840 at the two shapes a
--     relabelling can take -- an edge sharing an atom with {0,1} and an edge disjoint from it.
--   THE RESIDUE DOES NOT SHRINK.  992 is larger than the 842 of the nonvanishing branch, not
--     smaller, and nothing here approaches IsEmpty Gtz.SixThreeCrux.  What the orbit form removes
--     is the fifteen-fold case split, not the residue.
--   NON-VACUITY (P4).  A hypothesis quantifying over an UNKNOWN edge could in principle be
--     satisfiable at no design at all, so it is discharged rather than assumed:
--     Gtz.hasAtMostOneVanishingPairing_icosaDesign, off the shipped
--     Gtz.icosaDesign_atomPairing_sq_of_ne, and the concrete consequence
--     Gtz.linkWordOf_icosaDesign_mem_unionEdgeBranchSectors.
import Gtz.Quantitative.EdgeOrbitSectors

-- GAP 7, THE HINGE AT SIX POINTS, ATTACKED ON BOTH OF ITS TWO INPUTS.
--   Gtz.hingeHoldsAtSize_of_linearSpaceEnumeration_sixThree reduces
--   Gtz.HingeHoldsAtSize 6 3 to exactly two things: the combinatorial completeness of
--   Gtz.linePatternListSix, and one tie-freeness obligation per non-near-pencil entry of
--   Gtz.lineFamiliesSix.  Two modules, one per input.  NEITHER INPUT IS DISCHARGED.
--
--   Gtz.Design.LinePatternSixCases -- THE ENUMERATION (gap 7a).  Purely combinatorial: no
--     design, no Parseval, no bracket, no real number, because
--     Gtz.patternListIsCompleteUpToRelabel_of_linearSpaceListIsComplete already removed the
--     analysis upstream.  FOUR of the nine isomorphism classes are discharged, ordered by
--     longest line -- #0 no dependent triple, #1 one three-point line, #6 one four-point
--     line, #8 the near pencil.  The residual splits along the largest line into
--     Gtz.LinearSpaceFourPointLineCasesSix (ONE class, #7: a four-point line with a
--     dependent triple outside it) and Gtz.LinearSpaceThreePointLineCasesSix (FOUR classes,
--     #2 through #5: no four-point line, at least two three-point lines).  Every route to
--     the enumeration still takes those as explicit undischarged hypotheses; the
--     contribution is that they cover five classes and not nine.  The coarser
--     Gtz.LinearSpaceMultiLineCasesSix (six classes) and Gtz.LinearSpaceMiddleCasesSix
--     (seven) are kept as the shallower cuts and everything stated against them is derived.
--     The reusable half is the transport kit: Gtz.lineFamilyPattern_map_iff,
--     Gtz.agreesOnDistinctTriples_comp_relabel_of_forall,
--     Gtz.isSpanningLinearSpacePattern_comp_relabel, the axiom-free
--     Gtz.agreesOnDistinctTriples_lineFamilyPattern_of_sound_complete, and the case closer
--     Gtz.exists_relabel_agreesOnDistinctTriples_of_labelledFamily, which lets a structural
--     case name six labels and never write an Equiv.Perm.  #1 and #6 are the two worked
--     templates; a further case differs only in which lines it names.
--
--   Gtz.Quantitative.HingeStressNarrowing -- THE LEDGER (gap 7b).  ZERO of the eight entries
--     is discharged.  There were eight open obligations, sixteen after
--     Gtz.stratumIsTieFreeAmongHeavy_of_allHeavy_and_unitLeverage splits each at the
--     unit-leverage face, and there still are.  What changes is what each may assume.
--     Gtz.exists_posDef_sixThree_of_stress_sum_ne_zero upgrades the shipped
--     Gtz.exists_dominating_sixThree_of_stress from PosSemidef to PosDef when the stress has
--     nonzero coordinate sum -- the shipped form cannot exclude a tie, because a tie already
--     has a weakly dominating triple, which is why the hinge lane never consumed it.  So
--     every stress of a (6,3) tie is balanced, and each of the four ledger shapes gains that
--     hypothesis for free: Gtz.stratumIsTieFreeAmongHeavy_of_balancedStress_sixThree and its
--     three siblings.  Orthogonal to the ledger's own narrowing, which constrains atom
--     LENGTHS where this one constrains DEPENDENCIES.
--
--   THREE OF THE EIGHT ENTRIES ARE SHARPENED FROM A STRATUM TO A SUBLOCUS.
--     Gtz.PatternForcesStress names the entries whose pattern alone manufactures a stress
--     through a line-pair quadric covering all six labels: [[0,1,2],[3,4,5]], the
--     four-point line [[0,1,2,3]], and [[0,1,2,3],[0,4,5]].  The four-point line is the one
--     worth noticing -- its second plane is not a line of the pattern at all, since any two
--     vectors lie in a plane and no line carries both labels off the four-point line.  On
--     those three a tie must carry a nonzero stress of zero coordinate sum, so what is owed
--     is not "no tie on the stratum" but "no tie on the codimension-one sublocus".  The
--     other five entries admit no covering pair and get nothing.
--
--   WHAT A TIE MUST LOOK LIKE.  Gtz.sq_eq_one_of_parallel_of_isTie_sixThree: a parallel pair
--     of a (6,3) tie has ratio squared one, so the two atoms have EQUAL LENGTH -- a
--     sharpening of Gtz.HingeHoldsAtSize's own conclusion.  And
--     Gtz.exists_smallerTie_size_four_or_five_of_stress_of_isTie_sixThree: a STRESSED (6,3)
--     tie restricts to a tie on four or five atoms carrying the SAME vectors, the first
--     descent this lane has had.  It does not bottom out: U(3,4) and the (5,3) diamond both
--     host ties.
--
--   NOTHING HERE APPROACHES Gtz.GtzWeighted 6 3.  The hinge is one lane among several, and
--     both of its inputs remain open.  Gtz.hingeHoldsAtSize_of_lineSizeCases_sixThree and
--     Gtz.hingeHoldsAtSize_of_multiLineCases_balancedStress_sixThree record the shape the
--     two inputs have been reduced to, not a proof of either.
import Gtz.Design.LinePatternSixCases
import Gtz.Quantitative.HingeStressNarrowing
-- ---------------------------------------------------------------------------------------
-- THE QUANTITATIVE BRIDGE AT (6,3): BOTH LANES, STATED PRECISELY FOR THE FIRST TIME
--
-- Gap 3 of the ledger reads "quantitative bridge, collar lane -- HALF-BUILT ... Open input:
-- the modulus lower bound", and gap 4 reads "quantitative bridge, value lane -- ABSENT ...
-- the precise closing implication has never been stated".  These two modules state both
-- implications.  Neither lane closes anything, and in both the reason is now a theorem
-- rather than a difficulty.
--
--   THE COLLAR LANE'S OPEN INPUT IS NOT WEAKER THAN ITS TARGET.
--     Gtz.exists_dominates_of_hasCollarTubeLawAtFloor: the htube slot of
--     Gtz.collared_two_piece_law, instantiated at the tree's own designMargin, tieLocus and
--     collaredSet with the rate and radius merely EXISTENTIAL, already forces domination.
--     Gtz.gtzWeightedHeavy_of_forall_hasCollarTubeLaw: the per-floor family of those slots
--     gives GtzWeightedHeavy m k outright, hence at (6,3) the whole of rank three through
--     the shipped Gtz.rank_three_of_heavy_six_three.  The mechanism is that Gtz.tieLocus is
--     {margin <= 0} and not {margin = 0}; at rank five, where the collar layer was
--     calibrated, Gtz.gtzWeighted_of_le_five closes that gap, and at (6,3) closing it is
--     exactly what is open, so every counterexample sits IN the locus at distance zero,
--     where the tube inequality degenerates to 0 <= margin.  The named wall of gap 3 is
--     therefore the CHOICE OF REFERENCE SET, not any analytic modulus.
--
--   AND THE MEASURED EROSION WAS NEVER ON THE LOGICAL PATH.  A counterexample supplies its
--     own floor -- its smallest weight -- so a consumer needs the law once PER FLOOR and
--     never with a floor-uniform constant.  That is visible in the proof of
--     gtzWeightedHeavy_of_forall_hasCollarTubeLaw, which instantiates at
--     Finset.univ.inf' _ D.weight and nowhere needs uniformity.
--
--   THE LEVERAGE CAP RUNS ONE WAY ONLY.  Gtz.leverageOf_le_inv_weightFloor_of_mem_collaredSet
--     is the composite the tree proves inline but never states: collared implies capped.
--     Gtz.weight_mul_leverageCap_sub_le is the converse's obituary -- from the trace
--     identity a cap l_c <= cap yields t_c (cap - l_c) <= cap - k, an UPPER bound on the
--     weight and a lower bound nowhere.  So the crux funnel does NOT cap the leverage, and
--     the collar's l parameter is 1/weightFloor by construction rather than the design's
--     largest leverage.
--
--   THE REPAIR IS A MARGIN-INDEPENDENT REFERENCE VARIETY.  Gtz.stressLocus is the collared
--     configurations carrying a nonzero stress, cut out without mentioning the margin, and
--     Gtz.designMargin_nonneg_of_mem_stressLocus is its boundary condition -- a THEOREM, off
--     the shipped Gtz.exists_dominating_sixThree_of_stress, where the tie locus offered only
--     the conjecture.  Gtz.neg_lipschitz_mul_infDist_le_margin is the missing companion of
--     the shipped Gtz.consumedModulus_le_lipschitzConstant: that one caps the modulus from
--     ABOVE at a set where the margin VANISHES, this one floors the margin from BELOW and
--     needs only NONNEGATIVITY, which is the whole point.  Together:
--     Gtz.designMargin_ge_neg_reach_of_stressLocus, an a-priori value floor from a Lipschitz
--     constant and a REACH, neither of them a Lojasiewicz exponent.
--
--   THE VALUE LANE'S SLOGAN IS A THEOREM.  All cruxes are global minimisers of one objective
--     over one domain, so they share one value (Gtz.SixThreeCrux.chartObjective_eq) and
--     Gtz.SixThreeCrux.exists_pos_forall_le_neg_chartObjective discharges "there is a
--     positive lower bound on |chartObjective| at a crux" outright.  What the chain consumes
--     is an EXPLICIT value, because the crux supplies its own floor at the unknown height
--     -chartObjective (Gtz.SixThreeCrux.hasWeightFloor_neg_chartObjective).
--
--   AND THE ALL-FLOORS COVERING IS THE CELL, AT BOTH PREDICATES.
--     Gtz.forall_weightFlooredCovering_iff_gtzWeighted_six_three and
--     Gtz.forall_flooredSpreadCovering_iff_gtzWeighted_six_three: quantified over all
--     positive floors, both the new covering and the tree's OWN shipped
--     Gtz.FlooredSpreadCovering at zero spread are equivalent to GtzWeighted 6 3.  The
--     collapse is a property of the quantifier, not of the covering notion, so no floored
--     covering "for all eps > 0" can be easier than the cell.
--
--   WHAT REMAINS IS ONE EXPLICIT NUMBER, WITH A KNOWN RANGE.
--     Gtz.isEmpty_sixThreeCrux_of_bandExclusion_of_flooredSpreadCovering closes the cell from
--     a band exclusion plus the SHIPPED covering at the same band -- the weakest available
--     ingredient, reached through Gtz.hasSpreadAtLeast_zero (zero spread is Cauchy-Schwarz,
--     no restriction) and Gtz.flooredSpreadCovering_of_weightFlooredCovering.  And
--     Gtz.isEmpty_sixThreeCrux_of_bandExclusion_of_four_div_twentySeven_lt shows a band above
--     4/27 contradicts the shipped value window by itself, so the useful range is exactly
--     (0, 4/27] -- above it the band exclusion is not a sub-goal but the whole cell.
--
--   NO C*eps^2 MARGIN LAW IS STATED, DELIBERATELY.  That law is measured FALSE: the floored
--     chart minimum is zero on the whole feasible floor range, and on the useful band range
--     the covering carries no margin at all.  The tree already says as much in its own words
--     at Gtz/Quantitative/FlooredSpreadRegion.lean:411-414, where
--     Gtz.splitTetraDesign_balanced_hasWeightFloor puts an exact tie inside the 1/8-floored
--     family and the header records that "the floor alone does NOT remove it".
--
--   AND ONE HYPOTHESIS HAD TO BE REPAIRED BEFORE IT COULD BE LANDED.  The natural form of
--     that assembly asks for a GLOBAL Lipschitz constant for the design margin, and
--     Gtz.not_lipschitzWith_designMargin_sixThree proves no such constant exists: atomMatrix
--     g is g gᵀ, so the margin is quadratic in the atoms on an unbounded configuration
--     space, and Gtz.spikeGrowthConfig reaches margin about scale^2 at distance scale.  An
--     assembly resting on a global constant would have been VACUOUSLY TRUE -- a quantitative
--     theorem in appearance, asserting nothing.  The landed statements use LipschitzOnWith
--     on the collared class, where the class is compact, the margin is continuous, and the
--     open content is the constant's SIZE.
--
--   NOTHING HERE APPROACHES Gtz.GtzWeighted 6 3.  Neither lane supplies an ingredient; the
--     collar lane's two open inputs are a Lipschitz constant and a reach, and even a correct
--     constant on the class is not obviously enough, since 6*sqrt 3/sqrt weightFloor is about
--     29.4 at floor 1/8 and the product beats even the trivial floor -1 only below reach
--     0.034.  That arithmetic is quoted, not mechanized.
import Gtz.Quantitative.CollarReferenceVariety
import Gtz.Quantitative.ValueLaneBandExclusion

-- ============================================================================
-- GAP 13 -- THE MINIMALITY LAYER OF THE (6,3) BOX, AND A PROPERNESS WITNESS
-- Gtz/Quantitative/SixThreeMinimalityLayer.lean
-- Gtz/Quantitative/SixThreeMinimalityWitness.lean
-- ============================================================================
--
--   THE SHIPPED BOX DID NOT FAIL TO PROVE ITS FIRST TWO MINIMALITY CONJUNCTS -- IT THREW
--     THEM AWAY.  Gtz.SixThreeCrux.frontier proves, as its first two components,
--     -4/27 <= chartObjective and 3 <= card chartArgmaxFamily.  The projection to the
--     design level, Gtz.isSixThreeRefutationCandidate_of_sixThreeCrux, destructures that
--     conjunction with an obtain pattern whose first two slots are `_`.  Both are
--     functions of the design; they were dropped only because they read in chart
--     vocabulary.  Gtz.HasChartValueAboveSharpFloor and Gtz.HasThreeArgmaxBlocks recover
--     them as box conjuncts, at one line each.
--
--   AND TWO MORE COME FROM THE SAME PLACE.  Gtz.HasCoveringArgmaxFamily -- every atom
--     lies in some argmax triple -- is the shipped Gtz.SixThreeCrux.exists_mem_chartArgmaxFamily
--     read as a conjunct, and Gtz.HasSupportedCoveringArgmaxFamily strengthens it by
--     keeping the tight direction that does not vanish at the atom.  The general law
--     behind the second is new at every size and rank: the shipped
--     Gtz.exists_mem_activeSubset_of_isChartStationaryData uses only that the constant
--     assembly diagonal is NONZERO, and
--     Gtz.exists_mem_activeSubset_pos_activeWeight_tightDir_ne_zero_of_isChartStationaryData
--     keeps the positive summand instead of discarding it.
--
--   ALL FOUR SPEND MINIMALITY, NOT NON-DOMINATION.  That is the whole point of the layer.
--     Gtz.isSixThreeRefutationCandidateSharp_iff proved the previous enlargement EQUAL to
--     the shipped box because each of its conjuncts was derived from the box's own
--     no-domination clause; these four are derived from Gtz.SixThreeCrux.isChartMinimiser.
--     The terminus survives on the smaller box:
--     Gtz.gtzOriginal_rank_three_of_forall_not_isSixThreeRefutationCandidateMinimal has the
--     same one-antecedent shape as its sharp predecessor.
--
--   NOTHING ASSERTS THAT THE BOX GOT SMALLER, AND THAT IS A THEOREM RATHER THAN A CAVEAT.
--     Every member of the shipped box refutes the cell
--     (Gtz.not_gtzWeighted_six_three_of_isSixThreeRefutationCandidate), so a design
--     witnessing a strict shrink IS a refutation of Gtz.GtzWeighted 6 3 --
--     Gtz.not_gtzWeighted_six_three_of_exists_strictShrink, and
--     Gtz.not_gtzWeighted_six_three_of_exists_candidate_not_satisfying at an ARBITRARY
--     extra predicate, so that no future run re-attempts the impossible.  STRICT
--     PROPERNESS IS UNEXHIBITABLE WHILE THE CELL STANDS, which is a different situation
--     from the previous run's iff-trap, where the added conjuncts were PROVABLY IMPLIED.
--
--   SO PROPERNESS HAS TO BE RELATIVE, AND IT SPLITS INTO A MEASURED HALF AND A PROVED ONE.
--     Gtz.IsSixThreeShapeCandidate is the shipped box minus its one global conjunct, a set
--     that is not conjecturally empty.  Over all TEN of its conjuncts, properness is
--     Gtz.MinimalityLayerIsProperOverShape -- a Prop, NOT a theorem, carrying its exact
--     six-integer-direction witness in its docstring, with
--     Gtz.exists_shapeCandidate_not_isSixThreeRefutationCandidateMinimal_of_properOverShape
--     as the consumer that keeps it a hypothesis rather than an inert assertion.  Over the
--     FIRST of those ten alone it is a KERNEL THEOREM:
--     Gtz.minimalityLayerIsProperOverAllHeavy exhibits an ALL-HEAVY design whose argmax
--     family is a single block, so neither Gtz.HasThreeArgmaxBlocks nor
--     Gtz.HasCoveringArgmaxFamily follows from all-heaviness.  That conjunct is the one
--     worth isolating: Gtz.rank_three_of_heavy_six_three carries the whole of rank three
--     off the all-heavy box alone.
--
--   THE WITNESS IS EXPLICIT AND ITS CHART IS RATIONAL.  Gtz.heavySpikeDesign has atoms
--     2s e_0, 2s e_1, 2s e_2, s e_0, s e_1, s e_2 with s = sqrt (6/5) at the uniform
--     weight 1/6; Parseval is 4 s^2 + s^2 = 6 and both leverages 24/5 and 6/5 exceed one.
--     Uniform weight makes P = (1/6) Gram, so Gtz.heavySpikeGap_apply pins the whole gap
--     rationally: 19/30 on the heavy diagonal, 1/30 on the light one, 2/5 across.  The
--     three heavy atoms are orthogonal, so the block {0,1,2} is exactly (19/30) . 1, while
--     every block meeting a light atom has a diagonal entry 1/30 and hence a smaller least
--     eigenvalue.  IT IS NOT A SHAPE CANDIDATE -- 2s e_0 and s e_0 are parallel and the
--     heavy triple is orthogonal -- so the ten-conjunct properness is untouched by it.
--
--   MOMENTUM, general in size and rank:
--     Gtz.activeWeight_le_rank_div_size_of_isChartStationaryData caps every active
--     multiplier at rank/size -- one half at (6,3) -- because a unit tight direction
--     supported on its own rank-element block splits its multiplier into rank summands of
--     the assembly diagonal.  No shipped sibling bounds an individual multiplier above.
--     Gtz.chartBlockValue_le_chartGapRaw_diagonal bounds a block value by the chart gap's
--     diagonal at any atom of the block, without ever evaluating Finset.orderEmbOfFin,
--     which does not reduce in the kernel.
--
--   NOTHING HERE APPROACHES Gtz.GtzWeighted 6 3.  The layer restates minimality at the
--     design level; its conjuncts are conjecturally vacuous exactly when the cell holds,
--     and the argument that a closed empty-interior condition cannot follow from an open
--     one is prose in the module header, not a theorem of this tree.
import Gtz.Quantitative.SixThreeMinimalityLayer
import Gtz.Quantitative.SixThreeMinimalityWitness

-- ## THE gtz-g3 HARVEST (land-sweep): eight prototypes, 180 declarations
--
--   The `gtz-g3` run left eight compiling prototypes that no writer's slot owned.  They
--   are landed here, each in its own module, with the R6 repairs the harvest turned up.
--   NONE of them approaches Gtz.GtzWeighted 6 3; each module says so in its own header.
--
--   WHAT THE HARVEST'S OWN DUPLICATE SCAN CAUGHT.  A kernel env.contains scan over every
--   name the eight prototypes declare found SEVEN already present, and only four of those
--   had been flagged by anyone:
--
--     * Gtz.gtzWeightedHeavy_of_gtzWeighted was claimed as new by the (7,3) prototype,
--       which reported zero collisions.  It has been in the TRACKED, pre-existing
--       Gtz/Reduction/HeavyTraceFrame.lean since before this campaign, with a
--       character-identical statement AND a character-identical proof.  Dropped; that
--       module is imported instead, so the uses resolve to the shipped theorem.
--     * Gtz.trace_assembly_mul_chartStationaryGap and Gtz.trace_mul_grassmannAcceleration
--       are in Gtz/Quantitative/ChartSecondOrderStep.lean.  Dropped, along with the
--       prototype's third trace lemma, which is the trace-commuted twin of the shipped
--       Gtz.trace_projection_mul_multiplier_of_isChartStationaryData.
--     * the four relabelling transports are in Gtz/Quantitative/EdgeOrbitSectors.lean.
--
--   AND WHAT ONLY A CONCEPT SCAN CAUGHT -- three semantic duplicates carrying no name in
--   common with their shipped originals:
--
--     * the covering prototype's chart symmetry reader IS Gtz.projection_apply_comm
--       (ChartHadamard.lean:187), character-for-character including the proof, and its
--       row-square identity IS Gtz.sum_sq_projectionRow_eq_diagonal (:197) read in the
--       other direction.  Both dropped; the one genuinely absent lemma there, the RAW
--       diagonal bound asking only symmetry and idempotence, is stated on top of them.
--     * the aggregate prototype's first power trace re-proves
--       Gtz.trace_projectionOfDesign_sub_weightDiagonal (ChartHadamard.lean:179).  Now
--       consumed, and Gtz.chartGapMatrix_eq_chartPointGap checks by rfl that the
--       prototype's gap alias IS the shipped Gtz.chartPointGap at the design's chart, so
--       every power trace is a statement about the tree's object rather than a copy.
--
--   THE EIGHT MODULES.
--
--   Gtz/Quantitative/RungThreeAggregate.lean (16) -- THE AVERAGING LADDER DOES NOT DIE AT
--     j = rank.  Gtz/Quantitative/PairRungAggregate.lean:40 says "the ladder climbs to
--     j = rank - 1 and dies at j = rank" and ChartHadamard.lean:775 says the aggregate is
--     not design-independent at non-uniform weights; both are true of the FLAT triple sum
--     and stop one step short.  With the prod-of-weights factor the rung-three aggregate
--     closes: Gtz.rungThreeAggregate_eq_sum_det_chartGapMinor identifies it with e_3 of
--     the chart gap, and the three power traces give the closed form.  Consequence:
--     Gtz.exists_nonneg_det_subsetSum_sub_one_sixThree, a pigeonhole exclusion.  The
--     identity is FIELD-BLIND, so it is not a realness consumer.
--
--   Gtz/Reduction/CoveringForm.lean (15) -- the conjecture as a COVERING statement.
--     Gtz.gtzWeighted_six_three_iff_forall_coversSimplex exchanges the quantifiers in the
--     shipped Gtz.chartGtz_iff_gtzWeighted: the cell says the twenty domination sets cover
--     the weight simplex at every rank-three projection.  The down-set and face laws are
--     landed, and Gtz.card_dead_add_rank_le is the first place idempotence does work.  The
--     module's own header records that the picture's whole content is BOUNDARY content
--     while the open cell is its interior.
--
--   Gtz/Quantitative/SevenThreeCollapse.lean (12) -- the (7,3) lane collapses onto (6,3),
--     and FIVE shipped (7,3) results carry contradictory hypotheses as a result.  The
--     three Gtz.false_of_* certificates state that in the kernel; the honest unconditional
--     (7,3) normal form is Gtz.nonempty_sixThreeCrux_iff_not_gtzWeighted_seven_three.
--     Gtz.SevenThreeCrux is left with no production theorem, which is a real open item.
--
--   Gtz/Quantitative/DeformationAndCurvature.lean (15) -- route C's FIRST leaf is the cell:
--     Gtz.hasChartValueZeroLimitAtEveryCrux_iff_gtzWeighted_six_three, because
--     Gtz.IsChartValueZeroLimit's dominating-triple clause is the verbatim negation of a
--     crux field.  Also: three crux fields follow from a negative chart value alone, and
--     every common quadric of a design is TRACELESS.
--
--   Gtz/Quantitative/PairRungRow.lean (5) -- the pair conservation law at a FIXED VERTEX,
--     which the shipped ladder states only as an aggregate over all pairs.
--
--   Gtz/Quantitative/ChartValueTwoRegime.lean (14) -- the a-priori two-regime predicate,
--     with Gtz.chartValueBandExclusion_of_chartValueTwoRegime bridging it to the shipped
--     crux-quantified Gtz.ChartValueBandExclusion.  The two were produced by agents who
--     could not see each other and are DIFFERENT objects; the bridge runs one way.  Both
--     the 4/27 ceiling and its strict form are landed, so the lane's target range is
--     pinned to (0, 4/27).
--
--   Gtz/Quantitative/SectorClassWitnesses.lean (96) -- gap 23: an explicit rational,
--     all-heavy, parallel-free, pairing-nonvanishing design for EACH of the eight
--     surviving sign classes, with its link word proved equal to the representative the
--     kernel already names, plus a relabelling invariant proving the eight PAIRWISE
--     NON-ISOMORPHIC.  This makes the sign layer's sharpness a theorem and thereby closes
--     that lane rather than advancing it.
--
--   Gtz/Quantitative/HypothesisWitnesses.lean (7) -- two hypothesis separations that
--     shipped as docstring prose.  Gtz.exists_posDef_not_frameOperatorIsPinched keeps
--     Gtz.exists_design_of_frame from being a restatement of its pinched neighbour, and
--     Gtz.blockDiagonal_velocitySquare_of_exists_acceleration makes block-diagonality
--     EQUIVALENT to solvability of the curve constraint, which is more than the shipped
--     existence lemma alone says.
import Gtz.Quantitative.RungThreeAggregate
import Gtz.Reduction.CoveringForm
import Gtz.Quantitative.SevenThreeCollapse
import Gtz.Quantitative.DeformationAndCurvature
import Gtz.Quantitative.PairRungRow
import Gtz.Quantitative.ChartValueTwoRegime
import Gtz.Quantitative.SectorClassWitnesses
import Gtz.Quantitative.HypothesisWitnesses

-- ---------------------------------------------------------------------------
-- land-smallfix [gtz-g3, Sweep]: the Veronese dichotomy between the two fields,
-- and a stress-free complex (7,3).
--
--   Gtz/Quantitative/ComplexVeroneseDichotomy.lean (22).
--
-- The stress walk runs on ONE count: seven rank-one symmetric 3x3 matrices cannot be
-- independent, because dim_R Sym_3(R) = 6.  Gtz/Reduction/StressWalk.lean (lines
-- 113-122) and Gtz/Reduction/StressConditionalWalk.lean (lines 30-34) both record, as
-- ORIENTATION PROSE, that the count has no complex analogue -- and both hedge honestly
-- ("not mechanized in this file", "not a theorem of this file").  This module supplies
-- the theorems the hedges point at.
--
--   THE REAL HALF.  Gtz.span_atomMatrix_eq_symmetricSubmodule_of_linearIndependent:
--     six independent Veronese images at rank three SPAN the symmetrics, so
--     independence upgrades to a basis.  Read at a crux by
--     Gtz.SixThreeCrux.span_veronese_eq_symmetricSubmodule off the shipped
--     Gtz.SixThreeCrux.linearIndependent_veronese.
--
--   THE COMPLEX HALF.  Gtz.span_complexAtom_hermitianSpanAtom: NINE explicit Veronese
--     images span the Hermitians, so the rank-one Hermitians really do attain all nine
--     real dimensions.  Hence Gtz.exists_mem_hermitianSubmodule_notMem_span_of_six and
--     its Veronese form Gtz.exists_complexAtom_notMem_span_complexAtom_of_six: SIX
--     matrices never span -- the exact converse of the real half.
--
--   THE WITNESS (gap 18, the N3 item).  Gtz.stressFreeSevenDesign is a complex (7,3)
--     design with rational weights and Gaussian-rational atoms whose seven Veronese
--     images are ℝ-linearly independent:
--     Gtz.exists_complexWeightedDesign_sevenThree_stress_eq_zero.  The two halves are
--     then stated side by side in the hypothesis shape the walk consumes --
--     Gtz.exists_nonzero_stress_atomMatrix_sevenThree (over ℝ EVERY seven-family carries
--     a nonzero stress, the shipped Gtz.exists_parsevalNullDirection at 6 < 7) against
--     Gtz.not_exists_nonzero_stress_stressFreeSevenDesign (over ℂ this design carries
--     none).  So the mechanism is not merely unproved over ℂ; it is absent.
--
-- PROVENANCE.  dim_R Herm_3(C) = 9 is NOT proved here: it is the shipped, TRACKED
-- Gtz.finrank_hermitianSubmodule (Gtz/Quantitative/RankTwoRealnessCount.lean), with
-- Gtz.two_mul_finrank_symmetricSubmodule for the real side.  Both prose sites above
-- were written on top of that tracked file, so their hedges understate the tree: the
-- dimension count itself was already a theorem one directory away.  What was genuinely
-- missing is the VERONESE layer -- that the rank-one images attain those dimensions,
-- and that a complex (7,3) DESIGN can be stress-free.
--
-- WHAT THIS DOES NOT DO.  It does not touch Gtz.GtzWeighted 6 3 and cannot: every
-- statement is about ℂ, where weighted GTZ at rank three is already FALSE.  Its content
-- is negative -- which real mechanism does NOT transport.  The witness is ONE design;
-- nothing here says a GENERIC complex (7,3) design is stress-free, and nothing here
-- bounds how many do carry a stress.
import Gtz.Quantitative.ComplexVeroneseDichotomy

-- ## SYNTHESIS: THE CRUX VALUE CONTROLS THE COLLAR GEOMETRY
--
-- Two lanes of this campaign each concluded, separately, that a leverage cap at a crux
-- was unavailable.  The collar lane (gap 3) proved that a cap gives no weight floor and
-- read that as the funnel failing to cap the leverage.  The value lane (gap 4) proved
-- that a crux HAS a weight floor, namely `-chartObjective`, which is strictly positive.
-- Both landed in one slot and were never joined.  Joining them supplies the converse
-- direction, which nothing had consumed:
--
--   Gtz.SixThreeCrux.leverageOf_le_inv_neg_chartObjective -- at a crux every leverage is
--     at most the reciprocal of the crux's own chart value.
--
-- Three consequences, each of which the collar lane had listed as missing:
--
--   Gtz.SixThreeCrux.mem_collaredSet_neg_chartObjective -- every crux lies in the
--     compact collared class at an explicit floor.  The lane had no theorem placing a
--     crux in its own class.
--
--   Gtz.SixThreeCrux.mem_collaredSet_neg_chartObjective_of_other -- ONE floor serves
--     EVERY crux, because all cruxes share one chart value.  The measured erosion of the
--     collar constant, thought to be the lane's obstruction, is therefore not on the
--     path: a consumer needs the law once per floor and there is only one floor.
--
--   Gtz.SixThreeCrux.leverageOf_le_inv_of_chartValueBandExclusion -- an a-priori value
--     band of width `band` IS a leverage cap of `1 / band`.  Gap 2's missing epsilon and
--     gap 3's missing cap are reciprocals of one unknown; neither closes without the
--     other.
--
-- A sharpening from the third lane.  The sharp box's quadratic floor
-- `Gtz.SixThreeCrux.pairingMassFloor`, fed through the weighted diagonal law
-- `Gtz.sum_weight_mul_atomPairing_mul_atomPairing`, gives
-- `Gtz.SixThreeCrux.atomShare_lt_one_sub_neg_chartObjective` -- every share is strictly
-- below `1 - (-chartObjective)`, sharpening the shipped `share < 1` -- and dividing by
-- the weight floor improves the cap by a unit
-- (`Gtz.SixThreeCrux.leverageOf_lt_inv_neg_chartObjective_sub_one`).
--
-- WHAT THIS DOES NOT DO.  It moves nothing and names no number: the crux value is at
-- most 4/27, so the cap is at least 27/4 and has no upper bound without gap 2.  Every
-- statement is conditional on a crux, so none is exhibitable.  What changes is the map --
-- two lanes being costed separately are one lane.
import Gtz.Quantitative.CruxCollarFloor

-- ## SYNTHESIS: EVERY MECHANIZED FORM OF THE OPEN CELL, AGAINST THE 1997 CONJECTURE
--
-- `Gtz.gtzWeightedAll_iff_forall_gtzOriginal` made the frame an equivalence and
-- connected three rank-three termini to the literal 1997 statement.  Six further forms,
-- each proved equivalent to `Gtz.GtzWeighted 6 3` in its own module by a different lane,
-- were left unconnected: the size-seven cell, the two all-heavy boxes, the value-zero
-- deformation obligation, the covering of the weight simplex, and the two floored
-- covering families.  This file closes all of them.
--
-- EVERY THEOREM IN IT IS ONE `Iff.trans` OF TWO SHIPPED EQUIVALENCES AND CARRIES NO NEW
-- MATHEMATICS.  It is a census, and it exists for three reasons.  The composition fell
-- between two authors, each of whom identified it and recorded it as belonging to the
-- other.  A form whose equivalence is untracked goes silently inert -- five shipped
-- theorems in this tree acquired contradictory hypotheses the moment
-- `Gtz.gtzWeighted_six_three_iff_seven_three` landed, and stayed inert across two
-- campaigns because nothing recorded that the two sides had become one.  And the
-- campaign's target is the 1997 conjecture rather than a weighted proxy, so a reader
-- should not have to chain two theorems by hand to see what is open.
--
-- An equivalence is not progress.  Several of the forms named here were originally
-- advertised as reductions of the cell before being shown to be the cell itself, and the
-- file is written so that cannot happen again.
import Gtz.Reduction.RankThreeEquivalenceHub
import Gtz.Quantitative.MixtureAggregates
import Gtz.Quantitative.HarmonicCircuit
import Gtz.Reduction.SevenThreeStressCollapse
import Gtz.Quantitative.CompoundGram
import Gtz.Quantitative.BalancedCollections
import Gtz.Design.LinePatternSixCasesTwo
import Gtz.Quantitative.UniformWeightTie
import Gtz.Quantitative.VertexExclusion
import Gtz.Quantitative.PrivateAtomQuantization
import Gtz.Quantitative.CocycleRigidity
import Gtz.Quantitative.ChartArgmaxIndexFloorTwo
import Gtz.Quantitative.VertexInstances
import Gtz.Quantitative.TwoGraphRepresentability
import Gtz.Quantitative.CollarLipschitzConstant
import Gtz.Quantitative.EdgeStarMass
import Gtz.Quantitative.PlueckerRealness
import Gtz.Quantitative.GeneralRankCertificate
import Gtz.Reduction.RankFourLedger
import Gtz.Quantitative.ResidueReduction
import Gtz.Reduction.ShareBudgetLifting
import Gtz.LinAlg.CayleyAtlas
import Gtz.LinAlg.PolynomialOpenVanishing
import Gtz.Reduction.ChartPullback
import Gtz.Reduction.GenericityReduction
import Gtz.Reduction.SignClashReduction
import Gtz.Design.EraseSystem
import Gtz.Reduction.ForcedSignForcing
import Gtz.Reduction.SignClashCoverage

-- The parity narrowing: at an exceptional design the strict forced-minus
-- clause is free, thus the sign-clash route narrows to three positive
-- conjuncts whose middle one is the landed positive parity triple.
import Gtz.Reduction.SignClashParityNarrowing

-- The faithfulness verdict: the five open propositions of the sign-clash
-- route are each equivalent to the weighted cell, so the lattice is a
-- restatement and not a reduction.
import Gtz.Reduction.SignClashFaithfulness
import Gtz.Design.ExceptionalWitnessDesign

-- Residual threading (phase 4): the census bridges and the bordered-slack converse
import Gtz.Reduction.ResidualThreading

-- Phase 5 (cheap-farkas): the multi-edge capacity lemma and its certificate region
import Gtz.Reduction.FarkasCapacity

-- Phase 5 (front-connected): the connectedness route from the hinge to the frontier,
-- and the small-cell calibration showing neither of its two premises is slack
import Gtz.Reduction.ConnectednessRoute
import Gtz.Reduction.ConnectednessRouteCalibration

-- Phase 5 (front-hinge-decide): the hinge's evidence base at (6,3) -- the parallel
-- census of every shipped tie, the repeated-atom equivalence, and the complex
-- witness that says where the hinge spends its realness
import Gtz.Design.ShippedTieParallelCensus
import Gtz.Quantitative.HingeRepeatedAtom
import Gtz.Complex.TrinePrimitive

-- Phase 5 (front-signclash): the star tripartition certificate, the free-sub-star
-- budget, and the threshold decomposition that makes the star alphabet exhaustive
import Gtz.Design.StarTripartitionCapacity

-- Phase 5 (front-integrality): the degree/triangle bridge -- the torsion is
-- invisible to every linear functional, and sign conditions are where it is spendable
import Gtz.Quantitative.HypersimplexTorsion

-- Phase 5 (mv-spinor): the harmonic lift transports to every rank, and the one
-- invariant it discards is the symmetric cubic that carries the triple product's sign
import Gtz.Quantitative.SpinorTransport

-- Phase 5 (mv-selfdual): the chart dual carries the Loewner flip on the uniform slice,
-- and the complementation involution is fixed-point free
import Gtz.Quantitative.SelfDualInvolution

-- Phase 5 (mv-tightframe): the right-endpoint spread obligation IS GtzOriginal 6 3,
-- the 1997 conjecture at its first open shape
import Gtz.Reduction.UniformSliceIdentification
-- Phase 6: the reach hypothesis PROVEN -- Cholesky whitening (T2), the
-- parallel-free reach with its hinge-only capstones (T1+T3), and the
-- general-rank stress sign-split for the (7,3) syzygy lane
import Gtz.Reduction.CholeskyWhitening
import Gtz.Reduction.ParallelFreeReach
import Gtz.Reduction.StressSignSplit
-- Phase 7: the wave-1 landings -- the canonical (7,3) stress with its
-- (3,4) split, the K4 diagonal bricks and pencil law, the Nesterenko
-- series-parallel certificate kit with the diamond instance, and the
-- design-form variational principle
import Gtz.Reduction.StressExistence
import Gtz.Reduction.K4Diagonal
import Gtz.Reduction.SpCertificates
import Gtz.Reduction.ChartRealization
import Gtz.Reduction.HingeFunnel
import Gtz.Reduction.StressMassGap
import Gtz.Reduction.StressSupportTaxonomy
-- the three branches of `sixThree_stress_trichotomy` and the certificate
-- payloads they consume.  Several import upward out of their own directory,
-- so they sit here rather than in the layer blocks above.  Branches (ii) and
-- (iii) land a NAMED RESIDUAL, not the target -- read each file's header
import Gtz.Reduction.NoStressRigidity
import Gtz.Reduction.CoplanarStress
import Gtz.Reduction.PairEngineCore
import Gtz.Certificates.K4LeafPrototype
import Gtz.Certificates.KillInequalityAnchors
import Gtz.Certificates.KillCellCertificate
import Gtz.Design.DiamondStressSupport
import Gtz.Design.TwoPoleStratum
-- the rank-two hinge chain: circuit engine, conic Caratheodory + equality
-- stratum, the nu-band closure, the tie criterion, the hinge bridge, and the
-- companion construction closing branch (iii) unconditionally
import Gtz.Ties.RankTwoMassCircuit
import Gtz.Ties.ConicCaratheodory
import Gtz.Ties.RankTwoBand
import Gtz.Design.RankTwoTieCriterion
import Gtz.Ties.RankTwoHingeBridge
import Gtz.Design.CompanionConstruction
-- the balanced stratum, the trichotomy ledger (three-Prop reduction), and the
-- rank-three composite: GtzOriginal n 3 at every size from two remaining Props
import Gtz.Design.BalancedStratum
import Gtz.Reduction.TrichotomyLedger
import Gtz.Reduction.RankThreeComposite

-- Branch (i) of the stress trichotomy: the stratum's geometry, the normalizer
-- quadric kit, and the closure counterexample that pins weight positivity.
import Gtz.Design.StressFreeStratum
import Gtz.Design.StressFreeNormalizer
import Gtz.Design.StressFreeClosureFailure

-- the free-mass budget hypothesis discharged, and the certificate arm shown
-- empty on the whole tie locus: the stress-free arm of the (6,3) hinge carries
-- ONE open Prop, `NoStressResidual 6`, not two
import Gtz.Design.FreeMassBudgetDischarge

-- and that Prop carried all the way up: rank-three GTZ at every size from
-- `NoStressResidual 6` alone -- a REPACKAGING, since the same file proves the
-- single Prop is strictly stronger than the five class obligations it stands in for
import Gtz.Reduction.RankThreeFromStressFreeResidual

-- The kill-inequality kernel certificate and the window/layer/dual kit
-- supporting the hinge and balanced-stratum frontiers.
import Gtz.Certificates.KillInequalityD7
import Gtz.Quantitative.CauchyBinetLayerSum
import Gtz.Wave.CornerReducedSystem
import Gtz.Wave.KernelChartLaws
import Gtz.Wave.StratumFieldCensus
import Gtz.Wave.SubsetDeterminantLayerProfile
import Gtz.Quantitative.WindowCofactorBridge
import Gtz.Quantitative.WindowGramSignature
import Gtz.Quantitative.GeneralPositionWindow
import Gtz.Quantitative.WindowPolarity
import Gtz.Ties.TieBasisWindow
import Gtz.Ties.TieFreeNoGo
import Gtz.Ties.AllTied
import Gtz.Design.TetrahedralRigidity
import Gtz.Design.GaleDualWindow
import Gtz.Design.BalancedNormalForm
import Gtz.Design.LinePatternCompleteness

-- Branch (ii) machinery: the balanced-tie reduction (the selection Prop is a
-- tie exclusion on the zero-sum slice) and the endpoint-gauge descent with its
-- vanished-count residuals.
import Gtz.Reduction.BalancedTieReduction
import Gtz.Reduction.EndpointGaugeDescent

-- Kernel refutation certificates: no pure-triple selection closes the zero-sum
-- slice, neither pointwise nor along the whole walk orbit.
import Gtz.Certificates.PureTripleSelectionRefuted
import Gtz.Certificates.OrbitPureTripleSelectionRefuted

-- Branch (i) instruments: planar compression and the pair budget along tight
-- axes, the four-on-plane stress lever, the axis-mass budget transport with
-- its weakened drop residual, and the kernel witness that pair-budget
-- equality does not force coplanar outside atoms.
import Gtz.Design.TightAxisPairBudget
import Gtz.Design.FourOnPlaneStress
import Gtz.Design.AxisMassBudgetTransport
import Gtz.Certificates.PairBudgetEqualityWitness

-- The spike matroid obstruction: five atoms covered by two planes carry no
-- full-support spike, reducing the endpoint (5,3) tie exclusion to the
-- shared-line-pair matroid statement.
import Gtz.Ties.SpikeMatroidObstruction

-- The two-vanished (4,3) boundary residual holds unconditionally: the
-- conservation dichotomy, the total-tie frame, Bhatia-Davis selection, and
-- the two-rank-one exchange close the second vanished-count stratum.
import Gtz.Reduction.TwoVanishedBoundary

-- Branch (i)'s two tie constraint families in kernel form: the on-plane drop
-- is impossible at any tie (both drop residuals are exactly the stress-free
-- hinge), and the insert-plane pair-completion gate prices the second family.
import Gtz.Design.OnPlaneDropObstruction
import Gtz.Design.InsertPlaneCompletion

-- The balanced stratum is closed: branches (ii) and (iii) of the stress
-- trichotomy are theorems, and rank-3 GTZ at every size rests on the
-- stress-free hinge alone.
import Gtz.Reduction.BalancedStratumClosure

-- The threshold cell hinge at general rank: the deciding cell arithmetic, the
-- symmetric basis a stress-free design carries there, the rank-uniform stress
-- trichotomy, and the three named arms that reduce the two registry hinge
-- obligations.
import Gtz.Reduction.ThresholdCellHingeMap

-- The degenerate hinge arm at general rank: the Householder frame of a
-- hyperplane at every rank, the pole mass law that makes the Schur surplus
-- free, the repair of the producer residual that a parallel-pair tie refutes,
-- the mass gap priced over the labels a stress misses, and the two registry
-- hinge obligations on a smaller residual list.
import Gtz.Reduction.DegenerateHingeArm

-- The one-frame gate system at a tie: the master gate extraction, the
-- coupling floor, the equality law on the dominating stratum, the dual-conic
-- polarity of the stress-free stratum, the gate trichotomy, and the
-- light-weight collar criteria.
import Gtz.Design.TwoFamilyTightFrame

-- The uniform-in-rank corank-2 descent: the explicit rank-two Naimark dual
-- with its pair and triple bracket dictionaries, the tie-locking of that
-- dual, and the shared-circuit-pair law at every primitive corank-2 tie.
import Gtz.Uniform.NaimarkCorankTwo
import Gtz.Uniform.CorankTwoTransfer
import Gtz.Uniform.SharedCircuitPair

-- The uniform induction step: the corank floor at every rank, the
-- window-closure step skeleton with its descent-ladder mechanism twin, the
-- grand conditional resting the whole conjecture on per-rank window closures,
-- and the named open gap Props of routes (a) and (b).
import Gtz.Uniform.InductionStep

-- The rank-two uniform-position bridge (named gap 4 closed) with the uniform
-- dependence dictionary, the route-(a) composition on its two remaining
-- Props, the rank-3 hinge corank-2 slice, and route (b) wired uniformly;
-- then the relativized window hinge, the corank wall, and the free anchor
-- half of the reach obligation.
import Gtz.Uniform.UniformPositionBridge
import Gtz.Uniform.RouteBProps

-- The core-tail anchor for route (b)'s reach obligation: the Parseval
-- bookkeeping is feasible at every rank, and the diagonal tail assembles in a
-- single coordinate 2-plane with telescoping weights.
import Gtz.Uniform.AnchorBookkeeping
import Gtz.Uniform.AnchorAssembly

-- The assembly itself: the core and tail families reindexed along the block
-- split of the label set, Parseval balanced, and the anchor produced at every
-- cell of corank two or more.  What is left of route (b)'s reach obligation is
-- one connectivity statement about the parallel-free locus.
import Gtz.Uniform.AnchorReachAssembly

-- The reach statement at general rank: the tuple walk and the whitening
-- interface, and the composition that turns the two of them into the reach
-- hypothesis at every size and rank.  Also the general-rank moment curve, the
-- normal to a pair of rows, and the single move inside the good tuples.
import Gtz.Uniform.GeneralRankReachSkeleton

-- The moment-hub schedule at general rank: a spanning family contains a
-- spanning base of at most rank rows, and the window floor 2 * rank <= size
-- lets the labels outside that base walk onto the moment curve first.  The
-- tuple walk is a theorem at every window cell of every rank of three or more.
import Gtz.Uniform.MomentHubSchedule

-- The whitening at general rank, through the positive-definite square root of
-- the continuous functional calculus, and the anchor-reach obligation as a
-- theorem: the sharp-window statement at rank four and above needs no
-- hypothesis, and route (b) keeps one topological input.
import Gtz.Uniform.SpectralWhitening

-- The window induction step with the topological side discharged: the parallel
-- branch is free from the previous cell, thus a window cell needs only its
-- hinge, and the deciding cell of a rank follows from the three hinge arms.
import Gtz.Uniform.WindowInductionStep

-- The mass-gap descent and the tie-carrying recut of the deepest hinge arm: a
-- strictly dominating set drops a label when that label's pivot value is less
-- than one, the pivot values add up to the rank plus the inverse-gap trace, the
-- mass gap prices both, three explicit atoms show the bare shrink route is
-- false, and the deepest arm is restated with the tie and the primitive design
-- it always had.
import Gtz.Reduction.MassGapDescent

-- The polar cover descent: the Householder frame of a hyperplane is an
-- orthonormal BASIS at every rank, every design carries an atom longer than the
-- unit sphere, that atom is light, thus the design read against its own
-- orthogonal hyperplane leaves a mass deficit and the conjecture one RANK down
-- answers with a STRICT cover; the Schur core then turns the cover plus a tilt
-- bound into a strictly dominating subset, and one selection residual closes
-- the hinge, all three arms, the partial-support sub-arm, the repaired
-- degenerate cover and both registry hinge obligations.
import Gtz.Reduction.PolarCoverDescent

-- The polar tilt ledger: Parseval read along the pole prices the whole tilt
-- budget, thus that budget is at most HALF the pole's leverage and never the
-- leverage itself; a pole that saturates the leverage cap is orthogonal to every
-- other atom, thus the whole saturated stratum closes with no residual; a tie
-- obeys a new weight law against the saturation deficit at every overshooting
-- atom; and the residual narrowed by those two free facts still closes the
-- hinge, the three arms, the sub-arm, the repaired cover, the three threshold
-- arms and both registry hinge obligations.
import Gtz.Reduction.PolarTiltLedger

-- The plane whitener and the deletion law: the whitener of a one-atom deletion
-- is a RANK-ONE shear, thus it is elementary and no matrix square root is
-- spent; a design with a dead atom admits the deletion of any unsaturated live
-- atom; the pole of the polar construction IS the dead atom of the plane
-- restriction, thus the covering set of the hyperplane can be chosen to avoid
-- one named label; a tie carries no deletable label whose removal leaves every
-- other label below the tilt budget; and the tilt residual narrowed by that
-- free fact still closes the hinge, the three arms, the two sub-arms, the
-- repaired cover, the three threshold arms and both registry hinge obligations.
import Gtz.Reduction.PolarDeletionWhitening

-- The iterated deletion: the composed shear of a deleted SET removes exactly
-- the deleted atoms, with the ORIGINAL weights, thus the covering set of the
-- pole's orthogonal hyperplane can be steered away from a whole named set.  The
-- set is deletable exactly when its SURVIVORS carry debt above `rank - 2`.
import Gtz.Reduction.PolarIteratedDeletion
-- The pair spread and the survivor Schur kill: the division-free pair
-- eigenvalue certificate, the spread cover under trace admissibility alone,
-- the residual narrowed a fourth time, and the survivor Schur kill of the
-- deciding cell.  The Schur kill reads the pole components of the survivors,
-- needs no predecessor rank, and reaches the pentagon phantom.
import Gtz.Reduction.PolarPairSpread
-- The witnessed Schur kill: the exact plane witness removes the coupling
-- Cauchy-Schwarz loss, the sharp tie law of the deciding cell follows, and
-- the residual narrows a fifth time.  The complex ties of the deciding cell
-- saturate the witness law, thus the discharge of the residual must consume
-- a real-only ingredient.  The bracket sign platform is that ingredient's
-- vocabulary: the wedge square is the shadow Gram complement, and shared-slot
-- wedge products are polynomial in the pairings.
import Gtz.Reduction.PolarWitnessSchur
-- The plane Cramer calculus and the closed cross witness: the Cramer
-- dependency laws couple brackets to pairings, the sine addition law
-- transports shadow brackets, and the witnessed Schur kill of the deciding
-- cell closes with an explicit witness.  The plane Cayley-Hamilton law solves
-- the survivor plane equation at the scale `leverage * polarPlaneDet`, thus
-- the sharp tie law becomes a polynomial law of the pairing data.
import Gtz.Reduction.PolarCrossWitness
-- The quarter turn of the pole plane and the arithmetic tie law: the cross
-- product of the pole with an atom pairs through the Lagrange identity, the
-- turned frame gives the five contraction laws of the pole plane, and the
-- plane Cayley-Hamilton law turns the trace and the plane Gram determinant
-- into a direct cover with no weight cap.  The coupling vector reads the
-- closed cross witness as a polynomial in the shadow data, thus the sharp tie
-- law of the deciding cell becomes arithmetic.
import Gtz.Reduction.PolarPlaneTurn

-- The circular order of the pole plane: the signed shadow of a label is its
-- pole reading times its plane component, and the anchor identity makes every
-- row of signed wedges a positively weighted sum that vanishes.  Thus every
-- pole of a primitive tie carries an antiparallel pair or a wrapping triple,
-- the origin is a positive combination of at most three signed shadows, and
-- the seventh bundle of the polar chain carries content that the complex field
-- cannot supply.
import Gtz.Reduction.PolarCircularOrder
import Gtz.Reduction.PolarShadowFloor
import Gtz.Reduction.PolarGapDeterminant

-- The frame-priced descent: the design identity contracts against the inverse
-- gap of every region, thus the pivot pigeonhole becomes an exact stage law and
-- the first drop is free at every design of size above the rank plus one; the
-- block drop and the price of a stage; the exact rank-one pivot update and two
-- free drops at the deciding cell of rank four and up; the same laws for a bare
-- frame with scales of total less than one; and the two hinge obligations on
-- the current arm list.
import Gtz.Reduction.FrameDropDescent

-- The matroid stratification of the stress-free hinge: the plane-pair escape
-- law empties four of the nine six-point classes, the hinge follows from
-- tie-freeness of the five named survivors, and the seam splits those five by
-- the diamond restriction; plus the gating wall on the general-position
-- stratum, named and priced.
import Gtz.Design.StressFreeMatroidStratification
import Gtz.Design.StressFreeClassSplit
import Gtz.Design.TieCensusCompletion
import Gtz.Design.KFourChartSample

-- the census ladder for the two chartless classes, the relabel bridge from
-- identity-labelled tie-freeness, the fully rational one-line sample with two
-- strict dominators, and the direction-generic open-atom lift identity
import Gtz.Design.LineClassObstructions
import Gtz.Design.TightSwapObstructions
import Gtz.Design.InPlaneRestriction
import Gtz.Design.SelectorEquivalences
import Gtz.Design.LineMarginCap
import Gtz.Design.PairDifferenceCover
import Gtz.Design.PairingMinorPlueckerBridge
import Gtz.Design.TightAntecedentMining
import Gtz.Design.AllHeavyNegativeAggregate
import Gtz.Design.BarycentricOpenCellWitness

-- the gap determinant in projection-DPP basis coordinates: the Cauchy-Binet
-- expansion at EVERY subset and cardinality, the dictionary that makes the
-- centered inclusion moments the campaign's own refusal scalars, and the
-- transported-frame congruence that removes the whitening from the question
import Gtz.Quantitative.BasisCoordinateGapExpansion

-- the polarized cross-axis Parseval, off-conicity as a single Gram determinant,
-- and the fifteen octahedral binomials that put off-conicity back inside the
-- weight-free bracket-square layer
import Gtz.Design.ConicBinomialShadow

-- the six dual conics of the stress-free stratum, read JOINTLY: every linear
-- functional of the frame is an additive set function, and at the tree's landed
-- stress-free inhabitant no additive score separates the strict triples
import Gtz.Design.DualConicLinearBarrier

-- U(3,6): the off-conic formulation of stress-freeness, the exact rational
-- icosa approximant sample, and the mass-reading clearance functionals
-- positive exactly on the open line-free stratum
import Gtz.Design.LineFreeConicBridge

-- the K4 contraction-descent bricks: the rank-two Foster engine, Sylvester
-- lifts by completed squares, the deletion-contraction det normal forms, the
-- rank-two slack lemma, the contraction winner at edge 5, the endgame
-- vocabulary -- AND the kernel refutation of the max-conductance-edge
-- selection at an exact witness where the chart obligation stays intact
import Gtz.Design.KFourChartClosure

-- the K4 leverage refuter and the K4 tight locus: the max-leverage-edge
-- selection dies at an exact chart point, and the tie-freeness of the K4
-- direction chart is reduced to emptiness of one tight-but-not-strict locus
import Gtz.Design.KFourLeverageRefuter
-- The knife-band liveness layer: the canonical band inhabitant carries a
-- strict tree in kernel, the det-positive-not-definite witness is exact,
-- and the pencil-gate collapse shows a gated determinant argmax is the
-- bare existence statement and can never produce it.
import Gtz.Design.KFourBandLiveness
import Gtz.Design.KFourTightLocus

-- the K4 forced-edge law and the descent ladder it sits at the top of: the
-- chart gap in electrical coordinates, the necessary condition every strictly
-- dominating subset satisfies at each label it omits, the erase rung as an
-- equivalence at every level, and the rung-two pruning that is exact at the
-- residual band's canonical inhabitant
import Gtz.Design.KFourDescentLadder

-- and what the forced set can be: always a forest, hence always inside a spanning
-- tree, hence the forcing condition can never exclude every candidate -- forcing
-- prunes, it cannot decide and it cannot refute
import Gtz.Design.KFourForcedForest

-- the strong-stationarity index floor: feeding the block least-eigenvector
-- selection into strong chart stationarity DISSOLVES the compatibility
-- hypothesis instead of proving it, and multiplicity inside a block stops
-- mattering.  UNCONDITIONAL: at least FOUR active blocks at a crux, raising the
-- shipped floor of three; and an active block whose tight support has at least
-- two labels with its coordinate singles inside the finite row span.  At
-- exactly four active blocks some active block carries a coordinate vanishing
-- on its WHOLE tight eigenspace.  The five-floors and the flat-pair refutation
-- are CONDITIONAL on supplied tight-eigenvector data whose satisfiability this
-- module does not settle
import Gtz.Quantitative.StrongStationarityIndexFloor

-- the complement-kernel weld: whitening the full excess turns EVERY complement
-- test, at any omitted size and any rank, into the principal minors of one
-- inverse-metric Gram matrix, whose first rung is the already-landed full-base
-- pivot and is therefore free at a crux -- the residual selector is three edge
-- conditions plus one determinant.  ITS CLOSING EQUIVALENCE IS A RESTATEMENT
-- OF THE TARGET AND DISCHARGES NOTHING; what it buys is the change of
-- coordinates, not a reduction in the open content
import Gtz.Reduction.ComplementKernelWeld

-- the collar atlas kernel replay: the verified interval/graded/guarded box
-- checker for the rung-15 barycentric order-chart certificates, and the 120
-- replayed charts -- one decide per chart turns the adaptive coarsest cover
-- into the pointwise window sign package on the whole chart cube
import Gtz.Certificates.CollarChartReplay

-- the descent ladder, its supply, its blind spot, and the kernel that repairs
-- it: the three rung equivalences identify each rung of the pivot descent with
-- a nested principal minor of ONE inverse-full-excess Gram, with no rank-one
-- update anywhere (which matters, because at the tetrahedron the erased base is
-- singular and the update form does not exist); the cardinality-slack law
-- generalises the landed excess balance off the rank+1 base and measures the
-- descent supply; and the blind-spot theorem proves that a dominating subset
-- whose gap carries two independent probes has NO positive definite one-label
-- superset, so the descent cannot reach it while the kernel decides it anyway.
-- THE LADDER AND THE KERNEL ARE THE SAME COORDINATES ONLY ON THE CORANK <= 1
-- STRATUM; off it the kernel is complete and the descent is not.  Nothing here
-- discharges an obligation: the lattice is the same lattice.
import Gtz.Reduction.ComplementKernelRepairsDescent


-- the joint chart index floor: the two first-order fields of a chart
-- stationarity datum are the two coordinate blocks of ONE gradient, so both
-- stationarity laws are the single relation `sum_C mu_C . jointGradient_C = 0`
-- and the joint floor `|A| >= 1 + rank(J)` DOMINATES both one-block floors,
-- a coordinate projection being unable to raise a rank.  The Grassmannian
-- gradient is identified as a rank-one outer product, and the tangent identity
-- shows the first-order motion of a block value reads only the off-diagonal
-- corner.  MEASURED CAVEAT CARRIED IN THE AUDIT BLOCK: the floor is an
-- identity, not a bound, in the whole crux regime.
import Gtz.Quantitative.JointChartIndexFloor


-- the floor-atom span: the master identity
--   sum_l mu_l ((P u_l)_c)^2 = (value + t_c) / size
-- at every atom of every chart stationarity datum, off the landed sandwich and
-- the landed forced diagonal.  Its consequences: the leak identity as a
-- corollary rather than a measurement; the row law, which kills every projected
-- tight direction at an atom sitting on the landed weight floor; and the
-- closing theorem, that the projected tight directions of a datum in the OPEN
-- value window are never all collinear -- proved by an integrality argument,
-- with no geometry at all.
import Gtz.Quantitative.ChartFloorAtomSpan


-- the rank-three collinearity rigidity: in a PARALLEL-FREE rank-three design any
-- two distinct atoms determine ONE unit chart-fixed direction, and every
-- chart-fixed vector vanishing at both is a multiple of it.  Unconditional,
-- about designs alone, and NOT vacuous under the conjecture.  It is the socket
-- the floor-atom closing theorem needs, supplied from the design side where the
-- landed cross-product kit makes it elementary and no dimension count is used.
import Gtz.Quantitative.ZeroLeakCollinearClosure


-- the design-free value window: the design hypothesis carried by every shipped
-- value floor is REDUNDANT -- a stationarity datum is a chart point, and
-- `Gtz.chartPointHasDesign` realises every such point unconditionally -- so the
-- sharp floors -4/27 at (6,3) and -10/77 at (7,3) hold off the bare bundle plus
-- argmax.  With them the pointwise weight cap and its window, the cap's
-- equality case inhabited at a landed datum, and an exact witness showing the
-- STRICT dual bound is FALSE without a further hypothesis.
import Gtz.Quantitative.ChartStationaryDesignFreeWindow


-- the weight-aware clearance functional the stage-5 note of the U(3,6)
-- obligation asks for, built and TESTED: the minimum of the landed wall
-- clearance and a scaled minimum raw weight, positive on the open stratum and
-- relabelling-invariant, instantiated into the landed two-family split without
-- touching one lemma of it.  It removes the landed clearance refutations -- the
-- design behind all three falls below 3/8 at every weight scale at most 47 --
-- and the repaired region is inhabited by a landed design and STILL FALSE at
-- margin floor 1/4.  With it the sharp division-free collar in the weight
-- chart.  Buys back the rectangle's ground and nothing more.
import Gtz.Design.WeightAwareClearance
import Gtz.Design.DustWeightCollar
import Gtz.Design.PlaneMarginFloor
-- The universal needle of a weighted design.  A cap on the weights is a
-- floor on the FULL gap form at EVERY probe, division-free, with the
-- constant 1 - cap beating the per-triple 1 - 2*cap of the A1 residual.
-- The heavy-label audit lands here: every (6,3) design carries a weight
-- of at least 1/6, so the tenth-heavy narrowing of A1 is free.
import Gtz.Design.UniversalNeedle


-- THE (6,3) INDEX-LADDER SPINE: the chart argmax family is a filter of the
-- rank-subsets, so its cardinality is at most `size.choose rank` -- TWENTY at
-- (6,3), a ceiling nothing in the tree had ever recorded.  With the landed
-- unconditional floor of four the active count of a counterexample lies in a
-- window of SEVENTEEN VALUES, and excluding all seventeen IS the cell: the
-- ladder is a finite case analysis, not an open-ended climb.  Every open rung
-- is a NAMED HYPOTHESIS of a compiling theorem, never a `sorry`, and BOTH
-- routes through the file are proved EQUIVALENT to the cell, so the split is a
-- lossless reformulation that buys a countable residual and no mathematics.
import Gtz.Quantitative.SixThreeIndexLadderSpine


-- the zero-leak dependency: the global eigen-equation, which is zero leak,
-- forces a linear combination of the atoms to vanish -- one theorem, no case
-- analysis, at every support size and every rank, and consuming no part of the
-- first-order system.  With it the EQUIVALENCE that a design has a parallel
-- pair exactly when its projection form has a two-supported kernel vector,
-- which is what turns the support-two branch into a contradiction at a
-- counterexample.
import Gtz.Quantitative.ZeroLeakDependency


-- a dominating triple that no ladder rung can certify: a fully RATIONAL (6,3)
-- design on the three coordinate axes whose base triple dominates with a gap of
-- corank two, so the blind-spot theorem applies and every rung of the pivot
-- descent is vacuous there while the complement kernel decides it with no base
-- at all.  Rationality is not automatic -- at uniform weights none exists, six
-- not being a sum of two rational squares -- and it is what makes the
-- separation exhibitable rather than merely measured.
import Gtz.Reduction.LadderRungHasNoBase


-- THE SIGN OF AN ADMISSIBLE CHART STATIONARITY VALUE IS THE CELL.  Every
-- quantitative floor in the layer is trivially true at a nonnegative value, so
-- all of its content sits on the negative side -- and this proves that side is,
-- at (6,3), EQUIVALENT to the failure of the cell, and provably EMPTY at rank
-- two and at every size at most five.  A floor cannot be improved into a proof
-- of the cell without becoming a proof of the cell.  The sign law needs neither
-- first-order law, so the trap that the diagonal and commutation laws constrain
-- jointly does not touch it.
import Gtz.Quantitative.ChartStationaryValueSign


-- the four-active support-two block: at a (6,3) counterexample with exactly
-- four active blocks, EVERY unit least-eigenvector family has an ACTIVE block
-- of support exactly two.  Two landed theorems 274 lines apart in one file,
-- composed for the first time, and the composition is multiplicity-robust
-- because it quantifies over the family rather than choosing an eigenvector.
import Gtz.Quantitative.FourActiveSupportTwoBlock


-- the chart weight box: what the pointwise weight cap buys.  The box and its
-- diameter, the equality case characterising when the cap is attained, the
-- quantitative deformation of the landed floor rigidity -- every weight within
-- (size-1)(value + 1/size) of uniform, with the shipped endpoint theorem as its
-- zero-radius case -- and the crux corollaries.  The cap and the floor are the
-- two faces of one statement under the simplex, so the SUMMED consequence is
-- exactly the shipped bound; what is new is that the bound is POINTWISE.
import Gtz.Quantitative.ChartWeightBox


-- the design-free floor at its widest scope, and its non-vacuity: the
-- Cauchy-Binet floor design-free at EVERY cell without a rank hypothesis --
-- weaker than the combined floor wherever both apply, but the comparison
-- carries `0 < rank` and `rank <= size` and this does not, so its only content
-- is scope -- together with the two witnesses that make the whole design-free
-- layer's antecedent inhabited rather than merely unrefuted.
import Gtz.Quantitative.DesignFreeFloorScope


-- the zero-leak branch, closed at rank three: a zero-leak tight direction is
-- supported at two distinct atoms, its support sits on the weight floor, the
-- row law then kills every projected tight direction there, the rank-three
-- rigidity makes them all multiples of one normal, and the collinearity theorem
-- forbids that.  No case split on the support size anywhere.  ** BUT ITS
-- HYPOTHESIS BUNDLE HAS NO EXHIBITED INHABITANT AT ANY CELL: the one landed
-- negative-value (6,3) datum sits on the excluded endpoint by an exact
-- equality, so the crux corollary is vacuous if the conjecture holds. **
import Gtz.Quantitative.ZeroLeakClosure


-- the captured rank floor: at negative value NEITHER captured corner of a
-- stationary assembly has range dimension at most one.  The complement corner
-- dies by a Rayleigh estimate -- constant diagonal caps each coordinate mass,
-- per-block Cauchy-Schwarz caps each scaled overlap by rank/size, and the
-- multiplier average contradicts the corner's trace whenever
-- rank * size <= (size - 1)^2 -- needing NO multiplier positivity and no
-- window strictness, so it reaches every multiplier support.  The primal
-- corner transports rank one into collinearity of the positively weighted
-- projected tight directions and fires the landed closing theorem.  Together
-- the corners put every (6,3) crux assembly at rank at least four.
import Gtz.Quantitative.CapturedRankFloor


-- the assembly rank floor: the two captured corners live inside the assembly's
-- range and meet trivially, so with both corners past rank one every (6,3)
-- crux assembly has range dimension at least four -- at every active count,
-- with no positivity hypothesis.  At exactly four active blocks the floor
-- saturates: all four multipliers are positive, the four tight directions are
-- independent, and the corner ranks pinch to exactly (2,2) -- the four-active
-- coefficient projection has trace two, with positivity DERIVED.
import Gtz.Quantitative.AssemblyRankFloor


-- the four-active coefficient projection: the multiplier-weighted tight
-- columns of an exactly-four argmax family have Gram equal to the assembly
-- and admit a left inverse, and the chart descends to a coefficient matrix
-- with P B = B M, symmetric, idempotent, of trace two -- the complete
-- algebraic interface under the four-active leaf census, with multiplier
-- positivity and the (2,2) captured ranks drawn from the landed rank floor.
import Gtz.Quantitative.FourActiveCoefficientProjection


-- the assembly rank split: the reusable additivity rank Xi = rank(P Xi) +
-- rank((1-P) Xi), the two corner caps at three, the survivor list (4,2,2),
-- (5,2,3), (5,3,2), (6,3,3), the captured trace window [1/54, 1/6), the
-- shifted-weight window [0, 1), and the three-rung rank spine that is
-- equivalent to the cell.
import Gtz.Quantitative.AssemblyRankSplit


-- reindexing invariance of the least Rayleigh value: a permutation of the
-- index set is a bijection of nonzero probes preserving quadratic form and
-- norm, so lambdaMinMat is invariant under permutation submatrices, and the
-- least eigenvalue of a principal block depends only on the SET of selected
-- indices, never on the enumeration cutting the block.  The two analytic
-- bricks under the relabelling equivariance of the chart objective.
import Gtz.LinAlg.LambdaMinReindex


-- relabelling equivariance of the chart objective at the configuration
-- level: permuting the atoms conjugates the gap, moves every block value
-- along C |-> C.map sigma, and fixes the objective -- the candidate family
-- is permutation-stable and the sup does not move.  The chart-point and
-- crux transports that reduce any active family to its orbit representative
-- consume exactly these three theorems.
import Gtz.Reduction.ChartRelabel


-- the crux relabelling action: every field of a (6,3) crux transports along
-- an atom permutation -- the projection conjugates, the chart objective does
-- not move, the minimiser field survives verbatim, the design-side fields
-- ride the landed domination equivariance -- and the argmax family of the
-- relabelled crux is the inverse-image family with the SAME CARDINALITY.
-- Every statement proved at an orbit representative of an active family now
-- transports to the whole orbit; the four-active census fires at fifteen
-- representatives instead of every covering family.
import Gtz.Quantitative.CruxRelabel


-- the four-block cover budget: four card-three blocks carry twelve incidence
-- slots over six atoms, so under covering exactly six units of multiplicity
-- are forced above the floor of one, and some atom is doubly covered.  The
-- enumeration pre-filters of the four-active orbit classifier.
import Gtz.Quantitative.FourFamilyCoverBudget


-- the seven multiplicity profiles: a covering four-family's cover counts
-- take values in [1,4], partition the six atoms into four count classes, and
-- weigh the twelve incidence slots -- so the profile (#4s, #3s, #2s, #1s) is
-- one of exactly seven tuples.  The outer case split of the four-active
-- orbit census.
import Gtz.Quantitative.FourFamilyCoverProfiles


-- the quadruple-atom door: a cover count of four puts the atom in all four
-- blocks, and a card-three block through two named atoms is those two plus a
-- third -- the edge-pencil normal form behind the three profile doors that
-- carry a quadruply-covered atom.
import Gtz.Quantitative.QuadrupleAtomDoor


-- the pencil-door reduction, COMPLETE: two quadruply-covered atoms force the
-- family into the edge pencil (four pairwise-distinct thirds exhaust the four
-- atoms off the edge), and the explicit pair permutation carries any such
-- family onto the canonical pencil at the edge {0,1}.  The first census door
-- closed end to end: normal form, witness permutation, canonical transport.
import Gtz.Quantitative.PencilDoorReduction


-- the hub normal form: a single quadruply-covered hub sits in every block, so
-- erasing it turns the family into four pairwise-distinct edges on the five
-- off-hub atoms — the family is the image of that edge set under insertion of
-- the hub, off-hub cover counts become edge degrees, covering makes the edges
-- span the off-hub atoms, and a singleton quadruple class caps every off-hub
-- degree at three.  The single-hub profile doors are now 4-edge graphs on
-- five vertices, the object the graph classification consumes.
import Gtz.Quantitative.HubFamilyNormalForm


-- the chair-door reduction, COMPLETE: at profile (1,1,1,3) the erased edge
-- graph is forced into the chair — the triple atom (apex) and double atom
-- (wrist) share an edge or two blocks collide, the apex carries two leaf
-- edges, the wrist one tail edge — and the six pinned atoms assemble an
-- explicit permutation carrying the family onto the canonical chair
-- {{0,1,2},{0,1,3},{0,1,4},{0,2,5}}.  Second census door closed end to end;
-- the count inversions and pair-extraction bricks are shared by the
-- remaining doors.
import Gtz.Quantitative.ChairDoorReduction


-- the path-and-triangle door, COMPLETE: at profile (1,0,3,2) the two single
-- atoms either share their sole edge (the remaining three edges are then
-- card-two subsets of the three double atoms: the TRIANGLE plus pendant
-- edge) or hang off two distinct double atoms whose remaining slots thread
-- through the third (the FIVE-PATH).  The 16-branch leaf dispatcher
-- renormalizes the family around the leaves with counts carried verbatim,
-- and explicit permutations land both shapes on their canonical
-- representatives.  The quadruple-atom half of the census is complete:
-- doors (2,0,0,4), (1,1,1,3), (1,0,3,2) all closed.
import Gtz.Quantitative.PathTriangleDoorReduction


-- the quadruple-door dispatch: a card-four crux family names four distinct
-- covering triples, the profile census fires, and the three closed
-- quadruple doors compose with the crux relabelling transport — every
-- card-four crux either relabels to a crux whose argmax family IS one of
-- the four canonical quadruple representatives (pencil, chair, five-path,
-- triangle-plus-edge) or realizes one of the four quadruple-free profiles,
-- the exact interface the remaining census doors consume.
import Gtz.Quantitative.QuadDoorDispatch


-- the three-triple door, COMPLETE: at profile (0,3,0,3) each triply-covered
-- atom misses exactly one block — coinciding misses collide two all-triple
-- blocks — so the misses biject with the three mixed blocks: one block holds
-- all three triple atoms and each mixed block is a triple pair completed by
-- its own single atom.  An explicit permutation lands the family on
-- {{0,1,2},{1,2,5},{0,2,4},{0,1,3}}.  First quadruple-free door closed.
import Gtz.Quantitative.ThreeTripleDoorReduction


-- the all-double door, COMPLETE: at profile (0,0,6,0) the dual multigraph on
-- the four blocks is three-regular with six edges, so the family is the
-- simple K4 — atoms biject with block pairs, the TETRAHEDRON M(K4) — or a
-- doubled edge with its forced complementary double, the DOUBLE-DOUBLE.
-- The first block's three atoms each name one companion block: injective
-- assignment gives the tetrahedron, a repeated target the double-double, a
-- triple target collides two blocks.  Explicit permutations land the shapes
-- on {{0,1,2},{0,3,4},{1,3,5},{2,4,5}} and {{0,1,2},{0,1,3},{2,4,5},{3,4,5}}.
import Gtz.Quantitative.AllDoubleDoorReduction


-- the two-two-two door, COMPLETE: at profile (0,2,2,2) the two triple atoms
-- miss one block each.  A shared miss gives the TRIDENT (three blocks
-- through the triple pair, the miss block pairing the doubles with the
-- leftover).  Split misses sort by where the two pair-completing atoms
-- land: the ZIGZAG, the TWIN-PAIRS, the HOOK, and the NESTED shape.  All
-- five relabel onto explicit canonicals; twelve of the fifteen census
-- representatives are pinned.
import Gtz.Quantitative.TwoTwoTwoDoorReduction


-- the pendant door, COMPLETE — and with it THE WHOLE CENSUS: at profile
-- (0,1,4,1) the single atom either sits in the triple atom's miss block
-- (the DOUBLE-PATH: the four doubles chain end-to-end through the thread
-- blocks) or completes a thread block beside a partner double, which
-- either avoids the miss block (the PENDANT-SPLIT) or sits in it (the
-- PENDANT-FORK).  All fifteen representatives of covering four-families
-- of triples on six atoms are now pinned by explicit permutations.
import Gtz.Quantitative.PendantDoorReduction


-- the fifteen-family dispatch: the census wired end to end.  Every crux
-- whose argmax family has four blocks relabels to a crux whose argmax
-- family IS one of the fifteen canonical covering four-families — the
-- quadruple doors via the quad dispatch, the quadruple-free profiles via
-- their door capstones and the relabelling transport.  The rung-4
-- classifier is complete; the leaf-exit wave has fifteen concrete targets.
import Gtz.Quantitative.FifteenFamilyDispatch

-- ============================================================
-- THE WAVE: the rung-4 leaf-exit stack, ported from the verified
-- Codex scratch campaign (backup 2026-08-11) onto today's tree.
-- Fifty modules: the support-layer row-span aggregator, the
-- stationarity dichotomy driver (full support or pair support with a
-- three-row cancellation), the shared-edge and orbit-aligned spectral
-- exits, and the conditional family kills the fifteen-family
-- classifier feeds.  Superseded scratch layers were dropped for their
-- landed tree twins (FourActiveCoefficientProjection, CapturedRankFloor,
-- StrongStationarityIndexFloor); three files are slimmed to their
-- non-superseded remainder.
-- ============================================================
import Gtz.Wave.AdmissiblePairGraph
import Gtz.Wave.DesignConsolidationLane
import Gtz.Wave.QuarterSlackGraph
import Gtz.Wave.SignBlindCeiling
import Gtz.Wave.TypeNineAlignedOperatorExit
import Gtz.Wave.Index46CFreeExit
import Gtz.Wave.FourRowCoefficientProjection
import Gtz.Wave.RankOneCapturedRangeFloor
import Gtz.Wave.RankOneCaptureBridge
import Gtz.Wave.CapturedRankTraceGap
import Gtz.Wave.CapturedAmbientTraceGap
import Gtz.Wave.ThreeRowCapturedDichotomy
import Gtz.Wave.StationaryPositiveSupport
import Gtz.Wave.CanonicalSharedEdgeClosure
import Gtz.Wave.PrivateMultiplierFloor
import Gtz.Wave.StationaryFinThreeReindex
import Gtz.Wave.PositiveSupportTwoBlockExit
import Gtz.Wave.ThreeBlockStationaryClosure
import Gtz.Wave.GtzEFourRowSpan
import Gtz.Wave.SharedEdgeSpectralSeparation
import Gtz.Wave.ZeroLeakPair
import Gtz.Wave.GlobalZeroLeakFloor
import Gtz.Wave.SharedEdgeAmbientWrapper
import Gtz.Wave.ComplementCrossCruxExit
import Gtz.Wave.SupportThreeNonzero
import Gtz.Wave.PosDefFourActiveExit
import Gtz.Wave.ThreeRowAmbientWrapper
import Gtz.Wave.SupportThreePositiveCollapse
import Gtz.Wave.SharedEdgePathSpectrum
import Gtz.Wave.SharedEdgeSpectralTraceGap
import Gtz.Wave.ZeroFullTwoPositiveTraceGap
import Gtz.Wave.FourActiveSpine
import Gtz.Wave.FourActivePositiveMultipliers
import Gtz.Wave.ComplementRankOneCapture
import Gtz.Wave.FourActiveRankSplit
import Gtz.Wave.PositiveRowSpanRankFloor
import Gtz.Wave.ActiveBlockKernelPromotion
import Gtz.Wave.OrbitFourCoefficientBridge
import Gtz.Wave.SupportTypeEightTraceFloor
import Gtz.Wave.TypeEightProjectionTraceFloor
import Gtz.Wave.TypeNineAlignedOrthogonalExit
import Gtz.Wave.OrbitFourAlignedSimilarity
import Gtz.Wave.OrbitFourAlignedFrame
import Gtz.Wave.OrbitFourAlignedSelfAdjoint
import Gtz.Wave.OrbitFourAlignedFullRankExit
import Gtz.Wave.ActiveKernelExchange
import Gtz.Wave.OrbitFourAlignedExchange
import Gtz.Wave.OrbitFourAlignedZeroDetExit
import Gtz.Wave.OrbitFourTypeNineSupportExit
import Gtz.Wave.FourFamilyTypeEightExit
import Gtz.Wave.Index46CruxExit
import Gtz.Wave.Index46EndpointTrace
import Gtz.Wave.CriticalBridge
import Gtz.Wave.Index46SupportExit
import Gtz.Wave.SupportProfileCombinatorics
import Gtz.Wave.CrossSupportedTightExit
import Gtz.Wave.PencilFamilyClosure
import Gtz.Wave.ChairFamilyClosure
import Gtz.Wave.TridentFamilyClosure
import Gtz.Wave.FivePathFamilyClosure
import Gtz.Wave.ThreeTripleFamilyClosure
import Gtz.Wave.DualityMonotone
import Gtz.Wave.DualityWeightBound
import Gtz.Wave.GapDeterminantWindow
import Gtz.Wave.DualityScalarCeiling
import Gtz.Wave.DoubleDoubleFamilyClosure
import Gtz.Wave.ZigzagFamilyClosure
import Gtz.Wave.TwinPairsFamilyClosure
import Gtz.Wave.HookFamilyClosure
import Gtz.Wave.DoublePathFamilyClosure
import Gtz.Wave.IsolatedRowProjectionKill
import Gtz.Wave.KernelDependencyParallelPair
import Gtz.Wave.ResidualRowSpanHarvest
import Gtz.Wave.FullRowCrossVanishing
import Gtz.Wave.FullRowTriangleKill
import Gtz.Wave.TetrahedronFamilyClosure
import Gtz.Wave.WeightedColumnSupportBridge
import Gtz.Wave.WeightedHalfPlane
import Gtz.Wave.TriangleEdgeFamilyClosure
import Gtz.Wave.PendantForkFamilyClosure
import Gtz.Wave.PendantSplitFamilyClosure
import Gtz.Wave.StationaryRelabelTransport
import Gtz.Wave.NestedFamilyClosure
import Gtz.Wave.RungFourCapstone
import Gtz.Wave.RungFourIndexFloor

-- the support-minimal stationary multiplier: sliding along a relation among
-- the positive-support constraint columns q_C q_C^T keeps the assembly
-- literally unchanged, and the trace budget forces both signs, so every
-- datum reduces to one with linearly independent positive constraint columns.
import Gtz.Wave.AssemblyMinimalSupport

-- the support cap: positive tight directions span exactly the assembly's
-- range, the constraint columns live in the symmetrised pair span of a
-- basis of that range, and independence caps the positive support at
-- r(r+1)/2 -- ten, fifteen or twenty-one blocks along the rank survivors.
import Gtz.Wave.AssemblySupportCap

-- the residual-row cancellation, freed from the four-count: the engine of
-- the fifteen kills consumed its active count in one cardinality clause
-- only, and the count-free restatement is the working interface of the
-- rank-four generalization.
import Gtz.Wave.ResidualRowCancellation

-- the tight-direction basis: the exact span law hands every stationary
-- datum a labelled basis of range Xi drawn from the positive support, the
-- carrier of the campaign's coefficient coordinates.
import Gtz.Wave.AssemblyBasisSelection

-- the basis columns: the labelled basis as a size x r matrix with column
-- space equal to range Xi, full column rank, a matrix left inverse, and
-- the absorption identity B (L X) = X on column spaces inside col B --
-- the engine of the coefficient H-form.
import Gtz.Wave.AssemblyBasisColumns

-- the coefficient H-form: with B the labelled basis columns and L a left
-- inverse, M = L P B and H = L Xi L^T satisfy P B = B M, M^2 = M,
-- B H B^T = Xi and H^T = H at every active count -- the repair of the
-- four-active identification B B^T = Xi.
import Gtz.Wave.AssemblyCoefficientForm

-- the coefficient laws: the coordinate Gram is positive semidefinite by
-- congruence and has trivial kernel by the rank chain, and the exchange
-- law M H = H M^T is the chart commutation in coefficient coordinates.
import Gtz.Wave.AssemblyCoefficientLaws

-- the coefficient trace: tr (L P B) = rank (P Xi), because M represents
-- the chart restricted to range Xi and an idempotent's trace is its rank.
import Gtz.Wave.AssemblyCoefficientTrace

-- the enumerated basis: the finset basis becomes an injective Fin r family
-- of positive labels, with r literally the assembly rank, so the
-- coefficient layer applies with no cast at the call site.
import Gtz.Wave.AssemblyBasisEnumeration

-- the rank-four normal form: a support-minimal multiplier, four positive
-- basis labels, and the coefficient coordinates L, M, H with every landed
-- law and tr M = 2 -- the single interface of the first rank rung.
import Gtz.Wave.RankFourNormalForm

-- the coordinate dictionary: every positive tight direction reconstructs
-- through the basis, q = B (L q), so an extra positive label is a circuit
-- over the basis rather than free data.
import Gtz.Wave.AssemblyCoordinates

-- the circuit equations: at every atom outside a positive label's block
-- the coefficient combination of the basis directions vanishes -- the
-- linear system the rank-four census solves against the basis supports.
import Gtz.Wave.AssemblyCircuitEquations

-- the datum support dichotomy: the ambient support of every active datum
-- direction has exactly two or three atoms -- the sign engine on the block
-- submatrix, reconstituted from the coordinatewise tight equation.
import Gtz.Wave.DatumSupportDichotomy

-- the basis coverage law: the constant diagonal forces every atom into the
-- datum tight support of a positive label, and the reconstruction pushes
-- the coverage onto the basis supports.
import Gtz.Wave.AssemblyBasisCoverage

-- the rank relabelling transport: a permutation conjugation keeps the
-- assembly rank, the datum supports and the positive support transport as
-- images -- the bridge the census dispatch composes with the normal form.
import Gtz.Wave.RankFourRelabelTransport

-- the support-quadruple census: the mass count forces the trichotomy --
-- a card-two support, or a private atom, or exact double coverage -- and
-- the dispatch hands each rank-four datum to its kill group.
import Gtz.Wave.SupportQuadrupleCensus

-- the private-atom coefficient geometry: the circuit kill at the private
-- slot, the diagonal pin M_ss = value + weight, and the leak dictionary --
-- all at the abstract positive-support datum, no argmax quantification.
import Gtz.Wave.PrivateAtomGeometry

-- the coefficient projection window and the Gram sum: M H and H - M H are
-- positive semidefinite, and H is the multiplier sum of coefficient atoms.
import Gtz.Wave.CoefficientProjectionWindow

-- the Gram localization at a private atom: the private slot's Gram row
-- reads only the labels that carry the private atom.
import Gtz.Wave.PrivateAtomGramLocalization

-- the capture form B (M H) B^T = P Xi, and the private diagonal reading
-- of every conjugated form through the single surviving coordinate.
import Gtz.Wave.CoefficientCaptureForm

-- the all-private kill: four private atoms exhaust the trace budget --
-- the four diagonal pins force value >= 1/4 against the negative value.
import Gtz.Wave.AllPrivateSlotsKill

-- the private slot extraction: a multiplicity-one atom yields its private
-- slot with the block membership and the vanishing of the other columns.
import Gtz.Wave.PrivateSlotExtraction

-- the pinned dispatch: branch two of the census carries its diagonal pin,
-- the Gram diagonal is positive, and the private square law reads 1/size.
import Gtz.Wave.PinnedSupportDispatch

-- the capture tightness: (M H)_ss = (value + weight) H_ss at each private
-- atom, and a zero diagonal entry of a PSD matrix kills its column.
import Gtz.Wave.PrivateAtomCaptureTightness

-- the two-carrier dictionary: the conjugated diagonal at a shared atom
-- collapses to the four core entries on the two carrier slots.
import Gtz.Wave.TwoCarrierDictionary

-- the off-block column identity: with a fully private slot, the projected
-- off-block column splits into the shifted-weight part and the private
-- part, and the left inverse reads the diagonal coefficient.
import Gtz.Wave.OffBlockColumnIdentity

-- the conjugation trace transfer: a kernel-free intertwiner Q A = D Q
-- forces trace A = trace D.
import Gtz.Wave.ConjugationTraceTransfer

-- the fully-private-block kill: a private block exhausts the trace budget
-- through the off-corner intertwiner and the diagonal pin.
import Gtz.Wave.FullyPrivateBlockKill

-- the all-private-support kill: the census clause with one fully private
-- support assembles the enumerations and dies against the trace budget.
import Gtz.Wave.AllPrivateSupportKill

-- the private-support split: full privacy or a shared atom.
import Gtz.Wave.PrivateSupportSplit

-- the capture symmetry: the exchange law makes M H symmetric.
import Gtz.Wave.CaptureSymmetry

-- the carried row reading: the pointwise coefficient law at a block atom,
-- and its two-carrier collapse.
import Gtz.Wave.CarriedRowReading

-- the dense eigenpair trace: two independent eigenvectors read the trace
-- of a two-by-two matrix, and a shared support supplies them.
import Gtz.Wave.DenseEigenpairTrace

-- the shared-support pair trace: two slots on one shared support read
-- their diagonal sum as two shifted weights.
import Gtz.Wave.SharedSupportPairTrace

-- the two-shared-pair kill: two shared supports exhaust the trace budget.
import Gtz.Wave.TwoSharedPairKill

-- the coefficient corner window: corner minors under a diagonal Gram.
import Gtz.Wave.CoefficientCornerWindow

-- the corner characteristic: an eigen atom prices the corner determinant,
-- and the complement minor caps it at the shifted weight.
import Gtz.Wave.CornerCharacteristic

-- the complete-pair kill: six pair atoms exhaust the corner budget.
import Gtz.Wave.CompletePairKill

-- the corner trace bounds: one eigen atom caps the corner trace, and two
-- independent eigen atoms read it exactly.
import Gtz.Wave.CornerTraceBounds

-- the cycle kill: one independent double on a four-cycle exhausts the
-- trace budget under a diagonal Gram.
import Gtz.Wave.CycleQuadKill

-- the diagonal Gram supply: a basis-only positive set makes the Gram
-- core the diagonal of the basis weights.
import Gtz.Wave.DiagonalGramSupply

-- the triple-pair sector kill: three atoms on one pair force two shared
-- supports on the six-atom shape, and the sector dies.
import Gtz.Wave.TriplePairSectorKill

-- the carrier-pair extraction: a multiplicity-two atom yields its dense
-- carrier pair.
import Gtz.Wave.CarrierPairExtraction

-- the chart block ceiling: every block value sits below the objective,
-- with no minimality input.
import Gtz.Wave.ChartBlockCeiling

-- the ceiling margin kill: a block that dominates a margin above the
-- objective kills the chart point.
import Gtz.Wave.CeilingMarginKill

-- the ambient ceiling toolbox: the sparse lift calculus, the ambient
-- margin kill, the domination kills, the explicit-triple interface, and
-- the parallel combination layer.
import Gtz.Wave.AmbientCeilingToolbox

-- the parallel concentration layer: the both-parallel dichotomy at the
-- C4 shape — the dependent concentrations die on the left inverse, and
-- the independent concentrations export the scaled coordinate singles.
import Gtz.Wave.ParallelConcentrationLayer

-- the gap row dictionary: eigen rows in entry form, the range
-- invariance, the span bridge, the collapse calculus with the evaluated
-- reads, the row squares, and the pair-plane column reads.
import Gtz.Wave.GapRowDictionary

-- the dense share dichotomy: the multigraph dispatch of the dense branch
-- — the K4 profile or two disjoint doubled pairs, with the degree law,
-- the full-share kill, and the routed dense-branch closure.
import Gtz.Wave.DenseShareDichotomy

-- the doubled-pair closure: the full-share omega, the exact split, the
-- cycle normalization, the atom labeling, the support enumeration, and
-- the oriented routed closure of the dense branch.
import Gtz.Wave.DoubledPairClosure

-- the rank-four rung assembly: the frame, the five named closures, the
-- branch discharges, the K4 labeling, and the rung modulo the closures.
import Gtz.Wave.RankFourRungAssembly

-- the support-two closure supply: the pair extraction, the pair row laws,
-- the multiplied identities, and the label energy calculus with the
-- energy floor -value <= sum w q^2.
import Gtz.Wave.SupportTwoClosure

-- the coefficient engine core: the idempotency products, the
-- division-free pricing, the doubled-pair dichotomy, e2 = 1, the master
-- identities, the vertex equations, the exchange entries, and the
-- datum-level bridges.
import Gtz.Wave.CoefficientEngineCore

-- the pencil null-form layer: the scalar null-form law, the pair pencil
-- identity, the pencil corner inequality, the doubled-pair eigenpair
-- laws, and the frame lifts.
import Gtz.Wave.PencilNullFormLayer

-- the cycle independent closure layers: the share vocabulary, the
-- double-trace kill, the pair kernel vector, the equal-squares law, the
-- kernel invariance, and the projected-kernel kill.
import Gtz.Wave.CycleIndependentClosure

-- the support-two Rayleigh kill: the pair reading calculus, the
-- trace-Rayleigh bound, the capture caps, the arithmetic squeeze, the
-- private-pair kill, and the closure bridge.
import Gtz.Wave.SupportTwoRayleighKill

-- the Gram exchange layer: the direction Gram, the second exchange law
-- Gamma M = M^T Gamma M, the two positivity laws, the diagonal and
-- support reads, the energy window, the minors, and the trace window.
import Gtz.Wave.GramExchangeLayer

-- the K4 edge coordinates: the third-slot exclusion, the off-carrier
-- vanish, the edge distinctness, the corner reads, the Gram edge
-- entries, the unit norm in edge coordinates, and the four-term
-- expansions of the exchange symmetry.
import Gtz.Wave.KFourEdgeCoordinates

-- the both-parallel kernel rigidity: the pair kernel annihilation, the
-- left-inverse pullback, the division-free collapse, the projected
-- kernel reads, the twin weights, and the equal pair diagonal.
import Gtz.Wave.BothParallelKernelRigidity

-- the both-parallel trichotomy: the span decomposition, the pair
-- dichotomy, the counting kill, the pair refusal, the parallel
-- promotion, the circuit laws, and the all-heavy gap floor.
import Gtz.Wave.BothParallelTrichotomy

-- the both-parallel diagonal core: the unit atom collapse, the class
-- separation, the effective multipliers, the diagonal-core identity,
-- the entry reads, the zero cross entry, and the commutation pricing.
import Gtz.Wave.BothParallelDiagonalCore
-- The collapse supply: the row-square masses of the diagonal core.
import Gtz.Wave.BothParallelCollapseSupply
-- The finale supply: the decomposition readers, the circuit class, the
-- five-class core, the six-atom sums, the per-triple Schur test, and
-- the four-triple finale.
import Gtz.Wave.BothParallelEffectiveEntries
import Gtz.Wave.BothParallelSchurFinale
-- The branch-one kill and the discharge: closure five modulo the cross
-- pin and the circuit closure.
import Gtz.Wave.BothParallelDiagonalKill
import Gtz.Wave.BothParallelDischarge
-- The circuit kill: the scalar certificate chain and the datum module
-- that discharge the circuit obligation of closure five.
import Gtz.Wave.BothParallelCircuitCore
import Gtz.Wave.BothParallelCircuitKill

-- The cross pin: the staged scalar certificate that pins the gap entry
-- of the two single atoms to zero at the all-parallel C4 datum.
import Gtz.Wave.BothParallelCrossPinCore

-- The cross-pin datum bridge: the folds, the entry readers, the branch
-- dichotomy, and closure five without hypotheses.
import Gtz.Wave.BothParallelCrossPin

-- the shared-pair outer reduction: the row reads, the entry
-- Cauchy-Schwarz, the gap floor, the singleton kill, the same-pair
-- kill, the narrowing window, and the refined closure-one bridge.
import Gtz.Wave.SharedPairOuterReduction

-- the rank-five normal form: the support-minimal reduction, the
-- five-label basis, the coefficient coordinates, the H-form, the
-- exchange law, and the captured-trace disjunction tr M = 2 or 3.
import Gtz.Wave.RankFiveNormalForm

-- the support-quintuple census: the independence cap, the fully
-- private kill, the quintuple trichotomy with the heavy atom, and
-- the pinned dispatch of the rank-five rung.
import Gtz.Wave.SupportQuintupleCensus

-- the rank-five rung assembly: the frame, the three named closures,
-- the inline fully-private discharge, and the rung modulo the
-- closures.
import Gtz.Wave.RankFiveRungAssembly

-- the rank-five closure supply: the shared-block cap at the two
-- rungs, the private-pair kill, the same-pair kill, and the
-- outer-sharer bridge of closure one.
import Gtz.Wave.RankFiveClosureSupply

-- the rank-five dense structure: the support-block identity, the
-- heavy-atom carrier triple, and the doubled-cover law.
import Gtz.Wave.RankFiveDenseStructure

-- the shared-pair capture narrowing: the positive entry Cauchy-Schwarz,
-- the complement conjugation, the sign law, the squeeze supply, the
-- zero propagation, and the positive closure-one bridge.
import Gtz.Wave.SharedPairCaptureNarrowing

-- the pair wedge calculus: the kernel row laws, the sharer wedge laws,
-- the wedge energy window, the aligned-wedge kill, and the wedge
-- closure-one bridge.
import Gtz.Wave.PairWedgeCalculus

-- the pair coupling calculus: the split diagonals, the separated
-- sharer laws, the aligned annihilation, the third-diagonal pricing,
-- the protrusion law, the kernel read, and the wedge energy demand.
import Gtz.Wave.PairCouplingCalculus

-- the cycle seam reduction: the share calculus, the corner trace law,
-- the parallel weight pin, the pattern transport, the seam
-- certificate, and the closure-four discharge.
import Gtz.Wave.CycleSeamReduction

-- the K4 certificate reduction: the edge extraction from the unit
-- pair shares, the support identification, and the closure-three
-- discharge at the identity slot pattern.
import Gtz.Wave.KFourCertificateReduction

-- the certificate corner backbone: the corner product law, the pair
-- trace and det laws, the corner det sum, the two excess balances,
-- the uncarried solves, and the Gamma factorization with the two
-- positive semidefinite laws.
import Gtz.Wave.CertificateCornerBackbone

-- the shared-private certificate reduction: the generic kill target
-- over the basis count, the captured-diagonal boundary laws, the
-- strict weight floor, and the three bridges that discharge the
-- shared-private closures of ranks four, five, and six.
import Gtz.Wave.SharedPrivateCertificateReduction

-- the complement-trace calculus: the leak calculus of a corner read,
-- the masked trace floor, the carrier cap, the pin-set budget, the
-- interior kills at trace two and trace three, the boundary upgrade
-- at a zero captured diagonal, and the diagonal-Gram interior
-- discharge of the shared-private kill target.
import Gtz.Wave.SharedPrivateComplementTrace

-- the shared-private strata dispatch: the two-carrier corner cap, the
-- refined three-class budget, the trace-split kill that makes every
-- trace-three datum interior, the refined diagonal-Gram discharge,
-- the three named residues, and the strata dispatch with the three
-- rung compositions.
import Gtz.Wave.SharedPrivateStrataDispatch

-- the kernel-residue decomposition: the column Gram exchange law, the
-- projection split into the frame part plus a kernel residue with the
-- six laws, and the datum residue with the boundary heavy floor.
import Gtz.Wave.SharedPrivateKernelResidue

-- the shared-private kernel Gram: the split energies of a read against
-- the coefficient idempotent, the cross laws, the kernel-free Gram
-- bound, the trace floor of a fixed family, the read frame package
-- with the boundary kernel law, and the disjoint-family kill.
import Gtz.Wave.SharedPrivateKernelGram

-- the shared-private boundary dispatch: the boundary carrier cap, the
-- four-class budget, the pin-boundary count law, the multiplicity
-- arithmetic that puts the basis count above three, the rank-four
-- rigidity, the private-slot independence kill, the pin-complement
-- law, and the two narrowed boundary residues.
import Gtz.Wave.SharedPrivateBoundaryDispatch

-- the kernel-minor budget: the minor calculus of a symmetric idempotent,
-- the singular corner at kernel trace two, the corner minor identity at
-- carriers of one, two and three slots, the kernel-minor kill, the
-- deficit profile at basis count five, and the two deficit residues with
-- the extras fold.
import Gtz.Wave.SharedPrivateKernelMinor

-- the kernel factorization: the trace-zero law, the rank-two split of a
-- trace-two symmetric idempotent, the width-free corner minor identity,
-- the width-free kernel-minor kill, the datum kill on the whole
-- kernel-trace-two stratum, the complementary support law, and the
-- sharper deficit dispatch.
import Gtz.Wave.SharedPrivateKernelFactor

-- the spectral split: the rank-one action, the orthonormal rank-one sum
-- of a symmetric idempotent at every natural trace, the carrier energy
-- matrix with its trace and its eigenvalue law, and the split at the
-- shared-private datum at every kernel gap.
import Gtz.Wave.SharedPrivateSpectralSplit

-- the read intertwiner: the read matrix of a diagonal-Gram datum, the
-- intertwiner law between the slot projection and the chart, the read
-- weight matrix with its unit trace and its commutation, the faithful
-- assembly at basis count six with the interior window, and the two
-- interior deficit residues.
import Gtz.Wave.SharedPrivateReadIntertwiner

-- the circuit geometry: the coefficient frame of a positive label, the
-- parallel criterion, the pin privacy law, the outside proportion law,
-- the pair kill at the pin block, and the split of the circuit residue
-- into the pair circuits and the wide circuits.
import Gtz.Wave.SharedPrivateCircuitGeometry

-- the capture leak: the commuting sandwich read atom by atom, the leak
-- law of every chart stationary datum with its off-block witness, the
-- cross leak law of one atom pair, the per-label capture energy, the
-- slot form at a diagonal Gram core with the missing-slot law and the
-- slot mass lattice, the pair circuit geometry, and the two narrowed
-- residues with the dispatch.
import Gtz.Wave.SharedPrivateCaptureLeak

-- the shared-private boundary complement: the carrier cap of the
-- rank-four rigidity, the rank-four minor kill at shared slot pairs,
-- the partition law of a disjoint support pair, the complement slot,
-- and the narrowed rank-four residue with the four dispatches.
import Gtz.Wave.SharedPrivateBoundaryComplement

-- the shared-private Gram commutation: the kernel invariance of the
-- read Gram, the all-boundary kill through the span law, and the
-- boundary propagation at a unique co-carrier atom.
import Gtz.Wave.SharedPrivateGramCommutation

-- the shared-private slot energy: the slot energy identity and its
-- Cauchy-Schwarz cap, the multiplicity-one boundary law, the pin-slot
-- propagation, the dead-slot law with the interior floor, the
-- triangular triple kill, the closed rank-four complement residue, and
-- the boundary residue narrowed to basis count five.
import Gtz.Wave.SharedPrivateSlotEnergy

-- the kernel chain: the back substitution at every family size, the
-- general trace floor of a triangular kernel-fixed family, the three
-- kernel witnesses with the dead-slot column law, the chain kill with
-- its quadruple and private-slot corollaries, the double-cover budget
-- with the single-cover slot, the private-slot structure at trace two,
-- and the narrowed basis-count-five residue with the five dispatches.
import Gtz.Wave.SharedPrivateKernelChain
import Gtz.Wave.SharedPrivateConfinement

-- the leak energy of an interior read: the column calculus of a
-- symmetric idempotent, the leak energy identity off the carrier, the
-- co-carrier floor and the carrier floor, the solitary co-slot law, the
-- kernel leak relation, the commutation term calculus with the unique
-- separator leak law, the zero-leak line of two columns, the disjoint
-- co-carrier kill of an interior triple, and the narrowed residue with
-- its five dispatches.
import Gtz.Wave.SharedPrivateLeakEnergy

-- the dual read of a fixed vector: the read combination calculus, the
-- commutant law that keeps a fixed combination fixed, the solitary dual
-- read kill and the dual pair, the plane of a trace-two idempotent with
-- its dual vector, the plane trace of two eigenvectors, the
-- double-carrier trace identity, the full read frame, the interior
-- triple, the shared carrier kill, and the narrowed residue with its six
-- dispatches.
import Gtz.Wave.SharedPrivateDualRead

-- the co-parallel columns and the nonzero leak: the column resolution of
-- a symmetric idempotent, the dichotomy that either joins the special
-- column to the parallel family or prices its diagonal entry at one, the
-- read combination of a two-seer probe, the nonzero leak of the second
-- seer, the interior dual seers, and the unique separator kill.
import Gtz.Wave.SharedPrivateCoparallelColumn

-- the residual line: the residuals of the three interior reads are
-- multiples of one kernel line, the line is alive at every live slot,
-- the fixed parts carry a plane dependency that each slot reads as one
-- linear equation, the carrier mass law puts a slot with the whole
-- triple, a second such slot degenerates the line, three singleton
-- slots refuse the dependency, and the carrier residue, the leak
-- residue, the confined residue, the core residue, the basis-count-five
-- stratum and the whole trace-two boundary stratum become theorems.
import Gtz.Wave.SharedPrivateResidualLine

-- the diagonal kill: the trace-two boundary residue and the trace-three
-- deficit residue are both theorems, thus a shared-private datum never
-- has a diagonal Gram core; every datum carries a nonzero off-diagonal
-- Gram entry, the extras residue and the generic kill are the same
-- statement, and the circuit residue, the width pair, the fine circuit
-- lattice, the saturated lattice and the ledger lattice each close the
-- kill and the three rung closures with no boundary hypothesis.
import Gtz.Wave.SharedPrivateDiagonalKill

-- the circuit rank-one link: the corner rows of a tight direction on a
-- triple, the wedge law, the rank-one shifted gap block of a shared
-- triple, the triple kill that refuses three basis columns on one
-- support, the basis independence reads, the split dichotomy with its
-- label collapse and pair minor, and closure two on five residues.
import Gtz.Wave.SharedPrivateCircuitRankOne

-- the circuit saturation law: the sparse probe readings, the gap
-- dictionary of a symmetric idempotent chart, the division-free budget
-- cores, the pair and triple budgets of a singular shifted gap block,
-- the row energy law with its cross energy ceiling, the dead-wedge
-- support-two collapse with its parallel shared rows, and closure two
-- on the two paid residues.
import Gtz.Wave.SharedPrivateCircuitSaturation

-- the complement ledger: the cover budget at every family size, the
-- dominated corner budget, the off-block leak law of a rank-one block,
-- the tight leak identity, and closure two on the re-cut lattice.
import Gtz.Wave.SharedPrivateComplementLedger

-- the slot case split: the defect Cauchy-Schwarz of a symmetric
-- idempotent chart, the singular budget of every set that carries a
-- kernel vector, the combination budget of two tight directions, the
-- straddle rank-one extension, the refusal of a second identical pair on
-- the complement triple, and closure two on the slot-split lattice.
import Gtz.Wave.SharedPrivateSlotSplit
-- The coefficient row law: the pair corner and the trace cover kills.
import Gtz.Wave.SharedPrivateCoefficientRow
-- The corner defect kill: the pure pair closes the identical branch at
-- basis count four.
import Gtz.Wave.SharedPrivateCornerDefect
-- The leak budget: the stationary leak law on the shared-private lattice.
import Gtz.Wave.SharedPrivateLeakBudget
-- The wedge corner: the shared pure pair closes the live wedge at basis
-- count four.
import Gtz.Wave.SharedPrivateWedgeCorner
-- The complement eigenvalue law: two shared pure atoms close the
-- identical branch and the live wedge at every basis count.
import Gtz.Wave.SharedPrivateComplementEigen

-- The pair fold: two basis slots with one support span a tight plane,
-- the fold kills the corner of the Gram core, and the identical
-- residue leaves the shared-private lattice.
import Gtz.Wave.SharedPrivatePairFold

-- the K4 certificate proof: the three opposite-pair dichotomy laws,
-- the certificate proof through the corner excess balance, and
-- closure three.
import Gtz.Wave.KFourCertificateProof

-- the cycle seam certificate proof: the pair trace law and two corner
-- products feed the dichotomy, the two branches die on the weight
-- cone, and closure four holds.
import Gtz.Wave.CycleSeamCertificateProof

-- the outer-sharer dual scaffold: the diagonal and leak certificate
-- consumers, the priced coupling of a both-pair sharer, the block
-- quadratic reads, and the one-pair outside forms.
import Gtz.Wave.OuterSharerDualScaffold

-- the outer cofactor reduction: the adjugate certificate calculus,
-- the det collapse, and the rank-four and rank-five outer-sharer
-- kills modulo the extras cap and the det-zero stratum kill.
import Gtz.Wave.OuterCofactorReduction

-- the outer cofactor span form: the span membership of every positive
-- label, the energy expansion, and the extras cap as a zero-diagonal
-- quadratic in the cross pairings.
import Gtz.Wave.OuterCofactorSpanForm

-- the outer residue collapse: the extras residue is equivalent to the
-- det-vanishing law, the residue pair is equivalent to the direct
-- kill, and the rank-six outer datum joins the kill interface.
import Gtz.Wave.OuterResidueCollapse

-- the outer block-pin budget: under a diagonal Gram core the
-- conjugated coefficient matrix is a projection, the block carriers
-- price the budget, and pinned atoms kill the three ranks.
import Gtz.Wave.OuterBlockPinBudget

-- the outer block-degree dispatch: the carrier census, the conjugated
-- frame package, the refined generic kill, and the rank-four
-- narrowing to the fully two-carrier dense branch.
import Gtz.Wave.OuterBlockDegreeDispatch

-- the outer parallel fold: parallel labels give the diagonal Gram,
-- the circuit residues name the other arm, and the compositions
-- narrow the outer data at the three ranks.
import Gtz.Wave.OuterParallelFold

-- the outer trace-three interior: a vanished shifted weight breaks
-- the gap floor at captured rank three, thus the rank-six profile
-- kill drops its interiority hypothesis.
import Gtz.Wave.OuterTraceThreeInterior

-- the outer column-Gram fold: the commuting read Gram of the basis
-- directions, the capture trace of a rank-six frame, and the rank-six
-- profile lattice that reduces closure one to two named residues.
import Gtz.Wave.OuterColumnGramFold

-- the outer zero and the profile lattice: the full-carrier kill, the
-- degree dichotomy at every rank, the outer zero of the pair column,
-- the tight census, the pin rigidity, and the boundary kernel line.
import Gtz.Wave.OuterZeroProfileLattice
-- the outer dense corner kill: the two-carrier branch of the outer datum
-- dies with no Gram hypothesis, and the circuit residue narrows
import Gtz.Wave.OuterDenseCornerKill

-- the outer circuit residue: the coefficient row calculus of a general
-- positive label, the pin dichotomy, the rank-one shifted gap block, and
-- the two narrowed circuit residues at each of the three rungs
import Gtz.Wave.OuterCircuitPinResidue

-- the atom energy and the ceiling: the atom vector and the blend, the
-- frame law, the blend identity, the escape law with its sharp ratio,
-- the confinement at a read block, the outside escape, the ceiling in
-- atom form at every triple, and the rank-six discharge from one
-- design-side residue
import Gtz.Wave.AtomEnergyCeiling

-- the atom Gram and the dominating pair: the row energy law, the trace
-- law, the idempotence law, the two nested minor certificates, the
-- dominating pair theorem at a region and off one slot, the positive
-- read space, the carrier discharge, and the polynomial residue of the
-- third rung
import Gtz.Wave.AtomGramSelection

-- the complement null kill: the basis coverage law from the constant
-- assembly diagonal, the null constructor on the complement of a
-- circuit block, the one-atom kill, the clone lattice with its
-- boundary law, and the narrowed rank-four residues.
import Gtz.Wave.OuterComplementNullKill

-- the boundary residue line: the capture frame and the capture
-- residue, the trace-one parallel law of a low-trace idempotent, the
-- boundary dichotomy at the atom axes, the boundary pair kill (at most
-- one boundary atom), the proportional-row interior law, and the clone
-- closure with no interiority.
import Gtz.Wave.OuterBoundaryResidueLine

-- the capture kernel line: the rank-one minor law of a low-trace
-- idempotent, the capture frame as a chart-fixed symmetric idempotent,
-- the chart pair minor identity of a clone pair with its three
-- positivities, the residue line and the clone split, the coplanarity
-- reading of a chart fixed direction, the three live atoms of a chart
-- null direction, the zero residue kill at a full capture trace, and
-- the two narrowed thin clone residues
import Gtz.Wave.OuterCaptureKernelLine

-- the argmax block floor: the value is the bottom of every argmax
-- block, thus the block gap dominates the value form on each supported
-- probe; the floored block calculus with the dual domination, the atom
-- independence and the chart entry law; the co-singleton kill of every
-- chart-fixed singleton and the two live atoms of the capture line;
-- the liveness of a chart-fixed direction on every floored block; the
-- confinement kill of a chart-null direction inside one floored block
-- at the three upper rungs; and the floored rank spine: the cell from
-- one floored rank-four residue plus the six upper closures.
import Gtz.Wave.ArgmaxBlockFloor

-- the capture line trichotomy: the support of the capture line has
-- one, two, or three-plus atoms; the singleton dies at the
-- co-singleton field; the pair is a clone pair with both atoms
-- interior and four coplanar atoms, handed to the pair residue; the
-- wide branch is the second residue; and the cell follows from the two
-- residues plus the six upper closures.
import Gtz.Wave.CaptureLineTrichotomy

-- the pair kill: the commutation row at the first clone atom, read
-- against the chart entries into the four coplanar atoms, evaluates
-- to the shifted weight against the pair trace excess on one side and
-- against the plane row energy on the other; equality forces the
-- shifted weight to zero or one, and interiority refuses the pair.
-- The pair residue is a theorem, and the cell rests on the wide
-- residue plus the six upper closures.
import Gtz.Wave.CaptureLinePairKill

-- the wide spectral kill: the split diagonal law prices the sandwich
-- of the assembly at the shifted weight over the size; the capture
-- line of a rank-four frame sits in the assembly kernel, thus the
-- price matrix is a rank-two form with one free direction; the
-- crux-free selection residue supplies a triple that dominates the
-- shifted diagonal strictly, and the argmax field refuses it.  Every
-- rank-four frame dies modulo the one residue, and the cell follows
-- from the residue plus the six upper closures.
import Gtz.Wave.CaptureLineWideKill
import Gtz.Wave.WideSpectralAtomForm
import Gtz.Wave.WideParityStrata

-- the rank-six normal form: the support-minimal reduction, the
-- six-label basis, the two-sided inverse, the H-form, the exchange
-- law, and the exact captured trace.
import Gtz.Wave.RankSixNormalForm

-- the support-sextuple census: the fully private kill through the
-- independence cap, the sextuple trichotomy with the heavy atom, and
-- the pinned dispatch of the rank-six rung.
import Gtz.Wave.SupportSextupleCensus

-- the rank-six rung assembly: the frame with the two-sided inverse,
-- the three named closures, the inline fully-private discharge, and
-- the rung modulo the closures.
import Gtz.Wave.RankSixRungAssembly

-- the rank-six closure supply: the block cap at the third rung, the
-- private-pair kill, the same-pair kill, the outer-sharer bridge, and
-- the doubled-pairs law of the dense branch.
import Gtz.Wave.RankSixClosureSupply

-- the dense full-carrier quantization: the heavy-atom eigenrow laws,
-- the rank-six full-carrier kill, and the rank-five trace pin.
import Gtz.Wave.DenseFullCarrierQuantization

-- the dense profile dispatch: the multiplicity census reduces each
-- dense closure to three named profile closures.
import Gtz.Wave.DenseProfileDispatch

-- the dense kernel-line dichotomy: the kernel line, the scaled
-- extension calculus, the leak square, and the heavy kernel column.
import Gtz.Wave.DenseKernelLineDichotomy

-- the dense block geometry: the block eigen system, the cofactor
-- calculus, the shared-block kills, and the carrier corner equations.
import Gtz.Wave.DenseBlockGeometry

-- the dense heavy-five structure: the block shape of the heavy-five
-- profile and the exact corner pins at a shared support.
import Gtz.Wave.DenseHeavyFiveStructure

-- the dense shared-block rank: the rank-one gap block of a shared
-- support, the sign law, and the row square budget.
import Gtz.Wave.DenseSharedBlockRank

-- the heavy-atom reduction: the deflated chart of a full-carrier atom, the
-- collapsed block system, the triangle trace cap, and the death of the
-- doubled cell of the rank-five heavy-five profile.
import Gtz.Wave.DenseHeavyAtomReduction

-- the assembly-rank capstone: the cell and the rank-three payoff
-- modulo the eleven named closures of the three rungs.
import Gtz.Wave.AssemblyRankCapstone

-- the dense ceiling collapse: the increment that removes the interiority
-- from the atom triple ceiling, the shifted weight floor that every crux
-- carries, the `(6,3)` cell from one design-side residue, the six dense
-- profile closures, the frame energy floor, and the plane pair residue
-- with its deflation at a boundary atom.
import Gtz.Wave.DenseCeilingCollapse
-- The pivot deflation and the pair extension total: the Dodgson identity of
-- the shifted Gram block, the closed form of the three-slot determinants of
-- one pair, the trace certificate, the maximal volume triple at every scale
-- mass below one quarter, and the refutation of the frame-constrained drop.
import Gtz.Wave.AtomPivotDeflation
-- The spiked rank-two pair: the deflated chart of a pivot as a plane frame minus a
-- kernel spike, the matrix determinant lemma of the deflated pair block, the row sums of
-- the spiked obstruction, the AM-GM core, the refutation of the every-pivot form of the
-- pivot pair residue, and the selected residue at the pivot of largest shifted diagonal.
import Gtz.Wave.SpikedRankTwoPair
-- The argmax pivot mechanism: the pivot minor total and its floor, two good slots at the
-- pivot of largest shifted diagonal, the spike below that pivot, and the selected residue in
-- energy form.
import Gtz.Wave.ArgmaxPivotMechanism
-- The spiked plane certificate: the exact refutation of the selected residue at the pivot of
-- largest shifted diagonal in each of its three forms, the shadow bridge of the projected
-- atom, the planar Parseval and the vector dependency of the erased slots, the acute gauge,
-- the four pair totals of the deflated plane, and the sign-blind deflated cell.
import Gtz.Wave.SpikedPlaneCertificate
-- The sector and the magnitudes: the link cocycle as a function of the bare word, the
-- relabelling action read through the decode and survival as a property of the isomorphism
-- class, the obtuse gauge and the positive circuit from the sign data, the four-cycle sign
-- law, the five-set collapse of the first two levers, the axis design that makes the
-- nonvanishing hypothesis load-bearing, and the incoherent domination criterion.
import Gtz.Quantitative.SectorMagnitudes
-- The sign-free triple gate: the six sign-free minors of a triple gap, the criterion as an
-- iff at every weight and rank three, the uniform chart dictionary, the selector as a
-- restatement of the 1997 problem, two rational kernel witnesses, and the cross-mass
-- reading of the second invariant of a half-shifted chart block.
import Gtz.Wave.SignFreeTripleGate
-- The conjecture-free bricks of the two-low layer at uniform weight: the cap five over two hundred and sixteen with its
-- equality case at three mutually parallel atoms, the four-completion sum of a pair in linear form, the wall block form
-- of a parallel pair, and the two disjoint triples that cannot both be two-low.
import Gtz.Reduction.UniformTwoLowBricks
-- The three-by-three grid of the nine candidate triples at a top-one failure: the row identity in its co-trace quadratic
-- form, the row ceiling, the row total against the landed cubic, and the argmax ceiling on a row.
import Gtz.Reduction.CandidateGridIdentities
-- The field-blind half of the sign-free residual at equal shares: the cap on the triple sigma, the edge polygon that
-- idempotence forces at every pair, and the kernel refutation of the field-blind weakening of the four-ninths criterion.
import Gtz.Quantitative.SignFreeResidualFieldFence
-- The unit quadric at a stress-free design: the existence criterion and its converse, the uniqueness on the stress-free
-- stratum, the positive semidefinite filter as a Prop that a search calls, and the rank ladder with its two low rungs.
import Gtz.Wave.UnitQuadricRankLadder
-- The master identity of the single-atom average curvature with no commutation, the weak commutation at the six atoms
-- with its one-scalar trace form, the trace law of law nine under each, and the field-blind cut of the chart value.
import Gtz.Wave.WeakCommutationTraceForm
-- The frame multiplier of a tie or a crux in closed form: the level times the multiplier average of the tight kernel dyads,
-- with its trace, its positive semidefiniteness, the energy law at every atom, and the identification with the summed conic.
import Gtz.Wave.CruxMultiplierClosedForm
-- The unit quadric as a dyad combination: its trace of the square is the coefficient sum, so a positive semidefinite unit
-- quadric of trace one has a coefficient sum between one third and one, with equality at one third exactly at leverage three.
import Gtz.Wave.UnitQuadricCut
-- The three false total leaves of the K4 program, refuted at named rational chart points, with the uniqueness of the
-- maximal trace boost label at the boost refuter point.
import Gtz.Wave.KFourTotalLeafRefuters
-- The one-parameter collinear family from tie C to the Mercedes line design, its twenty determinants rational in the
-- parameter, the margin law of the second determinant with its equality case, and the second determinant above the floor.
import Gtz.Reduction.CollinearTieFamily
-- The exact PSD and PD criteria of the four K4 stars at every chart point, as a loaded triangle with three threshold defects and a Y-Delta rank-one form.
-- One heavy edge with a nonnegative determinant still dominates, and the gauge wall is the locus of three vanishing defects.
import Gtz.Wave.KFourStarThreshold
-- The unequal split of an atom into two parallel copies, and the (5,3) kernel law: at a (5,3) tie every atom lies in a tight triple
-- with a one-dimensional kernel that is not orthogonal to the atom, from the (6,3) leverage theorem.
import Gtz.Ties.FiveThreeKernelLaw
-- The chart form of the K4 regular slice theorem: every chart point with six equal masses has a spanning tree with a positive
-- semidefinite chart gap, and the slice is strict at every level below one.
import Gtz.Reduction.K4SliceChartBridge
-- The uniform-weight TOP2 chain: the mirror in gap form, the counterexample shape, the interlacing kill of the shared-pair triples,
-- the 21/26 floor, the sum identities, the candidate cubic, and the exact pin of GtzOriginal 6 3 on the three named Props U, V, W.
import Gtz.Reduction.UniformTopTwoChain
-- The regular slice of the K4 graphic family: at equal conductances and free weights some spanning tree of K4 dominates.
-- The heavy-edge case analysis in four cases, and every design with its atoms on the six K4 edge lines.
import Gtz.Reduction.K4RegularSliceCover
-- The regular tetrahedral edge frame: a coplanar triple never dominates, the six edge directions of the regular tetrahedron as an equal-share design of class 58 on a matching wall.
-- Its four claws are its only dominators with Loewner margin one half, and at pivot zero the claw pair passes the exact cell by 5/288 and fails the sign-blind bound by 1/72.
import Gtz.Wave.TetrahedralEdgeFrame
-- The light-pivot form of the exact pair cell: the planar gap determinant at the original scales minus the spike weight times the twisted-spike form.
-- The bridge to the pivot pair, and the planar floor in gap-block form with a margin of the second order in the pivot scale.
import Gtz.Wave.LightPivotPlanarForm
-- The closure reduction: the dominated set is closed and a weighted rotation opens a zero pairing.
-- The nonvanishing branch decides the weighted conjecture at every size below the atom count.
import Gtz.Reduction.NonvanishingBranchClosure
-- The sign-blind pair closure refuted in the kernel: the deflated plane of a square-root frame is rational.
-- An exact class-58 witness at scale total 9999/10000 carries no sign-blind pair at its six pivots.
import Gtz.Wave.BlindPairRefuter
-- The class-21 blocked kill: an exact blocked design of class 21 at mass one with three coherent dominators.
-- Every dominator contains the fully coherent edge, and the design refutes the edge-free family rule at class 21.
import Gtz.Wave.ClassTwentyOneBlockedKill
-- The deflated pair gain identity: the sign-blind cell as the planar law at inflated scales
-- plus a gain minus a loss, and the boundary family as its equality case.
import Gtz.Wave.DeflatedPairGainIdentity
-- The planar pigeonholes: two points of a balanced set on the circle at 120 degrees or more,
-- the doubled and the single readings at a pivot, and the Mercedes witness.
import Gtz.Wave.PlanarPigeonhole
-- The vanishing-branch edge law: the zero patterns at a zero edge, the matching law, exact
-- designs with zero pairings for six killed words, and word 1023 empty everywhere.
import Gtz.Wave.VanishingBranchEdgeLaw
-- The sector deflation bridges: an incoherent triangle through a pivot gives an obtuse
-- deflated pair, and a strictly incoherent dominator is generic.
import Gtz.Wave.SectorDeflationBridges
-- The icosahedron pivot plane: closed forms at every mass, the five acute extensions on the
-- whole blocked range, and the obtuse hypothesis refuted.
import Gtz.Wave.IcosahedronPivotPlane
-- The integer refuter witnesses: the class-21 and class-185 designs as square-root frames with
-- rational pivot data, and the blocked datum with coherent dominators only.
import Gtz.Wave.IntegerRefuterWitnesses
-- The split tie designs A, B and D: exact designs, tight sets, parallel pairs equal to the
-- coherent edges, link words and classes, and tie B as the tree's uniform tie.
import Gtz.Wave.SplitTieDesignsABD
-- The uniform split tie designs: tie type C as an exact design, the two halves
-- of the sharpness of one sixth, and the exact spike budget boundary at its heavy pivot.
import Gtz.Wave.UniformSplitTieDesigns
-- The selection rule foils: a rational chart at denominator 130 with no sign-blind
-- squeeze, and the U6 pair-weight rule refuted in its own orientation by an integer frame.
import Gtz.Wave.SelectionRuleFoils
-- The gate floor witness: the gate margin through the landed dictionary, the floor of
-- one sixty-third as a ceiling with attainment at a chart over Q(sqrt 3), and the
-- isolated-atom engine.
import Gtz.Wave.GateFloorWitness
-- The block spectral budgets: the middle-eigenvalue total of ten over the twenty
-- triples, the half-level totals, and the eigenvalue pair law of a triple and its complement.
import Gtz.Wave.BlockSpectralBudgets
-- The spike budget boundary: the planar boundary family with eight zero pair
-- determinants, and the constant two of the budget pinned from both sides.
import Gtz.Wave.SpikeBudgetBoundary
-- The spike corner law: a positive pair from diagonal dominance with no spectrum and
-- no field, sharp in the spike direction.
import Gtz.Wave.SpikeCornerLaw
-- The charge deflation bridge: the charge sign as the product of the two spikes,
-- the atom Gram and the projected Gram, the supply of two pairs in the plane, and
-- the second invariant of the deflated block.
import Gtz.Wave.ChargeDeflationBridge
-- The deflated obstruction Laplacian: the averaging core as a sum of squares
-- over pairs, and the blind interval of the pentagon as a kernel witness over
-- the golden field.
import Gtz.Wave.DeflatedObstructionLaplacian
-- The heavy pivot count: the floor of three heavy slots and never four, and the two
-- counting bridges that close the cell.
import Gtz.Wave.HeavyPivotCount
-- The uniform shell squeeze: the trace regime, the box bound, the bracket, the cap,
-- the hinge, and the shell of radius one four-hundredth around the equal-share point
-- at uniform weight.
import Gtz.Wave.UniformShellSqueeze
-- The plane witness ledger: the trace law of a plane frame, the master
-- identity of a witness, the kill at general rank, the four unconditional
-- strata of the plane residue, and the plane residue in dual form with
-- seven real unknowns and no combinatorial search.
import Gtz.Wave.PlaneWitnessLedger
-- The cap reading of the plane residue: the orthonormal frame of a plane, the
-- doubled reading that makes the pair law linear, the caps of the plane and
-- their convexity, the Helly collapse of the residue to THREE atoms, the cap
-- kill, and the two-atom cap law.
import Gtz.Wave.PlaneCapHelly
-- The pivot witness ledger: the deflated Gram calculus of one pivot with its
-- exact rank-one defect, the deflated master identity and kill, four deflated
-- strata of the third rung, the share defect of every crux, the regular
-- tetrahedron as the tightness datum, and the third rung in dual form.
import Gtz.Wave.PivotWitnessLedger
-- The three-atom cap residue is a theorem: the half calculus of the doubled
-- reading, the Farkas wedge bound with its two vertex evaluations, the vertex
-- and line dispatch, the second Helly call over the disc and the three half
-- planes, and the campaign chain with no hypothesis — the pair Gram residue,
-- the pair ceiling, profile A at rank five in both forms, campaign
-- interiority, and the boundary crux kill.
import Gtz.Wave.PlaneCapTripleClosure
-- The plane pair selection theorem at rank two: a plane frame of at least
-- three atoms, with positive scales of total less than one, carries a pair
-- that dominates the identity of the plane, with the margin one plus half
-- the scale slack.  The pair test is an equivalence, and the trine shows
-- that no positive margin survives at scale total one.
import Gtz.Wave.PlanePairSelection
-- The shadow transfer: the deflated pair matrix at a pivot is the plain
-- shadow pair matrix at inflated scales plus one rank-one square, thus the
-- landed plane closure supplies the deflated pair at every budget pivot.
-- The heavy stratum closes, the ceiling holds below scale mass `13/20`,
-- and the residue narrows to the blocked stratum.
import Gtz.Wave.AtomShadowTransfer
-- The blocked residue in deflated pair form: the carrier conclusion and the
-- deflated pair conclusion are one obligation, through the converse Sylvester
-- extraction.  The single-budget window puts the doubly blocked stratum above
-- scale mass `39/50`, and the reading moment is the orthogonality law of the
-- pivot defect.  The scaled complex trine sits inside the blocked package,
-- thus the residue needs a real-only proof.
import Gtz.Wave.AtomBlockedDefect
-- The band split of the blocked residue at scale mass `39/50`: the split is
-- lossless, the band part follows from one kill at a single-budget pivot, and
-- the defect wedge calculus with the single-budget engine and the slack
-- pigeonhole arm the kill.  The deep part keeps the pivot selection open.
import Gtz.Wave.AtomDefectBandSplit
-- The product inflation engine: the transfer consumes only a product law on
-- the extra inflation of a pair, thus the uniform double budget is one
-- instance and the discounted inflation opens a strictly larger stratum.
import Gtz.Wave.AtomProductInflation
import Gtz.Wave.AtomTrineCutBand
import Gtz.Wave.AtomCutRigidity
import Gtz.Wave.AtomDeepCutRigidity
import Gtz.Wave.AtomCoherentTriangle
import Gtz.Wave.AtomIcosahedralWitness
import Gtz.Wave.AtomTriangleEnergy
import Gtz.Wave.AtomBoundaryWitness
import Gtz.Wave.InterlacingSelection
import Gtz.Wave.AtomMassOneLadder
import Gtz.Wave.AtomVertexSelection
import Gtz.Wave.AtomMarginalFoil
import Gtz.Wave.AtomIntegralityGap
import Gtz.Wave.SignatureSelection
import Gtz.Wave.SignatureMoments
-- The pivot lift of rank two to rank three: the shadow frame law, the shadow
-- mass law and the charge law of one pivot, the survivor inflation engine
-- whose product law only reads the pairs that the plane closure can return,
-- the drop set consumer that buys the death of a slot for one pair minor,
-- and the pair completion law, whose four triple determinants add to an
-- explicit polynomial in six readings of one pair.
import Gtz.Wave.PivotSchurLift
import Gtz.Wave.OrientedTriangleSign
import Gtz.Wave.SpectralSupplyCell

import Gtz.Certificates.CollarAtlas.ChartGroup01
import Gtz.Certificates.CollarAtlas.ChartGroup02
import Gtz.Certificates.CollarAtlas.ChartGroup03
import Gtz.Certificates.CollarAtlas.ChartGroup04
import Gtz.Certificates.CollarAtlas.ChartGroup05
import Gtz.Certificates.CollarAtlas.ChartGroup06
import Gtz.Certificates.CollarAtlas.ChartGroup07
import Gtz.Certificates.CollarAtlas.ChartGroup08
import Gtz.Certificates.CollarAtlas.ChartGroup09
import Gtz.Certificates.CollarAtlas.ChartGroup10
import Gtz.Certificates.CollarAtlas.ChartGroup11
import Gtz.Certificates.CollarAtlas.ChartGroup12
import Gtz.Certificates.CollarAtlas.ChartGroup13
import Gtz.Certificates.CollarAtlas.ChartGroup14
import Gtz.Certificates.CollarAtlas.ChartGroup15
import Gtz.Certificates.CollarAtlas.ChartGroup16
import Gtz.Certificates.CollarAtlas.ChartGroup17
import Gtz.Certificates.CollarAtlas.ChartGroup18
import Gtz.Certificates.CollarAtlas.ChartGroup19
import Gtz.Certificates.CollarAtlas.ChartGroup20

-- The Plücker certificate: the spread law of the determinantal weights, and
-- the dual face of the residue, which moves every scale to one side.
import Gtz.Wave.PluckerCertificate

-- The four slot rung: the dual Gram of the gap form, the count that proves
-- the rung, and the scalar criterion of the drop.
import Gtz.Wave.QuadCoverSelection
import Gtz.Wave.QuadDropSign

-- The determinantal energy of the twenty triples: the two slot marginal, the
-- moment law of the determinantal average, the flatness identity and the
-- spectral floor at one twelfth.
import Gtz.Wave.PluckerEnergySupply

-- The heavy pivot is the false ingredient of the plane route: the foil in
-- fifths, the refutation, and the gap between the plane test and the cover
-- test at a pivot.
import Gtz.Wave.HChartSynthesis
import Gtz.Wave.HeavyPivotFoil

-- The plane test cannot be part of the selection: a second exact foil over
-- the square root of thirteen kills the plane half and the heavy half at one
-- datum.
import Gtz.Wave.PlaneRouteFoil

-- The plane test that the margin theorem actually delivers, at the factor
-- one plus half the pivot scale. Neither foil touches it, and it still
-- carries the cell.
import Gtz.Wave.PlaneMarginTarget

-- The Schur floor of the determinantal energy: Schur's inequality of the first
-- degree, summed over the ten triples of five slots, gives the tenth for every
-- frame whose six leverages are one half, and it names what is left.
import Gtz.Wave.PluckerSchurFloor

-- The shifted wedge: the per-triple floor of the campaign, applied a second
-- time to the shifted block. It reads all three symmetric functions, and one
-- step carries the per-triple half of the route past the Hermitian value.
import Gtz.Wave.ShiftedWedgeFloor

-- The determinantal weight is the wrong measure. The flat average of the
-- twenty shifted triple determinants caps at (5 - sqrt 15)/10, below the
-- Hermitian value; no nonnegative weight that reads the block determinant
-- alone survives the cuboctahedron; and the Bargmann-signed repair does not
-- survive the trine foil.
import Gtz.Wave.DeterminantalWeightKill

-- The tenth is six copies of one rank-two statement. The gap of the tenth is
-- the exact total of six local pentagon readings, one for each atom the family
-- drops, and each reading has no frame law and no leverage in it. The residue
-- is a polynomial inequality in fifteen free numbers, sharp at the pentagon.
import Gtz.Wave.PentagonFloorReduction

-- The determinantal average of the reduced second rung, and the cap on every
-- certificate that reads only the moments of the twenty triples. The icosahedron
-- reads 1637/12015, which is ABOVE the cuboctahedron, so the extremal moves along
-- the ladder. Two exact witnesses cap the moment programme below the
-- field-agnostic ceiling, with and without the level-three energy floor, and that
-- floor 3/50 is proved here and is sharp at the icosahedron.
import Gtz.Wave.DeterminantalAverageCap

-- The pentagon floor is a theorem. Five vectors of rank three carry a plane of
-- dependencies, and the ten minors of that plane carry the margin, so the
-- residue is rank two. The tenth and the spectral supply at one tenth are now
-- unconditional.
import Gtz.Wave.PentagonFloorProof

-- The spread law is NOT the missing ingredient. The moment class, tightened by
-- the pair-minor law, the six doubled slot marginals and the doubled spread law
-- of the twenty determinants, still caps every per-triple floor at
-- 2107/17000 = 0.1239412, below the field-agnostic ceiling (3 - sqrt 5)/6. The
-- witness is the three-cut weight table, and it fails only the level-three
-- energy floor and the tenth.
import Gtz.Wave.SpreadWeightCap

-- The tenth carries the determinantal average PAST the field-agnostic ceiling.
-- Under the moment class augmented by E2 <= 10 E3 the determinantal average of
-- the smallest eigenvalue is at least 141/1000 = 0.141, against the ceiling
-- (3 - sqrt 5)/6 = 0.1273220. One polynomial inequality in the three eigenvalues
-- of one block carries the whole proof. The sharp cap of the route is the exact
-- (2 - sqrt 2)/4, read at a member of the class, so 1/6 is out of reach here.
import Gtz.Wave.TenthAverageFloor
-- The involution block form: the Jacobi block law at every leverage profile,
-- the balanced cut dictionary, the triangle criterion, the path and polygon
-- laws, and the quartet pigeonhole.
import Gtz.Wave.InvolutionBlockForm
-- The full spectral-parameter Jacobi law and its first selection payoff. A cut
-- of square mass at most 4/9 has a winning side, so the landed heavy-edge
-- escape closes every balanced frame with an edge of square at least 2/3.
-- The only balanced determinant residue is the strict subcritical edge region,
-- and the module connects its determinant target to the actual 1/6 carrier.
import Gtz.Wave.BalancedCutSelection
-- The older abstract U6 theorem closes the Wave target outright.  For a
-- balanced frame, `H = 2G - I` is a hollow symmetric involution and its
-- unconditional `2/3` PSD block is exactly twice the Wave `1/6` shifted Gram
-- block.  This yields the determinant win, the sharp blend floor, and the
-- final carrier for every balanced scale at most `1/6`; the former strict
-- subcritical residue is empty.
import Gtz.Wave.BalancedInvolutionClosure
-- In weighted-design coordinates the same result selects a principal block of
-- `projectionOfDesign` above the flat `1/6` diagonal.  This is valid for every
-- uniform-share design; comparing the selected flat diagonal with the true
-- weights recovers an actual dominating triple.
import Gtz.Wave.BalancedDesignClosure
-- The complement jaw window and the needle law of the two terminal tie
-- charts. The quadratic-cap jaw closes a subset from the budget
-- tin * kappa + tout < 1, the rank-one instantiation is the C3 foil law,
-- and the engine contrapositive turns every light-weight tie into a
-- needle: the gap form reads at least (1 - 2 tau) / tau along some
-- direction, which is 8 at tau = 1/10 — the lower window edge of the
-- needle chart as a theorem. The rank-two jaw prices the needle at the
-- sharp cap 1 + s1 through Bessel, the weld rivet turns every carrier
-- floor into a strictness certificate on its light region, and the
-- light-atom pigeonhole makes a needle eat its own carrier's weight.
import Gtz.Ties.ComplementJawWindow
-- The exact pair criterion, the strictness engine, and the isotropy spread.
-- The strict plane pair test is an equivalence in gap and in budget
-- coordinates, the active budget returns a strict pair at scale total one, and
-- every plane frame carries a sixty-degree pair — sharp at the trine, real
-- only by the Bloch tetrahedron.
import Gtz.Wave.PlanePairCriterion
-- The complete three-atom plane tie classification.  The open tie simplex is
-- inhabited exactly when every atom mass exceeds one half, then its weight is
-- uniquely `2 * mass - 1`; every pair is weakly tied with an explicit kernel
-- probe.  The same module supplies the arbitrary-cardinality active-set W
-- engine used by the terminal descent charts.
import Gtz.Wave.PlaneTieClassification
-- The design-level adapter for the exact plane boundary.  On scaled atom rows,
-- plane strictness is core `PosDef`, weak plane domination is core
-- `PosSemidef`, and the closed-form weight equation is exactly `IsTie` for a
-- weighted `(3,2)` design.  Each tied pair is exported with its PSD singular
-- gap, determinant zero, nonparallel bracket, and an actual nonzero kernel.
import Gtz.Wave.PlaneTieDesignBridge
-- The descent weld spends all three preceding layers. Every balanced frame at
-- scale at most `1/6` now produces the actual carrier unconditionally; light ties
-- carry an eight-needle on every triple and die against one strict gap cap;
-- the nonuniform three-atom plane endpoint is now completely decided by the
-- weights.  Off `2 * mass - 1` a strict pair exists; at that one weight vector
-- every pair is weakly tied, nonparallel, and carries an explicit kernel probe.
import Gtz.Wave.DescentWeld
-- The projection dictionary and its first payoffs. Domination of a picked
-- triple is the synthesis floor of the atom blends and the weighted Gram
-- reading, the block determinant is the Gram block determinant, the uniform
-- (4,2) cell holds, weights below one tenth force a strict triple at (6,3),
-- and four pairwise-nonparallel active plane slots push the no-strict budget
-- strictly below the active mass minus one.
import Gtz.Wave.ProjectionDictionary
-- The unconditional tenth spectral supply now reaches the A1 registry
-- consumer.  A square-transpose floor closes every design with all weights
-- below `1/10`; composed with the separated weak-direction and twenty-triple
-- balance reductions, A1 is equivalently narrowed to a tenth-heavy residual
-- carrying every previously landed pin.  The same closure is exported once
-- for every no-strict configuration and every tie.
import Gtz.Wave.TenthLightA1Wiring
-- Spend the general complement-jaw theorem in that A1 residual as well.  The
-- two pinned triple maxima give an attained positive global cap; under the
-- hypothetical no-strict ledger the base weak triple is an actual tie, so
-- every triple now carries the corresponding nonzero gap needle.  The new
-- counterexample formula is exactly equivalent to A1.
import Gtz.Wave.A1NeedleWiring
-- Leverage heaviness does not imply a large raw weight.  The same light
-- theorem therefore removes an additional region from both chartless pattern
-- obligations: their surviving residuals retain leverage heaviness and gain
-- an explicit label of weight at least `1/10`, with a generic IFF back to the
-- former pattern statement.
import Gtz.Wave.TenthLightPatternWiring
-- The chartless line obligations now spend their landed lift engines as well:
-- one line survives only in the tenth-heavy joint cap/normal blind spot, while
-- two meeting lines survive only there and at four explicit transversals.
import Gtz.Wave.TenthHeavyLineResidualWiring
-- In the one-line blind spot, every strict winner contains at most one line
-- atom.  The remaining ten triples are exactly the existing
-- `PlaneBranchTenCandidate` selector from the line-free U(3,6) plane branch,
-- so both residuals now consume one shared finite endpoint.
import Gtz.Wave.OneLineSurvivorWiring
-- The same tenth-light theorem now crosses the square-root-free chart
-- whitening dictionary.  It removes the all-light region from both remaining
-- chart obligations: A2 survives only at a tenth-heavy point in the
-- three-lines fundamental domain, and A3 only at a tenth-heavy point in the
-- doubly uncovered K4 knife band.  Both sharpenings are kernel-equivalent to
-- their former public statements.
import Gtz.Wave.TenthLightChartWiring
-- The budget cover criterion. An allocated Cauchy-Schwarz step converts each
-- outside label's mass demand into loads on the selected triple, and strict
-- load-below-budget bounds give positive definiteness outright. The two
-- canonical three-lines cells land with exact rational kernel witnesses, and
-- the consumer joint reduces the committed A2 obligation to a per-point
-- strict triple on the tenth-heavy fundamental domain.
import Gtz.Design.BudgetCoverCriterion
-- The unsigned cycle cells: the allocation-free upgrade of the budget
-- certificate.  For any probe the chart gap dominates the unsigned cycle form
-- at the absolute selected readings, so a cell is three leading-minor
-- inequalities in the moduli alone.  The module carries the K4 transport (the
-- gauge tree and the band tree with the fundamental-cycle expansions), the
-- exact band witness at integer minors, the two three-lines cells in the same
-- format, the heavy-label law, and the K4 registry joint.
import Gtz.Design.UnsignedCycleCells
-- Spend both allocation-free K4 cycle cells in A3.  The exact residual is now
-- outside Layer A, the exchange star, and the unsigned star/band cells; its
-- chart-heavy antecedent is removed because it is automatic.
import Gtz.Wave.KFourUnsignedCycleWiring
-- Spend both allocated three-lines cells in the A2 registry chain.  The live
-- residual is now tenth-heavy and simultaneously outside the vertex and free
-- budget certificates; IFF theorems recover both the prior tenth-heavy form
-- and the original public chart statement.
import Gtz.Wave.ThreeLinesBudgetWiring
-- The max-reading cover cell is spent after the two allocated cells, again
-- with an exact IFF back to the public three-lines obligation.
import Gtz.Wave.ThreeLinesReadingCoverWiring
-- The three dependent chart lines cannot even supply the weak antecedent; the
-- final A2 residual therefore ranges over the seventeen off-line triples.
import Gtz.Wave.ThreeLinesOffLinesWiring
import Gtz.Wave.ThreeLinesStarBracketCover
-- Spend the allocation-free vertex/free cycle cells in A2 and remove the
-- redundant chart-heavy antecedent from the final off-lines residual.
import Gtz.Wave.ThreeLinesUnsignedCycleWiring
-- The unsigned trace cell: one cleared inequality per tree, the three
-- missing star cells, and the gauge-star trace corollary.
import Gtz.Design.UnsignedTraceCell
-- The coverage refuters and the pendant-family cells.  Two exact chart points
-- kill the two candidate selection dichotomies: at the first, no star
-- row-dominates and every cleared trace sits at or past its floor, but the
-- gauge-star cell fires; at the second, no star selection is positive
-- definite at all, but the pendant cell at the matching `{2, 3}` fires.  The
-- knife-band residual is the full minor atlas, and the four pendant cells of
-- that matching are landed in the master format.
import Gtz.Design.CoverageRefuters
-- The row certificate atlas.  Every unsigned cell matrix is a symmetric
-- Z-matrix, so one positive vector with three strict LINEAR row inequalities
-- gives all three minors through the matrix-tree forest identity.  The module
-- lands the scalar bridge, the row master, the seven missing path cells (all
-- sixteen spanning trees now carry moduli-only cells), the pendant row
-- corollary with the second coverage refuter as its witness at the vector
-- (8, 5, 1), and the subset pigeonhole for chart weights.
import Gtz.Design.RowCertificateAtlas
-- The Z-matrix alternative at the atlas cell shape. Three positive minors
-- give the explicit adjugate row certificate, each minor failure gives an
-- explicit dual witness, and a dual witness forces a diagonally non-dominant
-- row. The forward and reverse directions of the row bridge are now one
-- equivalence.
import Gtz.Design.ZMatrixAlternative
-- The chart-design whitening: the K4 chart is the complete-quadrilateral
-- stratum of the design problem. The moment matrix whitens through the landed
-- congruence, domination transfers as an equivalence, the four triangles are
-- never strict, and a design-level strict selection at mass one discharges
-- the committed A3 axiom verbatim.
import Gtz.Design.ChartDesignWhitening
-- The stratum squeeze. The corrected weld quantifies the strict selection
-- over the whitened family only, because the global form is false at the
-- sharp extremal. The complement dichotomy makes the star obstruction a
-- theorem: a star's complement is its opposite triangle and is never strict.
-- The squeeze producers read no tie hypothesis: a no-strict design pays the
-- jaw budget at every three-slot complement, and a weighted energy floor on
-- a non-strict subset forces a heavy weight inside the subset.
import Gtz.Design.StratumSqueeze
-- Spend the gauge trace criterion and the three newly available vertex-star
-- cells in the exact K4 residual.  The live formula is now outside all six
-- unsigned certificate cells and remains equivalent to the public knife band.
import Gtz.Wave.KFourUnsignedTraceWiring
-- Spend all four pendant cells around the `{2, 3}` matching.  Together with
-- the six previous unsigned cells this is the full ten-cell minor atlas; the
-- second coverage refuter inhabits the newly removed region exactly.
import Gtz.Wave.KFourPendantAtlasWiring
-- Spend the seven remaining path-tree cells.  The resulting seventeen-cell
-- union attaches a moduli-only certificate to every one of the sixteen K4
-- spanning trees and remains exactly equivalent to the public knife band.
import Gtz.Wave.KFourRowCertificateWiring
-- Convert failure of the seven path cells into explicit nonnegative adjugate
-- witnesses and Gershgorin bad-row alternatives, and expose that finite ledger
-- in the exact K4 residual.
import Gtz.Wave.KFourZMatrixWiring
-- Reverse the bad-budget ledger into seven existential-free polynomial cells.
-- Any one of these three-inequality cells recovers its path minor certificate
-- and therefore dispatches a strict K4 spanning tree directly.
import Gtz.Wave.KFourPolynomialBudgetCells
-- Complete the Z-matrix ledger for the nine earlier minor cells and join it
-- to the seven missing paths.  The exact A3 residual now carries a full
-- nonnegative dual witness, bad row, and cleared budget for every spanning
-- tree, rather than only for the seven paths added by the row atlas.
import Gtz.Wave.KFourAllTreeZMatrixWiring
-- Identify the design-side whitening-family selector with both strict chart
-- coverage and the exact all-tree Z-obstructed A3 residual.
import Gtz.Wave.KFourFamilySelectionWiring
-- The Gershgorin washout: one rational chart point satisfies the bad-row
-- condition of all sixteen spanning trees while nine trees are strictly
-- dominating.  The sixteen-row necessary system cannot decide coverage, so
-- a covering proof must consume more of each dual witness than its row.
import Gtz.Design.GershgorinWashout
-- Recover the information discarded by the Gershgorin projection on all seven
-- paths in the row atlas.  Alternating path signs identify each unsigned
-- Z-form exactly with a pullback of the chart gap, so a full dual witness at a
-- weak path supplies a nonzero kernel direction of the actual gap.  The exact
-- A3 registry formula consumes the resulting conditional saturation ledger.
import Gtz.Wave.KFourDualSaturation
-- Saturate the five earlier K4 paths as well: the band tree and four pendants.
-- Joined to the seven-path ledger above, all twelve path trees now carry exact
-- nonnegative Z-kernels pulled back to actual chart-gap kernel directions.  The
-- four vertex stars are the remaining sign-frustrated tree type.
import Gtz.Wave.KFourPriorPathDualSaturation
-- Classify the realized weak K4 tree after all twelve path saturations.  A
-- weak path now arrives with its actual pulled-back nonzero kernel direction;
-- the only alternative is one of the four sign-frustrated vertex stars.
import Gtz.Wave.KFourPathStarResidual
-- Compose every realized path kernel with the chart pointer theorem.  The path
-- branch now names an outside repair label whose every host selection reads
-- strictly positively on the original path's null direction.
import Gtz.Wave.KFourPathPointerResidual
-- Spend the pointer on its four-edge window.  Every saturated weak path now
-- yields a strict tree, the exact final-rung pivot wall, or two independent
-- window-kernel directions; successful deletions are removed before the
-- resulting residual formula reaches the registered A3 joint.
import Gtz.Wave.KFourPathWindowDichotomy
-- The chart gap is antitone in each selected weight, so strictness moves down
-- in weight and a covering of the chart slice covers the full cone of weight
-- sum at most one. The probe behind the module: the K4 covering fails on the
-- open orthant from weight sum 6/5 on the symmetric ray, but adversarial
-- descent over uncovered points stalls at weight sum 1.0805 — the chart slice
-- carries interior slack, and certificates below that loss are admissible.
import Gtz.Design.ChartWeightMonotone
-- The kernel pointer and the chart exchange identity. A selection that reads
-- nonpositively at a nonzero probe names an outside kappa-argmax pointer, and
-- every selection through the pointer reads strictly positively at the same
-- probe. The pointer is the repair step of the weak-to-strict obligations;
-- the directed probe refuted the hosting conjecture, so it is not a selector.
import Gtz.Design.KernelPointer
-- The star sign rigidity. In the balanced gauge every star gap pairs into a
-- matrix with strictly positive off-diagonals, so a weak-not-strict star has
-- a kernel probe whose tree readings carry both signs, and the star gap is
-- strictly positive on the nonnegative reading orthant. The four instances
-- carry explicit basis and dual vectors, and every kernel probe hands the
-- landed outside pointer.
import Gtz.Design.StarSignRigidity
-- The star kernel and generic pointer remove the path/star distinction from
-- A3. Every weak K4 tree is either already strict or reaches the same exact
-- pointer-window pivot wall or corank-two wall.
import Gtz.Wave.KFourTreeWindowResidual
-- Pull a singular pointer-window kernel back through its positive rank-one
-- update.  The A3 corank wall now exposes two independent kernels of the
-- original PSD tree gap, and the incoming pointer is orthogonal to the second.
import Gtz.Wave.KFourTreeWindowCorankReduction
-- Eliminate the corank-two wall on all twelve K4 path trees.  Their exact
-- injective pullbacks are irreducible PSD Z-matrices, whose kernels cannot
-- contain two noncollinear vectors.  The singular A3 branch is now star-only.
import Gtz.Wave.KFourPathCorankCollapse
-- Spend the generic unsigned trace theorem at the two landed three-lines
-- expansions.  The exact A2 residual is now outside both minor cells and both
-- one-inequality trace cells.
import Gtz.Wave.ThreeLinesUnsignedTraceWiring
-- The five moved `Z/3` orbits now carry the same one-inequality trace engine.
-- Certificates are checked on transformed chart masses and transported back;
-- the exact A2 residual is outside all seven orbit cells.
import Gtz.Wave.ThreeLinesMovedOrbitTraceWiring
-- The three-lines family weld: the dischargeable A2 joint.  Strict selection
-- over the whitened fundamental-domain family alone discharges the committed
-- A2 axiom, and every dominator of a realizing design is off the three
-- dependent lines.
import Gtz.Design.ThreeLinesFamilyWeld
-- The star amplified exchange: a weak-not-strict star hands a kernel probe
-- whose amplifying triangle label strictly beats two star labels in squared
-- reading, and the amplified exchange reads positively at the probe when the
-- incoming boost quotient is at least the outgoing one.
import Gtz.Design.StarAmplifiedExchange
-- The wall collapse. At the corank-two wall the window kernel collapses into
-- the tree kernel orthogonal to the pointer, so the tree gap kills a plane and
-- a distinct second outside pointer arrives. At the pivot wall the pointer's
-- own deletion pivot joins the three wall pivots at one. The mixed-only plane
-- classification identifies the strictly one-signed normals.
import Gtz.Design.WallCollapse
-- The star-only law of the corank-two wall. The two-kernel rank collapse
-- makes the tree gap a nonnegative rank-one atom, the six chart coefficients
-- take the closed form (-z0z1, -z0z2, -z1z2, z0s, z1s, z2s), and the chart
-- signs admit that form only at the four vertex stars. The corank-two wall
-- is empty over the twelve path trees, and the corank branch of the gap
-- residual always carries a star.
import Gtz.Design.StarOnlyLaw
-- The star-corank closure platform. The swap quantifier collapses to one
-- singleton inequality, the exchange bookkeeping reads any selection at a
-- kernel probe as incoming minus outgoing boosts, the gauge-star wall gets
-- its one-signed normal form, and the double-pointer package hands a second
-- star positive at both kernel directions. The vacuity target names the
-- closure route against the atlas silence of the antecedent stack.
import Gtz.Design.StarCorankClosure
-- The star-wall family coordinates and the balanced case of the vacuity
-- target.  The six wall equations pin the triangle masses and the tree boost
-- identities by a positive axis, and the balanced case fires the vertex-a
-- star cell of the minor atlas with a determinant slack factor near three.
import Gtz.Design.StarWallVacuity
-- The heavy weight cap of the gauge star wall.  The landed balanced case
-- asks every sensitive weight to be at most one sixth.  That bound is not
-- sharp: the same term-bound architecture reaches three sixteenths, and the
-- exact wall threshold is (3 - sqrt 3) / 6 at the symmetric axis.
import Gtz.Design.StarWallHeavyCap
-- The sharp weight cap of the gauge star wall.  The joint bound replaces the
-- term bound and reaches the exact threshold: the worst-demand determinant is
-- the sharp wall polynomial times the two triangle axes and the axis sum, and
-- every coefficient of that polynomial is positive exactly when the boost
-- quotient clears two plus the square root of three.  The named caps are one
-- fifth and four nineteenths.
import Gtz.Design.StarWallSharpCap
-- The joint firing region of the gauge star wall.  The two inside boost
-- quotients and the two outside dust fractions move independently, so the
-- three minors read as one joint gap.  Every landed cap is the diagonal
-- slice, and the two named instances lie strictly outside the sharp box.
import Gtz.Design.StarWallJointRegion
-- The two balanced mirrors: the vertex-b and vertex-c stars fire when their
-- axis coordinate is maximal and their four weights are at most one sixth.
import Gtz.Design.StarWallMirrors
-- The star-wall transport: the vertex four-cycle lifts to a unimodular chart
-- congruence, the corank-two wall data transports along it, and the four star
-- walls cycle onto the gauge wall. A strict-tree law at the gauge wall alone
-- covers every star wall; per-family case work at the other stars is not
-- necessary.
import Gtz.Design.StarWallTransport
-- Wire the two final K4 walls to their strongest landed interfaces.  The
-- positive-definite window now carries all four large pivots; the singular
-- vertex star carries a nonnegative rank-one gap and two distinct repair
-- pointers.  The resulting A3 formula is exactly equivalent to the star-only
-- residual.
import Gtz.Wave.KFourStarWallWiring
-- Spend the landed amplified exchange on every surviving vertex star.  The
-- singular wall now carries both exact exchange readings and the exhaustive
-- alternative: a positive exchange reading, or a strict two-sided boost-ratio
-- reversal.
import Gtz.Wave.KFourStarAmplifiedWallWiring
-- Retain the combinatorial content of the star amplification: both repaired
-- selections are among the sixteen K4 spanning trees.  This avoids treating a
-- positive reading on a possibly dependent card-three set as a tree witness.
import Gtz.Wave.KFourStarExchangeTreeWiring
-- Correct the last amplified-star interpretation at the corank-two wall.
-- Every one-slot repair remains non-positive-definite: the original kernel
-- plane always contains a nonzero vector orthogonal to the incoming direction.
-- The positive exchange reading is therefore a stratifier, not a selector.
import Gtz.Wave.KFourStarSingleExchangeRefusal
-- Spend the balanced gauge-star vacuity theorem under the atlas-silence
-- antecedent.  The surviving family now has a nonmaximal first axis coordinate
-- or a strictly heavy weight in one of the four vertex-a slots.
import Gtz.Wave.KFourStarBalancedVacuityWiring
-- Spend all three balanced star-wall mirrors.  Atlas silence now couples the
-- maximal positive axis coordinate to a heavy weight in its exact four-slot
-- vertex-star cover, while remaining equivalent to the registered A3 formula.
import Gtz.Wave.KFourStarMirrorVacuityWiring
-- Retain the three maximal-axis certificates simultaneously instead of
-- selecting one branch.  Tied maximal axes now force either two distinct
-- weights above one sixth or a heavy label on the exact opposite edge; the
-- fully symmetric axis always forces two distinct heavy labels.
import Gtz.Wave.KFourStarAllMaxHeavyWiring
-- The pivot-wall vacuity target and the two-wall reduction. The pivot
-- branch and the star branch of the registered residual each die against
-- atlas silence once their vacuity laws hold, so the two laws together
-- discharge the registered A3 proposition and the family selection.
import Gtz.Design.PivotWallVacuity
-- The pivot balance law: at a strict gap the coefficient-weighted inverse
-- readings sum to three.  The full selection is always strict, its pivots
-- average three fifths, and the descent to a strict tree stalls only at a
-- priced five-edge or four-edge wall — the descent trichotomy.
import Gtz.Design.PivotBalanceLaw
-- The descent port: the full-selection descent needs only that the six
-- directions span, so every spanning chart inherits it.  The three-lines
-- chart does span, and its descent lands a card-three strict selection or a
-- stalled card-four selection — the A2 conclusion under one stall branch.
import Gtz.Design.ThreeLinesDescentPort
-- Identify the exact object-level closure of that remaining branch.  On the
-- fundamental three-lines domain, weak-to-strict tie-freeness is equivalent to
-- escaping every stalled positive card-four set, and the escape feeds both the
-- family weld and the exact registered A2 residual.
import Gtz.Wave.ThreeLinesStallEscapeWiring
-- Split the final K4 residual into two callable components.  Exact four-cycle
-- transport identifies all four corank-two vertex-star walls with the one
-- gauge-star wall; solving that canonical wall together with the four-pivot
-- window wall discharges A3 and the design-side K4 family selector.
import Gtz.Wave.KFourGaugeStarTransportWiring
-- Spend the centered four-set balance and exact self-pivot update at the
-- independent pivot wall.  The former direct wall closure is now exactly the
-- conjunction of a recurrent exchanged-four-set closure and a strict
-- half-priced five-set endpoint closure, wired through A3 to family selection.
import Gtz.Wave.KFourPivotStallPropagationWiring
-- Collapse the priced five-set endpoint onto its exact zero-cross locus.  The
-- inserted edge is orthogonal to the original tree kernel and preserves that
-- kernel in the exchanged four-set; the narrowed endpoint closure remains
-- exactly equivalent to the former pivot propagation route.
import Gtz.Wave.KFourPivotEndpointOrthogonalityWiring
-- Classify the endpoint's zero-voltage locus completely.  A second zero edge
-- is adjacent (hence a forbidden zero triangle) or opposite (hence an
-- alternating checkerboard whose pointer window has negative determinant).
-- Therefore the inserted edge is uniquely orthogonal, and the live pivot/A3
-- residual is exactly a one-edge contraction plus the recurrent four-stall.
import Gtz.Wave.KFourPivotEndpointContractionWiring
-- The three-lines wall architecture.  The chart is a triangle: three
-- coordinate labels and three join labels.  At a rank-one wall the six chart
-- coefficients are pinned by the axis, the three join coefficients are the
-- pairwise axis products, and their product against the slide is a square.
-- The parity of the selected join labels is therefore forced by the sign of
-- the slide, which excludes half of the twenty triples at every slide.
import Gtz.Design.ThreeLinesWallArchitecture

-- Stall confinement.  A stall is a positive definite selection every label of
-- which carries chart ladder pivot at least one, so no single deletion keeps
-- positive definiteness.  The pointer window of a K4 pivot wall is exactly a
-- four label stall, and the law confines every positive definite spanning tree
-- out of that window: the winner always meets the two label complement.
import Gtz.Design.StallConfinement
-- The unified stall law and the five-stall elimination.  A stalled selection
-- of k labels prices its complement by k - 4, so the full selection never
-- stalls, the five-edge price is the k = 5 instance, and the four-edge law is
-- the k = 4 instance.  The landed insertion law then deletes the five-edge
-- branch of the descent trichotomy: every chart point carries a strict
-- spanning tree or a stalled four-edge selection.
import Gtz.Design.PivotArmClosure
-- The card-four equivalence and the univ-descent law.  A strict spanning
-- tree exists exactly when a non-stalled positive definite four-edge
-- selection exists, so the stalled branch repackages the chart statement
-- rather than reducing it.  Every four labels hold one droppable from the
-- full selection, and a matching plus any edge is a spanning tree.
import Gtz.Design.CardFourStallEquivalence
-- The type split of a stalled four-edge selection.  A stall is a minimal
-- positive definite set, it carries an outside label priced at pivot one,
-- and its complement is a perfect matching or it contains a triangle.
import Gtz.Design.StallTypeSplit
-- The two-meeting-lines transversals price their complements.  Each of the four
-- transversal complements is the shared atom together with the two unused
-- private atoms, so a failing transversal hands the universal needle to a set
-- containing the shared atom.  The needle's complement law is weakened here
-- from a tight direction to a nonpositive one, which is what a failure of
-- positive definiteness supplies.
import Gtz.Design.TwoMeetingLinesNeedle
-- The complement-leverage criterion and the one-line free triple. The
-- universal needle prices a failing selection from below and Cauchy-Schwarz
-- caps the same complement readings from above, so a selection whose
-- complement carries leverage sum below (1 - cap) / cap dominates strictly.
-- The one-line instance closes the ten-candidate residual through its free
-- triple whenever the three line atoms stay light.
import Gtz.Design.OneLineComplementCap
-- The complement-leverage criterion at two meeting lines, and the normal
-- needle. Only one of the four transversal complements need be light, so the
-- effective leverage sum is the shared atom plus the lighter private atom of
-- each line. At a line normal the whole universal floor falls on the
-- complement, so the criterion never fires at a line and each normal picks a
-- private atom of the other line.
import Gtz.Design.TwoMeetingLinesComplementCap
-- The joint firing region at the two remaining vertex stars.  The two clearing
-- identities are stated on opaque scalars, so the vertex-a reading holds at the
-- other two axis slots with the centre moved and the pinned floor moved with it.
import Gtz.Design.StarWallJointMirrors
-- The exchange criterion and the price of a refused exchange.  Dropping a
-- selected label and adding an outside one is an erasure at the base which
-- holds both, so the ladder rung decides every exchange.  A four-edge selection
-- refusing all its exchanges into one outside label pays for it at the other,
-- and refusing them at both puts both outside pivots above one.
import Gtz.Design.ExchangeCriterion
-- The row certificates of the six residual cells.  The three vertex stars miss
-- a thin region, and what carries it is one orbit of the wall's own symmetry:
-- the symmetric group on the three vertices other than the wall centre.  Every
-- cell matrix is a symmetric Z-matrix, so one positive vector and three linear
-- row readings replace the three minors at each of the six trees.
import Gtz.Design.StarWallResidualRows

-- The Parseval complement criterion.  The leverage criterion bounds the
-- complement's squared readings by its leverage sum, which discards the
-- weights; Parseval computes the same quantity exactly, so the complement's
-- WEIGHTED leverage is what has to stay small.  The cap is then spent once,
-- on the selection's own side, and the criterion fires where the leverage
-- criterion is provably silent.
import Gtz.Design.ParsevalComplementCriterion

-- The Parseval criterion at the two meeting lines.  Each of the four
-- transversal complements is the shared atom with the two unused private
-- atoms, and the conclusion is a disjunction, so one light complement closes
-- the residual.  The weakest hypothesis takes the lighter private of each
-- line, and the two lines choose independently.
import Gtz.Design.TwoMeetingLinesParsevalCap
-- The cross-energy law and the master exchange formula.  A swap is one
-- inequality between an inverse cross term and two pivots, and the squared
-- cross terms of any label into a selection exceed that label's own pivot.
-- The pivot balance is an identity and cannot bound an inside pivot from
-- above; the strict gain here is geometric and enters through the mass
-- moment matrix.
import Gtz.Design.CrossEnergyLaw

-- The triangle-normal readings of the K4 chart.  Each of the four triangles
-- has a normal on which its three labels read zero, so the gap reads one
-- boost sum against one mass sum.  A positive definite selection therefore
-- carries selected boost above the complementary mass, and a spanning tree
-- meeting the star in one label needs that label's boost above the whole
-- star mass.  No wall hypothesis is used.
import Gtz.Design.TriangleNormalReading
-- The selected-maximum weight criterion.  Only the weights INSIDE a selection
-- are used, so the global cap is replaced by the selection's own maximum, and
-- the criterion fires wherever the capped one does and beyond.  Parseval makes
-- the complement's weighted readings exact at an orthogonal probe, so the free
-- triple of the one-line stratum carries weighted leverage at least one and the
-- line carries at most two.
import Gtz.Design.WeightedFormCriterion
-- The excess threshold of a four-edge stall.  The pivot balance turns the total
-- inside excess into the weight-weighted pivot sum of all labels, and the small
-- excess exchange then fires below three halves.  The exact cross energy law
-- keeps the mass moment term the landed inequality discards, which sharpens the
-- refused exchange price from the entering pivot alone to that pivot plus its
-- moment form.
import Gtz.Design.ExcessThreshold

import Gtz.Wave.KFourPivotEndpointStarWiring
-- The recurrent pivot package carries two adjacent positive-definite four-sets.
-- They cannot both have perfect-matching complements, so the recurrent type-A
-- branch reduces to a triangle stall.  The resulting contextual triangle law,
-- classified star endpoint, and gauge wall wire directly into A3.
import Gtz.Wave.KFourPivotRecurrentTriangleWiring

-- The tight base triple: kernel rigidity and the exact energy transfer.
-- A weakly dominating selection annihilates its tight directions, and Parseval
-- turns a tight reading into an exact energy identity against the complement.
import Gtz.Design.TightBaseRigidity

-- The type-A exchange obstruction.  An exchange out of a four-cycle always
-- lands on a triangle, and it never holds both complement labels.  A probe
-- found type-A stalls where no exchange is positive definite, and every escape
-- there held both complement labels.
import Gtz.Design.TypeAExchangeObstruction

-- Parseval read as a bilinear form at the two line normals leaves one term.
-- The open label carries the angle between the two planes, and the cross
-- product of the normals pins the shared label up to a single scalar.
import Gtz.Design.TwoMeetingLinesRigidity

-- The gauge wall admits only the atlas.  Two non-collinear kernel vectors of
-- the corank-two star gap leave a nonzero probe orthogonal to one more
-- direction, and that probe reads every selection with at most one triangle
-- label nonpositively.  The nine atlas cells are exactly the spanning trees
-- that survive, and the wall consumes a shaped card-four stall escape.
import Gtz.Design.GaugeWallAtlasEquivalence

-- Conditional rank-one witnesses in the three-lines chart.  This is not a
-- global 7/10 split: under an explicit nonnegative rank-one gap hypothesis,
-- the wall product law fixes join parity and leaves seven positive-slide or
-- ten negative-slide off-line triples.
import Gtz.Wave.ThreeLinesRankOneWitnessClassification

-- Every direction outside a card-four K4 selection is a signed sum of two
-- selected directions.  Scaling transports the circuit identity into both
-- slots of the inverse-cross matrix, so the type-A and type-B refusal systems
-- have no free outside cross terms.
import Gtz.Wave.KFourOutsideDecomposition

-- Polarise the K4 cross-energy law across both labels outside a card-four
-- selection.  The selected cross Gram, after subtracting the inverse cross
-- and the two pivots, has strictly positive determinant; this retains the
-- mixed term discarded by the scalar refusal estimate.
import Gtz.Wave.TwoOutsideMomentLaw

-- Compose the two scalar refusal prices with the strict mixed-moment
-- determinant.  Failure of the resulting two-label envelope produces an
-- explicit positive-definite exchange, and the card-four wrapper extracts its
-- two outside labels automatically.
import Gtz.Wave.TwoOutsideRefusalLaw

-- The arithmetic content of the line-normal blind spot.  At a pair the normal
-- is flat against, both heights vanish, so the lift demand is the shadow-gap
-- determinant and the whole lift margin factors through it.  The blind spot's
-- negated conjunction then becomes one inequality on the design's invariants.
import Gtz.Design.BlindSpotArithmetic

-- The weight-discounted excess.  Splitting the exact cross-energy law over the
-- selection and its complement moves the selected part of the weighted moment
-- to the left, so the price of a refused exchange reads against the discounted
-- excess.  The discounted excess is strictly smaller than the plain excess, and
-- the criterion is incomparable to the moment-form one.
import Gtz.Design.DiscountedExcess

-- The global trace floor.  Every landed reading of the chart gap fixes one
-- selection; this one reads all labels at once.  The weights are a probability
-- vector, so a weighted average of the trace ratios cannot exceed the largest
-- of them, and the label attaining it sits in a positive-trace selection.  The
-- trace is the only one of the three triple invariants that is linear in the
-- selection, which is why the same average does not reach the other two.
import Gtz.Design.GlobalTraceFloor

-- The type-A exchange reduction.  One positive definite one-label exchange out
-- of a four-cycle stall finishes the type-A case: the exchange drops to a strict
-- spanning tree, or it is itself a stall containing a triangle.  The exchange
-- hypothesis is false on the general chart and measured true on the gauge wall.
import Gtz.Design.TypeAExchangeReduction

-- The measured gauge-wall exchange is false even under the complete corank
-- package.  An exact rational point has a positive-definite stalled four-cycle,
-- rejects all eight adjacent exchanges, and still carries two nonlocal strict
-- trees.  The refutation identifies the correct type-A producer as nonlocal.
import Gtz.Design.GaugeWallTypeAExchangeRefutation

-- The exchange master inequality is also the exact determinant multiplier.
-- Forward and reverse positive exchanges have reciprocal multipliers, giving
-- the finite card-four exchange graph a multiplicative potential.
import Gtz.Wave.ExchangeDeterminantPotential

-- The priced pivot endpoint is not independent: its positive-definite pointer
-- window is a vertex star plus a chord, hence contains a triangle.  The complete
-- pivot wall is therefore equivalent to the contextual triangle-stall closure.
import Gtz.Wave.KFourPivotTriangleClosure

-- The final A3 composition has two mathematical inputs: close all triangle
-- stalls, and supply one exchange from a type-A stall on the gauge wall.
-- Together they close both terminal walls and the registry-facing selector.
import Gtz.Wave.KFourTriangleEndgame

-- The repaired A3 endgame.  It replaces the refuted exchange producer by a
-- direct type-A wall closure, proves the exact gauge/type-A equivalence once
-- triangle stalls are closed, and wires the honest pair through every public
-- K4 consumer while retaining a compatibility map from the obsolete route.
import Gtz.Wave.KFourTypeANonlocalEndgame

-- The triangle stall carries one free pivot.  A four-edge selection holds at
-- most one triangle, so erasing its single non-triangle label returns the
-- triangle, which is never strict.  The ladder equivalence then forces that
-- label's pivot to reach one from positive definiteness alone, and the shared
-- bottleneck of both terminal walls needs only three pivot conditions.
import Gtz.Wave.KFourTriangleStallSharpening

-- The descent port at every design.  A weighted design is already a chart
-- point of its own atom family, with the mass equal to the weight, so the
-- chart gap is the design's own gap and Parseval discharges the span
-- hypothesis.  The full-selection descent therefore holds at EVERY design of
-- EVERY stratum, with no chart construction and no pattern hypothesis.  Under
-- the two-meeting-lines blind spots the card-three branch lands the four-way
-- transversal disjunction outright.
import Gtz.Design.DesignDescentPort
-- The no-strict ledger forces a card-four stall.  Several registry residuals
-- assume outright that no card-three subset dominates strictly.  That ledger
-- denies the descent's first branch, so it forces the second, and a tie is
-- exactly such a design.  A stall escape therefore proves tie-freeness.
import Gtz.Design.TieStallReduction

-- The combinatorial spine of the three-lines chart.  Each dependent triple is an
-- explicit circuit, the coordinate labels lie on two circuits and the joins on
-- one, and a card-four selection holds at most one line -- so the fifteen split
-- as nine and six, not as the three and twelve of the K4 chart.
import Gtz.Design.ThreeLinesCircuitSpine

-- Counting positive definite sets at a card-four stall.  A strict triple already
-- supplies three non-stalled four-sets, so the observed floor of three is the
-- image of the floor of one.  At a stall every strict triple leaves the stall,
-- and extending it by a complement label reaches a non-stalled four-set holding
-- BOTH complement labels -- so the complement-restricted count is equivalent to
-- the chart statement, not a reduction of it.
import Gtz.Design.StallComplementCounting

-- The complement-pair escape.  A stall is minimal, so every strict triple leaves
-- it and meets the two-label complement; extending by a complement label reaches
-- a non-stalled positive definite four-set holding BOTH complement labels.  The
-- equivalence reformulates the stall branch over SIX selections instead of
-- twenty, generically in the direction family, so the K4 chart, the three-lines
-- chart and the trivial chart of a design all consume it.
import Gtz.Design.ComplementPairEscape

-- The complementary sum law.  The chart gap of a selection and the gap of its
-- complement add to a matrix that does not mention the selection, with
-- coefficient m (1 - 2 w) / w.  Weights sum to one, so at most one label sits
-- above weight one half and the sum is generically positive definite: two
-- complementary selections then never fail at the same probe.
import Gtz.Design.ComplementarySumLaw

-- The inverse-trace escape.  The landed trace identity multiplies the Parseval
-- split of the gap by its own inverse, so every consequence carries a weight.
-- Dropping Parseval reads the inverse alone: the unweighted pivot sum over a
-- base set is the rank plus the trace of the inverse gap.  A stall prices that
-- trace from below by the excess cardinality, and the contrapositive is a
-- division-free producer of a dominating subset.
import Gtz.Design.InverseTraceEscape

-- The kernel law of the gauge star wall.  The three triangle directions read
-- zero at the all-ones probe, so the full-selection gap carries that probe to a
-- multiple of the axis alone.  The inverse axis reading is then pinned at one,
-- the three triangle pivots sum to exactly two, and the weighted star deficiency
-- exceeds one, which puts at least two star pivots below one.
import Gtz.Design.GaugeWallKernelLaw

-- The division-free stall locus.  The inverse-trace law is the trace of a
-- vector statement: clearing the pivot of its division makes the adjugate
-- reading of a label a polynomial in the selected atoms, and a base set stalls
-- exactly when every reading clears the determinant.  Summing the readings
-- returns the inverse-trace price with no inverse anywhere, and Sylvester puts
-- the whole locus in the Gram matrix of the selected labels.
import Gtz.Design.StallLocus

-- The card-four split of the line strata and the exact normal reading.  At a
-- probe every line atom reads zero on, the gap of any selection reads its free
-- atoms alone.  The fifteen card-four selections split three, nine and three by
-- line atoms held, no card-four selection holds both meeting lines, and a
-- whole-line selection needs its single free atom to beat the probe energy --
-- while the unit law caps the same reading, so the pin yields only weight < 1.
import Gtz.Design.LineStrataCardFourSplit

-- The chart inverse-trace law.  A chart gap subtracts the MASS matrix, not the
-- identity, so the design-level law does not transport verbatim: the chart
-- pivot sum is the rank plus the trace of the inverse gap against the mass
-- matrix.  A stalled selection prices that trace by its excess cardinality, and
-- the adjugate clears the division.  At the trivial chart the mass matrix is
-- Parseval's identity and the design-level law returns.
import Gtz.Design.ChartInverseTrace

-- The axis law of the three-lines chart.  The three dependent lines are the
-- three coordinate planes, so their normals are the coordinate axes.  Reading
-- the gap there collapses the six-term form to three terms, each line dies at
-- its own axis, and the corner minor of the landed Sylvester criterion is
-- revealed to be one of those readings.  The free triple meets every axis in
-- two labels and the vertex triple in one, which is the structural reason the
-- free triple dominates far more often.
import Gtz.Design.ThreeLinesAxisLaw

-- The complement form law.  A selection's gap is positive definite exactly when
-- the complement form is positive at every coefficient vector supported on the
-- labels the selection OMITS.  The content is one completed square: at every
-- probe the bracket splits into a residual sum over the omitted labels and the
-- complement gap form.  Generic in the size, in the direction family and in the
-- omitted set, so it serves every chart and the trivial chart of a design.
import Gtz.Design.ComplementFormLaw

-- The obsolete matching-star exchange interface.  The exact rational refuter
-- proves that the proposed four adjacent exchanges can all fail while nonlocal
-- strict trees exist, so this import is retained only as a negative API and a
-- guard against reviving the false local route.
import Gtz.Design.GaugeWallStarErasure

-- The gauge-wall triangle-star descent.  Five-set stall pricing raises each
-- stalled triangle erasure above the full-pivot threshold 2/3, while the three
-- triangle pivots sum to exactly two.  Hence one triangle erasure descends; the
-- gauge rank obstruction forces its second omitted label to be a star.  The
-- resulting nine shaped stalls are proved exactly equivalent to canonical
-- gauge-wall closure.
import Gtz.Design.GaugeWallTriangleStarDescent

-- The exact two-wall A3 endgame: contextual triangle stalls on the pivot wall
-- plus the nine triangle-star complementary stalls on the gauge wall.  This
-- package is equivalent to the former gauge-plus-pivot closure and feeds the
-- public knife band, family selector and every-point strict-tree consumers.
import Gtz.Wave.KFourTriangleStarStallEndgame

-- The residual pairing law.  At the trivial chart of a design the complement
-- form collapses onto a fixed symmetric six-by-six pairing read off the FULL
-- selection alone, the identity less the inverse Gram of the atoms against the
-- full gap.  One inverse then decides every selection by a principal minor: a
-- card-four selection omits a pair and reduces to two scalar inequalities, and
-- the no-strict ledger says no principal three-by-three minor is positive
-- definite.  The diagonal is the full-selection pivot gap.
import Gtz.Design.ResidualPairingLaw

-- The flat-split criterion, the whole-line margin, and the refutation of the
-- rank-two weld.  At a unit normal killed by every flat atom, a selection's gap
-- is positive definite exactly when the selected labels OUTSIDE the flat set
-- carry more than one unit of squared height and their cross reading is beaten
-- by the excess times the plane reading.  One equivalence reads every class of
-- both line strata.  A single outside label gives the exact whole-line margin,
-- and the escape there is a planar DROP of one rank-one term.  That drop
-- statement is FALSE at exactly unit atoms: the trine strictly dominates the
-- identity of the plane while no pair of it dominates even weakly, so heaviness
-- does not weld the flat atoms to rank-two GTZ.
import Gtz.Design.WholeLineMarginCriterion

-- The complement form at one label and at a pair.  Taking the coefficient
-- vector at a single omitted label kills the quantifier outright: every label a
-- positive definite selection omits carries full pivot below one.  At a pair the
-- complement form is a binary quadratic form, so a card-four selection is two
-- polynomial inequalities.  The leverages of the slack Laplacian total the rank
-- three and the weights total one, so at least three labels always survive the
-- pivot exclusion and the omitted triple of a card-three selection exists.
import Gtz.Design.ComplementPairCriterion

-- The full-selection pivot Gram is a co-weighted idempotent.  Parseval reads the
-- full gap as the co-weighted atom sum, so inserting it between two inverses
-- collapses one of them and the Gram squares to itself under the co-weights.
-- The diagonal of that law prices a pivot by its own row energy, which caps
-- every full-selection pivot at the reciprocal of its co-weight.  The cap is
-- rigid: an atom that attains it has every cross pivot zero.
import Gtz.Design.PivotGramIdempotent

-- The complement leverage law, at the design level.  A selection's gap is
-- positive definite exactly when the complement form is positive at every
-- coefficient vector supported on the labels the selection OMITS.  The content
-- is one algebraic bracket, true at every probe with no positivity and no
-- inverse, evaluated at the dual probe.  No chart, no whitening, no square
-- root, generic in the size and the rank.  The diagonal of the form is the
-- full-selection pivot, and the trace identity at univ caps the labels of pivot
-- one or more by the rank, so at (6,3) three labels always sit below one.
import Gtz.Design.ComplementLeverageLaw

-- The gauge-wall complement block.  The rank-one wall kills the axis component
-- of every triangle direction, leaving an exactly solvable weighted triangle
-- Laplacian.  Its inverse form gives a positive signed rank-one triangle block
-- in the complement matrix.  Consequently the nine triangle-star card-four
-- candidates each reduce to one strict pair-minor inequality, while omitting
-- two triangle labels is impossible.
import Gtz.Wave.GaugeWallTriangleComplementBlock

-- The normal budget of a flat set.  At a unit normal that every flat atom
-- kills, Parseval carries the whole probe energy to the labels OUTSIDE the flat
-- set, so the unweighted sum of the same squared readings exceeds one and the
-- complement always clears the excess condition of the flat split.  When the
-- complement carries three labels the sharper statement holds: fix any one of
-- them and one of the two pairs containing it already clears the excess, priced
-- by the two remaining co-weights.  The excess discharged, the criterion
-- collapses to its plane inequality alone.
import Gtz.Design.FlatNormalBudget

-- The gauge wall cuts the spanning tree list from sixteen to nine.  The
-- triangle principal block of the complement matrix is a positive multiple of
-- the rank-one matrix generated by the sign pattern (1,-1,1), so the complement
-- form vanishes at an explicit nonzero vector supported on any TWO triangle
-- labels.  A selection whose omitted set carries two triangle labels is
-- therefore never positive definite, at every omitted cardinality.  Spent on
-- the sixteen spanning trees this leaves exactly the nine that carry two
-- triangle edges, and excludes the wall itself together with six others.
import Gtz.Wave.GaugeWallTriangleTreeReduction

-- The normal leverage floor and the line cap.  The full-selection gap is the
-- slack Laplacian, so its energy at a probe is the slack-weighted sum of
-- squared readings and every label the probe kills drops out.  Cauchy-Schwarz
-- through the resolvent prices each surviving square by that label's own
-- inverse form times the same energy, and the energy divides out: the labels
-- the probe sees carry at least one unit of leverage.  Subtracting from the
-- rank caps a flat set at two.  A three-point line has a common normal, so no
-- line can fill the complement of the low-pivot set -- filling it costs three
-- units of leverage plus weight and a line has less than three.  Some triple of
-- low-pivot labels therefore leaves an independent selection.
import Gtz.Design.NormalLeverageFloor

-- The three-label complement criterion.  Restricting the complement form to
-- three omitted labels gives an explicit ternary quadratic form, so positive
-- definiteness is equivalent to one positive corner, one pair minor, and one
-- determinant.  On the gauge wall the triangle corner is automatic and the
-- rank-one triangle block has already cut the tree census to nine; consequently
-- closing the wall is exactly equivalent to a finite scalar cover by the nine
-- remaining pair-minor/determinant tests.
import Gtz.Wave.ComplementTripleCriterion

-- The omitted-label pivot exclusion and the shared atom of two meeting lines.
-- The complement leverage law reads a selection's gap on the labels it OMITS,
-- and at a single omitted label the complement form is one minus that label's
-- full-selection pivot.  Supporting the coefficient vector at one label kills
-- the quantifier: a positive definite selection forces EVERY label it omits
-- below unit pivot.  All four two-meeting-lines transversals omit the shared
-- atom, so a strict transversal forces the shared atom below unit pivot, and a
-- design whose shared atom carries unit pivot or more admits no transversal.
import Gtz.Design.SharedAtomPivotExclusion

-- The cross budget of a flat set.  Parseval has an off-diagonal block, and at a
-- plane probe orthogonal to a normal that every flat atom kills, the weighted
-- MIXED readings of the complement sum to zero.  The cross reading of the plane
-- inequality therefore equals its own deficiency-weighted form, exactly as the
-- excess does.  Cauchy-Schwarz against those weights is then the obvious route
-- and it is dead: its majorant exceeds the plane surplus by exactly the flat
-- set's own weighted plane energy, so the route closes only at probes the flat
-- set already kills.  The second section verifies the one fully specified datum
-- of the stage-4 record, whose in-plane line form is isotropic at 11/20 under
-- unnormalized line directions and is not isotropic under normalized ones.
import Gtz.Design.FlatCrossBudget

-- The load-bearing triple.  The candidate count caps the labels of
-- full-selection pivot one or more by the rank; AT the cap the selection those
-- labels form is positive definite.  A label of pivot one or more cannot be
-- erased from the full selection, so the labels you cannot erase are exactly
-- the ones you keep.  The deficiency budget prices the outside pivot mass by
-- the weight the cap holds, Cauchy-Schwarz through the resolvent prices every
-- outside reading by that mass, weighted Cauchy-Schwarz collapses the omitted
-- combination against it, and the dual probe turns the uniform square bound
-- into a bound on the inverse form.  The residual is one weight comparison.
-- No square root, no spectral theorem, no chart, generic in size and rank.
import Gtz.Design.LoadBearingTriple

-- The complement determinant law.  The complement matrix on a set of omitted
-- labels factors as the boost diagonal times one minus the boost-conjugated
-- frame sandwich, so Sylvester's identity moves the frame across the inverse of
-- the full gap and the inverse factors out of the difference.  The determinant
-- of every complement minor is therefore the determinant of the gap of the
-- selection that omits exactly those labels, scaled by the product of the
-- omitted boosts over the determinant of the full gap.  No positivity is used
-- and the law is generic in the size and in the number of omitted labels.
import Gtz.Design.ComplementDeterminantLaw

-- The cross-leverage budget.  The full-selection gap is the slack Laplacian, so
-- inserting it between the two inverses of a squared inverse form entry cancels
-- one inverse: the slack-weighted energy of a label's whole row of cross entries
-- is its own diagonal entry, and removing the diagonal term leaves the slack of
-- the leverage cap.  That is a ceiling on the cross entries of a row.  A pair of
-- labels fails its two-by-two complement minor only when its cross entry is
-- large, so the ceiling caps the total pivot slack a label can fail against, and
-- a pair whose slacks beat the leverage budget is certified with no cross entry
-- at all.  At six labels the leverages total three, so the whole cross budget is
-- at most three halves.
import Gtz.Design.CrossLeverageBudget

-- The aggregate pivot-load reduction.  A rank-sized selection need not carry
-- unit pivot pointwise: it is already positive definite when the SUM of
-- `(1-weight)*pivot + weight` over the selection reaches the rank.  These loads
-- total rank plus one.  Consequently an unresolved (6,3) design has every
-- triple load in (1,3), every scaled residual diagonal trace in (0,2), at most
-- two labels of pivot at least one, and at least four strictly droppable labels.
-- This is the common scalar residue shared by every rank-three stratum.
import Gtz.Wave.PivotLoadScoreReduction

-- The excess classification of the ten plane-branch candidates.  One free atom
-- alone reads above the probe energy at the line normal, and a selection's
-- excess reads only the labels it holds OUTSIDE the line, every term a square.
-- So every candidate holding that one atom clears the excess whatever else it
-- holds: seven of the ten, counted by decision.  The three that miss it pair a
-- line atom with the two other free atoms, and the set difference removes the
-- line atom, so their three excess conditions are literally the same sum.
-- Either all three clear the excess or none do.
import Gtz.Design.OneLineCandidateExcess

-- Exact pivot-load wiring for the line residuals.  In either normal blind
-- spot, failure of the named finite candidate family is equivalent to failure
-- of all twenty triples.  Thus OL and TML inherit the same no-strict load
-- window, residual-trace window, and high/low pivot census.  Conversely, any
-- card-three set carrying aggregate load at least three fires the appropriate
-- ten-candidate or four-transversal conclusion directly.
import Gtz.Wave.LineResidualPivotLoadWiring

-- The full-set block drop read in complement notation.  On a no-strict
-- `(6,3)` branch every omitted triple therefore costs pivot trace at least one,
-- at most two labels lie below pivot `1/3`, at least two lie in `[1/3,1)`, and
-- every subunit omitted pair names a specific stalled card-four complement.
-- The exact OL/TML failure localizations expose this whole ledger directly.
import Gtz.Wave.ComplementPivotTraceLedger

-- The per-direction budget and the complementary-pair exclusion.  Every earlier
-- tool aimed at the selection problem is isotropic -- the trace identity, the
-- pivot budget, the leverage cap and the bad-edge count are rotation-invariant
-- scalars -- while the obstruction is directional: a selection fails because one
-- direction overloads it, and different selections are overloaded in different
-- directions.  Read at a probe, Parseval gives the weighted squared readings as
-- the probe energy and the full gap as the deficiency-weighted reading.  If a
-- label set and its complement both overload one probe, the unweighted readings
-- dominate twice the deficiency budget, which forces some weight to reach one
-- half.  So below half weight at most ONE of any complementary pair fails at a
-- direction, and the twenty triples of (6,3) pair into ten.
import Gtz.Design.DirectionBudget

-- The A3 leaf as named scalar goals.  The leaf concludes one existential over
-- sixteen spanning trees.  No tactic makes progress in that existential,
-- because it holds no smaller named thing.  The gauge-wall reduction takes the
-- sixteen trees to nine.  Sylvester then decides each tree by three leading
-- minors.  The leaf becomes twenty-seven named scalar inequalities, three for
-- each of the nine trees.
--
-- The split is lossless.  On the wall the leaf conclusion and the named goals
-- are equivalent, because Sylvester is an equivalence and the nine-tree
-- reduction is necessary.  The entry reading is generic in the size and in the
-- direction family, so the other strata read their own gaps through it.
import Gtz.Design.KFourTreeMinorGoals
import Gtz.Design.KFourTreeInvariantGoals
import Gtz.Design.KFourTraceRung
import Gtz.LinAlg.RankOneForm

-- The line pattern pays for its own non-degeneracy.  A design with two parallel
-- atoms makes every bracket through that pair vanish, so the pattern has to put
-- all four remaining labels on a line through the pair.  A three-point line
-- supplies one label, and two distinct listed lines meet in at most one point,
-- so four labels compete for one slot.  Each of the five on-path line families
-- closes the count by `decide`, and the bracket step is the landed parallel
-- determinant lemma.  The consumer is any consolidated statement that assumes
-- primitivity: at every design stratum the assumption is now free.
import Gtz.Design.LinePatternPrimitivity

-- One statement for the five on-path obligations.  Every chart point of a
-- spanning, pair-independent direction family carries a strictly dominating
-- card-three selection.  A1 reads it against its no-strict ledger, the one-line
-- and two-meeting-lines strata read it through their landed candidate
-- restrictions, and A2 and A3 read it directly at their own direction families.
-- The statement is measured and not proved, so nothing here is wired into the
-- registry and the obligation count is unchanged.
import Gtz.Wave.ConsolidatedStrictTriple

-- Strict domination without a determinant.  A selection is strictly dominating
-- when every omitted label beats its own off-diagonal row of the complement
-- matrix, which is `k` scalar inequalities at omitted count `k` instead of a
-- `k` by `k` determinant.  The criterion is one-sided and monotone: at omitted
-- count one it IS the landed pivot law, and at count two it implies the landed
-- exact pair law.  Every stratum can spend it, at every cardinality.
import Gtz.Design.ComplementDiagonalDominance

-- The pivot budget.  The landed idempotent law reads the whole off-diagonal row
-- energy of a label as its own pivot defect, so Cauchy-Schwarz removes the cross
-- pivots from the dominance criterion and leaves an inequality in the pivot, the
-- weight and the omitted count.  On the light branch of the tenth-heavy
-- weights the cell is a single threshold: at cap one quarter, three omitted
-- labels of pivot at most one quarter dominate, with no pattern and no blind
-- spot.  A cap below one over the size is contradictory, so the cell is stated
-- at a cap that size six can meet.
import Gtz.Design.PivotOnlyDominance

-- Diagonal dominance at the projection.  Classical GTZ IS the frame covering
-- statement, and every route to the covering in the corpus expands leading
-- minors of the picked block.  A completion of squares replaces the expansion,
-- and the landed row law of a symmetric idempotent then removes the
-- off-diagonal entries entirely.  What remains is one inequality in the
-- diagonal of the projection, at general size and rank.  At six and three it
-- closes at leverage seven ninths, where the governing quadratic takes the
-- value one.
import Gtz.LinAlg.ProjectionDiagonalDominance

-- The transversal load ledger of the two meeting lines.  The landed load
-- theorem decides a strict transversal from a card-three set handed to it.  The
-- deficit reads the four transversals as ONE scalar of the design: the load the
-- transversals cannot reach, at the shared label and the lighter private label
-- of each line.  Deficit at most one gives a strict transversal, unit pivot at
-- the open label and one private label of each line gives one too, and the open
-- content of the obligation is the band between one and three.
import Gtz.Wave.TransversalLoadLedger
import Gtz.Design.PivotThirdDominance
import Gtz.Wave.ThreeLinesPivotThirdWiring
import Gtz.Wave.ConsolidatedMinorForm

-- What a counterexample must look like.  The quarter-cap cell says three labels
-- of small pivot leave a strictly dominating selection, so a design with no
-- strictly dominating card-three subset carries at most two such labels.  Four
-- of its six labels then hold pivot above a quarter, and every triple of it
-- holds one.  The same counting runs at the projection.
import Gtz.Design.NoStrictPivotLedger

-- The entry-sum rung of the K4 chart gap.  The first invariant pencil
-- coefficient is linear, every K4 atom prices at one, and the rung is the
-- mass-to-weight surplus of the selection.  The second coefficient reads the
-- K4 edge-pair structure and the third is the spanning-tree polynomial, so
-- the leaf becomes three polynomials in six selection values.
import Gtz.Design.KFourEntrySumRung

-- The entry-sum rung at every chart family, and the refutation of its argmax.
-- The rung is a modular set function at every direction family, so the greedy
-- law follows from modularity alone and the three-lines chart inherits it with
-- non-uniform prices.  The tree of largest rung is not the positive definite
-- one, so no designation reading only the rung can close the class.
import Gtz.Design.ChartEntrySumRung


-- The deflated pair criterion.  The omitted-pair law survives at every
-- omitted cardinality, with the threshold one lowered by the total pivot of
-- the labels outside the pair.  Two omitted labels are decided exactly and
-- the rest are paid for by their pivots, so the total-pivot cells are
-- corollaries rather than independent facts.
import Gtz.Design.DeflatedPairCriterion
import Gtz.Design.ChartHighPivotCap
import Gtz.Design.GeneralCoverCell

-- The two-meeting-lines chart of entry #3.  The frame 0, 1, 3, 5 is normalized,
-- atom 2 slides along the first line and atom 4 along the second, so the cell
-- carries exactly two parameters.  The five excluded loci are two parallel
-- pairs, two third lines through atom 5, and the three-line interface.
import Gtz.Design.TwoMeetingLinesChart
import Gtz.Design.TwoMeetingLinesCovering
import Gtz.Design.UniformWitnessRefutation

-- The own monomial of a K4 chart tree: the product of its members' boosts.
-- It is the tree's own term in the spanning-tree polynomial, it is always
-- positive, and its maximum is a greedy matroid maximum.  The designation
-- that takes that maximum is refuted here by an exact rational witness.
import Gtz.Design.KFourOwnMonomial
import Gtz.Design.KFourAbsPolynomialCell
import Gtz.Design.FrobeniusSpreadCell

-- The one-line chart of entry `#2`, at three parameters, and its covering.
-- The frame `0,1,3,4` is normalized by PGL(3), atom `2` slides along the line
-- and atom `5` is free in two directions.  Nine bracket coefficients and six
-- off-pattern identities put every realization on the chart, so the entry `#2`
-- obligation becomes tie-freeness of a three-parameter chart.
import Gtz.Design.OneLineChart
import Gtz.Design.OneLineCovering
import Gtz.Design.SharpSpreadCell
import Gtz.Design.TripleGramSylvester

-- No relabelling-equivariant rule can designate.  Whitening sends the selection
-- gap to one minus the Gram of the omitted labels, so a chart point whose
-- relabelling symmetry fixes only failing triples defeats every label-free rule
-- at once.  The witness is two orbits of the cyclic coordinate shift.
import Gtz.Wave.EquivariantDesignationRefuter

-- The line-free chart of entry `#1`, at four parameters, and its covering.
-- No line at all, so the frame `0,1,2,3` is normalized by PGL(3) and atoms
-- `4` and `5` are free in two directions each.  Ten bracket coefficients and
-- ten off-pattern identities put every realization on the chart, so the entry
-- `#1` obligation becomes tie-freeness of a four-parameter chart.  This is the
-- widest of the five cells and the last one the campaign charts.
import Gtz.Design.LineFreeChart
import Gtz.Design.LineFreeCovering

-- The set-valued designation, and why the relaxation buys nothing.  The bridge
-- from equivariance to invariance at the symmetric witness is proved rather than
-- assumed, and every diagonal-monotone maximizer returns the failing orbit.
import Gtz.Wave.OrbitDesignationRefuter

-- The invariant expansion of the complement determinant.  The triple cross is
-- the only term no pair of labels reads, and its square is the product of the
-- three boosted crosses, so the pair data pins its magnitude and leaves only
-- its sign free.  Two root-free cells follow, and the constant four is sharp.
import Gtz.Wave.ComplementInvariantCell
import Gtz.Wave.LeverageRowCell

-- The deflation gap floor, and the leverage floor of a tie.  Weighted GTZ one
-- size down bounds every deflation subset's gap below by a rank-one defect, so a
-- label under unit leverage yields a STRICTLY dominating subset and no tie can
-- carry one.  At (6,3) the predecessor is landed, so heaviness is a property of
-- every tie there rather than a hypothesis on a design.
import Gtz.Wave.LightAtomTieFloor

-- The line-free moduli, and the assembled chart programme.  The fourteen walls
-- make the admissible region exactly the cell, and each of the four parameters
-- is a balanced bracket ratio, hence an absolute invariant, so the chart has no
-- redundancy.  With all five cells charted the residual list closes at once,
-- and the mass moment is positive definite on every piece, so the whole atlas
-- reduces to one design-level upgrade and then to one determinant sign.
import Gtz.Design.LineFreeModuli
import Gtz.Design.ChartProgrammeAssembly
import Gtz.Wave.ThreeLinesBoostDesignationRefuter

-- The chart programme against the tenth floor.  The atlas takes the upgrade on
-- the heavy region alone, but the tenth floor is vacuous at six labels: the
-- weights are a probability vector, so the largest is at least one sixth.  The
-- narrowing is formal, and the honest residual keeps no weight condition.
import Gtz.Wave.ChartProgrammeHeavyResidual
import Gtz.Wave.LivePairTieRefuter
import Gtz.Wave.LivePairTieIdentification
import Gtz.Wave.BracketTransferLaws
import Gtz.Wave.ThreeLinesDominanceNoGo
import Gtz.Wave.ChartDesignGauge
import Gtz.Wave.ChartTransferIdempotent
import Gtz.Wave.ThreeLinesSlideQuadratic
import Gtz.Wave.ProjectionBlockObjective
import Gtz.Wave.TripleDeterminantCells
import Gtz.Wave.TripleDeterminantSharp
import Gtz.Wave.ProjectionMinorShift
import Gtz.Wave.HollowCubeTrace
import Gtz.Wave.SelectionMarginLaws
import Gtz.Wave.CoherentBranchFactorization
import Gtz.Wave.HeavySetEnergyCell
import Gtz.Wave.PairGapFloor
import Gtz.Wave.CellCoverLattice
import Gtz.Wave.QuantitativeMarginBounds
import Gtz.Wave.MarginFloorAssembly
import Gtz.Wave.GramCrossFloor
import Gtz.Wave.TightGramSixLaws
import Gtz.Wave.ComplementFourBlock
import Gtz.Wave.SubsetMassDuality

-- The Plucker mass floor.  The twenty three-minors of the projection are a
-- probability measure, and the block determinant is that measure minus a
-- sign-free threshold.  The free pigeonhole gives one twentieth, the landed
-- spread law pushes past it, and the graphic point of K4 caps the whole lane
-- at one sixteenth.  Sixteen of its twenty triples carry the identical weight
-- while only four dominate, so the determinantal measure cannot select, and
-- the support cut narrows the objective for free.
import Gtz.Wave.PluckerMassFloor

-- The complementary projection lane.  At (6,3) the rank is half the label
-- count, so P and 1 - P are both rank-three projections on six labels.  The two
-- gap blocks always carry opposite off-diagonal entries, and their diagonals
-- agree exactly on the flat locus, where the dual gap determinant is therefore
-- the even part MINUS twice the cross term.  The sign-free margin is the
-- minimum of the two, so the sign-blind class was reading the worse side of
-- this involution all along.  The lane reaches all five on-path obligations.
import Gtz.Wave.ComplementDualLane

-- The threshold side of the objective, and its marginals.  The third minor is the
-- squared Plucker coordinate minus a sign-free threshold, and that threshold is
-- additively two-local: three pair minors, three diagonal entries, a constant.  So
-- every marginal of it is closed-form.  The one-point gap marginal is at most -20
-- and can never certify; the two-point one can, and in the heavy-pair corner it
-- reads the leverage diagonal alone and reaches full positive definiteness.
import Gtz.Wave.ThresholdSpread

-- The complement laws of a hollow involution.  The twenty triples of six labels are
-- ten complementary pairs; the two sides of a pair carry the SAME energy and
-- OPPOSITE edge products, so exactly one side of each pair is coherent.  The
-- products therefore cancel over the twenty triples, the averaging statistic of the
-- nu-covering collapses to e_3 of the capacities minus twice their total, and the
-- sign drops out of the covering criterion entirely.
import Gtz.Wave.NuCoveringBand

-- The two-sided sandwich on the flat stratum.  The sign-free margin of a triple is
-- the minimum of the two gap determinants of the complementation involution, so a
-- sign-blind certificate fires only where BOTH sides are positive definite.  That
-- region is INHABITED: `orthoPairProjection` is a primitive flat point whose first
-- three atoms are pairwise orthogonal, and both gap determinants there are `1/27`,
-- the universal cap.  The decision is exact and division free --
-- `216 * det = 8 - 72 * energy + 432 * cross` -- and complementation of the form is
-- complementation of the TRIPLE, so the twenty triples pair into ten.
import Gtz.Wave.TwoSidedFlatSandwich
-- Squaring the landed row law of the hollow involution splits the label count into
-- a QUARTIC total and an ADJACENT total.  The quartic is trapped in `[6/5, 6]`, the
-- floor at the equiangular profile and the ceiling exactly on the parallel-pair
-- boundary.  Also the SUFFICIENT half of the eligibility band, against the landed
-- necessary half.
import Gtz.Wave.FlatSeidelSpectrum

-- When the gap determinant is the ONLY obstruction to strict domination.  A
-- principal block of a projection and its complement both have a nonnegative
-- determinant, and the two add to the leverage cap minus the pairing energy.  The
-- three pivot readings of the same cubic then force the three two-by-two minors to
-- share one sign, and the cap kills the all-negative branch as soon as the
-- pair-minor total reaches it.  At uniform weight that criterion collapses to one
-- LINEAR inequality on the leverage sum of the triple, with the constant `11/8`, and
-- at least ten of the twenty triples clear it at every design.
import Gtz.Wave.SylvesterReduction

-- The joint law of determinantal mass against sign-free threshold.  The
-- threshold is two-local, so its joint second moment with the mass collapses
-- onto the landed one- and two-point determinantal marginals.  The pair-minor
-- deviations along a row total twice the leverage deviation, so Cauchy--Schwarz
-- forces the covariance NON-NEGATIVE at every design, with slack a positive
-- multiple of the deviation from equal share -- an anti-correlation argument is
-- refuted by theorem.  The pair-marginal energy is closed form in two
-- invariants, and a non-positive family has energy below its squared total, so
-- an energy beyond `336 ^ 2` certifies a positive third minor with no bracket
-- read anywhere.  The mass energy is the single remaining unknown.
import Gtz.Wave.JointMassThreshold

-- The K4 chart as a weighted graph.  The six edge vectors are totally
-- unimodular, so the bracket squares to zero or one and the determinantal
-- measure on this stratum is a plain product over the bases.  The mass moment's
-- determinant is Kirchhoff's spanning-tree sum, sixteen terms, returning Cayley's
-- count at unit masses.  At the canonical star the chart gap is congruent, by an
-- integer matrix of determinant one, to a diagonal of heavy tree masses minus the
-- Laplacian of a triangle whose weights are the three off-tree masses -- so the
-- star branch is one explicit 3x3 positivity with no frame and no square root.
-- The basis congruence and its heaviness condition are stratum-independent.
-- The minimum-threshold designation is refuted at two of the four mandatory
-- points, and the mechanism is that the threshold is a determinant reading.
import Gtz.Wave.KFourTreeLaplacian

-- The elliptope gap bridge: domination as membership of a named interval, and the
-- root-free criterion underneath it.  Eliminating the pivot slot writes the third
-- minor as the product of the pivot's two PAIR MINORS minus one square, so the sign
-- question is exact, polynomial and division free.  Reading the same identity as a
-- quadratic in the far pairing names the two endpoints, with one square root of a
-- product of pair minors and the pivot's own scale cancelled.  The general bridge to
-- the shipped elliptope bracket holds off the flat locus and off uniform weight, and
-- it gives the shipped root layer its first consumer outside its own file.  The
-- margin ceiling is the matching upper bound to every landed cell's lower bound.
import Gtz.Wave.ElliptopeGapBridge
import Gtz.Wave.ElliptopeTrichotomy
import Gtz.Wave.EqualCoReadingCensus

-- The second-moment theory of the objective, closed onto the mass energy.  The
-- block determinant vanishes whenever two slots agree, so every determinant-
-- weighted sum is a full sum and the landed marginals apply with no index
-- matching.  The cross term is then closed form in two invariants, and the mass
-- energy is the single remaining unknown.  The tail bridge turns that energy into
-- a lower bound on the largest block determinant.
import Gtz.Wave.MassMomentClosure

-- The boost-product designation at the graphic stratum, refuted, and the star as a
-- permanently coherent third minor.  Total unimodularity makes the boost product the
-- chart's determinantal weight on this stratum, so it was the last determinantal
-- reading the registry ledger did not already refute.  It fails at an integer-mass
-- chart point.  What survives is the star's gap read as the campaign's scalar third
-- minor with the three off-tree masses as its pairings, hence with a strictly
-- positive cross term: the canonical star never enters the incoherent branch.
import Gtz.Wave.KFourBoostProductRefuter
-- The offset against the pivot minor product.  The criterion
-- `Gtz.tripleDetForm_pos_iff_sq_lt` reads domination as one square beaten by the
-- product of the pivot's two pair minors, and this file settles the three
-- questions that shape raises.  The offset is NOT two-local -- its mixed second
-- difference in the pivot surplus and the far pairing is the product of the two
-- increments -- while the threshold's vanishes, so the marginal machinery does
-- not reach the offset as written.  What does close is the SHIFTED row law:
-- the pair minors of `Gtz.diagonalShiftForm` along one row total
-- `excess * ((rank - 1) - excess) - P c c * (1 - P c c)`, which refines the
-- landed level-two total rather than repeating it.  And the minor product
-- ceiling is a refuter, not a producer, by direction.
import Gtz.Wave.OffsetMinorProduct

-- Wave/OffsetUpperBound.  The pivot Schur identity makes the criterion's two sides one
-- determinant, so bounding them independently cannot gain.  Sylvester at `Fin 3` turns
-- three scalar inequalities at one pivot into a positive definite gap block, and the
-- shifted triple block IS the landed `blockGapAt`, so a fifth door retires all five
-- on-path obligations.  The offset's second moment closes, its averaged split is
-- negative at every label of positive excess, and the pigeonhole floor falls short by
-- `329/20736` at the graphic point of `K4`.
import Gtz.Wave.OffsetUpperBound
import Gtz.Wave.ThirdLabelSelection
import Gtz.Wave.ComplementTripleCap
import Gtz.Wave.ThresholdEnergyClosure
import Gtz.Wave.CrossEnergyFloor
-- The frontier producer's hypothesis is tie-emptiness, and the complete-graph profile
-- refutes it at every threshold cell.  The rank-three member is the `K4` chart.
import Gtz.Wave.ThresholdCellDominance
import Gtz.Wave.MeetingDegreeCrowdedness
import Gtz.Wave.RowCoveredRefutation
import Gtz.Wave.GeneralRankBudgets
import Gtz.Wave.StrongTriangleRamsey
-- The chart gap is the reduced Laplacian of ONE signed edge vector, so Kirchhoff's
-- theorem reads every selection determinant as a sixteen-term spanning-tree sum.  The
-- corank-two gauge wall of the registered `K4` component is then a rational variety
-- cut out by three division-free equations, and only nine of the sixteen trees can
-- survive on it.
import Gtz.Wave.KFourSignedTreeLaplacian
-- The nine trees that survive on that wall carry a two-factor pencil.  The positive
-- factor sees only which triangle label is dropped and is positive definite at every
-- wall point.  The negative factor sees only which gauge label is kept and is
-- monotone in the two excluded conductances.
import Gtz.Wave.KFourGaugeWallPencil
-- The canonical star's chart gap is a diagonal of heavy tree masses less a triangle
-- Laplacian.  A shift by the least heavy mass makes the positivity test root free.
-- The test asks for a positive slack whose square is more than the Laplacian
-- discriminant, and it is an equivalence.  ROUTE STATUS: the A3 ledger closes this
-- cell on the corank-two gauge wall.  The least heavy mass is never more than the
-- total off-tree mass there.  This module has no registry consumer, and the
-- graveyard law keeps machinery after its route dies.
import Gtz.Wave.KFourIsotropicStar

-- The wedge-leak criterion.  The Lagrange identity in double-sum form turns the
-- border minor of a subset gap into a balance of three wedge totals: the inside
-- one on the weight deficit, the outside one on the weight, and the crossing one
-- on both.  The identity is an identity, at every rank and every subset, with no
-- hypothesis.  The border criterion itself is proved rank-uniform here, so the
-- rank-three plane cover and its converse both lift.  ROUTE STATUS: the
-- consolidated strict-triple statement becomes EQUIVALENT to a wedge-balance
-- selector, which is a new entrance to all five on-path obligations, and the
-- equivalence certifies that the entrance is not vacuous.
import Gtz.Wave.WedgeLeakCriterion

-- FORK-182.  The chart leverage floor.  A whitener that sends the mass moment
-- to the identity has R times R transpose equal to the inverse moment, so the
-- whitened atom of a label carries the statistical leverage score of its chart
-- direction.  The design-side floor of `Gtz.leverage_one_le_of_isTie_sixThree`
-- therefore reads on the chart as six division-free polynomial inequalities,
-- and A2 with those six added is EQUIVALENT to A2.  The earlier tenth-heavy
-- premise was vacuous by pigeonhole; this one is not.
import Gtz.Wave.ThreeLinesHeavyLeverageFloor
-- FORK-182.  The reading-cover cell is REFUTED.  A label that strictly
-- maximizes the conductance reading at some probe must lie in every card-three
-- reading cover, so four such labels refute the cell.  The witness is exact and
-- rational at the slide one.  The vertex budget cell fires at the same point,
-- so this removes a covering claim and exhibits no residual point.
import Gtz.Wave.ThreeLinesHeavyReadingCoverRefuter
-- FORK-182.  The weight-free excess floor.  The leverage floor is equivalent to
-- a lower bound on the chart excess in the masses alone, which eliminates every
-- weight from the load half of both budget cells.  The mass-only cells are
-- sufficient conditions for the budget cells, not new blind atoms.
import Gtz.Wave.ThreeLinesHeavyExcessFloor

-- FORK-181.  The wedge balance, split at the flat labels.  A wedge shadow of two
-- labels flat at the normal vanishes, so the three totals of the balance factor
-- into a product of a probe difference and a normal difference plus the balance
-- of the sharp labels.  Weighted Parseval makes the normal factor the plain
-- normal surplus, and the weight deficit makes the probe factor the reading of
-- the SELECTED flat labels minus the weighted leak of ALL flat labels.  The
-- section-seven leak obstruction therefore bites only where the selected subset
-- holds no flat label, and the averaging law shows some flat label reads every
-- probe above the whole leak.  A weak card-three dominator with a flat pair
-- covers the plane and has nonnegative pair gap excess at an independent pair,
-- which the landed statements of that shape only reach from a positive definite
-- gap.  One selector formula opens the one-line residual and the
-- two-meeting-lines residual, and each door is an equivalence.
import Gtz.Wave.OneLineWedgeFlatSplit

-- Wave/WedgeBalanceAdjugate: the wedge balance of `Gtz/Wave/WedgeLeakCriterion.lean`
-- read as the adjugate of the gap, and the normal removed from it.  Section 1
-- proves the second-compound identity at rank three: the adjugate of an atom sum
-- against an ARBITRARY REAL MEASURE is the halved pair total of the atom wedges.
-- The measure may take either sign, which is what lets the gap `S_C - 1` enter as
-- the atom sum of the signed measure `1_C - w`.  Sections 2 thru 3 turn the wedge
-- shadow into a Plucker pairing and collapse inside plus outside minus crossing
-- into ONE Lagrange form.  Section 4 gives the border criterion for an arbitrary
-- symmetric matrix, which the landed design-level pair does not cover because the
-- negative branch is not a design gap.  Section 5 is the headline: a border minor
-- positive on a whole plane forces the gap to be DEFINITE, so the wedge balance at
-- one unit normal is the balance at every unit normal.  Section 6 replaces the
-- normal surplus by the normal-free trace test, and section 7 assembles
-- `Gtz.TraceWedgeSelector`, EQUIVALENT to `Gtz.WedgeBalanceSelector` and with one
-- quantifier fewer.  Sections 8 and 9 total the second invariant over the twenty
-- triples and floor it away from zero on a primitive design of spread weight.
-- ROUTE STATUS: the entrance to the five on-path obligations now needs no normal
-- and no surplus, and the layer laws put the whole `(6, 3)` obstruction in the
-- determinant, because the second-invariant layer total has the opposite sign to
-- the determinant layer total.
import Gtz.Wave.WedgeBalanceAdjugate

-- Wave/WedgeSumRuleLayerLaw: the second-invariant layer of the twenty triples,
-- read off the unweighted moment `N = sum_c a_c a_c^T` alone.  Section 1 bridges
-- `Gtz.secondInvariantOfThree` to `Gtz.principalMinorTotal _ 2` at rank three and
-- shifts it by the identity.  Section 2 is the law: the twenty second invariants
-- of the gaps total `4 e2(N) - 20 tr N + 60`.  The right side names NO weight, so
-- the fifteen weight-dependent pair coefficients of
-- `Gtz.sum_powersetCard_secondInvariant_pos` contract to a weight-free number.
-- Section 3 turns the positivity into the sharp scalar test `5 tr N < e2(N) + 15`,
-- an EQUIVALENCE that asks for neither primitivity nor a weight bound, and records
-- that two designs with one moment carry one layer total.  Section 4 shows the
-- test has content at a moment that dominates the identity.
-- CORRECTION: the section-9 reading of `Gtz/Wave/WedgeBalanceAdjugate.lean`, that
-- the second invariant "behaves in the opposite way" to the determinant, is true
-- about the SIGN and false about the CONTENT.  Both layers are weight-free affine
-- functions of the invariants of one three by three matrix.
-- ROUTE STATUS: this CLOSES the twenty-triple second-invariant lane rather than
-- opening it.  `Gtz/Quantitative/WindowCofactorBridge.lean` records that a layer
-- identity with no design hypothesis cannot separate a tie from a non-tie, and the
-- law below puts the second invariant under exactly that no-go.  What survives is
-- the deletion of the weight hypothesis from the landed positivity.
import Gtz.Wave.WedgeSumRuleLayerLaw

-- The all-heavy residual of both off-path hinges, reduced to one determinant
-- sign.  The strictly light branch is closed, so the residual is the all-heavy
-- region, and there the deflation still runs because its hypothesis is the share
-- and not the leverage.  The deflated gap bound holds the whole hyperplane
-- orthogonal to the dropped atom at a positive margin, at every leverage, and
-- the landed lemma announces that margin and delivers only the sign.  A
-- symmetric form positive definite on a hyperplane has at most one non-positive
-- eigenvalue, so the determinant decides the last one and strict domination
-- becomes ONE determinant sign at every rank.  At leverage exactly one the
-- criterion loses its coupling term, a tie carries the dropped atom in the
-- kernel of the gap, and the subset reads that atom exactly at one.  The trace
-- identity pins the boundary: all leverages one forces rank one, and above rank
-- one every design carries a strictly heavy atom.
import Gtz.Wave.AllHeavyHingeSchur

-- The deflated gap bound, read in the chart instead of the design.  The design
-- bound needs a whitener, and the K4 whitening bridge exports positive
-- definiteness alone with the atoms hidden behind an existential, so the design
-- equivalence cannot reach the chart.  The chart form needs no square root: the
-- bound off the dropped atom says that the discounted selected reading already
-- covers the whole mass reading, and the gap reading is then at least the
-- dropped weight times the selected conductance reading.  The mass moment is
-- positive definite at every chart point, so the margin is strict with no
-- spanning hypothesis, and strict domination becomes ONE determinant sign.  The
-- complement form deletes the dropped label from both sides at once, which
-- leaves a K4 spanning tree with two load atoms rather than three.  Cauchy
-- Schwarz through the resolvent prices any label from below, so a blind probe
-- makes the free pivot of a triangle STRICT and the stall price strict with it.
-- The two determinant covers close both terminal K4 walls, and the tetrahedron
-- chart point fires the cell.
-- The deflation itself then runs at K4 with no hypothesis at all: the whitening
-- weld reports the atom leverages, the share of every K4 label is below one
-- because K4 minus one edge still spans, and the predecessor rung is a theorem.
-- At every chart point and every label the deflation returns a card-three subset
-- avoiding that label whose strict domination IS one determinant sign.
import Gtz.Wave.TriangleStallClosureDeflation

-- The produced subset of that deflation is a SPANNING TREE, and its determinant
-- is a CHART determinant.  Read the chart deflated form a third way: the
-- discounted selected conductance, minus the moment of everything except the
-- dropped label.  No membership hypothesis enters that reading.  The punctured
-- K4 moment is positive definite at every chart point, so the bound alone makes
-- the SELECTED conductance positive definite.  A card-three selection with a
-- definite conductance has three independent directions, and a dependent triple
-- of K4 is a triangle, so every card-three carrier of the bound lies on the
-- sixteen-tree list.  The spanning-tree quantifier of the cell is free.
-- The whitening keeps its congruence matrix here instead of discarding it, and
-- the atom identity carries the DESIGN deflated form onto the CHART deflated
-- form.  The two bounds are one bound.  So at every chart point and every label
-- the deflation returns a spanning tree that avoids the label and carries the
-- chart bound, and strict domination there is the sign of that tree's own chart
-- gap determinant.  The registered cell total becomes one determinant sign for
-- each chart point.
-- Foster's law in the chart sums the six shares to the rank.  A label whose
-- share falls below its own weight makes the whole gap strict, and one chart
-- point with mass one tenth at label zero fires that cell in kernel.  Foster's
-- law also forbids that condition at every label at one time, so the Loewner
-- content of the deflation is real and is far from total.
-- The sharp form pays no factor at all.  The punctured moment is capped by the
-- DISCOUNTED conductance, so the gap dominates the conductance deflation
-- directly.  The conductance is definite under the same bound, and a definite
-- form stays definite after one scaled atom leaves it exactly when the atom
-- reading of that form's resolvent is priced below the scale.  So the residual
-- of the chart deflation is ONE scalar in which the mass moment never appears.
-- At the canonical gauge star that scalar is division only, because the star is
-- the three coordinate axes and its conductance is diagonal.  And the tetrahedron
-- point REFUTES the scalar as a necessary condition in kernel: the bound holds
-- at the label zero and the star, the star gap is positive definite, and the
-- price reads one third against a weight of one sixth.  So no Loewner comparison
-- inside the deflation reaches the residual, and the residual stays a
-- determinant sign.
import Gtz.Wave.DeflatedCellTotal

-- The deflated gap bound, read at a PROBE rather than at an invariant.  Every
-- failure direction of the selected triple lies inside the double cone of the
-- DELETED atom, so at (6,3) every nonzero probe is read strictly above its own
-- square by some triple.  Spent at a corank-two corner, the reading excludes
-- two selectors outright: the selector of an inside atom keeps at most one
-- inside atom, and the selector of an outside atom is never the corner.
import Gtz.Wave.DeflationConeCensus

-- Subset deflation: any family of labels whose own Parseval block is positive
-- definite owns a dominating k-subset of ITSELF, whatever the size of the set
-- deleted.  At (6,3) the PAIR form draws its selector from four triples where
-- the landed singleton form draws from ten, and the deleted pair carries at
-- least its own weighted share of every direction the selector is blind to.

-- The signed wedge law: for ANY coefficient family on the atoms of a rank-three
-- design and EVERY probe, the doubly-indexed total of the squared brackets is
-- twice the adjugate form of the family's own form.  The weights give the landed
-- wedge Parseval law; a rank-one form gives ZERO, so a corank-two corner has a
-- vanishing signed wedge total and its like pairs balance its mixed pairs at
-- every direction.
import Gtz.Wave.SignedWedgeAdjugateLaw

-- The sharp balance of the flat split, read as ONE wedge total of a SIGNED
-- measure, and refuted at every mixed triple.  Give the sharp labels the split
-- measure: the weight deficit inside the selection, minus the weight outside it.
-- Then the two wedge totals and the crossing total collapse into a single wedge
-- total over the sharp labels, because the crossing measure product is the only
-- one that carries a single minus sign.  A wedge total reads its measure only
-- through the products of pairs, so the balance is nonnegative whenever the
-- split measure keeps one sign, which at a one-line design covers the free
-- triple and the line triple.  At a MIXED triple the measure changes sign and
-- exactly one of the three pair products stays positive.  At rank three a probe
-- that kills that pair always exists, and it leaves a nonpositive total, so the
-- balance is never positive definite on the plane.  The quantitative form is the
-- plane determinant: the balance is the adjugate form of the split measure's own
-- atom sum at the cross product of the normal and the probe, the adjugate of the
-- adjugate is the determinant times the matrix, and the split sum reads its own
-- normal as exactly the normal surplus.  So the two by two determinant of the
-- balance is the bracket squared, times the determinant of the split sum, times
-- the surplus.  A nonvanishing split determinant then forces the form to be
-- definite, which the killing probe refuses.  The producer
-- Gtz.wedgeBalanceAt_of_flatSplitLead_pos asks for a nonnegative sharp balance
-- at every in-plane probe, and that hypothesis is FALSE at all eighteen mixed
-- triples of the six three cell whose three free atoms are independent.
import Gtz.Wave.MixedTripleBalance

-- The gap determinant of a triple, priced against the VOLUME OF ITS COMPLEMENT.
-- The weighted atom sum of three labels factors as frame, weight diagonal,
-- transposed frame.  The isotropy of a six three design splits the identity into
-- the weighted sum of a triple and the weighted sum of the three labels it
-- omits, so Sylvester's determinant law moves the frame across and turns a
-- coordinate determinant into a LABEL determinant on the omitted side:
-- Gtz.tripleVolume_eq_det_one_sub_weightDiag_mul_gram, no positivity and no
-- genericity.  Three laws come out of it.  Gtz.tripleVolume_add_tripleVolume
-- totals the two volumes to one minus a split total, where a split total is the
-- weighted leverage sum minus the weighted pair energy sum.  The left side is
-- symmetric, so Gtz.splitTotal_eq_splitTotal_complement says a triple and its
-- complement carry the SAME split total -- one polynomial identity in the twelve
-- readings of the two triples, the exchange law.  And
-- Gtz.weightProduct_mul_det_tripleGram_sub_one prices the object the campaign
-- wants: the weighted gap determinant of a triple is its own self reading MINUS
-- the volume of the complement.  Every term of the self reading is a weight, a
-- leverage or a pairing of the triple itself, so the omitted labels enter through
-- ONE non-negative number.
-- Gtz.det_gap_pos_iff_complementVolume_lt_selfReading is the design-level
-- criterion, and Gtz.det_gap_pos_of_degenerate_complement is the branch where the
-- price is zero.
-- At uniform weight and leverage three the whole stratum is one line:
-- Gtz.det_gap_uniform_eq gives the gap determinant as 35, minus five times the
-- squared pairing total of the triple, minus the Gram determinant of the three
-- labels it omits.
-- Read three things before citing any of it.
--   IT PRODUCES NO POSITIVE DETERMINANT ON ITS OWN.  It prices one, and the
--     price is zero only at a degenerate complement.
--   THE K4 CENSUS IS NOW A KERNEL CALIBRATION, NOT PROSE.  Gtz.kFour_census
--     lands the star at 5/4, the triangle at -49/4 and a matching triple at -1,
--     with the star's complement bracket EXACTLY zero, so Gtz.kFour_star_price
--     shows the price is attained there and the criterion cannot be weakened.
--   THE ICOSAHEDRON IS NOT DEGENERATE ANYWHERE.  Its twenty complements are all
--     non-degenerate, so the degenerate branch is silent at that design and the
--     general criterion is the only reading available.
import Gtz.Wave.GapDeterminantSignComplement

-- ============================================================================
-- Gtz.Wave.AllHeavyDeterminantPrice -- the gap determinant priced at every size
--   and every rank, and a criterion that spends no deflation.
-- ============================================================================
-- The triple law Gtz.weightProduct_mul_det_gap_eq_selfReading_sub_complementVolume
-- prices a (6,3) gap determinant against ONE number, the volume of the three
-- omitted labels.  That reading needs the omitted labels to be as many as the
-- rank, so it needs size = 2 * rank.  Both off-path cells are off that locus
-- above rank three, and this module settles what transports.
-- THE FRAME HALF TRANSPORTS.  Only the selection's cardinality is used.
--   Gtz.det_scaledOuterSum reads the determinant of a scaled outer sum at
--   ARBITRARY real scales with no square root, which the landed
--   Gtz.det_pickSum_eq_prod_weight_mul_det_sq cannot do, and
--   Gtz.det_outerSum_sub_one_eq_det_slotGram_sub_one is the rank-generic form of
--   the triple bridge.
-- THE COMPLEMENT HALF DOES NOT.  Gtz.det_labelGram_eq_zero_of_rank_lt: the Gram
--   of more labels than the rank is singular, and
--   Gtz.rank_lt_thresholdCell_complement_card puts the threshold cell inside
--   that range from rank four.  So the triple law's complement volume is
--   IDENTICALLY ZERO there.  It is not a different number.  It carries nothing.
-- THE RIGHT COMPLEMENT OBJECT is the omitted labels' weighted mass, a rank by
--   rank positive semidefinite matrix, and the price becomes multiplicative:
--   Gtz.det_gap_eq_deficiency_mul_complementFactor.
-- THE NEW CRITERION SPENDS NO DEFLATION.  Cauchy-Schwarz caps the complement
--   mass by its total share (Gtz.dotProduct_baseResidual_mulVec_le), so
--   Gtz.posDef_gap_of_deficiency_beats_complementShare is a strict dominator
--   with no predecessor cell, no deflated bound and no leverage floor.  Its
--   producers are Gtz.obligationThresholdCellHingeRankFourAndUp_of_massWitness
--   and Gtz.obligationSubThresholdBandHinge_of_massWitness.
-- ITS TRACE SHADOW IS AN IDENTITY.  Gtz.trace_deficiencyMass_sub_complementShare
--   makes the surplus exactly the selected atoms' total excess leverage, so
--   Gtz.complementShare_le_trace_deficiencyMass_of_allHeavy holds at EVERY
--   card-rank selection of EVERY all-heavy design.  The whole open content is
--   the spread of the deficiency spectrum.
-- THE CLOSED FORM IS Gtz.posDef_gap_of_bracket_beats_share, one polynomial
--   inequality in the selected deficiency weights, leverages and bracket against
--   the omitted labels' shares, with the bracket capped by
--   Gtz.weightProduct_mul_sq_bracket_le_one.
-- MEASURED, 2026-08-16, 54,111,000 label-and-subset pairs, seven cells, three
--   weight skews, zero soundness violations, calibrated at the (4,3) tetrahedron
--   tie where neither criterion fires.  The MASS criterion fires at 97 percent
--   of all-heavy (6,3) designs, 94 percent at the rank-four threshold cell and
--   78 percent at the rank-five threshold cell.  The CLOSED FORM falls to 61,
--   23 and 3 percent, so the determinant-trace step is what costs the lane.
--   NEITHER IS TOTAL, so neither closes an obligation.  And the miss set is NOT
--   the tie boundary: at (15,5) every missed all-heavy design has a subset
--   dominating with least eigenvalue at least one.
-- SHARPNESS.  Gtz.corankOne_tie_selected_share pins the selected share of a
--   corank-one tie at the rank minus one plus the MEAN of the selected weights,
--   and Gtz.tetraDesign_share_ceiling_attained reads nine quarters at the
--   tetrahedron, which is the ceiling on the nose.  The share ceiling of the
--   module cannot be improved.
import Gtz.Wave.AllHeavyDeterminantPrice

-- ============================================================================
-- Gtz.Wave.DustBoundaryFloor -- no uniform positive floor at (6,3), and the two
--   corrections to the determinant reading of the objective.
-- ============================================================================
-- THE TRANSPORT IS THE ENGINE.  A RAW FRAME is vectors and positive weights of
--   total one whose moment matrix F = sum w_c b_c b_c^T is positive definite.
--   Gtz.RawFrame.exists_whitened turns any raw frame into a Gtz.WeightedDesign
--   with the SAME weights, and Gtz.subsetSum_whitenedDesign_sub_one makes the
--   subset gap a congruence image of the raw gap B_C - F.  So
--   Gtz.det_gap_mul_det_moment reads det(S_C - 1) * det F = det(B_C - F),
--   Gtz.posDef_gap_iff and Gtz.posSemidef_gap_iff transfer both positivity
--   notions in both directions, and Gtz.isPrimitiveDesign_of_rawNotParallel
--   carries primitivity across.  No square root, and the whole of GL(3) acts
--   trivially on the left side, so a search on raw data runs on the quotient.
--   This generalizes the K4-only whitening of Gtz/Design/ChartDesignWhitening.
-- THE DUST FAMILY.  Four tetrahedron vertices at weight (1-2e)/4 and the two
--   coordinate directions e_1, e_2 at weight e.  Gtz.rawMoment_dust puts the
--   moment at diagonal (1-e, 1-e, 1-2e).  The twenty raw gap determinants fall
--   into FIVE ORBITS OF FOUR:
--     tetrahedron triple       2e^3 + 10e^2 + 12e  = 2e(e+2)(e+3)
--     two vertices, far dust   2e^3 +  7e^2 +  3e - 6
--     two vertices, near dust  2e^3 +  7e^2 +  3e - 2
--     two vertices, flat dust  2e^3 +  7e^2 -   e - 2
--     one vertex, both dust    2e^3 +  4e^2 -  2e
--   Gtz.dustGapMatrix_det_le lands the tetrahedron orbit as the largest for
--   EVERY non-negative e, in one inequality over all twenty triples: the five
--   differences are 0, 3(e+1)(e+2), 3e^2+9e+2, 3e^2+13e+2 and 2e(3e+7).
-- THE MARGIN IS 12e.  Gtz.dustMargin_eq_linear_add_quadratic is the exact
--   identity margin = 12e + 2e^2 (12e^2 - 29e + 29) / ((1-e)^2 (1-2e)), whose
--   bracket has negative discriminant.  Gtz.twelve_mul_le_dustMargin and
--   Gtz.dustMargin_le_linear_add give 12e <= margin <= 12e + 60e^2 for
--   e <= 1/100, and Gtz.tendsto_dustMargin_div is the analytic form.  The four
--   exact rationals the campaign measured are kernel:
--   Gtz.dustMargin_tenth 217/108, Gtz.dustMargin_hundredth 2881/22869,
--   Gtz.dustMargin_thousandth 2001667/166000833 and Gtz.dustMargin_millionth.
-- THE HEADLINE.  Gtz.exists_primitiveDesign_all_gapDet_lt: for EVERY positive
--   constant there is a PRIMITIVE (6,3) design that dominates STRICTLY and
--   whose twenty gap determinants are all below the constant.  Equivalently
--   Gtz.not_exists_uniform_gapDet_floor.  The tetrahedron gap carries the sum of
--   squares (x0-x1)^2 + (x0+x2)^2 + (x1+x2)^2 + e (x0^2 + x1^2 + 2 x2^2)
--   (Gtz.dotProduct_dustGapMatrix_tetra_mulVec), so the (4,3) tie is exactly the
--   vanishing of the e term.  NO UNIFORM POSITIVE FLOOR EXISTS AT (6,3).
-- THE TWO CORRECTIONS, Gtz.gapDet_neither_necessary_nor_sufficient.
--   NOT NECESSARY.  Gtz.splitTetraDesign_gap_det_nonpos: on the WHOLE open
--     two-parameter split-tetrahedron family all twenty gap determinants are at
--     most zero, twelve at zero and eight at -8, and Gtz.splitTetraDesign_dominates
--     still holds.  So Gtz.not_forall_exists_posDet_triple -- "every (6,3) design
--     carries a triple of strictly positive gap determinant" is FALSE.
--   NOT SUFFICIENT.  Gtz.exists_primitiveDesign_posDet_not_dominates: a
--     PRIMITIVE design whose triple {0,1,2} reads 85/29 > 0 and whose gap is NOT
--     positive semidefinite, because a real symmetric 3x3 of signature (+,-,-)
--     has positive determinant.  Hence Gtz.posDet_does_not_imply_dominates.
--   MEASURED, 2026-08-16: of 58481 primitive rational (6,3) frames drawn at
--     random, 45301 carry such a triple, so the second failure is GENERIC.
--   ATTAINED, NOT APPROACHED.  Gtz.exists_design_gapDet_max_eq_zero: on the
--     split-tetrahedron family the largest gap determinant is EXACTLY zero, with
--     weights bounded away from zero.  So the infimum of the largest gap
--     determinant over (6,3) designs is zero AND IS ATTAINED, and the vanishing
--     dust weight of section 6 is the only route to zero among designs whose
--     atoms are pairwise non-parallel, not the only route at all.
-- WHAT THIS DOES NOT DO.  It does not prove and does not refute
--   Gtz.GtzWeighted 6 3.  The dust family satisfies the conjecture at every
--   parameter in range.  What dies is any argument that needs a margin constant
--   independent of the design.
import Gtz.Wave.DustBoundaryFloor

-- FORK-188.  THE ONE-LINE JOINT BLIND SPOT IS INHABITED, so the open obligation
--   Skeleton.obligationHeavyWeakToStrictOneLine is NOT a door that cannot open.
--   Its antecedent asks for six conditions at the same time: the one-line
--   pattern, leverage heaviness at every label, a label of raw weight at least
--   1/10, a weakly dominating card-three subset, Gtz.IsCapBlindSpot and
--   Gtz.IsOneLineNormalBlindSpot.  Before this module no design was known to
--   meet all six, and an axiom with an empty antecedent type-checks and reads
--   as an asset.
-- THE WITNESS is Gtz.jointBlindDesign, with exact rational atoms
--   (1, 184/5, 0), (-1, -2/5, 0), (1, -11/18, 0), (-1, 0, -17/4),
--   (-1, -8/15, 2), (-1, -2/3, -11/4) and exact rational weights.  Parseval
--   holds on the nose.  Gtz.exists_oneLine_tenthHeavy_jointBlind_weaklyDominated
--   is the headline, and Gtz.exists_oneLine_capBlindSpot pins the cap half.
-- IT SUPPORTS THE OBLIGATION.  Gtz.jointBlindDesign_planeBranchTenCandidate:
--   the witness meets the CONCLUSION through the strict triple {0,3,4}.
-- WHY THE CRITERION IS SILENT.  The first two line atoms span the plane z = 0,
--   so Gtz.jointBlindDesign_normal_coordinates pins every flat unit normal to
--   plus or minus the third axis, with no square root and no sign choice.  At
--   that normal Gtz.jointBlindDesign_shadowGapDeterminant_nonpos_or_zeroTwo
--   leaves exactly one live pair, {0,2}, and each of the four triples through
--   that pair reads negative at an explicit probe.  The strict triples are
--   {0,3,4} and {0,4,5}, and neither contains the pair {0,2}.  A strict triple
--   is visible at a normal only when one of its OWN pairs strictly dominates
--   the plane orthogonal to that normal, and that is the whole mechanism.
-- MEASURED, 2026-08-16, exact rationals, two independent generators.  Under
--   UNIFORM sampling the line-normal blind spot appears in 0 of 2483 one-line
--   designs, which is why earlier passes read it as empty.  Under DIRECTED
--   search it appears at once, and the joint blind spot with it.  The cap blind
--   spot alone appears in 2.8 percent and 4.8 percent of the two uniform
--   samples, so it never had the same problem.
-- THE TENTH-HEAVY HYPOTHESIS IS FREE.  Six positive weights sum to one, so some
--   weight is at least 1/6.  That clause excludes no design at all.
import Gtz.Wave.OneLineBlindSpotInhabited
-- THE A1 NEEDLE ANTECEDENT COLLAPSES.  `Gtz.BaseTripleTightLineFreeOffConicHeavyNeedleResidual`
--   carries nineteen hypotheses.  Four of them name the stratum, the pinned base
--   triple and its weak domination.  The other fifteen are FREE: each follows
--   from those four together with the no-strict ledger.
-- THE FIVE PRODUCERS, all landed before this module and never assembled.  The weak
--   direction comes from Family One, because no weak direction makes `{3,4,5}`
--   strict.  The twenty-triple balance family comes from
--   `Gtz.exists_posDef_cardThree_of_lightTriple`, because one light triple makes its
--   complement strict.  The strict separation, the two share sandwiches and the zero
--   discriminant are landed consequences of the tight direction alone.  The positive
--   base residual is landed from line-freeness alone.  The gap needle is the landed
--   complement-jaw law at a tie.
-- THE CONSEQUENCE IS AN EQUIVALENCE.  `Gtz.heavyNeedleResidual_iff_stressFreeStratumIsTieFree`
--   proves the registry axiom EQUAL to the class statement at the empty line family.
--   The four producer layers between the axiom and the class carry no content.  Read
--   the other way, `Gtz.not_heavyNeedleResidual_iff_exists_lineFreeOffConicTie` shows
--   that one line-free off-conic `(6,3)` tie is the ONLY counterexample shape.
-- WHAT THIS RETIRES.  Any future sharpening that adds a hypothesis derivable from the
--   four naming ones is equally empty.  A sharpening is real only when it removes
--   designs, and the removal must be exhibited at a design.
import Gtz.Wave.A1NeedleCollapse

-- ## The wedge minor decides strict domination at rank three
-- WHY THIS IS HERE.  `Gtz.LineFlatSplitSelectorAt` asks for `lead * surplus + sharp`
--   positive at every in-plane probe.  The landed `Gtz.not_forall_sharpBalanceValue_pos`
--   refutes the sharp part alone and the landed flat split factors the value, but
--   nothing related the two parts.  A quadratic form on a plane is a trace and a
--   DETERMINANT, so the relation is a determinant law.
-- THE SHARP DETERMINANT LAW.  `Gtz.sharpBalance_determinant` reads the determinant of
--   the sharp form as the product of the three split measures, the square of the sharp
--   atom bracket and the NORMAL SURPLUS.  The two ingredients of the selector are one
--   object read two ways.  Three hypothesis-free bracket identities of rank three carry
--   it: Cramer, the shadow bracket, and Binet and Cauchy.
-- THE PLANE FORM.  `Gtz.planeForm_determinant` decides any measure-weighted sum of
--   squared readings of directions flat against the normal.  Its determinant at a probe
--   pair is one number, the MINOR, times the square of the plane bracket of the probes.
-- THE GENERAL CRITERION.  The whole wedge balance is one plane form indexed by ordered
--   label pairs, so `Gtz.posDef_iff_surplus_and_wedgeMinor` decides STRICT DOMINATION at
--   rank three by a normal surplus, a wedge minor and ONE probe reading.  Any size, any
--   subset, any unit normal.
-- THE OBJECTIVE.  `Gtz.gtzWeighted_rank_three_of_wedgeMinorSelector` produces weighted
--   GTZ at rank three from three strict inequalities per design, and
--   `Gtz.wedgeMinorSelector_iff_exists_strictTriple` proves that selector EQUAL to the
--   strict half, so it is neither a strengthening nor a weakening.
-- THE ONE-LINE LANE.  `Gtz.wedgeMinor_eq_surplus_mul_flatSplitReduced` factors the wedge
--   minor at a flat set of complement size three, with the surplus as one factor, and
--   `Gtz.exists_sharp_selection_surplus_pos` supplies that surplus from one free label.
--   `Gtz.exists_tallFree_lineFlatSplitSelector_producer` leaves one polynomial
--   inequality and one probe sign.
import Gtz.Wave.OneLineCombinedSharpDeterminant
-- EVERY LANDED (6,3) TIE IS LINE-DEGENERATE.  A repeated atom kills a bracket at
--   every third label, so `Gtz.not_hasLinePattern_lineFree_of_atom_eq` kills
--   line-freeness outright, and `Gtz.atom_injective_of_lineFree` reads the
--   counterexample shape as six DISTINCT atoms.
-- THE TWO LANDED FAMILIES BOTH REPEAT.  `Gtz.not_lineFree_splitClassDesign_six` sends
--   six labels into four classes, so two atoms are equal at EVERY weight vector and
--   EVERY class map -- that covers the whole family behind `Gtz.exists_isTie_six_three`.
--   `Gtz.not_lineFree_nonUniformLeverageTieDesign` and
--   `Gtz.not_isStressFree_nonUniformLeverageTieDesign` retire the named fixture on both
--   counts.  `Gtz.tetraDesign` is size FOUR and `Gtz.diamondTieDesign` is size FIVE, so
--   neither is a `(6,3)` object at all.
-- THE READING IS A WARNING, NOT A PROOF.  A line-degenerate tie family says nothing
--   about the line-free stratum.  What it does say is that the tree has never exhibited
--   a design in the antecedent region, so no measurement there has ever been calibrated.
-- THE FOUR-DIRECTION ROUTE.  `Gtz.not_lineFree_splitTetraDesign` retires the third
--   family the same way.  MEASURED, 2026-08-16, exact rationals plus a directed C search
--   at 200 threads: NINE families of concrete `(6,3)` designs are proved `IsTie`, every
--   one repeats an atom, and the maximum number of DISTINCT directions over all of them
--   is four.  Under directed minimization the margin reaches 1e-12 only as a weight
--   falls to 1e-118, and the limit object is four weight-carrying atoms plus two
--   zero-weight phantoms -- not a `(6,3)` design at all.  With a raw-weight floor of
--   1e-3 the margin stalls near 1e-4 and does not move with line-freeness.  All
--   fourteen near-hits below 1e-11 turned STRICTLY POSITIVE in 34-digit arithmetic.
--   `Gtz.heavyNeedleResidual_of_tie_repeats_an_atom` turns that regularity into a route:
--   if a tie always repeats an atom, the registry axiom follows at once.  THE
--   IMPLICATION IS PROVED AND THE HYPOTHESIS IS FALSE -- refuted in kernel by
--   `Gtz.not_forall_sixThree_isTie_repeats_an_atom` below.  READ THAT BLOCK BEFORE
--   YOU USE THIS ROUTE.  The census regularity is real, but it is a statement about
--   DIRECTIONS, and the equal-atom reading of it is not.
import Gtz.Wave.A1NeedleTieDegeneracy
-- ## THE CRAMER FLOOR AND CEILING FOR THE SMALLEST TRIPLE EIGENVALUE
-- THE IDENTITY.  `Gtz.tripleBracket_smul_eq_wedgeExpansion` is the Cramer expansion of a
--   probe in the wedge dual basis, componentwise, with no independence hypothesis.  One
--   Cauchy-Schwarz per coordinate turns it into
--   `Gtz.sq_tripleBracket_mul_normSq_le_pairAreaSum_mul_form`, and
--   `Gtz.posSemidef_subsetSum_sub_cramerRatio_smul_one` states the Loewner form:
--   `S_C >= (bracket^2 / pairAreaSum) * I`.
-- THE FLOOR IS A STRICT DOMINATION PRODUCER.  `Gtz.posDef_subsetSum_of_pairAreaSum_lt_sq_atomBracket`
--   decides `S_C - I` positive definite from ONE polynomial comparison.  The Sylvester
--   chain of `Gtz.subsetSum_posDef_iff_tripleInvariants` is not read, line-freeness is
--   not read, and NO WEIGHT IS READ.  That last point matters: every refuted clearance
--   route died on the dust-weight channel, and this functional cannot see it.
-- THE CEILING IS A NON-DOMINATION WITNESS.  `Gtz.not_posDef_subsetSum_of_sq_atomBracket_lt_crossNormSq`
--   refutes strict domination from one pair whose area beats the squared bracket, and
--   the refuting direction is that pair's own wedge, written down.  The two ends differ
--   by at most a factor of three, because the pair-area sum has three terms.
-- WHAT IT BUYS ON A1.  `Gtz.heavyNeedleResidual_of_bracketDominantCell` closes a new
--   cell of the registry axiom, and
--   `Gtz.sq_atomBracket_le_triplePairAreaSum_of_lineFreeOffConicTie` confines every
--   possible counterexample to the semialgebraic set where all twenty triples are
--   area-dominant.  `Gtz.isTie_of_dominates_of_forall_pairArea_beats_sq_atomBracket` is
--   the first cheap sufficient condition in the tree for BEING a tie.
-- MEASURED LIMIT, stated plainly.  At an isotropic triple `S_C = 3*I` the floor reads 1
--   and the truth is 3, so the floor cell does not exhaust A1.  The ceiling is TIGHT
--   there.  Neither end dominates a leverage-based floor `4*bracket^2 / leverageSum^2`,
--   which is not landed because it needs the spectral theorem.
import Gtz.Wave.A1NeedleCramerFloor

-- ## The Kirchhoff sign tower, and the shifted Frobenius cell
-- WHY THIS IS HERE.  Every determinantal reading at the K4 stratum is closed, every
--   per-label selector is kernel-refuted, and a positive gap determinant alone is
--   worthless because a `(+,-,-)` signature carries one too.  What was missing is a
--   test that reads the WHOLE pencil rather than its determinant.
-- THE POLARIZATION LAW.  `Gtz.kFourMassTreeSum_polarization` reads the sixteen-term
--   tree sum on a pencil as a cubic whose two middle coefficients pair one vector
--   against the eight-term contraction polynomial of the other.  One `ring` step.
--   `Gtz.trace_adjugate_kFourLaplacian_mul` is its matrix twin, and
--   `Gtz.det_add_smul_fin_three` supplies the general mixed determinant.
-- TWO EXCLUSION LAWS.  `Gtz.kFourGapInvariantOne_pos_of_posDef` and
--   `Gtz.kFourGapInvariantTwo_pos_of_posDef` are one trace of two definite matrices
--   each.  The second excludes a selection whose gap determinant is positive while
--   its gap is indefinite, which no Loewner comparison reaches.
-- THE CELL.  `Gtz.posDef_sub_of_shifted_trace_adjugate` proves strict domination from
--   ONE trace inequality at any shift below one, with no eigenvalue and no square
--   root.  At the optimal rational shift `Gtz.KFourPencilCellFires` is three
--   polynomial inequalities in the four forest coefficients.
-- THE COMPLETE FOREST CRITERION.  The two invariants are also SUFFICIENT with the
--   determinant sign: `Gtz.posDef_directionChartGap_of_invariantTriple` congruates by
--   the mass whitener and reads Descartes off the characteristic cubic through the
--   landed inertia bridge.  `Gtz.posDef_directionChartGap_iff_forestTriple` is the
--   outcome -- strict domination IS three spanning-forest sums of the signed gap
--   weight, with no matrix in the statement.
-- WHAT IT CLOSES.  `Gtz.KFourForestTripleTotal` is EQUIVALENT to
--   `Gtz.KFourUniversalStrictTree` (`Gtz.kFourUniversalStrictTree_iff_forestTripleTotal`),
--   so `Gtz.directionChartIsTieFree_kFour_of_forestTripleTotal` closes the WHOLE
--   registered chart obligation and `Gtz.kFourGaugeAndPivotWallClosure_of_forestTripleTotal`
--   closes the A3 component route, both from one polynomial statement over sixteen
--   explicit trees.  Being an equivalence it cannot be refuted by a hunt.
-- WHERE THE CELL'S LIMIT IS.  The shifted Frobenius cell is a STRICTLY WEAKER producer
--   and it is NOT total.  `Gtz.kFourPencilCell_not_total` refutes totality in kernel at
--   `Gtz.pencilCellRefuterPoint`, the exact landing point of a directed hunt of four
--   hundred thousand restarts, where all sixteen trees fail the cell and two of them
--   still dominate strictly.  A uniform record of four thousand chart points and
--   fourteen thousand seven hundred gauge-wall points did not see it.
import Gtz.Wave.KirchhoffSignTower
-- ## THE REPEATED-ATOM HYPOTHESIS AT (6,3) IS FALSE, AND THE ROUTE IS REPAIRED
-- THE REFUTATION.  `Gtz.heavyNeedleResidual_of_tie_repeats_an_atom` asks that every
--   (6,3) tie carry two distinct labels with EQUAL atom vectors.
--   `Gtz.not_forall_sixThree_isTie_repeats_an_atom` refutes that hypothesis in kernel.
--   The implication stands and the door cannot open.
-- WHY IT HAD TO FAIL.  `Gtz.atomMatrix` is `Matrix.vecMulVec g g`, so it is blind to
--   the sign of the atom, and Parseval, `Gtz.subsetSum`, `Gtz.Dominates` and
--   `Gtz.IsTie` read the atoms ONLY through it.  `Gtz.isTie_negateAtom_iff` proves the
--   transfer the landed `Gtz.negateAtom` never carried: a sign flip at one label fixes
--   every subset sum, hence fixes the tie predicate.  Atom equality is not invariant
--   under that action.  A hypothesis that is not invariant under a symmetry of its own
--   conclusion is the wrong hypothesis.  `Gtz.exists_isTie_atom_ne_of_isTie_of_atom_eq`
--   is the general form: every tie with a repeated nonzero atom yields a second tie in
--   which that same pair is distinct, at every size and every rank.
-- THE WITNESS.  `Gtz.antipodalTetraDesign` is the regular tetrahedron tie with two of
--   its four directions split into ANTIPODAL pairs.  Its six atoms are six of the eight
--   vectors of the cube, its weights are one eighth four times and one quarter twice.
--   Twelve triples read three distinct directions and have gap `3 - a aᵀ` at the missing
--   direction, positive semidefinite by Cauchy-Schwarz and singular at `a`.  Eight
--   triples read a direction twice and are rank deficient.  `Gtz.antipodalTetraDesign_isTie`
--   and `Gtz.antipodalTetraDesign_atom_injective` are both in kernel, on the three
--   standard axioms.  `Gtz.doubledTetrahedronDesign` is the same shape with EQUAL
--   duplicates and was never proved a tie anywhere in the tree.
-- THE REPAIR, AND IT MERGES TWO CAMPAIGN THREADS.  Two bridges reach the same registry
--   axiom.  `Gtz.heavyNeedleResidual_of_tie_hasCloneMatrixPair` takes equal atom
--   MATRICES, the sign-flip closure of the refuted hypothesis.
--   `Gtz.heavyNeedleResidual_of_tie_hasParallelPair` takes `Gtz.HasParallelPair`, which
--   is weaker still and is EXACTLY the conclusion that
--   `Gtz.sixThree_hasParallelPair_of_isTie_of_coplanarStress_unconditional` already
--   delivers on the coplanar-stress branch.  So A1 and the (6,3) hinge now ask for ONE
--   statement.  The mechanism is `Gtz.tripleBracket_eq_zero_of_atomMatrix_eq_outer`: two
--   atoms with one rank-one matrix have all three two-by-two minors at zero.
--   `Gtz.crossMinor_slot_eq_zero_of_atomMatrix_eq` proves that at EVERY slot pair with no
--   case split, and `Gtz.hasParallelPair_of_atomMatrix_eq` reads it as a parallel pair.
--   So the clone form IMPLIES the parallel form, and the parallel bridge subsumes the
--   clone bridge.  Prove ONE statement.
-- WHAT A PROOF MUST CONSUME, AND THIS IS NOT A MEASUREMENT.  The repaired hypothesis is
--   FALSE one size down.  `Gtz.not_forall_isTie_hasParallelPair_fourThree` is two landed
--   theorems put together: `Gtz.tetraDesign_isTie` and
--   `Gtz.tetraDesign_not_hasParallelPair`.  The regular tetrahedron is a (4,3) tie with
--   NO parallel pair.  `Gtz.not_forall_isTie_hasCloneMatrixPair_fourThree` says the same
--   of the clone form.  So NO size-generic argument reaches either hypothesis, and any
--   proof must consume `m = 6`.  The tetrahedron is the exact obstruction.
-- FIELD, TESTED NOT ASSERTED.  The minor-vanishing core is FIELD-GENERIC: the same
--   `linear_combination` closes it over an arbitrary field and over the complex numbers.
--   The order step of the witness is genuinely real -- `positivity` on the gap's sum of
--   squares over the complex numbers fails at `failed to synthesize instance of type
--   class LE ℂ`.  RANK: the sign-flip transfer is generic in size and rank; the bracket
--   lemmas and both bridges are rank three.
-- THE WITNESS DOES NOT TOUCH THE REGISTRY AXIOM.  It has a parallel pair at ratio minus
--   one, so `Gtz.not_lineFree_antipodalTetraDesign` and
--   `Gtz.not_isStressFree_antipodalTetraDesign` keep it out of the antecedent region.
-- SIX DISTINCT DIRECTIONS, STILL OPEN, AND NO MARGIN EXISTS.  MEASURED, 2026-08-16, C
--   with OpenMP at 200 threads, calibrated against the landed
--   `Gtz.nonUniformLeverageTieDesign` which reads the objective at exactly one.  Uniform
--   sampling saw 0 of 110767 valid primitive draws within 1e-3 of one, and 0 of 16
--   million below one.  A directed anneal reached 1 + 9.3e-13 but only by sending a
--   length ratio to `e^17` and three weights to 1e-17.  With a length cap the route
--   switches to a leverage at 2.5e-5.  With BOTH floors the margin stalls near 5e-4.
--   Every near hit was STRICTLY positive in 34-digit arithmetic.  READING: the primitive
--   infimum appears to BE one, so NO uniform margin bound can prove the parallel-pair
--   conjecture, and any proof must be a boundary or rigidity argument.
import Gtz.Wave.TieAtomRepeatRefutation

-- Phase 8 (mv-weightregular): a domination engine whose every reading is bounded,
-- plus three laws the tree did not carry.
-- THE ENGINE.  `Gtz.dominates_iff_posSemidef_projectionBlock` decides domination by
--   `P_C >= diag t_C`.  `Gtz.posDef_gap_iff_posDef_projectionBlock` is its strict twin,
--   and `Gtz.dominates_of_projectionBlock_ge_weightCap` replaces the weight diagonal by
--   ONE scalar cap.  `Gtz.not_isTie_of_projectionBlock_gt_weightCap` turns a strict cap
--   into a tie exclusion.
-- WHY THE CAP.  `Gtz.weightCap_le_one_of_projectionBlock_ge` proves a firing cap is at
--   most one, and the tree already proves `0 <= P <= 1`.  So the engine reads only
--   numbers in the closed unit interval, while `Dominates` reads atoms `g_c = h_c/sqrt(t_c)`
--   that grow without bound as a weight goes to zero.  The dust-weight channel, which the
--   ledger names as the escape that defeats every margin mechanism, is a REGULAR limit here.
-- THE COST IS THE SPREAD, AND NOTHING ELSE.
--   `Gtz.posDef_gap_iff_projectionBlock_gt_weightCap_of_constant` is an equivalence on the
--   constant-weight locus.  NOT VACUOUS: `Gtz.exists_projectionBlock_gt_weightCap_icosaDesign`
--   fires it at the tree's own (6,3) anchor, whose weights are all 1/6.
-- MEASURED, 2026-08-16, C with OpenMP at 200 threads, and this is a measurement.  Over
--   random (6,3) designs the strict cap is SOUND at every one of about 100000 firings, it
--   excludes 95 percent of designs as ties at generic weights, and 98 percent in the dust
--   channel -- coverage RISES as the weights degenerate.  At the two shipped (6,3) ties
--   the cap margin is at most zero, so the engine is tight exactly where it must be.
-- THREE LAWS.  `Gtz.stress_support_orthogonal_iff_pos_side` reads a stress two-sidedly,
--   where the tree had only one direction.  `Gtz.hasParallelAtomPair_of_card_stressSupport_le_three`
--   gives a parallel pair from at most three live labels, at every size and every rank, with
--   NO uniqueness and NO tie hypothesis -- the tree had this for supports one and two only,
--   and only inside a (7,3) taxonomy that assumes the stress space is a line.
--   `Gtz.sum_pair_weight_mul_pairGram` and `Gtz.sum_pair_weight_mul_sq_dotProduct` state the
--   second moment over the ATOMS, and `Gtz.sum_weightProduct_mul_det_subsetSum` fuses the
--   volume-sampling identity into one statement.
import Gtz.Wave.TieParallelPairWeightRegular

-- Phase 8 (mv-capfoil): the weight cap does NOT decide branch (i), and three order laws.
-- THE REFUTATION.  `Gtz.exists_stressFree_sixThree_beyond_weightCap` gives an explicit
--   (6,3) design, `Gtz.capFoilDesign`, with INTEGER atoms
--   ![[1,1,2],[-1,0,1],[-1,-1,-1],[2,0,1],[1,-1,0],[0,2,-1]] and weights
--   ![1/14, 8/21, 1/7, 1/21, 3/14, 1/7].  It is stress-free
--   (`Gtz.capFoilDesign_isStressFree`), so it has no parallel pair
--   (`Gtz.capFoilDesign_not_hasParallelPair`), and the triple {0,1,5} dominates STRICTLY
--   (`Gtz.capFoilDesign_posDef_gapTriple`), so it is not a tie.  And
--   `Gtz.capFoilDesign_not_posDef_projectionBlock` proves that NO injective selection and
--   NO admissible cap satisfies the floor of `Gtz.not_isTie_of_projectionBlock_gt_weightCap`.
--   The engine is sound, but it cannot by itself empty the stress-free stratum of ties, so
--   it cannot close branch (i) of `Gtz.sixThree_stress_trichotomy` alone.
-- WHY THE CAP LOSES.  `Gtz.weightCap_lt_projectionDiagonal_of_posDef` says a firing cap sits
--   below every selected diagonal entry, and `Gtz.sq_projection_lt_pairGap_of_posDef` says
--   its two-label minor sits below the squared off-diagonal entry.  Both readings are
--   size-generic and rank-generic.  `Gtz.not_posDef_projectionBlock_of_pairFloor` turns the
--   pair reading into the refutation, and it reads a THIRD selected label.  It has to:
--   `Gtz.exists_open_pair_rankThree` proves that at rank three every design carries two
--   labels whose two-by-two Gram gap is open, so no two-label rule closes at every pair.
--   The obstruction is the second moment `Gtz.sum_pair_weight_mul_sq_dotProduct` against
--   `Gtz.sum_sq_weight_lt_one`.
-- THREE ORDER LAWS.  `Gtz.posDef_transpose_mul_sub_smul_one_comm` and
--   `Gtz.posDef_smul_one_sub_transpose_comm` are the strict transpose flips at a SCALAR
--   level, which the tree had only for `PosSemidef` or only at level one.  The lower side
--   needs a square matrix, the upper side does not.
--   `Gtz.posDef_projectionBlock_sub_smul_one_iff_complement` reads a complementary block of
--   the projection form in the LOEWNER order at size twice the rank:
--   `P_C > t*1` exactly when `P_Cc < (1-t)*1`.  The tree carried only the determinant
--   shadow `Gtz.det_submatrix_eq_det_one_sub_complement`.  The proof factors the block as a
--   SQUARE matrix, which is the step that (4,3) and (5,3) do not have.
-- MEASURED, 2026-08-16, C with OpenMP at 200 threads, exact rationals in Julia.  Over two
--   million random (6,3) designs the strict cap fails on 6.2 percent of the STRESS-FREE
--   ones at generic weights, and a directed hunt reaches a cap margin of -0.137 at a
--   Hadamard ratio of 0.4, far from the stressed boundary.  Every uniform hit was rechecked
--   in exact rationals.  At the shipped foil the cap margin is -0.0208 and the true strict
--   margin is +0.1608.
import Gtz.Wave.StressFreeCapRefutation

-- Phase 8 (mv-blockaniso): the anisotropy criterion, read on the projection block.
-- THE BOUNDED READING.  `Gtz.posDef_three_of_trace_nonneg_of_two_mul_frobeniusNormSq_lt`
--   decides strict domination from the trace and the Frobenius norm of the GAP matrix
--   `S_C - 1`.  That matrix carries raw Gram entries, which increase without limit when a
--   weight becomes small.  `Gtz.projectionGap` is the same question on the block
--   `P_C - diag t_C`, whose entries all sit in the unit interval, and
--   `Gtz.not_isTie_of_projectionGap_isotropy` is the engine: ONE selection with nonnegative
--   block trace and block Frobenius mass under half the squared block trace already refutes
--   `Gtz.IsTie`.  `Gtz.trace_projectionGap_le_rank` and `Gtz.sum_sq_projectionBlock_le_rank`
--   put both quantities below the rank, and `Gtz.weight_mul_leverage_mem_unitInterval` puts
--   every leverage share in `[0, 1]`.  `Gtz.frobeniusNormSq_projectionGap_gramForm` clears
--   both weight roots, so the whole hypothesis is a polynomial in weights and Gram entries.
-- THE COMPLEMENTARY READING.  `Gtz.blockSquareMass_add_crossMass` cuts idempotency along a
--   subset: block mass plus cross mass is the block diagonal.  `Gtz.crossMass_compl` says the
--   two sides of one cut read the SAME cross pairs, so the cross mass cancels and
--   `Gtz.blockSquareMass_compl` compares a block with the block on the COMPLEMENTARY labels,
--   with no eigenvalue and no size hypothesis.
--   `Gtz.frobeniusNormSq_projectionGap_complementBlockForm` puts the criterion in that shape
--   and `Gtz.not_isTie_of_complementBlockSquareMass` is the engine read there.
--   `Gtz.crossBlockMass_le_of_isTie` is the budget: at a tie every selection carries a cross
--   mass under a ceiling that the selection alone supplies.
-- THE CRITERION IS SIGN-BLIND, in the tree's established sense.  `Gtz.atomMatrix` is
--   `Matrix.vecMulVec g g`, so it does not read the sign of an atom.
--   `Gtz.signFlipDesign` multiplies each atom by its own scalar of
--   square one, `Gtz.isTie_signFlipDesign_iff` says `Gtz.IsTie` does not change, and
--   `Gtz.projectionGap_isotropy_signFlipDesign_iff` says the criterion does not change either.
--   The engine therefore cannot separate two designs that `Gtz.IsTie` cannot separate, which
--   is the symmetry test every candidate instrument on this branch has to meet.
-- THE TWO TESTS DO NOT CONTAIN EACH OTHER.  `Gtz.capFoil_isotropy_tests_incomparable` proves
--   both directions at `Gtz.capFoilDesign`, the design at which no scalar cap fires anywhere.
--   The triple {0,3,5} has block trace 47/42 and block Frobenius mass 1081/1764, so the block
--   test fires, while its gap has trace 13 and Frobenius mass 91, so the gap test does not.
--   The triple {1,3,5} does the opposite.  `Gtz.capFoil_not_isTie_of_projectionGap` refutes
--   the tie through the bounded engine alone.
-- THE THRESHOLD IS EXACT AT SIZE FOUR.  `Gtz.tetraDesign_projectionGap_boundary`: every
--   injective triple of `Gtz.tetraDesign` has block trace 3/2 and block Frobenius mass 9/8,
--   so the squared trace is EXACTLY twice the mass.  The engine is silent at (4,3) by zero
--   margin, which is what a size-six statement must do.
-- HONEST SCOPE.  The criterion is sufficient and not necessary.  It reads two of the three
--   invariants of a 3x3 spectrum, so it does not decide the anisotropic positive definite
--   blocks.  It does NOT close branch (i) of `Gtz.sixThree_stress_trichotomy`, and its margin
--   still falls to zero at the tie boundary.  What changes is the channel.
-- MEASURED, 2026-08-16, exact rationals in Julia, `Rational{BigInt}` throughout.  Over 3000
--   random stress-free (6,3) designs the block test covers 99.0 percent and the gap test 93.2
--   percent, and together they cover 99.6 percent.  On 300 dust rays, where one atom is
--   scaled by up to one million and its weight becomes small in inverse square proportion,
--   the gap test stops on 155 rays and the block test on 8.  On the dust ray of the foil the
--   gap test stops at scale two and the block test still fires at scale ten to the ninth,
--   where the smallest weight is 1.7e-13 and the largest leverage is 4.3e18.
import Gtz.Wave.ComplementBlockBudget

-- THE WEIGHT ELIMINATION ON BRANCH (i), AND THE RECOGNITION OF THE BRANCH FROM ATOM DATA.
-- THE CRAMER LAW.  `Gtz.weight_mul_det_veroneseGrid`:
--   `weight c * det (veroneseGrid atom) = veroneseWeightMinor atom c`, where the minor is
--   the determinant of the grid with row `c` exchanged for `![1,1,1,0,0,0]`.  The tree
--   carried only `Gtz.weight_eq_veroneseGrid_inv_of_stressFree`, which needs an inverse and
--   needs stress-freeness.  This form is polynomial in the atoms, needs neither, and holds at
--   every `(6,3)` design.  Rows of the grid are the functionals `Q |-> g_c^T Q g_c` and the
--   replacement row is the TRACE functional, so a weight is a determinant of six linear
--   functionals with one of them exchanged for the trace.
-- THE CORE IS RING-GENERIC.  The Cramer step is `Matrix.cramer_apply` against
--   `Matrix.mul_adjugate` and it typechecks over any commutative ring at any finite index
--   type.  NO FIELD SEPARATION IS CLAIMED.  Over the complex field the sign clauses fail to
--   elaborate only for want of the scoped instance `LT ℂ`, and with `open ComplexOrder` they
--   elaborate.  What needs an order is the positivity, not the algebra.
-- THE ELIMINATION IS AN EQUIVALENCE.  `Gtz.exists_stressFree_design_iff_veronese_conditions`:
--   an atom family carries a stress-free `(6,3)` design EXACTLY when its Veronese determinant
--   is nonzero, its six weight minors share that determinant's sign, and they total it.  The
--   forward reading turns `weight_pos` into six polynomial inequalities in the eighteen atom
--   coordinates and `weight_sum_one` into one polynomial identity.  The converse builds the
--   design back, through `Gtz.stressFreeDesignOfAtoms` and the two-way Parseval reading
--   `Gtz.sum_smul_atomMatrix_eq_one_iff_veronese`, the identity companion of the shipped
--   `Gtz.sum_smul_atomMatrix_eq_zero_iff_veronese`.  Branch (i) is the semialgebraic set that
--   three polynomial conditions cut out.
-- THE GAUGE IS EXACT AND THE SIGN LAW IS INHERITED, NOT PROVED.  `veroneseCoords` is
--   homogeneous of degree two, so `Gtz.veroneseGrid_smul_atoms` says a per-label rescaling
--   multiplies row `c` by `scale c ^ 2` and touches nothing else.  The determinant picks up
--   the product of the squares and the `c`-th minor picks up the same product with the `c`-th
--   factor DELETED.  `Gtz.veroneseGrid_smul_atoms_of_sq_eq_one` therefore leaves the grid
--   EQUAL under a per-label sign flip, not equal up to sign, so every determinant in the
--   module is invariant under the group that `Gtz.IsTie` is invariant under by
--   `Gtz.isTie_signFlipDesign_iff`.
-- THE SHARES ARE PROJECTIVE.  `Gtz.veroneseShareForm` multiplies the leverage into the minor
--   and scales exactly like the determinant, so `Gtz.atomShare` is a ratio of two forms of
--   equal weight.  `Gtz.atomShare_eq_of_atom_smul_of_stressFree`: two stress-free `(6,3)`
--   designs whose atoms are proportional label by label carry the SAME shares.  The primed
--   sibling proves the same fact from uniqueness of the stress-free weights in five lines,
--   and it is kept to record that the FACT is cheaper than the FORMULA.
-- THE SHARE CAP IS STRICT ON BRANCH (i).  `Gtz.leverage_mul_one_sub_atomShare` is exact at
--   every size and rank: `l_c (1 - share_c)` is the weighted mean square correlation of atom
--   `c` with the OTHER atoms.  So `share_c = 1` says atom `c` is orthogonal to all the
--   others, and then `Gtz.orthogonalPairConic` is an EXPLICIT nonzero conic through all six
--   directions.  `Gtz.stressFree_iff_no_conic_sixThree` forbids that, whence
--   `Gtz.atomShare_lt_one_of_stressFree`.  The shipped `Gtz.atomShare_le_one_ofAnyRank` is
--   not strict and this is, and the weight-free reading is
--   `Gtz.veroneseShareForm_lt_sq_det_of_stressFree`.
-- THE NORMAL OVERFLOW LAW.  `Gtz.exists_overshoot_of_forall_dotProduct_eq_zero`: let a
--   NONEMPTY set of labels read zero against a nonzero probe.  Then some label OUTSIDE that
--   set overshoots the probe, `leverageOf probe < (g_x . probe)^2`.  Parseval spends the whole
--   probe leverage on the complement and the complement carries strictly less than the total
--   weight, so one term must overshoot.  Any size, any rank.  At rank three
--   `Gtz.exists_third_label_normal_gap_pos` reads it on the plane two atoms span: a THIRD
--   label makes that triple's gap strictly positive ALONG the normal, which is the one
--   direction in which a heavy pair contributes nothing.  This is a third-label selector of
--   the kind `Gtz.exists_open_pair_rankThree` says every branch-(i) argument must have.
-- HONEST SCOPE.  Nothing here decides branch (i).  It moves every branch-(i) hypothesis off
--   the weight vector and onto the atoms, and it adds ONE new strict constraint, the share
--   cap.  The normal overflow gives one of three directions and not the other two.
-- MEASURED, 2026-08-16.  C with OpenMP at 200 threads in the tight-frame chart, rechecked in
--   __float128 with a Jacobi eigensolver.  UNIFORM: 40 million random designs, minimum margin
--   2.71e-3, zero below 1e-3, zero negative.  DIRECTED: 60000 restarts of 60000 steps reach
--   margin 4.2055e-6, which is 331 times below the campaign's previous record.  The share
--   formula `atomShare c = det (grid with row c replaced) / det grid` on the UNIT directions
--   agrees with the design's share to 30 digits at that point.  Binned by margin over all
--   60000 local minima, the geometric mean of `1 - max share` falls from 1.8e-1 at margin
--   1e-0.5 to 2.0e-3 at margin 1e-3.5, the normalized Veronese determinant falls from 4.0e-2
--   to 6.4e-4, the largest leverage rises from 33 to 1.2e4 and the smallest weight falls from
--   1.5e-2 to 5.9e-5.  Every one of the four degenerates together, at a common rate near the
--   square root of the margin.  So the measured approach to a stress-free tie is an approach
--   to the SHARE-ONE boundary, which is the boundary this module proves branch (i) does not
--   contain.  That is measurement, not kernel.
import Gtz.Wave.VeroneseWeightElimination

-- ================================================================================
-- Gtz/Wave/ShareOneForcingConic.lean, Gtz/Wave/ShareOneForcingWitness.lean and
-- Gtz/Wave/ShareOneForcing.lean, 2026-08-16.  THE SHARE-ONE BOUNDARY, READ FROM THE TIE
-- SIDE.  The wave above caps every share of a branch-(i) design strictly below one.  These
-- three modules answer the two questions that cap raises: is the cap uniform, and does the
-- share-one locus force anything.
-- THE FORCING STATEMENT IS THE TARGET.  `Gtz.ShareOneForcing` says a stress-free `(6,3)` tie
--   carries a share of one.  Its consequent is false at every design of the stratum by
--   `Gtz.atomShare_lt_one_of_stressFree`, so `Gtz.shareOneForcing_iff_stressFreeSixThreeTieFree`
--   makes it the SAME PROPOSITION as branch (i).  An implication with an always-false
--   consequent is the negation of its antecedent.  A proof of the forcing statement is a
--   proof of branch (i) and nothing less, so the forcing is a restatement and not a route.
-- THE CAP NEEDS NO STRESS.  `Gtz.exists_posDef_triple_of_atomShare_eq_one`: at rank three and
--   every size, a design with a share of one carries a STRICTLY dominating triple.  The share
--   of one makes the atom orthogonal to all the others, so the others live in its orthogonal
--   plane.  Rank-two GTZ (`Gtz.gtz_rank_two`, a theorem) covers that plane with a pair, and
--   `Gtz.deflateAtZeroAtom` re-normalizes the plane design after removing half of the
--   share-one label's weight, which turns the weak covering into a strict one.  Hence
--   `Gtz.atomShare_lt_one_of_isTie`, the tie twin of the stratum cap, with the stress
--   hypothesis dropped.  `Gtz.shareOneForcing_of_stressFreeSixThreeTieFree_tieOnly` records
--   that the collapse of the forcing needs only the tie.
-- THE HYPERPLANE NO-GO.  `Gtz.atomShare_eq_one_of_forall_dotProduct_normal_eq_zero`: an atom
--   that alone reads a direction has share exactly one, because Parseval spends the whole of
--   that direction on it and Cauchy-Schwarz is then tight.  So
--   `Gtz.not_isTie_of_forall_dotProduct_normal_eq_zero`: a rank-three design whose atoms lie
--   in ONE PLANE apart from a single label is never a tie.  At `(6,3)` the same configuration
--   also carries a stress (`Gtz.not_isTie_and_hasStress_of_five_coplanar`).
-- THE HEAVY FLOOR IS FOUR.  `Gtz.posDef_subsetSum_of_forall_leverage_le_one`: a set of two or
--   more labels whose complement is all light strictly dominates.  The landed balance law
--   `Gtz.posDef_subsetSum_compl_of_baseShare_lt` supplies it, because a light label's share
--   never exceeds its weight and the selected weights beat their own maximum.  Hence
--   `Gtz.four_le_card_heavySet_of_isTie`: a rank-three tie carries at least FOUR labels of
--   leverage above one, one more than the unconditional three of `Gtz.three_le_card_heavySet`.
--   The regular tetrahedron has exactly four, so the floor is sharp.
-- THE FRAME KIT.  `Gtz.smul_eq_orthogonalTriple_expansion` is a division-free orthogonal
--   basis identity in three-space whose only hypothesis is one orthogonality.  It gives
--   `Gtz.frame_parseval` and `Gtz.frame_inPlane_pairing`, which read every probe against the
--   plane of a direction with no eigenvalue and no spectral theorem.
-- THE CAP IS NOT UNIFORM ON THE STRATUM.  `Gtz.tiltedDesign` is an explicit rational family:
--   one pole `(0,0,z)` with weight `2/3` and five planar directions `(2,0)`, `(0,2)`,
--   `(-2,-2)`, `(2,-2)`, `(-2,2)` lifted by a tilt, with weights `1/12, 1/12, 1/12, 1/24,
--   1/24`.  The five lifted points sit on a conic that misses the pole, so the family is
--   stress-free for every nonzero tilt, and `Gtz.atomShare_tiltedDesign_zero` reads the pole
--   share as `1 - tilt^2/3`.  `Gtz.not_uniform_atomShare_cap_of_stressFree`: the stress-free
--   stratum carries shares arbitrarily near one.  So the CLOSURE of branch (i) meets the
--   share-one locus, the strict cap is NOT a positive-distance separation, and no uniform
--   share margin exists on the stratum.  The family is not a tie.
-- THE COPLANARITY RIGIDITY.  `Gtz.exists_commonPerp` builds a common perpendicular of two
--   vectors from a singular three-by-three matrix.  With it,
--   `Gtz.exists_conic_of_common_normal_off_pair`: a nonzero normal that annihilates every
--   atom except two named ones gives a nonzero conic through all six directions.  Hence
--   `Gtz.not_coplanar_quadruple_of_stressFree`: NO FOUR atoms of a stress-free `(6,3)` design
--   are coplanar, and `Gtz.not_five_coplanar_of_stressFree` for five.
-- HONEST SCOPE.  Nothing here decides branch (i).  The share cap on ties is strict but this
--   wave proves no floor for it, and a quantitative share cap would need a weight floor that
--   the descent removes.
-- FIELD.  The statement of `Gtz.exists_posDef_triple_of_atomShare_eq_one` typechecks over
--   the complex numbers under `open ComplexOrder`, so the separation is not a scoped-instance
--   artifact.  The PROOF is real, and it is real at one named step: it consumes the SHARP
--   rank-two constant one from `Gtz.gtz_rank_two`.  Over the complex numbers that constant is
--   `alpha_2`, which the tree bounds by `1/2 <= alpha_2 <= 2 - 2/sqrt 3` with the upper end
--   witnessed by the `ℂ²` SIC.  With the shipped deflation at half the weight, the covering
--   pair beats the identity only when the share-one label carries weight above
--   `2 * (1 - alpha_2) / (2 - alpha_2)`, which lies between 0.268 and 2/3.  So the complex
--   theorem holds for a heavy share-one label and is open for a light one.
-- RANK.  The frame kit and part eight are rank three, because the cross product and the
--   three-dimensional Cauchy-Schwarz are.  The deflation of part three is rank two and any
--   size.  The heavy floor is rank three through
--   `Gtz.posDef_subsetSum_compl_of_baseShare_lt`, whose trace step reads the rank.
-- SIGN.  `Gtz.planeFirst` and `Gtz.planeSecond` see the sign of their direction, but no
--   conclusion mentions them.  Every headline statement reads only `Gtz.atomShare`,
--   `Gtz.leverageOf`, `Gtz.subsetSum` and squared pairings, so all of them are invariant
--   under the per-label sign group that `Gtz.IsTie` is invariant under.
-- MEASURED, 2026-08-16, C with OpenMP at 200 threads.  CALIBRATION FIRST: the probe
--   reproduces `Gtz.tiltedWeights`, `Gtz.atomShare_tiltedDesign_zero` and the hand value
--   `det (veroneseGrid (tiltedAtoms tilt)) = -3072 * z^2 * tilt^2` to fifteen digits at four
--   tilts, so the solve, the share and the margin path all read landed theorems correctly.
--   UNIFORM: 200 million Gaussian direction draws give 5.5 million designs with all six
--   weights positive.  The smallest margin is 1.76e-2 and the smallest share defect is
--   1.46e-4.  Uniform sampling never approaches a tie.
--   DIRECTED: 40000 restarts of 300000 steps reach margin 1.43e-11, five decades below the
--   previous wave's 4.2055e-6, with the smallest weight at 3.74e-12.  So the margin infimum
--   on the stratum is zero and the collapse channel is a weight that starves.
--   THE SHARE DEFECT DOES NOT FOLLOW THE MARGIN.  Binned by margin, the geometric mean of
--   `1 - max share` falls only from 2.0e-1 at margin 1e-0.5 to 3.2e-2 at margin 1e-7, a
--   fitted exponent near 0.13.  More to the point, the per-bin MAXIMUM of `1 - max share`
--   stays between 0.34 and 0.44 in EVERY bin down to margin 1e-7.5.  There are near-ties of
--   margin below 1e-7 whose largest share is about 0.64.  The previous wave's reading, a
--   fitted exponent 0.65 with `1 - max share` at 2.0e-3 by margin 1e-3.5, is NOT reproduced
--   here: this run reads 9.3e-2 in that bin.  The two runs use different parameterizations
--   and different descents, and only this one is calibrated against landed theorems.  The
--   claim that the largest share runs to one as the margin runs to zero is measurement that
--   this wave does not confirm.
--   THE SHARE-ONE APPROACH IS NOT THE TIE APPROACH.  `Gtz.tiltedDesign` reaches share
--   `1 - tilt^2/3` at margin 0.49 for every tilt below 0.1.  So the closure of branch (i)
--   meets the share-one locus far away from any tie.  That is measurement, not kernel.
import Gtz.Wave.ShareOneForcingConic
import Gtz.Wave.ShareOneForcingWitness
import Gtz.Wave.ShareOneForcing

-- FORK-200.  THE BALANCE LAW IS SHARPER THAN ITS TRACE, AND CORANK ONE IS AN
--   EQUIVALENCE.  `Gtz.posDef_subsetSum_compl_of_baseShare_lt` reaches the residual
--   engine through `Gtz.trace_sub_two_le_dotProduct_of_quadForm_le_self`, which drops
--   two eigenvalues.  `Gtz.posDef_subsetSum_compl_of_residual_invariants` reaches the
--   same engine through the three elementary symmetric functions of
--   `Gtz.residualShift`, which decide positive definiteness exactly at rank three.
--   `Gtz.sharp_law_strictly_improves_trace_law` exhibits one `(6,3)` design and one
--   base set where the trace hypothesis is FALSE and the sharp one is TRUE, so the
--   improvement is strict and not a restatement.
--   `Gtz.not_posDef_residualShift_tetraDesign` calibrates it: at the tetrahedron tie
--   the shifted residual carries the dropped atom as a null vector, so the law fails
--   there exactly, as it must.
--   `Gtz.corankOne_dominates_iff_sum_coLeverageRatio_le_one` closes the converse that
--   `Gtz.dominates_of_sum_coLeverageRatio_le_one` records as open: at `m = k + 1` the
--   complementary projection is symmetric, idempotent and of trace one, so
--   `Gtz.exists_orthonormalFrame_of_symmetric_idempotent` factors it through one
--   column.  `Gtz.corankOne_posDef_gap_iff_sum_coLeverageRatio_lt_one` is the strict
--   twin and `Gtz.corankOne_isTie_iff_forall_sum_coLeverageRatio_eq_one` the tie
--   reading, cross-checked against `Gtz.isTie_iff_leverage_identity` by
--   `Gtz.sum_coLeverageRatio_eq_one_of_isTie_viaLeverageIdentity`.
--   MEASURED, NOT KERNEL: on branch (i) the deepest near-tie reached carries every
--   landed necessary condition slack by order one, so intersecting them cannot close
--   the branch.
import Gtz.Wave.TieConstraintIntersection
import Gtz.Wave.TieConstraintIntersectionCorankOne

-- FORK-200 (continued).  THE FREE-MASS ARM DOES NOT COVER BRANCH (i).
--   `Gtz.kFourDesign` is the K4 edge design at uniform weight: six atoms, every
--   weight `1/6`, every share `1/2`, every leverage `3`, and stress-free by
--   `Gtz.kFourDesign_stressFree`.  Its vertex star `{0,2,4}` dominates STRICTLY, and
--   `Gtz.subsetSum_kFourDesign_star_sub_one` identifies the star gap with the landed
--   `Gtz.rootStarGap`.  Yet `Gtz.freeMassBudget_kFourDesign_star` is `6/5`, so the
--   budget hypothesis of `Gtz.posDef_gap_of_freeMassBudget` is FALSE there.
--   `Gtz.freeMass_certificate_misses_on_stressFree_sixThree` packages the miss.
--   READING.  The free-mass arm and the balance law are COMPLEMENTARY, not nested.
--   At the K4 star the balance law fires and the budget does not.  At the deepest
--   measured near-ties the budget fires and the balance law does not.  Neither arm
--   alone can be the covering criterion for the stratum.
--   MEASURED, NOT KERNEL.  On one million uniform stress-free `(6,3)` samples the
--   free-mass arm fires at 100.0000 per cent and the isotropy arm at 33.27 per cent,
--   yet a directed hunt reaches a NON-DEGENERATE design where BOTH arms of
--   `Gtz.HasStrictCertificate` fail on all twenty triples, at minimum weight 0.110,
--   Veronese determinant 0.680 and smallest quadruple defect 1.280.  So the
--   certificate branch of `Gtz.sixThree_exists_posDef_triple_of_stressFree` is empty
--   on an open region and not only at ties.  The balance law fires there, so adding
--   a balance arm to `Gtz.HasStrictCertificate` is the indicated repair.
--   `Gtz.not_hasStrictCertificate_kFourDesign_star` lands one instance of that miss
--   in kernel: at the K4 star BOTH arms are false and the gap is positive definite.
import Gtz.Wave.TieConstraintIntersectionKFour

-- FORK-201.  THE FREE-MASS BUDGET, IN BRACKETS -- and the certificate-free hypothesis spent.
-- THE IDENTITY.  `Gtz.freeMassBudget_eq_pairSwapMass` removes the matrix inverse from the
--   budget of `Gtz.posDef_gap_of_freeMassBudget`.  At rank three, for a spanning triple,
--   the budget is `Gtz.pairSwapMass` over the squared bracket, where the swap mass reads
--   the three pair Gram determinants of the triple against the triple's own bracket, each
--   discounted by the free weight of the opposite label.  The route is three elementary
--   steps: `Gtz.det_smul_atomMatrix_four` (the four-atom bracket expansion, a polynomial
--   identity in twelve coordinates), `Gtz.det_add_atomMatrix` (the matrix determinant
--   lemma, already in the tree), and `Gtz.sum_weight_mul_sq_tripleBracket` (the two-point
--   marginal in brackets, Parseval against the cross product then Lagrange).
--   `Gtz.tripleSwapMass_nonneg` reads each numerator as the mass of the three exchange
--   neighbours in that slot, so every term of the swap mass is nonnegative.
-- WHAT IT BUYS.  `Gtz.le_pairSwapMass_of_not_hasStrictCertificate` is the free-mass half
--   of the hypothesis of `Gtz.NoStressResidual`, with no inverse and no eigenvalue left in
--   it -- the first form of that hypothesis a proof can spend.
--   `Gtz.posDef_gap_of_sum_pairBracketSq_lt` is the WEIGHT-FREE corollary: a spanning
--   triple whose three pair Gram determinants total less than its squared bracket
--   dominates strictly, whatever the weights are.  Its contrapositive
--   `Gtz.sq_tripleBracket_le_sum_pairBracketSq_of_not_hasStrictCertificate` is a necessary
--   condition on the certificate-free stratum in the atom directions alone.
-- THE TWO CALIBRATION OBJECTS ARE ONE OBJECT.  `Gtz.coordinateDiagonalDesign_eq_kFourDesign`
--   is `rfl`: `Gtz.diagonalPattern` and `Gtz.kFourRootEdge` are the same six-row table and
--   `Gtz.diagonalScale` and `Gtz.kFourRootScale` are the same square root.  So branch (i)
--   has ONE known certificate-free witness in kernel, not two.
--   `Gtz.freeMassBudget_coordinateDiagonalDesign_star` re-derives the landed `6/5` through
--   the bracket route, and `Gtz.freeMassBudget_kFourDesign_offStar` lands the missing twin
--   `7/5`.  The two values differ by exactly one orthogonal pair inside the triple.
-- MEASURED, NOT KERNEL, 2026-08-17, Julia at 96 threads, every design rebuilt from a
--   rank-three projection and a weight vector so that no reading is unbounded.
--   The weight-free test fires on 98.30 per cent of 400000 uniform primitive stress-free
--   draws, and the swap test on 100.0000 per cent of them, matching the landed reading
--   that the free-mass arm covers the uniform measure.  Of two million uniform draws NONE
--   is certificate-free (best minimum budget 0.9844).  A directed hunt maximising the
--   minimum budget reaches 1.2225, so the certificate-free region is open and is NOT a
--   neighbourhood of the root design, whose value is 1.2.  The icosahedral anchor
--   `Gtz.icosaDesign` is a SECOND certificate-free witness, not isometric to the root
--   design: its twenty budgets are exactly `(12 - 3*sqrt 5)/5` and `(12 + 3*sqrt 5)/5`,
--   the roots of `25 x^2 - 120 x + 99`, ten of each, and the smaller exceeds one by
--   `(7 - 3*sqrt 5)/5`.  Minimising the margin over the certificate-free region drives
--   the Hadamard square of the projection and the smallest pair minor to zero together,
--   so the region's margin infimum is approached only at the stressed and parallel
--   boundary -- no margin bound can close branch (i).
import Gtz.Wave.NoStressResidualSwapBrackets

-- FORK-201 (continued).  THE TRACE-DETERMINANT CELL: one polynomial in the unweighted
--   moment closes a fifth of the rank-three stratum, at EVERY size.
-- THE CERTIFICATE.  `Gtz.det_sub_one_sub_trace_sub_two` is a polynomial identity in nine
--   coordinates: the gap determinant less the gap trace less two IS the triple's squared
--   bracket less its three pair Gram determinants, which in Gram invariants is `e3 - e2`.
--   So `Gtz.posDef_gap_of_trace_add_two_lt_det` decides strict domination from the TRACE
--   and the DETERMINANT of the gap alone.  `Gtz.no_two_invariant_domination_test` refutes
--   the trace-and-second-invariant chart; this certificate lives in the OTHER two-invariant
--   chart, which that no-go does not touch.
-- THE AGGREGATE AND THE CELL.  `Gtz.sum_traceDetDefect_rankThree` sums the certificate's
--   defect over all `C(m,3)` triples and gets `det N - (m-2) * e2(N)` with `N` the
--   UNWEIGHTED second moment: the three `C(m,3)` layers cancel to nothing and the two
--   `C(m-1,2) tr N` layers cancel each other, so the size enters ONLY as the coefficient.
--   `Gtz.exists_posDef_gap_of_secondMoment_lt_det` is the cell, and
--   `Gtz.secondMoment_le_det_of_isTie` its contrapositive -- the first aggregate obstruction
--   the tie locus carries in the unweighted moment alone, with no weight, no primitivity and
--   no stress-freeness.  `(6,3)` reads the coefficient four and `(7,3)` reads five, so both
--   open cells receive it and the second costs nothing.
-- THE RESIDUAL IS NARROWED.  `Gtz.noStressResidual_six_of_offCell` proves
--   `Gtz.NoStressResidual 6` from `Gtz.NoStressResidualOffCell 6`, its restriction to
--   `det N <= 4 e2(N)`.  Everything outside that region is now closed unconditionally, so
--   the open obligation quantifies over a strictly smaller stratum than before.
-- CALIBRATION.  `Gtz.sum_traceDetDefect_coordinateDiagonalDesign` is `-216`: at the root
--   design `N = 6 * 1`, so `det N = 216` and `4 e2(N) = 432`.  The cell misses the campaign's
--   calibration object by `216`, exactly as the free-mass arm misses it by `1/5` per triple.
-- MEASURED, NOT KERNEL, 2026-08-17, Julia at 48 threads.  The aggregate identity holds to a
--   worst relative error of 5.0e-10 on 199946 uniform primitive stress-free draws, and the
--   cell fires on 18.62 per cent of them; 20.63 per cent at `(7,3)`, 22.68 at `(8,3)` and
--   26.68 at `(10,3)`, so the cell GROWS with the size.  READ WHAT IT MISSES: the root design
--   and the icosahedral anchor are both outside it, and the free-mass arm covers 100.0000 per
--   cent of uniform draws while missing both -- so no coverage figure on this stratum is
--   evidence about the obligation.
import Gtz.Wave.NoStressResidualTraceDetCell

-- THE ON-PATH REGISTRY COLLAPSES ONTO THE HINGE.  `Gtz.onPathRegistryCollapse` proves that
--   the five class statements, `Gtz.StressFreeHingeHoldsSixThree`,
--   `Gtz.ConsolidatedStrictTripleDesign` and `Gtz.ConsolidatedStrictTriple` are ONE Prop, and
--   that it is `Gtz.HingeHoldsAtSize 6 3`.  The tree carried every forward arrow and no
--   backward arrow.  The load-bearing new one is
--   `Gtz.consolidatedStrictTripleDesign_of_hinge`: the hinge supplies weak domination through
--   `Gtz.gtzWeighted_six_three_of_hinge`, and a primitive design with a weak dominator and no
--   strict one IS a tie.  So the eighteen `Gtz.allFiveOnPath_of_*` doors, the five registry
--   Props and the class list are all priced at the whole rank-three conjecture, and no
--   rewriting between them can make one cheaper than another.
-- THE FRONTIER IS ONE EMPTINESS.  `Gtz.hingeHoldsAtSize_six_three_iff_no_stressFree_tie` and
--   `Gtz.gtzWeightedAll_three_of_no_stressFree_tie` reduce rank three at EVERY size to the
--   non-existence of a single object, a stress-free `(6,3)` tie.  No chart, no selector, no
--   pattern list and no residual vocabulary appears in that hypothesis.
-- THE VACUITY LAW.  `Gtz.elim_primitive_isTie_of_hinge`: under the hinge `IsPrimitiveDesign`
--   and `IsTie` are contradictory, so every Prop of the shape
--   `forall design, IsPrimitiveDesign design -> IsTie design -> ...` is implied by the hinge.
--   Forty named Props have that shape, twenty of them in `Gtz/Reduction/Polar*.lean`, each
--   shipped with a `hingeHoldsAtSize_of_*` producer.  `Gtz.polarTiltSelection_of_hinge` closes
--   the first, and `Gtz.polarTiltSelection_iff_hingeHoldsAtSize` shows the polar lane is a
--   renaming rather than a reduction.
import Gtz.Wave.OnPathRegistryCollapse

-- FOUR DOORS THAT CANNOT OPEN, CLOSED.  `Gtz.isPrimitiveDesign_graphicKFourDesign` is the fact
--   the registry's strike-out at Skeleton/Obligations.lean:489 assumed was landed and was not;
--   with it `Gtz.not_forall_primitiveExcessDominates_sixThree_unconditional` kills the
--   primitive excess-dominance hypothesis, hence both
--   `Gtz.allFiveOnPath_of_primitiveExcessDominates` and its unflagged twin
--   `Gtz.allFiveOnPath_of_excessDominates`, which carry the same hypothesis.
-- `Gtz.not_existsLivePairTieDesign` refutes the live-pair "repair" outright, through the
--   landed `Gtz.existsLivePairTieDesign_iff_forall_exists_posDef` and any `(6,3)` tie.
-- `Gtz.not_forall_hasMassWitness_sixThree` and `Gtz.not_forall_hasBracketWitness_sixThree`
--   refute the two all-heavy witness antecedents: each witness refutes `Gtz.IsTie` on the nose,
--   so demanding one everywhere asserts that `(6,3)` holds no tie.
import Gtz.Wave.DeadDoorRefutations

-- THE ALL-HEAVY WEDGE COLLAPSE.  `Gtz.posDef_of_three_le_sum_leverage_of_wedgeBalance` decides
--   strict domination from the wedge balance and a NON-STRICT leverage total, where the landed
--   `Gtz.posDef_iff_traceTest_and_wedgeBalance` asked for a strict one.  That single relaxation
--   discharges the surplus conjunct of every wedge selector, because a card-three subset of an
--   all-heavy design totals at least three on the nose, and because a WEAK dominator does too
--   (`Gtz.three_le_sum_leverage_of_dominates`, the rank-three reading of the landed trace test).
-- THE WEAK-TO-STRICT ENGINE.  `Gtz.posDef_of_dominates_of_wedgeBalance`: a weak dominator whose
--   wedge balance holds at every in-plane probe is a STRICT dominator.  Four of the five on-path
--   obligations hand over exactly a weak dominator, so this is the shape they ask for.
-- THE STRICT-HEAVINESS COUNT.  `Gtz.rank_le_card_strictlyHeavySet`: every weighted design of rank
--   at least two has at least `rank` atoms of leverage STRICTLY above one -- no primitivity, no
--   all-heavy, no pattern.  A strict dominator lives inside that set, so at exactly three strictly
--   heavy atoms the selection disappears and `(6,3)` becomes ONE wedge balance.
-- THE LIGHT BRANCH IS PAID.  `Gtz.gtzWeighted_five_three` is unconditional, so
--   `Gtz.allHeavy_or_exists_posDef_cardThree` splits `(6,3)` with no hypothesis and
--   `Gtz.forall_one_le_leverage_of_isTie_sixThree` makes every `(6,3)` tie all-heavy outright.
-- THE CAPSTONE.  `Gtz.AllHeavyWedgeSelector` and `Gtz.TieDominatorBalanceResidual` are each
--   EQUIVALENT to `Gtz.HingeHoldsAtSize 6 3`, and each reaches
--   `Gtz.forall_gtzOriginal_rank_three_of_*`, the 1997 statement at rank three and every size.
import Gtz.Wave.AllHeavyWedgeCollapse
-- THE PARSEVAL MOMENT LADDER, AND WHY NO MOMENT OF THE STRICT CERTIFICATE CAN DECIDE
--   BRANCH (i).  `Gtz.sum_weight_mul_pairBracketSq` is the one-point marginal of the pair
--   Gram determinant, `Sum_e t_e <d,e> = 2 l_d`, and above it
--   `Gtz.sum_weight_triple_mul_sq_tripleBracket` reaches Cauchy-Binet at Parseval WITHOUT
--   Cauchy-Binet.  Integrating either arm of `Gtz.HasStrictCertificate` against that ladder
--   produces an inequality that `Gtz.weight_add_weight_mul_pairBracketSq_le` and
--   `Gtz.swapLeverageMoment_le` prove UNCONDITIONALLY from the Parseval leverage cap, so
--   both aggregates are empty (`Gtz.certificateMomentRoute_isClosed`).  The cause is that the
--   one-point marginal carries no angle, so every Parseval moment of the certificate family
--   is angle-blind and cannot separate a certificate-free tie from `Gtz.kFourDesign`.
import Gtz.Wave.CertificateFreeMomentLaws

-- Phase (flatpair-seed): the weak dominator of the two line residuals, READ.
-- THE MATROID SPLIT.  `Gtz.twoMeetingLines_cardThree_split` decides that a card-three subset of
--   `Fin 6` holds a flat pair on one of the two meeting lines, or IS one of the four
--   transversals -- ten, six and four of the twenty.  `Gtz.oneLine_cardThree_split` is the
--   four-way count on one line.  Both registry residuals hand over a card-three WEAK dominator
--   and, until this phase, spent it on nothing.
-- INDEPENDENCE IS FREE.  `Gtz.pairGramDet_pos_of_hasLinePattern_of_open`: an open label lying on
--   no line makes every pair Gram determinant strictly positive, through the new bracket cap
--   `Gtz.sq_tripleBracket_le_pairGramDet_mul_leverage` (Lagrange plus Cauchy-Schwarz).  That was
--   the only side condition of the landed weak flat-pair producer, and the pattern pays it.
-- THE PINCH.  `Gtz.pairGapExcessOf_le_of_capBlindSpot` reads `Gtz.IsCapBlindSpot` as a CEILING on
--   the pair gap minor, in the Gram vocabulary.  With the weak floor it becomes an explicit
--   interval, `Gtz.PairGapExcessPinch`.
-- THE TRICHOTOMY.  `Gtz.FlatPairTrichotomy` splits the flat pair three ways and every leg is
--   rigid.  LIVE: a positive minor makes both corners strictly heavy
--   (`Gtz.pos_heavyExcess_of_pos_pairGapExcessOf`) and `Gtz.IsLinePairLiftBlindAt` then pays one
--   polynomial inequality at EVERY label.  PINNED: a degenerate minor with a heavy corner puts
--   the third atom on the pair's first-touch plane, which already holds the line normal
--   (`Gtz.freeAtom_on_firstTouchPlane_of_boundary`).  UNIT: a light corner sits at unit leverage
--   with an orthogonal partner and joins NO strict dominator
--   (`Gtz.not_posDef_of_mem_of_leverage_eq_one`).
-- THE TRANSVERSAL ARM CLOSES.  `Gtz.twoMeetingLinesTransversalStrict_of_weakTransversal`: a weakly
--   dominating transversal with a nonzero gap determinant IS the strict transversal the residual
--   asks for, so that whole arm is one polynomial sign.
-- THE DOORS ARE EXACT.  `Gtz.twoMeetingLinesSeededTransversal_iff` and
--   `Gtz.oneLineSeededLineSparse_iff` prove the seeded residuals EQUIVALENT to the registry
--   formulas, so the sharpening adds nothing and hands a prover the whole pinch for free.
import Gtz.Wave.FlatPairWeakSeed

-- Phase (k4-wedge): the `K4` adjugate law and the forest triple, joined.
-- THE WEDGE LAW AT `K4`.  `Gtz.kFourLaplacian` is a signed atom sum over the six directions, so
--   the arbitrary-measure `Gtz.adjugate_sum_smul_atomMatrix` applies verbatim
--   (`Gtz.adjugate_kFourLaplacian`).  Neither module imported the other.
-- THE TREE POLYNOMIAL IN CLOSED FORM.  `Gtz.kFourContractionTreePolynomial_eq_halfSum_sq_bracket`:
--   `P_e(s) = (1/2) sum_c sum_d s_c s_d [g_c, g_d, g_e]^2`.  The eight-term case definition gives
--   no sign information; this form gives all of it, and
--   `Gtz.kFourContractionTreePolynomial_nonneg_of_nonneg` is immediate.
-- THE FOREST TRIPLE COLLAPSES.  `Gtz.kFour_exists_tree_posDef_iff_massTreeSum`: at every chart
--   point and every label the deflation returns a spanning tree whose strict domination is ONE
--   signed tree sum, so the three forest sums of `Gtz.posDef_directionChartGap_iff_forestTriple`
--   become one on the produced tree.
import Gtz.Wave.KFourWedgeForestBridge

-- THE WIRING SWEEP.  The corpus was disconnected, not wrong.
-- MEASURED: of 800 modules in Wave, Design and Reduction, 147 had ZERO outward
--   consumers, and forks 170 thru 201 reached `Skeleton` at no declaration at all.
--   The bridge layer is `Gtz/Wave/*Wiring*.lean`, and thirty-one forks never wrote into it.
-- `Gtz.noStressResidual_six_of_stressFreeHinge` is the converse nobody composed.  The
--   second route and the stress-free arm of the hinge are ONE Prop, so the "strictly
--   stronger" claim of Gtz/Reduction/RankThreeFromStressFreeResidual.lean is false.
-- `Gtz.AllFiveOnPath` names the five-Prop conjunction that eighteen `allFiveOnPath_of_*`
--   theorems concluded anonymously.  `Gtz.gtzWeightedAll_three_of_allFiveOnPath` carries
--   it to rank three at every size, so all eighteen orphaned doors reach the capstone.
-- `Gtz.gtzWeightedAll_three_of_consolidatedStrictTripleDesign` is the level-one law: a
--   selector door is not a reduction of the cell, it is the whole rank-three conjecture.
-- `Gtz.unopenableAtomDoors` and `Gtz.unopenableLivePairDoors` record four doors whose
--   hypothesis this tree already refutes.  `Gtz.not_heavyLivePairTieResidual` is new: the
--   tenth-heavy filter does not rescue the live-pair door, because the landed refuter
--   carries weight `23/96` at label zero.
-- `Gtz/Wave/WiringSynonymClass.lean` indexes fifteen spellings of one open statement and
--   carries the `#VACUITY`, `#DUPLICATION` and `#BOGUS` tables.
import Gtz.Wave.WiringResidualEquivalence
import Gtz.Wave.WiringDoorLedger
import Gtz.Wave.WiringAllFiveOnPath
import Gtz.Wave.WiringSynonymClass

-- THE DARK AUDIT.  `Gtz/Wave/CellAssemblyAudit.lean` was committed at 509ba56 and imported
--   by NOTHING.  The campaign's own finish-line audit had never been compiled.  It compiles.
import Gtz.Wave.CellAssemblyAudit

-- Phase (wire-closure): four landed pairs that spoke the same mathematics twice, joined.
-- THE POLARIZED GAP READING.  Every reading of the gap form in the corpus was DIAGONAL, so the
--   master identity `Gtz.gapDiscriminant_eq_wedgeBalance` was written longhand and never
--   recognised as a minor law.  `Gtz.dotProduct_subsetSum_sub_one_mulVec_polarized` supplies the
--   cross term, `Gtz.gapMinor_eq_wedgeBalanceValue` reads the identity as the two by two Gram
--   minor of the gap, and `Gtz.wedgeBalanceAt_iff_pos_gapMinor` turns `Gtz.WedgeBalanceAt` into a
--   MINOR SIGN at every rank and every subset, with no hypothesis.
-- THE WEAK PROJECTION BRIDGE.  `Gtz.dominates_iff_posSemidef_blockGapAt` is the weak half of
--   `Gtz.posDef_blockGapAt_iff_subsetSum`, one `rfl` away through
--   `Gtz.blockGapAt_eq_projectionBlockGap` and never taken.
-- THE DISCARDED MARGIN.  `Gtz.posDef_on_orthogonal_of_deflatedGapBound` reached a quantitative
--   bound and spent it on a sign.  `Gtz.quadForm_margin_of_deflatedGapBoundAt` keeps the bound:
--   on every direction orthogonal to the dropped atom the gap form clears the dropped weight
--   against the probe energy.  Division free, no positivity, no size hypothesis.
-- THE TIE WITNESS AT `K4`.  `Gtz.not_isTie_of_detWitness` refutes a tie from one deflated bound
--   and one determinant sign at every rank, and had no consumer.
--   `Gtz.kFour_exists_deflatedSubset_chartWitness` fires it at EVERY `K4` chart point: strict
--   domination of the produced subset in the chart refutes the tie of the welded design.
import Gtz.Wave.LandedWireClosure

-- FORK: THE TWO JOINT ENTRANCES, PRICED.
-- `Gtz.offsetDominatesSomewhere_iff_hingeHoldsAtSize_six_three` prices the offset door: the
--   five on-path registry axioms and three polynomial inequalities at one pivot of one design
--   are ONE statement.  `Gtz.allFiveOnPath_iff_hingeHoldsAtSize_six_three` closes the loop.
-- `Gtz.not_pairPartialGapSomewhere` REFUTES the pair door outright at `Gtz.graphicKFourDesign`,
--   which is primitive and reads label load `5/6` everywhere.  `Gtz.not_forall_thirdInequality`
--   refutes a third door whose own module claimed it had no false antecedent.
-- `Gtz.pairPartialGap_eq_weightedForm` is the two-local law: every quartic term cancels.
--   `Gtz.sum_labelLoad_eq_five` reads the six label loads as exactly five, at EVERY design.
import Gtz.Wave.WiringJointEntrance

-- THE DECOMPOSITION WAVE.  Three orthogonal cuts of the deciding cell.
-- CUT ONE, by moduli.  The five matroid classes carry 4, 3, 2, 1 and 0 direction
--   parameters.  `Gtz/Wave/WiringKFourWalls.lean` collapses the zero-parameter cell to one
--   polynomial sign.  `Gtz/Wave/WiringLineChartRoads.lean` corrects the registry, which said
--   two of these classes had no chart.
-- CUT TWO, by the corank of the gap.  `Gtz.subsetSum_ne_one_of_isTie_sixThree` closes the
--   corank-three stratum UNCONDITIONALLY.  The tree owned it only under `HasNoCommonQuadric`.
--   The new ingredient is `Gtz.exists_splitWeightCaps_add_lt_one`: the inner and outer weight
--   maxima sit at distinct labels, so their sum is below one at EVERY design.
-- CUT THREE, by the invariant branch.  `Gtz/Wave/TripleInvariantLedger.lean`.
-- THE COORDINATE SYSTEM.  `Gtz.subsetSum_sub_one_eq_sum_coveringDefect_smul_dualAtom` expands
--   every gap in the six dual conics, with coefficients that carry NO weight.
-- WHY RANK THREE IS THE DECIDING RANK.  At rank three, and at no other rank, the two
--   thresholds coincide: `2 * rank = 6 = rank * (rank + 1) / 2`.  The complement of a triple
--   is itself a triple, so it competes, and the six atom matrices span the symmetric space,
--   so Parseval determines the shares.  The sub-threshold band is empty at rank three for
--   exactly this reason.
import Gtz.Wave.ShareRigidity
import Gtz.Wave.CorankDecomposition
import Gtz.Wave.TieStratumClassification
import Gtz.Wave.TripleInvariantLedger
import Gtz.Wave.InvariantBranchCut
import Gtz.Wave.LineFreeBacklog
import Gtz.Wave.KFourBacklog
import Gtz.Wave.OneLineBacklog
import Gtz.Wave.OneLineTwoBranchReach
import Gtz.Wave.ThreeLinesBacklog
import Gtz.Wave.TwoMeetingLinesBacklog
import Gtz.Wave.CorankOneNormalForm
import Gtz.Wave.CorankOneExchange
import Gtz.Wave.CorankOnePlanePair
import Gtz.Wave.CorankOneAssembly
import Gtz.Wave.CorankOnePropagation
import Gtz.Wave.CorankOneGramMirror
import Gtz.Wave.ThreeLinesSlideElimination
import Gtz.Wave.PairingEnergyBudget
import Gtz.Wave.KFourTreeSumSign
import Gtz.Wave.WiringKFourWalls
import Gtz.Wave.WiringLineChartRoads
import Gtz.Wave.WiringChartGenericRoads
import Gtz.Wave.WiringWitnessFamily
import Gtz.Wave.WiringSixThreeNoGo
import Gtz.Wave.GaleInvolution
import Gtz.Wave.DiamondConicStress
import Gtz.Wave.DiamondNullFrame
import Gtz.Wave.AdjacentDominatorStress
import Gtz.LinAlg.DepthTwoDowndate
import Gtz.Wave.CorankTwoOneShared
import Gtz.Wave.CorankTwoClosure
import Gtz.LinAlg.PlaneSpread
import Gtz.Wave.CorankTwoPlanarRigidity
import Gtz.Wave.CorankTwoIsotropy
import Gtz.LinAlg.PlaneTwoForm
import Gtz.LinAlg.PlanarCaseInequalities
import Gtz.Wave.CorankTwoPlanarClosure
import Gtz.Wave.CorankTwoNonplanarSystem
import Gtz.Wave.CorankTwoNonplanarFixture
import Gtz.Wave.CorankTwoNonplanarDescent
import Gtz.Wave.SixSetProjection
import Gtz.Wave.SixSetDowndate
import Gtz.LinAlg.DepthThreeDowndate
import Gtz.Wave.SixSetRefusal
import Gtz.Wave.SixSetCorner
import Gtz.Wave.GhostBlockCore
import Gtz.Wave.GhostRowBound
import Gtz.Wave.SixSetGapUniversal
import Gtz.Wave.GhostWeightedDeficit
import Gtz.Wave.CorankTwoArm
import Gtz.Wave.CorankTwoDeficitArm
import Gtz.Wave.CornerPivotRigidity
import Gtz.Wave.LightSetFloor
import Gtz.Wave.RefusalDirectionSelector
import Gtz.Wave.RefusalConeGeometry
import Gtz.Wave.NonplanarResidualFoil
import Gtz.Wave.PairRefusalLedger
import Gtz.Wave.TiePivotCensus
import Gtz.Wave.DeficitResidualFoil
import Gtz.Wave.CornerRefusalCensus
import Gtz.Wave.CornerGapWindow
import Gtz.Wave.OutsideFrameLaws
import Gtz.Wave.CornerSecondMoment
import Gtz.Wave.LedgerAggregateFoil
import Gtz.Wave.FourSetTraceFloor
import Gtz.Wave.CornerParityLedger
import Gtz.Wave.CornerBracketPlucker
import Gtz.Wave.CornerSignWord
import Gtz.Wave.CornerSignMatching
import Gtz.Wave.SignCoherentFoil
import Gtz.Wave.FourSetCoweightCap
import Gtz.Wave.FiveSetPairFloor
import Gtz.Wave.CoParsevalPivotHalfFloor
import Gtz.Wave.CrossFrameRowLaw
import Gtz.Wave.ResolventProjectionLaw
import Gtz.Wave.ResolventBlockCriterion
import Gtz.Wave.ResolventBudgetLadder
import Gtz.Wave.ResolventSecondSign
import Gtz.Wave.CornerFramePair
import Gtz.Wave.ExcludedAtomLedger
import Gtz.Wave.OneAxisZeroFourSets
import Gtz.Wave.OneAxisZeroRefusalBudget
import Gtz.Wave.OneAxisZeroAnchorLaws
import Gtz.Wave.OneAxisZeroWitness
import Gtz.Wave.OneAxisZeroAnchorCaps
import Gtz.Wave.OutsideTriadDeterminant
import Gtz.Wave.AnchorInverseDomination
import Gtz.Wave.HeavyInsideCapGap
import Gtz.Wave.OneAxisZeroDowndateOdds
import Gtz.Wave.ErasedDeflationFloor
import Gtz.Wave.HeavyInsideTracePinch
import Gtz.Wave.SeesawExchangeFloor
import Gtz.Wave.WeightGapDeterminant
import Gtz.Wave.AnchorTransportPairs
import Gtz.Wave.MomentProbeRelations
import Gtz.Wave.LedgerSharpSFloor
import Gtz.Wave.FloorsForceExcess
import Gtz.Wave.CappedSharpFloor
import Gtz.Wave.HeavyInsideResidualBridge
import Gtz.Wave.MemberGramPushThrough
import Gtz.Wave.CrossLedgerRigidity
import Gtz.Wave.KTwoEraseSystem
import Gtz.Wave.KTwoCrossPrice
import Gtz.Wave.KTwoChartIdentity
import Gtz.Wave.ProjectionTaxLaw
import Gtz.Wave.InvariantTaxTeeth
import Gtz.Wave.WedgeBracketTax
import Gtz.Wave.SixSetNullColumn
import Gtz.Wave.PairMinorBridge
import Gtz.Wave.ReadingMatrixRelation
import Gtz.Wave.HeavyInsideDeterminantForm
import Gtz.Wave.CoweightedMemberLedger
import Gtz.Wave.FourSetTetrahedralFoil
import Gtz.Wave.AdjugateDowndateReadings
import Gtz.Wave.CompoundProbeRelations
import Gtz.Wave.BothLightCoreBound
import Gtz.Wave.SecondInvariantLedger
import Gtz.Wave.ShellAnchor
import Gtz.Wave.TransverseFloor
import Gtz.Wave.PencilWiring
import Gtz.Wave.ErasedAtomSpectrum
import Gtz.Wave.DualFrameBudget
import Gtz.Wave.ErasedEnergyLedger
import Gtz.Wave.ErasedWitnessGram
import Gtz.Wave.TripleGramChart
import Gtz.Wave.ChartBracketTax
import Gtz.Wave.TieGraphTrichotomy
import Gtz.Wave.TieMantelBound
import Gtz.Wave.CellHChartFloors
import Gtz.Wave.CellHDowndateLaws
import Gtz.Wave.InsertionDowndateLedger
import Gtz.Wave.CellBTiePackage
import Gtz.Wave.BothLightChartReduction
import Gtz.Wave.InvariantBudgets
import Gtz.Wave.KTwoCapSum
import Gtz.Wave.BracketContractionTax
import Gtz.Wave.DiamondNeighborhoodMirror
import Gtz.Wave.OppositeHornCount
import Gtz.Wave.OppositeHornBudget
import Gtz.Wave.PairBracketMass
import Gtz.Wave.KOneAnchor
import Gtz.Wave.OppositeHornSplit
import Gtz.Wave.PairMassRowLaw
import Gtz.Wave.OppositeHornCoherentBranch
import Gtz.Wave.KOneBracketLedger
import Gtz.Wave.DiamondNeighborhoodLock
import Gtz.Wave.CoherentHornDualFrame
import Gtz.Wave.OppositeHornTwoPoint
import Gtz.Wave.DominatorWedgeFloor
import Gtz.Wave.OppositeHornCycleNoGo
import Gtz.Wave.KOneNormalForm
import Gtz.Wave.KOneTransverse
import Gtz.Wave.KOneWedgeCeiling
import Gtz.Wave.KOneWedgeGram
import Gtz.Wave.KOneWedgeProducer
import Gtz.Wave.OppositeHornWedgeCap
import Gtz.Wave.BracketPhaseRigidity
import Gtz.Wave.BracketPluckerSyzygy
import Gtz.Wave.ParallelPairFactorization
import Gtz.Wave.KTwoXSplit
import Gtz.Wave.DiamondNeighborhoodBudget
import Gtz.Wave.DominatorLeverageCap
import Gtz.Wave.KTwoLeverageExcess
import Gtz.Wave.OppositeHornFailureDirection
import Gtz.Wave.ContractionTaxSharp
import Gtz.Wave.KTwoTargetFactored
import Gtz.Wave.KTwoQuotientCertificate
import Gtz.Wave.DiamondNeighborhoodFourSet
import Gtz.Wave.TripleSumSizeLaw
import Gtz.Wave.WeightedAggregateConstant
import Gtz.Wave.CoherentHornSumLaw
import Gtz.Wave.OppositeHornRefusalBudget
import Gtz.Wave.CoherentHornBlockCriterion
import Gtz.Wave.CornerPairAdjugate
import Gtz.Wave.CornerRepaymentMatrix
import Gtz.Wave.WeightedRepaymentTrace
import Gtz.Wave.CornerReadingDuality
import Gtz.Wave.IsometrySelection
import Gtz.Wave.CornerGramWeightLaw
import Gtz.Wave.CornerAxisCalculus
import Gtz.Wave.CornerAdjugateWeightCap
import Gtz.Wave.BracketMassRefusal
import Gtz.Wave.CornerAxisElimination
import Gtz.Wave.CornerAxisBridges
import Gtz.Wave.ComplementBracketLaw
import Gtz.Wave.CornerSizeLaw
import Gtz.Wave.PairMinorBudget
import Gtz.Wave.PairStarSizeLaw
import Gtz.Wave.PairNormalParseval
import Gtz.Wave.CornerAdmissibleGateway
import Gtz.Wave.AdmissibleRowLeverageFloor
import Gtz.Wave.BranchBStrongPair
import Gtz.Wave.TetrahedronBranchB
import Gtz.Wave.KTwoChartCapstone
import Gtz.Wave.KTwoBridgeNormalForm
import Gtz.Wave.CoherentHornRepayScope
import Gtz.Wave.OppositeHornSelect
import Gtz.Wave.KTwoBridgeRefusalY
import Gtz.Wave.KTwoBridgeSlacks
import Gtz.Wave.CornerGatewayBudget
import Gtz.Wave.KTwoBridgePositives
import Gtz.Wave.BranchBProductKill
import Gtz.Wave.KTwoBridgeDominates
import Gtz.Wave.KTwoBridgePlaneReadings
import Gtz.Wave.KTwoAxisWedgeBudget
import Gtz.Wave.CornerRefusalDichotomy
import Gtz.Wave.BranchTwoReduction
import Gtz.Wave.InadmissibleParallelJoint
import Gtz.Wave.InadmissiblePairSeparation
import Gtz.Wave.AtomWedgeMass
import Gtz.Wave.KTwoFrameKill
import Gtz.Wave.CellHStarPromotion
import Gtz.Wave.KTwoFrameChart
import Gtz.Wave.KTwoDesignKill
import Gtz.Wave.CellHDowndatePromotion
import Gtz.Wave.KTwoProbePair
import Gtz.Wave.KTwoProbeNormalise
import Gtz.Wave.KTwoParallelSlice
import Gtz.Wave.EtwoRealnessGauge
import Gtz.Wave.UnitAtomFunnel
import Gtz.Wave.CellHTwoStarProducer
import Gtz.Wave.ZeroAxisStarLedger
import Gtz.Wave.OutsideFrameMomentLadder
import Gtz.Wave.CornerEraseDowndate
import Gtz.Wave.BranchTwoDeterminantSum
import Gtz.Wave.CornerEmptinessSlack
import Gtz.Wave.GatewayCertificateObstruction
import Gtz.Wave.GatewayExcessBound
import Gtz.Wave.GatewayParsevalRow
import Gtz.Wave.ContractionTransfer
import Gtz.Wave.CornerDescentRank
import Gtz.Wave.BranchTwoTrueDeterminants
import Gtz.Wave.NullProbeAdjugateLaw
import Gtz.Wave.MirrorPairMinorTrigger
import Gtz.Wave.FunnelSecondInvariantFloor
import Gtz.Wave.FunnelSwapClosure
import Gtz.Wave.NullProbeFourSetLaw
import Gtz.Wave.CorankOneAdjugateGeneralRank
import Gtz.Wave.BandTieTower
import Gtz.Wave.WeightedMomentDomination
import Gtz.Wave.CorankOneRigidity
import Gtz.Wave.GaleSelfDualCell
import Gtz.Wave.FourSetProducer
import Gtz.Wave.OutsideReadingFloor
import Gtz.Wave.FourSetFloorPackage
import Gtz.Wave.FunnelFourSetPayment
import Gtz.Wave.KernelSlideDropLaw
import Gtz.Wave.ProbeFreeHingeTrigger
import Gtz.Wave.PairNormalWedgeLaw
import Gtz.Wave.ErasedPairCap
import Gtz.Wave.SymmetricTripleCriterion
import Gtz.Wave.ErasedSetCap
import Gtz.Wave.ProbeFreeParsevalBudget
import Gtz.Wave.KTwoSixThreeFunnel
import Gtz.Wave.FunnelPairMinorHinge
import Gtz.Wave.BlindMemberPlane
import Gtz.Wave.BlindMemberNormalForm
import Gtz.Wave.TwoPlaneCollapse
import Gtz.Wave.PairComplementBudget
import Gtz.Wave.FourAtomRigidity
import Gtz.Wave.BranchBPairCap
import Gtz.Wave.PairBudgetAggregate
import Gtz.Wave.PairMinorSumBudget
-- The funnel gap is a SINGULAR plane form.  Its adjugate is the second invariant
-- times the kernel atom, so `G * G = tau * G - e2 * (1 - w wT)`: two-by-two
-- Cayley-Hamilton on the kernel's orthogonal plane, carried on a three-by-three
-- matrix with no eigenvalue named.  The kernel shift then inverts in CLOSED
-- FORM, `(G + w wT)^-1 = (tau * 1 - G + (e2 - tau) * w wT) / e2`, which removes
-- the invertibility hypothesis from the whole kernel slide layer and makes the
-- reading cap polynomial.  Cap and payment are then ONE inequality, and the
-- reading cap's own generality carries the payment law to every corank-one weak
-- dominator of every boundary system.  Cauchy-Schwarz against the plane
-- Cayley-Hamilton law pinches the gap reading between the two nonzero
-- eigenvalues, `s^2 - tau * n * s + e2 * n^2 <= 0`, and eliminating `s` leaves a
-- polynomial law in the second invariant, the trace, the leverage and the
-- squared reading alone.  The producer's window forces `tau < e2` and a squared
-- reading above one.
import Gtz.Wave.FunnelSpectralPinch
-- The corank-one payment package, carried off the funnel.  The reader that
-- reads a weak dominator's kernel above one needs no unit atom and no size;
-- the window producer and the plane Parseval budget turn it into a cap on that
-- reader's own WEIGHT at every boundary system.  Parseval caps the reader from
-- the other side too, and the two caps fight: the weight route can fire only
-- when three times the squared trace falls below the second invariant times the
-- trace plus two, which forces a trace above ten.  The pigeonhole trace of a
-- four-set is evaluated outright, so the four-set determinant route, the
-- three-drop route and the pigeonhole route are ONE inequality -- and that
-- inequality is the SUM of three insider conditions, each of which the kernel
-- slide puts in closed polynomial form with a producer of its own.
import Gtz.Wave.CorankOneWeightCap
-- RESTORED WIRING, not this lane's work.  A fork overwrote the in-flight
-- umbrella lines of the lane that landed Gtz/Wave/ComplementPairDeterminantLaw
-- in commit 733e7c8, and re-applies them here.  The complement of a pair, read
-- off its determinant: the three closed-form determinant laws, the complement
-- share caps, and the volume laws at sizes four, five and six.
import Gtz.Wave.ComplementPairDeterminantLaw
-- The bracket is the inner product against the normal of its first two slots,
-- and that normal's own squared length IS the pair's squared area.  Parseval
-- read at the normal is therefore a budget for the VOLUMES through one pair:
-- `sum_r t_r [g_p,g_q,g_r]^2 = w_pq`, two lines, every size, no hypothesis.
-- The hinge follows in volume vocabulary with no eigenvector, no dominator and
-- no pair minor -- a pair is PARALLEL exactly when every triple through it is
-- degenerate.  Cauchy-Binet at rank three, written out at five and at six
-- atoms, evaluates the determinant of Parseval and gives the VOLUME BUDGET:
-- the ten (twenty) weighted squared volumes of a (5,3) ((6,3)) design total
-- one.  A weak dominator shifts the identity by a positive semidefinite matrix,
-- whose three elementary symmetric functions are nonnegative, so its squared
-- volume is at least one -- and against the budget that caps the weight
-- products of the dominators.  The row law also caps the squared area from
-- above, `2 t_p t_q w_pq <= t_p l_p + t_q l_q`, which closes the band whose
-- floor the complement determinant law supplies.
import Gtz.Wave.TripleVolumeRowLaw
import Gtz.Wave.ComplementVolumeRowLaw

-- Gtz/Wave/NaimarkDualDesign.lean -- the Naimark dual of a weighted design.  The
-- master identity `t_d (g_c . g_d + co_c . co_d) = delta_cd` follows from one
-- two-sided inverse and carries everything: the dual design on the same weights,
-- the leverage law `t(l + l*) = 1`, the negated off-diagonal Gram, the cap form
-- of domination, the complement determinant law at general size and the bracket
-- law that pins the Bargmann 3-cycle of a triple at six points
import Gtz.Wave.NaimarkDualDesign

-- Gtz/Wave/NaimarkDualExistence.lean -- every design carries a Naimark dual, and
-- at six points and rank three the dual is again a design, so the conjecture
-- turns into an upper Loewner bound on a triple Gram
import Gtz.Wave.NaimarkDualExistence

-- Gtz/Wave/NaimarkCycleFree.lean -- duality cancels the Bargmann cycle out of the
-- gap determinant sum, the bracket law removes it from the primal determinant at
-- six points, and the heavy atom count rises from rank minus one to rank
import Gtz.Wave.NaimarkCycleFree
-- The three elementary symmetric functions of a triple's weighted atom sum are
-- the triple's three shares, its three weighted squared areas and its weighted
-- squared volume -- Cauchy-Binet at the three compounds, written out.  Parseval
-- makes `1 - W_C` the outside atoms' weighted sum, hence positive semidefinite,
-- so the determinant expansion is a FLOOR: `A_C + V_C <= 1 + B_C` at every
-- (m,3) design, the triple sibling of the pair floor one dimension up.  At (6,3)
-- the complement of a triple is a TRIPLE, so the expansion becomes the
-- COMPLEMENTARY VOLUME LAW `V_C + V_{Ccompl} = 1 - A_C + B_C`: ten identities,
-- one for each complementary pair.  Two triples of a (6,3) design are degenerate
-- TOGETHER exactly when `A_C = 1 + B_C`, and a weak dominator's weight product
-- is capped by its own deficit.  At (5,3) the complement is a pair and singular,
-- so the law loses its second volume and determines every one of the ten volumes
-- from pair data with the two outside atoms cancelled.
import Gtz.Wave.TripleInvariantChart
-- The twenty weighted squared volumes of a (6,3) design total one, so one of
-- them is at least a twentieth, while three weights never multiply to more than
-- a twenty-seventh.  Dividing gives a triple with squared volume at least 27/20,
-- and 27/20 exceeds one exactly because C(6,3) = 20 is less than 27.  The same
-- reading gives 27/10 at (5,3) and 27/35 at (7,3), where it falls below one and
-- goes silent -- the first instrument of the campaign whose size threshold is
-- m <= 6 on the nose.  A weak dominator has all three gap invariants
-- nonnegative, so the floor says every (6,3) design carries a triple whose three
-- gap invariants have strictly positive SUM: the obstruction is their split, not
-- their total.
import Gtz.Wave.VolumeFloorSizeSix

-- Gtz/Wave/NaimarkSharpDesign.lean -- domination as a contraction of the dual
-- reading, its complementation against the weighted average of the same
-- readings, the sharp design that carries the same weights, and the (6,3) cell
-- read as a domination of the COMPLEMENTARY triple
import Gtz.Wave.NaimarkSharpDesign
-- The Sylvester chain is ORDERED: heaviness, then the pair minor, then the gap
-- determinant.  A tie refuses the conclusion, so at a strictly heavy tie a
-- triple with a POSITIVE gap determinant must break the middle link -- and the
-- chain reads through any of the three pairs, so ALL THREE pair minors of that
-- triple are nonpositive.  Granting Question 7.5(b) of the survey, one such
-- triple is a parallel pair, which is the hinge for that design.  The
-- contrapositive is the branch-B ceiling: at a strictly heavy tie with every
-- pair admissible, EVERY gap determinant is nonpositive, hence every squared
-- volume is capped by the squared-area sum less the leverage sum plus one.
-- Against the volume floor the two meet, and branch B at (6,3) must carry a
-- triple whose squared-area sum exceeds its leverage sum by 7/20 = 27/20 - 1.
import Gtz.Wave.GapDetPositiveInadmissible

-- Gtz/Wave/PlaneShadowPairBridge.lean -- the shadow of a rank-three design on a
-- plane is a rank-two design, so the tree's Nesterenko engine applies to it: an
-- atom whose SHADOW leverage passes the threshold forces a pair that beats the
-- plane, with no transversality and no genericity.  A plane-strict pair has a
-- strictly negative gap determinant, and the gap determinant of a pair is minus
-- its pair minor, so a plane-strict pair is an ADMISSIBLE pair with two strictly
-- heavy atoms.  An admissible heavy pair therefore exists at every simple design
-- with four labels, and through every atom of Nesterenko excess.  Along the
-- pair's own normal the rank-one Schur update becomes a polynomial identity: the
-- squared area times the third Sylvester minor is the pair minor against the
-- squared volume less the squared area, minus a pair-normal defect that is a
-- binary quadratic in the third atom's two pair readings.  At a tie the gate
-- reads as a LINEAR inequality in the squared volume, whose direction the pair
-- minor decides against ONE.  The module also completes the SYLVESTER MOMENT
-- LADDER: the weighted average of the THIRD minor through a fixed pair is `2`
-- less the pair's two leverages, at every size, so a tie caps that pair's squared
-- area by an explicit bound in its own two leverages and two weights.  The cap is
-- attained at the (4,3) tetrahedron at all six pairs and at four of the ten pairs
-- of the (5,3) diamond, and its equality locus kills every third minor through the
-- pair.  The SECOND moment then removes the geometry: every rank-three design
-- carries a heavy admissible pair with no simplicity hypothesis, so the window
-- holds at EVERY rank-three tie.
import Gtz.Wave.PlaneShadowPairBridge

-- Gtz/Wave/PivotFourDominatingTriples.lean -- Question 7.1, answered, through the
-- THREE-CLASS LAW for rank-two ties.  Summing the rank-two master identity over a
-- parallel class against the weights gives sum_Y Q_XY = -T_X, where Q_XY is the
-- doubly weighted pair gap total between two classes; inside a class the bracket
-- vanishes, so Q_XX = -T_X(2 M_X - T_X), and the difference is minus the class
-- weight times the CLASS DEFECT 1 + T_X - 2 M_X.  The sign law makes every cross
-- term nonpositive, so every class defect is nonnegative; Parseval makes them add
-- to p - 3; the four-direction hinge caps p at three.  So a rank-two tie has
-- EXACTLY three parallel classes, every class defect vanishes, and a pair
-- dominates exactly when its two atoms lie in different classes.  At five atoms
-- the class sizes are (3,1,1) or (2,2,1), so at most three of the ten pairs are
-- internal and at least SEVEN dominate.  The two-sided Loewner dual carries a
-- (5,3) tie to a (5,2) tie and the count back through complementation, so every
-- (5,3) tie carries at least seven weakly dominating triples -- against the
-- swap-degree cap of three (Gtz.swapDegree_le_one_card_le_three) that leaves no
-- room at all.  The module also lands Gtz.dominatingFamily, the finset of
-- dominating subsets of a design at a fixed size, which the tree lacked.
import Gtz.Wave.PivotFourDominatingTriples

-- Gtz/Wave/UnitAtomFunnelClosure.lean -- THE FUNNEL BRANCH OF (6,3), CLOSED.  A
-- (6,3) tie with an atom of leverage one has a parallel pair.  Deflating the unit
-- atom leaves a (5,3) design; light-atom deflation preserves ties
-- (Gtz.isTie_deflatedDesign), so that design is a tie, and the three-class law
-- gives it SEVEN dominating triples.  Each lifts -- deflated domination is the
-- deflated gap bound at the lifted triple, and the landed
-- Gtz.dominates_and_fixes_of_deflatedGapBound reads that bound as domination AND
-- fixing of the unit atom, which is null sharing.  A parallel-free funnel refuses
-- two null-sharing swaps at one dominator, at the same exchanged member
-- (Gtz.unitAtom_second_swap_absurd) and at different members
-- (Gtz.unitAtom_two_mirror_swaps_absurd) alike, so the seven triples would have
-- swap-degree at most one -- and Gtz.swapDegree_le_one_card_le_three caps such a
-- family at three.  The swap language is now usable: the normal form of two
-- triples meeting in a pair, the presentation of a triple through a named label,
-- and the injectivity and triple-surjectivity of the ten-triple index.  With the
-- landed all-heavy split this leaves EXACTLY ONE branch of the hinge at (6,3),
-- and hence of weighted GTZ at rank three: the all-heavy one
-- (Gtz.gtzWeightedAll_three_of_allHeavy_hinge).
import Gtz.Wave.UnitAtomFunnelClosure
import Gtz.Wave.CorankStratumCollapse


-- Gtz/Wave/RankTwoTieClassification.lean -- THE COMPLETE CLASSIFICATION OF RANK-TWO TIES,
-- with the class count PROVED rather than assumed.  Every exact rank-two tie splits into
-- exactly three nonempty classes (Gtz.card_image_tieClass_eq_three); two atoms share a
-- class exactly when they are parallel (Gtz.mem_tieClass_iff_planeWedge_eq_zero); on a
-- class the leverage is CONSTANT and the class weight fixes it,
-- Gtz.two_leverage_sub_one_mul_classWeight reading (2 l_c - 1) T_A = 1; every cross-class
-- pair weakly dominates (Gtz.dominates_of_planeWedge_ne_zero) and every within-class pair
-- has gap determinant -1/T_A (Gtz.det_pairGap_mul_classWeight_of_mem_tieClass).
-- Gtz.rankTwoTieClassification bundles the five fields.
--   THE ENGINE IS ONE MATRIX, F_cd = t_c t_d (l_c + l_d - 1 - J_cd^2), whose off-diagonal
--     is minus the weighted gap determinant of the pair, because at rank two
--     det(S_{c,d} - 1) = J^2 - (l_c + l_d - 1) exactly (Gtz.det_pairGap_eq).  Its row law
--     Gtz.sum_tieCoupling is two Parseval readings and holds at EVERY rank-two design.
--   AND THE SPECTRAL STEP IS A TRACE SANDWICH, not an eigenvalue count.
--     Gtz.eq_of_trace_sandwich: a symmetric matrix with a nonnegative quadratic form, the
--     trace of a symmetric idempotent, and domination of the identity on that idempotent's
--     range, IS that idempotent.  Fed the Laplacian identity and the Veronese
--     factorisation N = R R^T - s s^T with R of three columns, it pins the normalised
--     coupling to the orthogonal projection onto the column space of R
--     (Gtz.normalizedCoupling_eq_couplingProjection).  One Perron step then makes each
--     block rank one, Gtz.tieCoupling_mul_classWeight reading F_cd T_A = t_c t_d, whose
--     diagonal is the leverage law and whose off-diagonal is parallelism.
--   THE HINGE FALLS OUT.  Gtz.hingeHoldsAtSize_rank_two proves HingeHoldsAtSize m 2 for
--     every m >= 4 WITHOUT the Bloch-chart four-direction hinge, so it is a second and
--     independent proof of the rank-two hinge, not a consumer of
--     Gtz.not_isTie_of_fourNonParallel.  The sibling three-class law in
--     Gtz.Wave.PivotFourDominatingTriples consumes that hinge and carries only the
--     AGGREGATE class law 2 M_X = 1 + T_X; the per-atom law here is strictly finer and
--     neither file supersedes the other.
--   A FREE COROLLARY, Gtz.weight_mul_two_leverage_sub_one_le_one: the per-atom leverage
--     cap t_d (2 l_d - 1) <= 1, from the row law and entrywise nonnegativity ONLY, so it
--     holds with no tie hypothesis at every rank-two design with no strictly dominating
--     pair.
--   THE PAIR COUNT, Gtz.four_mul_size_le_sum_card_dominatingPartners: at least 2 m - 3
--     unordered pairs weakly dominate, which is SEVEN at five atoms
--     (Gtz.fourteen_le_sum_card_dominatingPartners_five).
--   THE THREE CLASS WEIGHTS SUM TO ONE and each is the reciprocal of 2 l_A - 1
--     (Gtz.sum_classWeight_eq_one, Gtz.classWeight_eq_inv), so the three class leverages
--     of a rank-two tie satisfy ONE equation, sum_A 1/(2 l_A - 1) = 1, whose symmetric
--     solution is l = 2.  One class therefore weighs at most a third, and
--     Gtz.exists_two_le_leverage_of_isTie forces an atom of leverage at least two.
--   THE RANK-THREE PAYLOAD.  Every plane shadow of a rank-three design is a rank-two
--     design (Gtz.inPlaneRestriction), so the classification reads on the whole sphere of
--     normals: Gtz.planeShadow_three_classes gives three classes cut by the FRAME BRACKET,
--     which the tree reads as the triple bracket against the normal, and
--     Gtz.planeShadow_exists_frameBracket_eq_zero produces two atoms with parallel shadows
--     at four or more atoms.
--   AND THE (6,3) PACKAGING, Gtz.sixThree_planeShadow_trichotomy: at six atoms and ANY
--     plane, the shadow is light somewhere, OR the plane carries a strictly dominating
--     shadow pair -- a plane-strict pair -- OR the six atoms are rigid: exactly three
--     frame-bracket classes, a pair with a vanishing frame bracket, and an atom of shadow
--     leverage at least two.  The third alternative needs an atom of leverage two, so
--     Gtz.sixThree_planeShadow_light_or_strictPair_of_leverage_lt_two removes it from
--     every design whose leverages stay below two: there, EVERY plane is light somewhere
--     or carries a plane-strict pair.
--   NOTHING LIFTS TO RANK THREE, and the obstruction is measured.  At rank k the matrix
--     with row sums t is P o P - (1/(k-1)) d d^T, and at the (5,3) diamond its diagonal
--     already exceeds its row sum, so the Laplacian step dies.  Three ingredients are
--     rank-two only: pairs ARE the selections, rank(P o P) <= dim Sym^2 R^k = 3 only at
--     k = 2, and tr S = 2k - 1 = 3 only at k = 2.
import Gtz.Wave.RankTwoTieClassification
import Gtz.Wave.SharpFiveSetCriterion
import Gtz.Wave.SharpShareCoAtom
import Gtz.Wave.ChartQuadraticCore

-- THE SHARP DESIGN, NAMED, AND ITS FREE INVOLUTION.
--   Gtz.naimarkSharpDesign turns the existential of Gtz.exists_naimark_sharp_design into a
--     definition, so the sharp design can be ITERATED.
--   Gtz.naimarkSharpAtom_secondSharpFrame: sharpening twice returns the original atoms on
--     the nose, because the two per-atom scalars are reciprocal and the two whiteners are
--     inverse congruences.
--   Gtz.not_naimarkSharpAtom_eq_mulVec: at m = 2k the sharp design is never a congruence
--     of the design, so the involution is FREE and every orbit has exactly two members.
--     Pairing the dependency law against the whitener leaves a positive combination of the
--     atom matrices at zero, and Parseval then reads one as zero.
--   Gtz.fourCoplanar_iff_crossNormSq_naimarkSharpAtom: four coplanar atoms of a (6,3)
--     design are a parallel pair of the sharp design at the complementary pair.
--   THE FLIP PRESERVES Gtz.IsTie AND IT DOES NOT PRESERVE Gtz.HasParallelPair.  Refer to
--     Gtz.hinge_not_preserved_by_duality.
import Gtz.Wave.SharpDesignInvolution

-- THE TWENTY VOLUMES AS A MEASURE: MARGINALS, THE PAIR TOTAL, AND THE TIE IN VOLUME
-- CURRENCY.
--   Gtz.shareOf, Gtz.pairVolume, Gtz.selectionVolume name the point, pair and triple
--     masses of the determinantal measure the chart of a design carries.
--   Gtz.sum_selectionVolume_eq_pairVolume is the landed row law in that vocabulary, and
--     Gtz.sum_sum_selectionVolume_eq_two_mul_shareOf is the ONE-POINT MARGINAL, which the
--     campaign never had: the ten triples through a label total that label's share.
--   Gtz.sum_sum_pairVolume prices the whole pair layer at 2k, so Gtz.sum_fifteen_pairVolume_sixThree
--     and Gtz.sum_fifteen_pairCapSlack_sixThree both read three, and
--     Gtz.exists_pairVolume_le_one_fifth_sixThree with
--     Gtz.exists_pairCapSlack_le_one_fifth_sixThree give every (6,3) design a pair of mass
--     at most one fifth on BOTH halves of the hinge dictionary.  SHARP at the icosahedron.
--   Gtz.weightProd_mul_tripleGapDet_eq_marginal puts the Sylvester determinant of a triple
--     into that currency, and Gtz.marginal_tie_equality_of_isTie_sixThree closes it at a tie.
--   Gtz.hadamard_sq_tripleBracket is the rank-three Hadamard bound with NO hypothesis,
--     which the landed Gtz.sq_tripleBracket_le_leverage_prod reaches only from five.  It
--     gives negative association, Gtz.selectionVolume_le_shareOf_prod.
--   Gtz.pairCapSlack_nonneg_of_ne proves the pairing cap at EVERY size with no dual design.
--   Gtz.sixThree_volume_generating is the generating polynomial of the measure and
--     Gtz.sixThree_volume_generating_pos is its positivity on the positive orthant.
import Gtz.Wave.TwentyVolumeMarginals
import Gtz.Wave.ChartGapSharpDuality
import Gtz.Wave.CornerAxisPairAdjugateLaw
import Gtz.Wave.ChartPairDualityExchange
import Gtz.Wave.ChartComplementBlockLaw
import Gtz.Wave.ChartSharpDesignGap
import Gtz.Wave.ChartFrobeniusLaw
import Gtz.Wave.DependencyDominationCriterion
import Gtz.Wave.ChartGaleSpectralLaw
import Gtz.Complex.ComplexHingeRefutation
import Gtz.Wave.CircuitSwapLaw
import Gtz.Wave.RankFourDependencyChart
import Gtz.Wave.CouplingRankBudget
import Gtz.Complex.ComplexTransportLedger
import Gtz.Wave.DependencyAtomCap
import Gtz.Wave.TwoPlaneCoplanarStructure
import Gtz.Wave.CoplanarCircleGap
import Gtz.Wave.CoDependencyPairCap
import Gtz.Wave.CircuitGramTrace
import Gtz.Wave.PlaneWeightFloor
import Gtz.Wave.CoShareBudget
import Gtz.Wave.PencilTraceLaw
import Gtz.Wave.PrimitiveTiePackage
import Gtz.Wave.PairResidualFiring
import Gtz.Wave.PrimitiveTieSharpTransport
import Gtz.Wave.TotalGapSpectralFloor
import Gtz.Wave.KOneComplexFeasibility
import Gtz.Wave.KOneRealIngredient
import Gtz.Wave.KOneStraddle
import Gtz.Wave.OffPairMomentProducer
import Gtz.Wave.PairProbeAggregate
import Gtz.Wave.PairProducerBlindSpot
import Gtz.Wave.ComplementaryStraddle
import Gtz.Wave.CoReadingDowndate
import Gtz.Wave.PeakSelectionLaw
import Gtz.Wave.AbundantCoveringLaw
import Gtz.Wave.K4StarCensus
import Gtz.Wave.DoubledCriterionRefutation
import Gtz.Wave.ComplementarySandwich
import Gtz.Wave.SelfDualCocircuitExchange
import Gtz.Wave.CornerCoweightCeiling
import Gtz.Wave.CardinalityLadder
import Gtz.Wave.KFourChartDesignBridge
import Gtz.Complex.SpikeTieLadder
import Gtz.Wave.TightBalanceWindow
import Gtz.Wave.PrimitiveDualityHalving
import Gtz.Complex.ComplexFiveSetRefusal
import Gtz.Wave.KOneRealPredicate
import Gtz.Wave.TracelessStraddleCorollaries
import Gtz.Wave.CornerComplementReading
import Gtz.Wave.CoTripleAggregate
import Gtz.Wave.StratumCensusFixtures
import Gtz.Wave.TracelessQuadricThroughFour
import Gtz.Wave.ComplementGapChain
import Gtz.Wave.CoReadingGaugeAndTrace
import Gtz.Wave.QuadricPrescription
import Gtz.Wave.CoPairingRowMoment
import Gtz.Wave.CompactShellHeavy
import Gtz.Wave.FixtureDebts
import Gtz.Wave.DiamondStratumCensus
import Gtz.Wave.LowestReadingTriple
import Gtz.Wave.CoReadingSelfCollapse
import Gtz.Complex.TrineSpikeRung
import Gtz.Wave.CornerIsolatorBuild
import Gtz.Wave.StrictTraceWindow
import Gtz.Wave.TripleComplementReindex
import Gtz.Wave.TieCorpusCensus
import Gtz.Wave.CornerPlanarComplement
import Gtz.Wave.CornerAxisDichotomy
import Gtz.Wave.CornerPlaneInlet
import Gtz.Wave.CornerPlanarFinish
import Gtz.Wave.CornerDeterminantKill
import Gtz.Wave.CornerLambdaTwo
import Gtz.Wave.VocabularyBridges
import Gtz.Wave.AllHeavyResidualRefuted
import Gtz.Design.CappedCompact
import Gtz.Wave.CornerResidualRestated
import Gtz.Wave.CornerScaleRegions
import Gtz.Wave.CornerFormBridge
import Gtz.Wave.CornerBadTriangle
import Gtz.Wave.KOneConcentration
import Gtz.Wave.CornerHornDichotomy
import Gtz.LinAlg.AdjugatePosSemidef
import Gtz.Design.KOneCappedMinimiser
import Gtz.Design.ThetaPrimitive
import Gtz.Design.ThetaFourPrimitive
import Gtz.Quantitative.TightDirectionFloor
import Gtz.Wave.BadTriangleAdjugateLaw
import Gtz.Wave.CornerResidualRefuter
import Gtz.Wave.CornerFeederSlotGap
import Gtz.Wave.CornerStratumBridge
import Gtz.Wave.CornerFormConsumers
import Gtz.Wave.CornerAdjugateChainEntry
import Gtz.Quantitative.CommutationExclusion
import Gtz.Wave.CornerBadTriangleMerge
import Gtz.Wave.GenericRowSystem
import Gtz.Wave.PositiveSupportCeilingFifteen
import Gtz.Wave.SharedPrivateIdenticalAttack
import Gtz.Design.ChordlessThetaPrimitive
import Gtz.Complex.ComplexWitnessDominators
import Gtz.Complex.TrineStationaryData
import Gtz.Complex.TrineAssemblyProjectors
import Gtz.Wave.SelectorAttack
import Gtz.Wave.SpikeQuantified
import Gtz.Wave.GenericStratumAttack
import Gtz.Wave.QuadricCurrency
import Gtz.Wave.CornerOnlyExcluded
import Gtz.Wave.NoPairCircuit
import Gtz.Wave.SplitResidueWithSingularity
import Gtz.Wave.InsideShareFloor
import Gtz.Wave.DegeneracyForcesSpike
import Gtz.Wave.ShareFloorSharp
import Gtz.Wave.AnchoredStratumAttack
import Gtz.Wave.CornerVacuity
import Gtz.Wave.CornerSparseTriple
import Gtz.Design.BipartiteHubPrimitive
import Gtz.Complex.ComplexCornerTie

-- The image of the share map: the two universal constraints bundled, the
-- constructor that realises a prescribed share vector at uniform leverage, and
-- the two REAL designs that carry the share vectors of the two complex refuting
-- witnesses.  The share vector is field-blind.
import Gtz.Design.ShareImage

-- The anchored package read as a semialgebraic system.  The target is EQUIVALENT
-- to a closed sentence: every closed anchored package carries a weight equal to
-- zero.  That closed system is INHABITED, at the landed weight-boundary witness,
-- whose live pair is exactly its pair of zero weights.  So no Putinar and no
-- Schmuedgen certificate exists at any degree, and the weight support of a
-- Stengle monoid must meet the live pair.
import Gtz.Wave.AnchoredPositivstellensatz

-- The census of zero weights in a closed anchored package.  The anchor forces
-- the factor-one pair Gram law on the live pair, and a corank-one tie forces
-- the factor-four law on every weighted pair, so no pair of tie atoms anchors
-- a unit axis.  Consequences: at most two weights of a closed anchored package
-- are zero, and a zero pair always meets the live pair.  Also the funding
-- identity: the four `(4,3)` tie-law residuals of a `(6,3)` design sum to the
-- weighted mass of the two marked labels.
import Gtz.Wave.EscapeFamilyCensus

-- The null row closed: the outside-null-mass floor meets its exact value, the
-- residue reduces to four scalars, and the reduced row is DOMINATED by the two
-- share caps, so no live-weight threshold comes out of it.  Also the bridge
-- `bracketNormal = crossProduct` between the two cross-product towers, and two
-- synonym repairs.
import Gtz.Wave.NullRowClosed

-- THE LIVE-PAIR FLOOR.  The audit of the anchored floors against the live-weight
-- finding: the transverse floors sharpen off the blind label at slope 5/6, the
-- null-mass family is share-cap spent, and the capped-minimiser class gains the
-- live-pair floor clause.  The uncrossed live cap bounds each live weight against
-- its own leverage excess, strictly beyond the share caps, and the live floor
-- caps the live leverages with no Parseval floor.  The closed packages split into
-- exactly two strata by the blind minor dichotomy, and the conjectured margin law
-- reduces the anchored emptiness to the corner type.
import Gtz.Design.KOneLivePairFloor

-- The pair-minor target: the official statement of the selector as one
-- positivity of the fifteen pair minors, with its two halves, the anchored
-- reduction chain, and the count criterion.
import Gtz.Wave.PairMinorTarget

-- The first-order law at the corner boundary witness: the exact master
-- identity with live-weight coefficients 2514/125 and 2136/125, the four
-- positive semidefinite curvature forms, the neighborhood theorem that turns
-- live mass above 11500 d^2 into a strict dominator, and the quadratic pinch
-- on every closed anchored package near the witness.
import Gtz.Wave.CornerBoundaryPerturbation

-- The parametric multiplier law of the escape family: at every (4,3) tie base,
-- the null vectors, the alpha weights, the multiplier form, and the curvature
-- forms of the corner engine in closed form, with the curvature PSD certificate
-- as a chart law, the parametric master identity, the corner bridge at scale
-- ten, the parametric reading floor, and the named collar target.
import Gtz.Wave.CollarMultiplierLaw

-- The pair defect law: from Parseval alone, each label pair obeys
-- t_c t_d (g_c . g_d)^2 <= (1 - s_c)(1 - s_d), and the equality case puts the
-- other atoms on one plane.  At a primitive (6,3) tie the coplanar cap makes
-- the law strict, an anchored pair gains the odds law
-- (s_y - t_y)(s_z - t_z) < (1 - s_y)(1 - s_z), a corner dominator has two
-- light inside labels with 2s < 1 + t, and the five-set clause buys the share
-- floor tau < 1 - s_p with constant one, which supersedes the 5tau/6 floor at
-- ties.  Also the stated target ShareWeightLawSixThree: s + t < 1 per label.
import Gtz.Wave.PairDefectLaw

-- The support-law chain: the support law (an independent triple of a primitive
-- tie dominates) plus its pincer.  Two weak nonnegativity families -- the pair
-- minors and the gap determinants of independent triples -- force the STRICT
-- pair target, the selector, and at least sixteen dominating triples.  A pair
-- lies in at most one dependent triple, and at most four dependent triples
-- exist.
import Gtz.Wave.SupportLawChain

-- The closed form of the mixed characteristic polynomial at rank three:
-- q(x) = x^3 - A x^2 + B x - C with A the weighted leverage second moment, B
-- the pair masses against the squared areas, and C the shadow-weighted subset
-- determinants.  The DPP one-point marginal is DISCHARGED at rank three, the
-- two-point marginal is proved beside it, the tetrahedron moments are read
-- off, and the doubled-basis fixture shows q(1) has no universal sign off
-- ties.
import Gtz.Wave.MixedPolyClosedForm

-- The co-minor family at its boundary: the corank-one floor (at a (k+1,k) tie
-- every k-subset has a nonnegative gap determinant, so the (4,3) instance of
-- the family is free), the chart-free reading (one co-minor sign through the
-- landed complement bridge), and the two fences.  The closed-cone relaxation
-- of CoMinorNonnegSixThree is FALSE at the weight-boundary corner fence,
-- whose independent triple {1,2,4} has gap determinant exactly -3, so the
-- family consumes strict weight positivity.  The complex transport is FALSE
-- at the corner tie, whose independent outside triple has gap determinant
-- -49/16, so the family is real-only on its own.
import Gtz.Wave.CoMinorFences
-- The (5,3) minor families: the support-law chain one size down, where the
-- primitive ties EXIST.  The trace law, the upgrade, the determinant cap and
-- Theorem D all transport to (5,3); the landed complement bridge reads the
-- co-minor family as a whitened pair sign; the pair defect law's equality
-- case becomes an exact dichotomy (equality iff the complementary triple is
-- dependent), tie-free.  Both landed primitive (5,3) ties satisfy BOTH
-- families exactly: all ten pair minors strictly positive, every independent
-- triple exactly tight, both dependent triples at gap determinant exactly
-- -10 at each fixture.  The support law's conclusion is INHABITED at (5,3).
import Gtz.Ties.FiveThreeMinorFamilies
-- The anchored (5,3) question transported to rank two: the determinant
-- bridge reads every pair gap minor of a corank-two or corank-three design
-- as the gap determinant of the complementary subset of its SHARP (5,2) or
-- (6,3) design, against three positive factors.  An anchored pair sits on
-- the discriminant, so an anchored (5,3) tie forces a singular triple gap
-- on its sharp (5,2) tie.  Under the named rank-two regularity target
-- (every triple gap of a (5,2) tie nonsingular) no (5,3) tie carries a
-- pair anchor, and the one-zero stratum of the closed anchored packages
-- closes: every closed package has full support or a live weight at zero.
import Gtz.Ties.FiveThreeAnchoredKill

-- The share-weight law at a minimum-weight label, from the five-set share law.
import Gtz.Wave.ShareWeightMinLabel

-- The rank-two triple gap identity, and the split of the (5,2) regularity
-- target into heaviness and cross-pair flatness.
import Gtz.Ties.RankTwoTripleGapSplit

-- The descent of the two (5,3) minor families to rank two: both families close
-- under the two rank-two residuals (the pair family strictly, the co-minor
-- family with equality), the exchanged sharp bridge, and the (6,3) translation
-- (the pair family is the four-set family of the same primitive-tie class).
import Gtz.Ties.FiveThreeRankTwoDescent


-- The honesty gate: under the selector the generic entry IS the hinge.
import Gtz.Wave.GenericKillHonestyGate

-- The third-order selector lane at the corner fence: the reverse-definiteness
-- lemma (a refused perturbed gap has a quadratic reading ceiling), the four
-- tie-side per-triple reading caps at 170100/11 d^2, the sharpened quadratic
-- pinch (live mass under 10912 d^2 at ties and at closed packages, against
-- the landed 11500), the exact drift expansion of the member-null reading
-- (the selector functional, no remainder), the pointwise support-exact price
-- law with its live-mass kill, and the composition theorems that assemble
-- the boundary exclusion from three named open pieces: the collar, the
-- sliver Props, and the (5,2) regularity target.
import Gtz.Wave.ThirdOrderSelector
-- The transversality system of the escape family is a BASE OBJECT: the
-- reading rows, the Parseval transversality rows, and the inverse-free
-- tangent space, with the weighted null sum, the gauge-rotation kills, the
-- tangent annihilation, and the linearized master identity (the exact rank
-- bound of the constraint block at every member).  The family-wide
-- transverse rigidity is named, and the curve half of the sliver follows
-- from collar plus sliver by continuity alone.
import Gtz.Wave.EscapeTransverseSystem
-- The totally singular variety: the equality locus of the co-minor family as a
-- named object, its tie mechanism, the split lift with two fixture instances,
-- the shadow-weighted syzygy q(1) = 0, the complex fence, and the splits-only
-- conjecture that upgrades the two weak minor families to the hinge.
import Gtz.Wave.TotallySingularVariety
-- The rank-two tie structure: the per-atom leverage law 2lT = 1 + T, strict
-- heaviness at every rank-two tie, the closure of the two (5,2) residuals,
-- the (5,2) regularity theorem, the unconditional (5,3) anchored kill, the
-- (5,3) support law as a theorem, and the one-zero stratum closure of the
-- closed anchored packages.
import Gtz.Ties.RankTwoTieStructure
-- The dependency concentration criterion: the share-weight law at one label
-- is EXACTLY the existence of one concentrated atom dependency, at every size
-- and rank.  The canonical row [c=d]/t_d - <g_c,g_d> with its self-energy law
-- (energy = own reading = the naive co-atom leverage), the equivalence, the
-- (6,3) restatement of the open target, the four-support and bracket
-- criteria, and the resolvent-row instance that gates sharp heaviness.
import Gtz.Wave.DependencyConcentration
-- The pointwise-package fence: an exact rational primitive all-heavy (6,3)
-- design satisfying the strict pair defect law at all fifteen pairs and the
-- five-set clause at all six labels, while violating the share-weight law by
-- 4/165 at three labels.  The share-weight law must consume the tie's
-- no-strict-dominator half, not only its landed label-wise corollaries.
import Gtz.Wave.ShareWeightPackageFence
-- The anchored endgame assembly: the compact anchored class with uniform
-- floors, the collar-free boundary exclusion at an escape member, the escape
-- limit of a live-mass collapse, and the assembly of the anchored emptiness
-- from two named open pieces — the sliver and the minimiser residue — with
-- the curve-selection and arc-exclusion route recorded in parallel.
import Gtz.Wave.AnchoredEndgameAssembly
-- The four-set floor as a resolvent cap: the pair family as fifteen whitened
-- 2x2 minors, the erased-five-set reading cap with its Sherman-Morrison
-- opening and completion symmetry, the domination upgrade of the determinant
-- floor, the support-law loop (the (6,3) support law IS the two weak minor
-- families), the free Cauchy-Schwarz floor with its exact refutation at
-- every design, and the signature split 1 - Pi = Gale - sink with the
-- pairwise Loewner reading.
import Gtz.Wave.FourSetResolventCap
-- The share-weight coupler: the violation ledger (law failure at a label IS
-- the transverse deficit), the two pivot splits reading a triple's Sylvester
-- data as plane-pair data minus a transverse tax, the exact lift criterion
-- producing a strict dominator from a heavy pivot and a taxed plane margin,
-- and the transverse-tax floor: at every design refusing all strict triples,
-- gtz_rank_two on the plane shadow forces a pair with reading floor
-- t l (l - 1) <= (1 - t)(beta_a^2 + beta_b^2) at every heavy label.  At a
-- tie a share-weight violation at a light-weight label adds the light
-- partner law.  The fence instance: the coupler re-derives the strict
-- dominator through the zero-tax pair, and the largest-readings pair fails.
import Gtz.Wave.ShareWeightCoupler
-- The weighted twenty-determinant identity and the forced capture: the
-- exact zero of a dominator at a tie, the two Parseval readings of a
-- squared pairing, the regrouping of the pair total and the triple total
-- through the weighted label, the ordered pair-budget aggregate, the
-- identity sum_T tau_T det(S_T - 1) = -2(L - 4) at every (6,3) design with
-- its exact -28 evaluation at the uniform tie, and the forced capture: at a
-- primitive (6,3) tie the two weak minor families force a dependent triple
-- (a vanishing bracket), with no generic entry.
import Gtz.Wave.WeightedDetCapture
-- The tie sign law and its companions: at a no-strict design every
-- completion of a strictly admissible heavy pair has nonpositive gap
-- determinant (the landed inadmissibility producer, contraposed and read in
-- determinant form), the Gram gap quadratic form in pair vocabulary, the
-- cleared Jacobi split of that form, the equality companion (a zero
-- determinant on such a triple IS weak domination, at any design), the
-- exact criterion at a tie (det = 0 iff the triple dominates), the
-- unconditional minor ceiling at a primitive (6,3) tie, and the four-set
-- determinant split det(S_F - 1) = four triple determinants + six pair
-- minors + leverage excess, with its ceiling at a tie.
import Gtz.Wave.TieSignLaw
-- The captured-plane frame: the plane normal of the dependent triple with
-- its three zero readings, the nine mixed brackets that are not zero, the
-- nine exactly singular mixed gaps, the criticality identity (the pair
-- adjugate form of each in-pair at each out-atom equals the leverage excess
-- times the pair minor, factor one), the shadow kill (every shadow is not
-- zero), the oblique resolution with the cleared Cramer chart, the two
-- conic chart forms with every shadow null on both, the two conic forms
-- not zero, the shadow cross identity, and the trichotomy: all shadows
-- pairwise parallel, or the second conic form is a multiple of the first
-- at a ratio that is not zero.
import Gtz.Wave.CapturedPlaneFrame
-- The captured-plane line kill: on the collinear branch the outside triple
-- is dependent, no inside atom is parallel to an outside shadow, every
-- outside pair with an inside atom dominates, and the branch is empty --
-- the collinear horn of the captured-plane trichotomy concludes False
-- through the master pair relation and the sign trap.
import Gtz.Wave.CapturedPlaneLineKill
-- The captured-plane proportional kill: the twin conic chart matrices on
-- raw vectors with their four entry values, the plane decomposition of a
-- dependent third atom, the scalar frame system of the proportional branch
-- with its Cramer resolution, the consistency quadratic with every real
-- root negative, and the proportional horn of the captured-plane
-- trichotomy concludes False through two disjoint sign windows.
import Gtz.Wave.CapturedPlaneProportionalKill
-- The captured-plane assembly: the conic bridge between the frame and the
-- proportional module, the kill of a dependent triple at a primitive tie
-- with the support law and strict pair minors, and the campaign theorem:
-- the two weak minor families give the hinge, and with the landed
-- reduction the cell. No stratum Prop, no selector, no generic entry.
import Gtz.Wave.CapturedPlaneAssembly
-- The bracket layer: the pair-normal Parseval budget in bracket letters,
-- the strict three-completion floor at a primitive tie, the pairwise and
-- singleton bracket laws of the four-set hypothesis, the cross-norm cap
-- form of the triple gap determinant with its tie criterion, the
-- six-vector two-slot exchange, and the reading covariance package.
import Gtz.Wave.BracketLayer
-- The coexistence reduction. At a heavy strict-minor design, a tie is one
-- determinant statement. A failing triple at a tie forces a coexistent
-- zero-determinant dominator with a nonzero bracket. The overlap
-- trichotomy names three emptiness Props, and the three Props give the
-- co-minor family at one design. The shared-pair frame carries the
-- criticality equations, the null-probe reading laws, the kernel line,
-- the adjugate exchange with its deficit floor, the complement-reading
-- law, and the four-set dichotomy of the kill attempt.
import Gtz.Wave.CoexistenceSharedPair
-- The four-set PSD layer: the pair gap determinant in minor vocabulary,
-- the strictly covered pair plane with its 2x2 form determinant, the
-- sqrt-free Schur closure on a span frame, the tie-free workhorse (one
-- heavy strict pair plus one determinant sign gives weak domination of
-- the whole subset), the four-set domination theorems at a primitive
-- (6,3) tie under the pair family, the inverse-free repair-region law,
-- and the corner sign law with the corrected adjugate sign.
import Gtz.Wave.FourSetPsdLayer
-- The wave composition: the weak pair family alone makes every four-set
-- of a primitive tie dominate, and the bracket floors, the repair
-- reading, and the blind floor follow unconditionally. The pairwise
-- bracket floor and the singleton floor at dependence are the first
-- unconditional bracket laws of the campaign.
import Gtz.Wave.PairFamilyBracketFloors
-- Scalar algebra for the first-order spike endpoint: the refusal product
-- identity, the cleared lone-sign concentration law, and the per-column
-- circulation's mass, balance, and common cubic cost slope.
import Gtz.Wave.SpikeEndpointCirculation
-- The real-only weight sign at the disjoint boundary: a symmetric quadric
-- isolating one atom has trace exactly equal to that atom's Parseval weight;
-- at a primitive tie the prescription exists and its trace is positive.
import Gtz.Wave.DisjointWeightTrace
-- The corank-one signed-wedge law: a unit-null subset gap has signed wedge
-- total `2 * e₂ * (probe · normal)²`; after splitting inside/outside
-- coefficients this gives an exact wedge balance, and on the null plane the
-- correction vanishes.  This extends the corner-only balance to every
-- singular weak dominator.
import Gtz.Wave.CorankOneSignedWedge
-- The complementary nine-swap ledger: an arbitrary-base swap is the base
-- determinant plus an adjugate-reading transfer minus one cross energy; at a
-- card-three enemy Parseval collapses the weighted nine-swap total exactly.
-- At a primitive strict-minor tie with negative enemy determinant this gives
-- the strict adjugate/cross ceiling carried by the second mixed family.
import Gtz.Wave.DisjointSwapAggregate
-- The entrywise disjoint swap grid: each complementary edge pair is a common
-- base determinant plus a vertex-potential difference minus one cross cost.
-- Alternating four-cycles cancel all potentials and leave only the signed
-- four-edge cross circulation; at primitive ties every edge cost is strict.
import Gtz.Wave.DisjointSwapCycle
-- The corrected disjoint sign interface: the unique isolator pairing is,
-- after multiplication by the squared Veronese determinant, exactly the
-- negative atom-only Cramer weight product.  At primitive ties every such
-- product is strictly positive, so one nonpositive product closes the branch.
import Gtz.Wave.DisjointCramerBridge
-- The pair-minor matrix behind the Gram-only target: the entrywise-squared
-- Gram is the excess outer square minus the full pair-minor grid.  Its weighted
-- row law specializes at uniform weight to the exact off-diagonal identity
-- `sum_{j != i} m_ij = 8 (l_i - 1) - 5` and the `5/8` excess floor.
import Gtz.Wave.UniformPairMinorFloor
-- The full Lorentz witness of the negated pair-minor grid.  Off the conic
-- locus it has one explicit negative direction and is strictly positive on
-- that direction's bilinear orthogonal complement.  Under the pair family its
-- negative cone meets the nonnegative orthant and exposes a negative row.
import Gtz.Wave.PairMinorLorentzWitness
-- Exact transportation endpoint moves for the disjoint swap multipliers:
-- both alternating rectangles and chordless six-cycles preserve all marginals,
-- kill a support edge, and can be oriented to avoid increasing any linear cost.
import Gtz.Wave.DisjointTransportationEndpoint
-- The finite `3 x 3` support dichotomy: six positive edges force either a
-- rectangle or a six-cycle, so a support with neither landed move has at most
-- five edges.
import Gtz.Wave.DisjointTransportationSupport
-- The local rectangle move lifted to a complete real `3 x 3` grid: global
-- nonnegativity, six preserved marginals, nonincreasing cost, and strict
-- positive-support descent.
import Gtz.Wave.DisjointTransportationDescent
-- The chordless six-cycle lifted to the same global descent interface, then
-- combined with the finite support dichotomy by well-founded recursion to a
-- cost-nonincreasing endpoint with at most five positive entries.
import Gtz.Wave.DisjointTransportationSixCycleDescent
-- A deliberate paired-refusal multiplier with natural outer-product
-- `(1-t_inside) t_outside` marginals, transported to a cycle-free endpoint
-- whose paired determinant value does not decrease.
import Gtz.Wave.DisjointPairedMultiplierEndpoint
-- The coexistence reduction: the shared-atom Prop and the disjoint Prop follow
-- from the shared-pair Prop by the triple trichotomy and two dependency
-- arguments.  Target A is the shared-pair case alone.
import Gtz.Wave.CoexistenceReduction
-- Shared-pair null currency: the blind repair floor becomes a polynomial
-- adjugate-form floor with an exact positive Parseval slack.
import Gtz.Wave.SharedPairNullCurrency
-- Under the global strict pair target, sharp transport makes every four-set
-- positive definite; this kills the blind shared-pair branch and reduces the
-- cell to the named nonblind shared-pair residual.
import Gtz.Wave.SharedPairBlindBranchKill
-- Exact scalar obstruction for one symmetry chamber of the diamond-fence
-- two-ray KKT escape test.
import Gtz.Wave.DiamondFenceTwoRayObstruction
-- The canonical uniform diamond frame: exact pair/cap coordinates, the two
-- extreme-ray forms, and the full static no-escape assembly.
import Gtz.Wave.DiamondFenceCanonicalFrame
-- The two exact balanced multiplier rays of the diamond chart, their physical
-- pullbacks, and the finite-dimensional compensated-slope Farkas bridge.
import Gtz.Wave.DiamondFenceKktRays
-- Heavy-atom deflation at a tie: every atom has a weighted four-set dominator,
-- the erased dichotomy (branch A: the deflated design is a tie and the (5,3)
-- support law lifts; branch B: a strict weighted dominator), and the
-- weight-free four-set gap law with its overshoot cap.
import Gtz.Wave.HeavyAtomDeflation
-- The two diamond KKT assemblies globally support the entire rank-three
-- Grassmannian with spectral gap 1/6; nonpositive frozen-direction forms force
-- both the projection and weights to be exactly the diamond point.
import Gtz.Wave.DiamondFenceTraceSupport
-- Exact transverse floors (3/10 and 11/20) for the eight diamond blocks and
-- their composition with the already-landed fixed-probe pinch.
import Gtz.Wave.DiamondFenceBlockCoercivity
-- The finite, non-asymptotic heavy-atom deflation criteria for surviving
-- triples and triples containing the erased atom.
import Gtz.Wave.FiniteDeflationCriterion
-- A primitive five-three tie has a sharp rank-two dual whose three parallel
-- classes are exactly of sizes (2,2,1); the (3,1,1) measured branch is empty.
import Gtz.Wave.FiveThreeTieClassPattern
-- The class-adapted Gram laws: each class collapses to one atom matrix,
-- cross-class pairing squares are fixed, and Parseval regroups by classes.
import Gtz.Wave.FiveThreeTieClassGram
-- The strict pair family in finite-deflation coordinates: inverse-metric
-- transport and the exact cleared numerator for an inserted/surviving pair.
import Gtz.Wave.FiniteDeflationPairMinor
-- The zero-class boundary of the finite `(5,3)` deflation chart: its finite
-- rho floor exceeds the corresponding mixed-triple cap by an exact positive
-- rational gap.
import Gtz.Wave.FiniteDeflationZeroClassBoundary
-- The first finite-class correction to the zero-class rho/cap moat is
-- strictly positive in the symmetric active chamber.
import Gtz.Wave.FiniteDeflationZeroClassCollar
-- Exact semicircle chord bounds reduce both finite-collar direction regimes
-- to their endpoints; the only shared nontrivial endpoint is `Q = B`.
import Gtz.Wave.FiniteDeflationCollarDirection
-- Safe radical squaring at `Q = B` and the missing three-variable Bernstein
-- tensor bridge for the finite endpoint certificate.
import Gtz.Wave.FiniteDeflationCollarRadical
-- Exact 17×9×7 Bernstein coefficient replay for the symmetric large endpoint;
-- its tensor value is uniformly at least 23 on the collar cube.
import Gtz.Wave.FiniteDeflationSymmetricBernstein
-- The exact Bernstein tensor is algebraically identical to its explicit
-- power-basis core, hence that core is uniformly positive on the collar cube.
import Gtz.Wave.FiniteDeflationSymmetricWeld
-- Semantic factorization of the normalized squared endpoint residual, the
-- 45-entry coefficient-sign replay, and strict positivity of the unsquared
-- symmetric endpoint expression.
import Gtz.Wave.FiniteDeflationSymmetricCoefficient
-- The full arbitrary-split 40,425-entry Bernstein tensor, its uniform floor,
-- and a staged degree-4/6/10/20 reconstruction to a nested power value.
import Gtz.Wave.FiniteDeflationAsymmetricPower
-- Independently checked signed inner-power polynomials for all 21 outer
-- Bernstein labels; the final outer collision is intentionally left separate.
import Gtz.Wave.FiniteDeflationAsymmetricMiddle
-- The weighted leverage floor from strict pair minors, its transport to the
-- deflated radius, and the shared-pair identity of the deflated frame.
import Gtz.Wave.StrictPairLeverageFloor
-- The sharp swap of a shared-pair coexistence: the bracket transport through
-- the complement, and the half-weight reduction of the nonblind residual.
import Gtz.Wave.SharpCoexistenceSwap
-- Sharp duality swaps the two private atoms of a shared-pair coexistence, so
-- the enemy may be oriented at a private weight at most one half.
import Gtz.Wave.SharedPairSharpPrivateSwap
-- The landed pair-complement determinant row, packaged as three explicit
-- weighted enemy-depth budgets for the three pairs of an enemy triple.
import Gtz.Wave.SharedPairEnemyBudgets
-- The finite branch-B enemy currency: a repaired inverse supplies the
-- transverse solve, and rank-one Schur prices an enemy by the overshoot excess
-- plus the two shared-pair null readings.
import Gtz.Wave.SharedPairEnemyTransverseBudget
-- The finite-deflation chart identification: its mixed four-set and mixed
-- enemy matrices are exactly the repair/downdate consumed by the enemy budget.
import Gtz.Wave.SharedPairEnemyDeflationBridge
-- Transport the original nonblind null probe through the deflation congruence
-- and feed the resulting unit probe, four-set, and enemy sign to the finite
-- shared-pair budget.
import Gtz.Wave.SharedPairEnemyProbeTransport
-- The lightest atom has weight at most the reciprocal size, and its
-- deflation keeps every survivor weight at least t/(1-t).
import Gtz.Wave.LightestAtomBounds
-- The resolvent bound: a strict deflated dominator at a tie has margin at
-- most `t (|v|^2 - 1)`.
import Gtz.Wave.StrictMarginResolventBound
-- Closed-form class-pair KKT masses and unit-null readings for the `(2,2,1)`
-- rank-two shadow at the Target-A spike boundary.
import Gtz.Wave.RankTwoClassPairMultiplier
-- The vector force carried by one active cross-class pair, reconstructed from
-- its scalar kernel readings and nonzero planar wedge.
import Gtz.Wave.RankTwoClassPairForce
-- The cubic excess relation, oriented Gram pairing products, and the three
-- cross-compatibility equations of the aggregated class forces.
import Gtz.Wave.RankTwoClassForceCompatibility
-- A generic two-vector basis construction turning three compatible planar
-- force pairs into one symmetric normalizer.
import Gtz.Wave.PlanarCompatibleNormalizer
-- The exact Schur criterion of a spike triple: refusal on the orthogonal
-- slice with the slope numerator `(x^T S d)^2`.
import Gtz.Wave.SpikeTripleSchur
-- Assemble the three excess-coordinate class forces into one common symmetric
-- normalizer, with each target equal to `F_i / T_i`.
import Gtz.Wave.RankTwoClassNormalizerAssembly
-- The defect whitener fixes the orthogonal plane: the compression form is
-- defect-free, and a non-strict spike triple bounds its compression by the
-- squared cross reading over the defect entry.
import Gtz.Wave.SpikeCompressionInvariance
-- The common class normalizer annihilates every linearized Parseval tangent;
-- the headline composes this with the explicit `(2,2,1)` class forces.
import Gtz.Wave.RankTwoClassTangentAnnihilation
-- The spike domination bridge: a spike atom adds one rank-one defect term to
-- the subset sum, and strict domination of the spiked set is the strict
-- Schur condition of the base set on the orthogonal plane.
import Gtz.Wave.SpikeDominationBridge
-- The one-dimensional `2 x 2` transportation cone between the paired spike
-- classes: two explicit endpoints, and every linear cost maximized at one.
import Gtz.Wave.TwoByTwoTransportationEndpoints
-- The natural weight-product distribution lies in the paired-class
-- transportation cone, so the better endpoint dominates its slope cost.
import Gtz.Wave.ClassPairProductTransportation
-- The product-multiplier Schur numerator collapses to
-- `1 - sigma + 2 * kernelAmplitude`.
import Gtz.Wave.SpikeProductMultiplierIdentity
-- Inflation makes a weak set strict: the engine of the zeroth-order kill at
-- the equality stratum of the spike face.
import Gtz.Wave.WeakInflationStrict
-- Cross-Parseval pins the three class moments to one normalized Cramer ray:
-- one nonnegative amplitude supplies all three squares and signed products.
import Gtz.Wave.SpikeClassMomentAmplitude
-- The amplitude is at most half the mass: one arithmetic-geometric step per
-- class pair, the class collapse of the multiplier against the unit-null
-- reading law, and the per-class marginal sums.
import Gtz.Wave.AmplitudeHalfMassBound
-- The reading gap of a parallel class: the same-class pair law forces the
-- two readings apart by at least the square root of two, and the
-- within-class variance is at least `2 t_i t_j / T`.
import Gtz.Wave.SameClassReadingGap
-- The individual weight-product refinement of the three class multipliers
-- collapses exactly to the landed class forces and annihilates every
-- linearized Parseval tangent.
import Gtz.Wave.SpikeProductTangentAnnihilation
-- The split obstruction at the diamond tie: rational rank-two certificates
-- for four weak dominators, integer null vectors, and for every edge two
-- incident weak dominators with nonzero readings whose nulls complete
-- `L^{-1} b_e` to a basis.
import Gtz.Wave.DiamondSplitObstruction
-- The shape of the classified refusals: the triple determinants are affine
-- in every reading except the singleton-versus-doubled slots, where the
-- curvature is the universal `-(2e+1) = -1/T`.
import Gtz.Wave.ClassifiedRefusalShapes
-- The budget laws of the selection stratum: the variance law of W-weakness
-- and the mean reciprocity, whose corollary is the tooth of the jaw.
import Gtz.Wave.SelectionStratumBudget
-- The merge branch of the selection theorem: W-weakness, the one-of-each
-- floor at the merged reading, and the deviation sign force the
-- certificate form below one, with equality at the active floor.
import Gtz.Wave.SelectionMergeBranch
-- The mirror reduction: the alpha-gamma-gamma refusal caps the gamma
-- variance by the mirrored variance law, the one-of-each line is a
-- symmetric bilinear form of the two deviations, and the whole stratum
-- reduces to one moment-combination cap.
import Gtz.Wave.SelectionMirrorReduction
-- The shifted chart: the one-of-each line is a product cap, the variance
-- law is the universal constant -(k^2+1)/2, and the mirror refusal floors
-- the gamma product by the same constant.
import Gtz.Wave.SelectionShiftedChart
-- The binding curve of the selection stratum is closed: the certificate
-- form minus one factors with exactly one nonpositive factor on the
-- feasible interval, and equality sits at the two split collapses.
import Gtz.Wave.SelectionCurveClosed
-- The four one-of-each lines as a weighted rectangle: amplitude sign,
-- moment-product cap, row/column floors, and the direct merge consumer.
import Gtz.Wave.SelectionLineRectangle
-- The sharp gamma fold and shifted factorization close both signs of the
-- full scalar `(alpha)(beta beta)(gamma gamma)` selection stratum.
import Gtz.Wave.SelectionShiftedFinish
-- The explicit five-atom Gram semantics: the weak, mirror, and four
-- one-of-each chart determinants feed the closed scalar stratum directly.
import Gtz.Wave.SelectionStratumSemantic
-- Canonical sign orientation of the three classified planar classes from
-- their pairing squares and negative pairing product.
import Gtz.Wave.SelectionClassOrientation
-- Extraction of positive square-root excesses, the canonical class-moment
-- scale, and the unique two-weight split/contrast coordinates.
import Gtz.Wave.SelectionChartExtraction
-- The incidence-free six-jaw theorem: the two doubled-class determinant
-- refusals and four one-of-each refusals close the classified scalar chart.
import Gtz.Wave.SelectionSixJaw
-- The six-jaw chart form is exactly the common-amplitude margin consumed by
-- the product multiplier; equality is left for the collapse/wedge splice.
import Gtz.Wave.SelectionCostBridge
-- Strictness away from the two within-class merge/zero-weight faces; this
-- isolates the exact equality locus consumed by the boundary wedge.
import Gtz.Wave.SelectionSixJawStrict
-- A primitive design's proportional shadow classes have nonproportional axis
-- readings; positive class weights therefore extract strict nonzero contrasts.
import Gtz.Wave.SelectionPrimitiveSplit
-- Canonical permutation of an abstract `(2,2,1)` tie-class partition into
-- the fixed `[singleton,beta,beta,gamma,gamma]` selection-chart order.
import Gtz.Wave.SelectionClassRelabel
-- Canonical class totals, positive excesses, atom-matrix classes, pairing
-- squares/product, and the explicit orientation into the selection Gram gauge.
import Gtz.Wave.SelectionCanonicalClassData
-- Square-one signs for the second member of each pair class, and transport of
-- the primitive strict split through the global class orientation.
import Gtz.Wave.SelectionClassMemberSigns
-- Polarized Parseval regrouped into the three fully oriented class moments;
-- their Gram-kernel equations force the means onto `(ka,-kb,-kg)`.
import Gtz.Wave.SelectionAxisMomentData
-- Raw rank-one defect Parseval readings: axis energy `1-sigma` and zero
-- height-shadow cross moments, with no false five-atom `WeightedDesign`.
import Gtz.Wave.SelectionDefectParseval
-- Regroup the raw defect cross moments through the member/class signs and
-- read the resulting vector against the fixed selection Gram.
import Gtz.Wave.SelectionDefectMomentData
-- Raw full-atom excesses, pairings, and triple determinants transport through
-- the canonical signs into the fixed selection chart; six raw refusals then
-- close the strict six-jaw certificate directly.
import Gtz.Wave.SelectionDeterminantTransport
-- The raw rank-one defect compresses to an honest rank-two shadow design;
-- raw primitivity supplies strict internal class splits, and representative
-- class data generate the full oriented shadow Gram.
import Gtz.Wave.SelectionDefectShadowDesign
-- Reversing the defect axis removes the sign of the moment scale.  The
-- zero-moment case is closed separately by the reciprocal class-weight law,
-- so the strict six-jaw theorem holds for every real moment scale.
import Gtz.Wave.SelectionAxisSignSymmetry
-- Complete positive-boundary composition: classified raw defect data and the
-- actual triple refusals force both the intrinsic amplitude and the assembled
-- product-multiplier cost strictly below their spike-share thresholds.
import Gtz.Wave.SelectionDefectPositiveBoundary
-- The curves of the second selection stratum: the double-root cap identity
-- (the gamma data cancels, the bound is the merge-branch inequality) and
-- the line-floor factorization (the feasibility factor carries the sign).
import Gtz.Wave.SelectionSecondStratumCurves
-- The face shadow is a rank-two tie: the ten limit refusals forbid a strict
-- shadow pair and `gtz_rank_two` supplies a dominating one.  The exact
-- finite compression bound holds at every spike-carrying tie.
import Gtz.Wave.SelectionDefectShadowTie
-- Raw perpendicular pair refusals make the genuine defect shadow a tie;
-- excluding a three-member shadow class supplies the cap, so the positive
-- boundary margin now has no abstract classification hypotheses.
import Gtz.Wave.SelectionDefectBoundaryAssembly
-- The separate `(3,1,1)` shadow face: strict three-point Bhatia--Davis,
-- doubled-class product floors, and the one-of-each ceiling close its
-- product certificate without the `(2,2,1)` class cap.
import Gtz.Wave.SelectionThreeOneOneJaw
-- Fixed five-atom Gram semantics for `(3,1,1)`: the actual doubled-class and
-- one-of-each triple determinants are exactly the pair floors and ceilings
-- consumed by the strict three-point jaw.
import Gtz.Wave.SelectionThreeOneOneSemantic
-- A specified three-member tie class forces the other two classes to be
-- singletons and admits the fixed `(alpha alpha alpha)(beta)(gamma)` order.
import Gtz.Wave.SelectionThreeOneOneClassRelabel
-- The limit refusal: finite spike compression bounds with growing leverage
-- converge, by compactness of the unit sphere, to the orthogonal refusal
-- probe of the limit pair.  Limits of spike-carrying ties satisfy the
-- refusal hypothesis of the face shadow tie theorem.
import Gtz.Wave.SpikeRefusalLimit
-- The full scalar geometry of the `(3,1,1)` shadow partition: class totals,
-- excess/pairing laws, member signs, canonical orientation, and all twenty-five
-- entries of the oriented shadow Gram.
import Gtz.Wave.SelectionThreeOneOneClassData
-- Extraction of the limit object on a floored spike face: bounded base
-- atoms, a convergent subsequence, the defect Parseval equation and the
-- weight laws of the limit.
import Gtz.Wave.SpikeFaceExtraction
-- Every floored spike-face limit of ties is a raw defect object whose plane
-- shadow is a rank-two tie, for every frame with the limit direction as axis.
import Gtz.Wave.SpikeFaceLimitTie
-- Raw `(3,1,1)` defect moments: class-moment regrouping, common scale,
-- normalized alpha distribution, and primitive pairwise reading separation.
import Gtz.Wave.SelectionThreeOneOneMomentData
-- Full raw determinant transport for `(3,1,1)`, including invariance under
-- reversal of the defect axis and the strict semantic jaw for either sign.
import Gtz.Wave.SelectionThreeOneOneDeterminantTransport
-- Actual-object capstone for the positive `(3,1,1)` boundary: raw defect
-- Parseval, primitivity, a three-member shadow class, and raw refusals imply
-- the strict intrinsic certificate with no remaining chart hypotheses.
import Gtz.Wave.SelectionThreeOneOnePositiveBoundary
-- The normalized base of a spike-carrying design is a raw defect object at
-- every finite design.  The normalized refusal is the exact finite form of
-- the resolution slope, and the rank-two theorem gives the finite
-- cross-energy floor at a dominating normalized shadow pair.
import Gtz.Wave.SpikeFiniteNormalization
-- The all-triple refusal of the positive defect boundary is contradictory:
-- at one repeated label the Sylvester polynomial is `3 * leverage - 1`, which
-- a tie shadow keeps at least two.  The refusal must ask for distinct labels.
import Gtz.Wave.DefectBoundaryVacuity
-- Exhaust the two positive rank-two shadow class patterns and return the
-- corresponding actual multi-pair product cost below the spike share.
import Gtz.Wave.SelectionDefectPatternAssembly
-- The compactness lane meets the certificate lane: a floored spike-face
-- limit of ties carries the strict moment margin, and its share is above
-- one half.  Three residual hypotheses stay named at the limit object.
import Gtz.Wave.SpikeFaceMomentMargin
-- The triple refusal is a closed condition, so it passes to the limit with
-- no extra hypothesis.  The pair criterion then turns it into the
-- determinant sign, so the limit refusal follows from the pair family.
import Gtz.Wave.SpikeFaceTripleRefusal
-- The stronger distinct-refusal transport: apply the finite primitive-tie
-- sign law before taking the limit, so zero limiting pair minors cause no gap.
import Gtz.Wave.SpikeFaceDistinctRefusal
-- Compose compactness, the finite strict-pair sign law, and exhaustive shadow
-- classes: on a floored spike face, only a raw atom merge can prevent the
-- limit share from exceeding one half.
import Gtz.Wave.SpikeFacePrimitiveLimit
-- Exact raw-defect merge: a proportional positive base pair descends to four
-- positive raw atoms while preserving weight one and the full defect moment.
import Gtz.Wave.SelectionDefectRawMerge
-- The raw merge commutes with plane shadowing; the four-atom shadow is the
-- ordinary mergedParallelDesign and remains a rank-two tie.
import Gtz.Wave.SelectionDefectRawMergeShadow
-- Exact determinant sign transport through a raw proportional merge: the
-- merged triple determinant is a positive-weight barycenter, so all distinct
-- triple refusals descend from five raw atoms to four.
import Gtz.Wave.SelectionDefectRawMergeRefusal
-- The scalar four-atom jaw on the merge face: one doubled shadow class and
-- two singleton classes force the normalized axis energy strictly below one
-- half, without a raw-primitivity hypothesis.
import Gtz.Wave.SelectionFourJaw
-- Equality structure of the merge certificate: a strict line refusal makes
-- the bound strict, and equality forces the corresponding omitted triple to
-- be exactly weak.
import Gtz.Wave.SelectionMergeEquality
-- Positive balanced active rows with trivial common kernel give a genuine
-- one-sided norm rate, uniformly over any compact fixed-chart family.
import Gtz.Quantitative.PositiveBalanceCoercivity
-- Exact finite cap through a weak deflated dominator, obtained by one
-- rank-one update and one rank-one downdate with cleared denominators.
import Gtz.Wave.FiniteDeflationDominatorCap
-- Four-atom tie shadows have the forced `(1,2,1)` class pattern and a
-- canonical label order.
import Gtz.Wave.SelectionFourClassData
-- Semantic four-atom raw-defect capstone: the four distinct refusals and the
-- tie shadow force the spike share above one half without primitivity.
import Gtz.Wave.SelectionFourRawDefect
-- Primitive five-atom raw limits use the existing capstone; nonprimitive
-- ones merge to the four-atom capstone, so the qualitative merge face closes.
import Gtz.Wave.SelectionDefectMergeClosure
-- The merge-closed limit exposes convergence of the spike share and excludes
-- every floored primitive-tie spike sequence whose share stays at most one
-- half.
import Gtz.Wave.SpikeFaceHalfShareExclusion
-- Analytic finite-weight wedge: positive balance, one-sided normal
-- coercivity, and quadratic Taylor control exclude all sufficiently small
-- families of individual refusals.
import Gtz.Quantitative.PositiveBalanceFiniteWedge
-- Exact anisotropic resolution of the ten weighted triples avoiding a fixed
-- atom, and its three-tenths directional/second-invariant selections.
import Gtz.Wave.ErasedTripleAdjugateResolution
-- The individual weight-product KKT coefficients are a strict probability
-- distribution; product cost below the share gives positive mean slope.
import Gtz.Wave.SpikeProductMultiplierProbability
-- Every prescribed atom has a strictly admissible pair in its five-label
-- complement; globally the positive-minor graph contains a matching or a
-- triangle and is never covered by one vertex.
import Gtz.Wave.ComplementAdmissiblePair
-- Quantitative strengthening: the complementary pair minor is at least
-- `(t_e/(1-t_e))^2`; a weight-`1/6` atom gives the global constant `1/25`.
import Gtz.Wave.ComplementPairMinorFloor
-- At a primitive tie the forced `1/25` pair yields an independent enemy, a
-- dependent circuit, or four weak dominators; the uniform split tie is the
-- exact nonprimitive four-fan control.
import Gtz.Wave.QuantitativePairTieFan
-- A positive four-fan pair prices every four-set through the square of one
-- adjugate cross-reading; in particular all six such determinants are nonnegative.
import Gtz.Wave.FourFanAdjugateCross
-- Sharp transport of the fan: the complementary four-label block has six
-- nonnegative pair minors and at least one strictly positive edge.
import Gtz.Wave.FourFanSharpBlock
-- Primitivity turns reverse Lorentz Cauchy into a quantitative fan floor;
-- the transported outside block is therefore a complete strict K4.
import Gtz.Wave.PrimitiveFourFanSharpClique
-- A total positive-definite four-block has inverse trace one; its two outside
-- atoms obey an exact centered-reading seesaw.
import Gtz.Wave.FourTotalBlockInverseBalance
-- The two outside inverse readings cross the unit shell together; an exact
-- tetrahedral witness refutes every one-outside-atom exchange jaw.
import Gtz.Wave.FourBlockOutsideReadingDichotomy
-- Exact scalar determinant and positivity criterion for a heavy outside atom
-- exchanging against two unit-shell block vectors.
import Gtz.Wave.HeavyOutsideExchangeDeterminant
-- A positive-kernel Z-matrix on four labels is PSD; applied to an oriented
-- four-vector dependency this forces one heavy-outside exchange scalar positive.
import Gtz.Wave.PositiveKernelZMatrixFour
-- A positive total four-block has a canonical all-negative orientation and
-- positive dependency; the resulting exchange jaw kills the strict inverse
-- seesaw at a tie and pins both outside readings to one.
import Gtz.Wave.FourBlockOrientation
-- Equality rigidity for the same selector: at inverse reading one, refusal of
-- all strict exchanges forces a singular weak exchange and hence grows the
-- weak-dominator support through each outside atom.
import Gtz.Wave.PositiveKernelZMatrixRigidity
-- A crossing equality exchange chooses an internal strict pair already carried
-- by two erase-one block triples, hence produces three dominated completions.
import Gtz.Wave.FourBlockEqualityIncidence
-- In the equality-selector graph, an isolated block label has zero projection
-- defect and is therefore exactly parallel to the outside unit-shell atom.
import Gtz.Wave.FourBlockEqualityPartition
-- Transport the equality graph through the canonical non-unit orientation:
-- two independent outside atoms must choose distinct circuit diagonals.
import Gtz.Wave.FourBlockEqualityOriented
-- Pull the six circuit-diagonal cases through the arbitrary block whitener and
-- discharge their hypotheses from an actual primitive `(6,3)` tie.
import Gtz.Wave.FourBlockEqualityCongruence
-- Retain the four zero selector entries per outside atom as raw inverse-metric
-- `2+2` cuts; bracket incidence alone is provably insufficient.
import Gtz.Wave.FourBlockEqualityInverseCut
-- The mixed Parseval slot of two distinct cuts spends strict positivity of the
-- second outside weight and forces a parallel pair.
import Gtz.Wave.FourBlockCutParseval
-- Relabel the canonical cut jaw over all six ordered pairs and discharge the
-- normalized moment data from an actual primitive tie.
import Gtz.Wave.FourBlockCutRelabel
-- A primitive positive four-fan becomes the forbidden total-four-block in its
-- sharp dual, so the fan branch is empty.
import Gtz.Wave.PrimitiveFourFanKill
-- With the fan removed, the forced `1/25` pair has either an independent
-- enemy or one unique dependent completion and three weak dominators.
import Gtz.Wave.QuantitativePairTieDichotomy
-- A positive four-block with three tight removals has an exact weighted
-- partial-shell balance; a negative fourth removal forces an outside atom
-- strictly above the inverse shell.
import Gtz.Wave.FourBlockPartialShellBalance
-- In the unique-circuit branch, the circuit pays the whole pair determinant
-- debt and the three weak completions carry a strict Lorentz product.
import Gtz.Wave.UniqueCircuitThreeFanBudget
-- Parseval at the circuit-plane normal expresses its total weight exactly as
-- four strict Lorentz excesses of the three weak completions.
import Gtz.Wave.CircuitThreeFanLorentzBalance
-- Each inverse-Lorentz excess is exactly the PSD energy of a cleared
-- parallel residual; equality is equivalent to an actual parallel pair.
import Gtz.Wave.LorentzReverseCauchyGap
-- Floored completion weights give the sharp `2 tau^3` coefficient floor,
-- quantitatively trapping every Lorentz merge residual.
import Gtz.Wave.CircuitThreeFanLorentzCollar
-- The landed PSD trace bound converts Lorentz residual energy into an
-- explicit Euclidean wedge floor and hence a circuit-plane weight floor.
import Gtz.Wave.CircuitThreeFanEuclideanCollar
-- If the quantitative excluded atom is a completion of the circuit pair, its
-- `1/6` weight improves two merge collars from cubic to linear order.
import Gtz.Wave.CircuitThreeFanHeavyCompletionCollar
-- Below the `1/6` circuit-plane wall, the quantitative excluded atom is
-- automatically the heavy completion; the other two labels are enumerated.
import Gtz.Wave.CircuitThreeFanExcludedLabelBridge
-- Every primitive tie has either the quantitative independent enemy or the
-- complete finite circuit atlas at an arbitrary light scale.
import Gtz.Wave.PrimitiveTieEnemyCircuitAtlas
-- Choosing the arbitrary atlas scale as the actual minimum of the two named
-- completion weights removes both light alternatives and forces one fixed
-- intrinsic Lorentz collar.
import Gtz.Wave.CircuitThreeFanIntrinsicCollar
-- Every positive pair has an enemy or one unique circuit three-fan; a
-- positive triangle therefore collapses to a dependent triangle or the
-- complementary `K4` circuit-incidence skeleton.
import Gtz.Wave.PositivePairCircuitIncidence
-- Exact nonparallel counterpackage to the tempting free-geometric extension
-- of the four-block inverse-shell exchange selector.
import Gtz.Wave.PartialShellExchangeRefutation
-- On the twin-symmetric singular slice, the three Parseval moment equations
-- make the heavy-pair/ghost triple strict at every finite spike leverage.
import Gtz.Wave.CollapseTwinPerturbation
-- The twin gap has an exact LDL certificate; the existing robustness theorem
-- gives an explicit `108 eps` transverse entrywise neighborhood.
import Gtz.Wave.CollapseTwinRobustness
-- Coordinatewise drift of the two heavy atoms and one ghost moves the gap by
-- at most `3 d (2B+d)`, giving a semantic nonsymmetric neighborhood kill.
import Gtz.Wave.CollapseTwinAtomDrift
-- The exact laws of the two-spike collapse of the shared-pair cell: the
-- share relation `sigma (1 + |c|) = 1` and the `2/3` threshold.
import Gtz.Wave.TwoSpikeCollapse
-- The singular point of the problem in exact coordinates: the collapse
-- configuration with its dependencies, determinants and refusals.
import Gtz.Wave.CollapseSingularPoint
-- The Klein-symmetric family at the singular point as genuine designs: the
-- Sylvester criterion, the eight orbit gaps and their exact criteria.
import Gtz.Wave.SymmetricCollapseFamily
-- The corner-minor chain at the singular point: the exact certificate
-- `scW` and the determinant residual of the local kill.
import Gtz.Wave.SymmetricCollapseChain
-- The polynomials of the determinant branch at the singular point in canonical
-- monomial form, with chunked triangle bounds on the small tube.
import Gtz.Wave.SymmetricCollapseDetBounds
-- The determinant branch of the local kill: the two exact eliminations along the
-- face tie curves, and the small tube is tie-free.
import Gtz.Wave.SymmetricCollapseDetBranch
-- The `q <-> n` involution of the Klein-symmetric family: Sylvester in the order
-- `p, n, q`, the swap of spikes and ghosts, and the mirror tube kill.
import Gtz.Wave.SymmetricCollapseSwap
-- The far region of the Klein-symmetric family: the finite case tree over the
-- share cube, the two far leaves, and the local kill at weights `<= 1/100`.
import Gtz.Wave.SymmetricCollapseFarRegion
-- The denominator-free two-null obstruction for adjacent weak triples, and
-- its unconditional `(5,3)` four-set consumer.
import Gtz.Wave.AdjacentSplitObstruction
-- The sharp complementary bracket iff, the exact `(2,2,1)` bracket pattern,
-- and the full per-atom split obstruction for every primitive `(5,3)` tie.
import Gtz.Wave.FiveThreeSharpBracketPattern
-- First-order refusal limits, the two-sided split reading kill, and the
-- unit/simple-null `(5,3)` obstruction package.
import Gtz.Wave.RefusalFirstOrderLimit
-- Exact unequal-weight centering of a split pair, divided atom-matrix
-- expansions, and the weighted two-sided refusal consumer.
import Gtz.Wave.WeightedSplitCentering
-- Zero chart value, global minimality and the exact active set of every
-- primitive `(5,3)` tie.
import Gtz.Wave.FiveThreeTieChartStationarity
-- The injective scaled-frame lift between physical common quadrics and
-- nonzero zero-diagonal chart-range balance directions.
import Gtz.Wave.FiveAtomQuadricChartDirection
-- Polar vanishing on the two dependent planes, making the canonical
-- five-three chart direction a nonzero pure 2x2 cross block.
import Gtz.Wave.FiveThreeQuadricPolarSupport
-- A nonzero pure 2x2 chart cross block is exactly the strict checkerboard
-- relation among the four shared active tight projectors.
import Gtz.Wave.FiveThreeCrossBlockProjectorRelation
-- Strong stationarity selects the four canonical tight rows; strict pair
-- minors make their cross coordinates nonzero and feed the checkerboard law.
import Gtz.Wave.FiveThreeCrossBlockTightRows
-- A live nonnegative 2x2 multiplier table moves into the strict positive
-- orthant along any strict checkerboard direction.
import Gtz.Wave.CheckerboardPositiveShift
-- Exact diamond witness showing that constant diagonal stationarity alone
-- permits a dead moving row; the commutator is essential for liveness.
import Gtz.Wave.FiveThreeLivenessDiagonalRefutation
-- Manifest positivity of the factored dead-row commutator square and its
-- zero-commutator contradiction consumer.
import Gtz.Wave.FiveThreeDeadRowCommSquare
-- Division-free diagonal, same-class and cross-class projection formulas for
-- every rank-two tie class; the sharp-chart input to the semantic identity.
import Gtz.Wave.RankTwoTieClassChartLaws
-- The 3x3 class-level Cramer system for all six total-gap inverse readings;
-- this replaces the symbolic five-label inverse in the sharp transport.
import Gtz.Wave.RankTwoClassTotalGapReading
-- The actual sharp design's total gap is exactly the canonical one-plus-two-
-- plus-two class gap, so the Cramer readings apply without a model.
import Gtz.Wave.FiveThreeSharpTotalGapClass
-- Cleared sharp-hat readings at the three canonical rank-two class
-- representatives, including orientation-free off-diagonal square laws.
import Gtz.Wave.FiveThreeSharpHatClassReadings
-- The exact primal/sharp chart involution P_D = 1 - H_sharp and the
-- resulting orientation-free primal class projection squares.
import Gtz.Wave.FiveThreeSharpProjectionClassReadings
-- Same-class member replacement and the full eight-entry cross-class square
-- table of the primal five-three projection.
import Gtz.Wave.FiveThreeSharpMemberProjection
-- Exact co-root congruence between the primal chart gap and the sharp
-- co-reading gap, with local-kernel transport to tight directions.
import Gtz.Wave.FiveThreeSharpGapFactorization
-- The three universal polynomial null rows of the cleared canonical
-- one-each, double-beta, and double-gamma co-reading blocks.
import Gtz.Wave.FiveThreeClassNullRows
-- Raw five-label sharp coPairings, square-one sign conjugation, and all eight
-- relabeled semantic local null rows.
import Gtz.Wave.FiveThreeClassNullSemantic
-- Support, nonvanishing, co-root descaling, normalization, and the existence
-- bundle of all eight explicit primal chart-tight rows.
import Gtz.Wave.FiveThreeExplicitTightRows
-- Exact raw-row norms and unit coordinate squares, followed by assembly-level
-- removal of normalization through multiplier rescaling.
import Gtz.Wave.FiveThreeExplicitTightNorms
import Gtz.Wave.FiveThreeMultiplierRescaling
-- Exact eight-triple active-family identification, explicit-selection strong
-- stationarity, Fin 8 reindexing, and the five raw polynomial diagonal rows.
import Gtz.Wave.FiveThreeActiveFamilyReindex
import Gtz.Wave.FiveThreeRawStationaryReindex
-- Exact polynomial certificate eliminating the first dead moving row and
-- reducing its commutator square to the canonical weight expression.
import Gtz.Wave.FiveThreeDeadRowScalarElimination
-- Signed/relabelled semantic commutator, cleared stationary diagonals, and the
-- contradiction excluding the first dead adjacent multiplier pair.
import Gtz.Wave.FiveThreeDeadRowSemanticBridge
-- The remaining three dead faces, the symmetric cleared diagonal system, and
-- strict liveness of every row and column of the moving multiplier table.
import Gtz.Wave.FiveThreeMovingLiveness
-- Exact diagonal-only counterexample, rank-seven fixed-multiplier
-- elimination, all four positive weight formulas, and normalized liveness.
import Gtz.Wave.FiveThreeFixedDiagonalRefutation
import Gtz.Wave.FiveThreeFixedScalarElimination
import Gtz.Wave.FiveThreeFixedSemantic
import Gtz.Wave.FiveThreeFixedSemanticSwap
-- Same-selection quadric checkerboard splice and a strictly positive
-- stationary multiplier on all eight active triples of every primitive tie.
import Gtz.Wave.FiveThreePositiveMultiplier
-- Positive balance restricted to the active Riesz span and the resulting
-- pointwise one-sided normal coercivity at every primitive five-three tie.
import Gtz.Wave.FiveThreePositiveNormalCoercivity
-- Euclidean normal projection of arbitrary chart displacements, the generic
-- refused-block quadratic Taylor bound, and the direct five-three finite wedge.
import Gtz.Wave.FiveThreeNormalProjectionWedge
-- The canonical active pattern retained through the positive multiplier and
-- one common transverse floor for all eight indexed weak dominators.
import Gtz.Wave.FiveThreeUniformActiveFloor
-- Exact positive-diagonal Gram-kernel transport from each explicit chart row
-- to the corresponding three-dimensional design null ray.
import Gtz.Wave.FiveThreeChartDesignNullTransport
-- The forced norm rescaling from chart multipliers to a strict probability
-- distribution on the corresponding physical three-dimensional null rays.
import Gtz.Wave.FiveThreePhysicalNullMultiplier
-- Normalization-free physical null-ray costs and the exact equivalence between
-- cost below one and a positive averaged erased-weight slope.
import Gtz.Wave.FiveThreePhysicalSlopeCost
-- The physical cost pulled back to one quadratic form of the stationary chart
-- multiplier assembly on the scaled inserted vector.
import Gtz.Wave.FiveThreePhysicalCostAssembly
-- Exact nonnegative shift interval and endpoint minimization for a strict
-- checkerboard moving multiplier table.
import Gtz.Wave.CheckerboardEndpointInterval
-- The actual positive five-three stationary datum equipped with its oriented
-- checkerboard shift, two balanced endpoints, and endpoint cost reduction.
import Gtz.Wave.FiveThreeCheckerboardEndpointData
-- Exact weight-product formulas for all four actual checkerboard endpoints and
-- their normalization-free physical-cost assemblies.
import Gtz.Wave.FiveThreeExplicitEndpointWeights
-- The canonical weight-product multiplier as an interior convex combination
-- of the two actual endpoints, and the resulting physical-cost bound.
import Gtz.Wave.FiveThreeProductEndpointBridge
-- Exact collapse of the product quadratic from eight raw null rows to three
-- class-moment blocks, with the design-to-canonical reading dictionary.
import Gtz.Wave.FiveThreeProductCostExpansion
-- The explicit raw product point lifted back to a strict unit-row stationary
-- multiplier, with its physical cost identified exactly.
import Gtz.Wave.FiveThreeProductStationary
-- Strict half-share floor for every atom in either sharp doubleton class of a
-- primitive five-three tie.
import Gtz.Wave.FiveThreeDoubletonShareFloor
-- Every nonzero centered atom split is detected with a strictly positive
-- signed slope by an adjacent weak dominator of the primitive five-three tie.
import Gtz.Wave.FiveThreeSplitSlopeDetection
-- The positive split slope fires a genuinely positive-definite adjacent
-- triple somewhere along every vanishing-scale realization of that germ.
import Gtz.Wave.FiveThreeSplitGermExclusion
-- Positive stationary balance cancels arbitrary common base motion in a
-- two-sided split and forces a finite strict active block.
import Gtz.Wave.BalancedSplitGermExclusion
-- Every primitive five-three tie carries a strict stationary multiplier for
-- which every live split profile escapes every chart tangent on one sign.
import Gtz.Wave.FiveThreeBalancedSplitSlope
-- Positive rescaled secants of projector/simplex chart points converge only
-- to genuine Grassmannian/simplex tangent directions.
import Gtz.Wave.ChartSecantTangent
-- A collapsing nonparallel pair has, after orthogonal centering and
-- subselection, a positive vanishing scale and a live unit split velocity.
import Gtz.Wave.CenteredSplitExtraction
-- Joint normalization of chart motion and angular splitting; the limiting
-- chart norm and split ratio add exactly to one.
import Gtz.Wave.SplitChartCommonScale
-- Flattened projector/weight displacements of actual designs: the joint
-- chart/split blow-up returns a genuine chart tangent.
import Gtz.Wave.DesignSplitChartBlowup
-- Arbitrary two-atom weighted means leave one exact rank-one defect; the
-- explicit shear whitener produces a genuine corrected five-point design.
import Gtz.Wave.RankOneMergeWhitening
-- Coordinatewise continuity of corrected primitive-tie merges at the
-- equal-atom boundary.
import Gtz.Wave.CorrectedMergeLimit
-- Equal-atom raw limits coincide with `mergedParallelDesign` and therefore
-- inherit the solved five-three tie property.
import Gtz.Wave.CorrectedMergeBoundaryTie
-- Exact plus/minus expansion of original-copy triple gaps around the
-- corrected merged active block.
import Gtz.Wave.CorrectedMergeBlockExpansion
-- Actual downstairs subsets lift through either split copy with preserved
-- cardinality; their corrected gaps satisfy the exact signed expansions and
-- inherit both tie refusals through an invertible merge whitener.
import Gtz.Wave.CorrectedMergeSubsetTransport
-- Rotation-free first-order bridge: projection-block secants and physical
-- gap determinants have the chart tangent slope as their exact coefficient.
import Gtz.Wave.ProjectionBlockSecantSlope
-- Determinant additivity at first order along a moving singular base, and the
-- exact adjugate coefficient of a signed line-pair split.
import Gtz.Wave.SplitDeterminantIncrement
-- Normalize the full pair difference (including its radial component) and
-- extract it jointly with a genuine corrected-design chart tangent.
import Gtz.Wave.FullSplitExtraction
-- At the joint full-split/chart scale, the merge shear, metric correction,
-- and quadratic atom remainder vanish; only the signed line-pair term remains.
import Gtz.Wave.CorrectedMergeCorrectionLimit
-- The complete kept/dropped perturbations have unequal opposite line-pair
-- limits, and add their adjugate readings to any known base determinant slope.
import Gtz.Wave.CorrectedMergeSignedLimit
-- Every canonical primitive five-three active block has a positive chart
-- cofactor, and kept/dropped determinant limits factor into stationary units.
import Gtz.Wave.FiveThreeActiveCofactor
import Gtz.Wave.FiveThreeSignedActiveDetSlope
-- Strict stationarity kills every two-sided nonpositive full-split profile;
-- any remaining profile-silent unit velocity is necessarily radial.
import Gtz.Wave.FiveThreeLiveSplitBalance
-- Continuity of pair minors and the finset tie sign give eventual
-- nonpositive determinants for every packaged kept/dropped/unsplit lift.
import Gtz.Wave.TieSubsetSignTransport
-- The canonical singleton-class active rows plus the projection-range
-- equations form an explicit invertible system on the sharp class surface.
import Gtz.Wave.FiveThreeTargetZeroNullSpan
-- The beta-doubleton range determinant is a positive target-weight factor;
-- member swaps and class interchange close the other three target slots.
import Gtz.Wave.FiveThreeTargetOneNullSpan
-- Profile silence becomes explicit canonical active-row equations, while the
-- scaled inserted vector supplies the exact co-root-squared class range rows.
import Gtz.Wave.FiveThreeNullSpanSemantic
import Gtz.Wave.FiveThreeCorrectedMergeTransversality
import Gtz.Wave.FiveThreeSharpTieSection
import Gtz.Wave.FiveThreeSharpTieBaseIdentification
import Gtz.Wave.FiveThreeTieSectionRecentering
import Gtz.Wave.FiveThreeZeroWeightJacobian
import Gtz.Wave.FiveThreeZeroWeightJacobianSemantic
import Gtz.Wave.FiveThreeZeroWeightTangentRigidity
import Gtz.Wave.FiveThreeRecenteredSecantRigidity
import Gtz.Wave.FiveThreeRecenteredFullSplitExtraction
import Gtz.Wave.FiveThreeRecenteredFullSplitKill
import Gtz.Wave.FiveThreeRecenteredSignedActiveDetSlope
import Gtz.Wave.FiveThreeSimpleMergeLimitExclusion
import Gtz.Wave.FiveThreeTieSectionActiveGaps
import Gtz.Wave.FiveThreeTieSectionOriginalRecentering
import Gtz.Wave.FiveThreeSimpleMergeBoundaryExclusion
import Gtz.Wave.FiveThreeDoubleMergeRecursion
import Gtz.Wave.CorankOneTieSameWeightRigidity
import Gtz.Wave.FourThreeTieSectionRecentering
import Gtz.Wave.FourThreeNullRowRigidity
import Gtz.Wave.FourThreeZeroWeightTangentRigidity
import Gtz.Wave.TwoSplitChartCommonScale
import Gtz.Wave.FourThreeRecenteredTwoSplitExtraction
import Gtz.Wave.FourThreeSplitProfileNullSpan
import Gtz.Wave.FourThreeSplitProfileTransport
import Gtz.Wave.FourThreeRecenteredTwoSplitKill
import Gtz.Wave.SixThreeTwoPairSignGauge
import Gtz.Wave.CorrectedArbitraryMergeLimit
import Gtz.Wave.DoubleCorrectedMergeLimit
import Gtz.Wave.FourThreePairMinorPositive
-- Every final four-point triple has four injective lifts through two merges;
-- their atoms agree exactly with the twice-merged boundary design.
import Gtz.Wave.NestedMergeLift
-- Strict pair minors of the final four-three tie transport the primitive-tie
-- determinant sign to every nested copy choice.
import Gtz.Wave.NestedMergeTieSign
-- One uniform kept/dropped/unsplit perturbation gives an exact congruence
-- through one merge and, by iteration, through both corrected merges.
import Gtz.Wave.NestedCorrectedMergeTransport
-- Nonpositive original lifted determinants imply nonpositive determinants of
-- all four full double-corrected packages, pointwise and along tie sequences.
import Gtz.Wave.NestedCorrectedMergeTieSign
-- Four asymmetric weighted-copy inequalities kill the common four-three
-- tangent and both split profiles; equal split weights are not required.
import Gtz.Wave.FourThreeRecenteredTwoSplitAsymmetricKill
-- Kept, dropped, and unsplit corrected-merge perturbations have one uniform
-- normalized limit; conjugation by the later whitener preserves the earlier
-- limit, so the two nested split profiles add at first order.
import Gtz.Wave.MergeChoicePerturbationLimit
-- If a spike share tends to one half, finite pigeonhole selects one fixed
-- second atom whose weight tends to zero along a strict subsequence; this is
-- the sequence interface for the two-light/double-merge recursion.
import Gtz.Wave.SpikeFaceSecondLightExtraction
-- The moving final gap and both sequential corrected-merge perturbations have
-- one determinant derivative; its two adjugate profile readings split
-- additively in the limit.
import Gtz.Wave.NestedCorrectedMergeSlopeLimit
-- Four asymmetric nested determinant inequalities may be kept in physical
-- adjugate-trace units with arbitrary positive per-block scales; zero traces
-- transport to the explicit four-three split profiles and force contradiction.
import Gtz.Wave.FourThreeNestedTraceKill
-- Every total triple of a four-three tie has a positive determinant scale,
-- and same-weight recentering turns its physical determinant derivative into
-- that scale times the explicit four-three chart tangent slope.
import Gtz.Wave.FourThreeRecenteredDetSlope
-- Eventual nonpositivity of one complete nested physical package passes to
-- the exact limiting inequality: positive-scaled chart slope plus the two
-- physical adjugate split traces is nonpositive.
import Gtz.Wave.FourThreeNestedTraceInequality
-- The four true/false nested copy choices rewrite to the four asymmetric
-- physical-trace corners and close the abstract two-split limit at once.
import Gtz.Wave.FourThreeFourChoiceTraceKill
-- Literal paths, later whitener, and first/second perturbation families for an
-- actual double corrected merge; their complete packages inherit the
-- primitive six-point tie sign.
import Gtz.Wave.ActualDoubleMergePerturbations
-- The literal later whitener tends to the identity and both actual merge
-- perturbations have the exact four-choice first-order limits.
import Gtz.Wave.ActualDoubleMergePerturbationLimits
-- The abstract four-choice contradiction instantiated with the two literal
-- corrected merges and their inherited primitive-tie determinant signs.
import Gtz.Wave.ActualDoubleMergeFourChoiceKill
-- Local planar equality rigidity: silence against a tight cluster triangle
-- plus nonpositive product-conic defect forces an existing cluster atom.
import Gtz.Planar.SilentVertexRigidity
-- Concrete Bloch instantiation: a silent heavy planar atom on the nonpositive
-- product-conic side has the rank-one matrix of a cluster representative.
import Gtz.Planar.SilentAtomRigidity
-- The circuit slice of the Klein-symmetric family: the exact `K4` incidence of the
-- three-branch atlas, its chart relation, and its tie-freeness at light weights.
import Gtz.Wave.SymmetricCollapseCircuitSlice
-- The nine mixed-pair floors of the K4 incidence and their bounded-leverage
-- angular separation.
import Gtz.Wave.KFourIncidencePairSeparation
-- Bernstein evaluation at one selects the last coefficient, which reduces the
-- positive five-variable value to the signed outer slice `20` at ratio one.
import Gtz.Wave.FiniteDeflationAsymmetricBoundary
-- The reduced asymmetric collar boundary: the core polynomial is an exact
-- discriminant, and the radical residual is positive on the unit box.
import Gtz.Wave.FiniteDeflationAsymmetricBoundarySemantic
-- The height law of a weak dominator, and the transverse floor it gives the
-- complement triple of a `K4` circuit incidence along the three plane normals.
import Gtz.Wave.CircuitComplementTransverseFloor
-- The normal frame of a `K4` circuit incidence: Parseval makes every
-- off-diagonal entry of the complement gap carry a single circuit atom, so the
-- two leading minors are positive and only the determinant decides.
import Gtz.Wave.CircuitComplementSylvester
-- The exchange floor at a null direction: an exchange that keeps a weak
-- dominator weak cannot lose reading, and the six floors of a `K4` incidence.
import Gtz.Wave.NullExchangeFloor
-- Parseval at a plane normal has only three terms, which sharpens the height
-- law into a floor that carries the weights.
import Gtz.Wave.WeightedNormalFloor
-- The pair family as a covering question: every pair inside a weak dominator is
-- admissible, so the family follows from covering the pairs by dominators.
import Gtz.Wave.PairCoveringReduction
-- From Parseval alone, some atom outside every pair outreads the pair's plane
-- normal, with the complementary mass of the pair as the factor.
import Gtz.Wave.PairNormalSelector
-- The pair budget decides the covering: a nonnegative budget produces a
-- dominating completion, so an uncovered pair has a strictly negative budget.
import Gtz.Wave.PairBudgetCovering
-- The pair family is one spectral inequality on the unweighted frame operator.
-- It forces a leverage total of at least (15 + 3 sqrt 5) / 2 at a primitive tie.
import Gtz.Wave.LeverageSpectralFloor
-- The pair family caps every leverage of a primitive tie by the leverage total
-- less five: the first ceiling of the campaign.
import Gtz.Wave.LeverageCeiling
-- Two fences: the plain leverage ceiling and the numeric floor of the pair
-- family both hold with no pair family. The share exclusion survives.
import Gtz.Wave.LeverageFloorFence
-- The open surface is ONE Prop: the support law alone closes the cell. The
-- pair family is replaced by the weaker second-invariant family.
import Gtz.Wave.SupportLawSurface
-- The weighted projection chart: a matrix statement with no design vocabulary
-- closes the cell, and its convex Loewner relaxation closes it too.
import Gtz.Wave.WeightedProjectionCovering
-- The polar cover at the exact margin t/(1 - t), with no share parameter. At a
-- tie every exact cover carries the full tilt budget and holds a light atom.
import Gtz.Wave.ExactPolarCover
-- The weight total one is critical in the projection chart: every tie refutes
-- the chart statement at every total above one.
import Gtz.Wave.ProjectionCoveringTotalFence
-- The exact planar design at a pole: a genuine rank-two design on the other
-- atoms, whose pairs dominate exactly at the margin 1/(1 - t_e). At a long
-- pole it is a rank-two tie or has a strict pair.
import Gtz.Wave.PolarPlanarDesign
-- The tie branch at a pole: the parallel classes of the planar design are the
-- atoms coplanar with the pole, with the rank-two class weight law.
import Gtz.Wave.PolarPlanarTieStructure
-- At a primitive tie a tie-branch pole carries exactly two coplanar pairs.
import Gtz.Wave.PolarPlanarTiePattern
-- Cross flatness at a tie-branch pole: the bracket of the pole with a pair
-- not coplanar with it is pinned by the two cross norms.
import Gtz.Wave.PolarPlanarCrossFlat
-- The strict branch at a pole pays its planar margin in tilt, and the pole
-- dichotomy at a primitive tie is one theorem.
import Gtz.Wave.PolarStrictBranchTilt
-- The tilt budget as a fractional matching law: the weak tilt law, the
-- dominating pair mass, and the (4,3) threshold at a tie-branch pole.
import Gtz.Wave.PolarTiltMatching
-- A transversal of a rank-two tie reproduces Parseval with the class weights,
-- and the transversal at a tie-branch pole covers the plane of the pole.
import Gtz.Wave.RankTwoTransversalParseval
-- Sylvester in the frame of a pole: a planar cover leaves one determinant sign,
-- for the cross lifts and the spike triples at a tie-branch pole.
import Gtz.Wave.PolarSylvester
-- Every independent triple through a tie-branch pole has nonpositive gap
-- determinant, and so does every independent triple in the K_4 pattern.
import Gtz.Wave.TieBranchDeterminantSigns
-- The four-set law: the triple of the largest selector value dominates the
-- scaled Parseval block of its four-set, and the over-read floor at a tie.
import Gtz.Wave.FourSetSelector
-- The dominated pair: a pair below its weight gives a dominator in its
-- complement, no tie has a strictly dominated pair, and the cell reduces to
-- the overweighted designs.
import Gtz.Wave.DominatedPair
-- The three mirror pairs of the Klein-symmetric family are strictly dominated
-- on explicit coordinate regions; the heavy-pair region touches the singular
-- point.
import Gtz.Wave.DominatedPairCollapse
-- The three-fold symmetry of the Klein-symmetric family: a permutation of the
-- coordinates of any design preserves the tie predicate, the 3-cycle of the
-- pairs is a member of the family, and every kill transports to two rotated
-- weight corners.
import Gtz.Wave.SymmetricCollapseRotate
-- The critical quadric at size six is the unit-reading quadric: its determination
-- off every conic, and ellipticity at every atom-chart stationary datum
import Gtz.Wave.CriticalQuadricDetermination
-- The atom quadric of a chart stationary datum: the reading law, its determination
-- off every conic, and the positive semidefinite deformed quadric at every crux
import Gtz.Wave.ChartStationaryAtomQuadric
-- The elliptic strict level cell in the projection chart: the shifted point of a
-- chart stationary datum, its chart quadric, and the reduction of (6,3) to the cell
import Gtz.Wave.EllipticLevelChartCell
-- A crux has at most one floor atom, so the level cell needs only the elliptic chart
-- points with at most one zero weight
import Gtz.Wave.CruxFloorAtoms
-- The strict weight floor at a crux through rank-two GTZ on the plane orthogonal to
-- a floor atom, and the equivalence of (6,3) with the positive-weight level cell
import Gtz.Wave.CruxNoFloorAtom
-- The corner threshold law: an atom with positive corner slack lies in a triple strictly
-- above the level, and the crux value is above minus thirty-seven thousandths
import Gtz.Wave.CornerThresholdLaw
-- The pair averaging law: the four level triple minors outside a pair sum to a closed
-- form, a positive sum gives a triple strictly above the level, and a crux has a
-- nonpositive sum at every pair whose level block is positive definite
import Gtz.Wave.PairAveragingLaw
-- The kernel witness in `Q(√2)`: a full stationary datum at a negative value that
-- satisfies every closed law and is not a crux, so a kill must consume the argmax
-- condition.
import Gtz.Wave.DatumWitnessSqrtTwo
-- The level determinant sign law: the argmax condition of a crux read on every triple
-- with a positive pair minor, and the closed sum of the twenty level determinants.
import Gtz.Wave.LevelDeterminantSum
-- The five-atom frame law: a frame of five atoms above its level puts the value below
-- the chart objective, through the proved (5,3) case, so a crux carries no such frame.
import Gtz.Wave.FiveAtomFrameLaw
-- The planar frame law: a reweighted planar frame at an axis above its padded level puts
-- the value below the chart objective, through the proved (5,2) case, at every crux.
import Gtz.Wave.PlanarFrameLaw
-- The closed corollaries of the planar frame law: the padded pair law in chart
-- coordinates, and the isotropic planar frame law with weights that can vanish.
import Gtz.Wave.PlanarClosedLaws
-- The asymmetric padded pair law: the rank-one term of the Schur complement splits between
-- the two atoms of a pair at any positive ratio, and the symmetric law is the ratio one.
import Gtz.Wave.AsymmetricPaddedPair
-- The bridge between the chart plane and the design plane: the transport of the plane
-- projector, the strict trace certificate, the landed planar law at the icosahedral
-- witness, and the summed conic of a crux with no stress-free hypothesis.
import Gtz.Wave.PlanarChartBridge
-- The summed conic law: at a tie of a stress-free design, the symmetric matrix that reads
-- one at every atom is positive semidefinite, through the five-atom frame law.
import Gtz.Wave.SummedConicPositive
-- The unit-norm normal form of a crux: the summed conic of a crux is positive definite,
-- and its root congruates the six atoms to unit vectors with a positive definite frame
-- operator of trace one. The target follows from the normal form statement.
import Gtz.Wave.CruxUnitNormalForm
-- The leverage floor from the summed conic: a positive semidefinite summed conic puts
-- every leverage at one or more, leverage exactly one makes the conic the rank-one conic
-- of that atom, and the floor is strict at every atom of a crux.
import Gtz.Wave.ConicLeverageFloor
-- Every stress-free (6,3) tie is strictly all-heavy: the conic equality case and the
-- deflation give a strict dominator at an atom of leverage one. The unit-leverage residue
-- is discharged at every pattern that forbids a parallel pair.
import Gtz.Wave.StrictAllHeavyTie
-- The level conic of a crux and the pencil value bound: a stress-free design carries one
-- conic for every prescription of atom readings, the level conic at the crux value is the
-- range block of the assembly and is positive semidefinite, and the pencil bound
-- `(-v) x^T Lambda x <= x^T N x` holds at every probe.
import Gtz.Wave.LevelConicPencil
-- The icosahedral fake crux: the exact record of the closed-law scoreboard, with the
-- two frame laws through trace certificates, and a chart objective above the level.
import Gtz.Wave.IcosahedralFakeCrux
-- The far region of the Klein-symmetric family: two leaves of the light kill hold at
-- every weight under a short spike, and the six symmetric images exclude a tie.
import Gtz.Wave.SymmetricCollapseGlobal
-- The flat-weight exclusion at a crux: a flat weight direction annihilates at least five
-- argmax blocks, and under active full support no flat direction exists and the argmax
-- family has at least six members.
import Gtz.Wave.FlatWeightExclusion
-- The second-order descent reduction at a (6,3) crux: the composed Cayley curve, the
-- second-order expansion with an explicit error constant, the descent lemma, the
-- certificate with a free test vector, and the crude certificate with no pseudo-inverse
-- and no eigenvalue.
import Gtz.Wave.ChartSecondOrderDescent
import Gtz.Wave.ChordLawSixThree
import Gtz.Wave.SingleAtomMassFloor
import Gtz.Wave.SingleAtomTraceForm
import Gtz.Wave.SingleBlockFlatTrace
import Gtz.Wave.SingleBlockPointwiseEB
import Gtz.Wave.SelfDualStratumDescent
import Gtz.Wave.CrossBlockBound
import Gtz.Wave.EBRowSumTraceLaw
import Gtz.Wave.CrossSumRowLaw
import Gtz.Wave.CrossFormNineTrace
import Gtz.Wave.GradientSpanCrossLaw
import Gtz.Wave.GradientDyadOwnEntry
import Gtz.Wave.StrongDescentAtCount
import Gtz.Wave.GradientSpanCountSplit
import Gtz.Wave.DiagonalRemainderNine
import Gtz.Wave.DiagonalTestFrameForm
-- The affine descent: the level-shifted design rescaled along a flat pair, the chart of the
-- rescaled design in closed form, the weight deficit `step^2 q`, and the multiplier-free
-- kill of a crux from a flat pair with `q > 0` at any active count
import Gtz.Wave.AffineDescent
-- Share-flat directions at a crux: the strict block bound, the `alpha = 0` ray with linear
-- weights, the kill of a nonzero weight sum at any count, and the kill of a nonzero motion at a
-- crux with six active triples through a crux with fewer active triples
import Gtz.Wave.ShareFlatExclusion
-- A share-flat direction with zero motion at every active triple of a count-six crux is a
-- stress on the atom dyads that annihilates every tight vector; a crux is stress-free, so the
-- six tight vectors lie in a plane, and with a spanning selection the share matrix is nonsingular
import Gtz.Wave.ShareFlatCoplanar
-- The common-normal descent: a normal orthogonal to every tight vector of a count-six crux gives
-- a flat skew with a negative multiplier average at explicit Löwner test vectors, so the tight
-- vectors span and the share matrix of a count-six crux is nonsingular
import Gtz.Wave.CommonNormalDescent
-- The positivity of the diagonal form at a nonconstant leak kernel: a vanishing form with a
-- spanning multiplier support makes every atom an eigenvector of one symmetric matrix, the two
-- cross forms vanish at every atom, stress-freeness makes them zero, so the direction is constant;
-- a nonconstant leak kernel with a spanning support kills a count-six crux
import Gtz.Wave.LeakKernelPositivity
-- The support floor of the multiplier: the diagonal law and the block row law of a commuting
-- assembly, an atom in every positive block or in no positive block is impossible, a complementary
-- pair of atoms forces two level weights to sum to one, so at least four blocks carry a positive
-- multiplier at every stationary datum with negative level
import Gtz.Wave.MultiplierSupportFloor
-- The positive tight vectors span at a count-six crux: a normal to them puts the positive dyads
-- in a three-dimensional space, the nonsingular share matrix keeps the six dyads independent, so
-- at most three multipliers are positive against the floor of four; the count-six rung rests on
-- the leak-kernel law alone
import Gtz.Wave.PositiveTightSpan
-- The count-six rung in its census form: at every count-six crux a share-flat weight direction
-- or a nonconstant flat diagonal direction, the two landed kills, the exclusion, and the
-- parent leak-kernel law from the child through the exclusion
import Gtz.Wave.ShareOrLeakSixThree
-- At least five positive multipliers at a count-six crux: the atom vector `Ra v_c` lies on the
-- line of the block pattern of `c`, equal patterns force parallel atoms against stress-freeness,
-- and the seven pattern classes cannot host six atoms with blocks of size three
import Gtz.Wave.FivePositiveMultipliers
-- The sharp flip at the level of a crux: the flipped chart point is a projector of trace three
-- with the same weights, its objective is the crux's, its argmax family is the family of
-- complements, so it is the chart point of a crux, and the flip is an involution
import Gtz.Wave.LevelFlip
-- The stationary selection transports through the level flip: the dual tight vectors
-- `N⁻¹ σ_T / ρ_T`, the dual multipliers `μ_T ρ_T²`, the dual assembly `N⁻¹ M Ξ M N⁻¹` with diagonal
-- one sixth, the dual commutation, and the dual annihilator through the affine kill
import Gtz.Wave.LevelFlipSelection
-- The two-sided affine sandwich at a crux: every chart flat pair has its frame pairing between
-- the two weighted squares of the weight direction, the upper half by the affine kill and the
-- lower half through the flip, so the leak form is positive off the constants
import Gtz.Wave.AffineSandwich
-- Every zero-sum weight direction at a count-six crux carries a chart flat pair, so the
-- sandwich applies at the transfer between two atoms and gives fifteen exact windows
import Gtz.Wave.TransferPairLaw
-- The single-atom frame direction: the weight direction it carries is nonnegative and bounded,
-- and a variance bound removes the weight direction from the right side of the lower half
import Gtz.Wave.LeakDiagonalSign
-- The resolvent law of the leak operator in its inverse-free form, the flip dictionary of the
-- tight and spill squares, and the dual spanning law at a count-six crux
import Gtz.Wave.LeakResolvent
-- The degree law of the positive multiplier support at a count-six crux, by a leverage count
-- against the weight sum
import Gtz.Wave.SixPositiveMultipliers
-- The tight and spill distributions of an active triple, the flatness of a chart flat pair as a
-- scaled difference of two probability laws on complementary supports, and the two Hall bounds
import Gtz.Wave.TightSpillKernels
-- The pair kernel of the tight squares against the multipliers: a symmetric doubly stochastic
-- positive semidefinite matrix, with the Dirichlet identity, the diagonal floor and the trace floor
import Gtz.Wave.PairKernelStochastic
-- The dual degree law of the positive multiplier support, from the degree law at the flipped crux,
-- and the crossing law of the positive blocks against a proper set of atoms
import Gtz.Wave.FamilyPatternPrune
-- The flat-weight exclusion with no support hypothesis: a chain of perturbed cruxes, a
-- repeat by pigeonhole, and the two-step kernel lemma. No crux has a nonzero flat weight
-- direction, the active count is at least six, and the count-five rung closes.
import Gtz.Wave.FlatWeightExclusionGeneral
-- The dual leverage count through the flip: the cross assembly vanishes at every count, the two
-- leverage hat matrices are orthogonal rank-three projectors, and their diagonals add to one at a
-- count-six crux. A block of multiplier zero breaks the identity, so every count-six crux carries
-- SIX positive multipliers.
import Gtz.Wave.DualLeverageCount
-- The rank split of the assembly along the chart, and the kernel-side spanning law by a
-- second-order kill with no Loewner lift. The assembly of a count-six crux is invertible.
import Gtz.Wave.LeverageRankCount
-- The determinant layer of the leverage: the atom identity from the characteristic cubic, the
-- determinant window from the second compound, and the level of a count-six crux in closed form.
import Gtz.Wave.LeverageDeterminant
-- The whitened configuration: the level Parseval, the sphere, the row law and the trace law, the
-- maximality of the weight total among dominating probe weights, and the ceiling Prop.
import Gtz.Wave.WhitenedConfiguration
-- The inverse form of the block tightness: the dual basis of a block, the trace bound, the bridge
-- between the inverse-sharp form and the scalar form, and the contracted atom row bound.
import Gtz.Wave.BlockTightnessDual
-- The scalar invariant form of the block tightness: the cubic relation at a tight block, the
-- equivalence of argmax membership with block tightness, and the Lean witness that block tightness
-- alone does NOT bound the level weight total.
import Gtz.Wave.BlockTightnessScalar
-- The Loewner half at every congruence, the multiplier mass gap, and the nondegeneracy of every
-- active block of a crux.
import Gtz.Wave.BlockDominationLoewner
-- The inactive side: the level block of an inactive triple carries exactly one negative eigenvalue,
-- and a triple that shares a pair with an active triple cannot carry two.
import Gtz.Wave.InactiveBlockGap
-- The flip-paired contracted bound: the inverse level gap in closed form with one three-by-three
-- inverse, the dual contracted bound at every count, and the two-sided window at all six atoms.
import Gtz.Wave.ContractedRowFlip
-- The gap Gram of an active block: its rank is at most two, so every determinant reading is an
-- equality, and the pair minor replaces it through the Jacobi identity.
import Gtz.Wave.OffBlockGapGram
-- The equality case of the contracted bound: the three-way criterion, the matching law, and the
-- margin off the equality locus.
import Gtz.Wave.ContractedRowEquality
-- The true second coefficient of an active block, law nine as a Prop, and the closed-form
-- pseudo-inverse of a level block as a pseudo-inverse in the sense of the chain modules.
import Gtz.Wave.TrueSecondCoefficient
-- The block form of the pseudo-inverse mass, the slope Gram of an argmax block, and the spread
-- floor, which is the sharpest bound on the block mass that the two spectra alone give.
import Gtz.Wave.SlopeGramSpreadFloor
-- The chart entry of the pair minor, which reads the open pair family as one sentence about
-- a projection and a probability vector, and the complex fence that forbids a field-blind
-- proof of that sentence.
import Gtz.Wave.ChartPairMinorFieldFence
-- The on-block and off-block halves of the pseudo-inverse mass, the moment rule of the chart
-- image, and the measured off-block half of the count-six rung.
import Gtz.Wave.OffBlockSpillMass
-- The three inclusion marginals of the determinantal process of a rank-three projector, the
-- Johnson expansion of the twenty uniform gap determinants in the squared Pluecker coordinates,
-- the row total, the mean bound, and the integral chart with its sign law.
import Gtz.Quantitative.JohnsonMinorForm
-- Two complementary coplanar triples force orthogonal planes with a shared axis at any weight.
-- The self-mirror corollary through the share isolation law, the Ramsey classification of the
-- vanishing two-graph at equal shares, and the exact real counterpart of the trine.
import Gtz.Reduction.DoublePlaneFamily
-- The even floor of the sign law and the reason averaging cannot close it: the even total, the
-- pairing-guard ceiling, Newton for the third symmetric function, and the atom law with its two
-- sharpened mean bounds.
import Gtz.Reduction.UniformEvenFloor
-- The column corollaries of the candidate grid of V: the candidate and two-in column sums, the
-- pair refinement of the candidate cubic, and the rank-one envelope of the margin law.
import Gtz.Reduction.CandidateColumnIdentities
-- The four signs of the parallel wall: the count laws at three and four two-low completions, the
-- split identity of the twelve mixed triples, the mirror of a wall completion with its sharp
-- beating criterion, a proved case of U on the wall, and the collinear corner.
import Gtz.Reduction.UniformWallSigns
-- The chart flat pair exists in a direction if and only if one scalar vanishes, so the weak
-- commutation is necessary and sufficient for the trace form of law nine at count six.
import Gtz.Wave.WeakFlatPairExistence
-- The field-blind relaxation of the equal-share sign law, with the edge polygon as an explicit
-- hypothesis, as the named target of a later certificate.
import Gtz.Quantitative.EqualSharePolygonRelaxation
-- The four by four determinant expansion that Mathlib lacks, and the four-set reading of the
-- oriented triangle products at equal shares.
import Gtz.Quantitative.FourSetTripleProducts
-- The rank-one rung of the unit quadric in closed form: the six atoms on one affine plane, the
-- weighted centroid as the normal, and domination as a two by two Schur criterion.
import Gtz.Wave.PlanarRungOne
-- The exact tie-normal form of the weighted conjecture at every size and rank: the conjecture
-- holds if and only if no tie has a common proximal outward weight normal. Also the kernel
-- covering law and the first-order Gordan condition at every tie.
import Gtz.Reduction.TieNormalForm
-- The first-order local theorem at a tie: a positive stress and full rank give linear growth.
-- The four uniform ties A, B, C, D carry exact stresses, so each one is a strict local minimum.
import Gtz.Reduction.TieLocalTheorem
-- The block laws of a rank-three projector, the heavy pairs of a two-low triple, and U as a
-- consequence of two measured family laws.
import Gtz.Reduction.UniformShareTwo
-- V on the rank-one envelope, the real-only first-order rise, the rotation rate of a weak
-- dominator, and the exact twisted collinear family with a complex refuter of V.
import Gtz.Reduction.UniformVEnvelope
-- NTC, the coplanar-tie form of the tie road: at a tie every non-dominating triple is coplanar.
-- NTC at size six gives the cell, NTC at sizes six and seven gives all of rank three, and the
-- whole content beyond the conjecture is the absence of pinned ties.
import Gtz.Reduction.CoplanarTieReduction
-- A failure of the conjecture gives a pinned tie, by a first covered point on a pole drain at a
-- fixed chart. A tie with a parallel pair is never pinned, so the cell needs only the absence of
-- primitive pinned ties.
import Gtz.Reduction.PinnedParallelPair
-- The exchange identity of the symmetric Johnson kernel at every weight, and the canonical stress:
-- at a tie whose non-dominating triples are coplanar the Pluecker probabilities are a positive
-- first-order stress, which feeds the local theorem with no stress data.
import Gtz.Reduction.CanonicalStress
-- The share-one law of U as a theorem: two two-low triples through one atom lose to the four
-- cross triples through the outside atom. The share-two law reduces to one pair law.
import Gtz.Reduction.UniformShareOneCross
-- The sharp Naimark dual exchanges pinned and avoiding ties at every size and rank. So the cell
-- (6,3) is exactly the absence of pinned ties, and exactly the absence of primitive pinned ties.
import Gtz.Reduction.PinnedAvoidingDuality
-- The rank-three tower: a tie with a parallel pair is never pinned at every size, and the absence
-- of primitive pinned (6,3) ties gives every size of rank three and the 1997 statement.
import Gtz.Reduction.RankThreeTower
-- At every size and rank the cell is the absence of pinned ties, given the cell one rank down,
-- with the (7,3) forms through the landed dual equivalence.
import Gtz.Reduction.PinnedCellEquivalence
-- The algebra along the pole drain at a fixed chart: a failure certificate transfers along the
-- drain, through-pole domination is monotone, and at the first covered time a through-pole
-- dominator has a null vector that reads the pole.
import Gtz.Reduction.PoleDrain
-- The share-two pair law of U on its extremal stratum (a share-zero atom and a unit atom),
-- with the margin 1/2160, and the rank-two identities of the normal frame.
import Gtz.Reduction.UniformShareTwoStratum
-- The class layer: a reweighting keeps the link word and the class, each class statement
-- follows from the absence of primitive pinned ties in the class, and the weighted conjecture
-- at (6,3) is the eight class statements.
import Gtz.ClassLayer.LinkClassReduction
-- Class 19: tie C is in the class, and at tie C a triple dominates exactly when it is incoherent.
import Gtz.ClassLayer.ClassNineteen
-- Class 20: the poles and rim pairs, and the family rule on the parallel wall.
import Gtz.ClassLayer.ClassTwenty
-- Class 21: the fences of four selection rules and the per-class hinge in twin form.
import Gtz.ClassLayer.ClassTwentyOne
-- Class 23: the family rule on the parallel wall, and tie A at every split of its pair weight.
import Gtz.ClassLayer.ClassTwentyThree
-- Class 23: exact refuters of the pair-minor rule and of the fourteen-triple family.
import Gtz.ClassLayer.ClassTwentyThreeRefuters
-- Class 55: the class statement and the share structure of its edges.
import Gtz.ClassLayer.ClassFiftyFive
-- The local theorem at every type-D tie at its own weights: a positive stress and rank nine.
import Gtz.ClassLayer.TypeDTieLocalTheorem
-- Class 58: every K4 chart design is in the class.
import Gtz.ClassLayer.ClassFiftyEight
-- Class 185: the share laws of the fully incoherent edge and the uniform duality with class 21.
import Gtz.ClassLayer.ClassOneEightyFive
-- Class 185: the kernel refuter of the incoherent rule.
import Gtz.ClassLayer.ClassOneEightyFiveIncoherentRefuter
-- Class 220: every equal-share design with nonzero pairings is in the class, and the class is
-- the two-graph with no monochromatic four-set.
import Gtz.ClassLayer.ClassTwoTwenty
-- The local theorem at every type-C tie at its own weights: a positive stress and rank nine.
import Gtz.ClassLayer.TypeCTieLocalTheorem
-- The local theorems at the type-A and type-B ties at their own weights, under the local rank
-- six of the merged diamond tie.
import Gtz.ClassLayer.EqualPairTieLocalTheorem
-- The merged rank at each type-A and type-B tie, and the two local theorems without a condition.
import Gtz.ClassLayer.EqualPairMergedRankProof
-- The first-order face cover of a pair: it holds exactly when both projected shares are at least
-- one half. The spike pair of the K4 matching corner sits on this boundary.
import Gtz.ClassLayer.KFourCornerFaceCover
-- The exact limit of the three-light corner of class 220 and its fixed-chart margin w.
import Gtz.ClassLayer.ThreeLightCorner
-- An isotropic vector of the unit quadric gives a dominating triple at each (6,3) design. The
-- module completes rung one of the unit quadric ladder and proves the planar target.
import Gtz.Wave.IsotropicUnitQuadric
import Gtz.Reduction.UniformCaseOneDefs
import Gtz.Reduction.UniformCaseOneBridge
import Gtz.Reduction.UniformCaseOneCoreAlgebra
import Gtz.Reduction.UniformCaseOneCoreTriangle
import Gtz.Reduction.UniformCaseOneCore
import Gtz.Reduction.UniformCaseOneChain
import Gtz.Reduction.UniformDepthRule
import Gtz.Reduction.SingleFrameLaw
import Gtz.Reduction.UniformCaseOneWeak
import Gtz.Reduction.UniformPolarCover
import Gtz.Reduction.UniformPairSum
import Gtz.Reduction.UnitQuadricStep
import Gtz.Reduction.WeightedCaseOne
import Gtz.Reduction.PinWeightLaw
import Gtz.Reduction.LowerCellFan
import Gtz.Reduction.WeightedPlueckerCertificate
import Gtz.Reduction.WeightedCaseOneCertificates
import Gtz.Reduction.PtolemyPositiveIdentity
import Gtz.Reduction.OneSidedPlueckerRelaxation
import Gtz.Reduction.WeightedCaseOneFacet
import Gtz.Reduction.WeightedCaseOneLawW
import Gtz.Reduction.WeightedCaseOneLimit
import Gtz.Reduction.GenericDesignReduction
import Gtz.Reduction.PolarSplitBudget
import Gtz.Reduction.OrthogonalAtomCell
import Gtz.Reduction.PoleLeverageCover
import Gtz.Wave.LightAtomParallel
import Gtz.Wave.LinkConfigurations
import Gtz.Wave.TightFourSet
import Gtz.Wave.DoublePlaneZ
import Gtz.Wave.ComplementPatterns
import Gtz.Wave.LightNineMatching
import Gtz.Wave.TransverseAtomDescent
import Gtz.Wave.TwoHubRotation
import Gtz.Wave.GordanDescent
import Gtz.Wave.CountSixExclusion
import Gtz.Wave.LightEightTwelve
import Gtz.Wave.RegularAssemblyQuadric
import Gtz.Wave.MixedMajorantDegreeLaw
import Gtz.Wave.CyclicTwelve
import Gtz.Wave.SlideLaw
import Gtz.Wave.LightNinePairLaw
import Gtz.Wave.LightNineTheoremH
import Gtz.Wave.TwinEleven
import Gtz.Wave.PairIdentity
import Gtz.Wave.TenK
import Gtz.Wave.TypeCBase
import Gtz.Wave.ElevenE
import Gtz.Wave.ElevenA
import Gtz.Wave.AngleModel
import Gtz.Wave.TwelveGChart
import Gtz.Wave.TwelveG
import Gtz.Wave.ElevenF
import Gtz.Wave.TwoHubSum
import Gtz.Wave.OctahedronO
import Gtz.Wave.TypeCGauge
import Gtz.Wave.ElevenFSix
import Gtz.Wave.ElevenESix
import Gtz.Wave.ElevenASix
import Gtz.Wave.ElevenCBern
import Gtz.Wave.ElevenCSheetS3
import Gtz.Wave.ElevenCSheetS1
import Gtz.Wave.ElevenCSheetS1b
import Gtz.Wave.ElevenCLine
import Gtz.Wave.ElevenCGap
import Gtz.Wave.ElevenCLight
import Gtz.Wave.ElevenC
import Gtz.Wave.CruxLever
import Gtz.Wave.OctaTwoFaces
