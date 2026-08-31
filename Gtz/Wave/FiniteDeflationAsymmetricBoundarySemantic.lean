/-
# Semantic weld at the reduced asymmetric collar boundary

At `x = ratio = 1`, the five-variable positive core is a degree `(4,4,6)`
polynomial.  This module identifies it with the denominator-cleared semantic
rho/cap squared residual and discharges the coefficient/radicand signs.
-/
import Gtz.Wave.FiniteDeflationAsymmetricBoundary

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

namespace Gtz

noncomputable def asymmetricBoundaryCorePolynomial
    (alpha beta e : ℝ) : ℝ :=
  - (147278248430625 : ℝ) * alpha ^ 4 * beta ^ 4 * e ^ 6
      + (597992776875000 : ℝ) * alpha ^ 4 * beta ^ 4 * e ^ 5
      - (983611937274300 : ℝ) * alpha ^ 4 * beta ^ 4 * e ^ 4
      + (839909224857600 : ℝ) * alpha ^ 4 * beta ^ 4 * e ^ 3
      - (393728791952484 : ℝ) * alpha ^ 4 * beta ^ 4 * e ^ 2
      + (96345439976736 : ℝ) * alpha ^ 4 * beta ^ 4 * e
      - (9639600457536 : ℝ) * alpha ^ 4 * beta ^ 4
      - (5632289173338750 : ℝ) * alpha ^ 4 * beta ^ 3 * e ^ 6
      + (22727055119400000 : ℝ) * alpha ^ 4 * beta ^ 3 * e ^ 5
      - (37166435755664400 : ℝ) * alpha ^ 4 * beta ^ 3 * e ^ 4
      + (31570736834404800 : ℝ) * alpha ^ 4 * beta ^ 3 * e ^ 3
      - (14731682249437992 : ℝ) * alpha ^ 4 * beta ^ 3 * e ^ 2
      + (3590641761020928 : ℝ) * alpha ^ 4 * beta ^ 3 * e
      - (358054666869888 : ℝ) * alpha ^ 4 * beta ^ 3
      - (50885118048380625 : ℝ) * alpha ^ 4 * beta ^ 2 * e ^ 6
      + (202477925877975000 : ℝ) * alpha ^ 4 * beta ^ 2 * e ^ 5
      - (327884536063212300 : ℝ) * alpha ^ 4 * beta ^ 2 * e ^ 4
      + (277280234994477600 : ℝ) * alpha ^ 4 * beta ^ 2 * e ^ 3
      - (129648626383093524 : ℝ) * alpha ^ 4 * beta ^ 2 * e ^ 2
      + (31901076279454176 : ℝ) * alpha ^ 4 * beta ^ 2 * e
      - (3238011268865856 : ℝ) * alpha ^ 4 * beta ^ 2
      + (56664685470150000 : ℝ) * alpha ^ 4 * beta * e ^ 6
      - (256103199758250000 : ℝ) * alpha ^ 4 * beta * e ^ 5
      + (442090386158031000 : ℝ) * alpha ^ 4 * beta * e ^ 4
      - (373376851529220000 : ℝ) * alpha ^ 4 * beta * e ^ 3
      + (161417993582660400 : ℝ) * alpha ^ 4 * beta * e ^ 2
      - (33015024189325440 : ℝ) * alpha ^ 4 * beta * e
      + (2311868108148480 : ℝ) * alpha ^ 4 * beta
      - (14781939561000000 : ℝ) * alpha ^ 4 * e ^ 6
      + (69415560792000000 : ℝ) * alpha ^ 4 * e ^ 5
      - (70168962174840000 : ℝ) * alpha ^ 4 * e ^ 4
      - (49907894328360000 : ℝ) * alpha ^ 4 * e ^ 3
      + (122498829758790000 : ℝ) * alpha ^ 4 * e ^ 2
      - (70227661961808000 : ℝ) * alpha ^ 4 * e
      + (13173206365382400 : ℝ) * alpha ^ 4
      + (608707496767500 : ℝ) * alpha ^ 3 * beta ^ 4 * e ^ 5
      - (2008411249045500 : ℝ) * alpha ^ 3 * beta ^ 4 * e ^ 4
      + (2581975655703000 : ℝ) * alpha ^ 3 * beta ^ 4 * e ^ 3
      - (1620955053429480 : ℝ) * alpha ^ 3 * beta ^ 4 * e ^ 2
      + (498310485859872 : ℝ) * alpha ^ 3 * beta ^ 4 * e
      - (60158924135424 : ℝ) * alpha ^ 3 * beta ^ 4
      + (23033649909465000 : ℝ) * alpha ^ 3 * beta ^ 3 * e ^ 5
      - (75512528365005000 : ℝ) * alpha ^ 3 * beta ^ 3 * e ^ 4
      + (96486959428704000 : ℝ) * alpha ^ 3 * beta ^ 3 * e ^ 3
      - (60229888646683680 : ℝ) * alpha ^ 3 * beta ^ 3 * e ^ 2
      + (18419598086311296 : ℝ) * alpha ^ 3 * beta ^ 3 * e
      - (2213449888096512 : ℝ) * alpha ^ 3 * beta ^ 3
      + (205750775484067500 : ℝ) * alpha ^ 3 * beta ^ 2 * e ^ 5
      - (663729274758829500 : ℝ) * alpha ^ 3 * beta ^ 2 * e ^ 4
      + (837788028217155000 : ℝ) * alpha ^ 3 * beta ^ 2 * e ^ 3
      - (519263362488069000 : ℝ) * alpha ^ 3 * beta ^ 2 * e ^ 2
      + (158685016749960672 : ℝ) * alpha ^ 3 * beta ^ 2 * e
      - (19201288530852864 : ℝ) * alpha ^ 3 * beta ^ 2
      - (229393132890300000 : ℝ) * alpha ^ 3 * beta * e ^ 5
      + (865688139115920000 : ℝ) * alpha ^ 3 * beta * e ^ 4
      - (1199157479869482000 : ℝ) * alpha ^ 3 * beta * e ^ 3
      + (767923546519622160 : ℝ) * alpha ^ 3 * beta * e ^ 2
      - (227210893309923840 : ℝ) * alpha ^ 3 * beta * e
      + (24580168029100800 : ℝ) * alpha ^ 3 * beta
      + (59959372284000000 : ℝ) * alpha ^ 3 * e ^ 5
      - (240747333377760000 : ℝ) * alpha ^ 3 * e ^ 4
      + (180018139134960000 : ℝ) * alpha ^ 3 * e ^ 3
      + (141116222455632000 : ℝ) * alpha ^ 3 * e ^ 2
      - (199610769043555200 : ℝ) * alpha ^ 3 * e
      + (56527654325414400 : ℝ) * alpha ^ 3
      - (940318905836700 : ℝ) * alpha ^ 2 * beta ^ 4 * e ^ 4
      + (2388691558164600 : ℝ) * alpha ^ 2 * beta ^ 4 * e ^ 3
      - (2222025358655412 : ℝ) * alpha ^ 2 * beta ^ 4 * e ^ 2
      + (900966737625120 : ℝ) * alpha ^ 2 * beta ^ 4 * e
      - (134791724854656 : ℝ) * alpha ^ 2 * beta ^ 4
      - (35267802953502600 : ℝ) * alpha ^ 2 * beta ^ 3 * e ^ 4
      + (88959296412010800 : ℝ) * alpha ^ 2 * beta ^ 3 * e ^ 3
      - (82168251373018296 : ℝ) * alpha ^ 2 * beta ^ 3 * e ^ 2
      + (33084029994082560 : ℝ) * alpha ^ 2 * beta ^ 3 * e
      - (4915541204471808 : ℝ) * alpha ^ 2 * beta ^ 3
      - (312091924929824700 : ℝ) * alpha ^ 2 * beta ^ 2 * e ^ 4
      + (771687960853152600 : ℝ) * alpha ^ 2 * beta ^ 2 * e ^ 3
      - (700965369187745652 : ℝ) * alpha ^ 2 * beta ^ 2 * e ^ 2
      + (278785549582823520 : ℝ) * alpha ^ 2 * beta ^ 2 * e
      - (41134523135677056 : ℝ) * alpha ^ 2 * beta ^ 2
      + (348300046789164000 : ℝ) * alpha ^ 2 * beta * e ^ 4
      - (1053960959904768000 : ℝ) * alpha ^ 2 * beta * e ^ 3
      + (1097246122604120160 : ℝ) * alpha ^ 2 * beta * e ^ 2
      - (474066219698870400 : ℝ) * alpha ^ 2 * beta * e
      + (72691898544817920 : ℝ) * alpha ^ 2 * beta
      - (91196512657920000 : ℝ) * alpha ^ 2 * e ^ 4
      + (303085542886560000 : ℝ) * alpha ^ 2 * e ^ 3
      - (139382924331081600 : ℝ) * alpha ^ 2 * e ^ 2
      - (137223118664812800 : ℝ) * alpha ^ 2 * e
      + (81085576146451200 : ℝ) * alpha ^ 2
      + (643442996149200 : ℝ) * alpha * beta ^ 4 * e ^ 3
      - (1147141866377520 : ℝ) * alpha * beta ^ 4 * e ^ 2
      + (668010147929568 : ℝ) * alpha * beta ^ 4 * e
      - (127665079133184 : ℝ) * alpha * beta ^ 4
      + (23962932352101600 : ℝ) * alpha * beta ^ 3 * e ^ 3
      - (42347432049441120 : ℝ) * alpha * beta ^ 3 * e ^ 2
      + (24429341488258944 : ℝ) * alpha * beta ^ 3 * e
      - (4622951412133632 : ℝ) * alpha * beta ^ 3
      + (210474923094205200 : ℝ) * alpha * beta ^ 2 * e ^ 3
      - (361880227106823600 : ℝ) * alpha * beta ^ 2 * e ^ 2
      + (203442768527437728 : ℝ) * alpha * beta ^ 2 * e
      - (37617225754258944 : ℝ) * alpha * beta ^ 2
      - (235081298442456000 : ℝ) * alpha * beta * e ^ 3
      + (535112304345829440 : ℝ) * alpha * beta * e ^ 2
      - (370604946765623040 : ℝ) * alpha * beta * e
      + (80890765434927360 : ℝ) * alpha * beta
      + (61642619922240000 : ℝ) * alpha * e ^ 3
      - (161568896609779200 : ℝ) * alpha * e ^ 2
      + (21975134563008000 : ℝ) * alpha * e
      + (45281014778188800 : ℝ) * alpha
      - (164566512409104 : ℝ) * beta ^ 4 * e ^ 2
      + (169008456187584 : ℝ) * beta ^ 4 * e
      - (43392677956416 : ℝ) * beta ^ 4
      - (6096440758348512 : ℝ) * beta ^ 3 * e ^ 2
      + (6174267819466752 : ℝ) * beta ^ 3 * e
      - (1562805428888448 : ℝ) * beta ^ 3
      - (53248713387713424 : ℝ) * beta ^ 2 * e ^ 2
      + (51441159415120704 : ℝ) * beta ^ 2 * e
      - (12445979880568896 : ℝ) * beta ^ 2
      + (59509720658471040 : ℝ) * beta * e ^ 2
      - (90734596187351040 : ℝ) * beta * e
      + (30467166811061760 : ℝ) * beta
      - (15623540034105600 : ℝ) * e ^ 2
      + (29815146146073600 : ℝ) * e
      + (7549886591769600 : ℝ)

noncomputable def asymmetricBoundaryBasePolynomial
    (alpha beta e : ℝ) : ℝ :=
  (4045275 : ℝ) * alpha ^ 2 * beta ^ 2 * e ^ 3
      - (8212500 : ℝ) * alpha ^ 2 * beta ^ 2 * e ^ 2
      + (5170674 : ℝ) * alpha ^ 2 * beta ^ 2 * e
      - (1034248 : ℝ) * alpha ^ 2 * beta ^ 2
      + (77350725 : ℝ) * alpha ^ 2 * beta * e ^ 3
      - (155092500 : ℝ) * alpha ^ 2 * beta * e ^ 2
      + (96814106 : ℝ) * alpha ^ 2 * beta * e
      - (19306392 : ℝ) * alpha ^ 2 * beta
      - (40698000 : ℝ) * alpha ^ 2 * e ^ 3
      + (102429000 : ℝ) * alpha ^ 2 * e ^ 2
      - (63454300 : ℝ) * alpha ^ 2 * e
      + (8024080 : ℝ) * alpha ^ 2
      - (8359650 : ℝ) * alpha * beta ^ 2 * e ^ 2
      + (10611090 : ℝ) * alpha * beta ^ 2 * e
      - (3230016 : ℝ) * alpha * beta ^ 2
      - (156484350 : ℝ) * alpha * beta * e ^ 2
      + (195973630 : ℝ) * alpha * beta * e
      - (58851344 : ℝ) * alpha * beta
      + (82422000 : ℝ) * alpha * e ^ 2
      - (146377520 : ℝ) * alpha * e
      + (50824240 : ℝ) * alpha
      + (4276116 : ℝ) * beta ^ 2 * e
      - (2195768 : ℝ) * beta ^ 2
      + (79205324 : ℝ) * beta * e
      - (39544952 : ℝ) * beta
      - (41740720 : ℝ) * e
      + (42800160 : ℝ)

noncomputable def asymmetricBoundaryCoefficientPolynomial
    (alpha beta e : ℝ) : ℝ :=
  (42 : ℝ) * alpha * beta * e
      - (22 : ℝ) * alpha * beta
      + (75 : ℝ) * alpha * e ^ 2
      - (1636 : ℝ) * alpha * e
      + (1180 : ℝ) * alpha
      - (2 : ℝ) * beta
      - (76 : ℝ) * e
      + (1560 : ℝ)

noncomputable def asymmetricBoundaryBase (alpha beta e : ℝ) : ℝ :=
  -e*(e-1)*asymmetricBoundaryBasePolynomial alpha beta e /
    (487500*beta*(beta-1)*(3*alpha*e-2*alpha-2)^2)

noncomputable def asymmetricBoundaryCoefficient (alpha beta e : ℝ) : ℝ :=
  -19*e*(e-1)*asymmetricBoundaryCoefficientPolynomial alpha beta e /
    (250*beta*(beta-1)*(3*alpha*e-2*alpha-2))

noncomputable def asymmetricBoundaryRadicand (beta : ℝ) : ℝ :=
  -4*(beta-20)*(beta+19)/7605

noncomputable def asymmetricBoundarySquaredResidual
    (alpha beta e : ℝ) : ℝ :=
  asymmetricBoundaryCoefficient alpha beta e ^ 2 *
      asymmetricBoundaryRadicand beta
    - asymmetricBoundaryBase alpha beta e ^ 2

theorem asymmetricLargeEndpointBoundaryCore_eq_polynomial
    (alpha beta e : ℝ) :
    asymmetricLargeEndpointBoundaryCore alpha beta e =
      asymmetricBoundaryCorePolynomial alpha beta e := by
  rw [asymmetricLargeEndpointBoundaryCore,
    asymmetricLargeEndpointMiddleValue20]
  simp_rw [finiteCollar_sum_fin_eleven, finiteCollar_sum_fin_five,
    finiteCollar_sum_fin_seven]
  norm_num (config := { maxSteps := 5000000 }) [
    asymmetricLargeEndpointMiddleCoeff20,
    asymmetricBoundaryCorePolynomial]
  <;> ring

/-- **THE CORE POLYNOMIAL IS AN EXACT DISCRIMINANT.**  The degree `(4,4,6)`
core is the radicand term of the coefficient polynomial less the square of the
base polynomial.  This is the compact form that the cleared identity needs, and
it keeps the two factor polynomials folded. -/
theorem asymmetricBoundaryCorePolynomial_eq (alpha beta e : ℝ) :
    asymmetricBoundaryCorePolynomial alpha beta e
      = -6498000*(beta-20)*(beta+19)
          *(asymmetricBoundaryCoefficientPolynomial alpha beta e)^2
          *(3*alpha*e-2*alpha-2)^2
        - 9*(asymmetricBoundaryBasePolynomial alpha beta e)^2 := by
  unfold asymmetricBoundaryCorePolynomial
    asymmetricBoundaryCoefficientPolynomial asymmetricBoundaryBasePolynomial
  ring

theorem asymmetricBoundarySquaredResidual_cleared
    {alpha beta e : ℝ}
    (hbeta : beta ≠ 0) (hbetaOne : beta-1 ≠ 0)
    (hshape : 3*alpha*e-2*alpha-2 ≠ 0) :
    2138906250000*beta^2*(beta-1)^2*
          (3*alpha*e-2*alpha-2)^4 *
          asymmetricBoundarySquaredResidual alpha beta e
      = e^2*(e-1)^2*asymmetricLargeEndpointBoundaryCore alpha beta e := by
  rw [asymmetricBoundarySquaredResidual, asymmetricBoundaryCoefficient,
    asymmetricBoundaryRadicand, asymmetricBoundaryBase,
    asymmetricLargeEndpointBoundaryCore_eq_polynomial,
    asymmetricBoundaryCorePolynomial_eq]
  -- The shape and the shifted second variable become atoms.  Then the
  -- denominators carry the three hypotheses in the shape that `field_simp`
  -- reads, and the identity is small in the two folded polynomials.
  set shape := 3*alpha*e-2*alpha-2 with hshapeDef
  set shifted := beta-1 with hshiftedDef
  field_simp
  ring

theorem asymmetricBoundaryShape_neg
    {alpha e : ℝ} (halphaZero : 0 <= alpha) (halphaOne : alpha <= 1)
    (heZero : 0 <= e) (heOne : e <= 1) :
    3*alpha*e-2*alpha-2 < 0 := by
  have heCompl : 0 <= 1-e := by linarith
  have hproductLe : alpha*e <= alpha := by
    nlinarith [mul_nonneg halphaZero heCompl]
  nlinarith

theorem asymmetricBoundaryCoefficientPolynomial_ge
    {alpha beta e : ℝ}
    (halphaZero : 0 <= alpha) (halphaOne : alpha <= 1)
    (hbetaZero : 0 <= beta) (hbetaOne : beta <= 1)
    (_heZero : 0 <= e) (heOne : e <= 1) :
    (1004:ℝ) <= asymmetricBoundaryCoefficientPolynomial alpha beta e := by
  have hAlphaBeta : 0 <= 1-alpha*beta := by
    nlinarith [mul_nonneg halphaZero (sub_nonneg.mpr hbetaOne),
      sub_nonneg.mpr halphaOne]
  have hAlphaWeight :
      0 <= alpha*(1636*(1-e)) + 456*(1-alpha) := by positivity
  have hPosOne : 0 <= 42*alpha*beta*e := by positivity
  have hPosTwo : 0 <= 75*alpha*e^2 := by positivity
  rw [asymmetricBoundaryCoefficientPolynomial]
  nlinarith [mul_nonneg (by norm_num : (0:ℝ) <= 22) hAlphaBeta,
    mul_nonneg (by norm_num : (0:ℝ) <= 2) (sub_nonneg.mpr hbetaOne),
    mul_nonneg (by norm_num : (0:ℝ) <= 76) (sub_nonneg.mpr heOne)]

theorem asymmetricBoundaryCoefficient_pos
    {alpha beta e : ℝ}
    (halphaZero : 0 <= alpha) (halphaOne : alpha <= 1)
    (hbetaZero : 0 < beta) (hbetaOne : beta < 1)
    (heZero : 0 < e) (heOne : e < 1) :
    0 < asymmetricBoundaryCoefficient alpha beta e := by
  have hshape := asymmetricBoundaryShape_neg
    halphaZero halphaOne heZero.le heOne.le
  have hpoly := asymmetricBoundaryCoefficientPolynomial_ge
    halphaZero halphaOne hbetaZero.le hbetaOne.le heZero.le heOne.le
  rw [asymmetricBoundaryCoefficient]
  have hnum :
      -19*e*(e-1)*asymmetricBoundaryCoefficientPolynomial alpha beta e > 0 := by
    have heSub : 0 < 1-e := by linarith
    have hpolyPos : 0 < asymmetricBoundaryCoefficientPolynomial alpha beta e := by
      linarith
    nlinarith [mul_pos (mul_pos heZero heSub) hpolyPos]
  have hden : 250*beta*(beta-1)*(3*alpha*e-2*alpha-2) > 0 := by
    have hbetaSub : 0 < 1-beta := by linarith
    have hshapePos : 0 < 2+2*alpha-3*alpha*e := by linarith
    nlinarith [mul_pos (mul_pos hbetaZero hbetaSub) hshapePos]
  exact div_pos hnum hden

theorem asymmetricBoundaryRadicand_pos
    {beta : ℝ} (hbetaZero : 0 <= beta) (hbetaOne : beta <= 1) :
    0 < asymmetricBoundaryRadicand beta := by
  rw [asymmetricBoundaryRadicand]
  have hleft : 0 < 20-beta := by linarith
  have hright : 0 < beta+19 := by linarith
  nlinarith [mul_pos hleft hright]

theorem asymmetricBoundarySquaredResidual_pos
    {alpha beta e : ℝ}
    (halphaZero : 0 <= alpha) (halphaOne : alpha <= 1)
    (hbetaZero : 0 < beta) (hbetaOne : beta < 1)
    (heZero : 0 < e) (heOne : e < 1) :
    0 < asymmetricBoundarySquaredResidual alpha beta e := by
  have hshape := asymmetricBoundaryShape_neg
    halphaZero halphaOne heZero.le heOne.le
  have hcore := asymmetricLargeEndpointBoundaryCore_pos
    halphaZero halphaOne hbetaZero.le hbetaOne.le heZero.le heOne.le
  have hclear := asymmetricBoundarySquaredResidual_cleared
    (ne_of_gt hbetaZero) (by linarith) (ne_of_lt hshape)
  have hmult :
      0 < 2138906250000*beta^2*(beta-1)^2*
        (3*alpha*e-2*alpha-2)^4 := by
    have hb : beta-1 ≠ 0 := by linarith
    have hs : 3*alpha*e-2*alpha-2 ≠ 0 := ne_of_lt hshape
    positivity
  have hright :
      0 < e^2*(e-1)^2*asymmetricLargeEndpointBoundaryCore alpha beta e := by
    have heSub : e-1 ≠ 0 := by linarith
    positivity
  have hproduct :
      0 < (2138906250000*beta^2*(beta-1)^2*
        (3*alpha*e-2*alpha-2)^4) *
        asymmetricBoundarySquaredResidual alpha beta e := by
    rw [hclear]
    exact hright
  rcases (mul_pos_iff.mp hproduct) with h | h
  · exact h.2
  · exact False.elim (not_lt_of_ge hmult.le h.1)

theorem asymmetricBoundaryRadicalResidual_pos
    {alpha beta e : ℝ}
    (halphaZero : 0 <= alpha) (halphaOne : alpha <= 1)
    (hbetaZero : 0 < beta) (hbetaOne : beta < 1)
    (heZero : 0 < e) (heOne : e < 1) :
    0 < asymmetricBoundaryBase alpha beta e +
      asymmetricBoundaryCoefficient alpha beta e *
        Real.sqrt (asymmetricBoundaryRadicand beta) := by
  have hrad := asymmetricBoundaryRadicand_pos hbetaZero.le hbetaOne.le
  have hcoeff := asymmetricBoundaryCoefficient_pos
    halphaZero halphaOne hbetaZero hbetaOne heZero heOne
  have hsq := asymmetricBoundarySquaredResidual_pos
    halphaZero halphaOne hbetaZero hbetaOne heZero heOne
  have hlt : asymmetricBoundaryBase alpha beta e ^ 2 <
      asymmetricBoundaryCoefficient alpha beta e ^ 2 *
        asymmetricBoundaryRadicand beta := by
    rw [asymmetricBoundarySquaredResidual] at hsq
    linarith
  exact base_add_mul_sqrt_pos_of_sq_lt hrad.le hcoeff hlt

end Gtz
