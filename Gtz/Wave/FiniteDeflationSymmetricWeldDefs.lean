/-
# Coefficient definitions for the symmetric finite-deflation weld
-/
import Gtz.Wave.FiniteDeflationSymmetricBernstein

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

namespace Gtz

open Polynomial

theorem finiteCollar_sum_fin_seven (f : Fin 7 -> ℝ) :
    (∑ i : Fin 7, f i) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  simp [Fin.sum_univ_succ, add_assoc]

theorem finiteCollar_sum_fin_nine (f : Fin 9 -> ℝ) :
    (∑ i : Fin 9, f i) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  simp [Fin.sum_univ_succ, add_assoc]

noncomputable def symmetricLargeEndpointMiddle0_0 (ratio : ℝ) : ℝ :=
  (1792 : ℝ)

noncomputable def symmetricLargeEndpointMiddle0_1 (ratio : ℝ) : ℝ :=
  0

noncomputable def symmetricLargeEndpointMiddle0_2 (ratio : ℝ) : ℝ :=
  0

noncomputable def symmetricLargeEndpointMiddle0_3 (ratio : ℝ) : ℝ :=
  0

noncomputable def symmetricLargeEndpointMiddle0_4 (ratio : ℝ) : ℝ :=
  0

noncomputable def symmetricLargeEndpointMiddle0_5 (ratio : ℝ) : ℝ :=
  0

noncomputable def symmetricLargeEndpointMiddle0_6 (ratio : ℝ) : ℝ :=
  0

noncomputable def symmetricLargeEndpointMiddle1_0 (ratio : ℝ) : ℝ :=
  - ((112 / 5) : ℝ) * ratio
      + (1648 : ℝ)

noncomputable def symmetricLargeEndpointMiddle1_1 (ratio : ℝ) : ℝ :=
  - ((56 / 5) : ℝ) * ratio
      - (224 : ℝ)

noncomputable def symmetricLargeEndpointMiddle1_2 (ratio : ℝ) : ℝ :=
  0

noncomputable def symmetricLargeEndpointMiddle1_3 (ratio : ℝ) : ℝ :=
  0

noncomputable def symmetricLargeEndpointMiddle1_4 (ratio : ℝ) : ℝ :=
  0

noncomputable def symmetricLargeEndpointMiddle1_5 (ratio : ℝ) : ℝ :=
  0

noncomputable def symmetricLargeEndpointMiddle1_6 (ratio : ℝ) : ℝ :=
  0

noncomputable def symmetricLargeEndpointMiddle2_0 (ratio : ℝ) : ℝ :=
  ((28 / 125) : ℝ) * ratio ^ 2
      - ((616 / 15) : ℝ) * ratio
      + (1512 : ℝ)

noncomputable def symmetricLargeEndpointMiddle2_1 (ratio : ℝ) : ℝ :=
  ((124 / 375) : ℝ) * ratio ^ 2
      - ((1088 / 75) : ℝ) * ratio
      - ((2032 / 5) : ℝ)

noncomputable def symmetricLargeEndpointMiddle2_2 (ratio : ℝ) : ℝ :=
  ((14 / 375) : ℝ) * ratio ^ 2
      + ((224 / 75) : ℝ) * ratio
      + ((112 / 5) : ℝ)

noncomputable def symmetricLargeEndpointMiddle2_3 (ratio : ℝ) : ℝ :=
  0

noncomputable def symmetricLargeEndpointMiddle2_4 (ratio : ℝ) : ℝ :=
  0

noncomputable def symmetricLargeEndpointMiddle2_5 (ratio : ℝ) : ℝ :=
  0

noncomputable def symmetricLargeEndpointMiddle2_6 (ratio : ℝ) : ℝ :=
  0

noncomputable def symmetricLargeEndpointMiddle3_0 (ratio : ℝ) : ℝ :=
  - ((27 / 17500) : ℝ) * ratio ^ 3
      + ((307 / 500) : ℝ) * ratio ^ 2
      - ((39427 / 700) : ℝ) * ratio
      + ((96869 / 70) : ℝ)

noncomputable def symmetricLargeEndpointMiddle3_1 (ratio : ℝ) : ℝ :=
  - ((107 / 17500) : ℝ) * ratio ^ 3
      + ((706 / 875) : ℝ) * ratio ^ 2
      - ((4141 / 350) : ℝ) * ratio
      - ((19301 / 35) : ℝ)

noncomputable def symmetricLargeEndpointMiddle3_2 (ratio : ℝ) : ℝ :=
  - ((17 / 8750) : ℝ) * ratio ^ 3
      - ((1 / 25) : ℝ) * ratio ^ 2
      + ((1244 / 175) : ℝ) * ratio
      + (60 : ℝ)

noncomputable def symmetricLargeEndpointMiddle3_3 (ratio : ℝ) : ℝ :=
  - ((2 / 125) : ℝ) * ratio ^ 2
      - ((12 / 25) : ℝ) * ratio
      - ((8 / 5) : ℝ)

noncomputable def symmetricLargeEndpointMiddle3_4 (ratio : ℝ) : ℝ :=
  0

noncomputable def symmetricLargeEndpointMiddle3_5 (ratio : ℝ) : ℝ :=
  0

noncomputable def symmetricLargeEndpointMiddle3_6 (ratio : ℝ) : ℝ :=
  0

noncomputable def symmetricLargeEndpointMiddle4_0 (ratio : ℝ) : ℝ :=
  ((1 / 325000) : ℝ) * ratio ^ 4
      - ((197 / 35000) : ℝ) * ratio ^ 3
      + ((25453 / 22750) : ℝ) * ratio ^ 2
      - ((623247 / 9100) : ℝ) * ratio
      + ((574823 / 455) : ℝ)

noncomputable def symmetricLargeEndpointMiddle4_1 (ratio : ℝ) : ℝ :=
  ((22 / 284375) : ℝ) * ratio ^ 4
      - ((2411 / 113750) : ℝ) * ratio ^ 3
      + ((471 / 364) : ℝ) * ratio ^ 2
      - ((314 / 65) : ℝ) * ratio
      - ((43109 / 65) : ℝ)

noncomputable def symmetricLargeEndpointMiddle4_2 (ratio : ℝ) : ℝ :=
  ((33 / 568750) : ℝ) * ratio ^ 4
      - ((37 / 11375) : ℝ) * ratio ^ 3
      - ((979 / 3250) : ℝ) * ratio ^ 2
      + ((5041 / 455) : ℝ) * ratio
      + ((48584 / 455) : ℝ)

noncomputable def symmetricLargeEndpointMiddle4_3 (ratio : ℝ) : ℝ :=
  ((68 / 56875) : ℝ) * ratio ^ 3
      - ((278 / 11375) : ℝ) * ratio ^ 2
      - ((8 / 5) : ℝ) * ratio
      - ((2552 / 455) : ℝ)

noncomputable def symmetricLargeEndpointMiddle4_4 (ratio : ℝ) : ℝ :=
  ((6 / 1625) : ℝ) * ratio ^ 2
      + ((16 / 325) : ℝ) * ratio
      + ((4 / 65) : ℝ)

noncomputable def symmetricLargeEndpointMiddle4_5 (ratio : ℝ) : ℝ :=
  0

noncomputable def symmetricLargeEndpointMiddle4_6 (ratio : ℝ) : ℝ :=
  0

noncomputable def symmetricLargeEndpointMiddle5_0 (ratio : ℝ) : ℝ :=
  ((3 / 36400000) : ℝ) * ratio ^ 5
      + ((3 / 208000) : ℝ) * ratio ^ 4
      - ((55847 / 4368000) : ℝ) * ratio ^ 3
      + ((11561 / 6825) : ℝ) * ratio ^ 2
      - ((680231 / 8736) : ℝ) * ratio
      + ((314035 / 273) : ℝ)

noncomputable def symmetricLargeEndpointMiddle5_1 (ratio : ℝ) : ℝ :=
  - ((1 / 1706250) : ℝ) * ratio ^ 5
      + ((59 / 170625) : ℝ) * ratio ^ 4
      - ((1427 / 31200) : ℝ) * ratio ^ 3
      + ((148517 / 87360) : ℝ) * ratio ^ 2
      + ((44365 / 8736) : ℝ) * ratio
      - ((203521 / 273) : ℝ)

noncomputable def symmetricLargeEndpointMiddle5_2 (ratio : ℝ) : ℝ :=
  - ((1 / 853125) : ℝ) * ratio ^ 5
      + ((61 / 312000) : ℝ) * ratio ^ 4
      + ((17 / 26000) : ℝ) * ratio ^ 3
      - ((165511 / 218400) : ℝ) * ratio ^ 2
      + ((3842 / 273) : ℝ) * ratio
      + ((344605 / 2184) : ℝ)

noncomputable def symmetricLargeEndpointMiddle5_3 (ratio : ℝ) : ℝ :=
  - ((11 / 227500) : ℝ) * ratio ^ 4
      + ((563 / 136500) : ℝ) * ratio ^ 3
      + ((367 / 27300) : ℝ) * ratio ^ 2
      - ((36187 / 10920) : ℝ) * ratio
      - ((13361 / 1092) : ℝ)

noncomputable def symmetricLargeEndpointMiddle5_4 (ratio : ℝ) : ℝ :=
  - ((17 / 45500) : ℝ) * ratio ^ 3
      + ((317 / 27300) : ℝ) * ratio ^ 2
      + ((284 / 1365) : ℝ) * ratio
      + ((24 / 91) : ℝ)

noncomputable def symmetricLargeEndpointMiddle5_5 (ratio : ℝ) : ℝ :=
  - ((1 / 1950) : ℝ) * ratio ^ 2
      - ((1 / 390) : ℝ) * ratio

noncomputable def symmetricLargeEndpointMiddle5_6 (ratio : ℝ) : ℝ :=
  0

noncomputable def symmetricLargeEndpointMiddle6_0 (ratio : ℝ) : ℝ :=
  - ((1 / 728000000) : ℝ) * ratio ^ 6
      + ((699 / 1601600000) : ℝ) * ratio ^ 5
      + ((12819 / 320320000) : ℝ) * ratio ^ 4
      - ((148277 / 6406400) : ℝ) * ratio ^ 3
      + ((29485147 / 12812800) : ℝ) * ratio ^ 2
      - ((54292617 / 640640) : ℝ) * ratio
      + ((1738075 / 1664) : ℝ)

noncomputable def symmetricLargeEndpointMiddle6_1 (ratio : ℝ) : ℝ :=
  ((1 / 800800000) : ℝ) * ratio ^ 6
      - ((1301 / 400400000) : ℝ) * ratio ^ 5
      + ((148009 / 160160000) : ℝ) * ratio ^ 4
      - ((629751 / 8008000) : ℝ) * ratio ^ 3
      + ((6305807 / 3203200) : ℝ) * ratio ^ 2
      + ((2675051 / 160160) : ℝ) * ratio
      - ((25686579 / 32032) : ℝ)

noncomputable def symmetricLargeEndpointMiddle6_2 (ratio : ℝ) : ℝ :=
  ((123 / 8008000000) : ℝ) * ratio ^ 6
      - ((4489 / 800800000) : ℝ) * ratio ^ 5
      + ((2853 / 8008000) : ℝ) * ratio ^ 4
      + ((58547 / 4004000) : ℝ) * ratio ^ 3
      - ((633227 / 457600) : ℝ) * ratio ^ 2
      + ((1252007 / 80080) : ℝ) * ratio
      + ((6696259 / 32032) : ℝ)

noncomputable def symmetricLargeEndpointMiddle6_3 (ratio : ℝ) : ℝ :=
  ((4 / 3128125) : ℝ) * ratio ^ 5
      - ((1831 / 8008000) : ℝ) * ratio ^ 4
      + ((31861 / 4004000) : ℝ) * ratio ^ 3
      + ((108639 / 800800) : ℝ) * ratio ^ 2
      - ((109251 / 20020) : ℝ) * ratio
      - ((170207 / 8008) : ℝ)

noncomputable def symmetricLargeEndpointMiddle6_4 (ratio : ℝ) : ℝ :=
  ((9 / 455000) : ℝ) * ratio ^ 4
      - ((1733 / 1001000) : ℝ) * ratio ^ 3
      + ((99 / 5200) : ℝ) * ratio ^ 2
      + ((21023 / 40040) : ℝ) * ratio
      + ((675 / 1001) : ℝ)

noncomputable def symmetricLargeEndpointMiddle6_5 (ratio : ℝ) : ℝ :=
  ((17 / 250250) : ℝ) * ratio ^ 3
      - ((58 / 25025) : ℝ) * ratio ^ 2
      - ((1 / 77) : ℝ) * ratio

noncomputable def symmetricLargeEndpointMiddle6_6 (ratio : ℝ) : ℝ :=
  ((1 / 28600) : ℝ) * ratio ^ 2

noncomputable def symmetricLargeEndpointMiddle7_0 (ratio : ℝ) : ℝ :=
  ((1 / 57200000000) : ℝ) * ratio ^ 7
      - ((391 / 45760000000) : ℝ) * ratio ^ 6
      + ((3093 / 2288000000) : ℝ) * ratio ^ 5
      + ((156027 / 1830400000) : ℝ) * ratio ^ 4
      - ((835519 / 22880000) : ℝ) * ratio ^ 3
      + ((9680331 / 3328000) : ℝ) * ratio ^ 2
      - ((29757449 / 332800) : ℝ) * ratio
      + ((1573693 / 1664) : ℝ)

noncomputable def symmetricLargeEndpointMiddle7_1 (ratio : ℝ) : ℝ :=
  ((471 / 45760000000) : ℝ) * ratio ^ 6
      - ((47781 / 4576000000) : ℝ) * ratio ^ 5
      + ((1752281 / 915200000) : ℝ) * ratio ^ 4
      - ((829641 / 7040000) : ℝ) * ratio ^ 3
      + ((91147 / 44000) : ℝ) * ratio ^ 2
      + ((53179277 / 1830400) : ℝ) * ratio
      - ((152985289 / 183040) : ℝ)

noncomputable def symmetricLargeEndpointMiddle7_2 (ratio : ℝ) : ℝ :=
  - ((1 / 10400000000) : ℝ) * ratio ^ 7
      + ((1059 / 11440000000) : ℝ) * ratio ^ 6
      - ((6393 / 416000000) : ℝ) * ratio ^ 5
      + ((23041 / 57200000) : ℝ) * ratio ^ 4
      + ((1951251 / 45760000) : ℝ) * ratio ^ 3
      - ((354701 / 166400) : ℝ) * ratio ^ 2
      + ((7134841 / 457600) : ℝ) * ratio
      + ((23563197 / 91520) : ℝ)

noncomputable def symmetricLargeEndpointMiddle7_3 (ratio : ℝ) : ℝ :=
  - ((123 / 5720000000) : ℝ) * ratio ^ 6
      + ((213 / 28600000) : ℝ) * ratio ^ 5
      - ((14247 / 22880000) : ℝ) * ratio ^ 4
      + ((120391 / 11440000) : ℝ) * ratio ^ 3
      + ((1693511 / 4576000) : ℝ) * ratio ^ 2
      - ((3575163 / 457600) : ℝ) * ratio
      - ((91947 / 2860) : ℝ)

noncomputable def symmetricLargeEndpointMiddle7_4 (ratio : ℝ) : ℝ :=
  - ((3 / 4468750) : ℝ) * ratio ^ 5
      + ((2579 / 22880000) : ℝ) * ratio ^ 4
      - ((3299 / 715000) : ℝ) * ratio ^ 3
      + ((38367 / 2288000) : ℝ) * ratio ^ 2
      + ((234603 / 228800) : ℝ) * ratio
      + ((953 / 715) : ℝ)

noncomputable def symmetricLargeEndpointMiddle7_5 (ratio : ℝ) : ℝ :=
  - ((3 / 650000) : ℝ) * ratio ^ 4
      + ((2191 / 5720000) : ℝ) * ratio ^ 3
      - ((3431 / 572000) : ℝ) * ratio ^ 2
      - ((109 / 2860) : ℝ) * ratio

noncomputable def symmetricLargeEndpointMiddle7_6 (ratio : ℝ) : ℝ :=
  - ((17 / 2860000) : ℝ) * ratio ^ 3
      + ((29 / 143000) : ℝ) * ratio ^ 2

noncomputable def symmetricLargeEndpointMiddle8_0 (ratio : ℝ) : ℝ :=
  - ((1 / 5148000000000) : ℝ) * ratio ^ 8
      + ((1 / 8043750000) : ℝ) * ratio ^ 7
      - ((8351 / 274560000000) : ℝ) * ratio ^ 6
      + ((1997 / 624000000) : ℝ) * ratio ^ 5
      + ((639 / 4160000) : ℝ) * ratio ^ 4
      - ((43213171 / 823680000) : ℝ) * ratio ^ 3
      + ((383314781 / 109824000) : ℝ) * ratio ^ 2
      - ((1686439 / 18304) : ℝ) * ratio
      + ((5327123 / 6240) : ℝ)

noncomputable def symmetricLargeEndpointMiddle8_1 (ratio : ℝ) : ℝ :=
  ((1 / 2574000000000) : ℝ) * ratio ^ 8
      - ((1 / 23400000000) : ℝ) * ratio ^ 7
      + ((1853 / 41184000000) : ℝ) * ratio ^ 6
      - ((1046963 / 41184000000) : ℝ) * ratio ^ 5
      + ((13959629 / 4118400000) : ℝ) * ratio ^ 4
      - ((1003657 / 6240000) : ℝ) * ratio ^ 3
      + ((41247431 / 20592000) : ℝ) * ratio ^ 2
      + ((595183 / 14400) : ℝ) * ratio
      - ((58367143 / 68640) : ℝ)

noncomputable def symmetricLargeEndpointMiddle8_2 (ratio : ℝ) : ℝ :=
  - ((1 / 5148000000000) : ℝ) * ratio ^ 8
      - ((227 / 343200000000) : ℝ) * ratio ^ 7
      + ((64991 / 205920000000) : ℝ) * ratio ^ 6
      - ((71947 / 2288000000) : ℝ) * ratio ^ 5
      + ((280673 / 2059200000) : ℝ) * ratio ^ 4
      + ((11339 / 130000) : ℝ) * ratio ^ 3
      - ((2449781 / 832000) : ℝ) * ratio ^ 2
      + ((1200137 / 85800) : ℝ) * ratio
      + ((247689463 / 823680) : ℝ)

noncomputable def symmetricLargeEndpointMiddle8_3 (ratio : ℝ) : ℝ :=
  ((1 / 5850000000) : ℝ) * ratio ^ 7
      - ((7531 / 51480000000) : ℝ) * ratio ^ 6
      + ((50767 / 2059200000) : ℝ) * ratio ^ 5
      - ((36419 / 28600000) : ℝ) * ratio ^ 4
      + ((69349 / 7920000) : ℝ) * ratio ^ 3
      + ((2505197 / 3432000) : ℝ) * ratio ^ 2
      - ((10459087 / 1029600) : ℝ) * ratio
      - ((455383 / 10296) : ℝ)

noncomputable def symmetricLargeEndpointMiddle8_4 (ratio : ℝ) : ℝ :=
  ((41 / 2860000000) : ℝ) * ratio ^ 6
      - ((881 / 198000000) : ℝ) * ratio ^ 5
      + ((28909 / 79200000) : ℝ) * ratio ^ 4
      - ((474593 / 51480000) : ℝ) * ratio ^ 3
      - ((3811 / 572000) : ℝ) * ratio ^ 2
      + ((439447 / 257400) : ℝ) * ratio
      + ((175 / 78) : ℝ)

noncomputable def symmetricLargeEndpointMiddle8_5 (ratio : ℝ) : ℝ :=
  ((4 / 20109375) : ℝ) * ratio ^ 5
      - ((1549 / 51480000) : ℝ) * ratio ^ 4
      + ((3507 / 2860000) : ℝ) * ratio ^ 3
      - ((331 / 28600) : ℝ) * ratio ^ 2
      - ((2722 / 32175) : ℝ) * ratio

noncomputable def symmetricLargeEndpointMiddle8_6 (ratio : ℝ) : ℝ :=
  ((1 / 1950000) : ℝ) * ratio ^ 4
      - ((1 / 25740) : ℝ) * ratio ^ 3
      + ((1 / 1500) : ℝ) * ratio ^ 2

noncomputable def symmetricLargeEndpointMiddle9_0 (ratio : ℝ) : ℝ :=
  - ((7 / 4576000000000) : ℝ) * ratio ^ 8
      + ((7 / 14080000000) : ℝ) * ratio ^ 7
      - ((119101 / 1464320000000) : ℝ) * ratio ^ 6
      + ((187883 / 29286400000) : ℝ) * ratio ^ 5
      + ((7197657 / 29286400000) : ℝ) * ratio ^ 4
      - ((103035863 / 1464320000) : ℝ) * ratio ^ 3
      + ((13394697 / 3328000) : ℝ) * ratio ^ 2
      - ((17051487 / 183040) : ℝ) * ratio
      + ((122911 / 160) : ℝ)

noncomputable def symmetricLargeEndpointMiddle9_1 (ratio : ℝ) : ℝ :=
  ((1 / 281600000000) : ℝ) * ratio ^ 8
      - ((2423 / 7321600000000) : ℝ) * ratio ^ 7
      + ((1587 / 11264000000) : ℝ) * ratio ^ 6
      - ((951053 / 18304000000) : ℝ) * ratio ^ 5
      + ((78851451 / 14643200000) : ℝ) * ratio ^ 4
      - ((60048759 / 292864000) : ℝ) * ratio ^ 3
      + ((519607983 / 292864000) : ℝ) * ratio ^ 2
      + ((4842353 / 91520) : ℝ) * ratio
      - ((3529443 / 4160) : ℝ)

noncomputable def symmetricLargeEndpointMiddle9_2 (ratio : ℝ) : ℝ :=
  - ((9 / 3660800000000) : ℝ) * ratio ^ 8
      - ((573 / 228800000000) : ℝ) * ratio ^ 7
      + ((292593 / 366080000000) : ℝ) * ratio ^ 6
      - ((968887 / 18304000000) : ℝ) * ratio ^ 5
      - ((1229109 / 1830400000) : ℝ) * ratio ^ 4
      + ((218424199 / 1464320000) : ℝ) * ratio ^ 3
      - ((275658767 / 73216000) : ℝ) * ratio ^ 2
      + ((161274459 / 14643200) : ℝ) * ratio
      + ((474707 / 1408) : ℝ)

noncomputable def symmetricLargeEndpointMiddle9_3 (ratio : ℝ) : ℝ :=
  ((1 / 2288000000000) : ℝ) * ratio ^ 8
      + ((59 / 45760000000) : ℝ) * ratio ^ 7
      - ((6367 / 11440000000) : ℝ) * ratio ^ 6
      + ((2228953 / 36608000000) : ℝ) * ratio ^ 5
      - ((7909779 / 3660800000) : ℝ) * ratio ^ 4
      - ((505099 / 732160000) : ℝ) * ratio ^ 3
      + ((88807903 / 73216000) : ℝ) * ratio ^ 2
      - ((9837 / 800) : ℝ) * ratio
      - ((324491 / 5720) : ℝ)

noncomputable def symmetricLargeEndpointMiddle9_4 (ratio : ℝ) : ℝ :=
  - ((3 / 20800000000) : ℝ) * ratio ^ 7
      + ((1957 / 18304000000) : ℝ) * ratio ^ 6
      - ((2417 / 146432000) : ℝ) * ratio ^ 5
      + ((25213 / 28600000) : ℝ) * ratio ^ 4
      - ((2791957 / 183040000) : ℝ) * ratio ^ 3
      - ((570409 / 9152000) : ℝ) * ratio ^ 2
      + ((2328319 / 915200) : ℝ) * ratio
      + ((4827 / 1430) : ℝ)

noncomputable def symmetricLargeEndpointMiddle9_5 (ratio : ℝ) : ℝ :=
  - ((123 / 22880000000) : ℝ) * ratio ^ 6
      + ((151 / 104000000) : ℝ) * ratio ^ 5
      - ((100371 / 915200000) : ℝ) * ratio ^ 4
      + ((16729 / 5720000) : ℝ) * ratio ^ 3
      - ((41997 / 2288000) : ℝ) * ratio ^ 2
      - ((17987 / 114400) : ℝ) * ratio

noncomputable def symmetricLargeEndpointMiddle9_6 (ratio : ℝ) : ℝ :=
  - ((1 / 35750000) : ℝ) * ratio ^ 5
      + ((77 / 20800000) : ℝ) * ratio ^ 4
      - ((3239 / 22880000) : ℝ) * ratio ^ 3
      + ((233 / 143000) : ℝ) * ratio ^ 2

noncomputable def symmetricLargeEndpointMiddle10_0 (ratio : ℝ) : ℝ :=
  - ((171 / 25625600000000) : ℝ) * ratio ^ 8
      + ((49 / 33280000000) : ℝ) * ratio ^ 7
      - ((114533 / 630784000000) : ℝ) * ratio ^ 6
      + ((2352687 / 205004800000) : ℝ) * ratio ^ 5
      + ((3678373 / 10250240000) : ℝ) * ratio ^ 4
      - ((18344421 / 205004800) : ℝ) * ratio ^ 3
      + ((32921439 / 7321600) : ℝ) * ratio ^ 2
      - ((59398489 / 640640) : ℝ) * ratio
      + ((4012357 / 5824) : ℝ)

noncomputable def symmetricLargeEndpointMiddle10_1 (ratio : ℝ) : ℝ :=
  ((179 / 10250240000000) : ℝ) * ratio ^ 8
      - ((331 / 232960000000) : ℝ) * ratio ^ 7
      + ((3321 / 9318400000) : ℝ) * ratio ^ 6
      - ((38529539 / 410009600000) : ℝ) * ratio ^ 5
      + ((80969043 / 10250240000) : ℝ) * ratio ^ 4
      - ((1017036001 / 4100096000) : ℝ) * ratio ^ 3
      + ((288593161 / 205004800) : ℝ) * ratio ^ 2
      + ((20280361 / 320320) : ℝ) * ratio
      - ((26674811 / 32032) : ℝ)

noncomputable def symmetricLargeEndpointMiddle10_2 (ratio : ℝ) : ℝ :=
  - ((3093 / 205004800000000) : ℝ) * ratio ^ 8
      - ((229 / 33280000000) : ℝ) * ratio ^ 7
      + ((311369 / 186368000000) : ℝ) * ratio ^ 6
      - ((392871 / 5125120000) : ℝ) * ratio ^ 5
      - ((6568633 / 2928640000) : ℝ) * ratio ^ 4
      + ((933084983 / 4100096000) : ℝ) * ratio ^ 3
      - ((286477097 / 63078400) : ℝ) * ratio ^ 2
      + ((71320317 / 10250240) : ℝ) * ratio
      + ((6694591 / 18304) : ℝ)

noncomputable def symmetricLargeEndpointMiddle10_3 (ratio : ℝ) : ℝ :=
  ((61 / 12812800000000) : ℝ) * ratio ^ 8
      + ((6859 / 1281280000000) : ℝ) * ratio ^ 7
      - ((61489 / 39424000000) : ℝ) * ratio ^ 6
      + ((1597303 / 12812800000) : ℝ) * ratio ^ 5
      - ((5954329 / 1863680000) : ℝ) * ratio ^ 4
      - ((21329839 / 1025024000) : ℝ) * ratio ^ 3
      + ((369565373 / 205004800) : ℝ) * ratio ^ 2
      - ((321977 / 22880) : ℝ) * ratio
      - ((78809 / 1144) : ℝ)

noncomputable def symmetricLargeEndpointMiddle10_4 (ratio : ℝ) : ℝ :=
  - ((3 / 6406400000000) : ℝ) * ratio ^ 8
      - ((1497 / 1281280000000) : ℝ) * ratio ^ 7
      + ((112839 / 256256000000) : ℝ) * ratio ^ 6
      - ((210261 / 4659200000) : ℝ) * ratio ^ 5
      + ((5059 / 2867200) : ℝ) * ratio ^ 4
      - ((22488199 / 1025024000) : ℝ) * ratio ^ 3
      - ((2030729 / 12812800) : ℝ) * ratio ^ 2
      + ((319359 / 91520) : ℝ) * ratio
      + ((1335 / 286) : ℝ)

noncomputable def symmetricLargeEndpointMiddle10_5 (ratio : ℝ) : ℝ :=
  ((1 / 14560000000) : ℝ) * ratio ^ 7
      - ((423 / 9856000000) : ℝ) * ratio ^ 6
      + ((149841 / 25625600000) : ℝ) * ratio ^ 5
      - ((753971 / 2562560000) : ℝ) * ratio ^ 4
      + ((92471 / 16016000) : ℝ) * ratio ^ 3
      - ((80237 / 3203200) : ℝ) * ratio ^ 2
      - ((2947 / 11440) : ℝ) * ratio

noncomputable def symmetricLargeEndpointMiddle10_6 (ratio : ℝ) : ℝ :=
  ((123 / 128128000000) : ℝ) * ratio ^ 6
      - ((51 / 232960000) : ℝ) * ratio ^ 5
      + ((37673 / 2562560000) : ℝ) * ratio ^ 4
      - ((433 / 1144000) : ℝ) * ratio ^ 3
      + ((10531 / 3203200) : ℝ) * ratio ^ 2

noncomputable def symmetricLargeEndpointMiddle11_0 (ratio : ℝ) : ℝ :=
  - ((17 / 798720000000) : ℝ) * ratio ^ 8
      + ((5027 / 1397760000000) : ℝ) * ratio ^ 7
      - ((57089 / 159744000000) : ℝ) * ratio ^ 6
      + ((201261 / 10649600000) : ℝ) * ratio ^ 5
      + ((1812037 / 3727360000) : ℝ) * ratio ^ 4
      - ((60953731 / 559104000) : ℝ) * ratio ^ 3
      + ((22800077 / 4659200) : ℝ) * ratio ^ 2
      - ((63622973 / 698880) : ℝ) * ratio
      + ((3585643 / 5824) : ℝ)

noncomputable def symmetricLargeEndpointMiddle11_1 (ratio : ℝ) : ℝ :=
  ((6869 / 111820800000000) : ℝ) * ratio ^ 8
      - ((15359 / 3440640000000) : ℝ) * ratio ^ 7
      + ((3469513 / 4472832000000) : ℝ) * ratio ^ 6
      - ((34701307 / 223641600000) : ℝ) * ratio ^ 5
      + ((162476357 / 14909440000) : ℝ) * ratio ^ 4
      - ((107300503 / 372736000) : ℝ) * ratio ^ 3
      + ((34811337 / 37273600) : ℝ) * ratio ^ 2
      + ((3604261 / 49920) : ℝ) * ratio
      - ((103143 / 128) : ℝ)

noncomputable def symmetricLargeEndpointMiddle11_2 (ratio : ℝ) : ℝ :=
  - ((4657 / 74547200000000) : ℝ) * ratio ^ 8
      - ((341839 / 22364160000000) : ℝ) * ratio ^ 7
      + ((6808093 / 2236416000000) : ℝ) * ratio ^ 6
      - ((14501959 / 149094400000) : ℝ) * ratio ^ 5
      - ((30427789 / 6389760000) : ℝ) * ratio ^ 4
      + ((286353703 / 894566400) : ℝ) * ratio ^ 3
      - ((1170062119 / 223641600) : ℝ) * ratio ^ 2
      + ((12075703 / 5591040) : ℝ) * ratio
      + ((13487455 / 34944) : ℝ)

noncomputable def symmetricLargeEndpointMiddle11_3 (ratio : ℝ) : ℝ :=
  ((501 / 18636800000000) : ℝ) * ratio ^ 8
      + ((11299 / 698880000000) : ℝ) * ratio ^ 7
      - ((2005231 / 559104000000) : ℝ) * ratio ^ 6
      + ((357007 / 1597440000) : ℝ) * ratio ^ 5
      - ((27012497 / 6389760000) : ℝ) * ratio ^ 4
      - ((80097949 / 1490944000) : ℝ) * ratio ^ 3
      + ((6580637 / 2662400) : ℝ) * ratio ^ 2
      - ((191999 / 12480) : ℝ) * ratio
      - ((174749 / 2184) : ℝ)

noncomputable def symmetricLargeEndpointMiddle11_4 (ratio : ℝ) : ℝ :=
  - ((17 / 3494400000000) : ℝ) * ratio ^ 8
      - ((3613 / 698880000000) : ℝ) * ratio ^ 7
      + ((1478207 / 1118208000000) : ℝ) * ratio ^ 6
      - ((754963 / 7454720000) : ℝ) * ratio ^ 5
      + ((69116407 / 22364160000) : ℝ) * ratio ^ 4
      - ((62952299 / 2236416000) : ℝ) * ratio ^ 3
      - ((174073 / 582400) : ℝ) * ratio ^ 2
      + ((223877 / 49920) : ℝ) * ratio
      + ((157 / 26) : ℝ)

noncomputable def symmetricLargeEndpointMiddle11_5 (ratio : ℝ) : ℝ :=
  ((1 / 3494400000000) : ℝ) * ratio ^ 8
      + ((17 / 29120000000) : ℝ) * ratio ^ 7
      - ((52267 / 279552000000) : ℝ) * ratio ^ 6
      + ((319539 / 18636800000) : ℝ) * ratio ^ 5
      - ((3616961 / 5591040000) : ℝ) * ratio ^ 4
      + ((232053 / 23296000) : ℝ) * ratio ^ 3
      - ((4373 / 145600) : ℝ) * ratio ^ 2
      - ((2393 / 6240) : ℝ) * ratio

noncomputable def symmetricLargeEndpointMiddle11_6 (ratio : ℝ) : ℝ :=
  - ((11 / 698880000000) : ℝ) * ratio ^ 7
      + ((1117 / 139776000000) : ℝ) * ratio ^ 6
      - ((1303 / 1397760000) : ℝ) * ratio ^ 5
      + ((1139 / 26880000) : ℝ) * ratio ^ 4
      - ((9627 / 11648000) : ℝ) * ratio ^ 3
      + ((1683 / 291200) : ℝ) * ratio ^ 2

noncomputable def symmetricLargeEndpointMiddle12_0 (ratio : ℝ) : ℝ :=
  - ((10321 / 186368000000000) : ℝ) * ratio ^ 8
      + ((71423 / 9318400000000) : ℝ) * ratio ^ 7
      - ((6561 / 10240000000) : ℝ) * ratio ^ 6
      + ((2723783 / 93184000000) : ℝ) * ratio ^ 5
      + ((89841 / 145600000) : ℝ) * ratio ^ 4
      - ((29857081 / 232960000) : ℝ) * ratio ^ 3
      + ((24267169 / 4659200) : ℝ) * ratio ^ 2
      - ((25717577 / 291200) : ℝ) * ratio
      + ((1596139 / 2912) : ℝ)

noncomputable def symmetricLargeEndpointMiddle12_1 (ratio : ℝ) : ℝ :=
  ((4613 / 26624000000000) : ℝ) * ratio ^ 8
      - ((426763 / 37273600000000) : ℝ) * ratio ^ 7
      + ((5624113 / 3727360000000) : ℝ) * ratio ^ 6
      - ((8897181 / 37273600000) : ℝ) * ratio ^ 5
      + ((38116349 / 2662400000) : ℝ) * ratio ^ 4
      - ((300964007 / 931840000) : ℝ) * ratio ^ 3
      + ((18038029 / 46592000) : ℝ) * ratio ^ 2
      + ((2310811 / 29120) : ℝ) * ratio
      - ((11208763 / 14560) : ℝ)

noncomputable def symmetricLargeEndpointMiddle12_2 (ratio : ℝ) : ℝ :=
  - ((148861 / 745472000000000) : ℝ) * ratio ^ 8
      - ((540979 / 18636800000000) : ℝ) * ratio ^ 7
      + ((37229513 / 7454720000000) : ℝ) * ratio ^ 6
      - ((5020643 / 46592000000) : ℝ) * ratio ^ 5
      - ((124481411 / 14909440000) : ℝ) * ratio ^ 4
      + ((788793861 / 1863680000) : ℝ) * ratio ^ 3
      - ((1081784187 / 186368000) : ℝ) * ratio ^ 2
      - ((1410179 / 465920) : ℝ) * ratio
      + ((23164997 / 58240) : ℝ)

noncomputable def symmetricLargeEndpointMiddle12_3 (ratio : ℝ) : ℝ :=
  ((2807 / 26624000000000) : ℝ) * ratio ^ 8
      + ((369617 / 9318400000000) : ℝ) * ratio ^ 7
      - ((333597 / 46592000000) : ℝ) * ratio ^ 6
      + ((135092059 / 372736000000) : ℝ) * ratio ^ 5
      - ((7564003 / 1490944000) : ℝ) * ratio ^ 4
      - ((186970171 / 1863680000) : ℝ) * ratio ^ 3
      + ((148389099 / 46592000) : ℝ) * ratio ^ 2
      - ((90621 / 5600) : ℝ) * ratio
      - ((325841 / 3640) : ℝ)

noncomputable def symmetricLargeEndpointMiddle12_4 (ratio : ℝ) : ℝ :=
  - ((2463 / 93184000000000) : ℝ) * ratio ^ 8
      - ((308103 / 18636800000000) : ℝ) * ratio ^ 7
      + ((601509 / 186368000000) : ℝ) * ratio ^ 6
      - ((1050701 / 5324800000) : ℝ) * ratio ^ 5
      + ((364837013 / 74547200000) : ℝ) * ratio ^ 4
      - ((30394963 / 931840000) : ℝ) * ratio ^ 3
      - ((200437 / 416000) : ℝ) * ratio ^ 2
      + ((795797 / 145600) : ℝ) * ratio
      + ((6729 / 910) : ℝ)

noncomputable def symmetricLargeEndpointMiddle12_5 (ratio : ℝ) : ℝ :=
  ((33 / 11648000000000) : ℝ) * ratio ^ 8
      + ((447 / 166400000000) : ℝ) * ratio ^ 7
      - ((109511 / 186368000000) : ℝ) * ratio ^ 6
      + ((3804553 / 93184000000) : ℝ) * ratio ^ 5
      - ((5744073 / 4659200000) : ℝ) * ratio ^ 4
      + ((451747 / 29120000) : ℝ) * ratio ^ 3
      - ((23103 / 728000) : ℝ) * ratio ^ 2
      - ((55 / 104) : ℝ) * ratio

noncomputable def symmetricLargeEndpointMiddle12_6 (ratio : ℝ) : ℝ :=
  - ((1 / 11648000000000) : ℝ) * ratio ^ 8
      - ((317 / 2329600000000) : ℝ) * ratio ^ 7
      + ((16711 / 465920000000) : ℝ) * ratio ^ 6
      - ((33253 / 11648000000) : ℝ) * ratio ^ 5
      + ((32897 / 332800000) : ℝ) * ratio ^ 4
      - ((22689 / 14560000) : ℝ) * ratio ^ 3
      + ((6653 / 728000) : ℝ) * ratio ^ 2

noncomputable def symmetricLargeEndpointMiddle13_0 (ratio : ℝ) : ℝ :=
  - ((51 / 409600000000) : ℝ) * ratio ^ 8
      + ((10567 / 716800000000) : ℝ) * ratio ^ 7
      - ((21889 / 20480000000) : ℝ) * ratio ^ 6
      + ((88173 / 2048000000) : ℝ) * ratio ^ 5
      + ((211419 / 286720000) : ℝ) * ratio ^ 4
      - ((2094881 / 14336000) : ℝ) * ratio ^ 3
      + ((9743053 / 1792000) : ℝ) * ratio ^ 2
      - ((3796647 / 44800) : ℝ) * ratio
      + ((77767 / 160) : ℝ)

noncomputable def symmetricLargeEndpointMiddle13_1 (ratio : ℝ) : ℝ :=
  ((47759 / 114688000000000) : ℝ) * ratio ^ 8
      - ((145603 / 5734400000000) : ℝ) * ratio ^ 7
      + ((3084147 / 1146880000000) : ℝ) * ratio ^ 6
      - ((621731 / 1792000000) : ℝ) * ratio ^ 5
      + ((51816439 / 2867200000) : ℝ) * ratio ^ 4
      - ((12628653 / 35840000) : ℝ) * ratio ^ 3
      - ((2828563 / 14336000) : ℝ) * ratio ^ 2
      + ((379273 / 4480) : ℝ) * ratio
      - ((1628237 / 2240) : ℝ)

noncomputable def symmetricLargeEndpointMiddle13_2 (ratio : ℝ) : ℝ :=
  - ((121451 / 229376000000000) : ℝ) * ratio ^ 8
      - ((279239 / 5734400000000) : ℝ) * ratio ^ 7
      + ((8638647 / 1146880000000) : ℝ) * ratio ^ 6
      - ((22997067 / 229376000000) : ℝ) * ratio ^ 5
      - ((2137307 / 163840000) : ℝ) * ratio ^ 4
      + ((152744883 / 286720000) : ℝ) * ratio ^ 3
      - ((89456781 / 14336000) : ℝ) * ratio ^ 2
      - ((1184387 / 143360) : ℝ) * ratio
      + ((1798061 / 4480) : ℝ)

noncomputable def symmetricLargeEndpointMiddle13_3 (ratio : ℝ) : ℝ :=
  ((14851 / 45875200000000) : ℝ) * ratio ^ 8
      + ((9613 / 114688000000) : ℝ) * ratio ^ 7
      - ((14724183 / 1146880000000) : ℝ) * ratio ^ 6
      + ((124588917 / 229376000000) : ℝ) * ratio ^ 5
      - ((248219 / 44800000) : ℝ) * ratio ^ 4
      - ((45905387 / 286720000) : ℝ) * ratio ^ 3
      + ((6995101 / 1792000) : ℝ) * ratio ^ 2
      - ((92191 / 5600) : ℝ) * ratio
      - ((27147 / 280) : ℝ)

noncomputable def symmetricLargeEndpointMiddle13_4 (ratio : ℝ) : ℝ :=
  - ((359 / 3584000000000) : ℝ) * ratio ^ 8
      - ((7837 / 183500800000) : ℝ) * ratio ^ 7
      + ((1946293 / 286720000000) : ℝ) * ratio ^ 6
      - ((7919589 / 22937600000) : ℝ) * ratio ^ 5
      + ((41043049 / 5734400000) : ℝ) * ratio ^ 4
      - ((4901047 / 143360000) : ℝ) * ratio ^ 3
      - ((313673 / 448000) : ℝ) * ratio ^ 2
      + ((285373 / 44800) : ℝ) * ratio
      + ((121 / 14) : ℝ)

noncomputable def symmetricLargeEndpointMiddle13_5 (ratio : ℝ) : ℝ :=
  ((421 / 28672000000000) : ℝ) * ratio ^ 8
      + ((363 / 40960000000) : ℝ) * ratio ^ 7
      - ((170687 / 114688000000) : ℝ) * ratio ^ 6
      + ((3835803 / 45875200000) : ℝ) * ratio ^ 5
      - ((5391 / 2560000) : ℝ) * ratio ^ 4
      + ((99787 / 4480000) : ℝ) * ratio ^ 3
      - ((649 / 22400) : ℝ) * ratio ^ 2
      - ((3833 / 5600) : ℝ) * ratio

noncomputable def symmetricLargeEndpointMiddle13_6 (ratio : ℝ) : ℝ :=
  - ((11 / 14336000000000) : ℝ) * ratio ^ 8
      - ((113 / 179200000000) : ℝ) * ratio ^ 7
      + ((6591 / 57344000000) : ℝ) * ratio ^ 6
      - ((201361 / 28672000000) : ℝ) * ratio ^ 5
      + ((35411 / 179200000) : ℝ) * ratio ^ 4
      - ((47 / 17920) : ℝ) * ratio ^ 3
      + ((743 / 56000) : ℝ) * ratio ^ 2

noncomputable def symmetricLargeEndpointMiddle14_0 (ratio : ℝ) : ℝ :=
  - ((513 / 2048000000000) : ℝ) * ratio ^ 8
      + ((2679 / 102400000000) : ℝ) * ratio ^ 7
      - ((206849 / 122880000000) : ℝ) * ratio ^ 6
      + ((1249 / 20480000) : ℝ) * ratio ^ 5
      + ((42491 / 51200000) : ℝ) * ratio ^ 4
      - ((830377 / 5120000) : ℝ) * ratio ^ 3
      + ((4283933 / 768000) : ℝ) * ratio ^ 2
      - ((96601 / 1200) : ℝ) * ratio
      + ((823987 / 1920) : ℝ)

noncomputable def symmetricLargeEndpointMiddle14_1 (ratio : ℝ) : ℝ :=
  ((7251 / 8192000000000) : ℝ) * ratio ^ 8
      - ((30971 / 614400000000) : ℝ) * ratio ^ 7
      + ((73193 / 16384000000) : ℝ) * ratio ^ 6
      - ((1478639 / 3072000000) : ℝ) * ratio ^ 5
      + ((13558103 / 614400000) : ℝ) * ratio ^ 4
      - ((23072063 / 61440000) : ℝ) * ratio ^ 3
      - ((804279 / 1024000) : ℝ) * ratio ^ 2
      + ((84563 / 960) : ℝ) * ratio
      - ((4073 / 6) : ℝ)

noncomputable def symmetricLargeEndpointMiddle14_2 (ratio : ℝ) : ℝ :=
  - ((79751 / 65536000000000) : ℝ) * ratio ^ 8
      - ((144773 / 1966080000000) : ℝ) * ratio ^ 7
      + ((6942829 / 655360000000) : ℝ) * ratio ^ 6
      - ((3292553 / 49152000000) : ℝ) * ratio ^ 5
      - ((46211981 / 2457600000) : ℝ) * ratio ^ 4
      + ((9890299 / 15360000) : ℝ) * ratio ^ 3
      - ((80233211 / 12288000) : ℝ) * ratio ^ 2
      - ((2033801 / 153600) : ℝ) * ratio
      + ((254303 / 640) : ℝ)

noncomputable def symmetricLargeEndpointMiddle14_3 (ratio : ℝ) : ℝ :=
  ((81637 / 98304000000000) : ℝ) * ratio ^ 8
      + ((1554241 / 9830400000000) : ℝ) * ratio ^ 7
      - ((1299059 / 61440000000) : ℝ) * ratio ^ 6
      + ((12508489 / 16384000000) : ℝ) * ratio ^ 5
      - ((6710033 / 1228800000) : ℝ) * ratio ^ 4
      - ((14204279 / 61440000) : ℝ) * ratio ^ 3
      + ((2819399 / 614400) : ℝ) * ratio ^ 2
      - ((13009 / 800) : ℝ) * ratio
      - ((3061 / 30) : ℝ)

noncomputable def symmetricLargeEndpointMiddle14_4 (ratio : ℝ) : ℝ :=
  - ((781 / 2621440000000) : ℝ) * ratio ^ 8
      - ((154911 / 1638400000000) : ℝ) * ratio ^ 7
      + ((78241 / 6144000000) : ℝ) * ratio ^ 6
      - ((13631623 / 24576000000) : ℝ) * ratio ^ 5
      + ((1607281 / 163840000) : ℝ) * ratio ^ 4
      - ((983297 / 30720000) : ℝ) * ratio ^ 3
      - ((36179 / 38400) : ℝ) * ratio ^ 2
      + ((22857 / 3200) : ℝ) * ratio
      + ((97 / 10) : ℝ)

noncomputable def symmetricLargeEndpointMiddle14_5 (ratio : ℝ) : ℝ :=
  ((873 / 16384000000000) : ℝ) * ratio ^ 8
      + ((230527 / 9830400000000) : ℝ) * ratio ^ 7
      - ((1055443 / 327680000000) : ℝ) * ratio ^ 6
      + ((7493669 / 49152000000) : ℝ) * ratio ^ 5
      - ((168737 / 51200000) : ℝ) * ratio ^ 4
      + ((9573 / 320000) : ℝ) * ratio ^ 3
      - ((1019 / 48000) : ℝ) * ratio ^ 2
      - ((1007 / 1200) : ℝ) * ratio

noncomputable def symmetricLargeEndpointMiddle14_6 (ratio : ℝ) : ℝ :=
  - ((181 / 49152000000000) : ℝ) * ratio ^ 8
      - ((10219 / 4915200000000) : ℝ) * ratio ^ 7
      + ((115691 / 393216000000) : ℝ) * ratio ^ 6
      - ((90403 / 6144000000) : ℝ) * ratio ^ 5
      + ((26911 / 76800000) : ℝ) * ratio ^ 4
      - ((1933 / 480000) : ℝ) * ratio ^ 3
      + ((287 / 16000) : ℝ) * ratio ^ 2

noncomputable def symmetricLargeEndpointMiddle15_0 (ratio : ℝ) : ℝ :=
  - ((189 / 409600000000) : ℝ) * ratio ^ 8
      + ((891 / 20480000000) : ℝ) * ratio ^ 7
      - ((5181 / 2048000000) : ℝ) * ratio ^ 6
      + ((68557 / 819200000) : ℝ) * ratio ^ 5
      + ((35841 / 40960000) : ℝ) * ratio ^ 4
      - ((359809 / 2048000) : ℝ) * ratio ^ 3
      + ((9013 / 1600) : ℝ) * ratio ^ 2
      - ((387771 / 5120) : ℝ) * ratio
      + ((48283 / 128) : ℝ)

noncomputable def symmetricLargeEndpointMiddle15_1 (ratio : ℝ) : ℝ :=
  ((5589 / 3276800000000) : ℝ) * ratio ^ 8
      - ((7509 / 81920000000) : ℝ) * ratio ^ 7
      + ((229503 / 32768000000) : ℝ) * ratio ^ 6
      - ((105221 / 163840000) : ℝ) * ratio ^ 5
      + ((4292443 / 163840000) : ℝ) * ratio ^ 4
      - ((1607313 / 4096000) : ℝ) * ratio ^ 3
      - ((551479 / 409600) : ℝ) * ratio ^ 2
      + ((229589 / 2560) : ℝ) * ratio
      - ((160593 / 256) : ℝ)

noncomputable def symmetricLargeEndpointMiddle15_2 (ratio : ℝ) : ℝ :=
  - ((6543 / 2621440000000) : ℝ) * ratio ^ 8
      - ((66589 / 655360000000) : ℝ) * ratio ^ 7
      + ((1839403 / 131072000000) : ℝ) * ratio ^ 6
      - ((7757 / 6553600000) : ℝ) * ratio ^ 5
      - ((2088533 / 81920000) : ℝ) * ratio ^ 4
      + ((12321487 / 16384000) : ℝ) * ratio ^ 3
      - ((5466839 / 819200) : ℝ) * ratio ^ 2
      - ((362723 / 20480) : ℝ) * ratio
      + ((12369 / 32) : ℝ)

noncomputable def symmetricLargeEndpointMiddle15_3 (ratio : ℝ) : ℝ :=
  ((24293 / 13107200000000) : ℝ) * ratio ^ 8
      + ((357339 / 1310720000000) : ℝ) * ratio ^ 7
      - ((1064419 / 32768000000) : ℝ) * ratio ^ 6
      + ((1333379 / 1310720000) : ℝ) * ratio ^ 5
      - ((772173 / 163840000) : ℝ) * ratio ^ 4
      - ((5087251 / 16384000) : ℝ) * ratio ^ 3
      + ((1066013 / 204800) : ℝ) * ratio ^ 2
      - ((10011 / 640) : ℝ) * ratio
      - ((837 / 8) : ℝ)

noncomputable def symmetricLargeEndpointMiddle15_4 (ratio : ℝ) : ℝ :=
  - ((19441 / 26214400000000) : ℝ) * ratio ^ 8
      - ((487489 / 2621440000000) : ℝ) * ratio ^ 7
      + ((178627 / 8192000000) : ℝ) * ratio ^ 6
      - ((2722323 / 3276800000) : ℝ) * ratio ^ 5
      + ((2086723 / 163840000) : ℝ) * ratio ^ 4
      - ((210487 / 8192000) : ℝ) * ratio ^ 3
      - ((3817 / 3200) : ℝ) * ratio ^ 2
      + ((9909 / 1280) : ℝ) * ratio
      + ((21 / 2) : ℝ)

noncomputable def symmetricLargeEndpointMiddle15_5 (ratio : ℝ) : ℝ :=
  ((799 / 5242880000000) : ℝ) * ratio ^ 8
      + ((34627 / 655360000000) : ℝ) * ratio ^ 7
      - ((80913 / 13107200000) : ℝ) * ratio ^ 6
      + ((1659573 / 6553600000) : ℝ) * ratio ^ 5
      - ((98259 / 20480000) : ℝ) * ratio ^ 4
      + ((9723 / 256000) : ℝ) * ratio ^ 3
      - ((7 / 800) : ℝ) * ratio ^ 2
      - ((157 / 160) : ℝ) * ratio

noncomputable def symmetricLargeEndpointMiddle15_6 (ratio : ℝ) : ℝ :=
  - ((33 / 2621440000000) : ℝ) * ratio ^ 8
      - ((14327 / 2621440000000) : ℝ) * ratio ^ 7
      + ((83719 / 131072000000) : ℝ) * ratio ^ 6
      - ((22291 / 819200000) : ℝ) * ratio ^ 5
      + ((2887 / 5120000) : ℝ) * ratio ^ 4
      - ((733 / 128000) : ℝ) * ratio ^ 3
      + ((73 / 3200) : ℝ) * ratio ^ 2

noncomputable def symmetricLargeEndpointMiddle16_0 (ratio : ℝ) : ℝ :=
  - ((81 / 102400000000) : ℝ) * ratio ^ 8
      + ((351 / 5120000000) : ℝ) * ratio ^ 7
      - ((117 / 32000000) : ℝ) * ratio ^ 6
      + ((5727 / 51200000) : ℝ) * ratio ^ 5
      + ((109 / 128000) : ℝ) * ratio ^ 4
      - ((23821 / 128000) : ℝ) * ratio ^ 3
      + ((143511 / 25600) : ℝ) * ratio ^ 2
      - ((22591 / 320) : ℝ) * ratio
      + ((5279 / 16) : ℝ)

noncomputable def symmetricLargeEndpointMiddle16_1 (ratio : ℝ) : ℝ :=
  ((621 / 204800000000) : ℝ) * ratio ^ 8
      - ((3177 / 20480000000) : ℝ) * ratio ^ 7
      + ((1071 / 102400000) : ℝ) * ratio ^ 6
      - ((16977 / 20480000) : ℝ) * ratio ^ 5
      + ((310943 / 10240000) : ℝ) * ratio ^ 4
      - ((206521 / 512000) : ℝ) * ratio ^ 3
      - ((47457 / 25600) : ℝ) * ratio ^ 2
      + ((14329 / 160) : ℝ) * ratio
      - ((9181 / 16) : ℝ)

noncomputable def symmetricLargeEndpointMiddle16_2 (ratio : ℝ) : ℝ :=
  - ((7641 / 1638400000000) : ℝ) * ratio ^ 8
      - ((2109 / 16384000000) : ℝ) * ratio ^ 7
      + ((288899 / 16384000000) : ℝ) * ratio ^ 6
      + ((8361 / 81920000) : ℝ) * ratio ^ 5
      - ((1348159 / 40960000) : ℝ) * ratio ^ 4
      + ((873189 / 1024000) : ℝ) * ratio ^ 3
      - ((684069 / 102400) : ℝ) * ratio ^ 2
      - ((27493 / 1280) : ℝ) * ratio
      + ((23671 / 64) : ℝ)

noncomputable def symmetricLargeEndpointMiddle16_3 (ratio : ℝ) : ℝ :=
  ((303 / 81920000000) : ℝ) * ratio ^ 8
      + ((17901 / 40960000000) : ℝ) * ratio ^ 7
      - ((9643 / 204800000) : ℝ) * ratio ^ 6
      + ((530579 / 409600000) : ℝ) * ratio ^ 5
      - ((66403 / 20480000) : ℝ) * ratio ^ 4
      - ((80707 / 204800) : ℝ) * ratio ^ 3
      + ((29297 / 5120) : ℝ) * ratio ^ 2
      - ((235 / 16) : ℝ) * ratio
      - ((419 / 4) : ℝ)

noncomputable def symmetricLargeEndpointMiddle16_4 (ratio : ℝ) : ℝ :=
  - ((527 / 327680000000) : ℝ) * ratio ^ 8
      - ((54529 / 163840000000) : ℝ) * ratio ^ 7
      + ((17731 / 512000000) : ℝ) * ratio ^ 6
      - ((48051 / 40960000) : ℝ) * ratio ^ 5
      + ((129329 / 8192000) : ℝ) * ratio ^ 4
      - ((7871 / 512000) : ℝ) * ratio ^ 3
      - ((2297 / 1600) : ℝ) * ratio ^ 2
      + ((651 / 80) : ℝ) * ratio
      + (11 : ℝ)

noncomputable def symmetricLargeEndpointMiddle16_5 (ratio : ℝ) : ℝ :=
  ((3 / 8192000000) : ℝ) * ratio ^ 8
      + ((1723 / 16384000000) : ℝ) * ratio ^ 7
      - ((87897 / 8192000000) : ℝ) * ratio ^ 6
      + ((159471 / 409600000) : ℝ) * ratio ^ 5
      - ((16817 / 2560000) : ℝ) * ratio ^ 4
      + ((147 / 3200) : ℝ) * ratio ^ 3
      + ((3 / 400) : ℝ) * ratio ^ 2
      - ((11 / 10) : ℝ) * ratio

noncomputable def symmetricLargeEndpointMiddle16_6 (ratio : ℝ) : ℝ :=
  - ((9 / 262144000000) : ℝ) * ratio ^ 8
      - ((399 / 32768000000) : ℝ) * ratio ^ 7
      + ((19991 / 16384000000) : ℝ) * ratio ^ 6
      - ((2329 / 51200000) : ℝ) * ratio ^ 5
      + ((1071 / 1280000) : ℝ) * ratio ^ 4
      - ((61 / 8000) : ℝ) * ratio ^ 3
      + ((11 / 400) : ℝ) * ratio ^ 2

noncomputable def symmetricLargeEndpointOuter0 (x ratio : ℝ) : ℝ :=
  - ((1 / 102400000000) : ℝ) * x ^ 12 * ratio ^ 8
      - ((1 / 5120000000) : ℝ) * x ^ 12 * ratio ^ 7
      - ((1 / 1024000000) : ℝ) * x ^ 12 * ratio ^ 6
      + ((1 / 6400000000) : ℝ) * x ^ 11 * ratio ^ 8
      + ((1 / 320000000) : ℝ) * x ^ 11 * ratio ^ 7
      + ((17 / 512000000) : ℝ) * x ^ 11 * ratio ^ 6
      + ((9 / 51200000) : ℝ) * x ^ 11 * ratio ^ 5
      - ((3 / 3200000000) : ℝ) * x ^ 10 * ratio ^ 8
      - ((7 / 320000000) : ℝ) * x ^ 10 * ratio ^ 7
      - ((393 / 1024000000) : ℝ) * x ^ 10 * ratio ^ 6
      - ((83 / 25600000) : ℝ) * x ^ 10 * ratio ^ 5
      - ((37 / 2560000) : ℝ) * x ^ 10 * ratio ^ 4
      + ((1 / 400000000) : ℝ) * x ^ 9 * ratio ^ 8
      + ((7 / 80000000) : ℝ) * x ^ 9 * ratio ^ 7
      + ((11 / 5120000) : ℝ) * x ^ 9 * ratio ^ 6
      + ((343 / 12800000) : ℝ) * x ^ 9 * ratio ^ 5
      + ((537 / 2560000) : ℝ) * x ^ 9 * ratio ^ 4
      + ((89 / 128000) : ℝ) * x ^ 9 * ratio ^ 3
      - ((1 / 400000000) : ℝ) * x ^ 8 * ratio ^ 8
      - ((1 / 5000000) : ℝ) * x ^ 8 * ratio ^ 7
      - ((429 / 64000000) : ℝ) * x ^ 8 * ratio ^ 6
      - ((39 / 320000) : ℝ) * x ^ 8 * ratio ^ 5
      - ((99 / 80000) : ℝ) * x ^ 8 * ratio ^ 4
      - ((547 / 64000) : ℝ) * x ^ 8 * ratio ^ 3
      - ((513 / 25600) : ℝ) * x ^ 8 * ratio ^ 2
      + ((1 / 5000000) : ℝ) * x ^ 7 * ratio ^ 7
      + ((49 / 4000000) : ℝ) * x ^ 7 * ratio ^ 6
      + ((63 / 200000) : ℝ) * x ^ 7 * ratio ^ 5
      + ((547 / 160000) : ℝ) * x ^ 7 * ratio ^ 4
      + ((19 / 500) : ℝ) * x ^ 7 * ratio ^ 3
      + ((669 / 3200) : ℝ) * x ^ 7 * ratio ^ 2
      + ((101 / 320) : ℝ) * x ^ 7 * ratio
      - ((11 / 1000000) : ℝ) * x ^ 6 * ratio ^ 6
      - ((93 / 200000) : ℝ) * x ^ 6 * ratio ^ 5
      - ((117 / 40000) : ℝ) * x ^ 6 * ratio ^ 4
      - ((117 / 4000) : ℝ) * x ^ 6 * ratio ^ 3
      - ((1189 / 1600) : ℝ) * x ^ 6 * ratio ^ 2
      - ((45 / 16) : ℝ) * x ^ 6 * ratio
      - ((33 / 16) : ℝ) * x ^ 6
      + ((9 / 25000) : ℝ) * x ^ 5 * ratio ^ 5
      - ((21 / 5000) : ℝ) * x ^ 5 * ratio ^ 4
      - ((311 / 1000) : ℝ) * x ^ 5 * ratio ^ 3
      - ((16 / 25) : ℝ) * x ^ 5 * ratio ^ 2
      + ((17 / 2) : ℝ) * x ^ 5 * ratio
      + (16 : ℝ) * x ^ 5
      + ((7 / 1250) : ℝ) * x ^ 4 * ratio ^ 4
      + ((247 / 250) : ℝ) * x ^ 4 * ratio ^ 3
      + ((62 / 5) : ℝ) * x ^ 4 * ratio ^ 2
      + ((77 / 5) : ℝ) * x ^ 4 * ratio
      - (44 : ℝ) * x ^ 4
      - ((108 / 125) : ℝ) * x ^ 3 * ratio ^ 3
      - ((812 / 25) : ℝ) * x ^ 3 * ratio ^ 2
      - ((908 / 5) : ℝ) * x ^ 3 * ratio
      - (88 : ℝ) * x ^ 3
      + ((672 / 25) : ℝ) * x ^ 2 * ratio ^ 2
      + (448 : ℝ) * x ^ 2 * ratio
      + (960 : ℝ) * x ^ 2
      - ((1792 / 5) : ℝ) * x * ratio
      - (2304 : ℝ) * x
      + (1792 : ℝ)

noncomputable def symmetricLargeEndpointOuter1 (x ratio : ℝ) : ℝ :=
  ((7 / 204800000000) : ℝ) * x ^ 13 * ratio ^ 8
      + ((1 / 2048000000) : ℝ) * x ^ 13 * ratio ^ 7
      + ((3 / 2048000000) : ℝ) * x ^ 13 * ratio ^ 6
      - ((49 / 102400000000) : ℝ) * x ^ 12 * ratio ^ 8
      - ((173 / 20480000000) : ℝ) * x ^ 12 * ratio ^ 7
      - ((169 / 2048000000) : ℝ) * x ^ 12 * ratio ^ 6
      - ((29 / 102400000) : ℝ) * x ^ 12 * ratio ^ 5
      + ((61 / 25600000000) : ℝ) * x ^ 11 * ratio ^ 8
      + ((669 / 10240000000) : ℝ) * x ^ 11 * ratio ^ 7
      + ((1049 / 1024000000) : ℝ) * x ^ 11 * ratio ^ 6
      + ((3 / 409600) : ℝ) * x ^ 11 * ratio ^ 5
      + ((247 / 10240000) : ℝ) * x ^ 11 * ratio ^ 4
      - ((29 / 6400000000) : ℝ) * x ^ 10 * ratio ^ 8
      - ((177 / 640000000) : ℝ) * x ^ 10 * ratio ^ 7
      - ((187 / 32000000) : ℝ) * x ^ 10 * ratio ^ 6
      - ((711 / 10240000) : ℝ) * x ^ 10 * ratio ^ 5
      - ((269 / 640000) : ℝ) * x ^ 10 * ratio ^ 4
      - ((589 / 512000) : ℝ) * x ^ 10 * ratio ^ 3
      + ((1 / 1600000000) : ℝ) * x ^ 9 * ratio ^ 8
      + ((393 / 640000000) : ℝ) * x ^ 9 * ratio ^ 7
      + ((1171 / 64000000) : ℝ) * x ^ 9 * ratio ^ 6
      + ((99 / 320000) : ℝ) * x ^ 9 * ratio ^ 5
      + ((3611 / 1280000) : ℝ) * x ^ 9 * ratio ^ 4
      + ((393 / 25600) : ℝ) * x ^ 9 * ratio ^ 3
      + ((163 / 5120) : ℝ) * x ^ 9 * ratio ^ 2
      + ((1 / 200000000) : ℝ) * x ^ 8 * ratio ^ 8
      - ((11 / 20000000) : ℝ) * x ^ 8 * ratio ^ 7
      - ((491 / 16000000) : ℝ) * x ^ 8 * ratio ^ 6
      - ((1931 / 3200000) : ℝ) * x ^ 8 * ratio ^ 5
      - ((2407 / 320000) : ℝ) * x ^ 8 * ratio ^ 4
      - ((1119 / 16000) : ℝ) * x ^ 8 * ratio ^ 3
      - ((541 / 1600) : ℝ) * x ^ 8 * ratio ^ 2
      - ((19 / 40) : ℝ) * x ^ 8 * ratio
      + ((71 / 4000000) : ℝ) * x ^ 7 * ratio ^ 6
      - ((21 / 400000) : ℝ) * x ^ 7 * ratio ^ 5
      - ((399 / 80000) : ℝ) * x ^ 7 * ratio ^ 4
      + ((27 / 8000) : ℝ) * x ^ 7 * ratio ^ 3
      + ((207 / 200) : ℝ) * x ^ 7 * ratio ^ 2
      + ((653 / 160) : ℝ) * x ^ 7 * ratio
      + ((47 / 16) : ℝ) * x ^ 7
      + ((1 / 100000) : ℝ) * x ^ 6 * ratio ^ 6
      + ((107 / 50000) : ℝ) * x ^ 6 * ratio ^ 5
      + ((1577 / 20000) : ℝ) * x ^ 6 * ratio ^ 4
      + ((1077 / 1000) : ℝ) * x ^ 6 * ratio ^ 3
      + ((1443 / 400) : ℝ) * x ^ 6 * ratio ^ 2
      - ((171 / 20) : ℝ) * x ^ 6 * ratio
      - ((83 / 4) : ℝ) * x ^ 6
      - ((8 / 3125) : ℝ) * x ^ 5 * ratio ^ 5
      - ((112 / 625) : ℝ) * x ^ 5 * ratio ^ 4
      - ((197 / 50) : ℝ) * x ^ 5 * ratio ^ 3
      - ((683 / 20) : ℝ) * x ^ 5 * ratio ^ 2
      - ((671 / 10) : ℝ) * x ^ 5 * ratio
      + (32 : ℝ) * x ^ 5
      + ((88 / 625) : ℝ) * x ^ 4 * ratio ^ 4
      + ((742 / 125) : ℝ) * x ^ 4 * ratio ^ 3
      + ((2299 / 25) : ℝ) * x ^ 4 * ratio ^ 2
      + (464 : ℝ) * x ^ 4 * ratio
      + (388 : ℝ) * x ^ 4
      - ((428 / 125) : ℝ) * x ^ 3 * ratio ^ 3
      - ((2592 / 25) : ℝ) * x ^ 3 * ratio ^ 2
      - ((5352 / 5) : ℝ) * x ^ 3 * ratio
      - (2384 : ℝ) * x ^ 3
      + ((992 / 25) : ℝ) * x ^ 2 * ratio ^ 2
      + ((4736 / 5) : ℝ) * x ^ 2 * ratio
      + (4992 : ℝ) * x ^ 2
      - ((896 / 5) : ℝ) * x * ratio
      - (3584 : ℝ) * x

noncomputable def symmetricLargeEndpointOuter2 (x ratio : ℝ) : ℝ :=
  - ((73 / 1638400000000) : ℝ) * x ^ 14 * ratio ^ 8
      - ((33 / 81920000000) : ℝ) * x ^ 14 * ratio ^ 7
      - ((9 / 16384000000) : ℝ) * x ^ 14 * ratio ^ 6
      + ((217 / 409600000000) : ℝ) * x ^ 13 * ratio ^ 8
      + ((89 / 10240000000) : ℝ) * x ^ 13 * ratio ^ 7
      + ((141 / 2048000000) : ℝ) * x ^ 13 * ratio ^ 6
      + ((9 / 81920000) : ℝ) * x ^ 13 * ratio ^ 5
      - ((821 / 409600000000) : ℝ) * x ^ 12 * ratio ^ 8
      - ((153 / 2048000000) : ℝ) * x ^ 12 * ratio ^ 7
      - ((3951 / 4096000000) : ℝ) * x ^ 12 * ratio ^ 6
      - ((579 / 102400000) : ℝ) * x ^ 12 * ratio ^ 5
      - ((387 / 40960000) : ℝ) * x ^ 12 * ratio ^ 4
      + ((73 / 51200000000) : ℝ) * x ^ 11 * ratio ^ 8
      + ((1553 / 5120000000) : ℝ) * x ^ 11 * ratio ^ 7
      + ((3017 / 512000000) : ℝ) * x ^ 11 * ratio ^ 6
      + ((1263 / 20480000) : ℝ) * x ^ 11 * ratio ^ 5
      + ((2893 / 10240000) : ℝ) * x ^ 11 * ratio ^ 4
      + ((91 / 204800) : ℝ) * x ^ 11 * ratio ^ 3
      + ((31 / 5120000000) : ℝ) * x ^ 10 * ratio ^ 8
      - ((161 / 320000000) : ℝ) * x ^ 10 * ratio ^ 7
      - ((4437 / 256000000) : ℝ) * x ^ 10 * ratio ^ 6
      - ((841 / 3200000) : ℝ) * x ^ 10 * ratio ^ 5
      - ((5663 / 2560000) : ℝ) * x ^ 10 * ratio ^ 4
      - ((4493 / 512000) : ℝ) * x ^ 10 * ratio ^ 3
      - ((1221 / 102400) : ℝ) * x ^ 10 * ratio ^ 2
      - ((13 / 1600000000) : ℝ) * x ^ 9 * ratio ^ 8
      - ((3 / 20000000) : ℝ) * x ^ 9 * ratio ^ 7
      + ((77 / 6400000) : ℝ) * x ^ 9 * ratio ^ 6
      + ((61 / 320000) : ℝ) * x ^ 9 * ratio ^ 5
      + ((707 / 160000) : ℝ) * x ^ 9 * ratio ^ 4
      + ((5383 / 128000) : ℝ) * x ^ 9 * ratio ^ 3
      + ((1033 / 6400) : ℝ) * x ^ 9 * ratio ^ 2
      + ((219 / 1280) : ℝ) * x ^ 9 * ratio
      - ((1 / 400000000) : ℝ) * x ^ 8 * ratio ^ 8
      + ((111 / 80000000) : ℝ) * x ^ 8 * ratio ^ 7
      + ((211 / 3200000) : ℝ) * x ^ 8 * ratio ^ 6
      + ((741 / 320000) : ℝ) * x ^ 8 * ratio ^ 5
      + ((877 / 32000) : ℝ) * x ^ 8 * ratio ^ 4
      + ((369 / 4000) : ℝ) * x ^ 8 * ratio ^ 3
      - ((2103 / 6400) : ℝ) * x ^ 8 * ratio ^ 2
      - ((63 / 40) : ℝ) * x ^ 8 * ratio
      - ((65 / 64) : ℝ) * x ^ 8
      - ((11 / 10000000) : ℝ) * x ^ 7 * ratio ^ 7
      - ((171 / 1000000) : ℝ) * x ^ 7 * ratio ^ 6
      - ((3403 / 400000) : ℝ) * x ^ 7 * ratio ^ 5
      - ((919 / 5000) : ℝ) * x ^ 7 * ratio ^ 4
      - ((6269 / 4000) : ℝ) * x ^ 7 * ratio ^ 3
      - ((4183 / 800) : ℝ) * x ^ 7 * ratio ^ 2
      - ((31 / 40) : ℝ) * x ^ 7 * ratio
      + ((49 / 8) : ℝ) * x ^ 7
      + ((123 / 1000000) : ℝ) * x ^ 6 * ratio ^ 6
      + ((1143 / 100000) : ℝ) * x ^ 6 * ratio ^ 5
      + ((2143 / 5000) : ℝ) * x ^ 6 * ratio ^ 4
      + ((3063 / 500) : ℝ) * x ^ 6 * ratio ^ 3
      + ((3039 / 80) : ℝ) * x ^ 6 * ratio ^ 2
      + ((823 / 10) : ℝ) * x ^ 6 * ratio
      + ((75 / 4) : ℝ) * x ^ 6
      - ((16 / 3125) : ℝ) * x ^ 5 * ratio ^ 5
      - ((1033 / 2500) : ℝ) * x ^ 5 * ratio ^ 4
      - ((1371 / 125) : ℝ) * x ^ 5 * ratio ^ 3
      - ((5463 / 50) : ℝ) * x ^ 5 * ratio ^ 2
      - ((2256 / 5) : ℝ) * x ^ 5 * ratio
      - (454 : ℝ) * x ^ 5
      + ((66 / 625) : ℝ) * x ^ 4 * ratio ^ 4
      + ((1028 / 125) : ℝ) * x ^ 4 * ratio ^ 3
      + ((3766 / 25) : ℝ) * x ^ 4 * ratio ^ 2
      + (1028 : ℝ) * x ^ 4 * ratio
      + (2144 : ℝ) * x ^ 4
      - ((136 / 125) : ℝ) * x ^ 3 * ratio ^ 3
      - ((2128 / 25) : ℝ) * x ^ 3 * ratio ^ 2
      - ((5184 / 5) : ℝ) * x ^ 3 * ratio
      - (4032 : ℝ) * x ^ 3
      + ((112 / 25) : ℝ) * x ^ 2 * ratio ^ 2
      + ((1792 / 5) : ℝ) * x ^ 2 * ratio
      + (2688 : ℝ) * x ^ 2

noncomputable def symmetricLargeEndpointOuter3 (x ratio : ℝ) : ℝ :=
  ((21 / 819200000000) : ℝ) * x ^ 15 * ratio ^ 8
      + ((9 / 81920000000) : ℝ) * x ^ 15 * ratio ^ 7
      - ((197 / 819200000000) : ℝ) * x ^ 14 * ratio ^ 8
      - ((67 / 16384000000) : ℝ) * x ^ 14 * ratio ^ 7
      - ((39 / 2048000000) : ℝ) * x ^ 14 * ratio ^ 6
      + ((191 / 409600000000) : ℝ) * x ^ 13 * ratio ^ 8
      + ((193 / 5120000000) : ℝ) * x ^ 13 * ratio ^ 7
      + ((777 / 2048000000) : ℝ) * x ^ 13 * ratio ^ 6
      + ((121 / 81920000) : ℝ) * x ^ 13 * ratio ^ 5
      + ((169 / 102400000000) : ℝ) * x ^ 12 * ratio ^ 8
      - ((623 / 5120000000) : ℝ) * x ^ 12 * ratio ^ 7
      - ((83 / 32000000) : ℝ) * x ^ 12 * ratio ^ 6
      - ((4341 / 204800000) : ℝ) * x ^ 12 * ratio ^ 5
      - ((53 / 819200) : ℝ) * x ^ 12 * ratio ^ 4
      - ((81 / 12800000000) : ℝ) * x ^ 11 * ratio ^ 8
      - ((7 / 160000000) : ℝ) * x ^ 11 * ratio ^ 7
      + ((621 / 128000000) : ℝ) * x ^ 11 * ratio ^ 6
      + ((1009 / 12800000) : ℝ) * x ^ 11 * ratio ^ 5
      + ((1277 / 2048000) : ℝ) * x ^ 11 * ratio ^ 4
      + ((1673 / 1024000) : ℝ) * x ^ 11 * ratio ^ 3
      + ((1 / 320000000) : ℝ) * x ^ 10 * ratio ^ 8
      + ((39 / 32000000) : ℝ) * x ^ 10 * ratio ^ 7
      + ((1667 / 64000000) : ℝ) * x ^ 10 * ratio ^ 6
      + ((39 / 128000) : ℝ) * x ^ 10 * ratio ^ 5
      + ((209 / 512000) : ℝ) * x ^ 10 * ratio ^ 4
      - ((853 / 128000) : ℝ) * x ^ 10 * ratio ^ 3
      - ((551 / 25600) : ℝ) * x ^ 10 * ratio ^ 2
      + ((1 / 200000000) : ℝ) * x ^ 9 * ratio ^ 8
      - ((57 / 20000000) : ℝ) * x ^ 9 * ratio ^ 7
      - ((161 / 1000000) : ℝ) * x ^ 9 * ratio ^ 6
      - ((10887 / 3200000) : ℝ) * x ^ 9 * ratio ^ 5
      - ((10131 / 320000) : ℝ) * x ^ 9 * ratio ^ 4
      - ((6731 / 64000) : ℝ) * x ^ 9 * ratio ^ 3
      - ((109 / 1280) : ℝ) * x ^ 9 * ratio ^ 2
      + ((1 / 10) : ℝ) * x ^ 9 * ratio
      + ((11 / 5000000) : ℝ) * x ^ 8 * ratio ^ 7
      + ((53 / 160000) : ℝ) * x ^ 8 * ratio ^ 6
      + ((1807 / 160000) : ℝ) * x ^ 8 * ratio ^ 5
      + ((3519 / 20000) : ℝ) * x ^ 8 * ratio ^ 4
      + ((1829 / 1600) : ℝ) * x ^ 8 * ratio ^ 3
      + ((2529 / 800) : ℝ) * x ^ 8 * ratio ^ 2
      + ((43 / 16) : ℝ) * x ^ 8 * ratio
      + ((1 / 4) : ℝ) * x ^ 8
      - ((123 / 500000) : ℝ) * x ^ 7 * ratio ^ 6
      - ((43 / 2500) : ℝ) * x ^ 7 * ratio ^ 5
      - ((859 / 2000) : ℝ) * x ^ 7 * ratio ^ 4
      - ((4669 / 1000) : ℝ) * x ^ 7 * ratio ^ 3
      - ((8529 / 400) : ℝ) * x ^ 7 * ratio ^ 2
      - ((1643 / 40) : ℝ) * x ^ 7 * ratio
      - (18 : ℝ) * x ^ 7
      + ((32 / 3125) : ℝ) * x ^ 6 * ratio ^ 5
      + ((2461 / 5000) : ℝ) * x ^ 6 * ratio ^ 4
      + ((4581 / 500) : ℝ) * x ^ 6 * ratio ^ 3
      + ((1347 / 20) : ℝ) * x ^ 6 * ratio ^ 2
      + ((1036 / 5) : ℝ) * x ^ 6 * ratio
      + (205 : ℝ) * x ^ 6
      - ((132 / 625) : ℝ) * x ^ 5 * ratio ^ 4
      - ((1012 / 125) : ℝ) * x ^ 5 * ratio ^ 3
      - ((532 / 5) : ℝ) * x ^ 5 * ratio ^ 2
      - ((2486 / 5) : ℝ) * x ^ 5 * ratio
      - (836 : ℝ) * x ^ 5
      + ((272 / 125) : ℝ) * x ^ 4 * ratio ^ 3
      + (72 : ℝ) * x ^ 4 * ratio ^ 2
      + ((2912 / 5) : ℝ) * x ^ 4 * ratio
      + (1440 : ℝ) * x ^ 4
      - ((224 / 25) : ℝ) * x ^ 3 * ratio ^ 2
      - ((1344 / 5) : ℝ) * x ^ 3 * ratio
      - (896 : ℝ) * x ^ 3

noncomputable def symmetricLargeEndpointOuter4 (x ratio : ℝ) : ℝ :=
  - ((9 / 1638400000000) : ℝ) * x ^ 16 * ratio ^ 8
      + ((9 / 327680000000) : ℝ) * x ^ 15 * ratio ^ 8
      + ((123 / 163840000000) : ℝ) * x ^ 15 * ratio ^ 7
      + ((241 / 1638400000000) : ℝ) * x ^ 14 * ratio ^ 8
      - ((133 / 20480000000) : ℝ) * x ^ 14 * ratio ^ 7
      - ((27 / 512000000) : ℝ) * x ^ 14 * ratio ^ 6
      - ((3 / 2560000000) : ℝ) * x ^ 13 * ratio ^ 8
      - ((57 / 40960000000) : ℝ) * x ^ 13 * ratio ^ 7
      + ((189 / 512000000) : ℝ) * x ^ 13 * ratio ^ 6
      + ((431 / 204800000) : ℝ) * x ^ 13 * ratio ^ 5
      + ((97 / 51200000000) : ℝ) * x ^ 12 * ratio ^ 8
      + ((2297 / 10240000000) : ℝ) * x ^ 12 * ratio ^ 7
      + ((183 / 102400000) : ℝ) * x ^ 12 * ratio ^ 6
      + ((237 / 102400000) : ℝ) * x ^ 12 * ratio ^ 5
      - ((1187 / 40960000) : ℝ) * x ^ 12 * ratio ^ 4
      + ((1 / 800000000) : ℝ) * x ^ 11 * ratio ^ 8
      - ((7 / 6400000) : ℝ) * x ^ 11 * ratio ^ 7
      - ((7537 / 256000000) : ℝ) * x ^ 11 * ratio ^ 6
      - ((1409 / 5120000) : ℝ) * x ^ 11 * ratio ^ 5
      - ((4993 / 5120000) : ℝ) * x ^ 11 * ratio ^ 4
      - ((483 / 512000) : ℝ) * x ^ 11 * ratio ^ 3
      - ((3 / 800000000) : ℝ) * x ^ 10 * ratio ^ 8
      + ((351 / 160000000) : ℝ) * x ^ 10 * ratio ^ 7
      + ((4171 / 32000000) : ℝ) * x ^ 10 * ratio ^ 6
      + ((13509 / 6400000) : ℝ) * x ^ 10 * ratio ^ 5
      + ((19429 / 1280000) : ℝ) * x ^ 10 * ratio ^ 4
      + ((1053 / 25600) : ℝ) * x ^ 10 * ratio ^ 3
      + ((69 / 1600) : ℝ) * x ^ 10 * ratio ^ 2
      - ((33 / 20000000) : ℝ) * x ^ 9 * ratio ^ 7
      - ((2023 / 8000000) : ℝ) * x ^ 9 * ratio ^ 6
      - ((11501 / 1600000) : ℝ) * x ^ 9 * ratio ^ 5
      - ((33 / 400) : ℝ) * x ^ 9 * ratio ^ 4
      - ((1329 / 3200) : ℝ) * x ^ 9 * ratio ^ 3
      - ((649 / 800) : ℝ) * x ^ 9 * ratio ^ 2
      - ((49 / 80) : ℝ) * x ^ 9 * ratio
      + ((369 / 2000000) : ℝ) * x ^ 8 * ratio ^ 6
      + ((2371 / 200000) : ℝ) * x ^ 8 * ratio ^ 5
      + ((17617 / 80000) : ℝ) * x ^ 8 * ratio ^ 4
      + ((7231 / 4000) : ℝ) * x ^ 8 * ratio ^ 3
      + ((483 / 80) : ℝ) * x ^ 8 * ratio ^ 2
      + (8 : ℝ) * x ^ 8 * ratio
      + (3 : ℝ) * x ^ 8
      - ((24 / 3125) : ℝ) * x ^ 7 * ratio ^ 5
      - ((589 / 2000) : ℝ) * x ^ 7 * ratio ^ 4
      - ((488 / 125) : ℝ) * x ^ 7 * ratio ^ 3
      - ((4313 / 200) : ℝ) * x ^ 7 * ratio ^ 2
      - ((877 / 20) : ℝ) * x ^ 7 * ratio
      - (32 : ℝ) * x ^ 7
      + ((99 / 625) : ℝ) * x ^ 6 * ratio ^ 4
      + ((511 / 125) : ℝ) * x ^ 6 * ratio ^ 3
      + ((1903 / 50) : ℝ) * x ^ 6 * ratio ^ 2
      + ((607 / 5) : ℝ) * x ^ 6 * ratio
      + (120 : ℝ) * x ^ 6
      - ((204 / 125) : ℝ) * x ^ 5 * ratio ^ 3
      - ((748 / 25) : ℝ) * x ^ 5 * ratio ^ 2
      - ((832 / 5) : ℝ) * x ^ 5 * ratio
      - (192 : ℝ) * x ^ 5
      + ((168 / 25) : ℝ) * x ^ 4 * ratio ^ 2
      + ((448 / 5) : ℝ) * x ^ 4 * ratio
      + (112 : ℝ) * x ^ 4

noncomputable def symmetricLargeEndpointOuter5 (x ratio : ℝ) : ℝ :=
  ((9 / 1638400000000) : ℝ) * x ^ 16 * ratio ^ 8
      - ((93 / 1638400000000) : ℝ) * x ^ 15 * ratio ^ 8
      - ((3 / 10240000000) : ℝ) * x ^ 15 * ratio ^ 7
      + ((67 / 409600000000) : ℝ) * x ^ 14 * ratio ^ 8
      + ((799 / 81920000000) : ℝ) * x ^ 14 * ratio ^ 7
      + ((239 / 8192000000) : ℝ) * x ^ 14 * ratio ^ 6
      + ((1 / 10240000000) : ℝ) * x ^ 13 * ratio ^ 8
      - ((239 / 2560000000) : ℝ) * x ^ 13 * ratio ^ 7
      - ((231 / 204800000) : ℝ) * x ^ 13 * ratio ^ 6
      - ((1497 / 409600000) : ℝ) * x ^ 13 * ratio ^ 5
      - ((7 / 6400000000) : ℝ) * x ^ 12 * ratio ^ 8
      + ((249 / 640000000) : ℝ) * x ^ 12 * ratio ^ 7
      + ((1137 / 102400000) : ℝ) * x ^ 12 * ratio ^ 6
      + ((3973 / 51200000) : ℝ) * x ^ 12 * ratio ^ 5
      + ((101 / 512000) : ℝ) * x ^ 12 * ratio ^ 4
      + ((1 / 800000000) : ℝ) * x ^ 11 * ratio ^ 8
      - ((3 / 4000000) : ℝ) * x ^ 11 * ratio ^ 7
      - ((2947 / 64000000) : ℝ) * x ^ 11 * ratio ^ 6
      - ((7807 / 12800000) : ℝ) * x ^ 11 * ratio ^ 5
      - ((3817 / 1280000) : ℝ) * x ^ 11 * ratio ^ 4
      - ((81 / 16000) : ℝ) * x ^ 11 * ratio ^ 3
      + ((11 / 20000000) : ℝ) * x ^ 10 * ratio ^ 7
      + ((1389 / 16000000) : ℝ) * x ^ 10 * ratio ^ 6
      + ((7153 / 3200000) : ℝ) * x ^ 10 * ratio ^ 5
      + ((5921 / 320000) : ℝ) * x ^ 10 * ratio ^ 4
      + ((127 / 2000) : ℝ) * x ^ 10 * ratio ^ 3
      + ((1 / 16) : ℝ) * x ^ 10 * ratio ^ 2
      - ((123 / 2000000) : ℝ) * x ^ 9 * ratio ^ 6
      - ((387 / 100000) : ℝ) * x ^ 9 * ratio ^ 5
      - ((919 / 16000) : ℝ) * x ^ 9 * ratio ^ 4
      - ((161 / 500) : ℝ) * x ^ 9 * ratio ^ 3
      - ((141 / 200) : ℝ) * x ^ 9 * ratio ^ 2
      - ((3 / 10) : ℝ) * x ^ 9 * ratio
      + ((8 / 3125) : ℝ) * x ^ 8 * ratio ^ 5
      + ((1759 / 20000) : ℝ) * x ^ 8 * ratio ^ 4
      + ((1647 / 2000) : ℝ) * x ^ 8 * ratio ^ 3
      + ((303 / 100) : ℝ) * x ^ 8 * ratio ^ 2
      + ((16 / 5) : ℝ) * x ^ 8 * ratio
      - ((33 / 625) : ℝ) * x ^ 7 * ratio ^ 4
      - ((529 / 500) : ℝ) * x ^ 7 * ratio ^ 3
      - ((311 / 50) : ℝ) * x ^ 7 * ratio ^ 2
      - (12 : ℝ) * x ^ 7 * ratio
      + ((68 / 125) : ℝ) * x ^ 6 * ratio ^ 3
      + ((152 / 25) : ℝ) * x ^ 6 * ratio ^ 2
      + ((96 / 5) : ℝ) * x ^ 6 * ratio
      - ((56 / 25) : ℝ) * x ^ 5 * ratio ^ 2
      - ((56 / 5) : ℝ) * x ^ 5 * ratio

noncomputable def symmetricLargeEndpointOuter6 (x ratio : ℝ) : ℝ :=
  - ((9 / 6553600000000) : ℝ) * x ^ 16 * ratio ^ 8
      + ((3 / 163840000000) : ℝ) * x ^ 15 * ratio ^ 8
      - ((159 / 163840000000) : ℝ) * x ^ 15 * ratio ^ 7
      - ((37 / 409600000000) : ℝ) * x ^ 14 * ratio ^ 8
      + ((469 / 40960000000) : ℝ) * x ^ 14 * ratio ^ 7
      + ((2039 / 16384000000) : ℝ) * x ^ 14 * ratio ^ 6
      + ((1 / 5120000000) : ℝ) * x ^ 13 * ratio ^ 8
      - ((1 / 20000000) : ℝ) * x ^ 13 * ratio ^ 7
      - ((733 / 512000000) : ℝ) * x ^ 13 * ratio ^ 6
      - ((61 / 10240000) : ℝ) * x ^ 13 * ratio ^ 5
      - ((1 / 6400000000) : ℝ) * x ^ 12 * ratio ^ 8
      + ((123 / 1280000000) : ℝ) * x ^ 12 * ratio ^ 7
      + ((1551 / 256000000) : ℝ) * x ^ 12 * ratio ^ 6
      + ((427 / 6400000) : ℝ) * x ^ 12 * ratio ^ 5
      + ((179 / 1280000) : ℝ) * x ^ 12 * ratio ^ 4
      - ((11 / 160000000) : ℝ) * x ^ 11 * ratio ^ 7
      - ((359 / 32000000) : ℝ) * x ^ 11 * ratio ^ 6
      - ((437 / 1600000) : ℝ) * x ^ 11 * ratio ^ 5
      - ((49 / 32000) : ℝ) * x ^ 11 * ratio ^ 4
      - ((13 / 8000) : ℝ) * x ^ 11 * ratio ^ 3
      + ((123 / 16000000) : ℝ) * x ^ 10 * ratio ^ 6
      + ((779 / 1600000) : ℝ) * x ^ 10 * ratio ^ 5
      + ((389 / 64000) : ℝ) * x ^ 10 * ratio ^ 4
      + ((7 / 400) : ℝ) * x ^ 10 * ratio ^ 3
      + ((3 / 400) : ℝ) * x ^ 10 * ratio ^ 2
      - ((1 / 3125) : ℝ) * x ^ 9 * ratio ^ 5
      - ((209 / 20000) : ℝ) * x ^ 9 * ratio ^ 4
      - ((27 / 400) : ℝ) * x ^ 9 * ratio ^ 3
      - ((2 / 25) : ℝ) * x ^ 9 * ratio ^ 2
      + ((33 / 5000) : ℝ) * x ^ 8 * ratio ^ 4
      + ((14 / 125) : ℝ) * x ^ 8 * ratio ^ 3
      + ((3 / 10) : ℝ) * x ^ 8 * ratio ^ 2
      - ((17 / 250) : ℝ) * x ^ 7 * ratio ^ 3
      - ((12 / 25) : ℝ) * x ^ 7 * ratio ^ 2
      + ((7 / 25) : ℝ) * x ^ 6 * ratio ^ 2

noncomputable def symmetricLargeEndpointCore
    (x ratio survivingWeight : ℝ) : ℝ :=
  
symmetricLargeEndpointOuter6 x ratio * survivingWeight ^ 6    + symmetricLargeEndpointOuter5 x ratio * survivingWeight ^ 5    + symmetricLargeEndpointOuter4 x ratio * survivingWeight ^ 4    + symmetricLargeEndpointOuter3 x ratio * survivingWeight ^ 3    + symmetricLargeEndpointOuter2 x ratio * survivingWeight ^ 2    + symmetricLargeEndpointOuter1 x ratio * survivingWeight    + symmetricLargeEndpointOuter0 x ratio

end Gtz
