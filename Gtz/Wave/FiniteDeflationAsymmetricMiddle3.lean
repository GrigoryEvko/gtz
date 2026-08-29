/-
# Signed asymmetric power slice 3
-/
import Gtz.Wave.FiniteDeflationAsymmetricPower

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

namespace Gtz

open Polynomial

@[simp] private theorem finiteCollarFinEleven_middle_0
    {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : α) :
    finiteCollarFinEleven a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 0 = a0 := by rfl

@[simp] private theorem finiteCollarFinEleven_middle_1
    {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : α) :
    finiteCollarFinEleven a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 1 = a1 := by rfl

@[simp] private theorem finiteCollarFinEleven_middle_2
    {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : α) :
    finiteCollarFinEleven a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 2 = a2 := by rfl

@[simp] private theorem finiteCollarFinEleven_middle_3
    {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : α) :
    finiteCollarFinEleven a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 3 = a3 := by rfl

@[simp] private theorem finiteCollarFinEleven_middle_4
    {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : α) :
    finiteCollarFinEleven a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 4 = a4 := by rfl

@[simp] private theorem finiteCollarFinEleven_middle_5
    {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : α) :
    finiteCollarFinEleven a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 5 = a5 := by rfl

@[simp] private theorem finiteCollarFinEleven_middle_6
    {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : α) :
    finiteCollarFinEleven a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 6 = a6 := by rfl

@[simp] private theorem finiteCollarFinEleven_middle_7
    {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : α) :
    finiteCollarFinEleven a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 7 = a7 := by rfl

@[simp] private theorem finiteCollarFinEleven_middle_8
    {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : α) :
    finiteCollarFinEleven a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 8 = a8 := by rfl

@[simp] private theorem finiteCollarFinEleven_middle_9
    {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : α) :
    finiteCollarFinEleven a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 9 = a9 := by rfl

@[simp] private theorem finiteCollarFinEleven_middle_10
    {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : α) :
    finiteCollarFinEleven a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 10 = a10 := by rfl

@[simp] private theorem finiteCollarFinTwentyOne_middle_3
    {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 : α) :
    finiteCollarFinTwentyOne a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 3 = a3 := by rfl


def asymmetricLargeEndpointMiddleCoeff3 :
    Fin 11 -> Fin 5 -> Fin 5 -> Fin 7 -> ℚ :=
  fun ratio alpha beta e => finiteCollarFinEleven
    (finiteCollarFinFive
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((23186112512000000000 / 57)) ((50818187264000000000 / 57)) ((-25409093632000000000 / 57)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((50818187264000000000 / 57)) ((-50818187264000000000 / 19)) ((101636374528000000000 / 57)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((-25409093632000000000 / 57)) ((101636374528000000000 / 57)) ((-101636374528000000000 / 57)) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((8822718464000000000 / 57)) ((866123776000000000 / 57)) ((-43406852096000000000 / 57)) ((17255366656000000000 / 57)) (0) (0) (0))
                  (finiteCollarFinSeven ((17593008128000000000 / 57)) ((-29162995712000000000 / 19)) ((46372225024000000000 / 19)) ((-69021466624000000000 / 57)) (0) (0) (0))
                  (finiteCollarFinSeven ((-2965372928000000000 / 19)) ((52839841792000000000 / 57)) ((-104605941760000000000 / 57)) ((69021466624000000000 / 57)) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((274726912000000000 / 19)) ((-538968064000000000 / 19)) ((-1329594368000000000 / 19)) ((3137339392000000000 / 19)) ((-1040187392000000000 / 19)) (0) (0))
                  (finiteCollarFinSeven ((530579456000000000 / 19)) ((-3699376128000000000 / 19)) ((9470738432000000000 / 19)) ((-10468982784000000000 / 19)) ((4160749568000000000 / 19)) (0) (0))
                  (finiteCollarFinSeven ((-268435456000000000 / 19)) ((2130706432000000000 / 19)) ((-6341787648000000000 / 19)) ((8388608000000000000 / 19)) ((-4160749568000000000 / 19)) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((16777216000000000 / 57)) ((-67108864000000000 / 57)) ((-16777216000000000 / 57)) ((369098752000000000 / 57)) ((-469762048000000000 / 57)) ((134217728000000000 / 57)) (0))
                  (finiteCollarFinSeven ((33554432000000000 / 57)) ((-100663296000000000 / 19)) ((1073741824000000000 / 57)) ((-1879048192000000000 / 57)) ((536870912000000000 / 19)) ((-536870912000000000 / 57)) (0))
                  (finiteCollarFinSeven ((-16777216000000000 / 57)) ((167772160000000000 / 57)) ((-671088640000000000 / 57)) ((1342177280000000000 / 57)) ((-1342177280000000000 / 57)) ((536870912000000000 / 57)) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))))
    (finiteCollarFinFive
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((-195873996800000000 / 19)) ((-4071725465600000000 / 57)) ((1725536665600000000 / 57)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((-3666765414400000000 / 57)) ((11215988326400000000 / 57)) ((-2588304998400000000 / 19)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((862768332800000000 / 19)) ((-9921835827200000000 / 57)) ((9490451660800000000 / 57)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((-431384166400000000 / 57)) ((1725536665600000000 / 57)) ((-1725536665600000000 / 57)) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((-52743372800000000 / 19)) ((-231945011200000000 / 19)) ((799434342400000000 / 19)) ((-277662924800000000 / 19)) (0) (0) (0))
                  (finiteCollarFinSeven ((-298424729600000000 / 19)) ((4513071104000000000 / 57)) ((-7319060480000000000 / 57)) ((3748030054400000000 / 57)) (0) (0) (0))
                  (finiteCollarFinSeven ((633969049600000000 / 57)) ((-1226833920000000000 / 19)) ((7115217305600000000 / 57)) ((-1526726656000000000 / 19)) (0) (0) (0))
                  (finiteCollarFinSeven ((-35232153600000000 / 19)) ((630823321600000000 / 57)) ((-1254935756800000000 / 57)) ((832149913600000000 / 57)) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((-2516582400000000 / 19)) ((-5872025600000000 / 19)) ((60397977600000000 / 19)) ((-90596966400000000 / 19)) ((26843545600000000 / 19)) (0) (0))
                  (finiteCollarFinSeven ((-14260633600000000 / 19)) ((100663296000000000 / 19)) ((-261724569600000000 / 19)) ((295279001600000000 / 19)) ((-120795955200000000 / 19)) (0) (0))
                  (finiteCollarFinSeven ((10066329600000000 / 19)) ((-78852915200000000 / 19)) ((231525580800000000 / 19)) ((-301989888000000000 / 19)) ((147639500800000000 / 19)) (0) (0))
                  (finiteCollarFinSeven ((-1677721600000000 / 19)) ((13421772800000000 / 19)) ((-40265318400000000 / 19)) ((53687091200000000 / 19)) ((-26843545600000000 / 19)) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))))
    (finiteCollarFinFive
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((-440401920000000 / 19)) ((31058821120000000 / 19)) ((-35127296000000000 / 57)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((81893785600000000 / 57)) ((-86654320640000000 / 19)) ((63250104320000000 / 19)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((-76650905600000000 / 57)) ((285967646720000000 / 57)) ((-272965304320000000 / 57)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((20803747840000000 / 57)) ((-28605153280000000 / 19)) ((88415928320000000 / 57)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((-1300234240000000 / 57)) ((5200936960000000 / 57)) ((-5200936960000000 / 57)) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((-41943040000000 / 19)) ((4110417920000000 / 19)) (-503316480000000) ((3019898880000000 / 19)) (0) (0) (0))
                  (finiteCollarFinSeven ((3523215360000000 / 19)) ((-54693724160000000 / 57)) ((30534533120000000 / 19)) ((-48989470720000000 / 57)) (0) (0) (0))
                  (finiteCollarFinSeven ((-9898557440000000 / 57)) ((56706990080000000 / 57)) ((-109051904000000000 / 57)) ((23488102400000000 / 19)) (0) (0) (0))
                  (finiteCollarFinSeven ((2684354560000000 / 57)) ((-16441671680000000 / 57)) ((33554432000000000 / 57)) ((-22817013760000000 / 57)) (0) (0) (0))
                  (finiteCollarFinSeven ((-167772160000000 / 57)) ((335544320000000 / 19)) ((-671088640000000 / 19)) ((1342177280000000 / 57)) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))))
    (finiteCollarFinFive
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((60817408000000 / 57)) ((-614465536000000 / 57)) ((209715200000000 / 57)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((-551550976000000 / 57)) ((616562688000000 / 19)) ((-1451229184000000 / 57)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((650117120000000 / 57)) ((-2432696320000000 / 57)) (41943040000000) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((-230686720000000 / 57)) ((989855744000000 / 57)) ((-352321536000000 / 19)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((8388608000000 / 19)) ((-109051904000000 / 57)) ((117440512000000 / 57)) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))))
    (finiteCollarFinFive
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))))
    (finiteCollarFinFive
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))))
    (finiteCollarFinFive
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))))
    (finiteCollarFinFive
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))))
    (finiteCollarFinFive
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))))
    (finiteCollarFinFive
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))))
    (finiteCollarFinFive
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))) ratio alpha beta e

noncomputable def asymmetricLargeEndpointMiddleValue3
    (ratio alpha beta e : ℝ) : ℝ :=
  ∑ r : Fin 11, ∑ a : Fin 5, ∑ b : Fin 5, ∑ k : Fin 7,
    ((asymmetricLargeEndpointMiddleCoeff3 r a b k : ℚ) : ℝ) *
      ratio^r.val * alpha^a.val * beta^b.val * e^k.val

theorem asymmetricLargeEndpointPowerRatio3_eq_middle
    (ratio alpha beta e : ℝ) :
    asymmetricLargeEndpointPowerRatio 3 ratio alpha beta e =
      asymmetricLargeEndpointMiddleValue3 ratio alpha beta e := by
  rw [asymmetricLargeEndpointPowerRatio,
    asymmetricLargeEndpointMiddleValue3]
  simp_rw [asymmetricLargeEndpointPowerAlpha,
    asymmetricLargeEndpointPowerBeta, asymmetricLargeEndpointPowerE]
  simp_rw [finiteCollar_sum_fin_eleven, finiteCollar_sum_fin_five,
    finiteCollar_sum_fin_seven]
  norm_num (config := { maxSteps := 5000000 }) [
    bernsteinPowerTransformTen, bernsteinPowerTransformFour,
    bernsteinPowerTransformSix,
    asymmetricLargeEndpointBernsteinCoeff,
    asymmetricLargeEndpointBernsteinData,
    asymmetricLargeEndpointBernsteinSlack,
    asymmetricLargeEndpointBernsteinSlice3,
    asymmetricLargeEndpointMiddleCoeff3]
  <;> ring

end Gtz
