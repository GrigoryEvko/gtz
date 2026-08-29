/-
# Signed asymmetric power slice 4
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

@[simp] private theorem finiteCollarFinTwentyOne_middle_4
    {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 : α) :
    finiteCollarFinTwentyOne a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 4 = a4 := by rfl


def asymmetricLargeEndpointMiddleCoeff4 :
    Fin 11 -> Fin 5 -> Fin 5 -> Fin 7 -> ℚ :=
  fun ratio alpha beta e => finiteCollarFinEleven
    (finiteCollarFinFive
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((330532126720000000000 / 969)) ((249787580416000000000 / 323)) ((-124893790208000000000 / 323)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((249787580416000000000 / 323)) ((-749362741248000000000 / 323)) ((499575160832000000000 / 323)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((-124893790208000000000 / 323)) ((499575160832000000000 / 323)) ((-499575160832000000000 / 323)) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((58148782080000000000 / 323)) ((8637120512000000000 / 323)) ((-283966963712000000000 / 323)) ((112508010496000000000 / 323)) (0) (0) (0))
                  (finiteCollarFinSeven ((347765473280000000000 / 969)) ((-1724284665856000000000 / 969)) ((910851833856000000000 / 323)) ((-450032041984000000000 / 323)) (0) (0) (0))
                  (finiteCollarFinSeven ((-58950942720000000000 / 323)) ((348311781376000000000 / 323)) ((-685835812864000000000 / 323)) ((450032041984000000000 / 323)) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((25408569344000000000 / 969)) ((-16290676736000000000 / 323)) ((-119101456384000000000 / 969)) ((92056584192000000000 / 323)) ((-30349983744000000000 / 323)) (0) (0))
                  (finiteCollarFinSeven ((146800640000000000 / 3)) ((-109760741376000000000 / 323)) ((839137624064000000000 / 969)) ((-307526369280000000000 / 323)) ((121399934976000000000 / 323)) (0) (0))
                  (finiteCollarFinSeven ((-24280825856000000000 / 969)) ((191193153536000000000 / 969)) ((-564452655104000000000 / 969)) ((246826401792000000000 / 323)) ((-121399934976000000000 / 323)) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((1077936128000000000 / 969)) ((-4282384384000000000 / 969)) ((-721420288000000000 / 969)) ((21726494720000000000 / 969)) ((-27447525376000000000 / 969)) ((7784628224000000000 / 969)) (0))
                  (finiteCollarFinSeven ((2009071616000000000 / 969)) ((-5997854720000000000 / 323)) ((63635980288000000000 / 969)) ((-110696071168000000000 / 969)) ((31406948352000000000 / 323)) ((-31138512896000000000 / 969)) (0))
                  (finiteCollarFinSeven ((-1023410176000000000 / 969)) ((10133438464000000000 / 969)) ((-40131100672000000000 / 969)) ((79456894976000000000 / 969)) ((-78651588608000000000 / 969)) ((31138512896000000000 / 969)) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((8388608000000000 / 969)) ((-16777216000000000 / 323)) ((58720256000000000 / 969)) ((67108864000000000 / 323)) ((-201326592000000000 / 323)) ((536870912000000000 / 969)) ((-134217728000000000 / 969)))
                  (finiteCollarFinSeven ((16777216000000000 / 969)) ((-184549376000000000 / 969)) ((838860800000000000 / 969)) ((-671088640000000000 / 323)) ((2684354560000000000 / 969)) ((-1879048192000000000 / 969)) ((536870912000000000 / 969)))
                  (finiteCollarFinSeven ((-8388608000000000 / 969)) ((33554432000000000 / 323)) ((-167772160000000000 / 323)) ((1342177280000000000 / 969)) ((-671088640000000000 / 323)) ((536870912000000000 / 323)) ((-536870912000000000 / 969)))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))))
    (finiteCollarFinFive
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((-3631428403200000000 / 323)) ((-79378461491200000000 / 969)) ((11250801049600000000 / 323)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((-1406350131200000000 / 19)) ((73130206822400000000 / 323)) ((-50628604723200000000 / 323)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((16876201574400000000 / 323)) ((-64692106035200000000 / 323)) ((61879405772800000000 / 323)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((-2812700262400000000 / 323)) ((11250801049600000000 / 323)) ((-11250801049600000000 / 323)) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((-4679165542400000000 / 969)) ((-20901684838400000000 / 969)) ((23386600243200000000 / 323)) ((-8110106214400000000 / 323)) (0) (0) (0))
                  (finiteCollarFinSeven ((-8822089318400000000 / 323)) ((132923785216000000000 / 969)) ((-214713132646400000000 / 969)) ((36487089356800000000 / 323)) (0) (0) (0))
                  (finiteCollarFinSeven ((18801806540800000000 / 969)) ((-108616535244800000000 / 969)) ((69632157286400000000 / 323)) ((-44580418355200000000 / 323)) (0) (0) (0))
                  (finiteCollarFinSeven ((-1045220556800000000 / 323)) ((6204214476800000000 / 323)) ((-12274211225600000000 / 323)) ((8093328998400000000 / 323)) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((-157915545600000000 / 323)) ((-344352358400000000 / 323)) ((3576902451200000000 / 323)) ((-5293211648000000000 / 323)) ((1560281088000000000 / 323)) (0) (0))
                  (finiteCollarFinSeven ((-849346560000000000 / 323)) ((5963461427200000000 / 323)) ((-15416583782400000000 / 323)) ((1016699289600000000 / 19)) ((-7019587174400000000 / 323)) (0) (0))
                  (finiteCollarFinSeven ((603560345600000000 / 323)) ((-4692587315200000000 / 323)) ((13671753318400000000 / 323)) ((-17689896550400000000 / 323)) ((8576512819200000000 / 323)) (0) (0))
                  (finiteCollarFinSeven ((-100663296000000000 / 323)) ((46976204800000000 / 19)) ((-2375653785600000000 / 323)) ((3140694835200000000 / 323)) ((-1556925644800000000 / 323)) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((-3355443200000000 / 323)) ((-3355443200000000 / 969)) ((288568115200000000 / 969)) ((-281857228800000000 / 323)) ((832149913600000000 / 969)) ((-214748364800000000 / 969)) (0))
                  (finiteCollarFinSeven ((-3355443200000000 / 57)) ((516738252800000000 / 969)) ((-617401548800000000 / 323)) ((3274912563200000000 / 969)) ((-2845415833600000000 / 969)) ((322122547200000000 / 323)) (0))
                  (finiteCollarFinSeven ((13421772800000000 / 323)) ((-395942297600000000 / 969)) ((1556925644800000000 / 969)) ((-53687091200000000 / 17)) ((3006477107200000000 / 969)) ((-1181116006400000000 / 969)) (0))
                  (finiteCollarFinSeven ((-6710886400000000 / 969)) ((67108864000000000 / 969)) ((-268435456000000000 / 969)) ((536870912000000000 / 969)) ((-536870912000000000 / 969)) ((214748364800000000 / 969)) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))))
    (finiteCollarFinFive
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((-16289628160000000 / 323)) ((901838274560000000 / 323)) ((-1025549271040000000 / 969)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((2388823900160000000 / 969)) ((-7582546657280000000 / 969)) ((5533922754560000000 / 969)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((-744866447360000000 / 323)) ((8341296250880000000 / 969)) ((-7961921454080000000 / 969)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((202333224960000000 / 323)) ((-834624552960000000 / 323)) ((50583306240000000 / 19)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((-12645826560000000 / 323)) ((50583306240000000 / 323)) ((-50583306240000000 / 323)) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((-7277117440000000 / 969)) ((242913116160000000 / 323)) ((-1668703846400000000 / 969)) ((526804582400000000 / 969)) (0) (0) (0))
                  (finiteCollarFinSeven ((622371799040000000 / 969)) ((-3207552040960000000 / 969)) ((1782830858240000000 / 323)) ((-167436615680000000 / 57)) (0) (0) (0))
                  (finiteCollarFinSeven ((-194741534720000000 / 323)) ((3330025717760000000 / 969)) ((-2123827773440000000 / 323)) ((1364658749440000000 / 323)) (0) (0) (0))
                  (finiteCollarFinSeven ((52890173440000000 / 323)) ((-966283755520000000 / 969)) ((1960585461760000000 / 969)) ((-1325400064000000000 / 969)) (0) (0) (0))
                  (finiteCollarFinSeven ((-9898557440000000 / 969)) ((59055800320000000 / 969)) ((-117440512000000000 / 969)) ((77846282240000000 / 969)) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((-125829120000000 / 323)) ((12582912000000000 / 323)) ((-53351546880000000 / 323)) ((66437775360000000 / 323)) ((-18119393280000000 / 323)) (0) (0))
                  (finiteCollarFinSeven ((10569646080000000 / 323)) ((-75833016320000000 / 323)) ((200991047680000000 / 323)) ((-232196669440000000 / 323)) ((97978941440000000 / 323)) (0) (0))
                  (finiteCollarFinSeven ((-9898557440000000 / 323)) ((4026531840000000 / 17)) ((-13086228480000000 / 19)) ((288568115200000000 / 323)) ((-140928614400000000 / 323)) (0) (0))
                  (finiteCollarFinSeven ((2684354560000000 / 323)) ((-21810380800000000 / 323)) ((66437775360000000 / 323)) ((-89925877760000000 / 323)) ((2684354560000000 / 19)) (0) (0))
                  (finiteCollarFinSeven ((-167772160000000 / 323)) ((1342177280000000 / 323)) ((-4026531840000000 / 323)) ((5368709120000000 / 323)) ((-2684354560000000 / 323)) (0) (0)))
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
                  (finiteCollarFinSeven ((3593469952000000 / 969)) ((-11815354368000000 / 323)) ((4062183424000000 / 323)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((-31977373696000000 / 969)) ((107210604544000000 / 969)) ((-28026339328000000 / 323)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((37658558464000000 / 969)) ((-47009759232000000 / 323)) ((138571415552000000 / 969)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((-13379829760000000 / 969)) ((57411633152000000 / 969)) ((-20434649088000000 / 323)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((486539264000000 / 323)) ((-6325010432000000 / 969)) ((6811549696000000 / 969)) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((486539264000000 / 969)) ((-1962934272000000 / 323)) ((11509170176000000 / 969)) ((-3355443200000000 / 969)) (0) (0) (0))
                  (finiteCollarFinSeven ((-4412407808000000 / 969)) ((23622320128000000 / 969)) ((-41204842496000000 / 969)) ((23219666944000000 / 969)) (0) (0) (0))
                  (finiteCollarFinSeven ((5200936960000000 / 969)) ((-29863444480000000 / 969)) ((58049167360000000 / 969)) ((-671088640000000 / 17)) (0) (0) (0))
                  (finiteCollarFinSeven ((-1845493760000000 / 969)) ((11609833472000000 / 969)) ((-24293408768000000 / 969)) ((5637144576000000 / 323)) (0) (0) (0))
                  (finiteCollarFinSeven ((67108864000000 / 323)) ((-67108864000000 / 51)) ((2684354560000000 / 969)) ((-1879048192000000 / 969)) (0) (0) (0)))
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
                  (finiteCollarFinSeven ((-21600665600000 / 969)) ((148897792000000 / 969)) ((-2726297600000 / 57)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((8388608000000 / 57)) ((-511285657600000 / 969)) ((146800640000000 / 323)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((-206569472000000 / 969)) ((262563430400000 / 323)) ((-813694976000000 / 969)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((30198988800000 / 323)) ((-132540006400000 / 323)) ((441240780800000 / 969)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((-4194304000000 / 323)) ((58720256000000 / 969)) ((-22649241600000 / 323)) (0) (0) (0) (0)))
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

noncomputable def asymmetricLargeEndpointMiddleValue4
    (ratio alpha beta e : ℝ) : ℝ :=
  ∑ r : Fin 11, ∑ a : Fin 5, ∑ b : Fin 5, ∑ k : Fin 7,
    ((asymmetricLargeEndpointMiddleCoeff4 r a b k : ℚ) : ℝ) *
      ratio^r.val * alpha^a.val * beta^b.val * e^k.val

theorem asymmetricLargeEndpointPowerRatio4_eq_middle
    (ratio alpha beta e : ℝ) :
    asymmetricLargeEndpointPowerRatio 4 ratio alpha beta e =
      asymmetricLargeEndpointMiddleValue4 ratio alpha beta e := by
  rw [asymmetricLargeEndpointPowerRatio,
    asymmetricLargeEndpointMiddleValue4]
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
    asymmetricLargeEndpointBernsteinSlice4,
    asymmetricLargeEndpointMiddleCoeff4]
  <;> ring

end Gtz
