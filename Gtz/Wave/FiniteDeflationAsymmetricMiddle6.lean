/-
# Signed asymmetric power slice 6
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

@[simp] private theorem finiteCollarFinTwentyOne_middle_6
    {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 : α) :
    finiteCollarFinTwentyOne a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 6 = a6 := by rfl


def asymmetricLargeEndpointMiddleCoeff6 :
    Fin 11 -> Fin 5 -> Fin 5 -> Fin 7 -> ℚ :=
  fun ratio alpha beta e => finiteCollarFinEleven
    (finiteCollarFinFive
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((228902764544000000000 / 969)) ((558482194432000000000 / 969)) ((-279241097216000000000 / 969)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((558482194432000000000 / 969)) ((-558482194432000000000 / 323)) ((1116964388864000000000 / 969)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((-279241097216000000000 / 969)) ((1116964388864000000000 / 969)) ((-1116964388864000000000 / 969)) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((65634402304000000000 / 323)) ((871727104000000000 / 17)) ((-316276604928000000000 / 323)) ((124409348096000000000 / 323)) (0) (0) (0))
                  (finiteCollarFinSeven ((131145957376000000000 / 323)) ((-646026428416000000000 / 323)) ((1016287723520000000000 / 323)) ((-497637392384000000000 / 323)) (0) (0) (0))
                  (finiteCollarFinSeven ((-67457908736000000000 / 323)) ((394240983040000000000 / 323)) ((-767469027328000000000 / 323)) ((497637392384000000000 / 323)) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((51691237376000000000 / 969)) ((-95415500800000000000 / 969)) ((-227711221760000000000 / 969)) ((169703374848000000000 / 323)) ((-55273586688000000000 / 323)) (0) (0))
                  (finiteCollarFinSeven ((5308448768000000000 / 57)) ((-36564729856000000000 / 57)) ((522935009280000000000 / 323)) ((-568266326016000000000 / 323)) ((221094346752000000000 / 323)) (0) (0))
                  (finiteCollarFinSeven ((-47382200320000000000 / 969)) ((21588082688000000000 / 57)) ((-1065223979008000000000 / 969)) ((457719152640000000000 / 323)) ((-221094346752000000000 / 323)) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((4750868480000000000 / 969)) ((-6188826624000000000 / 323)) ((-624689152000000000 / 969)) ((26881687552000000000 / 323)) ((-100264312832000000000 / 969)) ((27988590592000000000 / 969)) (0))
                  (finiteCollarFinSeven ((2571206656000000000 / 323)) ((-1342373888000000000 / 19)) ((239561474048000000000 / 969)) ((-137179693056000000000 / 323)) ((115026690048000000000 / 323)) ((-111954362368000000000 / 969)) (0))
                  (finiteCollarFinSeven ((-240517120000000000 / 57)) ((39679164416000000000 / 969)) ((-153938296832000000000 / 969)) ((298433118208000000000 / 969)) ((-289102888960000000000 / 969)) ((111954362368000000000 / 969)) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((2375680000000000 / 19)) ((-240582656000000000 / 323)) ((322174976000000000 / 323)) ((2015363072000000000 / 969)) ((-389021696000000000 / 57)) ((306184192000000000 / 51)) ((-1427111936000000000 / 969)))
                  (finiteCollarFinSeven ((195297280000000000 / 969)) ((-2125463552000000000 / 969)) ((3182428160000000000 / 323)) ((-7536640000000000000 / 323)) ((29690429440000000000 / 969)) ((-6805258240000000000 / 323)) ((5708447744000000000 / 969)))
                  (finiteCollarFinSeven ((-103088128000000000 / 969)) ((402915328000000000 / 323)) ((-5903220736000000000 / 969)) ((5123342336000000000 / 323)) ((-7500464128000000000 / 323)) ((17561550848000000000 / 969)) ((-5708447744000000000 / 969)))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))))
    (finiteCollarFinFive
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((-3559902412800000000 / 323)) ((-29055909888000000000 / 323)) ((12440934809600000000 / 323)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((-1555116851200000000 / 19)) ((80866076262400000000 / 323)) ((-55984206643200000000 / 323)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((18661402214400000000 / 323)) ((-71535375155200000000 / 323)) ((68425141452800000000 / 323)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((-3110233702400000000 / 323)) ((12440934809600000000 / 323)) ((-12440934809600000000 / 323)) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((-2911988940800000000 / 323)) ((-13462644326400000000 / 323)) ((42839336550400000000 / 323)) ((-14804333363200000000 / 323)) (0) (0) (0))
                  (finiteCollarFinSeven ((-16525721600000000000 / 323)) ((82343172505600000000 / 323)) ((-131877031116800000000 / 323)) ((66587145011200000000 / 323)) (0) (0) (0))
                  (finiteCollarFinSeven ((11816720793600000000 / 323)) ((-67562903961600000000 / 323)) ((128522308812800000000 / 323)) ((-81326768128000000000 / 323)) (0) (0) (0))
                  (finiteCollarFinSeven ((-103782809600000000 / 17)) ((11572399308800000000 / 323)) ((-22627116646400000000 / 323)) ((14739623116800000000 / 323)) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((-662598451200000000 / 323)) ((-1274439270400000000 / 323)) ((13439100518400000000 / 323)) ((-19334653542400000000 / 323)) ((5636122214400000000 / 323)) (0) (0))
                  (finiteCollarFinSeven ((-9691037696000000000 / 969)) ((22433877196800000000 / 323)) ((-57300969062400000000 / 323)) ((190142611456000000000 / 969)) ((-25343347916800000000 / 323)) (0) (0))
                  (finiteCollarFinSeven ((6983158988800000000 / 969)) ((-53459196313600000000 / 969)) ((153241216614400000000 / 969)) ((-64974172979200000000 / 323)) ((30941066035200000000 / 323)) (0) (0))
                  (finiteCollarFinSeven ((-388733337600000000 / 323)) ((3031171072000000000 / 323)) ((-8859313766400000000 / 323)) ((11502669004800000000 / 323)) ((-5597718118400000000 / 323)) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((-8427929600000000 / 57)) ((48948838400000000 / 969)) ((1070333952000000000 / 323)) ((-3143290060800000000 / 323)) ((9066407526400000000 / 969)) ((-2299736883200000000 / 969)) (0))
                  (finiteCollarFinSeven ((-38882508800000000 / 57)) ((5910023372800000000 / 969)) ((-6962413568000000000 / 323)) ((36365926400000000000 / 969)) ((-31057353113600000000 / 969)) ((3446879027200000000 / 323)) (0))
                  (finiteCollarFinSeven ((476800614400000000 / 969)) ((-4600417484800000000 / 969)) ((5912343347200000000 / 323)) ((-34156734054400000000 / 969)) ((32851886080000000000 / 969)) ((-12624016179200000000 / 969)) (0))
                  (finiteCollarFinSeven ((-79639347200000000 / 969)) ((779616256000000000 / 969)) ((-179516211200000000 / 57)) ((5971011174400000000 / 969)) ((-5839310028800000000 / 969)) ((2283379097600000000 / 969)) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((-819200000000000 / 323)) ((1848115200000000 / 323)) ((18848153600000000 / 323)) ((-95420416000000000 / 323)) ((168925593600000000 / 323)) ((-124361113600000000 / 323)) ((28101836800000000 / 323)))
                  (finiteCollarFinSeven ((-3945267200000000 / 323)) ((129892352000000000 / 969)) ((-589404569600000000 / 969)) ((1413270732800000000 / 969)) ((-99195289600000000 / 51)) ((1321625190400000000 / 969)) ((-379165081600000000 / 969)))
                  (finiteCollarFinSeven ((8480358400000000 / 969)) ((-33082572800000000 / 323)) ((483708108800000000 / 969)) ((-1256613478400000000 / 969)) ((611739238400000000 / 323)) ((-1428579942400000000 / 969)) ((154350387200000000 / 323)))
                  (finiteCollarFinSeven ((-471859200000000 / 323)) ((16777216000000000 / 969)) ((-82837504000000000 / 969)) ((218103808000000000 / 969)) ((-322961408000000000 / 969)) ((13421772800000000 / 51)) ((-83886080000000000 / 969)))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))))
    (finiteCollarFinFive
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((-2505768960000000 / 19)) ((1625975685120000000 / 323)) ((-623362703360000000 / 323)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((1449396797440000000 / 323)) ((-4599992811520000000 / 323)) ((3356337111040000000 / 323)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((-1354204446720000000 / 323)) ((5060606033920000000 / 323)) ((-284135260160000000 / 19)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((368490577920000000 / 323)) ((-1520023633920000000 / 323)) ((92122644480000000 / 19)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((-23030661120000000 / 323)) ((92122644480000000 / 323)) ((-92122644480000000 / 323)) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((-26789478400000000 / 969)) ((2724175216640000000 / 969)) ((-2012627927040000000 / 323)) ((634840678400000000 / 323)) (0) (0) (0))
                  (finiteCollarFinSeven ((2311233863680000000 / 969)) ((-3936546652160000000 / 323)) ((1026703360000000000 / 51)) ((-10273580646400000000 / 969)) (0) (0) (0))
                  (finiteCollarFinSeven ((-2179833528320000000 / 969)) ((12294634864640000000 / 969)) ((-23271931904000000000 / 969)) ((14774519726080000000 / 969)) (0) (0) (0))
                  (finiteCollarFinSeven ((593820712960000000 / 969)) ((-210198200320000000 / 57)) ((421286379520000000 / 57)) ((-4780824985600000000 / 969)) (0) (0) (0))
                  (finiteCollarFinSeven ((-36905943040000000 / 969)) ((217595248640000000 / 969)) ((-427509678080000000 / 969)) ((279885905920000000 / 969)) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((-563937280000000 / 969)) ((425261793280000000 / 969)) ((-594272583680000000 / 323)) ((2162069340160000000 / 969)) ((-583706869760000000 / 969)) (0) (0))
                  (finiteCollarFinSeven ((360230420480000000 / 969)) ((-2552802181120000000 / 969)) ((2225229004800000000 / 323)) ((-7598621327360000000 / 969)) ((3153188618240000000 / 969)) (0) (0))
                  (finiteCollarFinSeven ((-341182054400000000 / 969)) ((2593710407680000000 / 969)) ((-7417169182720000000 / 969)) ((9455371550720000000 / 969)) ((-4532988805120000000 / 969)) (0) (0))
                  (finiteCollarFinSeven ((92941844480000000 / 969)) ((-247116595200000000 / 323)) ((2216451112960000000 / 969)) ((-173161840640000000 / 57)) ((1465426903040000000 / 969)) (0) (0))
                  (finiteCollarFinSeven ((-5763235840000000 / 969)) ((2663383040000000 / 57)) ((-133357895680000000 / 969)) ((3061841920000000 / 17)) ((-28542238720000000 / 323)) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((-7208960000000 / 323)) ((6832128000000000 / 323)) ((-127426887680000000 / 969)) ((92901212160000000 / 323)) ((-4702863360000000 / 19)) ((3355443200000000 / 57)) (0))
                  (finiteCollarFinSeven ((17400463360000000 / 969)) ((-52811530240000000 / 323)) ((190505287680000000 / 323)) ((-1018764984320000000 / 969)) ((15697182720000000 / 17)) ((-5410652160000000 / 17)) (0))
                  (finiteCollarFinSeven ((-16445603840000000 / 969)) ((490209280000000 / 3)) ((-610879406080000000 / 969)) ((1180570746880000000 / 969)) ((-1142884925440000000 / 969)) ((443379875840000000 / 969)) (0))
                  (finiteCollarFinSeven ((4473487360000000 / 969)) ((-14923857920000000 / 323)) ((179185909760000000 / 969)) ((-21086863360000000 / 57)) ((119495720960000000 / 323)) ((-143361310720000000 / 969)) (0))
                  (finiteCollarFinSeven ((-277872640000000 / 969)) ((2747269120000000 / 969)) ((-10863247360000000 / 969)) ((21474836480000000 / 969)) ((-21223178240000000 / 969)) ((8388608000000000 / 969)) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((-655360000000 / 323)) ((68157440000000 / 323)) ((-542638080000000 / 323)) ((1719664640000000 / 323)) ((-136314880000000 / 17)) ((1761607680000000 / 323)) ((-377487360000000 / 323)))
                  (finiteCollarFinSeven ((55050240000000 / 323)) ((-1845493760000000 / 969)) ((2846883840000000 / 323)) ((-20929576960000000 / 969)) ((28605153280000000 / 969)) ((-6878658560000000 / 323)) ((6123683840000000 / 969)))
                  (finiteCollarFinSeven ((-154664960000000 / 969)) ((1814036480000000 / 969)) ((-8876195840000000 / 969)) ((23194501120000000 / 969)) ((-34141634560000000 / 969)) ((26843545600000000 / 969)) ((-2936012800000000 / 323)))
                  (finiteCollarFinSeven ((41943040000000 / 969)) ((-508559360000000 / 969)) ((2569011200000000 / 969)) ((-2306867200000000 / 323)) ((10485760000000000 / 969)) ((-8472494080000000 / 969)) ((167772160000000 / 57)))
                  (finiteCollarFinSeven ((-2621440000000 / 969)) ((10485760000000 / 323)) ((-52428800000000 / 323)) ((419430400000000 / 969)) ((-209715200000000 / 323)) ((167772160000000 / 323)) ((-167772160000000 / 969)))))
    (finiteCollarFinFive
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((13411057664000000 / 969)) ((-126006919168000000 / 969)) ((43986649088000000 / 969)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((-114876809216000000 / 969)) ((20259536896000000 / 51)) ((-301608730624000000 / 969)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((45012549632000000 / 323)) ((-506552909824000000 / 969)) ((497528864768000000 / 969)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((-48105390080000000 / 969)) ((206415855616000000 / 969)) ((-73470050304000000 / 323)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((1749286912000000 / 323)) ((-22740729856000000 / 969)) ((24490016768000000 / 969)) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((5339545600000000 / 969)) ((-64825114624000000 / 969)) ((41117155328000000 / 323)) ((-12008030208000000 / 323)) (0) (0) (0))
                  (finiteCollarFinSeven ((-16218046464000000 / 323)) ((258210955264000000 / 969)) ((-445825417216000000 / 969)) ((82770132992000000 / 323)) (0) (0) (0))
                  (finiteCollarFinSeven ((57621446656000000 / 969)) ((-327225769984000000 / 969)) ((629142978560000000 / 969)) ((-136428388352000000 / 323)) (0) (0) (0))
                  (finiteCollarFinSeven ((-20532101120000000 / 969)) ((127584305152000000 / 969)) ((-263571374080000000 / 969)) ((181062336512000000 / 969)) (0) (0) (0))
                  (finiteCollarFinSeven ((43909120000000 / 19)) ((-13999800320000000 / 969)) ((29085925376000000 / 969)) ((-20087570432000000 / 969)) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((192217088000000 / 323)) ((-2774073344000000 / 323)) ((9334947840000000 / 323)) ((-613679104000000 / 19)) ((2642411520000000 / 323)) (0) (0))
                  (finiteCollarFinSeven ((-1791164416000000 / 323)) ((13086752768000000 / 323)) ((-35415916544000000 / 323)) ((41950380032000000 / 323)) ((-18272485376000000 / 323)) (0) (0))
                  (finiteCollarFinSeven ((2123956224000000 / 323)) ((-16296574976000000 / 323)) ((47245950976000000 / 323)) ((-61349560320000000 / 323)) ((30104616960000000 / 323)) (0) (0))
                  (finiteCollarFinSeven ((-755892224000000 / 323)) ((6206259200000000 / 323)) ((-19081461760000000 / 323)) ((1370488832000000 / 17)) ((-700448768000000 / 17)) (0) (0))
                  (finiteCollarFinSeven ((4849664000000 / 19)) ((-680001536000000 / 323)) ((2099773440000000 / 323)) ((-2877292544000000 / 323)) ((1476395008000000 / 323)) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((15204352000000 / 969)) ((-244842496000000 / 969)) ((1156579328000000 / 969)) ((-2279604224000000 / 969)) ((1858076672000000 / 969)) ((-419430400000000 / 969)) (0))
                  (finiteCollarFinSeven ((-137887744000000 / 969)) ((429916160000000 / 323)) ((-4791992320000000 / 969)) ((8829009920000000 / 969)) ((-2684354560000000 / 323)) ((2902458368000000 / 969)) (0))
                  (finiteCollarFinSeven ((162529280000000 / 969)) ((-1583349760000000 / 969)) ((2065694720000000 / 323)) ((-12184453120000000 / 969)) ((12037652480000000 / 969)) ((-83886080000000 / 17)) (0))
                  (finiteCollarFinSeven ((-57671680000000 / 969)) ((593494016000000 / 969)) ((-813694976000000 / 323)) ((5016387584000000 / 969)) ((-5150605312000000 / 969)) ((704643072000000 / 323)) (0))
                  (finiteCollarFinSeven ((2097152000000 / 323)) ((-65011712000000 / 969)) ((268435456000000 / 969)) ((-184549376000000 / 323)) ((33554432000000 / 57)) ((-234881024000000 / 969)) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))))
    (finiteCollarFinFive
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((-232433254400000 / 969)) ((1565070131200000 / 969)) ((-496812032000000 / 969)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((89130598400000 / 57)) ((-1808737894400000 / 323)) ((4664668979200000 / 969)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((-42942464000000 / 19)) ((8367682355200000 / 969)) ((-2878386995200000 / 323)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((321100185600000 / 323)) ((-1410164326400000 / 323)) ((4694304358400000 / 969)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((-44708659200000 / 323)) ((625698406400000 / 969)) ((-241270784000000 / 323)) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((-1205862400000 / 17)) ((611064217600000 / 969)) ((-1081101516800000 / 969)) ((15361638400000 / 51)) (0) (0) (0))
                  (finiteCollarFinSeven ((151669964800000 / 323)) ((-133175705600000 / 51)) ((4621638041600000 / 969)) ((-2763495833600000 / 969)) (0) (0) (0))
                  (finiteCollarFinSeven ((-220318924800000 / 323)) ((3819752652800000 / 969)) ((-2518627123200000 / 323)) ((5110051635200000 / 969)) (0) (0) (0))
                  (finiteCollarFinSeven ((290619392000000 / 969)) ((-1844785971200000 / 969)) ((3914596352000000 / 969)) ((-2773850521600000 / 969)) (0) (0) (0))
                  (finiteCollarFinSeven ((-40448819200000 / 969)) ((14090240000000 / 51)) ((-195769139200000 / 323)) ((427294720000000 / 969)) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((-1350041600000 / 323)) ((865075200000 / 19)) ((-45521305600000 / 323)) ((2569011200000 / 17)) ((-681574400000 / 19)) (0) (0))
                  (finiteCollarFinSeven ((524288000000 / 19)) ((-67606937600000 / 323)) ((190998118400000 / 323)) ((-237921894400000 / 323)) ((110100480000000 / 323)) (0) (0))
                  (finiteCollarFinSeven ((-12910592000000 / 323)) ((100873011200000 / 323)) ((-299420876800000 / 323)) ((400346316800000 / 323)) ((-203423744000000 / 323)) (0) (0))
                  (finiteCollarFinSeven ((5662310400000 / 323)) ((-47500492800000 / 323)) ((149631795200000 / 323)) ((-209715200000000 / 323)) ((110310195200000 / 323)) (0) (0))
                  (finiteCollarFinSeven ((-786432000000 / 323)) ((6815744000000 / 323)) ((-22072524800000 / 323)) ((31666995200000 / 323)) ((-16986931200000 / 323)) (0) (0)))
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
                  (finiteCollarFinSeven ((1444741120000 / 969)) ((-8602255360000 / 969)) ((2442199040000 / 969)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((-9304145920000 / 969)) ((35711221760000 / 969)) ((-34440478720000 / 969)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((16492789760000 / 969)) ((-21308375040000 / 323)) ((70120898560000 / 969)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((-8783790080000 / 969)) ((12751994880000 / 323)) ((-14653849600000 / 323)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((1380843520000 / 969)) ((-2257059840000 / 323)) ((2760376320000 / 323)) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((230686720000 / 969)) ((-1845493760000 / 969)) ((3156213760000 / 969)) ((-775946240000 / 969)) (0) (0) (0))
                  (finiteCollarFinSeven ((-1488977920000 / 969)) ((2899312640000 / 323)) ((-16965959680000 / 969)) ((650117120000 / 57)) (0) (0) (0))
                  (finiteCollarFinSeven ((880803840000 / 323)) ((-15513681920000 / 969)) ((31687966720000 / 969)) ((-440401920000 / 19)) (0) (0) (0))
                  (finiteCollarFinSeven ((-1405091840000 / 969)) ((8923381760000 / 969)) ((-377487360000 / 19)) ((14050918400000 / 969)) (0) (0) (0))
                  (finiteCollarFinSeven ((73400320000 / 323)) ((-1520435200000 / 969)) ((3481272320000 / 969)) ((-880803840000 / 323)) (0) (0) (0)))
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
                  (finiteCollarFinSeven ((-2686976000 / 969)) ((15466496000 / 969)) ((-3801088000 / 969)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((20316160000 / 969)) ((-82706432000 / 969)) ((5373952000 / 57)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((-44695552000 / 969)) ((171704320000 / 969)) ((-200409088000 / 969)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((28835840000 / 969)) ((-118882304000 / 969)) ((46399488000 / 323)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((-1703936000 / 323)) ((8126464000 / 323)) ((-30146560000 / 969)) (0) (0) (0) (0)))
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

noncomputable def asymmetricLargeEndpointMiddleValue6
    (ratio alpha beta e : ℝ) : ℝ :=
  ∑ r : Fin 11, ∑ a : Fin 5, ∑ b : Fin 5, ∑ k : Fin 7,
    ((asymmetricLargeEndpointMiddleCoeff6 r a b k : ℚ) : ℝ) *
      ratio^r.val * alpha^a.val * beta^b.val * e^k.val

theorem asymmetricLargeEndpointPowerRatio6_eq_middle
    (ratio alpha beta e : ℝ) :
    asymmetricLargeEndpointPowerRatio 6 ratio alpha beta e =
      asymmetricLargeEndpointMiddleValue6 ratio alpha beta e := by
  rw [asymmetricLargeEndpointPowerRatio,
    asymmetricLargeEndpointMiddleValue6]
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
    asymmetricLargeEndpointBernsteinSlice6,
    asymmetricLargeEndpointMiddleCoeff6]
  <;> ring

end Gtz
