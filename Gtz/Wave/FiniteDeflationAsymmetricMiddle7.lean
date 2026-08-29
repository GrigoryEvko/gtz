/-
# Signed asymmetric power slice 7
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

@[simp] private theorem finiteCollarFinTwentyOne_middle_7
    {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 : α) :
    finiteCollarFinTwentyOne a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 7 = a7 := by rfl


def asymmetricLargeEndpointMiddleCoeff7 :
    Fin 11 -> Fin 5 -> Fin 5 -> Fin 7 -> ℚ :=
  fun ratio alpha beta e => finiteCollarFinEleven
    (finiteCollarFinFive
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((188930392064000000000 / 969)) ((479727583232000000000 / 969)) ((-239863791616000000000 / 969)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((479727583232000000000 / 969)) ((-479727583232000000000 / 323)) ((959455166464000000000 / 969)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((-239863791616000000000 / 969)) ((959455166464000000000 / 969)) ((-959455166464000000000 / 969)) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((198093234176000000000 / 969)) ((1188749312000000000 / 19)) ((-949057257472000000000 / 969)) ((371868172288000000000 / 969)) (0) (0) (0))
                  (finiteCollarFinSeven ((396895363072000000000 / 969)) ((-1948168896512000000000 / 969)) ((3052492685312000000000 / 969)) ((-1487472689152000000000 / 969)) (0) (0) (0))
                  (finiteCollarFinSeven ((-205320912896000000000 / 969)) ((397717274624000000000 / 323)) ((-769585446912000000000 / 323)) ((1487472689152000000000 / 969)) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((64933242880000000000 / 969)) ((-6900588544000000000 / 57)) ((-277549121536000000000 / 969)) ((202949197824000000000 / 323)) ((-3862953984000000000 / 19)) (0) (0))
                  (finiteCollarFinSeven ((109754310656000000000 / 969)) ((-752856481792000000000 / 969)) ((630123200512000000000 / 323)) ((-680456355840000000000 / 323)) ((15451815936000000000 / 19)) (0) (0))
                  (finiteCollarFinSeven ((-58377371648000000000 / 969)) ((448335773696000000000 / 969)) ((-75872075776000000000 / 57)) ((549115920384000000000 / 323)) ((-15451815936000000000 / 19)) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((7756920832000000000 / 969)) ((-30028877824000000000 / 969)) ((661798912000000000 / 969)) ((121002328064000000000 / 969)) ((-149149319168000000000 / 969)) ((41279291392000000000 / 969)) (0))
                  (finiteCollarFinSeven ((11768209408000000000 / 969)) ((-104018345984000000000 / 969)) ((19056852992000000000 / 51)) ((-205990920192000000000 / 323)) ((171346231296000000000 / 323)) ((-165117165568000000000 / 969)) (0))
                  (finiteCollarFinSeven ((-6372327424000000000 / 969)) ((3221553152000000000 / 51)) ((-234960846848000000000 / 969)) ((450523037696000000000 / 969)) ((-431480111104000000000 / 969)) ((165117165568000000000 / 969)) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((91631616000000000 / 323)) ((-542523392000000000 / 323)) ((759611392000000000 / 323)) ((3790438400000000000 / 969)) ((-13112508416000000000 / 969)) ((11469586432000000000 / 969)) ((-2785017856000000000 / 969)))
                  (finiteCollarFinSeven ((132915200000000000 / 323)) ((-4321017856000000000 / 969)) ((19305791488000000000 / 969)) ((-45422870528000000000 / 969)) ((59179925504000000000 / 969)) ((-40308310016000000000 / 969)) ((11140071424000000000 / 969)))
                  (finiteCollarFinSeven ((-216891392000000000 / 969)) ((2513764352000000000 / 969)) ((-4043571200000000000 / 323)) ((10399252480000000000 / 323)) ((-45096632320000000000 / 969)) ((11579424768000000000 / 323)) ((-11140071424000000000 / 969)))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))))
    (finiteCollarFinFive
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((-3313388748800000000 / 323)) ((-86538739712000000000 / 969)) ((37186817228800000000 / 969)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((-4648352153600000000 / 57)) ((241714311987200000000 / 969)) ((-55780225843200000000 / 323)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((18593408614400000000 / 323)) ((-213824199065600000000 / 969)) ((204527494758400000000 / 969)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((-9296704307200000000 / 969)) ((37186817228800000000 / 969)) ((-37186817228800000000 / 969)) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((-3498828185600000000 / 323)) ((-16484313497600000000 / 323)) ((3003560755200000000 / 19)) ((-17611033804800000000 / 323)) (0) (0) (0))
                  (finiteCollarFinSeven ((-19933392076800000000 / 323)) ((98902106112000000000 / 323)) ((-157670726041600000000 / 323)) ((79200164249600000000 / 323)) (0) (0) (0))
                  (finiteCollarFinSeven ((14300431155200000000 / 323)) ((-81323447091200000000 / 323)) ((153801280716800000000 / 323)) ((-96712222310400000000 / 323)) (0) (0) (0))
                  (finiteCollarFinSeven ((-2386958745600000000 / 323)) ((13925849497600000000 / 323)) ((-27059893043200000000 / 323)) ((1030121062400000000 / 19)) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((-3163478220800000000 / 969)) ((-5743101952000000000 / 969)) ((20286785126400000000 / 323)) ((-28761173196800000000 / 323)) ((8333721600000000000 / 323)) (0) (0))
                  (finiteCollarFinSeven ((-4908487884800000000 / 323)) ((5352172748800000000 / 51)) ((-13584179200000000000 / 51)) ((283431613235200000000 / 969)) ((-37462815539200000000 / 323)) (0) (0))
                  (finiteCollarFinSeven ((10688014745600000000 / 969)) ((-27056834969600000000 / 323)) ((230704232857600000000 / 969)) ((-96936191590400000000 / 323)) ((2406245990400000000 / 17)) (0) (0))
                  (finiteCollarFinSeven ((-1786010009600000000 / 969)) ((726479667200000000 / 51)) ((-39972228300800000000 / 969)) ((17134623129600000000 / 323)) ((-8255858278400000000 / 323)) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((-321524940800000000 / 969)) ((190851481600000000 / 969)) ((6424150016000000000 / 969)) ((-6292376780800000000 / 323)) ((5975821516800000000 / 323)) ((-4505455820800000000 / 969)) (0))
                  (finiteCollarFinSeven ((-1349191270400000000 / 969)) ((705096908800000000 / 57)) ((-42061437337600000000 / 969)) ((24214267494400000000 / 323)) ((-61470893670400000000 / 969)) ((6749945856000000000 / 323)) (0))
                  (finiteCollarFinSeven ((984553062400000000 / 969)) ((-9408457932800000000 / 969)) ((11969347584000000000 / 323)) ((-22804293222400000000 / 323)) ((65061335859200000000 / 969)) ((-24705866137600000000 / 969)) (0))
                  (finiteCollarFinSeven ((-54873292800000000 / 323)) ((1594150092800000000 / 969)) ((-6171027046400000000 / 969)) ((234042163200000000 / 19)) ((-11535489433600000000 / 969)) ((4456028569600000000 / 969)) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((-2937651200000000 / 323)) ((23748608000000000 / 969)) ((3139174400000000 / 19)) (-884736000000000) ((79717990400000000 / 51)) ((-367263744000000000 / 323)) ((4823449600000000 / 19)))
                  (finiteCollarFinSeven ((-12178227200000000 / 323)) ((132687462400000000 / 323)) ((-597347532800000000 / 323)) ((1419916083200000000 / 323)) ((-1875378176000000000 / 323)) ((1300863385600000000 / 323)) ((-19398656000000000 / 17)))
                  (finiteCollarFinSeven ((26597785600000000 / 969)) ((-102622822400000000 / 323)) ((29084876800000000 / 19)) ((-3807602278400000000 / 969)) ((1830577766400000000 / 323)) ((-1406507417600000000 / 323)) ((449734246400000000 / 323)))
                  (finiteCollarFinSeven ((-4446617600000000 / 969)) ((2739404800000000 / 51)) ((-84580761600000000 / 323)) ((34707865600000000 / 51)) ((-963588915200000000 / 969)) ((250190233600000000 / 323)) ((-81159782400000000 / 323)))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))))
    (finiteCollarFinFive
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((-58525777920000000 / 323)) ((1921738014720000000 / 323)) ((-741093212160000000 / 323)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((1721539952640000000 / 323)) ((-5463305093120000000 / 323)) ((3985725194240000000 / 323)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((-1607483064320000000 / 323)) ((6010556907520000000 / 323)) ((-5736931000320000000 / 323)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((25753026560000000 / 19)) ((-106231234560000000 / 19)) ((109450362880000000 / 19)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((-1609564160000000 / 19)) ((6438256640000000 / 19)) ((-6438256640000000 / 19)) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((-40646656000000000 / 969)) ((4099973365760000000 / 969)) ((-2978915696640000000 / 323)) ((939094507520000000 / 323)) (0) (0) (0))
                  (finiteCollarFinSeven ((204017008640000000 / 57)) ((-5880362024960000000 / 323)) ((1705501491200000000 / 57)) ((-15184164290560000000 / 969)) (0) (0) (0))
                  (finiteCollarFinSeven ((-3278857502720000000 / 969)) ((18392272732160000000 / 969)) ((-34615691509760000000 / 969)) ((21834713006080000000 / 969)) (0) (0) (0))
                  (finiteCollarFinSeven ((894582538240000000 / 969)) ((-5350005309440000000 / 969)) ((10653351280640000000 / 969)) ((-7063341629440000000 / 969)) (0) (0) (0))
                  (finiteCollarFinSeven ((-55492280320000000 / 969)) ((17114071040000000 / 51)) ((-634762035200000000 / 969)) ((412792913920000000 / 969)) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((2670960640000000 / 969)) ((856154030080000000 / 969)) ((-1188638720000000000 / 323)) ((4265338634240000000 / 969)) ((-67367075840000000 / 57)) (0) (0))
                  (finiteCollarFinSeven ((242695127040000000 / 323)) ((-269846609920000000 / 51)) ((13313221099520000000 / 969)) ((-791290511360000000 / 51)) ((6183249510400000000 / 969)) (0) (0))
                  (finiteCollarFinSeven ((-693622128640000000 / 969)) ((1742790492160000000 / 323)) ((-14821433999360000000 / 969)) ((18721026211840000000 / 969)) ((-8886266101760000000 / 969)) (0) (0))
                  (finiteCollarFinSeven ((11140382720000000 / 57)) ((-1496355635200000000 / 969)) ((4430297497600000000 / 969)) ((-5825323335680000000 / 969)) ((2870117662720000000 / 969)) (0) (0))
                  (finiteCollarFinSeven ((-11695882240000000 / 969)) ((91030159360000000 / 969)) ((-265545318400000000 / 969)) ((114695864320000000 / 323)) ((-55700357120000000 / 323)) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((524861440000000 / 969)) ((20288061440000000 / 323)) ((-128281804800000000 / 323)) ((43920588800000000 / 51)) ((-708346511360000000 / 969)) ((55623024640000000 / 323)) (0))
                  (finiteCollarFinSeven ((3135324160000000 / 57)) ((-481684520960000000 / 969)) ((1723342192640000000 / 969)) ((-1014764011520000000 / 323)) ((155700428800000000 / 57)) ((-902047989760000000 / 969)) (0))
                  (finiteCollarFinSeven ((-2991718400000000 / 57)) ((484547624960000000 / 969)) ((-1849450823680000000 / 969)) ((3534722170880000000 / 969)) ((-1127447265280000000 / 323)) ((432044769280000000 / 323)) (0))
                  (finiteCollarFinSeven ((13878231040000000 / 969)) ((-137273016320000000 / 969)) ((542863523840000000 / 969)) ((-21037056000000000 / 19)) ((1059675176960000000 / 969)) ((-418434252800000000 / 969)) (0))
                  (finiteCollarFinSeven ((-856555520000000 / 969)) ((2790522880000000 / 323)) ((-10905190400000000 / 323)) ((63900221440000000 / 969)) ((-20793262080000000 / 323)) ((8115978240000000 / 323)) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((5079040000000 / 969)) ((390430720000000 / 323)) ((-9804513280000000 / 969)) ((31132221440000000 / 969)) ((-15469117440000000 / 323)) ((31108628480000000 / 969)) ((-6579814400000000 / 969)))
                  (finiteCollarFinSeven ((1023508480000000 / 969)) ((-11336744960000000 / 969)) ((17325096960000000 / 323)) ((-126099128320000000 / 969)) ((170485350400000000 / 969)) ((-40511733760000000 / 323)) ((35588669440000000 / 969)))
                  (finiteCollarFinSeven ((-17039360000000 / 17)) ((661913600000000 / 57)) ((-18125946880000000 / 323)) ((46766489600000000 / 323)) ((-203832688640000000 / 969)) ((52701429760000000 / 323)) ((-17049845760000000 / 323)))
                  (finiteCollarFinSeven ((88145920000000 / 323)) ((-166461440000000 / 51)) ((15757475840000000 / 969)) ((-41859153920000000 / 969)) ((62531829760000000 / 969)) ((-2621440000000000 / 51)) ((16525557760000000 / 969)))
                  (finiteCollarFinSeven ((-16384000000000 / 969)) ((193986560000000 / 969)) ((-956825600000000 / 969)) ((838860800000000 / 323)) ((-3722444800000000 / 969)) ((2936012800000000 / 969)) ((-964689920000000 / 969)))))
    (finiteCollarFinFive
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((20153360384000000 / 969)) ((-10867687424000000 / 57)) ((65004781568000000 / 969)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((-169356148736000000 / 969)) ((567316578304000000 / 969)) ((-444308783104000000 / 969)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((66296266752000000 / 323)) ((-746715480064000000 / 969)) ((733263822848000000 / 969)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((-70948782080000000 / 969)) ((304434774016000000 / 969)) ((-108358139904000000 / 323)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((2579955712000000 / 323)) ((-33539424256000000 / 969)) ((36119379968000000 / 969)) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((10606419968000000 / 969)) ((-128831670272000000 / 969)) ((80597843968000000 / 323)) ((-23555915776000000 / 323)) (0) (0) (0))
                  (finiteCollarFinSeven ((-32271091712000000 / 323)) ((511418232832000000 / 969)) ((-292743938048000000 / 323)) ((486106234880000000 / 969)) (0) (0) (0))
                  (finiteCollarFinSeven ((38309085184000000 / 323)) ((-648939413504000000 / 969)) ((1240475549696000000 / 969)) ((-801446395904000000 / 969)) (0) (0) (0))
                  (finiteCollarFinSeven ((-41039773696000000 / 969)) ((84465303552000000 / 323)) ((-519959478272000000 / 969)) ((118217834496000000 / 323)) (0) (0) (0))
                  (finiteCollarFinSeven ((235544576000000 / 51)) ((-27791507456000000 / 969)) ((57338298368000000 / 969)) ((-13104447488000000 / 323)) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((1693573120000000 / 969)) ((-8345726976000000 / 323)) ((83506307072000000 / 969)) ((-92058435584000000 / 969)) ((23203938304000000 / 969)) (0) (0))
                  (finiteCollarFinSeven ((-5410910208000000 / 323)) ((117825929216000000 / 969)) ((-18616778752000000 / 57)) ((371699384320000000 / 969)) ((-53445656576000000 / 323)) (0) (0))
                  (finiteCollarFinSeven ((19367051264000000 / 969)) ((-147247120384000000 / 969)) ((423008632832000000 / 969)) ((-544044941312000000 / 969)) ((264178499584000000 / 969)) (0) (0))
                  (finiteCollarFinSeven ((-6913392640000000 / 969)) ((18733760512000000 / 323)) ((-57012191232000000 / 323)) ((230962233344000000 / 969)) ((-38924713984000000 / 323)) (0) (0))
                  (finiteCollarFinSeven ((753827840000000 / 969)) ((-2050916352000000 / 323)) ((18798149632000000 / 969)) ((-25482231808000000 / 969)) ((760741888000000 / 57)) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((5177344000000 / 57)) ((-28983296000000 / 19)) ((2325020672000000 / 323)) ((-13589020672000000 / 969)) ((3638296576000000 / 323)) ((-813432832000000 / 323)) (0))
                  (finiteCollarFinSeven ((-843726848000000 / 969)) ((7828766720000000 / 969)) ((-9610526720000000 / 323)) ((52605091840000000 / 969)) ((-47463792640000000 / 969)) ((331350016000000 / 19)) (0))
                  (finiteCollarFinSeven ((52871168000000 / 51)) ((-3224764416000000 / 323)) ((37431672832000000 / 969)) ((-72739717120000000 / 969)) ((23664001024000000 / 323)) ((-27835498496000000 / 969)) (0))
                  (finiteCollarFinSeven ((-357859328000000 / 969)) ((3637116928000000 / 969)) ((-4923850752000000 / 323)) ((29967253504000000 / 969)) ((-30369382400000000 / 969)) ((241172480000000 / 19)) (0))
                  (finiteCollarFinSeven ((13008896000000 / 323)) ((-398000128000000 / 969)) ((1621753856000000 / 969)) ((-1100218368000000 / 323)) ((3355443200000000 / 969)) ((-1363148800000000 / 969)) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((950272000000 / 969)) ((-5734400000000 / 323)) ((102891520000000 / 969)) ((-95682560000000 / 323)) ((7864320000000 / 19)) ((-15204352000000 / 57)) ((52428800000000 / 969)))
                  (finiteCollarFinSeven ((-8617984000000 / 969)) ((97845248000000 / 969)) ((-24248320000000 / 51)) ((1150812160000000 / 969)) ((-1606942720000000 / 969)) ((1188036608000000 / 969)) ((-362807296000000 / 969)))
                  (finiteCollarFinSeven ((10158080000000 / 969)) ((-119275520000000 / 969)) ((30801920000000 / 51)) ((-1536163840000000 / 969)) ((2275409920000000 / 969)) ((-1803550720000000 / 969)) ((10485760000000 / 17)))
                  (finiteCollarFinSeven ((-3604480000000 / 969)) ((44302336000000 / 969)) ((-226754560000000 / 969)) ((618659840000000 / 969)) ((-948961280000000 / 969)) ((775946240000000 / 969)) ((-88080384000000 / 323)))
                  (finiteCollarFinSeven ((131072000000 / 323)) ((-4849664000000 / 969)) ((1310720000000 / 51)) ((-68157440000000 / 969)) ((104857600000000 / 969)) ((-85983232000000 / 969)) ((29360128000000 / 969)))))
    (finiteCollarFinFive
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((-456377958400000 / 969)) ((3035943731200000 / 969)) ((-973586432000000 / 969)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((2955865292800000 / 969)) ((-3526338150400000 / 323)) ((3028313702400000 / 323)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((-1422508032000000 / 323)) ((960108953600000 / 57)) ((-16834730393600000 / 969)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((626629017600000 / 323)) ((-8258532147200000 / 969)) ((3054554316800000 / 323)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((-262085017600000 / 969)) ((71906099200000 / 57)) ((-1413873664000000 / 969)) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((-203350016000000 / 969)) ((1806593638400000 / 969)) ((-3155672268800000 / 969)) ((284637593600000 / 323)) (0) (0) (0))
                  (finiteCollarFinSeven ((449902182400000 / 323)) ((-7471842918400000 / 969)) ((798117068800000 / 57)) ((-8055183769600000 / 969)) (0) (0) (0))
                  (finiteCollarFinSeven ((-655371878400000 / 323)) ((11294461952000000 / 969)) ((-22208580812800000 / 969)) ((261531238400000 / 17)) (0) (0) (0))
                  (finiteCollarFinSeven ((288909721600000 / 323)) ((-5465671270400000 / 969)) ((11517961830400000 / 969)) ((-8100282368000000 / 969)) (0) (0) (0))
                  (finiteCollarFinSeven ((-120886067200000 / 969)) ((794224230400000 / 969)) ((-1729154252800000 / 969)) ((416061849600000 / 323)) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((-8016691200000 / 323)) ((88005017600000 / 323)) ((-269665894400000 / 323)) ((285150412800000 / 323)) ((-67410329600000 / 323)) (0) (0))
                  (finiteCollarFinSeven ((53611724800000 / 323)) ((-404027801600000 / 323)) ((1132580044800000 / 323)) ((-1397935308800000 / 323)) ((639985254400000 / 323)) (0) (0))
                  (finiteCollarFinSeven ((-78217216000000 / 323)) ((605172531200000 / 323)) ((-1779184435200000 / 323)) ((2355029606400000 / 323)) ((-1183226265600000 / 323)) (0) (0))
                  (finiteCollarFinSeven ((34434252800000 / 323)) ((-16813260800000 / 19)) ((890765312000000 / 323)) ((-1234763776000000 / 323)) ((642121728000000 / 323)) (0) (0))
                  (finiteCollarFinSeven ((-4797235200000 / 323)) ((41094348800000 / 323)) ((-131537305600000 / 323)) ((186515456000000 / 323)) ((-98880716800000 / 323)) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((-675020800000 / 969)) ((8703180800000 / 969)) ((-37466931200000 / 969)) ((69926912000000 / 969)) ((-54604595200000 / 969)) ((681574400000 / 57)) (0))
                  (finiteCollarFinSeven ((262144000000 / 57)) ((-42716364800000 / 969)) ((3198156800000 / 19)) ((-309959065600000 / 969)) ((292972134400000 / 969)) ((-36700160000000 / 323)) (0))
                  (finiteCollarFinSeven ((-6455296000000 / 969)) ((21115699200000 / 323)) ((-250583449600000 / 969)) ((499594035200000 / 969)) ((-8808038400000 / 17)) ((203423744000000 / 969)) (0))
                  (finiteCollarFinSeven ((943718400000 / 323)) ((-576716800000 / 19)) ((122316390400000 / 969)) ((-84829798400000 / 323)) ((88290099200000 / 323)) ((-110310195200000 / 969)) (0))
                  (finiteCollarFinSeven ((-131072000000 / 323)) ((4194304000000 / 969)) ((-5950668800000 / 323)) ((12635340800000 / 323)) ((-40160460800000 / 969)) ((5662310400000 / 323)) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))))
    (finiteCollarFinFive
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((1400709120000 / 323)) ((-24823889920000 / 969)) ((7140229120000 / 969)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((-8999813120000 / 323)) ((5449318400000 / 51)) ((-99675504640000 / 969)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((15934709760000 / 323)) ((-61842391040000 / 323)) ((203323310080000 / 969)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((-25500712960000 / 969)) ((37060608000000 / 323)) ((-42584637440000 / 323)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((4021534720000 / 969)) ((-19715686400000 / 969)) ((8035368960000 / 323)) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((23756800000 / 17)) ((-3607429120000 / 323)) ((18276352000000 / 969)) ((-88473600000 / 19)) (0) (0) (0))
                  (finiteCollarFinSeven ((-8772812800000 / 969)) ((51025510400000 / 969)) ((-98912174080000 / 969)) ((63896944640000 / 969)) (0) (0) (0))
                  (finiteCollarFinSeven ((15623127040000 / 969)) ((-91145666560000 / 969)) ((185038929920000 / 969)) ((-43357962240000 / 323)) (0) (0) (0))
                  (finiteCollarFinSeven ((-8332083200000 / 969)) ((52553646080000 / 969)) ((-2207907840000 / 19)) ((27177779200000 / 323)) (0) (0) (0))
                  (finiteCollarFinSeven ((1310720000000 / 969)) ((-2993684480000 / 323)) ((6800015360000 / 323)) ((-15356395520000 / 969)) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((28835840000 / 323)) ((-288358400000 / 323)) ((855900160000 / 323)) ((-886046720000 / 323)) ((193986560000 / 323)) (0) (0))
                  (finiteCollarFinSeven ((-186122240000 / 323)) ((85852160000 / 19)) ((-4295229440000 / 323)) ((5622988800000 / 323)) ((-162529280000 / 19)) (0) (0))
                  (finiteCollarFinSeven ((330301440000 / 323)) ((-2599813120000 / 323)) ((7839416320000 / 323)) ((-10729553920000 / 323)) ((330301440000 / 19)) (0) (0))
                  (finiteCollarFinSeven ((-175636480000 / 323)) ((1466695680000 / 323)) ((-4637327360000 / 323)) ((6569328640000 / 323)) ((-3512729600000 / 323)) (0) (0))
                  (finiteCollarFinSeven ((27525120000 / 323)) ((-14417920000 / 19)) ((815267840000 / 323)) ((-1200619520000 / 323)) ((660602880000 / 323)) (0) (0)))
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
                  (finiteCollarFinSeven ((-303104000 / 19)) ((88457216000 / 969)) ((-22110208000 / 969)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((38936576000 / 323)) ((-25001984000 / 51)) ((174456832000 / 323)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((-85573632000 / 323)) ((988119040000 / 969)) ((-383942656000 / 323)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((165896192000 / 969)) ((-228540416000 / 323)) ((802816000000 / 969)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((-1736704000 / 57)) ((46989312000 / 323)) ((-10256384000 / 57)) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((-2686976000 / 969)) ((6946816000 / 323)) ((-34734080000 / 969)) ((7602176000 / 969)) (0) (0) (0))
                  (finiteCollarFinSeven ((20316160000 / 969)) ((-123338752000 / 969)) ((85590016000 / 323)) ((-10747904000 / 57)) (0) (0) (0))
                  (finiteCollarFinSeven ((-44695552000 / 969)) ((87031808000 / 323)) ((-181272576000 / 323)) ((400818176000 / 969)) (0) (0) (0))
                  (finiteCollarFinSeven ((28835840000 / 969)) ((-58851328000 / 323)) ((376963072000 / 969)) ((-92798976000 / 323)) (0) (0) (0))
                  (finiteCollarFinSeven ((-1703936000 / 323)) ((11534336000 / 323)) ((-78905344000 / 969)) ((60293120000 / 969)) (0) (0) (0)))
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
                  (finiteCollarFinSeven ((16384000 / 969)) ((-95027200 / 969)) ((6553600 / 323)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((-58982400 / 323)) ((743833600 / 969)) ((-317849600 / 323)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((26214400 / 51)) ((-1821900800 / 969)) ((2224947200 / 969)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((-399769600 / 969)) ((1471283200 / 969)) ((-1684275200 / 969)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((29491200 / 323)) ((-360448000 / 969)) ((137625600 / 323)) (0) (0) (0) (0)))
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

noncomputable def asymmetricLargeEndpointMiddleValue7
    (ratio alpha beta e : ℝ) : ℝ :=
  ∑ r : Fin 11, ∑ a : Fin 5, ∑ b : Fin 5, ∑ k : Fin 7,
    ((asymmetricLargeEndpointMiddleCoeff7 r a b k : ℚ) : ℝ) *
      ratio^r.val * alpha^a.val * beta^b.val * e^k.val

theorem asymmetricLargeEndpointPowerRatio7_eq_middle
    (ratio alpha beta e : ℝ) :
    asymmetricLargeEndpointPowerRatio 7 ratio alpha beta e =
      asymmetricLargeEndpointMiddleValue7 ratio alpha beta e := by
  rw [asymmetricLargeEndpointPowerRatio,
    asymmetricLargeEndpointMiddleValue7]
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
    asymmetricLargeEndpointBernsteinSlice7,
    asymmetricLargeEndpointMiddleCoeff7]
  <;> ring

end Gtz
