/-
# Signed asymmetric power slice 5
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

@[simp] private theorem finiteCollarFinTwentyOne_middle_5
    {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 : α) :
    finiteCollarFinTwentyOne a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 5 = a5 := by rfl


def asymmetricLargeEndpointMiddleCoeff5 :
    Fin 11 -> Fin 5 -> Fin 5 -> Fin 7 -> ℚ :=
  fun ratio alpha beta e => finiteCollarFinEleven
    (finiteCollarFinFive
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((91929968640000000000 / 323)) ((215990927360000000000 / 323)) ((-107995463680000000000 / 323)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((215990927360000000000 / 323)) ((-647972782080000000000 / 323)) ((431981854720000000000 / 323)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((-107995463680000000000 / 323)) ((431981854720000000000 / 323)) ((-431981854720000000000 / 323)) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((63173263360000000000 / 323)) ((12627640320000000000 / 323)) ((-18021744640000000000 / 19)) ((120958484480000000000 / 323)) (0) (0) (0))
                  (finiteCollarFinSeven ((126020648960000000000 / 323)) ((-622863646720000000000 / 323)) ((983561666560000000000 / 323)) ((-483833937920000000000 / 323)) (0) (0) (0))
                  (finiteCollarFinSeven ((-64452689920000000000 / 323)) ((378769244160000000000 / 323)) ((-741644697600000000000 / 323)) ((483833937920000000000 / 323)) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((12756008960000000000 / 323)) ((-72127774720000000000 / 969)) ((-173843087360000000000 / 969)) ((131975086080000000000 / 323)) ((-43253760000000000000 / 323)) (0) (0))
                  (finiteCollarFinSeven ((69050859520000000000 / 969)) ((-477579837440000000000 / 969)) ((403761397760000000000 / 323)) ((-23231201280000000000 / 17)) ((173015040000000000000 / 323)) (0) (0))
                  (finiteCollarFinSeven ((-1884160000000000000 / 51)) ((279598858240000000000 / 969)) ((-818568232960000000000 / 969)) ((354885304320000000000 / 323)) ((-173015040000000000000 / 323)) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((2535424000000000000 / 969)) ((-3331522560000000000 / 323)) ((-322437120000000000 / 323)) ((46873968640000000000 / 969)) ((-58756956160000000000 / 969)) ((870318080000000000 / 51)) (0))
                  (finiteCollarFinSeven ((4408606720000000000 / 969)) ((-39300628480000000000 / 969)) ((138252124160000000000 / 969)) ((-79670804480000000000 / 323)) ((67318579200000000000 / 323)) ((-3481272320000000000 / 51)) (0))
                  (finiteCollarFinSeven ((-2289827840000000000 / 969)) ((22447390720000000000 / 969)) ((-87996497920000000000 / 969)) ((172427837440000000000 / 969)) ((-168883650560000000000 / 969)) ((3481272320000000000 / 51)) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((13762560000000000 / 323)) ((-247070720000000000 / 969)) ((18350080000000000 / 57)) ((275251200000000000 / 323)) ((-152043520000000000 / 57)) ((2285895680000000000 / 969)) ((-188743680000000000 / 323)))
                  (finiteCollarFinSeven ((74055680000000000 / 969)) ((-270008320000000000 / 323)) ((3659530240000000000 / 969)) ((-8724152320000000000 / 969)) ((3848273920000000000 / 323)) ((-8011120640000000000 / 969)) ((754974720000000000 / 323)))
                  (finiteCollarFinSeven ((-38010880000000000 / 969)) ((450887680000000000 / 969)) ((-131072000000000000 / 57)) ((5872025600000000000 / 969)) ((-8703180800000000000 / 969)) ((6878658560000000000 / 969)) ((-754974720000000000 / 323)))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))))
    (finiteCollarFinFive
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((-3684827136000000000 / 323)) ((-28349366272000000000 / 323)) ((12095848448000000000 / 323)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((-1511981056000000000 / 19)) ((78623014912000000000 / 323)) ((-54431318016000000000 / 323)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((18143772672000000000 / 323)) ((-69551128576000000000 / 323)) ((66527166464000000000 / 323)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((-3023962112000000000 / 323)) ((12095848448000000000 / 323)) ((-12095848448000000000 / 323)) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((-118497280000000000 / 17)) ((-10225958912000000000 / 323)) ((1759117312000000000 / 17)) ((-11571232768000000000 / 323)) (0) (0) (0))
                  (finiteCollarFinSeven ((-12746915840000000000 / 323)) ((63772459008000000000 / 323)) ((-102583304192000000000 / 323)) ((52052099072000000000 / 323)) (0) (0) (0))
                  (finiteCollarFinSeven ((9084911616000000000 / 323)) ((-52216561664000000000 / 323)) ((99886694400000000000 / 323)) ((-63586435072000000000 / 323)) (0) (0) (0))
                  (finiteCollarFinSeven ((-1515585536000000000 / 323)) ((8945926144000000000 / 323)) ((-17596678144000000000 / 323)) ((11534336000000000000 / 323)) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((-1087602688000000000 / 969)) ((-2223702016000000000 / 969)) ((7764049920000000000 / 323)) ((-11330781184000000000 / 323)) ((3321888768000000000 / 323)) (0) (0))
                  (finiteCollarFinSeven ((-1854603264000000000 / 323)) ((38853214208000000000 / 969)) ((-99849469952000000000 / 969)) ((111208300544000000000 / 969)) ((-14941159424000000000 / 323)) (0) (0))
                  (finiteCollarFinSeven ((3980984320000000000 / 969)) ((-10238492672000000000 / 323)) ((88775720960000000000 / 969)) ((-37969985536000000000 / 323)) ((18248368128000000000 / 323)) (0) (0))
                  (finiteCollarFinSeven ((-664403968000000000 / 969)) ((5226102784000000000 / 969)) ((-15411970048000000000 / 969)) ((6731857920000000000 / 323)) ((-174063616000000000 / 17)) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((-16416768000000000 / 323)) ((1835008000000000 / 969)) ((414842880000000000 / 323)) ((-1217134592000000000 / 323)) ((3552575488000000000 / 969)) ((-17825792000000000 / 19)) (0))
                  (finiteCollarFinSeven ((-83689472000000000 / 323)) ((44302336000000000 / 19)) ((-2680684544000000000 / 323)) ((4703911936000000000 / 323)) ((-4052746240000000000 / 323)) ((1363148800000000000 / 323)) (0))
                  (finiteCollarFinSeven ((59703296000000000 / 323)) ((-34209792000000000 / 19)) ((2264662016000000000 / 323)) ((-4406640640000000000 / 323)) ((4284481536000000000 / 323)) ((-1665138688000000000 / 323)) (0))
                  (finiteCollarFinSeven ((-524288000000000 / 17)) ((98566144000000000 / 323)) ((-390070272000000000 / 323)) ((771751936000000000 / 323)) ((-763363328000000000 / 323)) ((301989888000000000 / 323)) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((-131072000000000 / 323)) ((655360000000000 / 969)) ((11534336000000000 / 969)) ((-55574528000000000 / 969)) ((98566144000000000 / 969)) ((-73400320000000000 / 969)) ((16777216000000000 / 969)))
                  (finiteCollarFinSeven ((-131072000000000 / 57)) ((24641536000000000 / 969)) ((-112721920000000000 / 969)) ((272629760000000000 / 969)) ((-367001600000000000 / 969)) ((260046848000000000 / 969)) ((-25165824000000000 / 323)))
                  (finiteCollarFinSeven ((524288000000000 / 323)) ((-18612224000000000 / 969)) ((91750400000000000 / 969)) ((-241172480000000000 / 969)) ((20971520000000000 / 57)) ((-281018368000000000 / 969)) ((92274688000000000 / 969)))
                  (finiteCollarFinSeven ((-262144000000000 / 969)) ((1048576000000000 / 323)) ((-5242880000000000 / 323)) ((41943040000000000 / 969)) ((-20971520000000000 / 323)) ((16777216000000000 / 323)) ((-16777216000000000 / 969)))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))))
    (finiteCollarFinFive
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((-28223078400000000 / 323)) ((1278895718400000000 / 323)) ((-487496089600000000 / 323)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((1134519910400000000 / 323)) ((-3600914841600000000 / 323)) ((2627705241600000000 / 323)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((-55823564800000000 / 17)) ((3961362841600000000 / 323)) ((-3781138841600000000 / 323)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((288358400000000000 / 323)) ((-1189478400000000000 / 323)) ((72089600000000000 / 19)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((-18022400000000000 / 323)) ((72089600000000000 / 323)) ((-72089600000000000 / 323)) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((-15559884800000000 / 969)) ((1578033152000000000 / 969)) ((-1185172684800000000 / 323)) ((374013952000000000 / 323)) (0) (0) (0))
                  (finiteCollarFinSeven ((447700992000000000 / 323)) ((-6892961792000000000 / 969)) ((11440907878400000000 / 969)) ((-6057702195200000000 / 969)) (0) (0) (0))
                  (finiteCollarFinSeven ((-1263753625600000000 / 969)) ((7165935616000000000 / 969)) ((-13638723174400000000 / 969)) ((8712224768000000000 / 969)) (0) (0) (0))
                  (finiteCollarFinSeven ((343742873600000000 / 969)) ((-2081043251200000000 / 969)) ((4197056512000000000 / 969)) ((-2819883008000000000 / 969)) (0) (0) (0))
                  (finiteCollarFinSeven ((-21404057600000000 / 969)) ((126956339200000000 / 969)) ((-250976665600000000 / 969)) ((8703180800000000 / 51)) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((-16384000000000 / 17)) ((2873753600000000 / 17)) ((-230267289600000000 / 323)) ((283023769600000000 / 323)) ((-76808192000000000 / 323)) (0) (0))
                  (finiteCollarFinSeven ((46061977600000000 / 323)) ((-328459878400000000 / 323)) ((864826163200000000 / 323)) ((-991874252800000000 / 323)) ((415131238400000000 / 323)) (0) (0))
                  (finiteCollarFinSeven ((-43378278400000000 / 323)) ((332529664000000000 / 323)) ((-56413388800000000 / 19)) ((1233439948800000000 / 323)) ((-596954316800000000 / 323)) (0) (0))
                  (finiteCollarFinSeven ((11789926400000000 / 323)) ((-5583667200000000 / 19)) ((286497177600000000 / 323)) ((-384198246400000000 / 323)) ((193147699200000000 / 323)) (0) (0))
                  (finiteCollarFinSeven ((-734003200000000 / 323)) ((5819596800000000 / 323)) ((-17301504000000000 / 323)) ((22858956800000000 / 323)) ((-11324620800000000 / 323)) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((-13107200000000 / 323)) ((78643200000000 / 19)) ((-8178892800000000 / 323)) ((18035507200000000 / 323)) ((-15728640000000000 / 323)) ((3774873600000000 / 323)) (0))
                  (finiteCollarFinSeven ((1101004800000000 / 323)) ((-1782579200000000 / 57)) ((110205337600000000 / 969)) ((-66060288000000000 / 323)) ((175741337600000000 / 969)) ((-61236838400000000 / 969)) (0))
                  (finiteCollarFinSeven ((-3093299200000000 / 969)) ((30094131200000000 / 969)) ((-39111884800000000 / 323)) ((229218713600000000 / 969)) ((-224395264000000000 / 969)) ((29360128000000000 / 323)) (0))
                  (finiteCollarFinSeven ((838860800000000 / 969)) ((-2831155200000000 / 323)) ((34393292800000000 / 969)) ((-69625446400000000 / 969)) ((23488102400000000 / 323)) ((-1677721600000000 / 57)) (0))
                  (finiteCollarFinSeven ((-52428800000000 / 969)) ((524288000000000 / 969)) ((-2097152000000000 / 969)) ((4194304000000000 / 969)) ((-4194304000000000 / 969)) ((1677721600000000 / 969)) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))
                  (finiteCollarFinSeven (0) (0) (0) (0) (0) (0) (0))))
    (finiteCollarFinFive
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((7776747520000000 / 969)) ((-74875043840000000 / 969)) ((25936691200000000 / 969)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((-67898736640000000 / 969)) ((227580968960000000 / 969)) ((-178399477760000000 / 969)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((26629734400000000 / 323)) ((-299427430400000000 / 969)) ((294151782400000000 / 969)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((-1495859200000000 / 51)) ((6418595840000000 / 51)) ((-2284584960000000 / 17)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((54394880000000 / 17)) ((-707133440000000 / 51)) ((761528320000000 / 51)) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((694681600000000 / 323)) ((-443351040000000 / 17)) ((48740433920000000 / 969)) ((-4740874240000000 / 323)) (0) (0) (0))
                  (finiteCollarFinSeven ((-18948751360000000 / 969)) ((33670430720000000 / 323)) ((-10312744960000000 / 57)) ((98230599680000000 / 969)) (0) (0) (0))
                  (finiteCollarFinSeven ((1316945920000000 / 57)) ((-127851560960000000 / 969)) ((247189995520000000 / 969)) ((-161868677120000000 / 969)) (0) (0) (0))
                  (finiteCollarFinSeven ((-2653552640000000 / 323)) ((49775902720000000 / 969)) ((-34500771840000000 / 323)) ((71586283520000000 / 969)) (0) (0) (0))
                  (finiteCollarFinSeven ((868352000000000 / 969)) ((-5464391680000000 / 969)) ((11429478400000000 / 969)) ((-7948206080000000 / 969)) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((38010880000000 / 323)) ((-536084480000000 / 323)) ((1819279360000000 / 323)) ((-2060451840000000 / 323)) ((524288000000000 / 323)) (0) (0))
                  (finiteCollarFinSeven ((-344719360000000 / 323)) ((2534932480000000 / 323)) ((-6910115840000000 / 323)) ((8252293120000000 / 323)) ((-3628072960000000 / 323)) (0) (0))
                  (finiteCollarFinSeven ((406323200000000 / 323)) ((-3145728000000000 / 323)) ((9201254400000000 / 323)) ((-12058624000000000 / 323)) ((314572800000000 / 17)) (0) (0))
                  (finiteCollarFinSeven ((-144179200000000 / 323)) ((62914560000000 / 17)) ((-3711959040000000 / 323)) ((5117050880000000 / 323)) ((-2642411520000000 / 323)) (0) (0))
                  (finiteCollarFinSeven ((15728640000000 / 323)) ((-131072000000000 / 323)) ((408944640000000 / 323)) ((-566231040000000 / 323)) ((293601280000000 / 323)) (0) (0)))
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
                  (finiteCollarFinSeven ((-30556160000000 / 323)) ((624607232000000 / 969)) ((-65437696000000 / 323)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((601407488000000 / 969)) ((-2154987520000000 / 969)) ((618135552000000 / 323)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((-870219776000000 / 969)) ((3321561088000000 / 969)) ((-3429498880000000 / 969)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((127401984000000 / 323)) ((-1677983744000000 / 969)) ((1862008832000000 / 969)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((-53149696000000 / 969)) ((247988224000000 / 969)) ((-286916608000000 / 969)) (0) (0) (0) (0)))
          (finiteCollarFinFive
                  (finiteCollarFinSeven ((-13500416000000 / 969)) ((120061952000000 / 969)) ((-71696384000000 / 323)) ((3407872000000 / 57)) (0) (0) (0))
                  (finiteCollarFinSeven ((5242880000000 / 57)) ((-165937152000000 / 323)) ((914358272000000 / 969)) ((-183500800000000 / 323)) (0) (0) (0))
                  (finiteCollarFinSeven ((-129105920000000 / 969)) ((750518272000000 / 969)) ((-1493172224000000 / 969)) ((1017118720000000 / 969)) (0) (0) (0))
                  (finiteCollarFinSeven ((18874368000000 / 323)) ((-120586240000000 / 323)) ((772800512000000 / 969)) ((-551550976000000 / 969)) (0) (0) (0))
                  (finiteCollarFinSeven ((-2621440000000 / 323)) ((52428800000000 / 969)) ((-6815744000000 / 57)) ((28311552000000 / 323)) (0) (0) (0)))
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
                  (finiteCollarFinSeven ((288358400000 / 969)) ((-576716800000 / 323)) ((484966400000 / 969)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((-1861222400000 / 969)) ((7149977600000 / 969)) ((-406323200000 / 57)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((1101004800000 / 323)) ((-12786073600000 / 969)) ((275251200000 / 19)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((-1756364800000 / 969)) ((7641497600000 / 969)) ((-8781824000000 / 969)) (0) (0) (0) (0))
                  (finiteCollarFinSeven ((91750400000 / 323)) ((-1350041600000 / 969)) ((550502400000 / 323)) (0) (0) (0) (0)))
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

noncomputable def asymmetricLargeEndpointMiddleValue5
    (ratio alpha beta e : ℝ) : ℝ :=
  ∑ r : Fin 11, ∑ a : Fin 5, ∑ b : Fin 5, ∑ k : Fin 7,
    ((asymmetricLargeEndpointMiddleCoeff5 r a b k : ℚ) : ℝ) *
      ratio^r.val * alpha^a.val * beta^b.val * e^k.val

theorem asymmetricLargeEndpointPowerRatio5_eq_middle
    (ratio alpha beta e : ℝ) :
    asymmetricLargeEndpointPowerRatio 5 ratio alpha beta e =
      asymmetricLargeEndpointMiddleValue5 ratio alpha beta e := by
  rw [asymmetricLargeEndpointPowerRatio,
    asymmetricLargeEndpointMiddleValue5]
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
    asymmetricLargeEndpointBernsteinSlice5,
    asymmetricLargeEndpointMiddleCoeff5]
  <;> ring

end Gtz
