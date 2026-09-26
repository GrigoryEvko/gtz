/-
# The class layer: the per-class reduction and the eight class statements

The link word of a `(6,3)` design (`Gtz.linkWordOf`) reads only the signs of the fifteen
pairings. Its class is its orbit under relabelling. A reweighting at a fixed chart
(`Gtz.reweight`) multiplies every pairing by a positive factor. So it keeps every edge sign, every
triple parity, the link word, the class and the nonzero pairings (`Gtz.linkWordOf_reweight`,
`Gtz.inLinkClass_reweight`, `Gtz.atomPairing_reweight_ne_zero`).

## The class statements

`Gtz.ClassDominatorStatement r`: every design in the class of the word `r` with fifteen nonzero
pairings has a dominating triple. `Gtz.BlockedClassDominatorStatement r` asks the same only at the
blocked designs (`3 s_c ≤ 2 + t_c` at every atom). The share budget law makes the two agree
(`Gtz.classDominatorStatement_iff_blocked`).

## The per-class reduction

The drain of `Gtz.exists_reweight_isTie_isPinnedAt_of_not_hasDominatingSubset` moves weight at a
fixed chart. So the pinned tie that a failure produces is in the class of the failure.
`Gtz.classDominatorStatement_of_noPrimitivePinnedTieOnClass`: if no primitive tie of the class
with fifteen nonzero pairings is pinned, the class statement holds. The class statement excludes
the avoiding ties of the class (`Gtz.noAvoidingTieOnClass_of_classDominatorStatement`). The
per-class hinge gives the class statement (`Gtz.classDominatorStatement_of_hingeOnClass`).

## The eight classes

`Gtz.classOrbitTable_check` checks, in one kernel computation, a table of relabellings that sends
every residual word to one of the eight representatives `19, 20, 21, 23, 55, 58, 185, 220`.
`Gtz.gtzWeighted_six_three_iff_classDominatorStatements`: the weighted conjecture at `(6,3)` is
the conjunction of the eight class statements.

## Parallel pairs

At fifteen nonzero pairings a parallel pair is a fully coherent edge of the link word
(`Gtz.isFullyCoherentEdge_linkWordOf_of_parallel`). The representatives of the classes `58`,
`185` and `220` have no fully coherent edge, so their designs are primitive
(`Gtz.isPrimitiveDesign_of_inLinkClass_58` and its two twins). In the class `23` the only
possible parallel pair is the fully coherent edge
(`Gtz.parallel_pair_eq_coherentEdge_of_class_twentyThree`). A dominating triple never holds both
atoms of a parallel pair (`Gtz.exists_dominating_not_both_of_parallel`).
-/
import Mathlib
import Gtz.Reduction.PinnedParallelPair
import Gtz.Reduction.NonvanishingBranchClosure
import Gtz.Reduction.ShareBudgetLifting
import Gtz.Reduction.HingeFunnel
import Gtz.Quantitative.EdgeOrbitSectors
import Gtz.Quantitative.SectorMagnitudes
import Gtz.Quantitative.SectorClassWitnesses

namespace Gtz

open Matrix

variable {m k : ℕ}

/-! ## 1. A reweighting keeps the link word -/

/-- A reweighting multiplies each pairing by a positive factor. -/
theorem atomPairing_reweight (E : WeightedDesign m 3) (newWeight : Fin m → ℝ)
    (hpos : ∀ c, 0 < newWeight c) (hsum : ∑ c, newWeight c = 1) (c d : Fin m) :
    atomPairing (reweight E newWeight hpos hsum) c d
      = (Real.sqrt (E.weight c / newWeight c) * Real.sqrt (E.weight d / newWeight d))
          * atomPairing E c d := by
  simp only [atomPairing, reweight_atom, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

/-- The factor of a pairing under a reweighting is positive. -/
private theorem reweight_pairing_factor_pos (E : WeightedDesign m 3) (newWeight : Fin m → ℝ)
    (hpos : ∀ c, 0 < newWeight c) (c d : Fin m) :
    0 < Real.sqrt (E.weight c / newWeight c) * Real.sqrt (E.weight d / newWeight d) :=
  mul_pos (Real.sqrt_pos.mpr (div_pos (E.weight_pos c) (hpos c)))
    (Real.sqrt_pos.mpr (div_pos (E.weight_pos d) (hpos d)))

/-- A reweighting keeps every edge sign. -/
theorem edgeSign_reweight (E : WeightedDesign m 3) (newWeight : Fin m → ℝ)
    (hpos : ∀ c, 0 < newWeight c) (hsum : ∑ c, newWeight c = 1) (c d : Fin m) :
    edgeSign (reweight E newWeight hpos hsum) c d = edgeSign E c d := by
  unfold edgeSign
  rw [atomPairing_reweight]
  have hiff := mul_nonneg_iff_of_pos_left (b := atomPairing E c d)
    (reweight_pairing_factor_pos E newWeight hpos c d)
  simp only [hiff]

/-- A reweighting keeps every triple parity. -/
theorem tripleParity_reweight (E : WeightedDesign m 3) (newWeight : Fin m → ℝ)
    (hpos : ∀ c, 0 < newWeight c) (hsum : ∑ c, newWeight c = 1) (c d e : Fin m) :
    tripleParity (reweight E newWeight hpos hsum) c d e = tripleParity E c d e := by
  simp only [tripleParity, edgeSign_reweight]

/-- **A REWEIGHTING KEEPS THE LINK WORD.** -/
theorem linkWordOf_reweight (E : WeightedDesign 6 3) (newWeight : Fin 6 → ℝ)
    (hpos : ∀ c, 0 < newWeight c) (hsum : ∑ c, newWeight c = 1) :
    linkWordOf (reweight E newWeight hpos hsum) = linkWordOf E := by
  simp only [linkWordOf, tripleParity_reweight]

/-- A reweighting keeps every nonzero pairing nonzero. -/
theorem atomPairing_reweight_ne_zero (E : WeightedDesign m 3) (newWeight : Fin m → ℝ)
    (hpos : ∀ c, 0 < newWeight c) (hsum : ∑ c, newWeight c = 1) {c d : Fin m}
    (hne : atomPairing E c d ≠ 0) :
    atomPairing (reweight E newWeight hpos hsum) c d ≠ 0 := by
  rw [atomPairing_reweight]
  exact mul_ne_zero (reweight_pairing_factor_pos E newWeight hpos c d).ne' hne

/-! ## 2. The class of a design, and the class statements -/

/-- A design is in the class of the word `representative` when a relabelling of its atoms has
that link word. -/
def InLinkClass (representative : ℕ) (D : WeightedDesign 6 3) : Prop :=
  ∃ relabel : Equiv.Perm (Fin 6), linkWordOf (relabelDesign D relabel) = representative

/-- A reweighting keeps the class. -/
theorem inLinkClass_reweight (representative : ℕ) (E : WeightedDesign 6 3)
    (newWeight : Fin 6 → ℝ) (hpos : ∀ c, 0 < newWeight c) (hsum : ∑ c, newWeight c = 1) :
    InLinkClass representative (reweight E newWeight hpos hsum)
      ↔ InLinkClass representative E := by
  simp only [InLinkClass, linkWordOf_relabelDesign, linkWordOf_reweight]

/-- **THE CLASS STATEMENT.**  Every design in the class of `representative` with fifteen nonzero
pairings has a dominating triple.  By `Gtz.gtzWeighted_six_three_of_nonvanishing_branch` and the
residue `Gtz.linkWordOf_mem_residualSectors`, the eight statements at `19, 20, 21, 23, 55, 58, 185,
220` together are the weighted conjecture at `(6,3)`. -/
def ClassDominatorStatement (representative : ℕ) : Prop :=
  ∀ D : WeightedDesign 6 3, (∀ c d : Fin 6, c ≠ d → atomPairing D c d ≠ 0) →
    InLinkClass representative D → HasDominatingSubset D

/-- **THE PINNED TIES OF A CLASS.**  No primitive tie in the class of `representative` with
fifteen nonzero pairings is pinned at an atom. -/
def NoPrimitivePinnedTieOnClass (representative : ℕ) : Prop :=
  ∀ D : WeightedDesign 6 3, IsTie D → IsPrimitiveDesign D →
    (∀ c d : Fin 6, c ≠ d → atomPairing D c d ≠ 0) → InLinkClass representative D →
    ∀ x : Fin 6, ¬ IsPinnedAt D x

/-- **THE PER-CLASS REDUCTION.**  If no primitive tie of the class with fifteen nonzero pairings is
pinned, then the class statement holds.  A failure drains to a pinned tie at the same chart, so
the tie keeps the link word and the nonzero pairings of the failure.  A pinned tie with a
parallel pair does not exist. -/
theorem classDominatorStatement_of_noPrimitivePinnedTieOnClass (representative : ℕ)
    (hpin : NoPrimitivePinnedTieOnClass representative) :
    ClassDominatorStatement representative := by
  intro E hnonzero hclass
  by_contra hno
  obtain ⟨newWeight, hpos, hsum, htie, x, hpinned⟩ :=
    exists_reweight_isTie_isPinnedAt_of_not_hasDominatingSubset (by norm_num) gtz_rank_two E hno
  by_cases hprim : IsPrimitiveDesign (reweight E newWeight hpos hsum)
  · exact hpin (reweight E newWeight hpos hsum) htie hprim
      (fun c d hcd => atomPairing_reweight_ne_zero E newWeight hpos hsum (hnonzero c d hcd))
      ((inLinkClass_reweight representative E newWeight hpos hsum).mpr hclass) x hpinned
  · obtain ⟨keptLabel, dropLabel, ratio, hdistinct, hparallel⟩ :=
      exists_parallel_of_not_isPrimitiveDesign hprim
    exact not_dominatorsPinnedAt_of_isTie_sixThree_of_parallel _ htie hdistinct hparallel x
      hpinned

/-- **THE CLASS STATEMENT ON THE BLOCKED STRATUM.**  The same statement for the designs with
`3 s_c ≤ 2 + t_c` at every atom. -/
def BlockedClassDominatorStatement (representative : ℕ) : Prop :=
  ∀ D : WeightedDesign 6 3, (∀ slot, 3 * atomShare D slot ≤ 2 + D.weight slot) →
    (∀ c d : Fin 6, c ≠ d → atomPairing D c d ≠ 0) →
    InLinkClass representative D → HasDominatingSubset D

/-- **NO AVOIDING TIE IN THE CLASS.** -/
def NoAvoidingTieOnClass (representative : ℕ) : Prop :=
  ∀ D : WeightedDesign 6 3, IsTie D →
    (∀ c d : Fin 6, c ≠ d → atomPairing D c d ≠ 0) → InLinkClass representative D →
    ∀ x : Fin 6, ¬ IsAvoidingAt D x

/-- **THE CLASS STATEMENT EXCLUDES AVOIDING TIES OF THE CLASS.**  At a tie avoiding `x`, the
move of weight off `x` onto the five other atoms lowers every dominating triple (each one misses
`x`).  A triple that fails before a small move also fails after it.  The result is a design of
the same chart, of the same class and with the same nonzero pairings, and it has no
dominator. -/
theorem noAvoidingTieOnClass_of_classDominatorStatement (representative : ℕ)
    (hclass : ClassDominatorStatement representative) :
    NoAvoidingTieOnClass representative := by
  intro D htie hnonzero hin x havoid
  obtain ⟨newWeight, hpos, hsumOne, hnoDom⟩ :=
    exists_reweight_without_dominator D (atomDropDirection x) (sum_atomDropDirection x)
      (fun C hcard hdom => by
        obtain ⟨probe, hne, htight⟩ :=
          exists_tight_probe_of_dominates_of_not_posDef D C hdom (htie.2 C hcard)
        refine ⟨probe, htight, ?_⟩
        have hxC : x ∉ C := havoid C hcard hdom
        have hreduce : ∑ c ∈ C, atomDropDirection x c / D.weight c * (D.atom c ⬝ᵥ probe) ^ 2
            = ∑ c ∈ C, 1 / D.weight c * (D.atom c ⬝ᵥ probe) ^ 2 := by
          refine Finset.sum_congr rfl fun c hc => ?_
          have hcx : c ≠ x := fun h => hxC (h ▸ hc)
          simp [atomDropDirection, hcx]
        rw [hreduce]
        exact pos_sum_inv_weight_mul_sq_of_tight D C probe hne htight)
  obtain ⟨C, hcard, hdom⟩ := hclass (reweight D newWeight hpos hsumOne)
    (fun c d hcd => atomPairing_reweight_ne_zero D newWeight hpos hsumOne (hnonzero c d hcd))
    ((inLinkClass_reweight representative D newWeight hpos hsumOne).mpr hin)
  exact hnoDom C hcard hdom

/-- **THE BLOCKED STRATUM CARRIES THE CLASS STATEMENT.**  An unblocked design has a dominating
triple by the share budget law, so the class statement and its blocked form agree. -/
theorem classDominatorStatement_iff_blocked (representative : ℕ) :
    ClassDominatorStatement representative ↔ BlockedClassDominatorStatement representative := by
  constructor
  · intro hall D _ hnonzero hin
    exact hall D hnonzero hin
  · intro hblocked D hnonzero hin
    by_cases hb : ∀ slot, 3 * atomShare D slot ≤ 2 + D.weight slot
    · exact hblocked D hb hnonzero hin
    · push Not at hb
      obtain ⟨pivot, hpivot⟩ := hb
      obtain ⟨C, hcard, -, hdom⟩ := exists_dominating_triple_of_share_budget (m := 5) D pivot
        (by rw [atomShare] at hpivot; linarith)
      exact ⟨C, hcard, hdom⟩

/-- **THE PER-CLASS HINGE.**  Every tie of the class with fifteen nonzero pairings has a parallel
pair. -/
def HingeOnClass (representative : ℕ) : Prop :=
  ∀ D : WeightedDesign 6 3, IsTie D → (∀ c d : Fin 6, c ≠ d → atomPairing D c d ≠ 0) →
    InLinkClass representative D → ¬ IsPrimitiveDesign D

/-- The per-class hinge excludes the primitive pinned ties of the class. -/
theorem noPrimitivePinnedTieOnClass_of_hingeOnClass (representative : ℕ)
    (hhinge : HingeOnClass representative) : NoPrimitivePinnedTieOnClass representative :=
  fun D htie hprim hnonzero hin _ _ => hhinge D htie hnonzero hin hprim

/-- **THE PER-CLASS HINGE GIVES THE CLASS STATEMENT.** -/
theorem classDominatorStatement_of_hingeOnClass (representative : ℕ)
    (hhinge : HingeOnClass representative) : ClassDominatorStatement representative :=
  classDominatorStatement_of_noPrimitivePinnedTieOnClass representative
    (noPrimitivePinnedTieOnClass_of_hingeOnClass representative hhinge)

/-! ## 3. The orbit table

Every word that survives the three sign levers is a relabelling of one of the eight
representatives.  The table below gives, for every word below `1024`, the code of one such
relabelling and the code of its inverse (the identity code `44790` at a killed word).  One kernel
computation checks the table. -/

/-- A map of `Fin 6` read off its code `sum_i f(i) 6^i`. -/
def permOfSixCode (code : ℕ) (index : Fin 6) : Fin 6 :=
  ⟨(code / 6 ^ (index : ℕ)) % 6, Nat.mod_lt _ (by norm_num)⟩

/-- The forward codes of the orbit table: at a residual word, a relabelling that sends the word to
its class representative. -/
def classOrbitForwardCodes : List ℕ :=
  [44790, 44790, 44790, 44790, 44790, 44790, 44790, 44790, 44790, 44790, 44790, 44790, 44790, 44790, 44790, 44790,
    44790, 44790, 44790, 44790, 44790, 44790, 44610, 44790, 38310, 38310, 38130, 38310, 39610, 39430, 39610, 40900,
    44790, 44790, 43710, 43710, 44790, 43710, 43350, 43710, 30750, 30750, 39825, 39465, 30390, 30750, 39825, 41115,
    44790, 44790, 44400, 44760, 43140, 43680, 44790, 44790, 32235, 31515, 44790, 24490, 43710, 32265, 33555, 37815,
    44790, 44790, 36150, 36150, 29670, 29670, 32265, 31725, 44790, 36150, 35610, 36150, 29130, 29670, 32265, 33555,
    44790, 44790, 37920, 38280, 39795, 39255, 38310, 5050, 35400, 36120, 44790, 38310, 36150, 39825, 41115, 44295,
    44790, 44790, 39580, 39220, 30180, 30720, 30750, 6345, 28920, 29640, 29670, 7425, 44790, 30750, 40900, 43000,
    44790, 44790, 42850, 42160, 44145, 42375, 34815, 38025, 37665, 34815, 42375, 44505, 42160, 43210, 44790, 44535,
    44790, 42450, 44790, 42450, 44790, 42270, 42450, 42450, 23010, 39860, 23010, 39680, 22830, 39860, 23010, 41150,
    44790, 41160, 44790, 44550, 41850, 44790, 42390, 44610, 32240, 44610, 31520, 16750, 42450, 33590, 32300, 37820,
    44790, 40980, 40770, 44790, 44790, 43260, 42180, 43350, 24470, 43350, 42270, 25850, 23750, 16785, 24560, 30050,
    41160, 41160, 41130, 44400, 40920, 43140, 41850, 44790, 44790, 44790, 44610, 35455, 43350, 28975, 21415, 44790,
    15240, 39865, 32275, 44400, 24505, 43140, 44790, 44760, 16555, 44790, 34110, 38070, 26340, 30300, 21450, 44790,
    15240, 39685, 31735, 8980, 40980, 27145, 44400, 35240, 33030, 37890, 20485, 41715, 44790, 17895, 25850, 16990,
    15060, 39865, 41160, 34885, 23965, 9015, 43140, 28760, 25260, 30120, 43710, 11415, 21565, 3015, 33590, 17025,
    15240, 42445, 32305, 38035, 24565, 30265, 13640, 44790, 13710, 44790, 27145, 10510, 34885, 10545, 23005, 44790,
    44790, 34890, 44790, 34890, 21930, 32300, 21930, 31940, 44790, 34530, 34890, 34890, 21570, 32300, 21930, 33590,
    44790, 33600, 44790, 38070, 39800, 38130, 39260, 3790, 34110, 44790, 34830, 38130, 34890, 41150, 39860, 44300,
    14160, 32305, 39835, 37920, 16765, 44790, 41850, 44550, 24295, 35400, 44790, 38280, 19860, 29010, 22740, 44790,
    14160, 31945, 39475, 2500, 40770, 44370, 20665, 33945, 33240, 26965, 37920, 43010, 38310, 18075, 25670, 24730,
    44790, 33240, 33030, 44790, 24260, 35610, 34530, 25670, 44790, 35490, 34410, 35610, 24830, 16605, 24380, 28760,
    33600, 33600, 33570, 37920, 44790, 38310, 38130, 43225, 33150, 35400, 34110, 44790, 35610, 30265, 22705, 44790,
    13800, 32305, 33600, 42445, 12300, 28830, 36150, 11595, 26125, 8835, 35400, 30050, 22825, 2985, 41150, 17055,
    14160, 34885, 39865, 44515, 15000, 44790, 26965, 25990, 24385, 28975, 14930, 44790, 42445, 10575, 21925, 44790,
    44790, 39370, 44790, 40300, 22410, 23010, 22950, 6380, 21150, 21930, 21870, 7460, 44790, 40720, 23010, 41710,
    44790, 41590, 44790, 43240, 44180, 36110, 43670, 38240, 37700, 43670, 36110, 44720, 43240, 44790, 42130, 44750,
    14850, 15240, 44185, 36145, 16405, 41850, 9020, 20985, 17700, 42450, 22380, 12710, 29125, 33555, 4310, 24800,
    15210, 6385, 43705, 38245, 16795, 13425, 22705, 44790, 13530, 20665, 44790, 11770, 36145, 30745, 11840, 44790,
    13590, 14160, 37705, 43705, 11220, 34890, 21090, 12890, 19645, 34110, 8840, 22275, 30385, 41115, 4280, 24830,
    14130, 7465, 36145, 44725, 14820, 20485, 44790, 19510, 16615, 14715, 21415, 44790, 43705, 29665, 11870, 44790,
    44790, 41800, 43060, 44790, 28910, 34815, 36110, 30710, 30170, 42375, 43670, 29630, 44790, 43240, 42160, 30710,
    15240, 40630, 40840, 44785, 4525, 26095, 19615, 44790, 4495, 26125, 19645, 44790, 40900, 30745, 23005, 44790,
    44790, 27150, 20670, 24560, 44790, 27150, 20670, 24380, 44790, 26970, 20490, 24560, 27150, 27150, 20670, 25850,
    12900, 24565, 16795, 44790, 39625, 30180, 22410, 43260, 31855, 28920, 21150, 35490, 44790, 30720, 22950, 44790,
    44790, 25860, 39590, 30390, 44790, 30300, 40340, 3825, 26340, 44790, 27150, 40970, 27060, 30390, 39680, 43010,
    12900, 24385, 14850, 43080, 41635, 2535, 21925, 26170, 25680, 34525, 30750, 18040, 30180, 44300, 33230, 32505,
    44790, 25680, 31820, 29130, 25260, 44790, 26970, 33230, 44790, 29010, 32600, 3645, 26850, 29130, 31940, 35240,
    12720, 24565, 13590, 35310, 25860, 42265, 29670, 11560, 33895, 2355, 23005, 2950, 28920, 37820, 40970, 40275,
    25860, 25860, 44790, 30750, 25800, 30180, 30390, 44515, 25590, 28920, 29130, 38035, 26340, 44790, 22915, 44790,
    12900, 27145, 15210, 44790, 39685, 43225, 34525, 33765, 31945, 35455, 42265, 41535, 15140, 44790, 20665, 44790,
    44790, 39375, 18090, 22830, 44790, 40335, 22740, 5120, 19860, 20670, 44790, 40755, 20580, 7280, 22830, 41715,
    11610, 15060, 16615, 41820, 42925, 29665, 2540, 19690, 17910, 23010, 35605, 25780, 22410, 13790, 5600, 32540,
    44790, 41625, 42920, 29630, 44790, 44535, 44750, 30680, 29960, 44750, 44535, 44790, 29630, 43640, 42345, 43670,
    15000, 5125, 3835, 12130, 44785, 30685, 22915, 44790, 12270, 21925, 29665, 38305, 44790, 13065, 13100, 44790,
    12300, 12900, 11430, 27150, 29965, 44785, 19830, 14150, 20935, 26340, 38125, 15195, 8630, 6795, 5540, 32600,
    44790, 41835, 35390, 27040, 44355, 44790, 29630, 38270, 37910, 22935, 44790, 44535, 44750, 36110, 42375, 38270,
    12840, 7285, 14850, 21565, 29665, 43645, 44790, 20805, 16405, 6975, 44785, 36145, 20335, 44790, 13160, 44790,
    15060, 40635, 5815, 33835, 41055, 43705, 20875, 44790, 5755, 33895, 41115, 38305, 20935, 44790, 22825, 44790,
    44790, 31605, 17910, 21570, 17700, 20490, 44790, 33015, 44790, 32595, 21450, 4940, 20370, 6020, 21570, 33945,
    11430, 13800, 16795, 34050, 18090, 21930, 43345, 12820, 35185, 30745, 2360, 4210, 21150, 15050, 6860, 40310,
    11220, 12720, 11610, 20670, 22195, 26310, 44605, 14115, 28705, 38305, 19860, 15230, 2150, 5505, 6830, 40340,
    44790, 34095, 43130, 20560, 44390, 21855, 44790, 38055, 37875, 44790, 30710, 44750, 38270, 43670, 34815, 44750,
    44790, 33885, 35180, 30710, 28700, 38270, 38055, 44790, 44790, 38055, 38270, 29600, 30710, 36080, 34785, 36110,
    13710, 4945, 3655, 4390, 12300, 23005, 30745, 44785, 38305, 29605, 21835, 44790, 44790, 14355, 14390, 44790,
    12630, 6025, 13590, 22825, 3445, 5685, 38305, 43705, 30745, 36085, 44790, 22095, 20545, 44790, 14420, 44790,
    13800, 32865, 7075, 41605, 7045, 41635, 33555, 44785, 33495, 36145, 22165, 44790, 22195, 44790, 21565, 44790,
    18090, 44790, 18090, 23010, 18060, 22830, 22410, 44725, 17850, 21570, 21150, 38245, 19860, 30685, 44790, 44790,
    11610, 15240, 20665, 44790, 39475, 35605, 42145, 35060, 31735, 43345, 34375, 42830, 7400, 27145, 44790, 44790,
    11580, 15060, 7075, 29125, 21925, 44790, 42355, 28580, 23965, 44605, 7190, 34885, 26815, 44120, 44790, 44790,
    14850, 6025, 40850, 35095, 41060, 28615, 42445, 44790, 5935, 41150, 35185, 38125, 28705, 30385, 44790, 44790,
    11370, 13800, 5815, 30385, 4525, 38125, 5900, 42445, 23005, 44790, 34795, 29870, 27025, 37640, 44790, 44790,
    13590, 7285, 33080, 42865, 7225, 33590, 42925, 44605, 33500, 29905, 34885, 44790, 29965, 29125, 44790, 44790,
    12300, 7465, 7435, 25850, 25520, 44155, 44185, 43345, 25730, 37675, 37705, 35605, 27145, 44790, 44790, 44790,
    44790, 44790, 44790, 44790, 44790, 44790, 44790, 44790, 44790, 44790, 44790, 44790, 44790, 44790, 44790, 44790]

/-- The inverse codes of the orbit table. -/
def classOrbitInverseCodes : List ℕ :=
  [44790, 44790, 44790, 44790, 44790, 44790, 44790, 44790, 44790, 44790, 44790, 44790, 44790, 44790, 44790, 44790,
    44790, 44790, 44790, 44790, 44790, 44790, 44610, 44790, 38310, 38310, 38130, 38310, 39610, 39430, 39610, 39625,
    44790, 44790, 43710, 43710, 44790, 43710, 42450, 43710, 36150, 36150, 42850, 41590, 34890, 36150, 42850, 42865,
    44790, 44790, 44550, 44760, 42390, 43680, 44790, 44790, 29860, 22090, 44790, 24490, 43710, 29890, 29905, 37640,
    44790, 44790, 30750, 30750, 29670, 29670, 29890, 22150, 44790, 30750, 23010, 30750, 21930, 29670, 29890, 29905,
    44790, 44790, 38070, 38280, 42820, 41530, 38310, 24275, 22950, 30720, 44790, 38310, 30750, 42850, 42865, 44120,
    44790, 44790, 39580, 39370, 34830, 36120, 36150, 28595, 21870, 29640, 29670, 35075, 44790, 36150, 39625, 39800,
    44790, 44790, 39825, 39685, 44145, 42925, 29965, 37700, 37665, 29965, 42925, 44180, 39685, 39860, 44790, 44185,
    44790, 43350, 44790, 43350, 44790, 42270, 43350, 43350, 35610, 43210, 35610, 42130, 34530, 43210, 35610, 43225,
    44790, 43260, 44790, 44400, 41850, 44790, 43140, 44610, 30040, 44610, 22270, 23950, 43350, 30265, 30250, 37820,
    44790, 42180, 41820, 44790, 44790, 41160, 40980, 42450, 25720, 42450, 42270, 27025, 17950, 26110, 27010, 33500,
    43260, 43260, 43080, 44550, 40920, 42390, 41850, 44790, 44790, 44790, 44610, 15230, 42450, 14150, 13790, 44790,
    35490, 43240, 30100, 44550, 25780, 42390, 44790, 44760, 12280, 44790, 22410, 37920, 18090, 33600, 13800, 44790,
    35490, 42160, 22360, 23830, 42180, 27145, 44550, 15140, 22380, 37890, 20485, 40340, 44790, 19645, 27025, 8415,
    34410, 43240, 43260, 30385, 18040, 25990, 42390, 14060, 18060, 33570, 43710, 19615, 21565, 17015, 30265, 10575,
    35490, 43345, 30280, 37910, 27040, 33590, 13640, 44790, 13710, 44790, 27145, 8385, 30385, 10545, 35605, 44790,
    44790, 30390, 44790, 30390, 29130, 30250, 29130, 22690, 44790, 22830, 30390, 30390, 21570, 30250, 29130, 30265,
    44790, 30300, 44790, 37920, 43000, 38130, 41710, 23915, 22410, 44790, 30180, 38130, 30390, 43225, 43210, 44300,
    29010, 30280, 43060, 38070, 25240, 44790, 41850, 44400, 12820, 22950, 44790, 38280, 17910, 14160, 33240, 44790,
    29010, 22720, 41800, 23825, 41820, 44370, 26965, 14420, 22740, 20665, 38070, 41060, 38310, 26125, 20545, 8955,
    44790, 22740, 22380, 44790, 12760, 23010, 22830, 20545, 44790, 15240, 15060, 23010, 17955, 19630, 20530, 14060,
    30300, 30300, 30120, 38070, 44790, 38310, 38130, 41150, 15000, 22950, 22410, 44790, 23010, 33590, 33230, 44790,
    21450, 30280, 30300, 43345, 17850, 14130, 30750, 26095, 18075, 19510, 22950, 33500, 34525, 10535, 43225, 17055,
    29010, 30385, 43240, 44390, 33150, 44790, 20665, 9015, 20560, 14150, 33080, 44790, 43345, 17025, 29125, 44790,
    44790, 39220, 44790, 39375, 34110, 35610, 35400, 28955, 21150, 29130, 28920, 35435, 44790, 39445, 35610, 39260,
    44790, 39465, 44790, 39865, 44505, 30685, 43645, 38240, 38025, 43645, 30685, 44720, 39865, 44790, 39680, 44725,
    34050, 35490, 44535, 30745, 17680, 41850, 26170, 13160, 17700, 43350, 33030, 20335, 21925, 29905, 17735, 11475,
    35310, 28985, 43705, 38270, 26320, 13100, 33230, 44790, 13530, 26965, 44790, 8745, 30745, 36145, 11265, 44790,
    21090, 29010, 38055, 43705, 17670, 30390, 13590, 26815, 17895, 22410, 19690, 32600, 34885, 42865, 11255, 17955,
    28830, 35465, 30745, 44750, 32970, 20485, 44790, 8835, 19840, 32540, 13790, 44790, 43705, 29665, 17745, 44790,
    44790, 39475, 39835, 44790, 21835, 29965, 30685, 36085, 34795, 42925, 43645, 29605, 44790, 39865, 39685, 36085,
    35490, 39230, 39590, 44785, 17825, 11595, 11415, 44790, 11345, 18075, 17895, 44790, 39625, 36145, 35605, 44790,
    44790, 27150, 26970, 27010, 44790, 27150, 26970, 20530, 44790, 20670, 20490, 27010, 27150, 27150, 26970, 27025,
    26850, 27040, 26320, 44790, 40900, 34830, 34110, 41160, 14980, 21870, 21150, 15240, 44790, 36120, 35400, 44790,
    44790, 27060, 40840, 34890, 44790, 33600, 41715, 26075, 18090, 44790, 27150, 42145, 25860, 34890, 42130, 41060,
    26850, 20560, 34050, 41130, 41835, 25985, 29125, 9020, 20580, 22825, 36150, 23965, 34830, 44300, 22705, 14355,
    44790, 20580, 14920, 21930, 18060, 44790, 20670, 22705, 44790, 14160, 22275, 19595, 12900, 21930, 22690, 15140,
    20370, 27040, 21090, 15210, 27060, 42265, 29670, 23935, 22395, 19505, 35605, 8375, 21870, 37820, 42145, 40275,
    27060, 27060, 44790, 36150, 25800, 34830, 34890, 44390, 12840, 21870, 21930, 37910, 18090, 44790, 35390, 44790,
    26850, 27145, 35310, 44790, 42160, 41150, 22825, 14415, 22720, 15230, 42265, 40335, 35240, 44790, 26965, 44790,
    44790, 40300, 26340, 34530, 44790, 41535, 33240, 26795, 17910, 26970, 44790, 41605, 25680, 34355, 34530, 40340,
    26310, 34410, 19840, 40770, 42375, 29665, 26165, 8840, 19860, 35610, 23005, 24505, 34110, 21415, 20975, 14715,
    44790, 41625, 42345, 29605, 44790, 44185, 44725, 36080, 34785, 44725, 44185, 44790, 29605, 43640, 42920, 43645,
    33150, 26825, 26285, 8780, 44785, 36110, 35390, 44790, 11370, 29125, 29665, 38305, 44790, 13065, 13425, 44790,
    17850, 26850, 19830, 27150, 34815, 44785, 11430, 28975, 21135, 18090, 38125, 35095, 17530, 32495, 13415, 22275,
    44790, 41635, 22915, 24565, 44155, 44790, 29605, 38245, 38035, 35185, 44790, 44185, 44725, 30685, 42925, 38245,
    25590, 34385, 34050, 21565, 29665, 43670, 44790, 13155, 17680, 32525, 44785, 30745, 12710, 44790, 20985, 44790,
    34410, 40310, 21065, 14835, 42830, 43705, 13575, 44790, 13505, 22395, 42865, 38305, 21135, 44790, 34525, 44790,
    44790, 14380, 19860, 21570, 17700, 20490, 44790, 22165, 44790, 22095, 13800, 20315, 12720, 21395, 21570, 14420,
    19830, 21450, 26320, 14850, 26340, 29130, 42445, 24295, 22935, 36145, 19685, 8735, 21150, 34375, 33935, 40635,
    17670, 20370, 26310, 26970, 34095, 11610, 44605, 28615, 21855, 38305, 17910, 35455, 17525, 13055, 32855, 41715,
    44790, 22195, 42355, 24385, 44515, 28705, 44790, 37705, 37675, 44790, 36085, 44725, 38245, 43645, 29965, 44725,
    44790, 22185, 22905, 36085, 21825, 38245, 37705, 44790, 44790, 37705, 38245, 29600, 36085, 30680, 29960, 30685,
    13710, 20345, 19805, 8765, 17850, 35605, 36145, 44785, 38305, 29630, 28910, 44790, 44790, 32505, 32865, 44790,
    12630, 21425, 21090, 34525, 17645, 13085, 38305, 43705, 36145, 30710, 44790, 32595, 25670, 44790, 33945, 44790,
    21450, 14390, 34025, 40755, 32945, 41835, 29905, 44785, 29870, 30745, 33015, 44790, 34095, 44790, 21565, 44790,
    26340, 44790, 26340, 35610, 25260, 34530, 34110, 44750, 12300, 21570, 21150, 38270, 17910, 36110, 44790, 44790,
    26310, 35490, 26965, 44790, 41800, 23005, 40970, 15135, 22360, 42445, 15050, 41055, 35225, 27145, 44790, 44790,
    25230, 34410, 34025, 21925, 29125, 44790, 43130, 14055, 18040, 44605, 33065, 30385, 12890, 44295, 44790, 44790,
    34050, 21425, 40850, 15195, 43010, 14115, 43345, 44790, 13685, 43225, 22935, 38125, 21855, 34885, 44790, 44790,
    12270, 21450, 21065, 34885, 17825, 38125, 13625, 43345, 35605, 44790, 30170, 33495, 25850, 37815, 44790, 44790,
    21090, 34385, 14930, 41115, 33125, 30265, 42375, 44605, 30050, 33555, 30385, 44790, 34815, 21925, 44790, 44790,
    17850, 35465, 35285, 27025, 12770, 44355, 44535, 42445, 25730, 37875, 38055, 23005, 27145, 44790, 44790, 44790,
    44790, 44790, 44790, 44790, 44790, 44790, 44790, 44790, 44790, 44790, 44790, 44790, 44790, 44790, 44790, 44790]

/-- The relabelling action of a bare map of `Fin 6` on words.  At a permutation it is
`Gtz.relabelLinkWord` (`Gtz.relabelLinkWord_eq_relabelLinkWordOfFun`). -/
def relabelLinkWordOfFun (relabel : Fin 6 → Fin 6) (link : ℕ) : ℕ :=
  packTenBits
    (sectorIncoherent link (relabel 0) (relabel 1) (relabel 2))
    (sectorIncoherent link (relabel 0) (relabel 1) (relabel 3))
    (sectorIncoherent link (relabel 0) (relabel 1) (relabel 4))
    (sectorIncoherent link (relabel 0) (relabel 1) (relabel 5))
    (sectorIncoherent link (relabel 0) (relabel 2) (relabel 3))
    (sectorIncoherent link (relabel 0) (relabel 2) (relabel 4))
    (sectorIncoherent link (relabel 0) (relabel 2) (relabel 5))
    (sectorIncoherent link (relabel 0) (relabel 3) (relabel 4))
    (sectorIncoherent link (relabel 0) (relabel 3) (relabel 5))
    (sectorIncoherent link (relabel 0) (relabel 4) (relabel 5))

theorem relabelLinkWord_eq_relabelLinkWordOfFun (relabel : Equiv.Perm (Fin 6)) (link : ℕ) :
    relabelLinkWord relabel link = relabelLinkWordOfFun relabel link := rfl

/-- **THE TABLE CHECK.**  At every residual word the two codes are inverse maps, and the forward
map sends the word to one of the eight representatives.  One kernel computation over the `1024`
words (about one minute). -/
theorem classOrbitTable_check : ∀ link < 1024, sectorSurvives link = true →
    (∀ index : Fin 6, permOfSixCode (classOrbitInverseCodes.getD link 44790)
        (permOfSixCode (classOrbitForwardCodes.getD link 44790) index) = index)
    ∧ (∀ index : Fin 6, permOfSixCode (classOrbitForwardCodes.getD link 44790)
        (permOfSixCode (classOrbitInverseCodes.getD link 44790) index) = index)
    ∧ relabelLinkWordOfFun (permOfSixCode (classOrbitForwardCodes.getD link 44790)) link
        ∈ ([19, 20, 21, 23, 55, 58, 185, 220] : List ℕ) := by
  decide +kernel

/-- **THE ORBIT DECOMPOSITION.**  Every residual word is a relabelling of one of the eight
representatives `Gtz.sectorClassRepresentative`. -/
theorem exists_relabelLinkWord_eq_sectorClassRepresentative {link : ℕ}
    (hmem : link ∈ residualSectors) :
    ∃ (classIndex : Fin 8) (relabel : Equiv.Perm (Fin 6)),
      relabelLinkWord relabel link = sectorClassRepresentative classIndex := by
  rw [mem_residualSectors_iff] at hmem
  obtain ⟨hleft, hright, hrep⟩ := classOrbitTable_check link hmem.1 hmem.2
  let relabel : Equiv.Perm (Fin 6) :=
    ⟨permOfSixCode (classOrbitForwardCodes.getD link 44790),
      permOfSixCode (classOrbitInverseCodes.getD link 44790), hleft, hright⟩
  have hword : relabelLinkWord relabel link
      = relabelLinkWordOfFun (permOfSixCode (classOrbitForwardCodes.getD link 44790)) link := rfl
  rw [← hword] at hrep
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hrep
  rcases hrep with h | h | h | h | h | h | h | h
  · exact ⟨0, relabel, h⟩
  · exact ⟨1, relabel, h⟩
  · exact ⟨2, relabel, h⟩
  · exact ⟨3, relabel, h⟩
  · exact ⟨4, relabel, h⟩
  · exact ⟨5, relabel, h⟩
  · exact ⟨6, relabel, h⟩
  · exact ⟨7, relabel, h⟩

/-- At fifteen nonzero pairings a design lies in the class of one of the eight representatives. -/
theorem exists_inLinkClass_sectorClassRepresentative (D : WeightedDesign 6 3)
    (hnonzero : ∀ c d : Fin 6, c ≠ d → atomPairing D c d ≠ 0) :
    ∃ classIndex : Fin 8, InLinkClass (sectorClassRepresentative classIndex) D := by
  obtain ⟨classIndex, relabel, hword⟩ :=
    exists_relabelLinkWord_eq_sectorClassRepresentative (linkWordOf_mem_residualSectors D hnonzero)
  exact ⟨classIndex, relabel, by rw [linkWordOf_relabelDesign]; exact hword⟩

/-! ## 4. The assembly: the conjecture is the eight class statements -/

/-- **THE EIGHT CLASS STATEMENTS GIVE THE CONJECTURE.** -/
theorem gtzWeighted_six_three_of_classDominatorStatements
    (hclass : ∀ classIndex : Fin 8,
      ClassDominatorStatement (sectorClassRepresentative classIndex)) :
    GtzWeighted 6 3 := by
  refine gtzWeighted_six_three_of_nonvanishing_branch fun D hnonzero => ?_
  obtain ⟨classIndex, hin⟩ := exists_inLinkClass_sectorClassRepresentative D hnonzero
  exact hclass classIndex D hnonzero hin

/-- The conjecture gives every class statement. -/
theorem classDominatorStatement_of_gtzWeighted (hgtz : GtzWeighted 6 3) (representative : ℕ) :
    ClassDominatorStatement representative :=
  fun D _ _ => hgtz D

/-- **THE WEIGHTED CONJECTURE AT `(6,3)` IS THE CONJUNCTION OF THE EIGHT CLASS STATEMENTS.** -/
theorem gtzWeighted_six_three_iff_classDominatorStatements :
    GtzWeighted 6 3 ↔ ∀ classIndex : Fin 8,
      ClassDominatorStatement (sectorClassRepresentative classIndex) :=
  ⟨fun hgtz _ => classDominatorStatement_of_gtzWeighted hgtz _,
    gtzWeighted_six_three_of_classDominatorStatements⟩

/-- **THE CONJECTURE FROM THE PINNED TIES OF THE EIGHT CLASSES.** -/
theorem gtzWeighted_six_three_of_noPrimitivePinnedTieOnClasses
    (hpin : ∀ classIndex : Fin 8,
      NoPrimitivePinnedTieOnClass (sectorClassRepresentative classIndex)) :
    GtzWeighted 6 3 :=
  gtzWeighted_six_three_of_classDominatorStatements fun classIndex =>
    classDominatorStatement_of_noPrimitivePinnedTieOnClass _ (hpin classIndex)

/-! ## 5. Parallel pairs and the fully coherent edges of a word -/

/-- The edge `{first, second}` is FULLY COHERENT in the word `link`: every triangle through it is
coherent. -/
def IsFullyCoherentEdge (link : ℕ) (first second : Fin 6) : Prop :=
  first ≠ second ∧ ∀ other : Fin 6, other ≠ first → other ≠ second →
    sectorIncoherent link first second other = false

/-- The edge `{first, second}` is FULLY INCOHERENT in the word `link`. -/
def IsFullyIncoherentEdge (link : ℕ) (first second : Fin 6) : Prop :=
  first ≠ second ∧ ∀ other : Fin 6, other ≠ first → other ≠ second →
    sectorIncoherent link first second other = true

instance (link : ℕ) (first second : Fin 6) : Decidable (IsFullyCoherentEdge link first second) := by
  unfold IsFullyCoherentEdge; infer_instance

instance (link : ℕ) (first second : Fin 6) :
    Decidable (IsFullyIncoherentEdge link first second) := by
  unfold IsFullyIncoherentEdge; infer_instance

/-- A relabelling moves the fully coherent edges. -/
theorem isFullyCoherentEdge_relabelLinkWord {link : ℕ} (hlt : link < 1024)
    (relabel : Equiv.Perm (Fin 6)) (first second : Fin 6) :
    IsFullyCoherentEdge (relabelLinkWord relabel link) first second
      ↔ IsFullyCoherentEdge link (relabel first) (relabel second) := by
  unfold IsFullyCoherentEdge
  simp only [sectorIncoherent_relabelLinkWord hlt]
  constructor
  · rintro ⟨hne, hall⟩
    refine ⟨relabel.injective.ne hne, fun other hfirst hsecond => ?_⟩
    have hkey := hall (relabel.symm other)
      (fun h => hfirst (by rw [← h, Equiv.apply_symm_apply]))
      (fun h => hsecond (by rw [← h, Equiv.apply_symm_apply]))
    rwa [Equiv.apply_symm_apply] at hkey
  · rintro ⟨hne, hall⟩
    exact ⟨fun h => hne (by rw [h]), fun other hfirst hsecond =>
      hall (relabel other) (relabel.injective.ne hfirst) (relabel.injective.ne hsecond)⟩

/-- A relabelling moves the fully incoherent edges. -/
theorem isFullyIncoherentEdge_relabelLinkWord {link : ℕ} (hlt : link < 1024)
    (relabel : Equiv.Perm (Fin 6)) (first second : Fin 6) :
    IsFullyIncoherentEdge (relabelLinkWord relabel link) first second
      ↔ IsFullyIncoherentEdge link (relabel first) (relabel second) := by
  unfold IsFullyIncoherentEdge
  simp only [sectorIncoherent_relabelLinkWord hlt]
  constructor
  · rintro ⟨hne, hall⟩
    refine ⟨relabel.injective.ne hne, fun other hfirst hsecond => ?_⟩
    have hkey := hall (relabel.symm other)
      (fun h => hfirst (by rw [← h, Equiv.apply_symm_apply]))
      (fun h => hsecond (by rw [← h, Equiv.apply_symm_apply]))
    rwa [Equiv.apply_symm_apply] at hkey
  · rintro ⟨hne, hall⟩
    exact ⟨fun h => hne (by rw [h]), fun other hfirst hsecond =>
      hall (relabel other) (relabel.injective.ne hfirst) (relabel.injective.ne hsecond)⟩

/-- **A TRIANGLE THROUGH A PARALLEL PAIR IS COHERENT.**  If `a_y = r a_x` and the pairings of `x`
with `y` and with `z` are nonzero, the parity of `{x, y, z}` is `1`. -/
theorem tripleParity_eq_one_of_parallel {m : ℕ} (D : WeightedDesign m 3) {x y z : Fin m} {r : ℝ}
    (hpar : D.atom y = r • D.atom x) (hxy : atomPairing D x y ≠ 0)
    (hxz : atomPairing D x z ≠ 0) :
    tripleParity D x y z = 1 := by
  have hpxy : atomPairing D x y = r * (D.atom x ⬝ᵥ D.atom x) := by
    rw [atomPairing, hpar, dotProduct_smul, smul_eq_mul]
  have hpyz : atomPairing D y z = r * atomPairing D x z := by
    rw [atomPairing, atomPairing, hpar, smul_dotProduct, smul_eq_mul]
  have hself : 0 ≤ D.atom x ⬝ᵥ D.atom x := by
    simp only [dotProduct]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hr : r ≠ 0 := by
    intro hr0
    rw [hr0, zero_mul] at hpxy
    exact hxy hpxy
  unfold tripleParity edgeSign
  rcases lt_or_gt_of_ne hr with hneg | hpos
  · have hxyneg : atomPairing D x y < 0 := by
      rw [hpxy]
      rcases lt_or_eq_of_le hself with hlt | heq
      · exact mul_neg_of_neg_of_pos hneg hlt
      · rw [← heq, mul_zero] at hpxy
        exact absurd hpxy hxy
    rcases lt_or_gt_of_ne hxz with hxzneg | hxzpos
    · have hyz : 0 < atomPairing D y z := by rw [hpyz]; exact mul_pos_of_neg_of_neg hneg hxzneg
      simp [not_le.mpr hxyneg, not_le.mpr hxzneg, hyz.le]
    · have hyz : atomPairing D y z < 0 := by rw [hpyz]; exact mul_neg_of_neg_of_pos hneg hxzpos
      simp [not_le.mpr hxyneg, hxzpos.le, not_le.mpr hyz]
  · have hxypos : 0 ≤ atomPairing D x y := by rw [hpxy]; exact mul_nonneg hpos.le hself
    rcases lt_or_gt_of_ne hxz with hxzneg | hxzpos
    · have hyz : atomPairing D y z < 0 := by rw [hpyz]; exact mul_neg_of_pos_of_neg hpos hxzneg
      simp [hxypos, not_le.mpr hxzneg, not_le.mpr hyz]
    · have hyz : 0 < atomPairing D y z := by rw [hpyz]; exact mul_pos hpos hxzpos
      simp [hxypos, hxzpos.le, hyz.le]

/-- **A PARALLEL PAIR IS A FULLY COHERENT EDGE OF THE LINK WORD**, at fifteen nonzero pairings. -/
theorem isFullyCoherentEdge_linkWordOf_of_parallel (D : WeightedDesign 6 3)
    (hnonzero : ∀ c d : Fin 6, c ≠ d → atomPairing D c d ≠ 0) {x y : Fin 6} (hxy : x ≠ y)
    {r : ℝ} (hpar : D.atom y = r • D.atom x) :
    IsFullyCoherentEdge (linkWordOf D) x y := by
  refine ⟨hxy, fun other hother hothery => ?_⟩
  rw [sectorIncoherent_linkWordOf,
    tripleParity_eq_one_of_parallel D hpar (hnonzero x y hxy) (hnonzero x other (Ne.symm hother))]
  simp only [decide_eq_false_iff_not]
  norm_num

/-- **A PARALLEL PAIR IS THE IMAGE OF A FULLY COHERENT EDGE OF THE REPRESENTATIVE.** -/
theorem isFullyCoherentEdge_representative_of_parallel (D : WeightedDesign 6 3)
    (hnonzero : ∀ c d : Fin 6, c ≠ d → atomPairing D c d ≠ 0) (relabel : Equiv.Perm (Fin 6))
    {representative : ℕ} (hword : linkWordOf (relabelDesign D relabel) = representative)
    {x y : Fin 6} (hxy : x ≠ y) {r : ℝ} (hpar : D.atom y = r • D.atom x) :
    IsFullyCoherentEdge representative (relabel.symm x) (relabel.symm y) := by
  rw [← hword, linkWordOf_relabelDesign, isFullyCoherentEdge_relabelLinkWord (linkWordOf_lt D),
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact isFullyCoherentEdge_linkWordOf_of_parallel D hnonzero hxy hpar

/-- The fully coherent edges of the eight representatives. -/
theorem isFullyCoherentEdge_representatives_iff (first second : Fin 6) :
    (IsFullyCoherentEdge 19 first second ↔ (first = 0 ∧ second = 4) ∨ (first = 4 ∧ second = 0)
        ∨ (first = 0 ∧ second = 5) ∨ (first = 5 ∧ second = 0)
        ∨ (first = 4 ∧ second = 5) ∨ (first = 5 ∧ second = 4))
    ∧ (IsFullyCoherentEdge 20 first second ↔ (first = 0 ∧ second = 5) ∨ (first = 5 ∧ second = 0))
    ∧ (IsFullyCoherentEdge 21 first second ↔ (first = 0 ∧ second = 5) ∨ (first = 5 ∧ second = 0))
    ∧ (IsFullyCoherentEdge 23 first second ↔ (first = 0 ∧ second = 5) ∨ (first = 5 ∧ second = 0))
    ∧ (IsFullyCoherentEdge 55 first second ↔ (first = 0 ∧ second = 5) ∨ (first = 5 ∧ second = 0)
        ∨ (first = 3 ∧ second = 4) ∨ (first = 4 ∧ second = 3))
    ∧ ¬ IsFullyCoherentEdge 58 first second
    ∧ ¬ IsFullyCoherentEdge 185 first second
    ∧ ¬ IsFullyCoherentEdge 220 first second := by
  revert first second
  decide

/-- The fully incoherent edges of the eight representatives. -/
theorem isFullyIncoherentEdge_representatives_iff (first second : Fin 6) :
    (IsFullyIncoherentEdge 19 first second ↔ (first = 1 ∧ second = 2) ∨ (first = 2 ∧ second = 1)
        ∨ (first = 1 ∧ second = 3) ∨ (first = 3 ∧ second = 1)
        ∨ (first = 2 ∧ second = 3) ∨ (first = 3 ∧ second = 2))
    ∧ (IsFullyIncoherentEdge 20 first second ↔ (first = 1 ∧ second = 4) ∨ (first = 4 ∧ second = 1)
        ∨ (first = 2 ∧ second = 3) ∨ (first = 3 ∧ second = 2))
    ∧ ¬ IsFullyIncoherentEdge 21 first second
    ∧ (IsFullyIncoherentEdge 23 first second ↔ (first = 2 ∧ second = 3) ∨ (first = 3 ∧ second = 2))
    ∧ (IsFullyIncoherentEdge 55 first second ↔ (first = 1 ∧ second = 2) ∨ (first = 2 ∧ second = 1))
    ∧ ¬ IsFullyIncoherentEdge 58 first second
    ∧ (IsFullyIncoherentEdge 185 first second ↔ (first = 3 ∧ second = 4) ∨ (first = 4 ∧ second = 3))
    ∧ ¬ IsFullyIncoherentEdge 220 first second := by
  revert first second
  decide

/-- **THE CLASSES `58`, `185` AND `220` HAVE NO PARALLEL PAIR** at fifteen nonzero pairings:
their representatives have no fully coherent edge. -/
theorem isPrimitiveDesign_of_inLinkClass_noCoherentEdge (D : WeightedDesign 6 3)
    (hnonzero : ∀ c d : Fin 6, c ≠ d → atomPairing D c d ≠ 0) {representative : ℕ}
    (hnone : ∀ first second : Fin 6, ¬ IsFullyCoherentEdge representative first second)
    (hclass : InLinkClass representative D) : IsPrimitiveDesign D := by
  obtain ⟨relabel, hword⟩ := hclass
  intro keptLabel dropLabel ratio hdistinct hparallel
  exact hnone _ _ (isFullyCoherentEdge_representative_of_parallel D hnonzero relabel hword
    hdistinct hparallel)

theorem isPrimitiveDesign_of_inLinkClass_58 (D : WeightedDesign 6 3)
    (hnonzero : ∀ c d : Fin 6, c ≠ d → atomPairing D c d ≠ 0) (hclass : InLinkClass 58 D) :
    IsPrimitiveDesign D :=
  isPrimitiveDesign_of_inLinkClass_noCoherentEdge D hnonzero
    (fun first second => ((isFullyCoherentEdge_representatives_iff first second).2.2.2.2.2.1))
    hclass

theorem isPrimitiveDesign_of_inLinkClass_185 (D : WeightedDesign 6 3)
    (hnonzero : ∀ c d : Fin 6, c ≠ d → atomPairing D c d ≠ 0) (hclass : InLinkClass 185 D) :
    IsPrimitiveDesign D :=
  isPrimitiveDesign_of_inLinkClass_noCoherentEdge D hnonzero
    (fun first second => ((isFullyCoherentEdge_representatives_iff first second).2.2.2.2.2.2.1))
    hclass

theorem isPrimitiveDesign_of_inLinkClass_220 (D : WeightedDesign 6 3)
    (hnonzero : ∀ c d : Fin 6, c ≠ d → atomPairing D c d ≠ 0) (hclass : InLinkClass 220 D) :
    IsPrimitiveDesign D :=
  isPrimitiveDesign_of_inLinkClass_noCoherentEdge D hnonzero
    (fun first second => ((isFullyCoherentEdge_representatives_iff first second).2.2.2.2.2.2.2))
    hclass

/-- **IN CLASS `23` THE ONLY POSSIBLE PARALLEL PAIR IS THE FULLY COHERENT EDGE.**  At a design with
fifteen nonzero pairings whose relabelling by `relabel` has the link word `23`, a parallel pair is
the pair `{relabel 0, relabel 5}`, the image of the fully coherent edge `{0, 5}` of the
representative. -/
theorem parallel_pair_eq_coherentEdge_of_class_twentyThree (D : WeightedDesign 6 3)
    (hnonzero : ∀ c d : Fin 6, c ≠ d → atomPairing D c d ≠ 0) (relabel : Equiv.Perm (Fin 6))
    (hword : linkWordOf (relabelDesign D relabel) = 23) {x y : Fin 6} (hxy : x ≠ y) {r : ℝ}
    (hpar : D.atom y = r • D.atom x) :
    ({x, y} : Finset (Fin 6)) = {relabel 0, relabel 5} := by
  have hedge := (isFullyCoherentEdge_representatives_iff (relabel.symm x) (relabel.symm y)).2.2.2.1.mp
    (isFullyCoherentEdge_representative_of_parallel D hnonzero relabel hword hxy hpar)
  rcases hedge with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · rw [← hx, ← hy, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  · rw [← hx, ← hy, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Finset.pair_comm]

/-- **A DOMINATOR NEVER CONTAINS A PARALLEL PAIR.**  At a design with a parallel pair some
dominating triple misses one atom of the pair. -/
theorem exists_dominating_not_both_of_parallel (D : WeightedDesign 6 3) {x y : Fin 6}
    (hxy : x ≠ y) {r : ℝ} (hpar : D.atom y = r • D.atom x) :
    ∃ C : Finset (Fin 6), C.card = 3 ∧ Dominates D C ∧ ¬ (x ∈ C ∧ y ∈ C) := by
  obtain ⟨C, hcard, hdom⟩ := dominating_of_hasParallelPair_sixThree D ⟨x, y, r, hxy, hpar⟩
  exact ⟨C, hcard, hdom, fun hboth =>
    not_dominates_of_parallel D C hcard hboth.1 hboth.2 hxy hpar hdom⟩

/-- An edge whose triangles are all coherent is a fully coherent edge of the link word. -/
theorem isFullyCoherentEdge_linkWordOf_of_tripleParity (D : WeightedDesign 6 3) {u v : Fin 6}
    (huv : u ≠ v)
    (hall : ∀ other : Fin 6, other ≠ u → other ≠ v → tripleParity D u v other = 1) :
    IsFullyCoherentEdge (linkWordOf D) u v := by
  refine ⟨huv, fun other hu hv => ?_⟩
  rw [sectorIncoherent_linkWordOf, hall other hu hv]
  simp only [decide_eq_false_iff_not]
  norm_num

end Gtz
