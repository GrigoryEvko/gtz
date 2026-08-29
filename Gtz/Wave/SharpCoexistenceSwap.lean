/-
# The sharp swap of a shared-pair coexistence

The sharp involution maps a shared-pair coexistence to a shared-pair
coexistence with the two private atoms interchanged.  The dominator and the
refusals transport through the landed complement flips.  The one new
ingredient is the bracket transport: a dependent triple of the sharp design
forces a dependent complementary triple of the design.

The proof of the bracket transport goes through a common normal.  A normal of
the three sharp atoms pulls back through the whitener to a vector `y` that the
three dual atoms read as zero.  The weights times the remaining dual readings
give a dependency of the design supported on the complementary triple, and the
dual Parseval law makes that dependency nonzero.

The consumer halves the residual: the private atom of the enemy can be taken
with weight at most one half.  When the weight is above one half, the swap
gives a coexistence at the sharp design whose enemy-private atom is lighter.
-/
import Gtz.Wave.SharedPairBlindBranchKill
import Gtz.Wave.CoexistenceReduction
import Gtz.Wave.PrimitiveTieSharpTransport
import Gtz.Wave.PrimitiveTiePackage
import Gtz.Wave.NaimarkDualExistence

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

open Matrix Finset

/-! ## The bracket transport -/

/-- **A DEPENDENT SHARP TRIPLE FORCES A DEPENDENT COMPLEMENTARY TRIPLE.**
The six labels enumerate `Fin 6`.  A vanishing bracket of the three sharp
atoms at `f, g, w` forces a vanishing bracket of the design atoms at
`a, b, e`. -/
theorem tripleBracket_compl_eq_zero_of_naimarkSharp_bracket_eq_zero
    {D : WeightedDesign 6 3} {N : NaimarkDual D 3} (F : SharpFrame N)
    {a b e f g w : Fin 6}
    (cover : ∀ c : Fin 6, c = a ∨ c = b ∨ c = e ∨ c = f ∨ c = g ∨ c = w)
    (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e)
    (hzero : tripleBracket (naimarkSharpAtom F f) (naimarkSharpAtom F g)
      (naimarkSharpAtom F w) = 0) :
    tripleBracket (D.atom a) (D.atom b) (D.atom e) = 0 := by
  classical
  obtain ⟨x, hx, hkill⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hzero
  set y : Fin 3 → ℝ := F.whiten *ᵥ x with hy
  have hyne : y ≠ 0 := by
    intro hzero'
    have hdet : F.whiten.det = 0 :=
      Matrix.exists_mulVec_eq_zero_iff.mp ⟨x, hx, by rw [← hy, hzero']⟩
    exact (isUnit_iff_ne_zero.mp F.unit) hdet
  have hscale : ∀ c : Fin 6, 0 < sharpScale D c := by
    intro c
    have hpos := D.weight_pos c
    have hlt := weight_lt_one D (by norm_num) c
    have hratio : 0 < D.weight c / (1 - D.weight c) := by
      apply div_pos hpos
      linarith
    rw [sharpScale]
    exact Real.sqrt_pos.mpr hratio
  have hco : ∀ c : Fin 6, naimarkSharpAtom F c ⬝ᵥ x
      = sharpScale D c * (N.co c ⬝ᵥ y) := by
    intro c
    rw [naimarkSharpAtom, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec,
      smul_dotProduct, smul_eq_mul, ← hy]
  have hkillAt : ∀ slot : Fin 3,
      (Matrix.of ![naimarkSharpAtom F f, naimarkSharpAtom F g,
        naimarkSharpAtom F w] *ᵥ x) slot = 0 := by
    intro slot
    rw [hkill]
    rfl
  have hcoRead : ∀ c : Fin 6, c = f ∨ c = g ∨ c = w → N.co c ⬝ᵥ y = 0 := by
    rintro c (rfl | rfl | rfl)
    · have h : naimarkSharpAtom F c ⬝ᵥ x = 0 := by
        have h0 := hkillAt 0
        simpa [Matrix.mulVec] using h0
      rw [hco c] at h
      exact (mul_eq_zero.mp h).resolve_left (hscale c).ne'
    · have h : naimarkSharpAtom F c ⬝ᵥ x = 0 := by
        have h0 := hkillAt 1
        simpa [Matrix.mulVec] using h0
      rw [hco c] at h
      exact (mul_eq_zero.mp h).resolve_left (hscale c).ne'
    · have h : naimarkSharpAtom F c ⬝ᵥ x = 0 := by
        have h0 := hkillAt 2
        simpa [Matrix.mulVec] using h0
      rw [hco c] at h
      exact (mul_eq_zero.mp h).resolve_left (hscale c).ne'
  set z : Fin 6 → ℝ := fun c => D.weight c * (N.co c ⬝ᵥ y) with hz
  have hdep : ∀ i : Fin 3, ∑ c, z c * D.atom c i = 0 := by
    intro i
    have hpoint : ∀ c : Fin 6, z c * D.atom c i
        = ∑ j, y j * (D.weight c * D.atom c i * N.co c j) := by
      intro c
      simp only [hz, dotProduct]
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [Finset.sum_congr rfl fun c _ => hpoint c, Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Finset.mul_sum, N.dependency i j, mul_zero]
  have hzsupp : ∀ c : Fin 6, c = f ∨ c = g ∨ c = w → z c = 0 := by
    intro c hc
    simp only [hz]
    rw [hcoRead c hc, mul_zero]
  have hzne : ∃ c : Fin 6, z c ≠ 0 := by
    by_contra hall
    push Not at hall
    have hread : ∀ c : Fin 6, N.co c ⬝ᵥ y = 0 := by
      intro c
      have h := hall c
      simp only [hz] at h
      exact (mul_eq_zero.mp h).resolve_left (D.weight_pos c).ne'
    have hself : y ⬝ᵥ y = 0 := by
      have hone : ((∑ c, D.weight c • atomMatrix (N.co c)) *ᵥ y) = y := by
        rw [N.coParseval, Matrix.one_mulVec]
      calc y ⬝ᵥ y = y ⬝ᵥ ((∑ c, D.weight c • atomMatrix (N.co c)) *ᵥ y) := by
            rw [hone]
        _ = ∑ c, y ⬝ᵥ ((D.weight c • atomMatrix (N.co c)) *ᵥ y) := by
            rw [Matrix.sum_mulVec, dotProduct_sum]
        _ = 0 := by
            refine Finset.sum_eq_zero fun c _ => ?_
            rw [Matrix.smul_mulVec, atomMatrix_mulVec, hread c, zero_smul,
              smul_zero, dotProduct_zero]
    exact hyne (eq_zero_of_dotProduct_self_eq_zero hself)
  have hthree : ∀ i : Fin 3,
      z a * D.atom a i + z b * D.atom b i + z e * D.atom e i = 0 := by
    intro i
    have hres : ∑ c ∈ ({a, b, e} : Finset (Fin 6)), z c * D.atom c i
        = ∑ c, z c * D.atom c i := by
      refine Finset.sum_subset (Finset.subset_univ _) fun c _ hout => ?_
      have hmem : c ≠ a ∧ c ≠ b ∧ c ≠ e := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hout
        tauto
      have hc : c = f ∨ c = g ∨ c = w := by
        rcases cover c with h | h | h | h | h | h
        · exact absurd h hmem.1
        · exact absurd h hmem.2.1
        · exact absurd h hmem.2.2
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      rw [hzsupp c hc, zero_mul]
    have h := hdep i
    rw [← hres, Finset.sum_insert (by simp [hab, hae]),
      Finset.sum_insert (by simp [hbe]), Finset.sum_singleton] at h
    linarith [h]
  obtain ⟨c0, hc0⟩ := hzne
  have hc0mem : c0 = a ∨ c0 = b ∨ c0 = e := by
    rcases cover c0 with h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact absurd (hzsupp c0 (Or.inl h)) hc0
    · exact absurd (hzsupp c0 (Or.inr (Or.inl h))) hc0
    · exact absurd (hzsupp c0 (Or.inr (Or.inr h))) hc0
  have hcoeffNe : (![z a, z b, z e] : Fin 3 → ℝ) ≠ 0 := by
    intro hcoeff
    have hza : z a = 0 := by
      have := congrFun hcoeff 0
      simpa using this
    have hzb : z b = 0 := by
      have := congrFun hcoeff 1
      simpa using this
    have hze : z e = 0 := by
      have := congrFun hcoeff 2
      simpa using this
    rcases hc0mem with rfl | rfl | rfl
    · exact hc0 hza
    · exact hc0 hzb
    · exact hc0 hze
  have hdetT : (Matrix.of ![D.atom a, D.atom b, D.atom e])ᵀ.det = 0 := by
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨![z a, z b, z e], hcoeffNe, ?_⟩
    funext i
    have h := hthree i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons, Pi.zero_apply]
    linarith [h]
  rw [tripleBracket, ← Matrix.det_transpose]
  exact hdetT

/-! ## The half-weight residual -/

/-- **THE HALF-WEIGHT NONBLIND RESIDUAL.**  The nonblind shared-pair residual
with the extra hypothesis that the private atom of the enemy has weight at
most one half. -/
def HalfWeightNonblindSharedPairCoexistenceEmptySixThree : Prop :=
  ∀ D : WeightedDesign 6 3, IsTie D → IsPrimitiveDesign D →
    (∀ x y : Fin 6, x ≠ y → 0 < pairGapMinor (D.atom x) (D.atom y)) →
    ∀ a b e w : Fin 6, a ≠ b → a ≠ e → b ≠ e → a ≠ w → b ≠ w → e ≠ w →
      2 * D.weight e ≤ 1 →
      tripleBracket (D.atom a) (D.atom b) (D.atom e) ≠ 0 →
      (subsetSum D ({a, b, e} : Finset (Fin 6)) - 1).det < 0 →
      Dominates D ({a, b, w} : Finset (Fin 6)) →
      ∀ probe : Fin 3 → ℝ, probe ≠ 0 →
        (subsetSum D ({a, b, w} : Finset (Fin 6)) - 1) *ᵥ probe = 0 →
        D.atom e ⬝ᵥ probe ≠ 0 → False

/-- **THE SHARP SWAP HALVES THE RESIDUAL.**  Under the global strict pair
target, the half-weight residual gives the full nonblind residual: a
coexistence whose enemy-private atom is heavier than one half transports to
the sharp design, where the two private atoms interchange. -/
theorem nonblindSharedPairCoexistenceEmpty_of_halfWeight
    (hpositive : PairMinorPositiveSixThree)
    (hhalf : HalfWeightNonblindSharedPairCoexistenceEmptySixThree) :
    NonblindSharedPairCoexistenceEmptySixThree := by
  intro D htie hprim hstrict a b e w hab hae hbe haw hbw hew hbr hneg hdom
    probe hprobe hnull hread
  by_cases hwt : 2 * D.weight e ≤ 1
  · exact hhalf D htie hprim hstrict a b e w hab hae hbe haw hbw hew hwt
      hbr hneg hdom probe hprobe hnull hread
  · push Not at hwt
    classical
    obtain ⟨N⟩ : Nonempty (NaimarkDual D 3) := exists_naimarkDual D (by norm_num)
    obtain ⟨F⟩ := exists_sharpFrame N (by norm_num)
    set Ds := naimarkSharpDesign F (by norm_num : (2 : ℕ) ≤ 6) with hDs
    have htieS : IsTie Ds := isTie_naimarkSharpDesign_of_isTie F _ htie
    have hprimS : IsPrimitiveDesign Ds :=
      isPrimitiveDesign_naimarkSharpDesign_of_isPrimitiveDesign_of_isTie
        D N F (by norm_num) hprim htie
    have hstrictS := hpositive Ds htieS hprimS
    -- the two outside labels
    have hcardFour : ({a, b, e, w} : Finset (Fin 6)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, hae, haw]),
        Finset.card_insert_of_notMem (by simp [hbe, hbw]),
        Finset.card_insert_of_notMem (by simp [hew]), Finset.card_singleton]
    have hcardTwo : (({a, b, e, w} : Finset (Fin 6))ᶜ).card = 2 := by
      rw [Finset.card_compl, hcardFour, Fintype.card_fin]
    obtain ⟨f, g, hfg, hset⟩ := Finset.card_eq_two.mp hcardTwo
    have hfmem : f ∈ (({a, b, e, w} : Finset (Fin 6))ᶜ) := by
      rw [hset]
      simp
    have hgmem : g ∈ (({a, b, e, w} : Finset (Fin 6))ᶜ) := by
      rw [hset]
      simp
    have hf : f ≠ a ∧ f ≠ b ∧ f ≠ e ∧ f ≠ w := by
      simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton] at hfmem
      tauto
    have hg : g ≠ a ∧ g ≠ b ∧ g ≠ e ∧ g ≠ w := by
      simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton] at hgmem
      tauto
    -- the six labels enumerate `Fin 6`
    have cover : ∀ c : Fin 6, c = a ∨ c = b ∨ c = e ∨ c = f ∨ c = g ∨ c = w := by
      intro c
      by_cases hc : c ∈ ({a, b, e, w} : Finset (Fin 6))
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        tauto
      · have hcompl : c ∈ (({a, b, e, w} : Finset (Fin 6))ᶜ) :=
          Finset.mem_compl.mpr hc
        rw [hset] at hcompl
        simp only [Finset.mem_insert, Finset.mem_singleton] at hcompl
        tauto
    -- the two complements
    have hcomplDom : (({a, b, w} : Finset (Fin 6))ᶜ) = {f, g, e} := by
      ext c
      simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hc
        push Not at hc
        rcases cover c with rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd rfl hc.1
        · exact absurd rfl hc.2.1
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact absurd rfl hc.2.2
      · rintro (rfl | rfl | rfl)
        · push Not
          exact ⟨hf.1, hf.2.1, hf.2.2.2⟩
        · push Not
          exact ⟨hg.1, hg.2.1, hg.2.2.2⟩
        · push Not
          exact ⟨hae.symm, hbe.symm, hew⟩
    have hcomplEnemy : (({a, b, e} : Finset (Fin 6))ᶜ) = {f, g, w} := by
      ext c
      simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hc
        push Not at hc
        rcases cover c with rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd rfl hc.1
        · exact absurd rfl hc.2.1
        · exact absurd rfl hc.2.2
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · rintro (rfl | rfl | rfl)
        · push Not
          exact ⟨hf.1, hf.2.1, hf.2.2.1⟩
        · push Not
          exact ⟨hg.1, hg.2.1, hg.2.2.1⟩
        · push Not
          exact ⟨haw.symm, hbw.symm, hew.symm⟩
    -- the dominator transports to the complement
    have hdomS : Dominates Ds ({f, g, e} : Finset (Fin 6)) := by
      have hflip := (dominates_iff_dominates_naimarkSharpDesign_compl_finset
        F (by norm_num) ({a, b, w} : Finset (Fin 6))
        (card_triple_eq hab haw hbw)).mp hdom
      rwa [hcomplDom] at hflip
    -- the enemy complement does not dominate the sharp design
    have hnotdomS : ¬ Dominates Ds ({f, g, w} : Finset (Fin 6)) := by
      intro hdomW
      have hback : Dominates D ({a, b, e} : Finset (Fin 6)) := by
        refine (dominates_iff_dominates_naimarkSharpDesign_compl_finset
          F (by norm_num) ({a, b, e} : Finset (Fin 6))
          (card_triple_eq hab hae hbe)).mpr ?_
        rwa [hcomplEnemy]
      have hpsd : (subsetSum D ({a, b, e} : Finset (Fin 6)) - 1).PosSemidef := hback
      have hdetNonneg := hpsd.det_nonneg
      linarith
    -- the bracket transports through the complement
    have hbrS : tripleBracket (Ds.atom f) (Ds.atom g) (Ds.atom w) ≠ 0 := by
      intro hz
      refine hbr (tripleBracket_compl_eq_zero_of_naimarkSharp_bracket_eq_zero
        F cover hab hae hbe ?_)
      rw [hDs] at hz
      simpa using hz
    -- the trichotomy at the sharp design gives the enemy
    have hfw : f ≠ w := hf.2.2.2
    have hgw : g ≠ w := hg.2.2.2
    rcases triple_trichotomy_of_isTie_of_pairGapMinor_pos Ds htieS hprimS
      hstrictS hfg hfw hgw with hd | ⟨hnegS, _⟩ | hz
    · exact hnotdomS hd
    · -- the swapped coexistence, with the private atoms interchanged
      have hweightW : 2 * Ds.weight w ≤ 1 := by
        have hpair : D.weight e + D.weight w ≤ 1 := by
          have hsum : ∑ c ∈ ({e, w} : Finset (Fin 6)), D.weight c
              ≤ ∑ c, D.weight c :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun c _ _ => (D.weight_pos c).le
          rw [Finset.sum_insert (by simp [hew]), Finset.sum_singleton,
            D.weight_sum_one] at hsum
          exact hsum
        have hws : Ds.weight w = D.weight w := rfl
        rw [hws]
        linarith
      have hfe : f ≠ e := hf.2.2.1
      have hge : g ≠ e := hg.2.2.1
      obtain ⟨probeS, hprobeS, hnullS, hreadS⟩ :=
        exists_nonblind_nullProbe_of_sharedPair_of_pairMinorPositive
          hpositive Ds htieS hprimS hfg hfw hgw hfe hge hew.symm hdomS
      exact hhalf Ds htieS hprimS hstrictS f g w e hfg hfw hgw hfe hge
        hew.symm hweightW hbrS hnegS hdomS probeS hprobeS hnullS hreadS
    · exact hbrS hz

end Gtz
