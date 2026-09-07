import Gtz.Wave.PositiveTightSpan

/-!
# At least five positive multipliers at a count-six crux

`Gtz.SixThreeCrux.four_le_card_filter_pos_multiplier` gives four positive multipliers at every
stationary datum with a negative level.  At a count-six crux the floor is five: exactly four
positive blocks are impossible.  The proof is first order and uses three landed crux facts: the
positive tight vectors span (`Gtz.positiveSpanSixThree`), the design is stress-free
(`Gtz.SixThreeCrux.isStressFreeDesign`), and the block row law of a commuting assembly
(`Gtz.sum_ite_mem_mul_eq_weight_mul_sum`).

## The geometry

Write `a_T = Vᵀ y_T` for the tight vectors in the range frame, `Ra = Σ_T μ_T a_T a_Tᵀ`, and
`u_c = Ra v_c` for the frame row `v_c = √t_c g_c` of an atom.  The row law says
`Σ_{T ∋ c} μ_T (P y_T)_c a_T = w_c u_c` and `Σ_{T ∌ c} μ_T (P y_T)_c a_T = (1 - w_c) u_c`, so `u_c`
lies in the span of the positive tight vectors through `c` AND in the span of those away from
`c`.  With four positive blocks that span `ℝ³`, the two spans meet in a line
(`exists_line_of_pattern`, by cross products).  Two atoms with the same block pattern, or with
complementary patterns, then have parallel `u`, so parallel frame rows, so parallel atoms, and a
parallel pair is a stress.  The pattern of an atom is the set of positive blocks through it.

## The combinatorics

The patterns are nonempty proper subsets of the four positive blocks, and two atoms never share a
pattern up to complement.  The seven pattern classes (`{i} ~ [4] \ {i}` and `{ij} ~ {kl}`) must
host six atoms with every block of size three (`false_of_pattern_classes`): with `n_k` atoms of
pattern size `k`, `n_1 + n_2 + n_3 = 6`, `n_1 + 2 n_2 + 3 n_3 = 12`, `n_1 + n_3 ≤ 4` and `n_2 ≤ 3`
force `(n_1, n_2, n_3) = (2, 2, 2)`, and then the two pair-pattern atoms avoid the two singleton
atoms and carry the same pattern.

## Measured

Every count-six datum of the census has all six multipliers positive; the one datum with four
positive blocks is the count-five orbit at `(2 - √5)/6` with a singular `Ra`, as the theorem
demands (`qcoord_supportfloor.log`).
-/

namespace Gtz

open Matrix

/-! ## 1. Cross products in `ℝ³` -/

/-- A vector whose cross product with a nonzero vector vanishes is a multiple of it. -/
theorem exists_eq_smul_of_cross_eq_zero {x y : Fin 3 → ℝ} (hxy : x ⨯₃ y = 0) (hy : y ≠ 0) :
    ∃ lam : ℝ, x = lam • y := by
  have hyy : y ⬝ᵥ y ≠ 0 := fun h => hy (dotProduct_self_eq_zero.mp h)
  have hlag : (x ⬝ᵥ x) * (y ⬝ᵥ y) - (x ⬝ᵥ y) * (x ⬝ᵥ y) = 0 := by
    have h := cross_dot_cross x y x y
    rw [hxy, dotProduct_zero, dotProduct_comm y x] at h
    linarith [h]
  have hz : ((y ⬝ᵥ y) • x - (x ⬝ᵥ y) • y) ⬝ᵥ ((y ⬝ᵥ y) • x - (x ⬝ᵥ y) • y) = 0 := by
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [dotProduct_comm y x]
    linear_combination (y ⬝ᵥ y) * hlag
  have hx : (y ⬝ᵥ y) • x = (x ⬝ᵥ y) • y := sub_eq_zero.mp (dotProduct_self_eq_zero.mp hz)
  refine ⟨(x ⬝ᵥ y) / (y ⬝ᵥ y), ?_⟩
  ext i
  have hi := congrFun hx i
  simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢
  field_simp
  linarith [hi]

/-- A vector orthogonal to two vectors with a nonzero cross product is a multiple of that
cross product. -/
theorem exists_eq_smul_cross_of_perp {x u v : Fin 3 → ℝ} (hu : x ⬝ᵥ u = 0) (hv : x ⬝ᵥ v = 0)
    (huv : u ⨯₃ v ≠ 0) : ∃ lam : ℝ, x = lam • (u ⨯₃ v) := by
  refine exists_eq_smul_of_cross_eq_zero ?_ huv
  rw [cross_cross_eq_smul_sub_smul', hv, dotProduct_comm u x, hu, zero_smul, zero_smul, sub_zero]

/-- A combination of two vectors is orthogonal to their cross product. -/
theorem add_smul_dotProduct_cross (α β : ℝ) (u v : Fin 3 → ℝ) :
    (α • u + β • v) ⬝ᵥ (u ⨯₃ v) = 0 := by
  rw [add_dotProduct, smul_dotProduct, smul_dotProduct, dot_self_cross, dot_cross_self]
  simp

/-! ## 2. The line of a two-part pattern -/

/-- `x` is a combination of the vectors `a T`, `T ∈ S`. -/
def InSpan (a : Finset (Fin 6) → (Fin 3 → ℝ)) (S : Finset (Finset (Fin 6))) (x : Fin 3 → ℝ) :
    Prop :=
  ∃ coeff : Finset (Fin 6) → ℝ, x = ∑ T ∈ S, coeff T • a T

/-- **THE LINE OF A PATTERN.**  Four vectors that span `ℝ³`, split by a nonempty proper subset
`S` of their index set: every vector in the span of the `S` part and in the span of the other
part is a multiple of one fixed nonzero vector. -/
theorem exists_line_of_pattern (a : Finset (Fin 6) → (Fin 3 → ℝ))
    {pos S : Finset (Finset (Fin 6))} (hpos : pos.card = 4) (hS : S ⊆ pos)
    (hS1 : 1 ≤ S.card) (hS3 : S.card ≤ 3) (hne : ∀ T ∈ pos, a T ≠ 0)
    (hspan : ∀ normal : Fin 3 → ℝ, (∀ T ∈ pos, normal ⬝ᵥ a T = 0) → normal = 0) :
    ∃ line : Fin 3 → ℝ, line ≠ 0 ∧ ∀ x : Fin 3 → ℝ,
      InSpan a S x → InSpan a (pos \ S) x → ∃ lam : ℝ, x = lam • line := by
  classical
  have hcomp : (pos \ S).card = 4 - S.card := by
    rw [Finset.card_sdiff_of_subset hS, hpos]
  -- a singleton part gives its vector as the line
  have hsingle : ∀ {U : Finset (Finset (Fin 6))} (T : Finset (Fin 6)), U = {T} → T ∈ pos →
      ∀ x, InSpan a U x → ∃ lam : ℝ, x = lam • a T := by
    intro U T hU hT x hx
    obtain ⟨coeff, hcoeff⟩ := hx
    exact ⟨coeff T, by rw [hcoeff, hU, Finset.sum_singleton]⟩
  rcases Nat.lt_or_ge S.card 2 with hlt | hge
  · -- `S = {T}`
    have h1 : S.card = 1 := by omega
    obtain ⟨T, hT⟩ := Finset.card_eq_one.mp h1
    have hTpos : T ∈ pos := hS (by rw [hT]; exact Finset.mem_singleton_self T)
    exact ⟨a T, hne T hTpos, fun x hx _ => hsingle T hT hTpos x hx⟩
  rcases Nat.lt_or_ge S.card 3 with hlt3 | hge3
  · -- `S = {i, j}` and `pos \ S = {k, l}`
    have h2 : S.card = 2 := by omega
    have h2' : (pos \ S).card = 2 := by omega
    obtain ⟨i, j, hij, hSij⟩ := Finset.card_eq_two.mp h2
    obtain ⟨k, l, hkl, hSkl⟩ := Finset.card_eq_two.mp h2'
    have hi : i ∈ pos := hS (by rw [hSij]; simp)
    have hj : j ∈ pos := hS (by rw [hSij]; simp)
    have hk : k ∈ pos := (Finset.mem_sdiff.mp (by rw [hSkl]; simp : k ∈ pos \ S)).1
    have hl : l ∈ pos := (Finset.mem_sdiff.mp (by rw [hSkl]; simp : l ∈ pos \ S)).1
    -- representations of a vector in the two spans
    have hrepS : ∀ x, InSpan a S x → ∃ α β : ℝ, x = α • a i + β • a j := by
      intro x hx
      obtain ⟨coeff, hcoeff⟩ := hx
      exact ⟨coeff i, coeff j, by rw [hcoeff, hSij, Finset.sum_pair hij]⟩
    have hrepC : ∀ x, InSpan a (pos \ S) x → ∃ γ δ : ℝ, x = γ • a k + δ • a l := by
      intro x hx
      obtain ⟨coeff, hcoeff⟩ := hx
      exact ⟨coeff k, coeff l, by rw [hcoeff, hSkl, Finset.sum_pair hkl]⟩
    by_cases hn1 : a i ⨯₃ a j = 0
    · -- the two vectors of `S` are parallel: the line is `a i`
      have hji : a j ⨯₃ a i = 0 := by rw [← cross_anticomm, hn1, neg_zero]
      obtain ⟨lam, hlam⟩ := exists_eq_smul_of_cross_eq_zero hji (hne i hi)
      refine ⟨a i, hne i hi, fun x hx _ => ?_⟩
      obtain ⟨α, β, hαβ⟩ := hrepS x hx
      exact ⟨α + β * lam, by rw [hαβ, hlam, smul_smul, ← add_smul]⟩
    by_cases hn2 : a k ⨯₃ a l = 0
    · have hlk : a l ⨯₃ a k = 0 := by rw [← cross_anticomm, hn2, neg_zero]
      obtain ⟨lam, hlam⟩ := exists_eq_smul_of_cross_eq_zero hlk (hne k hk)
      refine ⟨a k, hne k hk, fun x _ hx => ?_⟩
      obtain ⟨γ, δ, hγδ⟩ := hrepC x hx
      exact ⟨γ + δ * lam, by rw [hγδ, hlam, smul_smul, ← add_smul]⟩
    by_cases hn12 : (a i ⨯₃ a j) ⨯₃ (a k ⨯₃ a l) = 0
    · -- the two planes coincide: their common normal kills all four vectors
      exfalso
      obtain ⟨lam, hlam⟩ := exists_eq_smul_of_cross_eq_zero hn12 hn2
      refine hn1 (hspan (a i ⨯₃ a j) fun T hT => ?_)
      have hTmem : T ∈ S ∨ T ∈ pos \ S := by
        by_cases hTS : T ∈ S
        · exact Or.inl hTS
        · exact Or.inr (Finset.mem_sdiff.mpr ⟨hT, hTS⟩)
      rcases hTmem with hTS | hTC
      · rw [hSij, Finset.mem_insert, Finset.mem_singleton] at hTS
        rcases hTS with rfl | rfl
        · rw [dotProduct_comm]; exact dot_self_cross _ _
        · rw [dotProduct_comm]; exact dot_cross_self _ _
      · rw [hSkl, Finset.mem_insert, Finset.mem_singleton] at hTC
        have hperp : ∀ T', T' = k ∨ T' = l → (a k ⨯₃ a l) ⬝ᵥ a T' = 0 := by
          intro T' hT'
          rcases hT' with rfl | rfl
          · rw [dotProduct_comm]; exact dot_self_cross _ _
          · rw [dotProduct_comm]; exact dot_cross_self _ _
        rw [hlam, smul_dotProduct, hperp T hTC, smul_zero]
    · -- the two planes meet in the line of the cross product of their normals
      refine ⟨(a i ⨯₃ a j) ⨯₃ (a k ⨯₃ a l), hn12, fun x hx hx' => ?_⟩
      obtain ⟨α, β, hαβ⟩ := hrepS x hx
      obtain ⟨γ, δ, hγδ⟩ := hrepC x hx'
      refine exists_eq_smul_cross_of_perp ?_ ?_ hn12
      · rw [hαβ]; exact add_smul_dotProduct_cross α β (a i) (a j)
      · rw [hγδ]; exact add_smul_dotProduct_cross γ δ (a k) (a l)
  · -- `S` has three blocks and `pos \ S = {T}`
    have h3 : S.card = 3 := by omega
    have h1 : (pos \ S).card = 1 := by omega
    obtain ⟨T, hT⟩ := Finset.card_eq_one.mp h1
    have hTpos : T ∈ pos :=
      (Finset.mem_sdiff.mp (by rw [hT]; exact Finset.mem_singleton_self T : T ∈ pos \ S)).1
    exact ⟨a T, hne T hTpos, fun x _ hx => hsingle T hT hTpos x hx⟩

/-! ## 3. The pattern classes cannot host six atoms -/

/-- **THE PATTERN COUNT.**  Six atoms with patterns in the nonempty proper subsets of a
four-element block set, no two patterns equal or complementary, cannot give every block exactly
three atoms. -/
theorem false_of_pattern_classes {pos : Finset (Finset (Fin 6))} (hpos : pos.card = 4)
    (B : Fin 6 → Finset (Finset (Fin 6))) (hsub : ∀ c, B c ⊆ pos)
    (hne : ∀ c, B c ≠ ∅) (hnfull : ∀ c, B c ≠ pos)
    (hdist : ∀ c d, c ≠ d → B c ≠ B d ∧ B c ≠ pos \ B d)
    (hblock : ∀ T ∈ pos, (Finset.univ.filter fun c => T ∈ B c).card = 3) : False := by
  classical
  -- every pattern has one, two or three blocks
  have hcard : ∀ c, 1 ≤ (B c).card ∧ (B c).card ≤ 3 := by
    intro c
    have hle : (B c).card ≤ pos.card := Finset.card_le_card (hsub c)
    refine ⟨Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (hne c)), ?_⟩
    by_contra hlt
    exact hnfull c (Finset.eq_of_subset_of_card_le (hsub c) (by omega))
  -- the total incidence is twelve
  have hincidence : ∑ c, (B c).card = 12 := by
    have hfilter : ∀ c, (B c).card = ∑ T ∈ pos, if T ∈ B c then 1 else 0 := by
      intro c
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (hsub c)]
    simp_rw [hfilter]
    rw [Finset.sum_comm]
    have hinner : ∀ T ∈ pos, (∑ c : Fin 6, if T ∈ B c then 1 else 0) = 3 := by
      intro T hT
      rw [← Finset.card_filter]
      exact hblock T hT
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, hpos]
    rfl
  -- the three classes of atoms by pattern size
  set S1 := Finset.univ.filter fun c : Fin 6 => (B c).card = 1 with hS1
  set S2 := Finset.univ.filter fun c : Fin 6 => (B c).card = 2 with hS2
  set S3 := Finset.univ.filter fun c : Fin 6 => (B c).card = 3 with hS3
  have hsplit : ∀ c : Fin 6, (B c).card
      = (if (B c).card = 1 then 1 else 0) + 2 * (if (B c).card = 2 then 1 else 0)
        + 3 * (if (B c).card = 3 then 1 else 0) := by
    intro c
    obtain ⟨h1, h3⟩ := hcard c
    rcases (show (B c).card = 1 ∨ (B c).card = 2 ∨ (B c).card = 3 by omega) with h | h | h <;>
      simp [h]
  have hone : ∀ c : Fin 6, (1 : ℕ)
      = (if (B c).card = 1 then 1 else 0) + (if (B c).card = 2 then 1 else 0)
        + (if (B c).card = 3 then 1 else 0) := by
    intro c
    obtain ⟨h1, h3⟩ := hcard c
    rcases (show (B c).card = 1 ∨ (B c).card = 2 ∨ (B c).card = 3 by omega) with h | h | h <;>
      simp [h]
  have hcount12 : S1.card + 2 * S2.card + 3 * S3.card = 12 := by
    rw [← hincidence, Finset.sum_congr rfl fun c _ => hsplit c, Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hS1, hS2, hS3,
      Finset.card_filter, Finset.card_filter, Finset.card_filter]
  have hcount6 : S1.card + S2.card + S3.card = 6 := by
    have h6 : (∑ c : Fin 6, (1 : ℕ)) = 6 := by simp
    calc S1.card + S2.card + S3.card = ∑ c : Fin 6, (1 : ℕ) := by
          rw [Finset.sum_congr rfl fun c _ => hone c, Finset.sum_add_distrib,
            Finset.sum_add_distrib, hS1, hS2, hS3, Finset.card_filter, Finset.card_filter,
            Finset.card_filter]
      _ = 6 := h6
  -- at most four atoms have a singleton or a triple pattern
  have h13 : S1.card + S3.card ≤ 4 := by
    set S13 := Finset.univ.filter fun c : Fin 6 => (B c).card = 1 ∨ (B c).card = 3 with hS13
    have hunion : S13.card = S1.card + S3.card := by
      rw [hS13, hS1, hS3, Finset.card_filter, Finset.card_filter, Finset.card_filter,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases h1 : (B c).card = 1
      · have h3 : (B c).card ≠ 3 := by omega
        simp [h1]
      · by_cases h3 : (B c).card = 3
        · simp [h3]
        · simp [h1, h3]
    rw [← hunion]
    have hchoose : (pos.powersetCard 1).card = 4 := by
      rw [Finset.card_powersetCard, hpos]
      rfl
    rw [← hchoose]
    refine Finset.card_le_card_of_injOn (fun c => if (B c).card = 1 then B c else pos \ B c)
      ?_ ?_
    · intro c hc
      rw [Finset.mem_coe, hS13, Finset.mem_filter] at hc
      obtain ⟨-, hc⟩ := hc
      rw [Finset.mem_coe, Finset.mem_powersetCard]
      beta_reduce
      rcases hc with h1 | h3
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
        exact ⟨hsub c, h1⟩
      · have hne1 : (B c).card ≠ 1 := by omega
        rw [ite_eq_right_of_eq_false _ _ (eq_false hne1)]
        refine ⟨Finset.sdiff_subset, ?_⟩
        rw [Finset.card_sdiff_of_subset (hsub c), hpos, h3]
    · intro c hc d hd heq
      by_contra hcd
      rw [Finset.mem_coe, hS13, Finset.mem_filter] at hc hd
      obtain ⟨-, hc⟩ := hc
      obtain ⟨-, hd⟩ := hd
      simp only at heq
      rcases hc with h1c | h3c <;> rcases hd with h1d | h3d
      · simp only [h1c, h1d, ↓reduceIte] at heq
        exact (hdist c d hcd).1 heq
      · have hne1 : (B d).card ≠ 1 := by omega
        simp only [h1c, hne1, ↓reduceIte] at heq
        exact (hdist c d hcd).2 heq
      · have hne1 : (B c).card ≠ 1 := by omega
        simp only [hne1, h1d, ↓reduceIte] at heq
        exact (hdist d c (Ne.symm hcd)).2 heq.symm
      · have hne1 : (B c).card ≠ 1 := by omega
        have hne1' : (B d).card ≠ 1 := by omega
        simp only [hne1, hne1', ↓reduceIte] at heq
        have hBc : B c = B d := by
          rw [← Finset.sdiff_sdiff_eq_self (hsub c), heq, Finset.sdiff_sdiff_eq_self (hsub d)]
        exact (hdist c d hcd).1 hBc
  -- at most three atoms have a pair pattern
  have h2 : S2.card ≤ 3 := by
    obtain ⟨T0, hT0⟩ : pos.Nonempty := Finset.card_pos.mp (by omega)
    have hchoose : ((pos.erase T0).powersetCard 1).card = 3 := by
      rw [Finset.card_powersetCard, Finset.card_erase_of_mem hT0, hpos]
      rfl
    rw [← hchoose]
    -- the side of the pattern that contains `T0`, with `T0` removed
    have hside : ∀ c ∈ S2, T0 ∈ (if T0 ∈ B c then B c else pos \ B c)
        ∧ (if T0 ∈ B c then B c else pos \ B c) ⊆ pos
        ∧ (if T0 ∈ B c then B c else pos \ B c).card = 2 := by
      intro c hc
      have hc2 : (B c).card = 2 := (Finset.mem_filter.mp hc).2
      by_cases hin : T0 ∈ B c
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hin)]
        exact ⟨hin, hsub c, hc2⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hin)]
        refine ⟨Finset.mem_sdiff.mpr ⟨hT0, hin⟩, Finset.sdiff_subset, ?_⟩
        rw [Finset.card_sdiff_of_subset (hsub c), hpos, hc2]
    refine Finset.card_le_card_of_injOn
      (fun c => (if T0 ∈ B c then B c else pos \ B c).erase T0) ?_ ?_
    · intro c hc
      rw [Finset.mem_coe] at hc
      obtain ⟨hmem, hsubpos, hcard2⟩ := hside c hc
      rw [Finset.mem_coe, Finset.mem_powersetCard]
      refine ⟨Finset.erase_subset_erase T0 hsubpos, ?_⟩
      rw [Finset.card_erase_of_mem hmem, hcard2]
    · intro c hc d hd heq
      rw [Finset.mem_coe] at hc hd
      obtain ⟨hmemc, -, -⟩ := hside c hc
      obtain ⟨hmemd, -, -⟩ := hside d hd
      simp only at heq
      have hsides : (if T0 ∈ B c then B c else pos \ B c) = (if T0 ∈ B d then B d else pos \ B d) := by
        rw [← Finset.insert_erase hmemc, heq, Finset.insert_erase hmemd]
      by_contra hcd
      by_cases hinc : T0 ∈ B c <;> by_cases hind : T0 ∈ B d
      · simp only [hinc, hind, ↓reduceIte] at hsides
        exact (hdist c d hcd).1 hsides
      · simp only [hinc, hind, ↓reduceIte] at hsides
        exact (hdist c d hcd).2 hsides
      · simp only [hinc, hind, ↓reduceIte] at hsides
        exact (hdist d c (Ne.symm hcd)).2 hsides.symm
      · simp only [hinc, hind, ↓reduceIte] at hsides
        have hBc : B c = B d := by
          rw [← Finset.sdiff_sdiff_eq_self (hsub c), hsides, Finset.sdiff_sdiff_eq_self (hsub d)]
        exact (hdist c d hcd).1 hBc
  -- the counts are two, two, two
  have hn1 : S1.card = 2 := by omega
  have hn2 : S2.card = 2 := by omega
  have hn3 : S3.card = 2 := by omega
  obtain ⟨p1, p2, hp, hS1eq⟩ := Finset.card_eq_two.mp hn1
  obtain ⟨q1, q2, hq, hS3eq⟩ := Finset.card_eq_two.mp hn3
  obtain ⟨r1, r2, hr, hS2eq⟩ := Finset.card_eq_two.mp hn2
  have hmemS1 : ∀ c, c ∈ S1 ↔ (B c).card = 1 := fun c => by
    rw [hS1, Finset.mem_filter]; simp
  have hmemS2 : ∀ c, c ∈ S2 ↔ (B c).card = 2 := fun c => by
    rw [hS2, Finset.mem_filter]; simp
  have hmemS3 : ∀ c, c ∈ S3 ↔ (B c).card = 3 := fun c => by
    rw [hS3, Finset.mem_filter]; simp
  have hp1 : (B p1).card = 1 := (hmemS1 p1).mp (by rw [hS1eq]; simp)
  have hp2 : (B p2).card = 1 := (hmemS1 p2).mp (by rw [hS1eq]; simp)
  have hq1 : (B q1).card = 3 := (hmemS3 q1).mp (by rw [hS3eq]; simp)
  have hq2 : (B q2).card = 3 := (hmemS3 q2).mp (by rw [hS3eq]; simp)
  have hr1 : (B r1).card = 2 := (hmemS2 r1).mp (by rw [hS2eq]; simp)
  have hr2 : (B r2).card = 2 := (hmemS2 r2).mp (by rw [hS2eq]; simp)
  obtain ⟨Ta, hTa⟩ := Finset.card_eq_one.mp hp1
  obtain ⟨Tb, hTb⟩ := Finset.card_eq_one.mp hp2
  have hq1c : (pos \ B q1).card = 1 := by rw [Finset.card_sdiff_of_subset (hsub q1), hpos, hq1]
  have hq2c : (pos \ B q2).card = 1 := by rw [Finset.card_sdiff_of_subset (hsub q2), hpos, hq2]
  obtain ⟨Te, hTe⟩ := Finset.card_eq_one.mp hq1c
  obtain ⟨Tf, hTf⟩ := Finset.card_eq_one.mp hq2c
  have hTapos : Ta ∈ pos := hsub p1 (by rw [hTa]; exact Finset.mem_singleton_self Ta)
  have hTbpos : Tb ∈ pos := hsub p2 (by rw [hTb]; exact Finset.mem_singleton_self Tb)
  -- the singleton blocks differ from the missing blocks of the triple atoms
  have hp1q1 : p1 ≠ q1 := fun h => by rw [h] at hp1; omega
  have hp1q2 : p1 ≠ q2 := fun h => by rw [h] at hp1; omega
  have hp2q1 : p2 ≠ q1 := fun h => by rw [h] at hp2; omega
  have hp2q2 : p2 ≠ q2 := fun h => by rw [h] at hp2; omega
  have hTaTe : Ta ≠ Te := by
    intro h
    exact (hdist p1 q1 hp1q1).2 (by rw [hTa, hTe, h])
  have hTaTf : Ta ≠ Tf := by
    intro h
    exact (hdist p1 q2 hp1q2).2 (by rw [hTa, hTf, h])
  have hTbTe : Tb ≠ Te := by
    intro h
    exact (hdist p2 q1 hp2q1).2 (by rw [hTb, hTe, h])
  have hTbTf : Tb ≠ Tf := by
    intro h
    exact (hdist p2 q2 hp2q2).2 (by rw [hTb, hTf, h])
  have hTaTb : Ta ≠ Tb := by
    intro h
    exact (hdist p1 p2 hp).1 (by rw [hTa, hTb, h])
  -- membership of the singleton blocks in the triple patterns
  have hmemq : ∀ T q Tq, T ∈ pos → pos \ B q = {Tq} → T ≠ Tq → T ∈ B q := by
    intro T q Tq hT hq hne
    by_contra hnot
    have : T ∈ pos \ B q := Finset.mem_sdiff.mpr ⟨hT, hnot⟩
    rw [hq, Finset.mem_singleton] at this
    exact hne this
  -- a singleton block is covered by its atom and the two triple atoms, and by nothing else
  have hcover : ∀ T p q1' q2', T ∈ pos → B p = {T} → T ∈ B q1' → T ∈ B q2' →
      p ≠ q1' → p ≠ q2' → q1' ≠ q2' → ∀ r, r ≠ p → r ≠ q1' → r ≠ q2' → T ∉ B r := by
    intro T p q1' q2' hT hBp hq1' hq2' hpq1 hpq2 hq12 r hrp hrq1 hrq2 hTr
    have hsubset : ({p, q1', q2'} : Finset (Fin 6)) ⊆ Finset.univ.filter fun c => T ∈ B c := by
      intro c hc
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ c, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl
      · rw [hBp]; exact Finset.mem_singleton_self T
      · exact hq1'
      · exact hq2'
    have hcard3 : ({p, q1', q2'} : Finset (Fin 6)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hq12]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hpq1, hpq2⟩
    have heq : ({p, q1', q2'} : Finset (Fin 6)) = Finset.univ.filter fun c => T ∈ B c :=
      Finset.eq_of_subset_of_card_le hsubset (by rw [hblock T hT, hcard3])
    have hr : r ∈ ({p, q1', q2'} : Finset (Fin 6)) := by
      rw [heq, Finset.mem_filter]
      exact ⟨Finset.mem_univ r, hTr⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with h | h | h
    · exact hrp h
    · exact hrq1 h
    · exact hrq2 h
  have hr1p1 : r1 ≠ p1 := fun h => by rw [h] at hr1; omega
  have hr1p2 : r1 ≠ p2 := fun h => by rw [h] at hr1; omega
  have hr1q1 : r1 ≠ q1 := fun h => by rw [h] at hr1; omega
  have hr1q2 : r1 ≠ q2 := fun h => by rw [h] at hr1; omega
  have hr2p1 : r2 ≠ p1 := fun h => by rw [h] at hr2; omega
  have hr2p2 : r2 ≠ p2 := fun h => by rw [h] at hr2; omega
  have hr2q1 : r2 ≠ q1 := fun h => by rw [h] at hr2; omega
  have hr2q2 : r2 ≠ q2 := fun h => by rw [h] at hr2; omega
  have hTaq1 : Ta ∈ B q1 := hmemq Ta q1 Te hTapos hTe hTaTe
  have hTaq2 : Ta ∈ B q2 := hmemq Ta q2 Tf hTapos hTf hTaTf
  have hTbq1 : Tb ∈ B q1 := hmemq Tb q1 Te hTbpos hTe hTbTe
  have hTbq2 : Tb ∈ B q2 := hmemq Tb q2 Tf hTbpos hTf hTbTf
  have hTar1 : Ta ∉ B r1 := hcover Ta p1 q1 q2 hTapos hTa hTaq1 hTaq2 hp1q1 hp1q2 hq r1 hr1p1 hr1q1 hr1q2
  have hTar2 : Ta ∉ B r2 := hcover Ta p1 q1 q2 hTapos hTa hTaq1 hTaq2 hp1q1 hp1q2 hq r2 hr2p1 hr2q1 hr2q2
  have hTbr1 : Tb ∉ B r1 := hcover Tb p2 q1 q2 hTbpos hTb hTbq1 hTbq2 hp2q1 hp2q2 hq r1 hr1p2 hr1q1 hr1q2
  have hTbr2 : Tb ∉ B r2 := hcover Tb p2 q1 q2 hTbpos hTb hTbq1 hTbq2 hp2q1 hp2q2 hq r2 hr2p2 hr2q1 hr2q2
  -- both pair patterns are the two blocks other than `Ta` and `Tb`
  have hrest : (pos \ {Ta, Tb}).card = 2 := by
    have hsubpos : ({Ta, Tb} : Finset (Finset (Fin 6))) ⊆ pos := by
      intro T hT
      simp only [Finset.mem_insert, Finset.mem_singleton] at hT
      rcases hT with rfl | rfl
      · exact hTapos
      · exact hTbpos
    rw [Finset.card_sdiff_of_subset hsubpos, hpos, Finset.card_pair hTaTb]
  have hpattern : ∀ r, (B r).card = 2 → Ta ∉ B r → Tb ∉ B r → B r = pos \ {Ta, Tb} := by
    intro r hr2 hTar hTbr
    refine Finset.eq_of_subset_of_card_le ?_ (by rw [hrest, hr2])
    intro T hT
    rw [Finset.mem_sdiff]
    refine ⟨hsub r hT, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => hTar (h ▸ hT), fun h => hTbr (h ▸ hT)⟩
  exact (hdist r1 r2 hr).1 (by rw [hpattern r1 hr1 hTar1 hTbr1, hpattern r2 hr2 hTar2 hTbr2])

/-! ## 4. The frame, the tight vectors and the atom vectors at a crux -/

/-- The chart image of a vector, read through the frame row of an atom. -/
theorem chart_mulVec_eq_row_dotProduct (design : WeightedDesign 6 3) (y : Fin 6 → ℝ)
    (atomIndex : Fin 6) :
    ((chartPointOfDesign design).chart *ᵥ y) atomIndex
      = scaledAtomRows design atomIndex ⬝ᵥ ((scaledAtomRows design)ᵀ *ᵥ y) := by
  show ((scaledAtomRows design * (scaledAtomRows design)ᵀ) *ᵥ y) atomIndex = _
  rw [← Matrix.mulVec_mulVec]
  rfl

/-- The tight vector of an active triple is nonzero in the range frame: its square norm is the
level-weighted mass of the direction on its block. -/
theorem SixThreeCrux.tightVec_frame_ne_zero (crux : SixThreeCrux)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    {triple : Finset (Fin 6)} (hmem : triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design)) :
    (scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple ≠ 0 := by
  intro hzero
  have hfloor := crux.weight_add_value_pos_of_tightDir htight
  have hunit := (htight triple hmem).isUnit
  -- the square norm equals the chart form of the direction
  have hnorm : ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple)
      ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple)
      = tightDir triple ⬝ᵥ ((chartPointOfDesign crux.design).chart *ᵥ tightDir triple) := by
    show _ = tightDir triple ⬝ᵥ ((scaledAtomRows crux.design * (scaledAtomRows crux.design)ᵀ)
      *ᵥ tightDir triple)
    conv_rhs => rw [← Matrix.mulVec_mulVec, dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rw [hzero, dotProduct_zero] at hnorm
  -- the chart form is a positive combination of the squares on the block
  have hform : tightDir triple ⬝ᵥ ((chartPointOfDesign crux.design).chart *ᵥ tightDir triple)
      = ∑ atomIndex, ((chartPointOfDesign crux.design).weight atomIndex
          + chartObjective (chartPointOfDesign crux.design)) * tightDir triple atomIndex ^ 2 := by
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun atomIndex _ => ?_
    by_cases hin : atomIndex ∈ triple
    · rw [chart_mulVec_tightDir_apply_of_mem (chartPointOfDesign crux.design) htight hmem hin]
      ring
    · rw [(htight triple hmem).hasSupport atomIndex hin]
      ring
  have hpos : 0 < ∑ atomIndex, ((chartPointOfDesign crux.design).weight atomIndex
      + chartObjective (chartPointOfDesign crux.design)) * tightDir triple atomIndex ^ 2 := by
    refine Finset.sum_pos' (fun atomIndex _ => mul_nonneg (hfloor atomIndex).le (sq_nonneg _)) ?_
    have hne : ∃ atomIndex, tightDir triple atomIndex ≠ 0 := by
      by_contra hall
      push Not at hall
      have : tightDir triple ⬝ᵥ tightDir triple = 0 := by
        simp only [dotProduct, hall, mul_zero, Finset.sum_const_zero]
      rw [hunit] at this
      exact one_ne_zero this
    obtain ⟨atomIndex, hatom⟩ := hne
    exact ⟨atomIndex, Finset.mem_univ _, mul_pos (hfloor atomIndex) (sq_pos_iff.mpr hatom)⟩
  rw [hform] at hnorm
  linarith

/-- **THE ROW LAW IN THE RANGE FRAME.**  For every atom `c` and coordinate `k`:
`Σ_{T ∋ c} μ_T (P y_T)_c (a_T)_k = w_c Σ_T μ_T (P y_T)_c (a_T)_k`, where `a_T = Vᵀ y_T`. -/
theorem sum_ite_mem_mul_frame_eq_weight_mul_sum (design : WeightedDesign 6 3)
    {family : Finset (Finset (Fin 6))} {multiplier : Finset (Fin 6) → ℝ}
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ family,
      IsChartTightDirection (chartPointOfDesign design).chart (chartPointOfDesign design).weight
        (chartObjective (chartPointOfDesign design)) triple (tightDir triple))
    (hcommute : (chartPointOfDesign design).chart * chartAssemblyMatrix family multiplier tightDir
      = chartAssemblyMatrix family multiplier tightDir * (chartPointOfDesign design).chart)
    (atomIndex : Fin 6) (k : Fin 3) :
    ∑ triple ∈ family, multiplier triple
        * (if atomIndex ∈ triple then
            ((chartPointOfDesign design).chart *ᵥ tightDir triple) atomIndex
              * ((scaledAtomRows design)ᵀ *ᵥ tightDir triple) k
          else 0)
      = ((chartPointOfDesign design).weight atomIndex + chartObjective (chartPointOfDesign design))
        * ∑ triple ∈ family, multiplier triple
          * (((chartPointOfDesign design).chart *ᵥ tightDir triple) atomIndex
            * ((scaledAtomRows design)ᵀ *ᵥ tightDir triple) k) := by
  have hrow := fun d => sum_ite_mem_mul_eq_weight_mul_sum (chartPointOfDesign design) htight
    hcommute atomIndex d
  have hak : ∀ triple, ((scaledAtomRows design)ᵀ *ᵥ tightDir triple) k
      = ∑ d, scaledAtomRows design d k * ((chartPointOfDesign design).chart *ᵥ tightDir triple) d := by
    intro triple
    rw [← transpose_mulVec_chart_mulVec]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  calc ∑ triple ∈ family, multiplier triple
        * (if atomIndex ∈ triple then
            ((chartPointOfDesign design).chart *ᵥ tightDir triple) atomIndex
              * ((scaledAtomRows design)ᵀ *ᵥ tightDir triple) k
          else 0)
      = ∑ triple ∈ family, ∑ d, scaledAtomRows design d k * (multiplier triple
          * (if atomIndex ∈ triple then
              ((chartPointOfDesign design).chart *ᵥ tightDir triple) atomIndex
                * ((chartPointOfDesign design).chart *ᵥ tightDir triple) d
            else 0)) := by
        refine Finset.sum_congr rfl fun triple _ => ?_
        by_cases hin : atomIndex ∈ triple
        · simp only [hin, ↓reduceIte, hak triple, Finset.mul_sum]
          exact Finset.sum_congr rfl fun d _ => by ring
        · simp only [hin, ↓reduceIte, mul_zero, Finset.sum_const_zero]
    _ = ∑ d, scaledAtomRows design d k * ∑ triple ∈ family, multiplier triple
          * (if atomIndex ∈ triple then
              ((chartPointOfDesign design).chart *ᵥ tightDir triple) atomIndex
                * ((chartPointOfDesign design).chart *ᵥ tightDir triple) d
            else 0) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun d _ => by rw [Finset.mul_sum]
    _ = ∑ d, scaledAtomRows design d k
          * (((chartPointOfDesign design).weight atomIndex
              + chartObjective (chartPointOfDesign design))
            * ∑ triple ∈ family, multiplier triple
              * (((chartPointOfDesign design).chart *ᵥ tightDir triple) atomIndex
                * ((chartPointOfDesign design).chart *ᵥ tightDir triple) d)) := by
        exact Finset.sum_congr rfl fun d _ => by rw [hrow d]
    _ = ((chartPointOfDesign design).weight atomIndex
          + chartObjective (chartPointOfDesign design))
        * ∑ triple ∈ family, multiplier triple
          * (((chartPointOfDesign design).chart *ᵥ tightDir triple) atomIndex
            * ((scaledAtomRows design)ᵀ *ᵥ tightDir triple) k) := by
        simp only [hak, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun triple _ => Finset.sum_congr rfl fun d _ => by ring

/-- A sum over the family of `μ_T • (if p T then X T else 0)` is the sum over the positive
blocks that satisfy `p`. -/
theorem sum_smul_ite_eq_sum_filter_pos {family : Finset (Finset (Fin 6))}
    {multiplier : Finset (Fin 6) → ℝ} (hnonneg : ∀ triple ∈ family, 0 ≤ multiplier triple)
    (p : Finset (Fin 6) → Prop) [DecidablePred p] (X : Finset (Fin 6) → (Fin 3 → ℝ)) :
    ∑ triple ∈ family, multiplier triple • (if p triple then X triple else 0)
      = ∑ triple ∈ (family.filter fun triple => 0 < multiplier triple).filter p,
          multiplier triple • X triple := by
  rw [Finset.filter_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun triple hmem => ?_
  by_cases hpos : 0 < multiplier triple
  · by_cases hp : p triple
    · simp [hpos, hp]
    · simp [hp]
  · have hzero : multiplier triple = 0 := le_antisymm (not_lt.mp hpos) (hnonneg triple hmem)
    simp [hzero]

/-- A parallel pair of atoms is a stress: a crux has none. -/
theorem SixThreeCrux.false_of_atom_eq_smul (crux : SixThreeCrux) {c d : Fin 6} (hcd : c ≠ d)
    {κ : ℝ} (hpar : crux.design.atom c = κ • crux.design.atom d) : False := by
  have hfree := crux.isStressFreeDesign
  have hsumc : ∑ e, (Pi.single c (1 : ℝ) : Fin 6 → ℝ) e • atomMatrix (crux.design.atom e)
      = atomMatrix (crux.design.atom c) := by
    rw [Finset.sum_eq_single c]
    · simp
    · intro e _ hne
      rw [Pi.single_eq_of_ne hne, zero_smul]
    · intro h
      exact absurd (Finset.mem_univ c) h
  have hsumd : ∑ e, (Pi.single d (κ ^ 2) : Fin 6 → ℝ) e • atomMatrix (crux.design.atom e)
      = (κ ^ 2) • atomMatrix (crux.design.atom d) := by
    rw [Finset.sum_eq_single d]
    · simp
    · intro e _ hne
      rw [Pi.single_eq_of_ne hne, zero_smul]
    · intro h
      exact absurd (Finset.mem_univ d) h
  have hzero : ∑ e, ((Pi.single c (1 : ℝ) - Pi.single d (κ ^ 2) : Fin 6 → ℝ) e)
      • atomMatrix (crux.design.atom e) = 0 := by
    simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, hsumc, hsumd]
    rw [hpar, atomMatrix_smul, sub_self]
  have hstress := hfree _ hzero
  have hc := congrFun hstress c
  simp only [Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hcd, sub_zero,
    Pi.zero_apply] at hc
  exact one_ne_zero hc

/-! ## 5. Exactly four positive multipliers are impossible at a count-six crux -/

/-- **NO COUNT-SIX CRUX HAS EXACTLY FOUR POSITIVE MULTIPLIERS.**  Two atoms with the same block
pattern up to complement have parallel atom vectors on the line of the pattern, so no two share a
pattern class, and the pattern count forbids six atoms on seven classes. -/
theorem SixThreeCrux.card_filter_pos_ne_four (crux : SixThreeCrux)
    (hsix : (chartArgmaxFamily (chartPointOfDesign crux.design)).card = 6)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)} {multiplier : Finset (Fin 6) → ℝ}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hannihilator : ∀ direction : Fin 6 → ℝ, (∑ atomIndex : Fin 6, direction atomIndex = 0) →
      (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        ∑ atomIndex : Fin 6, direction atomIndex * tightDir triple atomIndex ^ 2 = 0) →
      direction = 0)
    (hnonneg : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      0 ≤ multiplier triple)
    (hmulSum : ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      multiplier triple = 1)
    (hweightSum : ∑ atomIndex : Fin 6, (chartPointOfDesign crux.design).weight atomIndex = 1)
    (hcommute : (chartPointOfDesign crux.design).chart
        * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir
      = chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir * (chartPointOfDesign crux.design).chart) :
    ((chartArgmaxFamily (chartPointOfDesign crux.design)).filter
      fun triple => 0 < multiplier triple).card ≠ 4 := by
  classical
  intro hfour
  -- notation
  set point := chartPointOfDesign crux.design with hpoint
  set family := chartArgmaxFamily point with hfamily
  set V := scaledAtomRows crux.design with hV
  set pos := family.filter fun triple => 0 < multiplier triple with hpos
  set a : Finset (Fin 6) → (Fin 3 → ℝ) := fun triple => Vᵀ *ᵥ tightDir triple with ha
  set w : Fin 6 → ℝ := fun c => point.weight c + chartObjective point with hw
  have hcommuteBlock : point.chart * chartAssemblyMatrix family multiplier tightDir
      = chartAssemblyMatrix family multiplier tightDir * point.chart := hcommute
  have hfloor : ∀ c, 0 < w c := crux.weight_add_value_pos_of_tightDir htight
  have hsumlt : ∑ c, w c < 1 := by
    simp only [hw]
    rw [Finset.sum_add_distrib, hweightSum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    have := crux.hasNegativeChartValue
    linarith
  have hlt1 : ∀ c, w c < 1 := by
    intro c
    have hle : w c ≤ ∑ index, w index :=
      Finset.single_le_sum (fun index _ => (hfloor index).le) (Finset.mem_univ c)
    linarith
  have hcard3 : ∀ triple ∈ family, triple.card = 3 :=
    fun triple hmem => ((mem_chartArgmaxFamily_iff point triple).mp hmem).1
  have hposSub : pos ⊆ family := Finset.filter_subset _ _
  have hposMem : ∀ triple, triple ∈ pos ↔ triple ∈ family ∧ 0 < multiplier triple :=
    fun triple => Finset.mem_filter
  -- the positive tight vectors span
  have hspan : ∀ normal : Fin 3 → ℝ, (∀ triple ∈ pos, normal ⬝ᵥ a triple = 0) → normal = 0 := by
    intro normal hperp
    refine positiveSpanSixThree crux tightDir multiplier htight hassembly hannihilator hnonneg
      hmulSum hweightSum hcommute hsix normal fun triple hmem hmul => ?_
    exact hperp triple ((hposMem triple).mpr ⟨hmem, hmul⟩)
  have hane : ∀ triple ∈ pos, a triple ≠ 0 :=
    fun triple hmem => crux.tightVec_frame_ne_zero htight (hposSub hmem)
  -- the atom vectors `u_c = Ra v_c`
  set Ra : Matrix (Fin 3) (Fin 3) ℝ :=
    ∑ triple ∈ family, multiplier triple • vecMulVec (a triple) (a triple) with hRa
  have hRa_mulVec : ∀ x : Fin 3 → ℝ, Ra *ᵥ x
      = ∑ triple ∈ family, multiplier triple • ((a triple ⬝ᵥ x) • a triple) := by
    intro x
    rw [hRa, Matrix.sum_mulVec]
    refine Finset.sum_congr rfl fun triple _ => ?_
    rw [Matrix.smul_mulVec, vecMulVec_self_mulVec]
  have hRa_inj : ∀ x : Fin 3 → ℝ, Ra *ᵥ x = 0 → x = 0 := by
    intro x hx
    have hquad : x ⬝ᵥ (Ra *ᵥ x) = ∑ triple ∈ family, multiplier triple * (a triple ⬝ᵥ x) ^ 2 := by
      rw [hRa_mulVec, dotProduct_sum]
      refine Finset.sum_congr rfl fun triple _ => ?_
      rw [dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, dotProduct_comm x (a triple)]
      ring
    rw [hx, dotProduct_zero] at hquad
    have hterms : ∀ triple ∈ family, multiplier triple * (a triple ⬝ᵥ x) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun triple hmem =>
        mul_nonneg (hnonneg triple hmem) (sq_nonneg _)).mp hquad.symm
    refine hspan x fun triple hmem => ?_
    obtain ⟨hfam, hmul⟩ := (hposMem triple).mp hmem
    rcases mul_eq_zero.mp (hterms triple hfam) with h0 | h0
    · exact absurd h0 hmul.ne'
    · rw [dotProduct_comm]
      exact pow_eq_zero_iff two_ne_zero |>.mp h0
  set u : Fin 6 → (Fin 3 → ℝ) := fun c => Ra *ᵥ V c with hu
  have hrowdot : ∀ triple c, a triple ⬝ᵥ V c = (point.chart *ᵥ tightDir triple) c := by
    intro triple c
    rw [dotProduct_comm, hpoint, chart_mulVec_eq_row_dotProduct]
  have hu_eq : ∀ c, u c = ∑ triple ∈ family, multiplier triple
      • ((point.chart *ᵥ tightDir triple) c • a triple) := by
    intro c
    simp only [hu, hRa_mulVec, hrowdot]
  -- the row law: the part through `c` and the part away from `c`
  have hin : ∀ c, w c • u c = ∑ triple ∈ family, multiplier triple
      • (if c ∈ triple then (point.chart *ᵥ tightDir triple) c • a triple else 0) := by
    intro c
    ext k
    have hlaw := sum_ite_mem_mul_frame_eq_weight_mul_sum crux.design htight hcommuteBlock c k
    rw [hu_eq c]
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    rw [← hlaw]
    refine Finset.sum_congr rfl fun triple _ => ?_
    by_cases hc : c ∈ triple
    · simp only [hc, ↓reduceIte]
      rfl
    · simp only [hc, ↓reduceIte, Pi.zero_apply, mul_zero]
  have hout : ∀ c, (1 - w c) • u c = ∑ triple ∈ family, multiplier triple
      • (if c ∉ triple then (point.chart *ᵥ tightDir triple) c • a triple else 0) := by
    intro c
    rw [sub_smul, one_smul, hin c, hu_eq c, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun triple _ => ?_
    by_cases hc : c ∈ triple
    · simp only [hc, ↓reduceIte, not_true_eq_false, smul_zero, sub_self]
    · simp only [hc, ↓reduceIte, not_false_eq_true, smul_zero, sub_zero]
  -- membership of `u_c` in the two spans of its pattern
  set B : Fin 6 → Finset (Finset (Fin 6)) := fun c => pos.filter fun triple => c ∈ triple with hB
  have hBsub : ∀ c, B c ⊆ pos := fun c => Finset.filter_subset _ _
  have hBmem : ∀ c triple, triple ∈ B c ↔ triple ∈ pos ∧ c ∈ triple :=
    fun c triple => Finset.mem_filter
  have hBcomp : ∀ c, pos \ B c = pos.filter fun triple => c ∉ triple := by
    intro c
    rw [hB]
    exact (Finset.filter_not (p := fun triple => c ∈ triple) pos).symm
  have huIn : ∀ c, InSpan a (B c) (u c) := by
    intro c
    refine ⟨fun triple => (w c)⁻¹ * (multiplier triple * (point.chart *ᵥ tightDir triple) c), ?_⟩
    have h := hin c
    rw [sum_smul_ite_eq_sum_filter_pos hnonneg] at h
    have hu' : u c = (w c)⁻¹ • (w c • u c) := by
      rw [smul_smul, inv_mul_cancel₀ (hfloor c).ne', one_smul]
    rw [hu', h, Finset.smul_sum]
    refine Finset.sum_congr rfl fun triple _ => ?_
    simp only [smul_smul]
  have huOut : ∀ c, InSpan a (pos \ B c) (u c) := by
    intro c
    refine ⟨fun triple => (1 - w c)⁻¹ * (multiplier triple * (point.chart *ᵥ tightDir triple) c),
      ?_⟩
    have h := hout c
    rw [sum_smul_ite_eq_sum_filter_pos hnonneg] at h
    have hu' : u c = (1 - w c)⁻¹ • ((1 - w c) • u c) := by
      rw [smul_smul, inv_mul_cancel₀ (sub_pos.mpr (hlt1 c)).ne', one_smul]
    rw [hu', h, hBcomp c, Finset.smul_sum]
    refine Finset.sum_congr rfl fun triple _ => ?_
    simp only [smul_smul]
  -- `u_c` is nonzero: its inner product with the frame row is the diagonal law
  have hune : ∀ c, u c ≠ 0 := by
    intro c hzero
    have hdiag := sum_mul_chart_mulVec_sq_eq point htight hassembly hcommuteBlock c
    have hdot : V c ⬝ᵥ u c
        = ∑ triple ∈ family, multiplier triple * (point.chart *ᵥ tightDir triple) c ^ 2 := by
      rw [hu_eq c, dotProduct_sum]
      refine Finset.sum_congr rfl fun triple _ => ?_
      rw [dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, dotProduct_comm,
        hrowdot]
      ring
    rw [hzero, dotProduct_zero, hdiag] at hdot
    have := hfloor c
    have h6 : (0 : ℝ) < 6⁻¹ := by norm_num
    nlinarith
  -- the patterns are nonempty and proper
  have hBne : ∀ c, B c ≠ ∅ := by
    intro c hempty
    obtain ⟨triple, hmem, hmul, hin'⟩ :=
      exists_pos_multiplier_mem point htight hassembly hnonneg c
    have : triple ∈ B c := (hBmem c triple).mpr ⟨(hposMem triple).mpr ⟨hmem, hmul⟩, hin'⟩
    rw [hempty] at this
    exact absurd this (Finset.notMem_empty triple)
  have hBnfull : ∀ c, B c ≠ pos := by
    intro c hfull
    obtain ⟨triple, hmem, hmul, hout'⟩ :=
      exists_pos_multiplier_not_mem point htight hassembly hnonneg hcommuteBlock hfloor hlt1 c
    have hposT : triple ∈ pos := (hposMem triple).mpr ⟨hmem, hmul⟩
    rw [← hfull] at hposT
    exact hout' ((hBmem c triple).mp hposT).2
  have hBcard : ∀ c, 1 ≤ (B c).card ∧ (B c).card ≤ 3 := by
    intro c
    have hle : (B c).card ≤ pos.card := Finset.card_le_card (hBsub c)
    refine ⟨Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (hBne c)), ?_⟩
    by_contra hlt
    exact hBnfull c (Finset.eq_of_subset_of_card_le (hBsub c) (by omega))
  -- two atoms in one pattern class are parallel: the geometric kill
  have hdist : ∀ c d, c ≠ d → B c ≠ B d ∧ B c ≠ pos \ B d := by
    intro c d hcd
    obtain ⟨line, hline, honline⟩ :=
      exists_line_of_pattern a hfour (hBsub c) (hBcard c).1 (hBcard c).2 hane hspan
    -- both atom vectors lie on the line whenever the patterns agree up to complement
    have hkill : (∃ lam : ℝ, u d = lam • line) → False := by
      rintro ⟨β, hβ⟩
      obtain ⟨α, hα⟩ := honline (u c) (huIn c) (huOut c)
      have hα0 : α ≠ 0 := by
        rintro rfl
        rw [zero_smul] at hα
        exact hune c hα
      have hβ0 : β ≠ 0 := by
        rintro rfl
        rw [zero_smul] at hβ
        exact hune d hβ
      -- `Ra (β v_c - α v_d) = 0`
      have hker : Ra *ᵥ (β • V c - α • V d) = 0 := by
        rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul]
        change β • u c - α • u d = 0
        rw [hα, hβ, smul_smul, smul_smul, mul_comm β α, sub_self]
      have hrows : β • V c = α • V d := sub_eq_zero.mp (hRa_inj _ hker)
      -- the frame rows are scaled atoms
      have hVc : V c = Real.sqrt (crux.design.weight c) • crux.design.atom c := rfl
      have hVd : V d = Real.sqrt (crux.design.weight d) • crux.design.atom d := rfl
      rw [hVc, hVd, smul_smul, smul_smul] at hrows
      have hsc : β * Real.sqrt (crux.design.weight c) ≠ 0 :=
        mul_ne_zero hβ0 (Real.sqrt_pos.mpr (crux.design.weight_pos c)).ne'
      have hpar : crux.design.atom c
          = ((α * Real.sqrt (crux.design.weight d)) / (β * Real.sqrt (crux.design.weight c)))
            • crux.design.atom d := by
        rw [div_eq_inv_mul, ← smul_smul, ← hrows, smul_smul, inv_mul_cancel₀ hsc, one_smul]
      exact crux.false_of_atom_eq_smul hcd hpar
    refine ⟨fun heq => hkill ?_, fun heq => hkill ?_⟩
    · exact honline (u d) (by rw [heq]; exact huIn d) (by rw [heq]; exact huOut d)
    · have hcomp : pos \ B c = B d := by
        rw [heq, Finset.sdiff_sdiff_eq_self (hBsub d)]
      exact honline (u d) (by rw [heq]; exact huOut d) (by rw [hcomp]; exact huIn d)
  -- every positive block has three atoms
  have hblock : ∀ triple ∈ pos, (Finset.univ.filter fun c => triple ∈ B c).card = 3 := by
    intro triple hmem
    have hfilter : (Finset.univ.filter fun c => triple ∈ B c) = triple := by
      ext c
      rw [Finset.mem_filter, hBmem]
      exact ⟨fun h => h.2.2, fun h => ⟨Finset.mem_univ c, hmem, h⟩⟩
    rw [hfilter]
    exact hcard3 triple (hposSub hmem)
  exact false_of_pattern_classes hfour B hBsub hBne hBnfull hdist hblock

/-- **AT LEAST FIVE POSITIVE MULTIPLIERS AT A COUNT-SIX CRUX**, for the kernel's own selection:
the support floor gives four, and exactly four is impossible. -/
theorem SixThreeCrux.five_le_card_filter_pos_multiplier (crux : SixThreeCrux)
    (hsix : (chartArgmaxFamily (chartPointOfDesign crux.design)).card = 6)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)} {multiplier : Finset (Fin 6) → ℝ}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hannihilator : ∀ direction : Fin 6 → ℝ, (∑ atomIndex : Fin 6, direction atomIndex = 0) →
      (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        ∑ atomIndex : Fin 6, direction atomIndex * tightDir triple atomIndex ^ 2 = 0) →
      direction = 0)
    (hnonneg : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      0 ≤ multiplier triple)
    (hmulSum : ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      multiplier triple = 1)
    (hweightSum : ∑ atomIndex : Fin 6, (chartPointOfDesign crux.design).weight atomIndex = 1)
    (hcommute : (chartPointOfDesign crux.design).chart
        * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir
      = chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir * (chartPointOfDesign crux.design).chart) :
    5 ≤ ((chartArgmaxFamily (chartPointOfDesign crux.design)).filter
      fun triple => 0 < multiplier triple).card := by
  have hfour := crux.four_le_card_filter_pos_multiplier htight hassembly hnonneg hweightSum
    hcommute
  have hnefour := crux.card_filter_pos_ne_four hsix htight hassembly hannihilator hnonneg
    hmulSum hweightSum hcommute
  omega

end Gtz
