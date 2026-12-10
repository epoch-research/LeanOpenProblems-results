import Submission.EG.Contracts

/-!
# Closing the size induction

We budget `K * potential n` pieces on `n` vertices. Sparse splits pay directly
from the potential inequality; dense reductions spend at most half of `K` per
vertex removed. The same induction applies with a hereditary sparsity hypothesis,
in which case only sparse splits occur above the base threshold.
-/

namespace EG

open Filter

section FiniteBounds

variable {V : Type*} [DecidableEq V] {E E' : Edges V} {S S' : Finset V} {n0 : ℕ}

/-- Hereditary sparsity persists under simultaneous restriction of edges and vertices. -/
theorem HerSparse.mono (h : HerSparse E S n0) (hE : E' ⊆ E) (hS : S' ⊆ S) :
    HerSparse E' S' n0 := by
  intro A hA hn
  have hsub : induced E' A ⊆ induced E A := Finset.inter_subset_inter_right hE
  exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (h A (hA.trans hS) hn)

omit [DecidableEq V] in
private lemma subset_sym2_of_on (h : On E S) : E ⊆ S.sym2 := by
  intro e
  induction e using Sym2.ind with
  | _ x y =>
    intro he
    obtain ⟨hx, hy, _⟩ := h x y he
    exact Finset.mk_mem_sym2_iff.mpr ⟨hx, hy⟩

private lemma card_edges_le (h : On E S) : E.card ≤ S.card * S.card := calc
  E.card ≤ S.sym2.card := Finset.card_le_card (subset_sym2_of_on h)
  _ ≤ (S ×ˢ S).card := by rw [Finset.sym2_eq_image]; exact Finset.card_image_le
  _ = _ := Finset.card_product _ _

/-- Without using either reduction we can take every edge as its own piece. -/
private lemma decomp_singletons (h : On E S) : Decomp E E.card := by
  classical
  refine ⟨E.image (singleton : Sym2 V → Edges V), ?_, ?_, ?_, Finset.card_image_le⟩
  · intro P hP
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hP
    induction e using Sym2.ind with
    | _ x y => exact Or.inl ⟨x, y, (h x y he).2.2, rfl⟩
  · rw [Finset.coe_image]
    exact Finset.pairwiseDisjoint_range_singleton.subset (Set.image_subset_range _ _)
  · rw [Finset.image_biUnion]
    exact Finset.biUnion_singleton_eq_self

private lemma relax_price {a b : ℝ} (h : priced E a) (hab : a ≤ b) : priced E b := by
  obtain ⟨k, hk, hcost⟩ := h
  exact ⟨k, hk, hcost.trans hab⟩

end FiniteBounds

private lemma power_le_order (n : ℕ) : (n : ℝ) ^ (1 - eps / 8) ≤ n := by
  cases n with
  | zero => simp [Real.zero_rpow (show 1 - eps / 8 ≠ 0 by norm_num [eps])]
  | succ n =>
    exact Real.rpow_le_self_of_one_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
      (by norm_num [eps])

private lemma potential_bounds (n : ℕ) : (n : ℝ) / 2 ≤ potential n ∧ potential n ≤ n := by
  unfold potential
  constructor
  · linarith only [power_le_order n]
  · linarith only [Real.rpow_nonneg (Nat.cast_nonneg n) (1 - eps / 8)]

/-- Subadditivity of the fractional power bounds its growth by the number of new vertices. -/
private lemma potential_increment {m n : ℕ} (h : m ≤ n) :
    ((n : ℝ) - m) / 2 ≤ potential n - potential m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  have hsub := Real.rpow_add_le_add_rpow (p := 1 - eps / 8)
    (Nat.cast_nonneg m) (Nat.cast_nonneg d) (by norm_num [eps]) (by norm_num [eps])
  simp only [potential, Nat.cast_add]
  linarith only [hsub, power_le_order d]

private lemma price_small {S : Finset ℕ} {E : Edges ℕ} (h : On E S) {K : ℝ}
    (hK : 2 * (S.card : ℝ) ≤ K) : priced E (K * potential S.card) := by
  have hK0 : 0 ≤ K := (by positivity : 0 ≤ 2 * (S.card : ℝ)).trans hK
  refine ⟨E.card, decomp_singletons h, ?_⟩
  calc
    (E.card : ℝ) ≤ (S.card : ℝ) * S.card := by exact_mod_cast card_edges_le h
    _ = 2 * (S.card : ℝ) * ((S.card : ℝ) / 2) := by ring
    _ ≤ K * potential S.card := mul_le_mul hK (potential_bounds _).1 (by positivity) hK0

/-- Common induction for a class `P`. Above the common threshold a member is either sparse,
or compresses to a smaller member at cost at most `c` per vertex removed. -/
private theorem bound_for_class (P : Edges ℕ → Finset ℕ → Prop)
    (mono : ∀ {E E' : Edges ℕ} {S S' : Finset ℕ}, P E S → E' ⊆ E → S' ⊆ S → P E' S')
    (hs : SparseStep) (c : ℝ)
    (cases' : ∀ᶠ n : ℕ in atTop, ∀ (S : Finset ℕ) (E : Edges ℕ),
      S.card = n → On E S → P E S →
        (E.card : ℝ) ≤ (n : ℝ) ^ (2 - eps) ∨
        ∃ (S' : Finset ℕ) (E' : Edges ℕ), On E' S' ∧ S'.card < n ∧ P E' S' ∧
          ∀ k : ℕ, Decomp E' k → priced E ((k : ℝ) + c * ((n : ℝ) - S'.card))) :
    ∃ K : ℝ, ∀ (S : Finset ℕ) (E : Edges ℕ), On E S → P E S → priced E (K * S.card) := by
  unfold SparseStep at hs
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hs.and cases')
  let K : ℝ := max 1 (max (2 * (T : ℝ)) (2 * c))
  have h1 : 1 ≤ K := le_max_left ..
  have hK0 : 0 ≤ K := zero_le_one.trans h1
  have hKT : 2 * (T : ℝ) ≤ K := (le_max_left ..).trans (le_max_right ..)
  have hKc : 2 * c ≤ K := (le_max_right ..).trans (le_max_right ..)
  have budget (n : ℕ) : ∀ (S : Finset ℕ) (E : Edges ℕ),
      S.card = n → On E S → P E S → priced E (K * potential n) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rintro S E rfl hOn hP
      by_cases hlarge : T ≤ S.card
      · obtain ⟨split, step⟩ := hT S.card hlarge
        rcases step S E rfl hOn hP with hsp | ⟨S', E', hOn', hlt, hP', lift⟩
        · obtain ⟨A, B, EA, EB, r, hAS, hBS, hEA, hEB, hOnA, hOnB, hltA, hltB, hpay, lift⟩ :=
            split S E rfl hOn hsp
          obtain ⟨ka, hka, ha⟩ := ih A.card hltA A EA rfl hOnA (mono hP hEA hAS)
          obtain ⟨kb, hkb, hb⟩ := ih B.card hltB B EB rfl hOnB (mono hP hEB hBS)
          refine ⟨r + ka + kb, lift ka kb hka hkb, ?_⟩
          simp only [Nat.cast_add]
          calc
            (r : ℝ) + ka + kb ≤ K * r + K * potential A.card + K * potential B.card :=
              add_le_add (add_le_add (le_mul_of_one_le_left r.cast_nonneg h1) ha) hb
            _ = K * ((r : ℝ) + potential A.card + potential B.card) := by ring
            _ ≤ K * potential S.card := mul_le_mul_of_nonneg_left hpay hK0
        · obtain ⟨k, hk, hkcost⟩ := ih S'.card hlt S' E' rfl hOn' hP'
          apply relax_price (lift k hk)
          have hdrop : 0 ≤ (S.card : ℝ) - S'.card := sub_nonneg.mpr (Nat.cast_le.mpr hlt.le)
          calc
            (k : ℝ) + c * ((S.card : ℝ) - S'.card) ≤
                K * potential S'.card + K / 2 * ((S.card : ℝ) - S'.card) :=
              add_le_add hkcost (mul_le_mul_of_nonneg_right (by linarith only [hKc]) hdrop)
            _ = K * (potential S'.card + ((S.card : ℝ) - S'.card) / 2) := by ring
            _ ≤ K * potential S.card := mul_le_mul_of_nonneg_left
              (by linarith only [potential_increment hlt.le]) hK0
      · have hn : (S.card : ℝ) ≤ T := Nat.cast_le.mpr (lt_of_not_ge hlarge).le
        exact price_small hOn ((mul_le_mul_of_nonneg_left hn zero_le_two).trans hKT)
  exact ⟨K, fun S E hOn hP => relax_price (budget S.card S E rfl hOn hP)
    (mul_le_mul_of_nonneg_left (potential_bounds _).2 hK0)⟩

/-- Hereditary sparsity rules out dense cases at all orders at least `n0`. -/
theorem sparse_cleanup : SparseStep → ∀ n0 : ℕ, ∃ C : ℝ, ∀ (S : Finset ℕ) (E : Edges ℕ),
    On E S → HerSparse E S n0 → priced E (C * S.card) := by
  intro hs n0
  refine bound_for_class (fun E S => HerSparse E S n0) (fun h he hS => h.mono he hS) hs 0 ?_
  filter_upwards [eventually_ge_atTop n0] with n hn
  rintro S E rfl hOn hP
  left
  have hind : induced E S = E := Finset.inter_eq_left.mpr (subset_sym2_of_on hOn)
  simpa only [hind] using hP S Finset.Subset.rfl hn

/-- Sparse splitting and dense compression together give a linear price for every graph. -/
theorem complete_of_steps : SparseStep → DenseStep → CompleteBound := by
  rintro hs ⟨c, hd⟩
  obtain ⟨K, hK⟩ := bound_for_class (fun _ _ => True) (fun _ _ _ => trivial) hs c (by
    filter_upwards [hd] with n step
    intro S E hcard hOn _
    rcases le_or_gt (E.card : ℝ) ((n : ℝ) ^ (2 - eps)) with h | h
    · exact Or.inl h
    · obtain ⟨S', E', hOn', hlt, lift⟩ := step S E hcard hOn h
      exact Or.inr ⟨S', E', hOn', hlt, trivial, lift⟩)
  exact ⟨K, fun S E hOn => hK S E hOn trivial⟩

end EG
