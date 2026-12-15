import FormalConjecturesUtil

/-!
# Semantic checks for the Sidon density statement

All lemmas here are independent of `Submission.Spec` and hence do not use either
placeholder theorem. They spell out the meanings of the bound and its edge cases.
-/

open Filter Asymptotics Set

namespace AgentC

/-- The counting function appearing in the statement. -/
noncomputable def tally (A : Set ℕ) (N : ℕ) : ℕ := ((Set.Icc 1 N) ∩ A).ncard

/-- The real-power big-O assertion for one exponent parameter. -/
noncomputable def powerBound (A : Set ℕ) (ε : ℝ) : Prop :=
  (fun N : ℕ => (N : ℝ) ^ ((1 : ℝ) / 2 - ε)) =O[atTop]
    (fun N => (tally A N : ℝ))

/-- Exactly the universal power-bound part of the conjecture. -/
noncomputable def allPowerBounds (A : Set ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → powerBound A ε

lemma counted_finite (A : Set ℕ) (N : ℕ) : ((Set.Icc 1 N) ∩ A).Finite :=
  (Set.finite_Icc 1 N).inter_of_left A

lemma tally_le (A : Set ℕ) (N : ℕ) : tally A N ≤ N := by
  calc
    tally A N ≤ (Set.Icc 1 N).ncard := Set.ncard_le_ncard Set.inter_subset_left (Set.finite_Icc 1 N)
    _ = N := by simp

lemma tally_mono (A : Set ℕ) : Monotone (tally A) := by
  intro m n hmn
  apply Set.ncard_le_ncard _ (counted_finite A n)
  intro x hx
  exact ⟨⟨hx.1.1, hx.1.2.trans hmn⟩, hx.2⟩

lemma tally_mono_set {A B : Set ℕ} (hAB : A ⊆ B) (N : ℕ) : tally A N ≤ tally B N := by
  apply Set.ncard_le_ncard _ (counted_finite B N)
  exact Set.inter_subset_inter Set.Subset.rfl hAB

/-- A zero in the original set is not counted. -/
lemma tally_without_zero (A : Set ℕ) (N : ℕ) : tally (A \ {0}) N = tally A N := by
  have hs : Set.Icc 1 N ∩ (A \ {0}) = Set.Icc 1 N ∩ A := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · intro h
      exact ⟨h.1, h.2.1⟩
    · intro h
      refine ⟨h.1, h.2, ?_⟩
      omega
  simp only [tally, hs]

lemma zero_rpow_behavior (ε : ℝ) :
    ((0 : ℝ) ^ ((1 : ℝ) / 2 - ε)) = if ε = 1 / 2 then 1 else 0 := by
  by_cases h : ε = 1 / 2
  · simp [h]
  · have hn : (1 : ℝ) / 2 - ε ≠ 0 := fun he => h (sub_eq_zero.mp he).symm
    rw [if_neg h, Real.zero_rpow hn]

/-- Unpack the exact definition of big-O, including its dependence on ε. -/
lemma powerBound_iff (A : Set ℕ) (ε : ℝ) : powerBound A ε ↔
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      c * (N : ℝ) ^ ((1 : ℝ) / 2 - ε) ≤ (tally A N : ℝ) := by
  unfold powerBound
  rw [Asymptotics.isBigO_iff'']
  constructor
  · rintro ⟨c, hc, he⟩
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 he
    refine ⟨c, hc, N₀, ?_⟩
    intro N hN
    have hp : 0 ≤ (N : ℝ) ^ ((1 : ℝ) / 2 - ε) := Real.rpow_nonneg (Nat.cast_nonneg N) _
    simpa only [Real.norm_of_nonneg hp, Real.norm_of_nonneg (Nat.cast_nonneg _)] using hN₀ N hN
  · rintro ⟨c, hc, N₀, hN₀⟩
    refine ⟨c, hc, Filter.eventually_atTop.2 ⟨N₀, ?_⟩⟩
    intro N hN
    have hp : 0 ≤ (N : ℝ) ^ ((1 : ℝ) / 2 - ε) := Real.rpow_nonneg (Nat.cast_nonneg N) _
    simpa only [Real.norm_of_nonneg hp, Real.norm_of_nonneg (Nat.cast_nonneg _)] using hN₀ N hN

/-- Every specified exponent is a true real power; smaller exponents are eventually easier. -/
lemma powerBigO_of_le {a b : ℝ} (hab : a ≤ b) :
    (fun N : ℕ => (N : ℝ) ^ a) =O[atTop] (fun N : ℕ => (N : ℝ) ^ b) := by
  apply Filter.Eventually.isBigO
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with N hN
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) a)]
  exact Real.rpow_le_rpow_of_exponent_le hN' hab

lemma powerBound_of_le {A : Set ℕ} {ε δ : ℝ} (h : ε ≤ δ)
    (hε : powerBound A ε) : powerBound A δ := by
  unfold powerBound at *
  exact (powerBigO_of_le (by linarith : (1 : ℝ) / 2 - δ ≤ 1 / 2 - ε)).trans hε

/-- It is enough to check a fixed countable sequence of positive epsilons. -/
lemma allPowerBounds_iff_recip (A : Set ℕ) : allPowerBounds A ↔
    ∀ n : ℕ, powerBound A (1 / ((n : ℝ) + 1)) := by
  constructor
  · intro h n
    apply h
    positivity
  · intro h ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    exact powerBound_of_le hn.le (h n)

/-- Any single power bound already forces a positive element in the set. -/
lemma positive_element_of_powerBound {A : Set ℕ} {ε : ℝ} (h : powerBound A ε) :
    ∃ a ∈ A, 1 ≤ a := by
  obtain ⟨c, hc, N₀, hbound⟩ := (powerBound_iff A ε).1 h
  let N := max N₀ 1
  have hN₀ : N₀ ≤ N := le_max_left _ _
  have hN : 1 ≤ N := le_max_right _ _
  have hp : 0 < (N : ℝ) ^ ((1 : ℝ) / 2 - ε) :=
    Real.rpow_pos_of_pos (by exact_mod_cast (Nat.zero_lt_of_lt hN)) _
  have hpos : 0 < (tally A N : ℝ) := lt_of_lt_of_le (mul_pos hc hp) (hbound N hN₀)
  have hpos' : 0 < tally A N := by exact_mod_cast hpos
  obtain ⟨a, ha⟩ := (Set.ncard_pos (counted_finite A N)).1 hpos'
  exact ⟨a, ha.2, ha.1.1⟩

/-- For ε ≥ 1/2, the condition is exactly existence of a positive element. -/
lemma powerBound_iff_positive_element {A : Set ℕ} {ε : ℝ} (hε : (1 : ℝ) / 2 ≤ ε) :
    powerBound A ε ↔ ∃ a ∈ A, 1 ≤ a := by
  constructor
  · exact positive_element_of_powerBound
  · rintro ⟨a, ha, ha1⟩
    apply (powerBound_iff A ε).2
    refine ⟨1, zero_lt_one, a, ?_⟩
    intro N hN
    have hN1 : 1 ≤ N := ha1.trans hN
    have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have hp : (N : ℝ) ^ ((1 : ℝ) / 2 - ε) ≤ 1 := by
      simpa only [Real.rpow_zero] using
        (Real.rpow_le_rpow_of_exponent_le hN1' (show (1 : ℝ) / 2 - ε ≤ 0 by linarith))
    have hcount : 1 ≤ tally A N := by
      apply (Set.ncard_pos (counted_finite A N)).2
      exact ⟨a, ⟨⟨ha1, hN⟩, ha⟩⟩
    have hcount' : (1 : ℝ) ≤ (tally A N : ℝ) := by exact_mod_cast hcount
    simpa only [one_mul] using hp.trans hcount'

/-- A finite set cannot satisfy a single power bound with positive exponent. -/
lemma infinite_of_powerBound {A : Set ℕ} {ε : ℝ} (hε : ε < (1 : ℝ) / 2)
    (h : powerBound A ε) : A.Infinite := by
  intro hfinite
  obtain ⟨c, hc, N₀, hbound⟩ := (powerBound_iff A ε).1 h
  have hexp : 0 < (1 : ℝ) / 2 - ε := by linarith
  have ht : Tendsto (fun N : ℕ => c * (N : ℝ) ^ ((1 : ℝ) / 2 - ε)) atTop atTop := by
    exact ((tendsto_rpow_atTop hexp).comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop hc
  obtain ⟨N, hN₀, hlarge⟩ :=
    ((Filter.eventually_ge_atTop N₀).and (ht.eventually (Filter.eventually_ge_atTop ((A.ncard : ℝ) + 1)))).exists
  have hcount : tally A N ≤ A.ncard := Set.ncard_le_ncard Set.inter_subset_right hfinite
  have hcount' : (tally A N : ℝ) ≤ (A.ncard : ℝ) := by exact_mod_cast hcount
  have := hbound N hN₀
  linarith

/-- The explicit infinitude conjunct is logically redundant. -/
lemma infinite_of_allPowerBounds {A : Set ℕ} (h : allPowerBounds A) : A.Infinite := by
  exact infinite_of_powerBound (by norm_num : (1 : ℝ) / 4 < 1 / 2) (h (1 / 4) (by norm_num))

/-- Removing zero preserves the counting assertions and the Sidon condition. -/
lemma allPowerBounds_without_zero (A : Set ℕ) : allPowerBounds (A \ {0}) ↔ allPowerBounds A := by
  simp only [allPowerBounds, powerBound, tally_without_zero]

lemma sidon_without_zero {A : Set ℕ} (h : IsSidon A) : IsSidon (A \ {0}) :=
  Set.IsSidon.subset h Set.sdiff_subset

lemma infinite_without_zero {A : Set ℕ} (h : A.Infinite) : (A \ {0}).Infinite :=
  h.sdiff (Set.finite_singleton 0)

/-- Equality of unordered sums, including diagonal pairs. -/
lemma sidon_no_three_term {A : Set ℕ} (h : IsSidon A) {a b c : ℕ}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hs : a + c = b + b) :
    a = b ∧ c = b := by
  simpa only [or_self] using h a ha b hb c hc b hb hs

/-- The defining condition is equivalent to uniqueness of nonzero signed differences. -/
lemma sidon_iff_difference_unique (A : Set ℕ) : IsSidon A ↔
    ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
      a ≠ b → a + d = b + c → a = c ∧ d = b := by
  constructor
  · intro h a ha b hb c hc d hd hab hsum
    rcases h a ha b hb d hd c hc hsum with h₁ | h₂
    · exact (hab h₁.1).elim
    · exact h₂
  · intro h a ha b hb c hc d hd hsum
    by_cases hab : a = b
    · left
      exact ⟨hab, by omega⟩
    · right
      exact h a ha b hb d hd c hc hab hsum

/-- Although zero is ignored by `tally`, adding it can destroy Sidonicity. -/
lemma pair_sidon_but_zero_insertion_not :
    IsSidon (({1, 2} : Finset ℕ) : Set ℕ) ∧
      ¬ IsSidon (insert 0 (({1, 2} : Finset ℕ) : Set ℕ)) := by
  constructor
  · decide
  · have heq : insert 0 (({1, 2} : Finset ℕ) : Set ℕ) =
        (({0, 1, 2} : Finset ℕ) : Set ℕ) := by ext x; simp
    rw [heq]
    decide

/-- The Sidon definition includes diagonal summands: `1 + 3 = 2 + 2`. -/
lemma three_term_example : ¬ IsSidon (({1, 2, 3} : Finset ℕ) : Set ℕ) := by decide

/-- The infinite-set junk value is real, but it never applies to a tally. -/
lemma univ_ncard_is_zero : (Set.univ : Set ℕ).ncard = 0 := Set.Infinite.ncard Set.infinite_univ
lemma univ_tally (N : ℕ) : tally Set.univ N = N := by simp [tally]

/-- The literal statement is equivalent to the same bounds without a separate
infinitude conjunct. This theorem does not use the placeholder statement. -/
lemma literal_spec_iff :
    (∃ (A : Set ℕ), A.Infinite ∧ IsSidon A ∧
      ∀ ε : ℝ, 0 < ε → (· ^ (1 / 2 - ε) : ℕ → ℝ) =O[atTop]
        fun N => (((Set.Icc 1 N) ∩ A).ncard : ℝ)) ↔
      (∃ A : Set ℕ, IsSidon A ∧ allPowerBounds A) := by
  constructor
  · rintro ⟨A, _, hsidon, h⟩
    exact ⟨A, hsidon, h⟩
  · rintro ⟨A, hsidon, h⟩
    exact ⟨A, infinite_of_allPowerBounds h, hsidon, h⟩

/-- A disproof needs one fixed positive `ε` (depending on `A`) and arbitrarily
late violations for every positive constant, for every Sidon set. -/
lemma negated_literal_spec_iff :
    (¬ ∃ (A : Set ℕ), A.Infinite ∧ IsSidon A ∧
      ∀ ε : ℝ, 0 < ε → (· ^ (1 / 2 - ε) : ℕ → ℝ) =O[atTop]
        fun N => (((Set.Icc 1 N) ∩ A).ncard : ℝ)) ↔
      ∀ A : Set ℕ, IsSidon A → ∃ ε : ℝ, 0 < ε ∧
        ∀ c : ℝ, 0 < c → ∀ K : ℕ, ∃ N ≥ K,
          (tally A N : ℝ) < c * (N : ℝ) ^ ((1 : ℝ) / 2 - ε) := by
  rw [literal_spec_iff]
  simp only [allPowerBounds, powerBound_iff]
  push Not
  rfl

/-- A cofinal test family can be chosen entirely inside `(0,1/2)`. -/
lemma allPowerBounds_iff_recip_small (A : Set ℕ) : allPowerBounds A ↔
    ∀ n : ℕ, powerBound A (1 / ((n : ℝ) + 3)) := by
  constructor
  · intro h n
    apply h
    positivity
  · intro h ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    have hd : (1 : ℝ) / ((n : ℝ) + 3) ≤ 1 / ((n : ℝ) + 1) := by
      gcongr
      norm_num
    exact powerBound_of_le (hd.trans hn.le) (h n)

/-- An equivalent disproof target uses only `ε = 1/(n+3)`, hence only
positive exponents `1/2-ε`, and a single fixed such `n` for each set. -/
lemma negated_literal_spec_iff_seq :
    (¬ ∃ (A : Set ℕ), A.Infinite ∧ IsSidon A ∧
      ∀ ε : ℝ, 0 < ε → (· ^ (1 / 2 - ε) : ℕ → ℝ) =O[atTop]
        fun N => (((Set.Icc 1 N) ∩ A).ncard : ℝ)) ↔
      ∀ A : Set ℕ, IsSidon A → ∃ n : ℕ,
        ∀ c : ℝ, 0 < c → ∀ K : ℕ, ∃ N ≥ K,
          (tally A N : ℝ) < c * (N : ℝ) ^ ((1 : ℝ) / 2 - 1 / ((n : ℝ) + 3)) := by
  rw [literal_spec_iff]
  simp only [allPowerBounds_iff_recip_small, powerBound_iff]
  push Not
  rfl

end AgentC
