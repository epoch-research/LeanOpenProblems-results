import FormalConjecturesUtil

/-!
Auxiliary facts for the Erdős 39 specification.  These facts do not assert the
existence of a dense Sidon set; they only convert the precise asymptotic
condition to more convenient forms.
-/

open Filter Asymptotics

namespace Erdos39AgentA

noncomputable def counting (A : Set ℕ) (N : ℕ) : ℝ :=
  (((Set.Icc 1 N) ∩ A).ncard : ℝ)

lemma counting_nonneg (A : Set ℕ) (N : ℕ) : 0 ≤ counting A N := by
  exact Nat.cast_nonneg _

/-- Counting is monotone; this lets lower bounds on a sufficiently fine sequence of
    scales be transferred to all scales. -/
theorem counting_mono (A : Set ℕ) : Monotone (counting A) := by
  intro n m hnm
  change (((Set.Icc 1 n ∩ A).ncard : ℝ) ≤ ((Set.Icc 1 m ∩ A).ncard : ℝ))
  have hsubset : Set.Icc 1 n ∩ A ⊆ Set.Icc 1 m ∩ A := by
    rintro x ⟨⟨hx1, hxn⟩, hxA⟩
    exact ⟨⟨hx1, hxn.trans hnm⟩, hxA⟩
  exact_mod_cast Set.ncard_le_ncard hsubset

/-- Increasing unions of finite or infinite Sidon sets are Sidon. -/
theorem isSidon_iUnion_of_monotone (A : ℕ → Set ℕ) (hmono : Monotone A)
    (hSidon : ∀ n, IsSidon (A n)) : IsSidon (⋃ n, A n) := by
  intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ heq
  obtain ⟨n₁, hn₁⟩ := Set.mem_iUnion.mp hi₁
  obtain ⟨n₂, hn₂⟩ := Set.mem_iUnion.mp hj₁
  obtain ⟨n₃, hn₃⟩ := Set.mem_iUnion.mp hi₂
  obtain ⟨n₄, hn₄⟩ := Set.mem_iUnion.mp hj₂
  let m := n₁ + n₂ + n₃ + n₄
  exact hSidon m i₁ (hmono (by dsimp [m]; omega) hn₁)
    j₁ (hmono (by dsimp [m]; omega) hn₂)
    i₂ (hmono (by dsimp [m]; omega) hn₃)
    j₂ (hmono (by dsimp [m]; omega) hn₄) heq

/-- Unpack the precise Big-O in the specification as a positive lower bound. -/
theorem isBigO_counting_iff (A : Set ℕ) (s : ℝ) :
    (fun N : ℕ => (N : ℝ) ^ s) =O[atTop] counting A ↔
      ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, c * (N : ℝ) ^ s ≤ counting A N := by
  rw [isBigO_iff'']
  simp only [Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    abs_of_nonneg (counting_nonneg _ _), eventually_atTop]

/-- A positive-power lower bound already forces the set to be infinite. -/
theorem infinite_of_positive_power_isBigO (A : Set ℕ) {s : ℝ} (hs : 0 < s)
    (h : (fun N : ℕ => (N : ℝ) ^ s) =O[atTop] counting A) : A.Infinite := by
  by_contra hA
  have hAfinite : A.Finite := Set.not_infinite.mp hA
  obtain ⟨c, hc, N₀, hN₀⟩ := (isBigO_counting_iff A s).mp h
  have hpow : Tendsto (fun N : ℕ => (N : ℝ) ^ s) atTop atTop :=
    (tendsto_rpow_atTop hs).comp tendsto_natCast_atTop_atTop
  have hmul : Tendsto (fun N : ℕ => c * (N : ℝ) ^ s) atTop atTop :=
    Tendsto.const_mul_atTop hc hpow
  obtain ⟨M, hM⟩ := (tendsto_atTop_atTop.mp hmul) ((A.ncard : ℝ) + 1)
  let N := max N₀ M
  have hlo : c * (N : ℝ) ^ s ≤ counting A N := hN₀ N (le_max_left _ _)
  have hhi : ((A.ncard : ℝ) + 1) ≤ c * (N : ℝ) ^ s := hM N (le_max_right _ _)
  have hfinite : counting A N ≤ (A.ncard : ℝ) := by
    change (((Set.Icc 1 N ∩ A).ncard : ℝ) ≤ (A.ncard : ℝ))
    exact_mod_cast Set.ncard_inter_le_ncard_right (Set.Icc 1 N) A hAfinite
  linarith

/-- It is enough to establish the required exponents on a cofinal sequence `1/(k+1)`. -/
theorem all_eps_iff_nat_eps (A : Set ℕ) :
    (∀ ε : ℝ, 0 < ε →
      (fun N : ℕ => (N : ℝ) ^ (1 / 2 - ε)) =O[atTop] counting A) ↔
    (∀ k : ℕ,
      (fun N : ℕ => (N : ℝ) ^ (1 / 2 - 1 / (k + 1 : ℝ))) =O[atTop] counting A) := by
  constructor
  · intro h k
    apply h
    positivity
  · intro h ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    apply (isBigO_counting_iff A _).2
    obtain ⟨c, hc, N₀, hN₀⟩ := (isBigO_counting_iff A _).1 (h k)
    refine ⟨c, hc, max N₀ 1, ?_⟩
    intro N hN
    have hN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
    have hN1 : (1 : ℝ) ≤ N := by
      exact_mod_cast (le_trans (le_max_right N₀ 1) hN)
    have hle : (N : ℝ) ^ (1 / 2 - ε) ≤
        (N : ℝ) ^ (1 / 2 - 1 / (k + 1 : ℝ)) := by
      apply Real.rpow_le_rpow_of_exponent_le hN1
      linarith
    exact (mul_le_mul_of_nonneg_left hle hc.le).trans (hN₀ N hN0)

/-- Consequently, a cofinal family of lower bounds supplies infinitude as well. -/
theorem infinite_of_nat_eps (A : Set ℕ)
    (h : ∀ k : ℕ,
      (fun N : ℕ => (N : ℝ) ^ (1 / 2 - 1 / (k + 1 : ℝ))) =O[atTop] counting A) :
    A.Infinite := by
  apply infinite_of_positive_power_isBigO A (s := (1 : ℝ) / 4) (by norm_num)
  have h4 := (all_eps_iff_nat_eps A).2 h ((1 : ℝ) / 4) (by norm_num)
  convert h4 using 1; norm_num

/-- The exact specification is equivalent to a countable list of bounds for one Sidon set;
    the explicit infinitude conjunct is redundant. -/
theorem spec_iff_countable :
    (∃ (A : Set ℕ), A.Infinite ∧ IsSidon A ∧
      ∀ ε : ℝ, 0 < ε →
        (· ^ (1 / 2 - ε) : ℕ → ℝ) =O[atTop]
          fun N => (((Set.Icc 1 N) ∩ A).ncard : ℝ)) ↔
    (∃ (A : Set ℕ), IsSidon A ∧ ∀ k : ℕ,
      (fun N : ℕ => (N : ℝ) ^ (1 / 2 - 1 / (k + 1 : ℝ))) =O[atTop] counting A) := by
  constructor
  · rintro ⟨A, _, hSidon, h⟩
    exact ⟨A, hSidon, (all_eps_iff_nat_eps A).1 h⟩
  · rintro ⟨A, hSidon, h⟩
    exact ⟨A, infinite_of_nat_eps A h, hSidon, (all_eps_iff_nat_eps A).2 h⟩

/-- Failure of a given exponent is an arbitrarily late, arbitrarily small lower ratio. -/
theorem not_isBigO_counting_iff (A : Set ℕ) (s : ℝ) :
    ¬ ((fun N : ℕ => (N : ℝ) ^ s) =O[atTop] counting A) ↔
    ∀ c : ℝ, 0 < c → ∀ N₀ : ℕ, ∃ N ≥ N₀, counting A N < c * (N : ℝ) ^ s := by
  rw [isBigO_counting_iff]
  push Not
  rfl

/-- Because the power condition holds for every epsilon, all constants can be
    absorbed into a slightly smaller epsilon. -/
theorem all_eps_iff_eventual_constant_one (A : Set ℕ) :
    (∀ ε : ℝ, 0 < ε →
      (fun N : ℕ => (N : ℝ) ^ (1 / 2 - ε)) =O[atTop] counting A) ↔
    (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      (N : ℝ) ^ (1 / 2 - ε) ≤ counting A N) := by
  constructor
  · intro h ε hε
    obtain ⟨c, hc, N₀, hN₀⟩ := (isBigO_counting_iff A _).1 (h (ε / 2) (by positivity))
    have ht : Tendsto (fun N : ℕ => c * (N : ℝ) ^ (ε / 2)) atTop atTop :=
      Tendsto.const_mul_atTop hc ((tendsto_rpow_atTop (by positivity)).comp
        tendsto_natCast_atTop_atTop)
    filter_upwards [ht.eventually_ge_atTop (1 : ℝ), eventually_ge_atTop N₀,
      eventually_ge_atTop (1 : ℕ)] with N hlarge hN₀' hN1
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_lt_of_lt hN1)
    have hnonneg : 0 ≤ (N : ℝ) ^ (1 / 2 - ε) := Real.rpow_nonneg hNpos.le _
    calc
      (N : ℝ) ^ (1 / 2 - ε) = 1 * (N : ℝ) ^ (1 / 2 - ε) := by simp
      _ ≤ (c * (N : ℝ) ^ (ε / 2)) * (N : ℝ) ^ (1 / 2 - ε) :=
        mul_le_mul_of_nonneg_right hlarge hnonneg
      _ = c * (N : ℝ) ^ (1 / 2 - ε / 2) := by
        have heq : ε / 2 + (1 / 2 - ε) = 1 / 2 - ε / 2 := by linarith
        rw [mul_assoc, ← Real.rpow_add hNpos, heq]
      _ ≤ counting A N := hN₀ N hN₀'
  · intro h ε hε
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (h ε hε)
    exact (isBigO_counting_iff A _).2 ⟨1, by norm_num, N₀, by simpa using hN₀⟩

/-- The disproof must give each Sidon set a fixed exponent loss, and arbitrarily late
    counterexamples, not merely sub-square-root behavior at isolated scales. -/
theorem not_spec_iff :
    ¬ (∃ (A : Set ℕ), A.Infinite ∧ IsSidon A ∧
      ∀ ε : ℝ, 0 < ε →
        (· ^ (1 / 2 - ε) : ℕ → ℝ) =O[atTop]
          fun N => (((Set.Icc 1 N) ∩ A).ncard : ℝ)) ↔
    ∀ A : Set ℕ, IsSidon A → ∃ k : ℕ, ∀ c : ℝ, 0 < c → ∀ N₀ : ℕ,
      ∃ N ≥ N₀, counting A N < c * (N : ℝ) ^ (1 / 2 - 1 / (k + 1 : ℝ)) := by
  rw [spec_iff_countable]
  push Not
  simp_rw [not_isBigO_counting_iff]

end Erdos39AgentA
