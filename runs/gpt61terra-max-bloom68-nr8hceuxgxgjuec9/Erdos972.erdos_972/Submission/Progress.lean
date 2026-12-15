import Submission.Spec

/-!
# Structural results for Erdős problem 972

These lemmas concern the `Erdos972.primeSet` from the specification.  They
reformulate the infinitude question and exhibit elementary finite obstructions;
they do not settle the infinitude question.
-/

namespace Erdos972

/-- For irrational `α > 1`, membership is equivalent to a one-sided
approximation to `α * p` by a prime. -/
theorem member_iff_prime_gap {α : ℝ} (hα : 1 < α) (hi : Irrational α) (p : ℕ) :
    p ∈ primeSet α ↔ ∃ q : ℕ, p.Prime ∧ q.Prime ∧
      0 < α * (p : ℝ) - q ∧ α * (p : ℝ) - q < 1 := by
  constructor
  · rintro ⟨hp, hq⟩
    refine ⟨⌊α * p⌋₊, hp, hq, ?_⟩
    have hz : 0 ≤ α * (p : ℝ) := by positivity
    have hf := (Nat.floor_eq_iff hz).mp rfl
    have hne : α * (p : ℝ) ≠ (⌊α * p⌋₊ : ℝ) :=
      (hi.mul_natCast hp.ne_zero).ne_nat _
    have hlt : (⌊α * p⌋₊ : ℝ) < α * (p : ℝ) := lt_of_le_of_ne hf.1 hne.symm
    constructor <;> linarith [hf.2]
  · rintro ⟨q, hp, hq, hlow, hhigh⟩
    refine ⟨hp, ?_⟩
    have hz : 0 ≤ α * (p : ℝ) := by positivity
    have hf : ⌊α * p⌋₊ = q := (Nat.floor_eq_iff hz).2 ⟨by linarith, by linarith⟩
    simpa only [hf] using hq

/-- Infinitude is equivalent to arbitrarily large one-sided prime approximants. -/
theorem infinite_iff_prime_gap {α : ℝ} (hα : 1 < α) (hi : Irrational α) :
    (primeSet α).Infinite ↔ ∀ N : ℕ, ∃ p q : ℕ,
      N < p ∧ p.Prime ∧ q.Prime ∧ 0 < α * (p : ℝ) - q ∧ α * (p : ℝ) - q < 1 := by
  rw [Set.infinite_iff_exists_gt]
  constructor
  · intro h N
    obtain ⟨p, hp, hpN⟩ := h N
    obtain ⟨q, hpp, hqq, hl, hu⟩ := (member_iff_prime_gap hα hi p).1 hp
    exact ⟨p, q, hpN, hpp, hqq, hl, hu⟩
  · intro h N
    obtain ⟨p, q, hpN, hpp, hqq, hl, hu⟩ := h N
    exact ⟨p, (member_iff_prime_gap hα hi p).2 ⟨q, hpp, hqq, hl, hu⟩, hpN⟩

/-- Integer slopes at least two have no qualifying primes. -/
theorem integer_slope_empty (m : ℕ) (hm : 2 ≤ m) : primeSet (m : ℝ) = ∅ := by
  ext p
  simp only [primeSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hp, hq⟩
  have hmul : (m * p).Prime := by simpa only [← Nat.cast_mul, Nat.floor_natCast] using hq
  exact Nat.not_prime_mul (by omega) hp.ne_one hmul

/-- The same empty-set result for signed integer slopes. -/
theorem integer_slope_int_empty (m : ℤ) (hm : 2 ≤ m) : primeSet (m : ℝ) = ∅ := by
  have hm0 : 0 ≤ m := by omega
  have hNat : 2 ≤ m.toNat := by omega
  have hcast : (m.toNat : ℝ) = (m : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hm0
  rw [← hcast]
  exact integer_slope_empty m.toNat hNat

/-- The negation of the universal infinitude statement is precisely the existence
of an irrational slope above one with a cutoff past which no prime input qualifies. -/
theorem neg_iff_finite_tail :
    (¬ ∀ α : ℝ, α > 1 → Irrational α → (primeSet α).Infinite) ↔
      ∃ α : ℝ, 1 < α ∧ Irrational α ∧ ∃ N : ℕ, ∀ p : ℕ,
        Nat.Prime p → N < p → ¬ Nat.Prime ⌊α * p⌋₊ := by
  classical
  constructor
  · intro h
    by_contra hc
    apply h
    intro α ha hi
    apply Set.infinite_iff_exists_gt.2
    intro N
    by_contra hex
    apply hc
    refine ⟨α, ha, hi, N, ?_⟩
    intro p hp hn hq
    exact hex ⟨p, ⟨hp, hq⟩, hn⟩
  · rintro ⟨α, ha, hi, N, hf⟩ hall
    obtain ⟨p, hp, hn⟩ := (Set.infinite_iff_exists_gt.1 (hall α ha hi)) N
    exact hf p hp.1 hn hp.2

/-- On this interval, every natural number through `N` has floor exactly
`2 * p`, not merely a composite floor when `p` is prime. -/
theorem floor_eq_two_mul_of_le (N : ℕ) {α : ℝ}
    (hlo : 2 ≤ α) (hhi : α < 2 + 1 / ((N : ℝ) + 1))
    {p : ℕ} (hpN : p ≤ N) : ⌊α * (p : ℝ)⌋₊ = 2 * p := by
  have hpn : (p : ℝ) ≤ N := by exact_mod_cast hpN
  have hd : 0 ≤ α - 2 := by linarith
  have hden : 0 < (N : ℝ) + 1 := by positivity
  have hb : (α - 2) * ((N : ℝ) + 1) < 1 := by
    apply (lt_div_iff₀ hden).mp
    linarith
  have hαpos : 0 < α := by linarith
  have hpos : 0 ≤ α * (p : ℝ) := by positivity
  apply (Nat.floor_eq_iff hpos).2
  push_cast
  have hprod : 0 ≤ (α - 2) * ((N : ℝ) - (p : ℝ)) :=
    mul_nonneg hd (by linarith)
  constructor <;> nlinarith

/-- Slopes just above two have no qualifying input at most `N`. -/
theorem no_small_prime_pairs (N : ℕ) {α : ℝ}
    (hlo : 2 < α) (hhi : α < 2 + 1 / ((N : ℝ) + 1)) :
    ∀ p ≤ N, p ∉ primeSet α := by
  intro p hpN hmem
  obtain ⟨hp, hq⟩ := hmem
  rw [floor_eq_two_mul_of_le N hlo.le hhi hpN] at hq
  exact Nat.not_prime_mul (by decide) hp.ne_one hq

/-- The explicit irrational slope lies in the interval used for the obstruction. -/
theorem explicit_slope_bounds (N : ℕ) :
    let α : ℝ := 2 + Real.sqrt 2 / (2 * ((N : ℝ) + 1))
    2 < α ∧ α < 2 + 1 / ((N : ℝ) + 1) ∧ Irrational α := by
  dsimp
  have hr : Irrational (Real.sqrt 2 / ((2 * ((N : ℚ) + 1) : ℚ) : ℝ)) :=
    irrational_sqrt_two.div_ratCast (by positivity)
  have hirr : Irrational (2 + Real.sqrt 2 / (2 * ((N : ℝ) + 1))) := by
    simpa only [Rat.cast_mul, Rat.cast_add, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_one] using
      hr.ratCast_add 2
  have hsqpos : 0 < Real.sqrt 2 := by positivity
  have hsqrt : Real.sqrt 2 < 2 := by
    have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hn : 0 < (N : ℝ) + 1 := by positivity
  have hden : 0 < 2 * ((N : ℝ) + 1) := by positivity
  have hδpos : 0 < Real.sqrt 2 / (2 * ((N : ℝ) + 1)) := by positivity
  have hδb : Real.sqrt 2 / (2 * ((N : ℝ) + 1)) < 1 / ((N : ℝ) + 1) := by
    apply (div_lt_div_iff₀ hden hn).2
    nlinarith
  exact ⟨by linarith, by linarith, hirr⟩

/-- The explicit slope has floor `2 * p` for every natural number `p ≤ N`. -/
theorem explicit_slope_floor (N : ℕ) {p : ℕ} (hpN : p ≤ N) :
    ⌊(2 + Real.sqrt 2 / (2 * ((N : ℝ) + 1))) * (p : ℝ)⌋₊ = 2 * p := by
  obtain ⟨hlo, hhi, _⟩ := explicit_slope_bounds N
  exact floor_eq_two_mul_of_le N hlo.le hhi hpN

/-- An explicit irrational slope above one excludes all inputs through `N`. -/
theorem explicit_arbitrarily_long_initial_obstruction (N : ℕ) :
    let α : ℝ := 2 + Real.sqrt 2 / (2 * ((N : ℝ) + 1))
    1 < α ∧ Irrational α ∧ ∀ p ≤ N, p ∉ primeSet α := by
  dsimp
  obtain ⟨hlo, hhi, hirr⟩ := explicit_slope_bounds N
  exact ⟨by linarith, hirr, no_small_prime_pairs N hlo hhi⟩

/-- There is no bound, uniform over irrational slopes above one, on a first
qualifying prime. -/
theorem arbitrary_obstruction (N : ℕ) :
    ∃ α : ℝ, 1 < α ∧ Irrational α ∧ ∀ p ≤ N, p ∉ primeSet α := by
  refine ⟨2 + Real.sqrt 2 / (2 * ((N : ℝ) + 1)), ?_⟩
  exact explicit_arbitrarily_long_initial_obstruction N

/-- In contrast, every slope in `(1, 2)` has the qualifying input `p = 2`. -/
theorem two_mem_primeSet {α : ℝ} (ha : 1 < α) (hb : α < 2) :
    (2 : ℕ) ∈ primeSet α := by
  change (2 : ℕ).Prime ∧ (⌊α * (2 : ℝ)⌋₊).Prime
  refine ⟨by norm_num, ?_⟩
  by_cases h : α < (3 : ℝ) / 2
  · have hf : ⌊α * (2 : ℝ)⌋₊ = 2 := by
      apply (Nat.floor_eq_iff (by positivity)).2
      constructor <;> norm_num at * <;> linarith
    rw [hf]
    norm_num
  · have hf : ⌊α * (2 : ℝ)⌋₊ = 3 := by
      apply (Nat.floor_eq_iff (by positivity)).2
      constructor <;> norm_num at * <;> linarith
    rw [hf]
    norm_num

end Erdos972
