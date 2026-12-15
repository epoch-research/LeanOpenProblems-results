import Mathlib

/-! # Bounds for the number of divisors -/

noncomputable section
open Real
open scoped ArithmeticFunction.sigma

namespace Erdos975

/-- Each divisor of `a * b` is the product of a divisor of `a` and one of `b`. -/
lemma tau_submul (a b : ℕ) : σ 0 (a * b) ≤ σ 0 a * σ 0 b := by
  simp only [ArithmeticFunction.sigma_zero_apply]
  refine le_trans (Finset.card_le_card ?_) (Finset.card_image₂_le (· * ·) a.divisors b.divisors)
  intro d hd
  obtain ⟨hd, hab⟩ := Nat.mem_divisors.mp hd
  obtain ⟨u, v, hu, hv, rfl⟩ := dvd_mul.mp hd
  exact Finset.mem_image₂.mpr ⟨u, Nat.mem_divisors.mpr ⟨hu, left_ne_zero_of_mul hab⟩,
    v, Nat.mem_divisors.mpr ⟨hv, right_ne_zero_of_mul hab⟩, rfl⟩

/-- A uniform divisor bound for numbers with all prime factors at least `p`. -/
lemma tau_rough_bound {L : ℝ} (hL : 0 < L) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ b p : ℕ, 0 < b → (∀ q ∈ b.primeFactors, p ≤ q) →
      (σ 0 b : ℝ) ≤ B * exp (log (b : ℝ) / max L (log (p : ℝ))) := by
  -- Only primes below `exp L` need a correction factor larger than one.
  let C (q : ℕ) := max (L / log q) 1
  let S := Nat.primesBelow ⌈exp L⌉₊
  have hC (q : ℕ) : 1 ≤ C q := le_max_right _ _
  refine ⟨∏ q ∈ S, C q, Finset.one_le_prod (fun q _ => hC q), ?_⟩
  intro b p hb hbp
  have hB : (∏ q ∈ b.primeFactors, C q) ≤ ∏ q ∈ S, C q := by
    rw [← Finset.prod_filter_ne_one]
    apply Finset.prod_mono_set_of_one_le hC
    intro q hq
    obtain ⟨hq, hne⟩ := Finset.mem_filter.mp hq
    have hprime := Nat.prime_of_mem_primeFactors hq
    have hlt : log q < L :=
      lt_of_not_ge fun h => hne (max_eq_right ((div_le_one₀ hprime.log_pos).mpr h))
    exact Nat.mem_primesBelow.mpr ⟨Nat.lt_ceil.mpr (lt_exp_of_log_lt hlt), hprime⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hB (exp_nonneg _))
  rw [ArithmeticFunction.sigma_zero_apply, Nat.card_divisors hb.ne', Nat.cast_prod,
    log_nat_eq_sum_factorization b, Finsupp.sum, Nat.support_factorization, Finset.sum_div,
    exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod (fun _ _ => by positivity) ?_
  intro q hq
  rw [Nat.cast_add, Nat.cast_one]
  have hqpos := (Nat.prime_of_mem_primeFactors hq).log_pos
  have hpq : log p ≤ log q := by
    rcases p.eq_zero_or_pos with rfl | hp
    · simpa using hqpos.le
    · exact log_le_log (Nat.cast_pos.mpr hp) (Nat.cast_le.mpr (hbp q hq))
  have hM : max L (log p) ≤ C q * log q :=
    max_le ((div_le_iff₀ hqpos).mp (le_max_left _ _))
      (hpq.trans (le_mul_of_one_le_left hqpos.le (hC q)))
  -- For exponent `a`, use `a + 1 ≤ C q * (a * log q / max L (log p) + 1)`.
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (zero_le_one.trans (hC q)))
  rw [mul_add, mul_one]
  refine add_le_add ?_ (hC q)
  rw [← mul_div_assoc, le_div_iff₀ (lt_max_of_lt_left hL), mul_left_comm (C q)]
  exact mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg _)

end Erdos975
