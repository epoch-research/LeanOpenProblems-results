import Mathlib

namespace Erdos1057

open Finset Filter

/-- Every divisor of `a * b` is a product of a divisor of `a` and a divisor of `b`. -/
theorem card_divisors_mul_le (a b : ℕ) :
    (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  calc
    _ ≤ ((a.divisors ×ˢ b.divisors).image (fun p => p.1 * p.2)).card := by
      apply card_le_card
      intro d hd
      obtain ⟨hdvd, hab⟩ := Nat.mem_divisors.mp hd
      obtain ⟨x, y, hx, hy, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hdvd
      obtain ⟨ha, hb⟩ := mul_ne_zero_iff.mp hab
      exact mem_image.mpr ⟨(x, y), mem_product.mpr
        ⟨Nat.mem_divisors.mpr ⟨hx, ha⟩, Nat.mem_divisors.mpr ⟨hy, hb⟩⟩, rfl⟩
    _ ≤ _ := card_image_le.trans_eq (card_product _ _)

/-- Sum over pairs with product `n`, then drop the restriction on their product. -/
private theorem divisor_moment_step (X k : ℕ) :
    (∑ n ∈ Ioc 0 X, (n.divisors.card : ℝ) ^ (k + 1) / n) ≤
      (∑ n ∈ Ioc 0 X, (n.divisors.card : ℝ) ^ k / n) ^ 2 := by
  let f (n : ℕ) : ℝ := (n.divisors.card : ℝ) ^ k / n
  calc
    _ ≤ ∑ n ∈ Ioc 0 X, ∑ p ∈ Ioc 0 X ×ˢ Ioc 0 X with p.1 * p.2 = n, f p.1 * f p.2 := by
      refine sum_le_sum fun n hn => ?_
      obtain ⟨hn₀, hnX⟩ := mem_Ioc.mp hn
      rw [← Nat.divisorsAntidiagonal_eq_prod_filter_of_le hn₀.ne' hnX]
      calc
        _ = ∑ _p ∈ n.divisorsAntidiagonal, f n := by
          rw [sum_const, ← Nat.map_div_right_divisors, card_map, nsmul_eq_mul,
            pow_succ', mul_div_assoc]
        _ ≤ _ := by
          refine sum_le_sum fun p hp => ?_
          have he := (Nat.mem_divisorsAntidiagonal.mp hp).1
          dsimp only [f]
          rw [div_mul_div_comm, ← Nat.cast_mul, he, ← mul_pow]
          apply div_le_div_of_nonneg_right _ (by positivity)
          apply pow_le_pow_left₀ (by positivity)
          rw [← he]
          exact_mod_cast card_divisors_mul_le p.1 p.2
    _ = ∑ p ∈ Ioc 0 X ×ˢ Ioc 0 X with p.1 * p.2 ∈ Ioc 0 X, f p.1 * f p.2 :=
      sum_fiberwise_eq_sum_filter _ _ (fun p : ℕ × ℕ => p.1 * p.2) (fun p => f p.1 * f p.2)
    _ ≤ ∑ p ∈ Ioc 0 X ×ˢ Ioc 0 X, f p.1 * f p.2 := by
      refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p _ _ => ?_
      dsimp only [f]
      positivity
    _ = _ := by rw [sum_product, sq, sum_mul_sum]

theorem divisor_harmonic (X k : ℕ) :
    (∑ n ∈ Ico 1 (X + 1), (n.divisors.card : ℝ) ^ k / n) ≤ (1 + Real.log X) ^ (2 ^ k) := by
  rw [Ico_add_one_right_eq_Icc]
  induction k with
  | zero =>
    simpa only [pow_zero, pow_one, one_div, harmonic_eq_sum_Icc, Rat.cast_sum,
      Rat.cast_inv, Rat.cast_natCast] using harmonic_le_one_add_log X
  | succ k ih =>
    have hI : Icc 1 X = Ioc 0 X := Icc_add_one_left_eq_Ioc 0 X
    rw [hI] at ih ⊢
    rw [pow_succ 2 k, pow_mul]
    exact (divisor_moment_step X k).trans (pow_le_pow_left₀ (by positivity) ih 2)

/-- One constant controls every exponent of each small prime. -/
private theorem succ_pow_bound (s : ℕ) :
    ∃ B : ℕ, 0 < B ∧ ∀ e : ℕ, (e + 1) ^ s ≤ B * 2 ^ e := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt s (show (1 : ℝ) < 2 by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds zero_lt_one))
  refine ⟨N ^ s + 2, by positivity, fun e => ?_⟩
  by_cases he : N ≤ e + 1
  · have hr : ((e + 1 : ℕ) : ℝ) ^ s < 2 ^ (e + 1) :=
      (div_lt_one (by positivity)).mp (hN (e + 1) he)
    have h : (e + 1) ^ s ≤ 2 ^ (e + 1) := by exact_mod_cast hr.le
    rw [pow_succ'] at h
    exact h.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
  · exact (Nat.pow_le_pow_left (le_of_not_ge he) s).trans
      ((Nat.le_add_right _ 2).trans (Nat.le_mul_of_pos_right _ (by positivity)))

/-- The small primes contribute at most `2 ^ s` copies of the constant `B`.
For every larger prime the prime power itself suffices. -/
private theorem divisor_power_bound (s : ℕ) :
    ∃ C : ℕ, ∀ m : ℕ, m ≠ 0 → m.divisors.card ^ s ≤ C * m := by
  obtain ⟨B, hB, hb⟩ := succ_pow_bound s
  refine ⟨B ^ (2 ^ s), fun m hm => ?_⟩
  rw [Nat.card_divisors hm, ← prod_pow]
  calc
    _ ≤ ∏ p ∈ m.primeFactors, (if p < 2 ^ s then B else 1) * p ^ m.factorization p := by
      refine prod_le_prod' fun p hp => ?_
      split
      · exact (hb _).trans (Nat.mul_le_mul_left B
          (Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors hp).two_le _))
      · rename_i hlarge
        rw [one_mul]
        calc
          _ ≤ (2 ^ m.factorization p) ^ s := Nat.pow_le_pow_left Nat.lt_two_pow_self _
          _ = (2 ^ s) ^ m.factorization p := Nat.pow_right_comm _ _ _
          _ ≤ _ := Nat.pow_le_pow_left (le_of_not_gt hlarge) _
    _ ≤ _ := by
      rw [prod_mul_distrib, ← Nat.prod_primeFactors_pow_factorization hm,
        ← prod_filter (fun p => p < 2 ^ s) (fun _ => B), prod_const]
      apply Nat.mul_le_mul_right
      apply Nat.pow_le_pow_right hB
      have hsub : m.primeFactors.filter (fun p => p < 2 ^ s) ⊆ range (2 ^ s) :=
        fun _ hp => mem_range.mpr (mem_filter.mp hp).2
      exact (card_le_card hsub).trans_eq (card_range _)

theorem divisor_small (t k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, m ≤ n ^ t → m.divisors.card ^ k ≤ n := by
  obtain ⟨C, hC⟩ := divisor_power_bound (k * (t + 1))
  filter_upwards [eventually_ge_atTop C, eventually_ge_atTop 1] with n hn hn₁ m hm
  rcases eq_or_ne m 0 with rfl | hm₀
  · cases k <;> simp [hn₁]
  apply le_of_pow_le_pow_left₀ (Nat.succ_ne_zero t) (Nat.zero_le _)
  rw [← pow_mul, pow_succ' n t]
  exact (hC m hm₀).trans (Nat.mul_le_mul hn hm)

end Erdos1057
