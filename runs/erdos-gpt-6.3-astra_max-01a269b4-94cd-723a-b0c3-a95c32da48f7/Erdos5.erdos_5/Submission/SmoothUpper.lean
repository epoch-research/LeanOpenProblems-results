import Submission.Live

/-!
# Logarithmic moments of smooth numbers

Peel off one prime factor at a time. For `p ≥ 2` the new cutoff `N / p` is at
most half the original cutoff, so induction sums the contributions of all powers.
-/

open Finset Real

namespace Erdos5.Sift

private lemma smooth_card_le (N z : ℕ) :
    ((Nat.smoothNumbersUpTo N (z+1)).card : ℝ) ≤ N := by
  exact Nat.cast_le.mpr (Nat.le.intro
    (Nat.smoothNumbersUpTo_card_add_roughNumbersUpTo_card N (z+1)))

private lemma two_mul_div_prime_le {p : ℕ} (hp : p.Prime) {x : ℝ} (hx : 0 ≤ x) :
    2 * x / p ≤ x := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hp.pos), mul_comm x]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hp.two_le) hx

/-- Bound a weighted sum of `p`-adic orders given a bound on the total increment
when multiplying by `p`. -/
private lemma smooth_order_le {z p : ℕ} (hp : p.Prime) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n)
    {A : ℝ} (hA : 0 ≤ A)
    (step : ∀ M : ℕ, (∑ m ∈ Nat.smoothNumbersUpTo M (z+1),
      (((m.factorization p : ℝ) + 1) * f (p*m) - (m.factorization p : ℝ) * f m)) ≤ A * M)
    (N : ℕ) :
    ∑ n ∈ Nat.smoothNumbersUpTo N (z+1), (n.factorization p : ℝ) * f n ≤
      2 * (A * N) / p := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hN : N = 0
    · simp [hN, Nat.smoothNumbersUpTo, sum_filter]
    let M := N / p
    have hsub : (Nat.smoothNumbersUpTo N (z+1)).filter (p ∣ ·) ⊆
        (Nat.smoothNumbersUpTo M (z+1)).image (p * ·) := by
      intro n hn
      obtain ⟨hs, hd⟩ := mem_filter.mp hn
      obtain ⟨hnN, hnz⟩ := Nat.mem_smoothNumbersUpTo.mp hs
      exact mem_image.mpr ⟨n / p, Nat.mem_smoothNumbersUpTo.mpr
        ⟨Nat.div_le_div_right hnN, Nat.mem_smoothNumbers_of_dvd hnz (Nat.div_dvd_of_dvd hd)⟩,
        Nat.mul_div_cancel' hd⟩
    have hrec := ih M (Nat.div_lt_self (Nat.pos_of_ne_zero hN) hp.one_lt)
    calc
      _ = ∑ n ∈ Nat.smoothNumbersUpTo N (z+1) with p ∣ n,
          (n.factorization p : ℝ) * f n := by
        refine (sum_filter_of_ne fun n _ hn => ?_).symm
        by_contra hd
        exact hn (by simp [Nat.factorization_eq_zero_of_not_dvd hd])
      _ ≤ ∑ n ∈ (Nat.smoothNumbersUpTo M (z+1)).image (p * ·),
          (n.factorization p : ℝ) * f n :=
        sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => mul_nonneg (Nat.cast_nonneg _) (hf n)
      _ = ∑ m ∈ Nat.smoothNumbersUpTo M (z+1), ((m.factorization p : ℝ) + 1) * f (p*m) := by
        rw [sum_image (mul_right_injective₀ hp.ne_zero).injOn]
        refine sum_congr rfl fun m hm => ?_
        have hm0 := Nat.ne_zero_of_mem_smoothNumbers (Nat.mem_smoothNumbersUpTo.mp hm).2
        rw [Nat.factorization_mul hp.ne_zero hm0, Finsupp.add_apply, hp.factorization_self,
          Nat.cast_add, Nat.cast_one, add_comm]
      _ ≤ A * M + ∑ m ∈ Nat.smoothNumbersUpTo M (z+1), (m.factorization p : ℝ) * f m := by
        rw [← sub_le_iff_le_add, ← sum_sub_distrib]
        exact step M
      _ ≤ A * M + A * M := add_le_add le_rfl
        (hrec.trans (two_mul_div_prime_le hp (mul_nonneg hA (Nat.cast_nonneg _))))
      _ = (2 * A) * M := by ring
      _ ≤ (2 * A) * ((N : ℝ) / p) := mul_le_mul_of_nonneg_left Nat.cast_div_le (by positivity)
      _ = 2 * (A * N) / p := by rw [← mul_div_assoc, mul_assoc]

private lemma smooth_order_sum (N z : ℕ) {p : ℕ} (hp : p.Prime) :
    ∑ n ∈ Nat.smoothNumbersUpTo N (z+1), (n.factorization p : ℝ) ≤ 2 * N / p := by
  have h := smooth_order_le (z := z) hp (fun _ => 1) (fun _ => zero_le_one) zero_le_one
  simpa using h (fun M => by simpa using smooth_card_le M z) N

/-- Sum the contributions from the small primes using the factorial estimate. -/
private lemma smooth_weighted_log {z : ℕ} (hz : 1 < z) (N : ℕ) (f : ℕ → ℝ)
    {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ p ∈ small z, (∑ n ∈ Nat.smoothNumbersUpTo N (z+1),
      (n.factorization p : ℝ) * f n) ≤ B / p) :
    ∑ n ∈ Nat.smoothNumbersUpTo N (z+1), log (n : ℝ) * f n ≤ B * (2 * log z) := by
  calc
    _ = ∑ p ∈ small z, (∑ n ∈ Nat.smoothNumbersUpTo N (z+1),
          (n.factorization p : ℝ) * f n) * log p := by
      simp_rw [sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun n hn => ?_
      have hsub : n.primeFactors ⊆ small z :=
        Nat.primeFactors_subset_of_mem_smoothNumbers (Nat.mem_smoothNumbersUpTo.mp hn).2
      have he : log n = ∑ p ∈ small z, (n.factorization p : ℝ) * log p := by
        rw [log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
        refine sum_subset hsub fun p _ hp => ?_
        have h0 : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
        simp [h0]
      rw [he, sum_mul]
      exact sum_congr rfl fun p _ => mul_right_comm ..
    _ ≤ B * ∑ p ∈ small z, log (p : ℝ) / p := by
      rw [mul_sum]
      refine sum_le_sum fun p hp => ?_
      rw [← mul_div_assoc, ← div_mul_eq_mul_div]
      exact mul_le_mul_of_nonneg_right (h p hp) (log_natCast_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left (prime_log_sum hz fun _ hp => mem_small.mp hp) hB

private lemma smooth_first_moment (N : ℕ) {z : ℕ} (hz : 1 < z) :
    ∑ n ∈ Nat.smoothNumbersUpTo N (z+1), log (n : ℝ) ≤ 4 * log z * N := by
  have h := smooth_weighted_log hz N (fun _ => 1) (B := 2 * N) (by positivity)
    (fun p hp => by simpa using smooth_order_sum N z (mem_small.mp hp).1)
  simp only [mul_one] at h
  exact h.trans_eq (by ring)

/-- The logarithmic second moment of the `z`-smooth numbers through `N` is
bounded by a constant times `N (log z)²`. -/
theorem smooth_log_sq : ∃ D : ℝ, 0 < D ∧ ∀ (N z : ℕ), 1 < z →
    ∑ n ∈ smooth (range (N+1)) z, (log (n : ℝ))^2 ≤ D * N * (log z)^2 := by
  refine ⟨24, by norm_num, ?_⟩
  intro N z hz
  have hz0 := log_natCast_nonneg z
  simp_rw [sq]
  refine (smooth_weighted_log hz N (fun n => log n) (B := 2 * (6 * log z * N))
    (by positivity) ?_).trans_eq (by ring)
  intro p hp
  obtain ⟨hprime, hpz⟩ := mem_small.mp hp
  refine smooth_order_le hprime (fun n => log n) log_natCast_nonneg (by positivity) ?_ N
  intro M
  calc
    _ = (∑ m ∈ Nat.smoothNumbersUpTo M (z+1), log (m : ℝ)) +
        (∑ m ∈ Nat.smoothNumbersUpTo M (z+1), ((m.factorization p : ℝ) + 1)) * log p := by
      rw [sum_mul, ← sum_add_distrib]
      refine sum_congr rfl fun m hm => ?_
      have hm0 := Nat.ne_zero_of_mem_smoothNumbers (Nat.mem_smoothNumbersUpTo.mp hm).2
      rw [Nat.cast_mul, log_mul (Nat.cast_ne_zero.mpr hprime.ne_zero) (Nat.cast_ne_zero.mpr hm0)]
      ring
    _ ≤ 4 * log z * M + ((M : ℝ) + M) * log z := by
      refine add_le_add (smooth_first_moment M hz) (mul_le_mul ?_
        (log_le_log (Nat.cast_pos.mpr hprime.pos) (Nat.cast_le.mpr hpz))
        (log_natCast_nonneg _) (by positivity))
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
      exact add_le_add ((smooth_order_sum M z hprime).trans
        (two_mul_div_prime_le hprime (Nat.cast_nonneg _))) (smooth_card_le M z)
    _ = 6 * log z * M := by ring

end Erdos5.Sift
