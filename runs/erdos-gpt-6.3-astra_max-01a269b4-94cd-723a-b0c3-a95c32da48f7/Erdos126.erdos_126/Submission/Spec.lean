import FormalConjecturesUtil
import Submission.Bound

/-!
# Erdős Problem 126

*Reference:* [erdosproblems.com/126](https://www.erdosproblems.com/126)
-/

open Filter

namespace Erdos126

def IsMaximalAddFactorsCard (f : ℕ → ℕ) : Prop := ∀ n,
    IsGreatest
      { m | ∀ (A : Finset ℕ), A.card = n →
        m ≤ (∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)).primeFactors.card}
      (f n)

/--
Let $f(n)$ be maximal such that if $A\subseteq\mathbb{N}$ has $|A| = n$ then
$\prod_{a\neq b\in A}(a + b)$ has at least $f(n)$ distinct prime factors.
Is it true that $\frac{f(n)}{\log n} \to\infty$?
-/
theorem erdos_126 : ∀ (f : ℕ → ℕ), IsMaximalAddFactorsCard f →
    Tendsto (fun n => f n / Real.log n) atTop atTop := by
  intro f hf
  -- Otherwise `f n + 1` would still be a lower bound for every set of size `n`.
  have hbound (n : ℕ) : n ≤ 2 + 6 * f n ^ 3 := by
    by_contra! h
    have hc : f n + 1 ≤ f n := by
      apply (hf n).2
      intro A hA
      by_contra! hlt
      have hle : (sumPrimes A).card ≤ f n := Nat.le_of_lt_succ hlt
      have := (card_le_cubic A).trans
        (Nat.add_le_add_left (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left hle 3)) 2)
      omega
    omega
  apply tendsto_atTop.2
  intro b
  have hlim : Tendsto (fun n : ℕ => 6 * b ^ 3 * Real.log n ^ 3 / ((n : ℝ) - 2))
      atTop (nhds 0) := by
    simpa only [Function.comp_def, one_mul, sub_eq_add_neg, mul_div_assoc, mul_zero] using
      ((Real.tendsto_pow_log_div_mul_add_atTop 1 (-2) 3 one_ne_zero).comp
        tendsto_natCast_atTop_atTop).const_mul (6 * b ^ 3)
  filter_upwards [eventually_gt_atTop 2, hlim.eventually_lt_const zero_lt_one] with n hn h
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  have hc : (n : ℝ) ≤ 2 + 6 * (f n : ℝ) ^ 3 := by exact_mod_cast hbound n
  have ht := (div_lt_iff₀ (sub_pos.mpr hn')).mp h
  apply (le_div_iff₀ (Real.log_pos (by linarith : (1 : ℝ) < n))).mpr
  apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (Nat.cast_nonneg _)
  rw [mul_pow]
  linarith only [ht, hc]

end Erdos126

theorem Erdos126.erdos_126.disproof : ¬ (type_of% @Erdos126.erdos_126) := sorry
