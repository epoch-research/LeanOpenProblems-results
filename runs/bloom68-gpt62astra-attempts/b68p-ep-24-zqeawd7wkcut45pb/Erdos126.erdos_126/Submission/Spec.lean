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
  -- The maximal uniform lower bound is attained at each cardinality.
  have hb (n : ℕ) : n ≤ 16 * (f n)^3 + 2 := by
    have hmin : ∃ A : Finset ℕ, A.card = n ∧
        (∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)).primeFactors.card ≤ f n := by
      by_contra! hall
      have h : f n + 1 ≤ f n := (hf n).2 (fun A hA => hall A hA)
      omega
    obtain ⟨A, rfl, hA⟩ := hmin
    exact (card_le_addFactors A).trans (by gcongr)
  -- Any fixed multiple of log(n), cubed, is little-o of n.
  have ht : Tendsto (fun n : ℕ => Real.log n ^ 3 / n) atTop (nhds 0) := by
    simpa only [one_mul, add_zero, Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 3 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  apply tendsto_atTop.mpr
  intro c
  have hc : Tendsto (fun n : ℕ => (32*c^3) * (Real.log n ^ 3 / n)) atTop (nhds 0) := by
    simpa only [mul_zero] using ht.const_mul (32*c^3)
  filter_upwards [hc.eventually_lt_const (by norm_num : (0 : ℝ) < 1),
    eventually_ge_atTop (4 : ℕ)] with n hsmall hn
  have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hbound : (n : ℝ) ≤ 32 * (f n : ℝ)^3 := by
    exact_mod_cast (show n ≤ 32 * (f n)^3 by have := hb n; omega)
  change (32*c^3) * (Real.log n ^ 3 / n) < 1 at hsmall
  rw [← mul_div_assoc] at hsmall
  have hnum := (div_lt_iff₀ (zero_lt_one.trans hn')).mp hsmall
  have hcube : (c * Real.log n)^3 < (f n : ℝ)^3 := by rw [mul_pow]; linarith
  exact ((lt_div_iff₀ (Real.log_pos hn')).mpr
    (lt_of_pow_lt_pow_left₀ 3 (Nat.cast_nonneg _) hcube)).le

end Erdos126

theorem Erdos126.erdos_126.disproof : ¬ (type_of% @Erdos126.erdos_126) := sorry
