import FormalConjecturesUtil
import Submission.Packing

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
  have hbound (n : ℕ) (hn : 258 ≤ n) : n ≤ 11 * (f n)^3 := by
    -- If no set attained a count at most `f n`, then `f n + 1` would
    -- still be a uniform lower bound, contradicting maximality.
    have hex : ∃ A : Finset ℕ, A.card = n ∧
        (∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)).primeFactors.card ≤ f n := by
      by_contra! h
      have hle : f n + 1 ≤ f n := (hf n).2 (by
        intro A ha
        exact h A ha)
      omega
    obtain ⟨A, ha, hc⟩ := hex
    calc
      n = A.card := ha.symm
      _ ≤ 11 * (∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)).primeFactors.card^3 :=
        polynomial_bound A (by omega)
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc _)
  have hlog : Tendsto (fun n : ℕ => Real.log n ^ 3 / n) atTop (nhds 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 3 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  apply tendsto_atTop.mpr
  intro r
  have hsmall : Tendsto (fun n : ℕ => 11 * r^3 * Real.log n ^ 3 / n) atTop (nhds 0) := by
    simpa only [mul_zero, mul_div_assoc] using hlog.const_mul (11 * r^3)
  filter_upwards [hsmall.eventually_lt_const zero_lt_one, eventually_ge_atTop (258 : ℕ)] with n hs hn
  have hn₁ : 1 < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hr := (div_lt_iff₀ (zero_lt_one.trans hn₁)).mp hs
  have hfn : (n : ℝ) ≤ 11 * (f n : ℝ)^3 := by exact_mod_cast hbound n hn
  apply (le_div_iff₀ (Real.log_pos hn₁)).2
  apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (Nat.cast_nonneg _)
  rw [mul_pow]
  linarith

end Erdos126

theorem Erdos126.erdos_126.disproof : ¬ (type_of% @Erdos126.erdos_126) := sorry
