import FormalConjecturesUtil
import Submission.Size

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
  -- Maximality gives a set attaining at most `f n` distinct primes:
  -- otherwise `f n + 1` would also be a universal lower bound.
  have cubic (n : ℕ) : n ≤ 2 + f n + 32 * (f n)^3 := by
    obtain ⟨A, hcard, hfac⟩ : ∃ A : Finset ℕ, A.card = n ∧
        (∏ ⟨a,b⟩ ∈ A.offDiag, (a+b)).primeFactors.card ≤ f n := by
      by_contra! h
      have hbad : f n + 1 ≤ f n := (hf n).2 (fun A hA => h A hA)
      omega
    calc
      n = A.card := hcard.symm
      _ ≤ _ := Erdos126Aux.size_bound A
      _ ≤ _ := by gcongr
  -- Compare this cubic bound to `(log n)^3 = o(n)`.
  have hlim : Tendsto (fun n : ℕ => (Real.log n)^3 / n) atTop (nhds 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 3 one_ne_zero).comp tendsto_natCast_atTop_atTop
  refine tendsto_atTop.2 fun R => ?_
  let C := max R 1
  have hC : 0 < C := zero_lt_one.trans_le (le_max_right _ _)
  have hD : 0 < 35 * C^3 := by positivity
  filter_upwards [eventually_gt_atTop (2 : ℕ), hlim.eventually_lt_const (one_div_pos.mpr hD)]
    with n hn hsmall
  have hb := cubic n
  have h₁ : 1 ≤ f n := by
    by_contra h
    have h₀ : f n = 0 := by omega
    simp [h₀] at hb
    omega
  have hfc := le_self_pow₀ h₁ (by decide : 3 ≠ 0)
  have hnle : (n : ℝ) ≤ 35 * (f n : ℝ)^3 := by
    exact_mod_cast (show n ≤ 35 * (f n)^3 by omega)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlog := Real.log_pos (by exact_mod_cast (show 1 < n by omega) : (1 : ℝ) < n)
  have hs := (div_lt_div_iff₀ hnpos hD).mp hsmall
  refine (le_max_left R 1).trans ((le_div_iff₀ hlog).2 ?_)
  change C * Real.log n ≤ (f n : ℝ)
  by_contra! h
  have hp := pow_le_pow_left₀ (Nat.cast_nonneg (f n) : (0 : ℝ) ≤ f n) h.le 3
  linarith only [hp, hs, hnle]

end Erdos126

theorem Erdos126.erdos_126.disproof : ¬ (type_of% @Erdos126.erdos_126) := sorry
