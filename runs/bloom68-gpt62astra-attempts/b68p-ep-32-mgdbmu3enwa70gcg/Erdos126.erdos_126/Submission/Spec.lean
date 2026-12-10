import FormalConjecturesUtil
import Submission.Cover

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
  have hb (n : ℕ) : n ≤ 16 * f n ^ 3 + 2 := by
    -- If every size-n set had more than f(n) prime factors, f(n)+1 would
    -- still be an admissible lower bound, contrary to maximality.
    obtain ⟨A, hAn, hA⟩ : ∃ A : Finset ℕ, A.card = n ∧
        (∏ x ∈ A.offDiag, (x.1 + x.2)).primeFactors.card ≤ f n := by
      by_contra! h
      have hs : f n + 1 ≤ f n := (hf n).2 (fun A hAn => h A hAn)
      omega
    calc
      n = A.card := hAn.symm
      _ ≤ _ := offDiag_bound A
      _ ≤ 16 * f n ^ 3 + 2 := by gcongr
  apply tendsto_atTop.2
  intro c
  let t := max c 1
  have ht : 0 < t := zero_lt_one.trans_le (le_max_right ..)
  have hlim : Tendsto (fun n : ℕ => Real.log n ^ 3 / ((n : ℝ) - 2)) atTop (nhds 0) := by
    simpa [Function.comp_def, sub_eq_add_neg] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 (-2) 3 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have hsmall := hlim.eventually_lt_const (show (0 : ℝ) < 1 / (16 * t ^ 3) by positivity)
  filter_upwards [hsmall, eventually_ge_atTop (3 : ℕ)] with n hn hn3
  have hN : (2 : ℝ) < n := by exact_mod_cast (show 2 < n by omega)
  have hlog : 0 < Real.log n := Real.log_pos (by linarith)
  apply (le_max_left c 1).trans ((le_div_iff₀ hlog).2 ?_)
  change t * Real.log n ≤ f n
  by_contra! h
  have hpow : (f n : ℝ)^3 ≤ (t * Real.log n)^3 := by gcongr
  have hcard : (n : ℝ) ≤ 16 * (f n : ℝ)^3 + 2 := by exact_mod_cast hb n
  have hlt := (div_lt_div_iff₀ (sub_pos.mpr hN) (show (0:ℝ) < 16 * t^3 by positivity)).mp hn
  nlinarith only [hpow, hcard, hlt]

end Erdos126

theorem Erdos126.erdos_126.disproof : ¬ (type_of% @Erdos126.erdos_126) := sorry
