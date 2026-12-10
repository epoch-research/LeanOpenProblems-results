import FormalConjecturesUtil
import Submission.CardBound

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
  have bound (n : ℕ) : n ≤ 400 * (f n + 1) ^ 3 := by
    -- The greatest uniform lower bound is attained: otherwise its successor works.
    obtain ⟨A, ha, hs⟩ : ∃ A : Finset ℕ, A.card = n ∧
        (∏ z ∈ A.offDiag, (z.1 + z.2)).primeFactors.card ≤ f n := by
      by_contra! h
      have hle : f n + 1 ≤ f n := by
        apply (hf n).2
        intro A hA
        exact h A hA
      omega
    calc
      n = A.card := ha.symm
      _ ≤ _ := card_bound A
      _ ≤ _ := by gcongr
  apply tendsto_atTop.2
  intro b
  have hsmall := (((Real.isLittleO_pow_log_id_atTop (n := 3)).const_mul_left
    (3200 * b ^ 3)).comp_tendsto (tendsto_natCast_atTop_atTop (R := ℝ))).def
    (c := (1/2 : ℝ)) (by norm_num)
  filter_upwards [hsmall, eventually_ge_atTop (401 : ℕ)] with n hn hlarge
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  apply (le_div_iff₀ hlog).mpr
  by_contra! hlt
  have hfn : 1 ≤ f n := by
    by_contra! hf0
    have hz : f n = 0 := by omega
    have := bound n
    rw [hz] at this
    omega
  have hfn' : (1 : ℝ) ≤ f n := by exact_mod_cast hfn
  have hbd : (n : ℝ) ≤ 400 * ((f n : ℝ) + 1) ^ 3 := by exact_mod_cast bound n
  have hub : (f n : ℝ) + 1 ≤ 2 * (b * Real.log n) := by linarith only [hfn', hlt]
  have hh := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ f n + 1) hub 3) (by norm_num : 0 ≤ (400 : ℝ))
  change ‖3200 * b ^ 3 * Real.log n ^ 3‖ ≤ (1/2 : ℝ) * ‖(n : ℝ)‖ at hn
  simp only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)] at hn
  have hhalf := (le_abs_self _).trans hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  nlinarith only [hh, hbd, hhalf, hnpos]

end Erdos126

theorem Erdos126.erdos_126.disproof : ¬ (type_of% @Erdos126.erdos_126) := sorry
