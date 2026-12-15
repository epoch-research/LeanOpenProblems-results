import FormalConjecturesUtil
import Submission.Main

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
  -- Step 1: the combinatorial bound `n ≤ 8 * (f n)^3 + 5`.
  have hbound : ∀ n, n ≤ 8 * (f n) ^ 3 + 5 := by
    intro n
    by_contra hlt
    push Not at hlt
    have hmem : f n + 1 ∈ { m | ∀ (A : Finset ℕ), A.card = n →
          m ≤ (∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)).primeFactors.card} := by
      intro A hA
      have h1 := Erdos126Aux.main_bound A
      rw [hA] at h1
      by_contra hc
      have hc' : (∏ x ∈ A.offDiag, (x.1 + x.2)).primeFactors.card ≤ f n := by
        have : ¬ (f n + 1 ≤ (∏ x ∈ A.offDiag, (x.1 + x.2)).primeFactors.card) := hc
        omega
      have h2 := Nat.pow_le_pow_left hc' 3
      omega
    have := (hf n).2 hmem
    omega
  -- Step 2: `(log n)^3 = o(n)`.
  rw [Filter.tendsto_atTop]
  intro K
  obtain ⟨K', hK'def⟩ : ∃ K', K' = max K 1 := ⟨_, rfl⟩
  have hK'pos : 0 < K' := by rw [hK'def]; exact lt_of_lt_of_le one_pos (le_max_right _ _)
  have hKK' : K ≤ K' := by rw [hK'def]; exact le_max_left _ _
  have hc : 0 < 1 / (16 * K' ^ 3) := by positivity
  have hlo := (Real.isLittleO_pow_log_id_atTop (n := 3)).def hc
  have hlo' : ∀ᶠ n : ℕ in atTop, ‖Real.log (n : ℝ) ^ 3‖ ≤ 1 / (16 * K' ^ 3) * ‖id (n : ℝ)‖ :=
    tendsto_natCast_atTop_atTop.eventually hlo
  filter_upwards [hlo', eventually_ge_atTop 10] with n hn hn10
  have hn10' : (10 : ℝ) ≤ n := by exact_mod_cast hn10
  have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  rw [Real.norm_of_nonneg (by positivity), id, Real.norm_of_nonneg (by positivity)] at hn
  have hb : (n : ℝ) ≤ 8 * (f n : ℝ) ^ 3 + 5 := by exact_mod_cast hbound n
  have h3 : (K' * Real.log (n : ℝ)) ^ 3 ≤ (f n : ℝ) ^ 3 := by
    have e : (K' * Real.log (n : ℝ)) ^ 3 = K' ^ 3 * Real.log (n : ℝ) ^ 3 := by ring
    have h4 : K' ^ 3 * Real.log (n : ℝ) ^ 3 ≤ K' ^ 3 * (1 / (16 * K' ^ 3) * (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hn (by positivity)
    have h5 : K' ^ 3 * (1 / (16 * K' ^ 3) * (n : ℝ)) = (n : ℝ) / 16 := by
      field_simp
    rw [e]
    linarith
  have h6 : K' * Real.log (n : ℝ) ≤ (f n : ℝ) :=
    le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h3
  calc K ≤ K' := hKK'
    _ ≤ (f n : ℝ) / Real.log (n : ℝ) := (le_div_iff₀ hlogpos).2 h6

end Erdos126

theorem Erdos126.erdos_126.disproof : ¬ (type_of% @Erdos126.erdos_126) := sorry
