import FormalConjecturesUtil
import Submission.Cubic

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
  have hpoly (n : ℕ) (hn : 3 ≤ n) : n ≤ 20 * f n ^ 3 := by
    -- The greatest universal lower bound among natural numbers is attained.
    obtain ⟨A, hA, he⟩ : ∃ A : Finset ℕ, A.card = n ∧
        (Aux.pairProduct A).primeFactors.card = f n := by
      by_contra! h
      have hnext : f n + 1 ≤ f n := (hf n).2 (by
        intro A hA
        have hle := (hf n).1 A hA
        exact Nat.succ_le_of_lt (lt_of_le_of_ne hle (h A hA).symm))
      omega
    have h := Aux.card_le_cubic A (by omega)
    rw [hA, he] at h
    omega
  apply tendsto_atTop.mpr
  intro C
  rcases le_or_gt C 0 with hC | hC
  · exact Filter.Eventually.of_forall fun n => hC.trans
      (div_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg n))
  · have heps : 0 < 1 / (20 * C^3) := by positivity
    have h := (isLittleO_log_rpow_rpow_atTop 3 (s := 1) zero_lt_one).bound heps
    filter_upwards [tendsto_natCast_atTop_atTop.eventually h, eventually_ge_atTop (3 : ℕ)] with n hn h3
    have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    simp only [Real.rpow_ofNat, Real.rpow_one, Real.norm_of_nonneg (pow_nonneg hlog.le 3),
      Real.norm_of_nonneg (Nat.cast_nonneg n)] at hn
    have hpow : (20 * C^3) * Real.log (n : ℝ)^3 ≤ n := by
      rw [one_div, inv_mul_eq_div] at hn
      simpa [mul_comm] using (le_div_iff₀ (by positivity : 0 < 20*C^3)).mp hn
    have hreal : (n : ℝ) ≤ 20 * (f n : ℝ)^3 := by exact_mod_cast hpoly n h3
    apply (le_div_iff₀ hlog).mpr
    apply (pow_le_pow_iff_left₀ (mul_nonneg hC.le hlog.le) (Nat.cast_nonneg (f n))
      (by decide : 3 ≠ 0)).mp
    rw [mul_pow]
    linarith only [hpow, hreal]

end Erdos126

theorem Erdos126.erdos_126.disproof : ¬ (type_of% @Erdos126.erdos_126) := sorry
