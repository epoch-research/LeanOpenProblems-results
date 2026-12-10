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
  have bound (n : ℕ) : n ≤ 24 * f n ^ 3 + 2 := by
    obtain ⟨A, hA, hr⟩ : ∃ A : Finset ℕ, A.card = n ∧
        (∏ e ∈ A.offDiag, (e.1 + e.2)).primeFactors.card ≤ f n := by
      by_contra! h
      apply Nat.not_succ_le_self (f n)
      apply (hf n).2
      exact fun A hA ↦ h A hA
    have hb := card_le_cube_primeFactors A
    rw [hA] at hb
    exact hb.trans (by gcongr)
  have asym : Asymptotics.IsLittleO atTop (fun x : ℝ ↦ Real.log x ^ 3) (fun x ↦ x) := by
    simpa only [Real.rpow_natCast, Real.rpow_one] using
      isLittleO_log_rpow_rpow_atTop ((3 : ℕ) : ℝ) (by norm_num : (0 : ℝ) < 1)
  apply tendsto_atTop.mpr
  intro R
  let C := max R 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hd : 0 < 48 * C ^ 3 := by positivity
  have he := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (asym.bound (inv_pos.mpr hd))
  filter_upwards [he, eventually_ge_atTop 4] with n hn hn4
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hlim : Real.log n ^ 3 ≤ (n : ℝ) / (48 * C ^ 3) := by
    simpa only [Real.norm_of_nonneg (pow_nonneg hlog.le 3), Real.norm_of_nonneg (Nat.cast_nonneg n),
      div_eq_inv_mul] using hn
  have hbound : (n : ℝ) ≤ 24 * (f n : ℝ) ^ 3 + 2 := by exact_mod_cast bound n
  have hn4' : 4 ≤ (n : ℝ) := by exact_mod_cast hn4
  apply (le_max_left R 1).trans
  apply (le_div_iff₀ hlog).mpr
  apply (pow_le_pow_iff_left₀ (mul_nonneg hC.le hlog.le) (Nat.cast_nonneg (f n))
    (by decide : (3 : ℕ) ≠ 0)).mp
  rw [mul_pow]
  nlinarith only [(le_div_iff₀ hd).mp hlim, hbound, hn4']

end Erdos126

theorem Erdos126.erdos_126.disproof : ¬ (type_of% @Erdos126.erdos_126) := sorry
