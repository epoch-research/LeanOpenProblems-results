import FormalConjecturesUtil
import Submission.Count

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
  intro f hgreat
  have bound (n : ℕ) : n ≤ 16 * (f n)^3 + 3 := by
    by_contra! hn
    suffices f n + 1 ≤ f n by omega
    apply (hgreat n).2
    intro A hA
    let s := (∏ z ∈ A.offDiag, (z.1 + z.2)).primeFactors.card
    change f n + 1 ≤ s
    by_contra! hsmall
    have hs : n ≤ 16 * s^3 + 3 := hA ▸ E126.card_bound A
    have hs' : s ≤ f n := by omega
    have : 16 * s^3 + 3 ≤ 16 * (f n)^3 + 3 := by gcongr
    omega
  apply tendsto_atTop.2
  intro c
  let C := max c 1
  have hC : 0 < C := zero_lt_one.trans_le (le_max_right _ _)
  have hlim := (isLittleO_log_rpow_rpow_atTop (3 : ℝ) (s := 1) zero_lt_one).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hevent := hlim.bound (c := 1 / (32 * C^3)) (by positivity)
  filter_upwards [hevent, eventually_ge_atTop (6 : ℕ)] with n hn hn6
  have hnR : (6 : ℝ) ≤ n := by exact_mod_cast hn6
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hb : (n : ℝ) ≤ 16 * (f n : ℝ)^3 + 3 := by exact_mod_cast bound n
  have hsmall : Real.log (n : ℝ)^3 ≤ 1/(32*C^3) * n := by
    simpa only [Function.comp_apply, Real.rpow_one, Real.rpow_ofNat,
      Real.norm_of_nonneg (pow_nonneg hlog.le 3), Real.norm_of_nonneg (Nat.cast_nonneg n)] using hn
  have hscale := (mul_le_mul_of_nonneg_left hsmall (show 0 ≤ 32 * C^3 by positivity))
  field_simp [hC.ne'] at hscale
  have hcub : (C * Real.log (n : ℝ))^3 ≤ (f n : ℝ)^3 := by
    rw [mul_pow]
    nlinarith only [hscale, hb, hnR]
  apply (le_max_left c 1).trans
  apply (le_div_iff₀ hlog).2
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).1 hcub

end Erdos126

theorem Erdos126.erdos_126.disproof : ¬ (type_of% @Erdos126.erdos_126) := sorry
