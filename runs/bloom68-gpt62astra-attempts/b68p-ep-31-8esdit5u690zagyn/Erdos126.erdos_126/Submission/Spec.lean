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
  -- Maximality ensures that some set realizes a support no larger than `f n`.
  have hcubic (n : ℕ) : n ≤ 257 * (f n + 1)^3 := by
    have hmin : ∃ A : Finset ℕ, A.card = n ∧ (Erdos126Aux.sumSupport A).card ≤ f n := by
      by_contra! h
      have hbad : f n + 1 ≤ f n := (hf n).2 (by
        intro A hA
        exact h A hA)
      omega
    obtain ⟨A, hA, hmin⟩ := hmin
    calc
      n = A.card := hA.symm
      _ ≤ _ := (Erdos126Aux.card_bound A).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hmin 1) 3))
  -- A fixed multiple of `log(n)^3` is eventually smaller than `n`.
  have hlim : Tendsto (fun n : ℕ => (Real.log n)^3 / (n : ℝ)) atTop (nhds 0) := by
    simpa only [Function.comp_def, one_mul, add_zero] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 3 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  rw [tendsto_atTop]
  intro M
  let B := 257 * (|M| + 1)^3
  have hB : 0 < B := by dsimp only [B]; positivity
  have hevent := hlim.eventually (gt_mem_nhds (one_div_pos.mpr hB))
  filter_upwards [hevent, (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1,
    eventually_gt_atTop (0 : ℕ)] with n hn hlog hnpos
  change 1 ≤ Real.log n at hlog
  change (Real.log n)^3 / (n : ℝ) < 1 / B at hn
  have hlt := (div_lt_div_iff₀ (Nat.cast_pos.mpr hnpos) hB).mp hn
  apply (le_div_iff₀ (by linarith only [hlog] : 0 < Real.log n)).2
  by_contra! hsmall
  have hle : (f n : ℝ) + 1 ≤ (|M| + 1) * Real.log n := by
    rw [add_mul, one_mul]
    exact add_le_add (hsmall.le.trans (mul_le_mul_of_nonneg_right (le_abs_self M)
      (Real.log_natCast_nonneg n))) hlog
  have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ (f n : ℝ) + 1) hle 3
  rw [mul_pow] at hpow
  have hpoly : (n : ℝ) ≤ 257 * ((f n : ℝ) + 1)^3 := by exact_mod_cast hcubic n
  dsimp only [B] at hlt
  linarith only [hlt, hpoly, hpow]

end Erdos126

theorem Erdos126.erdos_126.disproof : ¬ (type_of% @Erdos126.erdos_126) := sorry
