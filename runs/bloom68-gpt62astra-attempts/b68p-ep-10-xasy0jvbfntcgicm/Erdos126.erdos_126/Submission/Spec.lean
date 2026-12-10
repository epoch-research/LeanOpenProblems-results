import FormalConjecturesUtil
import Submission.GlobalBound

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
  have hcubic (n : ℕ) : n ≤ 257 + 18 * (f n)^3 := by
    by_contra! h
    -- Otherwise `f n + 1` would still be a universal lower bound.
    have hsucc : ∀ A : Finset ℕ, A.card = n → f n + 1 ≤ supportSize A := by
      intro A hA
      by_contra! hsmall
      have hpow := Nat.pow_le_pow_left (show supportSize A ≤ f n by omega) 3
      have := card_le_cubic A
      omega
    have : f n + 1 ≤ f n := (hf n).2 hsucc
    omega
  apply tendsto_atTop.mpr
  intro b
  rcases le_or_gt b 0 with hb | hb
  · exact Eventually.of_forall fun n ↦ hb.trans (div_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg n))
  have hevent : ∀ᶠ x : ℝ in atTop, ‖Real.log x ^ 3‖ ≤ 1 / (36 * b^3) * ‖x‖ :=
    Real.isLittleO_pow_log_id_atTop.def (by positivity)
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually hevent,
    eventually_ge_atTop (514 : ℕ)] with n hlog hlarge
  have hpos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  simp only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hpos.le 3),
    abs_of_nonneg (show 0 ≤ (n : ℝ) from Nat.cast_nonneg n), div_mul_eq_mul_div, one_mul] at hlog
  rw [le_div_iff₀ (by positivity)] at hlog
  have hn : (n : ℝ) ≤ 36 * (f n : ℝ)^3 := by
    have := hcubic n
    exact_mod_cast (show n ≤ 36 * (f n)^3 by omega)
  apply (le_div_iff₀ hpos).mpr
  apply (pow_le_pow_iff_left₀ (mul_nonneg hb.le hpos.le) (Nat.cast_nonneg _) (by decide : 3 ≠ 0)).mp
  rw [mul_pow]
  linarith only [hlog, hn]

end Erdos126

theorem Erdos126.erdos_126.disproof : ¬ (type_of% @Erdos126.erdos_126) := sorry
