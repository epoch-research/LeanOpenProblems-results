import FormalConjecturesUtil
import Submission.FiniteBound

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

/-- The greatest universal lower bound is attained: otherwise its successor is
also a universal lower bound. -/
private theorem maximal_attained {f : ℕ → ℕ} (hf : IsMaximalAddFactorsCard f) (n : ℕ) :
    ∃ A : Finset ℕ, A.card = n ∧ (sumPrimes A).card = f n := by
  classical
  have hg := hf n
  change IsGreatest {m : ℕ | ∀ A : Finset ℕ, A.card = n → m ≤ (sumPrimes A).card} (f n) at hg
  by_contra! h
  have hle : f n + 1 ≤ f n := hg.2 (by
    intro A hA
    have hlo := hg.1 A hA
    have hne := h A hA
    omega)
  omega

/--
Let $f(n)$ be maximal such that if $A\subseteq\mathbb{N}$ has $|A| = n$ then
$\prod_{a\neq b\in A}(a + b)$ has at least $f(n)$ distinct prime factors.
Is it true that $\frac{f(n)}{\log n} \to\infty$?
-/
theorem erdos_126 : ∀ (f : ℕ → ℕ), IsMaximalAddFactorsCard f →
    Tendsto (fun n => f n / Real.log n) atTop atTop := by
  intro f hf
  have hcubic (n : ℕ) (hn : 257 ≤ n) : n ≤ 11 * f n ^ 3 := by
    obtain ⟨A, hA, h⟩ := maximal_attained hf n
    simpa only [hA, h] using card_le_eleven_cube A (hA ▸ hn)
  refine tendsto_atTop.mpr fun r => ?_
  obtain ⟨k, hk⟩ := exists_nat_ge r
  have hsmall := Asymptotics.isLittleO_iff_nat_mul_le.mp
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < (3 : ℝ)⁻¹)) (3*k)
  filter_upwards [hsmall.natCast_atTop, eventually_ge_atTop 257] with n hlog hn
  have hc : n ≤ (3 * f n) ^ 3 := (hcubic n hn).trans (by
    rw [mul_pow]; exact Nat.mul_le_mul_right _ (by decide))
  have hroot : (n : ℝ) ^ (3 : ℝ)⁻¹ ≤ 3 * (f n : ℝ) := by
    apply (Real.rpow_inv_le_iff_of_pos (Nat.cast_nonneg _) (by positivity)
      (by norm_num : (0 : ℝ) < 3)).mpr
    change (n : ℝ) ≤ (3 * (f n : ℝ)) ^ ((3 : ℕ) : ℝ)
    rw [Real.rpow_natCast]
    exact_mod_cast hc
  have hnlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  refine hk.trans ((le_div_iff₀ hnlog).mpr ?_)
  simp only [Nat.cast_mul, Nat.cast_ofNat, Real.norm_of_nonneg hnlog.le,
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] at hlog
  linarith

end Erdos126

theorem Erdos126.erdos_126.disproof : ¬ (type_of% @Erdos126.erdos_126) := sorry
