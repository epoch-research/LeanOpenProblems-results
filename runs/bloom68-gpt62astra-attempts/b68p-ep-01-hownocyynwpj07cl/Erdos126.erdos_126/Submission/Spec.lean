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
  -- A greatest uniform lower bound in ℕ is the value for some extremal set.
  have hattain (n : ℕ) : ∃ A : Finset ℕ, A.card = n ∧ (pairPrimes A).card = f n := by
    by_contra! h
    have hlow : ∀ A : Finset ℕ, A.card = n → f n ≤ (pairPrimes A).card := (hf n).1
    have hcontra : f n + 1 ≤ f n := (hf n).2 (by
      intro A hA
      change f n + 1 ≤ (pairPrimes A).card
      have := hlow A hA
      have := h A hA
      omega)
    omega
  have hpoly (n : ℕ) (hn : 3 ≤ n) : (n : ℝ) ≤ 35 * (f n : ℝ) ^ 4 := by
    obtain ⟨A, hA, he⟩ := hattain n
    have hb := card_le_pairPrimes_pow A (hA ▸ hn)
    rw [hA, he] at hb
    exact_mod_cast hb
  -- For each fixed R, eventually 35 (R log n)^4 ≤ n ≤ 35 f(n)^4.
  apply tendsto_atTop.mpr
  intro M
  let R := max M 1
  have hR : 0 < R := zero_lt_one.trans_le (le_max_right M 1)
  have hC : 0 < 35 * R ^ 4 := by positivity
  have hsmall := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    ((isLittleO_log_rpow_rpow_atTop 4 (s := 1) zero_lt_one).def (inv_pos.mpr hC))
  filter_upwards [hsmall, eventually_ge_atTop (3 : ℕ)] with n hs hn
  have hln : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hs' : (Real.log n) ^ 4 ≤ (35 * R ^ 4)⁻¹ * (n : ℝ) := by
    simpa only [Real.rpow_ofNat, Real.rpow_one, Real.norm_of_nonneg (Nat.cast_nonneg n),
      Real.norm_of_nonneg (pow_nonneg hln.le 4)] using hs
  apply (le_max_left M 1).trans
  apply (le_div_iff₀ hln).mpr
  apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by positivity)
  apply (mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 35)).mp
  calc
    35 * (R * Real.log n) ^ 4 = (35 * R ^ 4) * Real.log n ^ 4 := by ring
    _ ≤ (35 * R ^ 4) * ((35 * R ^ 4)⁻¹ * (n : ℝ)) := mul_le_mul_of_nonneg_left hs' hC.le
    _ = n := mul_inv_cancel_left₀ hC.ne' _
    _ ≤ _ := hpoly n hn

end Erdos126

theorem Erdos126.erdos_126.disproof : ¬ (type_of% @Erdos126.erdos_126) := sorry
