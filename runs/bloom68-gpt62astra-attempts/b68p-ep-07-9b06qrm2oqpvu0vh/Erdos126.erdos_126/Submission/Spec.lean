import FormalConjecturesUtil
import Submission.Packing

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
  let k (A : Finset ℕ) := (∏ ⟨a,b⟩ ∈ A.offDiag, (a+b)).primeFactors.card
  have hmin (n : ℕ) : ∃ A : Finset ℕ, A.card = n ∧ k A ≤ f n := by
    by_contra! h
    have hbad : f n + 1 ≤ f n := (hf n).2 (show ∀ A : Finset ℕ, A.card = n → f n + 1 ≤ k A from
      fun A ha ↦ h A ha)
    omega
  have hcube (n : ℕ) (hn : 3 ≤ n) : n ≤ (3 * f n)^3 := by
    obtain ⟨A, hA, hk⟩ := hmin n
    have hsize : n - 1 ≤ 24 * k A ^ 3 := hA ▸ card_sub_one_le_cube A (hA ▸ hn)
    have hpow := Nat.pow_le_pow_left hk 3
    rw [mul_pow]
    norm_num
    omega
  have hroot (n : ℕ) (hn : 3 ≤ n) : (n : ℝ)^((3 : ℝ)⁻¹) ≤ 3 * (f n : ℝ) := calc
    _ ≤ ((3 * (f n : ℝ))^3)^((3 : ℝ)⁻¹) := Real.rpow_le_rpow (Nat.cast_nonneg _) (by
      exact_mod_cast hcube n hn) (by norm_num)
    _ = _ := Real.pow_rpow_inv_natCast (n := 3) (by positivity) (by decide)
  -- The cube root grows faster than any fixed multiple of the logarithm.
  refine tendsto_atTop.2 fun M ↦ ?_
  let C := max M 1
  have hC : 0 < C := zero_lt_one.trans_le (le_max_right M 1)
  have hc : 0 < 3 * C := by positivity
  have hlog := (isLittleO_log_rpow_atTop (r := (3 : ℝ)⁻¹) (by norm_num)).bound (inv_pos.mpr hc)
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually hlog, eventually_ge_atTop (3 : ℕ)]
    with n hsmall hn
  have hpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  change ‖Real.log (n : ℝ)‖ ≤ (3*C)⁻¹ * ‖(n : ℝ)^((3 : ℝ)⁻¹)‖ at hsmall
  rw [Real.norm_of_nonneg hpos.le, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _),
    mul_comm, ← div_eq_mul_inv, le_div_iff₀ hc] at hsmall
  refine (le_div_iff₀ hpos).mpr ((mul_le_mul_of_nonneg_right (le_max_left M 1) hpos.le).trans ?_)
  change C * Real.log n ≤ f n
  linarith only [hsmall, hroot n hn]

end Erdos126

theorem Erdos126.erdos_126.disproof : ¬ (type_of% @Erdos126.erdos_126) := sorry
