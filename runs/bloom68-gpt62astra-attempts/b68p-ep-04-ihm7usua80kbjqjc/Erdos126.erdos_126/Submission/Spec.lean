import FormalConjecturesUtil
import Submission.Cover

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
  classical
  intro f hf
  have hbound (n : ℕ) : n ≤ 8 * (f n + 1) ^ 3 := by
    -- A value larger than the greatest universal lower bound is not universal.
    obtain ⟨A, hA, hfac⟩ : ∃ A : Finset ℕ, A.card = n ∧
        (∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)).primeFactors.card ≤ f n := by
      by_contra! h
      have : f n + 1 ≤ f n := (hf n).2 (fun A hA ↦ h A hA)
      omega
    calc
      n = A.card := hA.symm
      _ ≤ _ := (Aux.card_bound A).trans
        (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (Nat.succ_le_succ hfac) 3))
  -- Compare cubes, using `(log n)^3 = o(n)`.
  refine tendsto_atTop.mpr fun b ↦ ?_
  let B := max b 1
  have hB : 0 < B := zero_lt_one.trans_le (le_max_right _ _)
  have hden : 0 < 64 * B ^ 3 := by positivity
  have ho := (Real.isLittleO_pow_log_id_atTop (n := 3)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ho.def (inv_pos.mpr hden), eventually_ge_atTop (9 : ℕ)] with n hsmall hn
  have hpos : 1 ≤ f n := by
    by_contra! h
    have h' := hbound n
    rw [show f n = 0 by omega] at h'
    omega
  have h64 : (n : ℝ) ≤ 64 * (f n : ℝ) ^ 3 := calc
    _ ≤ 8 * ((f n : ℝ) + 1) ^ 3 := by exact_mod_cast hbound n
    _ ≤ 8 * ((f n : ℝ) + (f n : ℝ)) ^ 3 := by gcongr; exact_mod_cast hpos
    _ = _ := by ring
  have hlog := Real.log_pos (show 1 < (n : ℝ) by exact_mod_cast (by omega : 1 < n))
  have hsmall' : (Real.log n) ^ 3 ≤ (n : ℝ) / (64 * B ^ 3) := by
    simpa only [Function.comp_apply, id_eq, Real.norm_eq_abs, abs_pow, abs_of_pos hlog,
      Nat.abs_cast, div_eq_inv_mul] using hsmall
  refine (le_max_left b (1 : ℝ)).trans ((le_div_iff₀ hlog).mpr ?_)
  apply (show Odd (3 : ℕ) by decide).pow_le_pow.mp
  rw [mul_pow]
  linarith only [((le_div_iff₀ hden).mp hsmall').trans h64]

end Erdos126

theorem Erdos126.erdos_126.disproof : ¬ (type_of% @Erdos126.erdos_126) := sorry
