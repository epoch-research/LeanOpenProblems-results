import FormalConjecturesUtil
import Submission.ResidueBound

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

open Real Asymptotics

/-- If the bound were not attained, `f n + 1` would also be a uniform lower bound. -/
private lemma bound_for_function {f : ℕ → ℕ} (h : IsMaximalAddFactorsCard f) {n : ℕ} (hn : 2 < n) :
    (n:ℝ) - 1 ≤ 8 * (f n:ℝ)^2 * ((f n:ℝ)+1) * (1 + log n) := by
  have hex : ∃ A : Finset ℕ, A.card = n ∧ (ResidueBound.support A).card ≤ f n := by
    by_contra! hnot
    have hsucc : f n + 1 ∈ {m | ∀ A : Finset ℕ, A.card = n → m ≤ (ResidueBound.support A).card} :=
      fun A hA => hnot A hA
    exact Nat.not_succ_le_self _ ((h n).2 hsucc)
  obtain ⟨A,hA,hf⟩ := hex
  have hset := ResidueBound.bound_for_set (A := A) (by omega)
  rw [hA] at hset
  have hlog : 0 ≤ 1 + log n := by linarith [log_natCast_nonneg n]
  apply hset.trans; gcongr

/--
Let $f(n)$ be maximal such that if $A\subseteq\mathbb{N}$ has $|A| = n$ then
$\prod_{a\neq b\in A}(a + b)$ has at least $f(n)$ distinct prime factors.
Is it true that $\frac{f(n)}{\log n} \to\infty$?
-/
theorem erdos_126 : ∀ (f : ℕ → ℕ), IsMaximalAddFactorsCard f →
    Tendsto (fun n => f n / Real.log n) atTop atTop := by
  intro f h
  have hlittle : (fun n : ℕ => log n ^ (4:ℕ)) =o[atTop] fun n : ℕ => (n:ℝ) := by
    simpa only [Function.comp_def, rpow_ofNat, rpow_one] using
      ((isLittleO_log_rpow_rpow_atTop (4:ℝ) (by norm_num : (0:ℝ) < 1)).comp_tendsto tendsto_natCast_atTop_atTop)
  rw [tendsto_atTop]
  intro K
  let B := |K|+1
  have hB : 0 < B := by dsimp [B]; positivity
  have hK : K ≤ B := by dsimp [B]; linarith [le_abs_self K]
  have h64 : 0 < 64 * B^3 := by positivity
  have he := hlittle.bound (c := (64 * B^3)⁻¹) (inv_pos.mpr h64)
  have hl := (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1
  filter_upwards [eventually_ge_atTop 3, he, hl] with n hn he hl
  change 1 ≤ log n at hl
  change ‖log n ^ (4:ℕ)‖ ≤ _*‖(n:ℝ)‖ at he
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)] at he
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hf := bound_for_function h (n := n) (by omega)
  have hf0 : f n ≠ 0 := by intro hx; simp [hx] at hf; linarith
  have hf1 : (1:ℝ) ≤ f n := by exact_mod_cast (by omega : 1 ≤ f n)
  apply (le_div_iff₀ (by linarith : 0 < log n)).mpr
  by_contra! hx
  have hfb : (f n:ℝ) ≤ B * log n := hx.le.trans (mul_le_mul_of_nonneg_right hK (by linarith))
  have hb : (n:ℝ) - 1 ≤ 32 * B^3 * log n ^ (4:ℕ) := by
    calc _ ≤ _ := hf
         _ ≤ 8 * (f n:ℝ)^2 * (2*(f n:ℝ)) * (2 * log n) := by gcongr <;> linarith
         _ = 32 * (f n:ℝ)^3 * log n := by ring
         _ ≤ 32 * (B * log n)^3 * log n := by gcongr
         _ = _ := by ring
  have he' := mul_le_mul_of_nonneg_left he h64.le
  rw [←mul_assoc,mul_inv_cancel₀ h64.ne',one_mul] at he'
  linarith

end Erdos126

theorem Erdos126.erdos_126.disproof : ¬ (type_of% @Erdos126.erdos_126) := sorry
