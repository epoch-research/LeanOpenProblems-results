import FormalConjecturesUtil
import Submission.PairSums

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

/-- Apply the finite-set bound at a set attaining the least prime count. -/
theorem polynomial_lower {f : ℕ → ℕ} (hf : IsMaximalAddFactorsCard f) {n : ℕ} (hn : 3≤n) :
    n - 1 ≤ 25*(f n)^3 := by
  classical
  let P (m : ℕ) := ∃ A : Finset ℕ, A.card = n ∧ (EP126.pp A).primeFactors.card = m
  have hx : ∃ m, P m := ⟨_, Finset.range n,Finset.card_range _,rfl⟩
  have hm : Nat.find hx ≤ f n := (hf n).2 (fun A hA => Nat.find_min' hx (show P _ from ⟨A,hA,rfl⟩))
  obtain ⟨A,hA,he⟩ := Nat.find_spec hx
  have H := EP126.card_bound A (by omega); rw [hA,he] at H
  exact H.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm _))

/--
Let $f(n)$ be maximal such that if $A\subseteq\mathbb{N}$ has $|A| = n$ then
$\prod_{a\neq b\in A}(a + b)$ has at least $f(n)$ distinct prime factors.
Is it true that $\frac{f(n)}{\log n} \to\infty$?
-/
theorem erdos_126 : ∀ (f : ℕ → ℕ), IsMaximalAddFactorsCard f →
    Tendsto (fun n => f n / Real.log n) atTop atTop := by
  intro f hf
  apply tendsto_atTop.mpr; intro b
  let K := max 1 b
  have hK : 1 ≤ K := le_max_left ..
  have hg := (Real.tendsto_exp_div_pow_atTop 3).comp (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  filter_upwards [hg.eventually_ge_atTop (50*K^3),eventually_ge_atTop (3:ℕ)] with n hg hn
  have hn1 : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
  have hl : 0 < Real.log (n:ℕ) := Real.log_pos hn1
  change 50*K^3 ≤ Real.exp (Real.log (n:ℕ))/(Real.log (n:ℕ))^3 at hg
  rw [Real.exp_log (by linarith)] at hg
  have hp := (le_div_iff₀ (pow_pos hl 3)).mp hg
  have Hnat := polynomial_lower hf hn
  have hfn : 0<f n := by
    by_contra! h
    have : f n=0 := by omega
    simp [this] at Hnat; omega
  have H : (n:ℝ) ≤ 50*(f n:ℝ)^3 := by
    exact_mod_cast (show n ≤ 50*(f n)^3 by have : 0 < (f n)^3 := pow_pos hfn _; omega)
  apply (le_max_right 1 b).trans; apply (le_div_iff₀ hl).mpr
  apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ)≠0) (Nat.cast_nonneg (f n))
  nlinarith

end Erdos126

theorem Erdos126.erdos_126.disproof : ¬ (type_of% @Erdos126.erdos_126) := sorry
