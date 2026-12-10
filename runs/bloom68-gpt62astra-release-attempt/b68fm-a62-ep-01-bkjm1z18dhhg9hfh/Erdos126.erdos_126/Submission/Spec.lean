import FormalConjecturesUtil
import Submission.PairSumBound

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
  have attained (n : ℕ) :
      ∃ A : Finset ℕ, A.card = n ∧ (PairSum.prodSum A).primeFactors.card = f n := by
    classical
    let Q := fun m : ℕ => ∃ A : Finset ℕ, A.card = n ∧ m = (PairSum.prodSum A).primeFactors.card
    have h : ∃ m, Q m := ⟨_, Finset.range n, Finset.card_range n, rfl⟩
    obtain ⟨A,hA,heq⟩ := Nat.find_spec h
    refine ⟨A,hA,le_antisymm ?_ ?_⟩
    · rw [← heq]; apply (hf n).2; intro B hB
      exact Nat.find_min' h ⟨B,hB,rfl⟩
    · exact (hf n).1 A hA
  have H (n : ℕ) : n ≤ 3 + 2*f n*(8*(f n)^2+1) := by
    obtain ⟨A,hA,hs⟩ := attained n
    simpa only [hA,hs] using PairSum.polynomial_bound A
  have ht : Tendsto f atTop atTop := by
    apply tendsto_atTop.2; intro k
    filter_upwards [eventually_ge_atTop (4 + 2*k*(8*k^2+1))] with n hn
    by_contra! h
    have H' : 3 + 2*f n*(8*(f n)^2+1) ≤ 3 + 2*k*(8*k^2+1) := by gcongr
    have := H n; omega
  have hreal : Tendsto (fun n => (f n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp ht
  apply tendsto_atTop.2; intro b
  let k := max (1 : ℝ) b
  have hk : 0 < k := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  have hsmall := hreal.eventually (Real.isLittleO_log_id_atTop.bound (c := 1/(6*k)) (by positivity))
  filter_upwards [hsmall,hreal.eventually (eventually_ge_atTop (2*k*Real.log 21)),
    ht.eventually (eventually_ge_atTop 1), eventually_ge_atTop 2] with n hlog hbig h1 hn
  have hn' : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
  have hs' : (1:ℝ)≤f n := by exact_mod_cast h1
  have hpos : (0:ℝ)<f n := lt_of_lt_of_le zero_lt_one hs'
  have h3 : n ≤ 21*(f n)^3 := by
    have h2 : 1 ≤ (f n)^2 := Nat.one_le_pow 2 (f n) h1
    have hpow : f n ≤ (f n)^3 := by nlinarith [Nat.mul_le_mul_left (f n) h2]
    nlinarith [H n]
  have hl := Real.log_le_log (by positivity : (0:ℝ)<n) (by exact_mod_cast h3 : (n:ℝ) ≤ 21*(f n:ℝ)^3)
  rw [Real.log_mul (by norm_num) (pow_ne_zero _ hpos.ne'), Real.log_pow] at hl
  norm_num1 at hl
  simp only [Real.norm_eq_abs, id_eq, abs_of_nonneg (Real.log_nonneg hs'), abs_of_nonneg hpos.le] at hlog
  have hklog : 6*k*Real.log (f n) ≤ (f n : ℝ) := by
    field_simp [hk.ne'] at hlog
    linarith
  apply (le_max_right (1:ℝ) b).trans
  apply (le_div_iff₀ (Real.log_pos hn')).2
  change k*Real.log n ≤ _
  nlinarith [mul_le_mul_of_nonneg_left hl hk.le]

end Erdos126

theorem Erdos126.erdos_126.disproof : ¬ (type_of% @Erdos126.erdos_126) := sorry
