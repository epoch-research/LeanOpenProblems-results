import Submission.Height

/-!
# From a far-neighbor bound to a lower bound for the number of primes

This includes the reductions to positive entries, the maximality condition,
and the passage from a polynomial bound to the limit in the conjecture.
-/

namespace Erdos126
open Filter

def pairProduct (A : Finset ℕ) : ℕ := ∏ z ∈ A.offDiag, (z.1 + z.2)

theorem pairProduct_pos (A : Finset ℕ) : 0 < pairProduct A := by
  apply Finset.prod_pos
  intro ⟨a,b⟩ hab
  have hn : a ≠ b := (Finset.mem_offDiag.mp hab).2.2
  dsimp
  omega

theorem smooth_of_mem {A : Finset ℕ} {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hne : a ≠ b) :
    (a+b).primeFactors ⊆ (pairProduct A).primeFactors := by
  apply Nat.primeFactors_mono _ (pairProduct_pos A).ne'
  exact Finset.dvd_prod_of_mem (a := (a,b)) (fun z : ℕ × ℕ => z.1+z.2) (Finset.mem_offDiag.mpr ⟨ha,hb,hne⟩)

/-- Only the positive part of `A` is needed for the diameter bound. -/
theorem polynomial_of_positive_card
    (hpositive : ∀ A S : Finset ℕ, (∀ a∈A, 0<a) → (∀ p∈S, Nat.Prime p) →
      (∀ a∈A, ∀ b∈A, a≠b → (a+b).primeFactors ⊆ S) →
      A.card ≤ 2*(S.card*(1 + 6*S.card^2)) + 2) (A : Finset ℕ) :
    A.card ≤ 20 * ((pairProduct A).primeFactors.card + 1)^3 := by
  let S := (pairProduct A).primeFactors
  have hB := hpositive (A.erase 0) S (fun _ h => Nat.pos_of_ne_zero (Finset.ne_of_mem_erase h))
    (fun p hp => (Nat.mem_primeFactors.mp hp).1)
    (fun _ h _ h' hne => smooth_of_mem (Finset.mem_of_mem_erase h) (Finset.mem_of_mem_erase h') hne)
  have h := Finset.pred_card_le_card_erase (s:=A) (a:=0)
  change _ ≤ 20 * (S.card + 1)^3
  have h' : A.card ≤ 2*(S.card*(1+6*S.card^2)) + 3 := by omega
  exact h'.trans (by nlinarith only [Nat.zero_le (S.card^3), Nat.zero_le (S.card^2), Nat.zero_le S.card])

/-- A polynomial relation between `n` and `f n` forces superlogarithmic growth. -/
theorem tendsto_div_log_of_cube (C : ℕ) (f : ℕ → ℕ) (hf : ∀ n, n ≤ C * (f n + 1)^3) :
    Tendsto (fun n => f n / Real.log n) atTop atTop := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ => Real.log (n:ℝ)^3 / n) atTop (nhds 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 3 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  apply tendsto_atTop.2
  intro b
  let k := max b 1 + 1
  have hk : 0 < k := by dsimp [k]; positivity
  have hlim' := (tendsto_const_nhds (x := (C:ℝ)*k^3)).mul hlim
  have hsmall := hlim'.eventually_lt_const (show (C:ℝ)*k^3*0 < 1 by simp)
  filter_upwards [hsmall, hlog.eventually_ge_atTop 1, eventually_gt_atTop (0:ℕ)] with n hs hL hn
  change (C:ℝ)*k^3*(Real.log (n:ℝ)^3/n) < 1 at hs
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  rw [← mul_div_assoc, div_lt_iff₀ hn', one_mul] at hs
  have hL' : 0 < Real.log (n:ℝ) := lt_of_lt_of_le zero_lt_one hL
  by_contra! hcontr
  have hprod := (div_lt_iff₀ hL').mp hcontr
  have hsum : (f n : ℝ)+1 ≤ k * Real.log (n:ℝ) := by
    dsimp [k]; rw [add_mul, one_mul]
    exact add_le_add (hprod.le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hL'.le)) hL
  have hpow := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ (f n:ℝ)+1) hsum 3
  have hfn : (n:ℝ) ≤ (C:ℝ) * ((f n:ℝ)+1)^3 := by exact_mod_cast hf n
  rw [mul_pow] at hpow
  linarith only [hs,hfn,mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg C)]

/-- Use maximality of the uniform lower bound, without choosing a minimizing set. -/
theorem limit_of_uniform_card (C : ℕ)
    (hcard : ∀ A : Finset ℕ, A.card ≤ C * ((pairProduct A).primeFactors.card + 1)^3)
    (f : ℕ → ℕ) (hf : ∀ n, IsGreatest
      {m | ∀ A : Finset ℕ, A.card = n → m ≤ (pairProduct A).primeFactors.card} (f n)) :
    Tendsto (fun n => f n / Real.log n) atTop atTop := by
  apply tendsto_div_log_of_cube C
  intro n
  by_contra! hsmall
  have hmax : f n + 1 ≤ f n := (hf n).2 (by
    intro A hA
    by_contra! h
    have hle : (pairProduct A).primeFactors.card + 1 ≤ f n + 1 := by omega
    have hle' := Nat.mul_le_mul_left C (Nat.pow_le_pow_left hle 3)
    have hbad := hcard A
    omega)
  omega

end Erdos126
