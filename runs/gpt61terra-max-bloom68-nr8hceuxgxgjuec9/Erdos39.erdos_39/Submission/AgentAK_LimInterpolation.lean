import Submission.AgentAK_LimMain
import Submission.AgentAK_Density

/-!
# All-scale interpolation at the critical exponent

The fourth-power prime exponents make consecutive stage endpoints
asymptotically equivalent; the ceiling and cubic precision correction have
lower order.  This file turns those facts into integer endpoint bounds.
-/

open Filter MeasureTheory Asymptotics
open AgentAK

namespace AgentAKLim

theorem square_le_cube (i : ℕ) (hi : 1 ≤ i) : i^2 ≤ i^3 := by
  have hh := Nat.mul_le_mul_left (i^2) hi
  simpa [pow_succ] using hh

theorem index_le_cube (i : ℕ) (hi : 1 ≤ i) : i ≤ i^3 := by
  have hs : i ≤ i^2 := by nlinarith
  exact hs.trans (square_le_cube i hi)

theorem one_le_cube (i : ℕ) (hi : 1 ≤ i) : 1 ≤ i^3 := by
  have hp : 0 < i := by omega
  have hh : 0 < i^3 := pow_pos hp 3
  omega

/-- The next prime exponent differs from the current one by `O(i³)`. -/
theorem primeExponent_succ_le (i : ℕ) (hi : 1 ≤ i) :
    primeExponent (i+1) ≤ primeExponent i + 30*i^3 := by
  have hs := square_le_cube i hi
  have hl := index_le_cube i hi
  have ho := one_le_cube i hi
  unfold primeExponent
  nlinarith [hs,hl,ho]

theorem cube_succ_le (i : ℕ) (hi : 1 ≤ i) : (i+1)^3 ≤ 8*i^3 := by
  have hs := square_le_cube i hi
  have hl := index_le_cube i hi
  have ho := one_le_cube i hi
  nlinarith [hs,hl,ho]

theorem guard_succ_le (i : ℕ) (hi : 1 ≤ i) : 2*(i+1)+1 ≤ 5*i^3 := by
  have hl := index_le_cube i hi
  have ho := one_le_cube i hi
  omega

/-- Explicit upper estimate for the next guarded precision exponent. -/
theorem next_guarded_precision_le (i : ℕ) (hi : 1 ≤ i) :
    ((precisionExponent (i+1) + 2*(i+1) : ℕ) : ℝ) ≤
      (1+Real.sqrt 2)*(primeExponent i : ℝ) + 175*(i : ℝ)^3 := by
  have hup := precisionExponent_upper (i+1)
  have hdN := primeExponent_succ_le i hi
  have hd : (primeExponent (i+1) : ℝ) ≤ (primeExponent i : ℝ) + 30*(i : ℝ)^3 := by
    exact_mod_cast hdN
  have hgam : (0 : ℝ) ≤ 1+Real.sqrt 2 := by positivity
  have hgam3 : 1+Real.sqrt 2 ≤ (3 : ℝ) := by have h := sqrt_two_lt_two; linarith
  have hprod := mul_le_mul_of_nonneg_left hd hgam
  have hprod3 := mul_le_mul_of_nonneg_right hgam3 (show (0 : ℝ) ≤ 30*(i : ℝ)^3 by positivity)
  have hcN := cube_succ_le i hi
  have hc : ((i+1 : ℕ) : ℝ)^3 ≤ 8*(i : ℝ)^3 := by exact_mod_cast hcN
  have hgN := guard_succ_le i hi
  have hg : 2*((i : ℝ)+1)+1 ≤ 5*(i : ℝ)^3 := by exact_mod_cast hgN
  push_cast at hup hc ⊢
  nlinarith only [hup,hprod,hprod3,hc,hg]

/-- Every rational exponent strictly below `1/(1+sqrt 2)` satisfies the
integer endpoint inequality from some stage onward. -/
theorem lim_endpoint_eventually (p q : ℕ)
    (hgap : (p : ℝ)*(1+Real.sqrt 2) < (q : ℝ)) :
    ∀ᶠ i : ℕ in atTop,
      2^q * (limCutoff (i+1))^p ≤ (limPopulation i)^q := by
  let δ : ℝ := (q : ℝ) - (p : ℝ)*(1+Real.sqrt 2)
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  let M : ℕ := m+1
  let K : ℕ := 175*p + 2*q + 1
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by dsimp [M]; omega)
  have hm' : (1 : ℝ)/(M : ℝ) < δ := by simpa [M] using hm
  have hδM : 1 < δ*(M : ℝ) := (div_lt_iff₀ hMpos).mp hm'
  have hKnon : (0 : ℝ) ≤ K := by positivity
  apply eventually_atTop.mpr
  refine ⟨max (M*K) 1, ?_⟩
  intro i hi
  have hi1 : 1 ≤ i := (le_max_right _ _).trans hi
  have hI : M*K ≤ i := (le_max_left _ _).trans hi
  have hIR : (M : ℝ)*(K : ℝ) ≤ i := by exact_mod_cast hI
  have hδi : (K : ℝ) ≤ δ*(i : ℝ) := by
    calc
      _ = 1*(K : ℝ) := by ring
      _ ≤ (δ*(M : ℝ))*(K : ℝ) := mul_le_mul_of_nonneg_right hδM.le hKnon
      _ = δ*((M : ℝ)*(K : ℝ)) := by ring
      _ ≤ δ*(i : ℝ) := mul_le_mul_of_nonneg_left hIR hδ.le
  have hi3non : (0 : ℝ) ≤ (i : ℝ)^3 := by positivity
  have hδi3 := mul_le_mul_of_nonneg_right hδi hi3non
  have hδpow : (0 : ℝ) ≤ δ*(i : ℝ)^4 := by positivity
  have hKR : (K : ℝ) = 175*(p : ℝ) + 2*(q : ℝ) + 1 := by simp [K]
  have hpay : (175*(p : ℝ)+2*(q : ℝ))*(i : ℝ)^3 ≤ δ*(primeExponent i : ℝ) := by
    rw [hKR] at hδi3
    have hAI : (primeExponent i : ℝ) = 2*(i : ℝ)^4 := by simp [primeExponent]
    rw [hAI]
    nlinarith only [hδi3, hδpow, hi3non]
  have hsqN := square_le_cube i hi1
  have honeN := one_le_cube i hi1
  have hsq : (i : ℝ)^2 ≤ (i : ℝ)^3 := by exact_mod_cast hsqN
  have hone : (1 : ℝ) ≤ (i : ℝ)^3 := by exact_mod_cast honeN
  have hqnon : (0 : ℝ) ≤ q := by positivity
  have hsqmul := mul_le_mul_of_nonneg_left hsq hqnon
  have honemul := mul_le_mul_of_nonneg_left hone hqnon
  have hqpoly : (q : ℝ)*(i : ℝ)^2 + q ≤ 2*(q : ℝ)*(i : ℝ)^3 := by
    nlinarith only [hsqmul, honemul]
  have hcoarse := next_guarded_precision_le i hi1
  have hcoarsemul := mul_le_mul_of_nonneg_left hcoarse (show (0 : ℝ) ≤ p by positivity)
  have hreal : ((q+p*(precisionExponent (i+1)+2*(i+1)) + q*i^2 : ℕ) : ℝ) ≤
      ((q*primeExponent i : ℕ) : ℝ) := by
    push_cast at hcoarsemul ⊢
    dsimp [δ] at hpay
    nlinarith only [hpay,hqpoly,hcoarsemul]
  have hnat : q+p*(precisionExponent (i+1)+2*(i+1)) + q*i^2 ≤
      q*primeExponent i := by exact_mod_cast hreal
  have hpop := square_le_primeExponent i hi1
  have hsub : primeExponent i-i^2+i^2 = primeExponent i := Nat.sub_add_cancel hpop
  have hnat' : q+(precisionExponent (i+1)+2*(i+1))*p + i^2*q ≤
      primeExponent i*q := by simpa only [Nat.mul_comm] using hnat
  have hrewrite : (primeExponent i-i^2)*q+i^2*q = primeExponent i*q := by
    rw [← Nat.add_mul, hsub]
  have hexp : q+(precisionExponent (i+1)+2*(i+1))*p ≤
      (primeExponent i-i^2)*q := by omega
  rw [limPopulation_eq_pow]
  unfold limCutoff
  rw [← pow_mul, ← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right (by norm_num) hexp

#print axioms square_le_cube
#print axioms primeExponent_succ_le
#print axioms cube_succ_le
#print axioms next_guarded_precision_le
#print axioms lim_endpoint_eventually

end AgentAKLim
