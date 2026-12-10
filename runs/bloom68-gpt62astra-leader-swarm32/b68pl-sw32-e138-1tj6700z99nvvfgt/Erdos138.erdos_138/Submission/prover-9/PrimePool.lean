import FormalConjecturesUtil

/-! # A polynomial-size pool of polynomially bounded primes with rare divisors -/
namespace Erdos138.PrimePool
open Finset
private lemma prime_count_cube {x : ℕ} (hx : 100 ≤ x) :
    2*x+1 ≤ Nat.primeCounting (x^3) := by
  have hxr : (100:ℝ) ≤ x := by exact_mod_cast hx
  have h0 : (0:ℝ) < x := by linarith
  have h1 : (1:ℝ) < (x:ℝ)^3 := by nlinarith [sq_nonneg (x:ℝ),sq_nonneg ((x:ℝ)-2), mul_nonneg (sq_nonneg ((x:ℝ)-2)) h0.le]
  have hlog := Chebyshev.pi_ge (x^3)
  push_cast at hlog
  have hb := (div_le_iff₀ (Real.log_pos h1)).mp hlog
  have hl2 : (1:ℝ)/2 ≤ Real.log 2 := by
    have ha := Real.log_le_sub_one_of_pos (x:=(2:ℝ)⁻¹) (by norm_num)
    rw [Real.log_inv] at ha
    norm_num at ha ⊢
    linarith
  have hlogx := Real.log_le_sub_one_of_pos h0
  have hlogx' := Real.log_le_sub_one_of_pos (x:= (x:ℝ)+1) (by linarith)
  have h3 : Real.log ((x:ℝ)^3+1) ≤ 3 * x := by
    have hc : (x:ℝ)^3+1 ≤ ((x:ℝ)+1)^3 := by nlinarith [sq_nonneg (x:ℝ)]
    calc Real.log ((x:ℝ)^3+1) ≤ Real.log (((x:ℝ)+1)^3) := Real.log_le_log (by positivity) hc
         _ ≤ _ := by rw [Real.log_pow]; norm_num at *; linarith
  have hbound : (2*(x:ℝ)+1)*Real.log ((x:ℝ)^3) ≤ (x:ℝ)^3*Real.log 2 - Real.log ((x:ℝ)^3+1) := by
    have h4 : Real.log ((x:ℝ)^3) ≤ 3*x := by rw [Real.log_pow]; norm_num; linarith
    have ha := mul_le_mul_of_nonneg_right hl2 (by positivity : 0 ≤ (x:ℝ)^3)
    have hv := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 2*(x:ℝ)+1 by positivity)
    nlinarith [mul_nonneg (show 0≤(x:ℝ)-100 by linarith) (sq_nonneg (x:ℝ)), mul_nonneg h0.le (show 0≤(x:ℝ)-100 by linarith)]
  have final := le_of_mul_le_mul_right (hbound.trans hb) (Real.log_pos h1)
  exact_mod_cast final
def pool (D k : ℕ) : Finset ℕ := Nat.primesLE ((k^(D+1))^3) \ range (k+1)
lemma mem_pool {p D k : ℕ} : p ∈ pool D k ↔ p.Prime ∧ k < p ∧ p ≤ k^(3*(D+1)) := by
  rw [pool]; simp only [mem_sdiff, Nat.mem_primesLE, mem_range, not_lt]; rw [Nat.mul_comm 3, pow_mul]; grind
lemma card_pool (D k : ℕ) (hk : 100 ≤ k) : k^(D+1) ≤ (pool D k).card := by
  have hkp : 1 ≤ k^D := Nat.one_le_pow _ _ (by omega)
  have hkl : k ≤ k^(D+1) := by rw [pow_succ]; nlinarith
  have hcc := prime_count_cube (hx:=le_trans hk hkl)
  rw [← Nat.primesLE_card_eq_primeCounting] at hcc
  have := Finset.card_le_card_sdiff_add_card (s:=Nat.primesLE ((k^(D+1))^3)) (t:=range (k+1))
  rw [card_range] at this
  unfold pool; omega
lemma card_bad_le_log2 (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) (z : ℕ) (hz : z ≠ 0) :
    (Q.filter (· ∣ z)).card ≤ z.log2 := by
  have hsub : Q.filter (· ∣ z) ⊆ z.primeFactors := by
    intro p hp
    obtain ⟨hp,hd⟩ := mem_filter.mp hp
    exact (Nat.mem_primeFactors_of_ne_zero hz).mpr ⟨hQ p hp, hd⟩
  apply (Finset.card_le_card hsub).trans
  apply (Nat.le_log2 hz).2
  calc 2^z.primeFactors.card = ∏ _ ∈ z.primeFactors, (2:ℕ) := by simp
       _ ≤ ∏ p ∈ z.primeFactors, p := Finset.prod_le_prod' fun p hp => (Nat.mem_primeFactors.mp hp).1.two_le
       _ ≤ z := Nat.le_of_dvd (Nat.pos_of_ne_zero hz) (Nat.prod_primeFactors_dvd _)
lemma pool_bad_le_log2 (D k z : ℕ) (hz : z ≠ 0) : ((pool D k).filter (· ∣ z)).card ≤ z.log2 :=
  card_bad_le_log2 _ (fun _ h => (mem_pool.mp h).1) _ hz
end Erdos138.PrimePool
