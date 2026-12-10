import Submission.R970.FundamentalBags10

/-! # Absolute Euler margins for the physical cube-annulus sieve

The bounded-error first Mertens estimate for `Λ/n` suffices. Nonprime powers
in the fixed mark interval cost `O(sqrt(upper)/lower)=O(1)`, by Chebyshev.
No prime asymptotic on a small cell and no identification of Euler's constant
enters this step. -/
namespace Erdos970.Annulus
open Fundamental Finset Filter Real Topology
open scoped ArithmeticFunction
noncomputable section

def primes (x : ℝ) : Finset ℕ := ⌊x⌋₊.primesLE

def inner (Q : ℝ) := primes ((2*Q)^(1/3:ℝ))
def marks (Q : ℝ) := primes (Q^(2/5:ℝ)) \ primes (Q^(3/8:ℝ))

theorem mem_primes {x : ℝ} (hx : 0 ≤ x) {p : ℕ} : p ∈ primes x ↔ (p:ℝ) ≤ x ∧ p.Prime := by
  simp [primes, Nat.mem_primesLE, Nat.le_floor_iff hx]

theorem primes_mono : Monotone primes := fun _ _ h => Nat.primesLE_mono (Nat.floor_mono h)

private def extra (n : ℕ) : ℝ := Λ n - if n.Prime then log n else 0

private lemma extra_nn (n : ℕ) : 0 ≤ extra n := by
  simp only [extra]; split_ifs with hn
  · rw [ArithmeticFunction.vonMangoldt_apply_prime hn]; simp
  · simp

private lemma sum_extra (N : ℕ) : ∑ d ∈ Ioc 0 N, extra d = Chebyshev.psi N - Chebyshev.theta N := by
  rw [Chebyshev.psi,Nat.floor_natCast,Chebyshev.theta_eq_sum_primesLE_log,
    Nat.primesLE_eq_filter_Ioc_zero, Finset.sum_filter, ← Finset.sum_sub_distrib]
  rfl

private theorem band_mass {lo hi : ℝ} (hl : 2 ≤ lo) (hh : lo ≤ hi) (hsq : hi ≤ lo^2)
    {C C' : ℝ} (hC : ∀ {N : ℕ}, 2 ≤ N → |Mertens.mertensPartialSum N - log N| ≤ C)
    (hC' : 0 ≤ C') (hpw : ∀ x : ℝ, Chebyshev.psi x - Chebyshev.theta x ≤ C' * sqrt x) :
    log hi - log lo - (log 2 + 2*C + C') ≤
    ∑ p ∈ primes hi \ primes lo, log p / p := by
  let u := ⌊lo⌋₊
  let v := ⌊hi⌋₊
  have hu : 2 ≤ u := Nat.le_floor hl
  have hv : 2 ≤ v := Nat.le_floor (hl.trans hh)
  have huv : u ≤ v := Nat.floor_mono hh
  have hul : (u:ℝ) ≤ lo := Nat.floor_le (by linarith)
  have hvh : (v:ℝ) ≤ hi := Nat.floor_le (by linarith)
  have hv' : (2:ℝ) ≤ v := by exact_mod_cast hv
  have hvl : hi ≤ 2 * v := by linarith [Nat.lt_floor_add_one hi]
  have hlogv := log_le_log (by linarith : 0 < hi) hvl
  rw [log_mul (by norm_num) (by linarith)] at hlogv
  have hlogu := log_le_log (by exact_mod_cast (by omega : 0<u)) hul
  have hM : ∑ n ∈ Ioc u v, Λ n / n = Mertens.mertensPartialSum v - Mertens.mertensPartialSum u := by
    rw [Mertens.mertensPartialSum,Mertens.mertensPartialSum, ← Icc_add_one_left_eq_Ioc]
    have h := Finset.sum_Ico_consecutive (f:=fun n : ℕ => Λ n / (n:ℝ))
      (show 1≤u+1 by omega) (show u+1≤v+1 by omega)
    simpa only [← Finset.Ico_add_one_right_eq_Icc] using (eq_sub_of_add_eq' h)
  have hpr : ∑ n ∈ Ioc u v, (if n.Prime then log n else 0) / n =
      ∑ p ∈ primes hi \ primes lo, log p / p := by
    have hset : primes hi \ primes lo = (Ioc u v).filter Nat.Prime := by
      ext n; simp [primes, Nat.mem_primesLE, u, v]; by_cases hn : n.Prime <;> simp [hn]; omega
    rw [hset, Finset.sum_filter]; apply sum_congr rfl
    intro n _; by_cases h : n.Prime <;> simp [h]
  have hs : ∑ n ∈ Ioc u v, extra n / n ≤ C' := by
    have hl' : 0 < lo := by linarith
    calc
      _ ≤ ∑ n ∈ Ioc u v, extra n / lo := sum_le_sum (fun n hn => div_le_div_of_nonneg_left
        (extra_nn n) hl' (Nat.lt_of_floor_lt (mem_Ioc.mp hn).1).le)
      _ ≤ ∑ n ∈ Ioc 0 v, extra n / lo := sum_le_sum_of_subset_of_nonneg
        (Finset.Ioc_subset_Ioc_left (Nat.zero_le _)) (fun n _ _ => div_nonneg (extra_nn n) hl'.le)
      _ = (Chebyshev.psi v - Chebyshev.theta v)/lo := by rw [← Finset.sum_div, sum_extra]
      _ ≤ C' * sqrt v / lo := div_le_div_of_nonneg_right (hpw v) hl'.le
      _ ≤ C' := by
        rw [div_le_iff₀ hl']; gcongr
        nlinarith [Real.sq_sqrt (Nat.cast_nonneg v), Real.sqrt_nonneg (v:ℝ), hvh.trans hsq]
  have hsplit : (∑ n ∈ Ioc u v, extra n / n) + (∑ p ∈ primes hi \ primes lo, log p / p) =
      ∑ n ∈ Ioc u v, Λ n / n := by
    rw [← hpr, ← sum_add_distrib]; apply sum_congr rfl; intro n _; unfold extra; ring
  linarith only [hlogv,hlogu,(abs_le.mp (hC hu)).2,(abs_le.mp (hC hv)).1,hM,hs,hsplit]

theorem eventually_mark_recip : ∀ᶠ Q : ℝ in atTop, 1/32 ≤ ∑ p ∈ marks Q, (1:ℝ)/p := by
  obtain ⟨C,hC,hM⟩ := Mertens.mertensEstimate
  obtain ⟨c,hc⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let c' := max 0 c
  have hc' : 0 ≤ c' := le_max_left ..
  have hpow : ∀ x : ℝ, Chebyshev.psi x - Chebyshev.theta x ≤ c' * sqrt x :=
    fun x => (hc x).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (sqrt_nonneg _))
  filter_upwards [eventually_ge_atTop (2:ℝ),
    tendsto_log_atTop.eventually_ge_atTop (80*(log 2 + 2*C + c') + 8*log 2)] with Q hQ hlog
  have hQ0 : 0 < Q := by linarith
  have hlog2 : 0 ≤ log (2:ℝ) := log_nonneg (by norm_num)
  let lo := Q^(3/8:ℝ)
  let hi := Q^(2/5:ℝ)
  have hlo : 2 ≤ lo := by
    rw [← log_le_log_iff (by norm_num) (rpow_pos_of_pos hQ0 _),log_rpow hQ0]; linarith
  have hhi : lo ≤ hi := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hsq : hi ≤ lo^2 := by
    rw [show lo^2 = Q^((3/8:ℝ)*(2:ℕ)) by rw [Real.rpow_mul hQ0.le,Real.rpow_natCast]]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hm := band_mass hlo hhi hsq (fun {N} hN => hM hN) hc' hpow
  have hup : ∑ p ∈ marks Q, log p/p ≤ log hi * ∑ p ∈ marks Q, (1:ℝ)/p := by
    rw [mul_sum]; apply sum_le_sum; intro p hp
    have hp' := (mem_primes (rpow_pos_of_pos hQ0 _).le).mp (mem_sdiff.mp hp).1
    simpa only [hi,div_eq_mul_inv,one_mul] using mul_le_mul_of_nonneg_right
      (log_le_log (Nat.cast_pos.mpr hp'.2.pos) hp'.1) (inv_nonneg.mpr (Nat.cast_nonneg p))
  change log hi - log lo - _ ≤ ∑ p ∈ marks Q, log p/p at hm
  dsimp only [hi,lo] at hm hup
  rw [log_rpow hQ0,log_rpow hQ0] at hm
  rw [log_rpow hQ0] at hup
  have hlogQ := log_pos (by linarith : 1 < Q)
  apply (mul_le_mul_iff_right₀ hlogQ).mp
  linarith only [hm,hup,hlog,hlog2]

theorem euler_pos {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime) : 0 < euler P :=
  prod_pos (fun p h => EulerBridge.one_sub_recip_pos p (hp p h))

theorem euler_le_exp (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) :
    euler P ≤ exp (-(∑ p ∈ P, (1:ℝ)/p)) := by
  rw [← sum_neg_distrib, Real.exp_sum]
  apply prod_le_prod (fun p h => (EulerBridge.one_sub_recip_pos p (hp p h)).le)
  intro p _; linarith only [Real.add_one_le_exp (-(1/(p:ℝ)))]

theorem eventually_inner_le_marksLo : ∀ᶠ Q : ℝ in atTop, (2*Q)^(1/3:ℝ) ≤ Q^(3/8:ℝ) := by
  filter_upwards [eventually_ge_atTop (2:ℝ),tendsto_log_atTop.eventually_ge_atTop (8*log 2)] with Q hQ hl
  rw [← log_le_log_iff (rpow_pos_of_pos (by linarith) _) (rpow_pos_of_pos (by linarith) _),
    log_rpow (by linarith),log_mul (by norm_num) (by linarith),log_rpow (by linarith)]
  linarith

theorem eventually_euler_drop : ∀ᶠ Q : ℝ in atTop, euler (inner Q ∪ marks Q) ≤ (32/33) * euler (inner Q) := by
  filter_upwards [eventually_mark_recip, eventually_inner_le_marksLo] with Q hr hsep
  have hd : Disjoint (inner Q) (marks Q) := disjoint_left.mpr (fun _ hi hm =>
    (mem_sdiff.mp hm).2 (primes_mono hsep hi))
  have hmul : euler (inner Q ∪ marks Q) = euler (inner Q)*euler (marks Q) := prod_union hd
  have hpos := euler_pos (P:=inner Q) (fun p hp => Nat.prime_of_mem_primesLE hp)
  have he := euler_le_exp (marks Q) (fun p hp => Nat.prime_of_mem_primesLE (mem_sdiff.mp hp).1)
  have hexp : exp (-(1/32 : ℝ)) ≤ 32/33 := by
    rw [exp_neg,inv_eq_one_div,div_le_iff₀ (exp_pos _)]; linarith only [Real.add_one_le_exp (1/32:ℝ)]
  rw [hmul, mul_comm (32/33)]
  exact mul_le_mul_of_nonneg_left (he.trans ((exp_le_exp.mpr (neg_le_neg hr)).trans hexp)) hpos.le

end
end Erdos970.Annulus
