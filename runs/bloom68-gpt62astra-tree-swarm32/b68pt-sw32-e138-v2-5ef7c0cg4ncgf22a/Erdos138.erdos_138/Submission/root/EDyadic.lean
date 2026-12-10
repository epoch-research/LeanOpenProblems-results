import Submission.ECommon

/-! # Elementary prime supply and dyadic inequalities for the layered coloring -/

namespace E138.Dyadic
open Finset Filter

/-- A crude explicit Chebyshev lower bound. -/
theorem pi_pow_four {n : ℕ} (hn : 16 ≤ n) : 2*n+1 ≤ (n^4).primeCounting := by
  have hh := Chebyshev.pi_ge (n^4)
  push_cast at hh
  have h : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : 0 < (n : ℝ) := by linarith
  have hpow : (32 : ℝ) ≤ (n : ℝ)^2 := by nlinarith [sq_nonneg ((n : ℝ)-16)]
  have hp4 : 1 < (n : ℝ)^4 := by nlinarith [sq_nonneg ((n : ℝ)^2 - 1)]
  have lp : 0 < Real.log ((n : ℝ)^4) := Real.log_pos hp4
  have l4 : Real.log ((n : ℝ)^4) ≤ 4 * (n:ℝ) := by rw [Real.log_pow]; norm_num; linarith [Real.log_le_sub_one_of_pos hnpos]
  have lplus : Real.log ((n : ℝ)^4 + 1) ≤ 1 + 4 * (n:ℝ) := calc
    _ ≤ Real.log (2 * (n : ℝ)^4) := Real.log_le_log (by positivity) (by linarith)
    _ = Real.log 2 + Real.log ((n : ℝ)^4) := Real.log_mul (by norm_num) (by positivity)
    _ ≤ _ := by linarith [Real.log_le_sub_one_of_pos (x:=2) (by norm_num)]
  have hnineq : (2*(n:ℝ)+1)* Real.log ((n:ℝ)^4) ≤ (n:ℝ)^4*Real.log 2 - Real.log ((n:ℝ)^4+1) := by
    calc
      _ ≤ (2*(n:ℝ)+1)*(4*n) := by gcongr
      _ ≤ (n:ℝ)^4 / 2 - (1+4*(n:ℝ)) := by
        nlinarith [mul_nonneg (sq_nonneg (n:ℝ)) (sub_nonneg.mpr hpow), sq_nonneg ((n:ℝ)-1)]
      _ ≤ _ := by nlinarith [mul_nonneg (show 0 ≤ (n:ℝ)^4 by positivity) (show 0 ≤ Real.log 2 - 1/2 by linarith [Real.log_two_gt_d9])]
  exact_mod_cast ((le_div_iff₀ lp).mpr hnineq).trans hh

/-- A pool of cardinal `2^(K*t)` of medium primes. -/
theorem prime_pool {K t : ℕ} (hK : 4 ≤ K) (ht : 1 ≤ t) :
    ∃ pool : Finset ℕ, pool.card = 2^(K*t) ∧
      ∀ p ∈ pool, p.Prime ∧ Odd p ∧ 4^t < p ∧ p ≤ 2^(4*K*t) := by
  set n := 2^(K*t) with he
  have hn : 16 ≤ n := by
    show 2^4 ≤ 2^(K*t)
    exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  let all := (n^4).primesLE
  have hpi : 2*n+1 ≤ all.card := by simpa [all, Nat.primesLE_card_eq_primeCounting] using pi_pow_four hn
  have hc : n ≤ (all \ range (n+1)).card := by
    have h := le_card_sdiff (range (n+1)) all
    rw [card_range] at h
    omega
  obtain ⟨pool, hpool, hsize⟩ := exists_subset_card_eq hc
  refine ⟨pool, hsize, ?_⟩
  rintro p hp
  obtain ⟨h1,h2⟩ := mem_sdiff.mp (hpool hp)
  obtain ⟨hhi,hprime⟩ := Nat.mem_primesLE.mp h1
  have hlo : n < p := by simpa using h2
  have h4 : 4^t ≤ n := by
    rw [he, show (4:ℕ)=2^2 from rfl, ← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  refine ⟨hprime, hprime.odd_of_ne_two (by omega), h4.trans_lt hlo, ?_⟩
  simpa [he, ← pow_mul, mul_comm (K*t) 4, mul_assoc] using hhi

theorem bad_prime_card {n e : ℕ} (hn : n ≠ 0) (he : n ≤ 2 ^ e) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) : (P.filter (· ∣ n)).card ≤ e := by
  have hs : P.filter (· ∣ n) ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨hmem, hdvd⟩ := Finset.mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hP p hmem, hdvd, hn⟩
  apply (Finset.card_le_card hs).trans
  have hh : n.primeFactors.card ≤ Nat.log 2 n := (Nat.le_log_iff_pow_le (by decide : 1 < 2) hn).mpr <| calc
    2 ^ n.primeFactors.card = ∏ _p ∈ n.primeFactors, 2 := by simp
    _ ≤ ∏ p ∈ n.primeFactors, p := Finset.prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n)
  exact hh.trans ((Nat.log_mono_right he).trans_eq (Nat.log_pow (by decide) _))

/-- Convert base-two exponent savings to the exponential probability comparison. -/
theorem exp_cost_lt {V n X d : ℕ} (hn : 0 < n) (hV : V ≤ 2 ^ n) (hd : 0 < d) (hX : d*n ≤ X) :
    (V : ℝ) * Real.exp (-(X : ℝ) / d) < 1 := by
  have hn' : (V : ℝ) ≤ 2^n := by exact_mod_cast hV
  have he : (2:ℝ)^n < Real.exp (n : ℝ) := by
    simpa using (pow_lt_pow_left₀ Real.exp_one_gt_two (by norm_num) hn.ne')
  have hex : (n:ℝ) ≤ (X:ℝ)/d := (le_div_iff₀ (by exact_mod_cast hd)).mpr (by exact_mod_cast (Nat.mul_comm n d ▸ hX))
  rw [neg_div, Real.exp_neg, mul_inv_lt_iff₀ (Real.exp_pos _), one_mul]
  exact (hn'.trans_lt he).trans_le (Real.exp_le_exp.mpr hex)

/-- Global sparse flips with inverse dyadic bias. -/
theorem inv_cost_lt {V q j : ℕ} (hv : V < q^j) (hq : 0 < q) :
    (V : ℝ)*(1/(q:ℝ))^j < 1 := by
  rw [one_div, inv_pow, mul_inv_lt_iff₀ (pow_pos (by exact_mod_cast hq : (0:ℝ)<q) _), one_mul]
  exact_mod_cast hv

/-- A useful integer quotient bounded within a factor two of its real proxy. -/
theorem floor_chunk {x d : ℕ} (hd : 0<d) (hx : 2*d ≤ x) :
    0 < x/d ∧ (x/d)*d ≤ x ∧ x ≤ 2*(x/d)*d := by
  have hj : 0 < x / d := Nat.div_pos (by omega) hd
  have h₂ := Nat.mod_lt x hd
  have h₃ := Nat.div_add_mod x d
  have h₄ : d ≤ d*(x/d) := Nat.le_mul_of_pos_right _ hj
  exact ⟨hj, Nat.div_mul_le_self x d, by nlinarith⟩

theorem prod_bound {a b d m u v : ℕ}
    (ha : a ≤ 2 ^ (u*m)) (hb : b ≤ 2 ^ (v*m)) : a*b^d ≤ 2 ^ ((u+d*v)*m) := by
  calc
    a*b^d ≤ 2^(u*m)*(2^(v*m))^d := Nat.mul_le_mul ha (Nat.pow_le_pow_left hb d)
    _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; ring

theorem dbl_bound {b m u : ℕ} (hm : 0 < m) (hb : b ≤ 2^(u*m)) :
    2*b ≤ 2^((u+1)*m) := by
  calc
    2*b ≤ 2 * 2^(u*m) := Nat.mul_le_mul_left 2 hb
    _ = 2^(u*m+1) := by rw [pow_succ, Nat.mul_comm]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by rw [Nat.add_mul, Nat.one_mul]; omega)

theorem profiles_big {R k m u : ℕ} (hm : 0 < m)
    (hk : k+1 ≤ 2^(3*m)) (hq : R+1 ≤ 2^(u*m)) :
    (k+1)*(2*R+2)^12 ≤ 2^((3+12*(u+1))*m) := by
  apply prod_bound hk
  simpa [Nat.mul_add] using dbl_bound hm hq

theorem profiles_med {P k t j : ℕ}
    (hk : k+1 ≤ 2^(3*(t+1))) (hp : P ≤ 2^(j*(t+1))) :
    (k+1)*(P+1)^3 ≤ 2^((3+3*(j+1))*(t+1)) := by
  apply prod_bound hk
  have h : P+1 ≤ 2 * 2^(j*(t+1)) := by
    have h' : 1 ≤ 2^ (j*(t+1)) := Nat.one_le_pow _ _ (by decide)
    omega
  exact h.trans (dbl_bound (Nat.succ_pos t) (le_rfl (a := 2^(j*(t+1)))))

theorem host_sq (c t : ℕ) :
    ((2^(c*2^t))^(2^t))^2 = 2^(2*c*4^t) := by
  rw [← pow_mul, ← pow_mul]
  congr 1
  rw [show 4^t = 2^t * 2^t by rw [← Nat.mul_pow]]
  ring

theorem four_small (t : ℕ) : 4^t+1 ≤ 2^(3*(t+1)) := by
  have h : 4^t = 2^(2*t) := by rw [pow_mul]; rfl
  rw [h]
  calc
    2^(2*t)+1 ≤ 2^(2*t)*2 := by have := Nat.one_le_pow (2*t) 2 (by decide); omega
    _ = 2^(2*t+1) := (pow_succ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem four_small' (t : ℕ) : 4^t+1 ≤ 2^(3*2^t) := by
  apply (four_small t).trans
  apply Nat.pow_le_pow_right (by decide)
  have h := Nat.lt_two_pow_self (n := t)
  omega

/-- Four times a local polynomial template count times its Chernoff cost is small. -/
theorem local_tail {V U m q L : ℕ} (hm : m>0) (hq : q>0) (hV : V ≤ 2^(U*m))
    (hL : 32*q*((U+2)*m) ≤ L) :
    4*(V:ℝ)*Real.exp (-(L:ℝ)/(32*q)) < 1 := by
  have hd : 0 < 32*q := by positivity
  have hbound : 4*V ≤ 2^((U+2)*m) := by
    have h1 := dbl_bound hm (dbl_bound hm hV)
    simpa only [← Nat.mul_assoc] using h1
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using exp_cost_lt (show 0 < (U+2)*m by positivity) hbound hd hL

/-- Dyadic local budget for a proportion of `k` flips when an AP can be chosen in `N²` ways. -/
theorem global_budget {k e J : ℕ} (hJ : J>0) (hk : 4*J ≤ k) :
    let D := (e+1)*(4*J)
    2^(e*k) < ((2:ℕ)^D)^(k/(2*J)) := by
  dsimp
  obtain ⟨hj,hj',h⟩ := floor_chunk (d:=2*J) (by positivity) (by omega : 2*(2*J) ≤ k)
  rw [← pow_mul]
  apply Nat.pow_lt_pow_right (by decide)
  calc
    e*k ≤ e*(2*(k/(2*J))*(2*J)) := Nat.mul_le_mul_left e h
    _ < _ := by nlinarith only [Nat.mul_pos hJ hj]

end E138.Dyadic
