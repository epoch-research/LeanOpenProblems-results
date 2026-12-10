import Submission.Erdos138Constants

/-!
# A prime palette for the hash step

We use all primes in `(len t, palMax t]`. Chebyshev's bound at a power of two
makes this palette exponentially large in `t^3`, whereas any nonzero `u ≤ vb C t`
has only polynomially many distinct prime divisors.
-/

namespace Erdos138.Param

open Filter

private def intervalPrimes (t : ℕ) : Finset ℕ :=
  (palMax t).primesLE \ Finset.range (len t + 1)

private theorem intervalPrimes_spec {t p : ℕ} (hp : p ∈ intervalPrimes t) :
    p.Prime ∧ len t < p ∧ p ≤ palMax t := by
  obtain ⟨h₁, h₂⟩ := Finset.mem_sdiff.mp hp
  exact ⟨Nat.prime_of_mem_primesLE h₁, Nat.lt_of_not_ge (fun h =>
    h₂ (Finset.mem_range.mpr (Nat.lt_succ_of_le h))), Nat.le_of_mem_primesLE h₁⟩

/-- Chebyshev's inequality at `2^m`, clearing the logarithms. -/
private theorem pow_two_le_primeCounting {m : ℕ} (hm : 0 < m) :
    (2 : ℝ)^m ≤ (m : ℝ) * ((2^m : ℕ).primeCounting : ℝ) + (m + 1) := by
  have hn : (1 : ℝ) < 2^m := one_lt_pow₀ (by norm_num) hm.ne'
  have h := Chebyshev.pi_ge (2^m)
  push_cast at h
  have hb := (div_le_iff₀ (Real.log_pos hn)).mp h
  rw [Real.log_pow] at hb
  have hl : Real.log ((2 : ℝ)^m + 1) ≤ ((m : ℝ) + 1) * Real.log 2 := calc
    _ ≤ Real.log ((2 : ℝ)^(m+1)) := by
      apply Real.log_le_log (by positivity)
      rw [pow_succ]
      linarith
    _ = _ := by rw [Real.log_pow, Nat.cast_add_one]
  apply (mul_le_mul_iff_left₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mp
  linarith only [hb, hl]

/-- Fixed multiples of powers cost less than any positive exponential. -/
private theorem eventually_monomial_le_exp (d : ℕ) (K a : ℝ) (ha : 0 < a) :
    ∀ᶠ t : ℕ in atTop, K * (t : ℝ)^d ≤ Real.exp (a * (t : ℝ)) := by
  have h := ((isLittleO_pow_exp_pos_mul_atTop d ha).const_mul_left K).bound zero_lt_one
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with t ht
  exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using ht)

private theorem eventually_monomial_le_exp_cube (d : ℕ) (K D : ℝ) (hD : 0 < D) :
    ∀ᶠ t : ℕ in atTop, K * (t : ℝ)^d ≤ Real.exp ((t : ℝ)^3 / D) := by
  filter_upwards [eventually_monomial_le_exp d K D⁻¹ (inv_pos.mpr hD)] with t ht
  refine ht.trans (Real.exp_le_exp.mpr ?_)
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (mod_cast Nat.le_self_pow (by decide : 3 ≠ 0) t)
    (inv_nonneg.mpr hD.le)

/-- Removing even *all* the integers up to `len t` from the prime count
at `2^(t^3)` leaves at least `exp(t^3/4)` primes. -/
private theorem eventually_intervalPrimes_card :
    ∀ᶠ t : ℕ in atTop, Real.exp ((t : ℝ)^3 / 4) ≤ ((intervalPrimes t).card : ℝ) := by
  filter_upwards [eventually_ge_atTop 1,
    eventually_monomial_le_exp_cube 20 2 4 (by norm_num),
    eventually_monomial_le_exp_cube 3 4 4 (by norm_num)] with t ht hlen hfour
  let T : ℝ := (t : ℝ)^3
  let B : ℝ := Real.exp (T / 4)
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hT : 1 ≤ T := one_le_pow₀ ht'
  have hB : 1 ≤ B := Real.one_le_exp (by dsimp [T]; positivity)
  have hTB : 4 * T ≤ B := hfour
  have hsmall : ((len t + 1 : ℕ) : ℝ) ≤ B := by
    rw [len, Nat.cast_add_one, Nat.cast_pow]
    change 2 * (t : ℝ)^20 ≤ B at hlen
    linarith [one_le_pow₀ (n := 20) ht']
  have hπ : (palMax t).primeCounting ≤ (intervalPrimes t).card + (len t + 1) := by
    simpa only [intervalPrimes, Nat.primesLE_card_eq_primeCounting, Finset.card_range] using
      (Finset.card_le_card_sdiff_add_card (s := (palMax t).primesLE) (t := Finset.range (len t + 1)))
  have hπ' : ((palMax t).primeCounting : ℝ) ≤ (intervalPrimes t).card + ((len t + 1 : ℕ) : ℝ) :=
    by exact_mod_cast hπ
  have htotal : (2 : ℝ)^(t^3) ≤ T * ((palMax t).primeCounting : ℝ) + (T + 1) := by
    simpa only [T, palMax, Nat.cast_pow] using
      (pow_two_le_primeCounting (m := t^3) (pow_pos (by omega) _))
  have hbig : B^2 ≤ (2 : ℝ)^(t^3) := calc
    B^2 = Real.exp (T / 2) := by rw [show T / 2 = (2 : ℕ) * (T / 4) by push_cast; ring,
      Real.exp_nat_mul]
    _ ≤ Real.exp (((t^3 : ℕ) : ℝ) * Real.log 2) := by
      apply Real.exp_le_exp.mpr
      rw [Nat.cast_pow]
      change T / 2 ≤ T * Real.log 2
      have hlog : (1 : ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      linarith [mul_le_mul_of_nonneg_left hlog (show 0 ≤ T by linarith)]
    _ = _ := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  by_contra! hc
  change ((intervalPrimes t).card : ℝ) < B at hc
  have hcount : ((palMax t).primeCounting : ℝ) < 2 * B := by linarith
  have hlt := calc
    (2 : ℝ)^(t^3) ≤ T * ((palMax t).primeCounting : ℝ) + (T + 1) := htotal
    _ < T * (2 * B) + (T + 1) := by gcongr
    _ ≤ (4 * T) * B := by nlinarith only [hT, mul_le_mul_of_nonneg_left hB (show 0 ≤ T by linarith)]
    _ ≤ B^2 := by nlinarith only [mul_le_mul_of_nonneg_right hTB (show 0 ≤ B by linarith)]
  exact (not_lt_of_ge hbig) hlt

/-- The distinct prime factors of a positive integer bounded by `2^e` number at most `e`. -/
private theorem filter_dvd_card_le {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {u e : ℕ} (hu : 0 < u) (he : u ≤ 2^e) :
    (P.filter (fun p => p ∣ u)).card ≤ e := by
  have hsub : P.filter (fun p => p ∣ u) ⊆ u.primeFactors := by
    intro p hp
    obtain ⟨hp, hd⟩ := Finset.mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hP p hp, hd, hu.ne'⟩
  refine (Finset.card_le_card hsub).trans ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ?_)
  calc
    2^u.primeFactors.card = ∏ _p ∈ u.primeFactors, 2 := by simp
    _ ≤ ∏ p ∈ u.primeFactors, p := Finset.prod_le_prod' (fun _ hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    _ ≤ u := Nat.le_of_dvd hu (Nat.prod_primeFactors_dvd u)
    _ ≤ 2^e := he

private theorem vb_le_two_pow (C t : ℕ) : vb C t ≤ 2^(C + 12*t + 2*t^8) := calc
  vb C t = C * t^12 * (2^(t^8))^2 := rfl
  _ ≤ 2^C * (2^t)^12 * (2^(t^8))^2 := by gcongr <;> exact Nat.lt_two_pow_self.le
  _ = _ := by rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1; ring

private theorem eventually_few_divisors (C : ℕ) : ∀ᶠ t : ℕ in atTop,
    ∀ u ∈ Finset.Icc 1 (vb C t), (((intervalPrimes t).filter (fun p => p ∣ u)).card : ℝ) ≤
      Real.exp (-(t : ℝ)^3 / 8) * ((intervalPrimes t).card : ℝ) := by
  filter_upwards [eventually_ge_atTop C, eventually_intervalPrimes_card,
    eventually_monomial_le_exp_cube 8 15 8 (by norm_num)] with t ht hB h15
  intro u hu
  obtain ⟨hu, hmax⟩ := Finset.mem_Icc.mp hu
  have hbad := filter_dvd_card_le (P := intervalPrimes t) (fun _ h => (intervalPrimes_spec h).1)
    hu (hmax.trans (vb_le_two_pow C t))
  have ht8 : (t : ℝ) ≤ (t : ℝ)^8 := by exact_mod_cast Nat.le_self_pow (by decide : 8 ≠ 0) t
  have hCt : (C : ℝ) ≤ t := by exact_mod_cast ht
  calc
    _ ≤ ((C + 12*t + 2*t^8 : ℕ) : ℝ) := by exact_mod_cast hbad
    _ ≤ 15 * (t : ℝ)^8 := by push_cast; linarith
    _ ≤ Real.exp ((t : ℝ)^3 / 8) := h15
    _ = Real.exp (-(t : ℝ)^3 / 8) * Real.exp ((t : ℝ)^3 / 4) := by
      rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hB (Real.exp_pos _).le

/-- Write `A = q^m`, with `m = dim C t`. Both `rad t` and `m` are at most `A`.
Thus all factors of `paths * vb` can be charged to a fixed power of `A`. -/
private theorem paths_vb_le_pow (C t : ℕ) (hC : 0 < C) (ht : 0 < t) :
    paths C t * vb C t ≤ ((q t)^(dim C t))^23 := by
  let m := dim C t
  let A := (q t)^m
  have hm : 0 < m := Nat.mul_pos hC (pow_pos ht _)
  have h8 : t^8 ≤ m := (Nat.pow_le_pow_right ht (by decide : 8 ≤ 12)).trans
    (Nat.le_mul_of_pos_left _ hC)
  have hfac : 10 * (len t + 1) ≤ q t := by
    unfold q
    have h := Nat.le_self_pow (by decide : 2 ≠ 0) (len t + 1)
    omega
  have hq : 2 ≤ q t := by omega
  have hA : 2 ≤ A := hq.trans (Nat.le_self_pow hm.ne' _)
  have hmA : m ≤ A := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hq m)
  have hrA : rad t ≤ A := (Nat.pow_le_pow_right (by decide : 0 < 2) h8).trans
    (Nat.pow_le_pow_left hq m)
  have hcore : m * rad t * A + 1 ≤ A^4 := calc
    _ ≤ A * A * A + 1 := by gcongr
    _ ≤ A^3 + A^3 := by nlinarith only [pow_pos (show 0 < A by omega) 3]
    _ ≤ A^4 := by nlinarith only [Nat.mul_le_mul_right (A^3) hA]
  have hpatterns : ((10 * (len t + 1))^12)^m ≤ A^12 := by
    rw [pow_right_comm]
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_left hfac _) _
  change (m * rad t * A + 1)^2 * ((10 * (len t + 1))^12)^m * (m * (rad t)^2) ≤ A^23
  calc
    _ ≤ (A^4)^2 * A^12 * (A * A^2) := by gcongr
    _ = _ := by ring

/-- `paths * vb` grows slower than any `exp(e * t^13)` with `e > 0`. -/
theorem eventually_paths_mul_vb_le_exp (C : ℕ) (hC : 0 < C) (e : ℝ) (he : 0 < e) :
    ∀ᶠ t : ℕ in atTop, (paths C t : ℝ) * (vb C t : ℝ) ≤ Real.exp (e * (t : ℝ)^13) := by
  have hCr : (0 : ℝ) < C := by exact_mod_cast hC
  let a : ℝ := e / (23 * C)
  have ha : 0 < a := by dsimp [a]; positivity
  filter_upwards [eventually_ge_atTop 1, eventually_monomial_le_exp 40 41 a ha] with t ht hpoly
  have hk : (1 : ℝ) ≤ (t : ℝ)^20 := one_le_pow₀ (mod_cast ht)
  have hq : (q t : ℝ) ≤ Real.exp (a * t) := calc
    _ = 10 * ((t : ℝ)^20 + 1)^2 + 1 := by simp [q, len]
    _ ≤ 41 * (t : ℝ)^40 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hk) (show 0 ≤ 31 * (t : ℝ)^20 + 11 by positivity)]
    _ ≤ _ := hpoly
  calc
    _ ≤ ((q t : ℝ)^(dim C t))^23 := by exact_mod_cast paths_vb_le_pow C t hC ht
    _ ≤ ((Real.exp (a * t))^(dim C t))^23 := by gcongr
    _ = Real.exp (e * (t : ℝ)^13) := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1
      simp only [a, dim, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      field_simp

/-- The density `exp (-t^3/8)` pays for all the hash trials, even after
multiplication by the path and coefficient bounds of entropy `o(t^13)`. -/
private theorem eventually_hash_bound (C : ℕ)
    (hsize : ∀ᶠ t : ℕ in atTop, (paths C t : ℝ) * (vb C t : ℝ) ≤
      Real.exp ((1/64000 : ℝ) * (t : ℝ)^13)) :
    ∀ᶠ t : ℕ in atTop, ((paths C t : ℝ) * (vb C t : ℝ)) *
      (((len t : ℝ) * Real.exp (-(t : ℝ)^3 / 8)) ^ (t^10 / 1000)) < 1 := by
  filter_upwards [hsize, eventually_ge_atTop 1000,
    eventually_monomial_le_exp_cube 20 1 16 (by norm_num)] with t hsize ht hk
  have hlen : (len t : ℝ) ≤ Real.exp ((t : ℝ)^3 / 16) := by simpa [len] using hk
  have htrial : (len t : ℝ) * Real.exp (-(t : ℝ)^3 / 8) ≤ Real.exp (-(t : ℝ)^3 / 16) := calc
    _ ≤ Real.exp ((t : ℝ)^3 / 16) * Real.exp (-(t : ℝ)^3 / 8) := by gcongr
    _ = _ := by rw [← Real.exp_add]; congr 1; ring
  let b := t^10 / 1000
  have hb : (t : ℝ)^10 / 2000 ≤ (b : ℝ) := by
    have h := ht.trans (Nat.le_self_pow (by decide : 10 ≠ 0) t)
    have hn : t^10 ≤ b * 2000 := by dsimp [b]; omega
    exact (div_le_iff₀ (by norm_num)).mpr (mod_cast hn)
  have htpos : 0 < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  calc
    _ ≤ Real.exp ((1/64000 : ℝ) * (t : ℝ)^13) * (Real.exp (-(t : ℝ)^3 / 16))^b := by
      gcongr
    _ = Real.exp ((1/64000 : ℝ) * (t : ℝ)^13 + b * (-(t : ℝ)^3 / 16)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
    _ < 1 := by
      apply Real.exp_lt_one_iff.mpr
      nlinarith only [mul_le_mul_of_nonneg_left hb (show 0 ≤ (t : ℝ)^3 / 16 by positivity),
        pow_pos htpos 13]

/-- Eventually there is a nonempty palette of primes in the required interval,
with a single divisor-density bound valid for every `1 ≤ u ≤ vb C t` and small
enough for the hash union bound. -/
theorem eventually_palette (C : ℕ) (hC : 0 < C) :
    ∀ᶠ t : ℕ in atTop, ∃ (palette : Finset ℕ) (δ : ℝ),
      palette.Nonempty ∧ 0 ≤ δ ∧ (∀ q ∈ palette, q.Prime ∧ len t < q ∧ q ≤ palMax t) ∧
      (∀ u ∈ Finset.Icc 1 (vb C t), ((palette.filter (fun p => p ∣ u)).card : ℝ) ≤
        δ * (palette.card : ℝ)) ∧
      ((paths C t : ℝ) * (vb C t : ℝ)) * (((len t : ℝ)*δ)^(t^10/1000)) < 1 := by
  filter_upwards [eventually_intervalPrimes_card, eventually_few_divisors C,
    eventually_hash_bound C (eventually_paths_mul_vb_le_exp C hC _ (by norm_num))] with t hcard hdiv hhash
  refine ⟨intervalPrimes t, Real.exp (-(t : ℝ)^3 / 8), ?_, (Real.exp_pos _).le,
    fun _ hp => intervalPrimes_spec hp, hdiv, hhash⟩
  exact Finset.card_pos.mp (Nat.cast_pos.mp ((Real.exp_pos _).trans_le hcard))

end Erdos138.Param
