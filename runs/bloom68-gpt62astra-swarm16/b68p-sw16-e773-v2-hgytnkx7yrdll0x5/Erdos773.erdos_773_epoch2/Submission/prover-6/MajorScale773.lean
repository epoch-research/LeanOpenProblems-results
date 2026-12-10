import Mathlib

/-! # Quantitative major-arc bridge for the square frame

At the flat-law scales `S = 2MN`, `N/M ≤ V ≤ 2N/M`, only coarse rational
budget `q ≤ M` and coarse residuals `M/N²,M/N` are needed: both symmetric
relatticings save a fixed power. These scalar bounds are independent of any
choice of representative of the rational part and of the signs of the words.
-/
namespace Erdos773.MajorScale

open Finset
open scoped BigOperators

/-- Coarse residual bound for degree `j`. The numerator matches turns (not radians). -/
theorem residual_of_major {N M a β : ℝ} (j : ℕ) (hN : 0 < N) (hM : N^a ≤ M)
    (hβ : |β| ≤ N^(-(j:ℝ)+a)) : |β| ≤ M/N^j := by
  apply hβ.trans
  rw [show -(j:ℝ)+a = a-j by ring, Real.rpow_sub hN, Real.rpow_natCast]
  exact div_le_div_of_nonneg_right hM (pow_nonneg hN.le _)

/-- The product of all (possibly unreduced) denominators of one or two sides and the
carrier, no least-common-multiple or independence assumption. -/
theorem joint_denominator {N M a b : ℝ} (hN : 0 < N) {k d : ℕ} (qs : Fin k → ℕ)
    (hd : (d:ℝ) ≤ N^b) (hq : ∀ i, (qs i:ℝ) ≤ N^a)
    (hroom : N^(b + (k:ℝ)*a) ≤ M) : ((d * ∏ i, qs i : ℕ) : ℝ) ≤ M := by
  push_cast
  apply le_trans _ hroom
  calc
    _ ≤ N^b * (∏ _i : Fin k, N^a) :=
      mul_le_mul hd (prod_le_prod (fun i _ => Nat.cast_nonneg _) (fun i _ => hq i))
        (prod_nonneg (fun i _ => Nat.cast_nonneg _)) (Real.rpow_nonneg hN.le _)
    _ = _ := by
      simp only [prod_const, card_univ, Fintype.card_fin]
      rw [Real.rpow_add hN, mul_comm (k:ℝ) a, Real.rpow_mul_natCast hN.le]

/-- Height `N=M^k` implies every threshold with `e*k ≤ 1` meets the coarse budget. -/
theorem threshold_le {M e : ℝ} (hM : 1 ≤ M) {k : ℕ} (he : (k:ℝ)*e ≤ 1) :
    (M^k)^e ≤ M := by
  rw [← Real.rpow_natCast_mul (zero_le_one.trans hM)]
  simpa using Real.rpow_le_rpow_of_exponent_le hM he

/-- On the preferred prime pool one may have `q=M` because `M<p`. -/
theorem prime_unit {M p q : ℕ} (hp : p.Prime) (hpM : M < p) (hq : 0 < q) (hqM : q ≤ M) :
    p.Coprime q := Nat.coprime_of_lt_prime hq.ne' (hqM.trans_lt hpM) hp

theorem product_unit {M m n q : ℕ} (hm : m.Prime) (hn : n.Prime) (hmM : M < m)
    (hnM : M < n) (hq : 0 < q) (hqM : q ≤ M) : (m*n).Coprime q :=
  (prime_unit hm hmM hq hqM).mul_left (prime_unit hn hnM hq hqM)

/-- Common conditional `U` box, including its actual integer quotient. -/
theorem u_bounds {M N p : ℕ} (hM : 0 < M) (hp : M ≤ p) (hp' : p ≤ 2*M) :
    N ≤ (2*M*N)/p ∧ (2*M*N)/p ≤ 2*N := by
  have hp0 := hM.trans_le hp
  constructor
  · exact (Nat.le_div_iff_mul_le hp0).mpr (by
      simpa only [mul_comm N p] using Nat.mul_le_mul_right N hp')
  · apply Nat.le_of_lt_succ
    exact (Nat.div_lt_iff_lt_mul hp0).mpr (by nlinarith only [Nat.mul_le_mul_right N hp, hp0])

/-- `W=p*V` box for any integer radius satisfying the two ceiling bounds in multiply form. -/
theorem w_bounds {M N p V : ℕ} (hp : M ≤ p) (hp' : p ≤ 2*M)
    (hVlo : N ≤ M*V) (hVhi : M*V ≤ 2*N) : N ≤ p*V ∧ p*V ≤ 4*N := by
  constructor
  · exact hVlo.trans (Nat.mul_le_mul_right V hp)
  · exact (Nat.mul_le_mul_right V hp').trans (by nlinarith only [hVhi])

/-- Valid for the common convention `ceil(N/M)=(N+M-1)/M`, even if it isn't integral. -/
theorem ceil_bounds {M N : ℕ} (hM : 0 < M) (hMN : M ≤ N) :
    N ≤ M*((N+M-1)/M) ∧ M*((N+M-1)/M) ≤ 2*N := by
  constructor
  · simpa only [← Nat.ceilDiv_eq_add_pred_div] using
      ((ceilDiv_le_iff_le_mul hM).mp (le_refl (N ⌈/⌉ M)))
  · exact (Nat.mul_div_le (N+M-1) M).trans (by omega)

/-- Upper bound on the parenthesized scalar Lipschitz coefficient in
`SplitPhase.evalAtom_mul_conj_osc`. No sign assumptions on any residual. -/
theorem pair_slope {M N S β y C₁ C₂ A₁ A₂ : ℝ} (hM : 0 < M) (hN : 0 < N)
    (hS : 0 ≤ S) (hS' : S ≤ 2*M*N) (hy : |y| ≤ 2*N/M)
    (hβ : |β| ≤ M/N^2) (hC₁ : |C₁| ≤ M/N^2) (hC₂ : |C₂| ≤ M/N^2)
    (hA₁ : |A₁| ≤ M/N) (hA₂ : |A₂| ≤ M/N) :
    |β*y| + (|C₁|+|C₂|)*(2*S)/M^2 + (|A₁|+|A₂|)/M ≤ 12/N := by
  rw [abs_mul]
  have hcy : |β| *|y| ≤ (M/N^2)*(2*N/M) := mul_le_mul hβ hy (abs_nonneg _) (by positivity)
  apply (add_le_add (add_le_add hcy (div_le_div_of_nonneg_right (mul_le_mul
    (add_le_add hC₁ hC₂) (mul_le_mul_of_nonneg_left hS' (by norm_num : (0:ℝ) ≤ 2))
    (by positivity) (by positivity)) (sq_nonneg M)))
    (div_le_div_of_nonneg_right (add_le_add hA₁ hA₂) hM.le)).trans_eq
  field_simp
  ring

/-- Single side in `X`; the `C` and `A` slope bounds needn't change constants. -/
theorem x_slope {M N S β y C A : ℝ} (hM : 0 < M) (hN : 0 < N)
    (hS : 0 ≤ S) (hS' : S ≤ 2*M*N) (hy : |y| ≤ 2*N/M)
    (hβ : |β| ≤ M/N^2) (hC : |C| ≤ M/N^2) (hA : |A| ≤ M/N) :
    |β*y| + |C| *(2*S)/M^2 + |A|/M ≤ 12/N := by
  simpa only [abs_zero, add_zero] using (pair_slope (C₂ := 0) (A₂ := 0) hM hN hS hS' hy
    hβ hC (by rw [abs_zero]; positivity) hA (by rw [abs_zero]; positivity))

/-- Single true side in `W`. `βA` drops out since `u` is held fixed. -/
theorem w_slope {M N W β u C E : ℝ} (hM : 0 ≤ M) (hN : 0 < N)
    (hW : 0 ≤ W) (hW' : W ≤ 4*N) (hu : |u| ≤ 2*N)
    (hβ : |β| ≤ M/N^2) (hC : |C| ≤ M/N^2) (hE : |E| ≤ M/N) :
    |β*u| + |C| *(2*W) + |E| ≤ 11*M/N := by
  rw [abs_mul]
  apply (add_le_add (add_le_add (mul_le_mul hβ hu (abs_nonneg _) (by positivity))
    (mul_le_mul hC (mul_le_mul_of_nonneg_left hW' (by norm_num : (0:ℝ) ≤ 2))
      (by positivity) (by positivity))) hE).trans_eq
  field_simp
  ring

/-- Major-arc error in `X`, at fixed `y`. Its exact oscillation is bounded using
`2π*(s*q)*B`; the `3sq/(2R+1)` covers either relatticing convention. -/
theorem x_lift_error {M N R s q B : ℝ} (hM : 0 ≤ M) (hN : 0 < N) (hR : N ≤ R)
    (hs : 0 ≤ s) (hs' : s ≤ 4*M^2) (hq : 0 ≤ q) (hq' : q ≤ M) (hB : B ≤ 12/N) :
    2*Real.pi*(s*q)*B + 3*s*q/(2*R+1) ≤ 400*M^3/N := by
  have hsq : s*q ≤ 4*M^3 := (mul_le_mul hs' hq' hq (by positivity)).trans_eq (by ring)
  have hb : 2*Real.pi*(s*q) ≤ 8*(4*M^3) := mul_le_mul
    (by linarith only [Real.pi_lt_four]) hsq (by positivity) (by norm_num)
  have hmain : 2*Real.pi*(s*q)*B ≤ 8*(4*M^3)*(12/N) :=
    (mul_le_mul_of_nonneg_left hB (by positivity)).trans (mul_le_mul_of_nonneg_right hb (by positivity))
  have hand : 3*s*q/(2*R+1) ≤ 3*(4*M^3)/N := div_le_div₀ (by positivity)
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsq (by positivity)) hN (by linarith)
  apply (add_le_add hmain hand).trans
  field_simp
  nlinarith only [pow_nonneg hM 3]

/-- Major-arc error in `W`, at fixed `u`, for `s=p`. -/
theorem w_lift_error {M N R s q B : ℝ} (hM : 1 ≤ M) (hN : 0 < N) (hR : N ≤ R)
    (hs : 0 ≤ s) (hs' : s ≤ 2*M) (hq : 0 ≤ q) (hq' : q ≤ M) (hB : B ≤ 11*M/N) :
    2*Real.pi*(s*q)*B + 3*s*q/(2*R+1) ≤ 200*M^3/N := by
  have hMn : 0 ≤ M := zero_le_one.trans hM
  have hsq : s*q ≤ 2*M^2 := (mul_le_mul hs' hq' hq (by positivity)).trans_eq (by ring)
  have hb : 2*Real.pi*(s*q) ≤ 8*(2*M^2) := mul_le_mul
    (by linarith only [Real.pi_lt_four]) hsq (by positivity) (by norm_num)
  have hmain : 2*Real.pi*(s*q)*B ≤ 8*(2*M^2)*(11*M/N) :=
    (mul_le_mul_of_nonneg_left hB (by positivity)).trans (mul_le_mul_of_nonneg_right hb (by positivity))
  have hand : 3*s*q/(2*R+1) ≤ 3*(2*M^2)/N := div_le_div₀ (by positivity)
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsq (by positivity)) hN (by linarith)
  apply (add_le_add hmain hand).trans
  field_simp
  nlinarith only [hM]

/-- A fixed-power bound with generous room. For `N=M^k`, `k≥26`, `M≥2`, the room
condition holds; the resulting error is negligible against *any* fixed near-full exponent. -/
theorem coarse_le_half_power {M N : ℝ} (hN : 0 < N) (hroom : (1000*M^3)^2 ≤ N) :
    1000*M^3/N ≤ N^(-(1:ℝ)/2) := by
  rw [show -(1:ℝ)/2 = 1/2-1 by norm_num, Real.rpow_sub_one hN.ne', ← Real.sqrt_eq_rpow]
  exact div_le_div_of_nonneg_right (Real.le_sqrt_of_sq_le hroom) hN.le

theorem coarse_le_half_power_pow {M : ℝ} (hM : 2 ≤ M) {k : ℕ} (hk : 26 ≤ k) :
    1000*M^3/(M^k) ≤ (M^k)^(-(1:ℝ)/2) := by
  have hM1 : 1 ≤ M := by linarith
  have hM0 : 0 < M := zero_lt_one.trans_le hM1
  have hc : 1000 ≤ M^10 := (by norm_num : (1000:ℝ) ≤ 2^10).trans
    (pow_le_pow_left₀ (by norm_num) hM _)
  apply coarse_le_half_power (pow_pos hM0 _)
  calc
    (1000*M^3)^2 ≤ (M^10*M^3)^2 := pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right hc (by positivity)) 2
    _ = M^26 := by ring
    _ ≤ _ := pow_le_pow_right₀ hM1 hk

end Erdos773.MajorScale
