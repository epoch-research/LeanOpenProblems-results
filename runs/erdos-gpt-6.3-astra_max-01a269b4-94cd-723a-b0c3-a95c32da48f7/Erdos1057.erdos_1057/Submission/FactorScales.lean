import Mathlib

namespace Erdos1057
open Filter

private lemma factor_exp_scale (d : ℕ) :
    ∀ᶠ P : ℕ in atTop, P^d ≤ 2^(P-1) := by
  have h := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) d
    (by norm_num : (1 : ℝ) < 2)).const_mul_left 2
  filter_upwards [h.eventuallyLE, eventually_ge_atTop 1] with P hP h1
  have hh : 2 * (P : ℝ)^d ≤ 2^P :=
    (Real.le_norm_self _).trans (hP.trans (Real.norm_of_nonneg (by positivity)).le)
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  rw [← pow_succ', Nat.sub_add_cancel h1]
  exact_mod_cast hh

/-- A fixed power of the logarithm is small uniformly up to any fixed power of `P`. -/
private lemma factor_log_scale (d k : ℕ) :
    ∀ᶠ P : ℕ in atTop, ∀ m : ℕ, 0 < m → m ≤ P^d →
      (1 + Real.log m)^k ≤ (P : ℝ) := by
  have h := (isLittleO_log_rpow_rpow_atTop (k : ℝ) zero_lt_one).const_mul_left
    ((1 + (d : ℝ))^k)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h.eventuallyLE,
    tendsto_natCast_atTop_atTop.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 1)]
    with P hs hP
  intro m hm hmP
  rw [Real.rpow_natCast, Real.rpow_one, Real.norm_of_nonneg (Nat.cast_nonneg P)] at hs
  have hlog := Real.log_le_log (Nat.cast_pos.mpr hm) (Nat.cast_le.mpr hmP)
  rw [Nat.cast_pow, Real.log_pow] at hlog
  calc
    _ ≤ ((1 + (d : ℝ)) * Real.log P)^k := by
      apply pow_le_pow_left₀ (by have := Real.log_natCast_nonneg m; positivity)
      rw [add_mul, one_mul]
      exact add_le_add hP hlog
    _ ≤ _ := by rw [mul_pow]; exact (Real.le_norm_self _).trans hs

set_option exponentiation.threshold 1024 in
theorem factor_scales (l : ℕ) (hl : 1 ≤ l) :
    ∀ᶠ n : ℕ in atTop, ∃ P : ℕ, 10000 ≤ P ∧ 4^(20*l) ≤ n ∧ 4^(10*l) ≤ P ∧
      P^1000 ≤ n ∧ 4 * P^200 ≤ n ∧ n^(10*l) ≤ 2^(P-1) ∧
      1 + Real.log (n^(20*l) : ℕ) ≤ (P : ℝ) ∧
      ((1 + Real.log n)^(30*l))^2 * (1 + Real.log (n^(20*l) : ℕ))^4 ≤ (P : ℝ) := by
  have ht : Tendsto (Nat.nthRoot 1000) atTop atTop := tendsto_atTop.mpr (fun m => by
    filter_upwards [eventually_ge_atTop (m^1000)] with n hn
    exact (Nat.le_nthRoot_iff (by decide : 1000 ≠ 0)).mpr hn)
  filter_upwards [eventually_ge_atTop (4^(20*l)), eventually_ge_atTop 1,
    ht.eventually (eventually_ge_atTop 10000), ht.eventually (eventually_ge_atTop (4^(10*l))),
    ht.eventually (factor_exp_scale (2*1000*(10*l))),
    ht.eventually (factor_log_scale (2*1000*(20*l)) (30*l*2+4))] with n hn hn1 hP hp he hx
  let P := Nat.nthRoot 1000 n
  have h4 : 4 ≤ P := (by decide : 4 ≤ 10000).trans hP
  have hsmall : P^1000 ≤ n := Nat.pow_nthRoot_le (.inl (by decide))
  -- The next integer above the root is at most its square.
  have hlarge : n ≤ P^(2*1000) := by
    rw [pow_mul]
    have hadd : P+1 ≤ P^2 := by nlinarith only [h4]
    exact (Nat.lt_pow_nthRoot_add_one (by decide : 1000 ≠ 0) n).le.trans
      (Nat.pow_le_pow_left hadd _)
  have hpow (b : ℕ) : n^b ≤ P^(2*1000*b) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left hlarge _
  have hM := hx (n^(20*l)) (pow_pos hn1 _) (hpow _)
  refine ⟨P, hP, hn, hp, hsmall, ?_, (hpow _).trans he, ?_, ?_⟩
  · calc
      _ ≤ P * P^200 := Nat.mul_le_mul_right _ h4
      _ = P^201 := (pow_succ' _ 200).symm
      _ ≤ n := (Nat.pow_le_pow_right (by omega : 0 < P) (by decide : 201 ≤ 1000)).trans hsmall
  · exact (le_self_pow₀ (le_add_of_nonneg_right (Real.log_natCast_nonneg _))
      (by omega : 30*l*2+4 ≠ 0)).trans hM
  · have hnM : n ≤ n^(20*l) := Nat.le_self_pow (by omega) _
    rw [← pow_mul]
    refine le_trans ?_ hM
    rw [pow_add]
    have := Real.log_natCast_nonneg n
    gcongr

end Erdos1057
