import FormalConjecturesUtil
/-! # Exponential margins for the radix and the product of auxiliary moduli -/
namespace E138
open Filter
lemma param22_poly_gap (C r : ℕ) : ∀ᶠ t : ℕ in atTop, C * t^r < 2^t := by
  have lim := (tendsto_pow_const_div_const_pow_of_one_lt r (r := 2) (by norm_num)).const_mul (C : ℝ)
  filter_upwards [lim.eventually_lt_const (u := 1) (by simp)] with t ht
  have H : (C : ℝ) * (t : ℝ)^r < (2:ℝ)^t := by
    apply (div_lt_one (by positivity : (0:ℝ) < 2^t)).mp
    simpa only [mul_div_assoc] using ht
  exact_mod_cast H
theorem param22_gap (B m L K : ℕ) (hB : 0 < B) (hm : 0 < m) :
    ∀ᶠ t : ℕ in atTop,
      let k := B * (m * t)
      let N := 2^(L*k)
      let R := 2^((L+1)*m*t)
      K*N < R^B ∧ 16 * B * R^2 * k^4 < (2^(3*(L+1)*t))^m := by
  filter_upwards [eventually_ge_atTop K, param22_poly_gap (16*B*(B*m)^4) 4] with t ht hpoly
  dsimp only
  have htk : t ≤ B*(m*t) := (Nat.le_mul_of_pos_left t hm).trans (Nat.le_mul_of_pos_left _ hB)
  constructor
  · have hK : K < 2^(B*(m*t)) :=
      (ht.trans_lt Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_right (by decide) htk)
    calc K * 2^(L*(B*(m*t))) < 2^(B*(m*t)) * 2^(L*(B*(m*t))) :=
           Nat.mul_lt_mul_of_pos_right hK (by positivity)
         _ = (2^((L+1)*m*t))^B := by rw [← pow_add, ← pow_mul]; congr 1; ring
  · let u := (L+1)*m*t
    have htu : t ≤ u := Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.succ_pos _) hm)
    have hpoly' : 16 * B * (B*m)^4 * t^4 < 2^u :=
      hpoly.trans_le (Nat.pow_le_pow_right (by decide) htu)
    calc 16 * B * (2^((L+1)*m*t))^2 * (B*(m*t))^4 =
            (16*B*(B*m)^4*t^4) * (2^u)^2 := by dsimp only [u]; ring
         _ < 2^u * (2^u)^2 := Nat.mul_lt_mul_of_pos_right hpoly' (by positivity)
         _ = (2^(3*(L+1)*t))^m := by
           rw [← pow_mul, ← pow_add, ← pow_mul]
           congr 1
           dsimp only [u]
           ring
end E138
