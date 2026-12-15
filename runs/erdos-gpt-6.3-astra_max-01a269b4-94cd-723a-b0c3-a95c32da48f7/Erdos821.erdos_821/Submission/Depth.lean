import Submission.Season

/-! Exponent bounds for the final choice of sieve parameters. -/
namespace E821

/-- The dyadic parameters satisfy all the depth constraints, including the rounding losses. -/
theorem depth_choice (k r : ℕ) (hr : 10 ≤ r) (hk : 100000000*r ≤ k) :
    Depth k r (2^(k^200)) (2^(k^22)) (2^(k^2))
      (2^(k^200/(10000*r))) (2^(k^200/(20000*r))) := by
  have hk0 : 0 < k := by omega
  have hk2 : 1 < k := by omega
  set u := k^200/(10000*r)
  set g := k^200/(20000*r)
  have hy : ((2 : ℕ)^(k^22))^(k^8) = 2^(k^30) := by
    rw [← pow_mul, ← pow_add]
  -- Even the smaller rounded exponent contains a thousand copies of k^30.
  have hg : k^30 * 1000 ≤ g := by
    unfold g
    rw [Nat.le_div_iff_mul_le (by omega), mul_assoc]
    calc
      _ ≤ k^30 * k := Nat.mul_le_mul_left _ (by omega)
      _ = k^31 := (pow_succ k 30).symm
      _ ≤ k^200 := Nat.pow_le_pow_right hk0 (by decide)
  have hgu : 2*g ≤ u := by
    unfold g
    rw [show 20000*r = 10000*r*2 by omega, ← Nat.div_div_eq_div_mul]
    exact Nat.mul_div_le u 2
  have h30 : 1 ≤ k^30 := Nat.one_le_pow _ _ hk0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hy, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · rw [← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    exact (Nat.mul_le_mul_left u (show 1000 ≤ 10000*r by omega)).trans
      (Nat.div_mul_le_self _ _)
  · rw [← pow_mul]
    apply Nat.pow_lt_pow_right (by decide)
    calc
      k^2 * 20 ≤ k^2 * k := Nat.mul_le_mul_left _ (by omega)
      _ = k^3 := (pow_succ k 2).symm
      _ < k^11 := Nat.pow_lt_pow_right hk2 (by decide)
  · rw [← pow_succ']
    apply Nat.pow_lt_pow_right (by decide)
    exact (Nat.succ_le_of_lt (Nat.pow_lt_pow_right hk2 (by decide : 13 < 14))).trans_lt
      (Nat.pow_lt_pow_right hk2 (by decide))
  · exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right hk0 (by decide))
  · rw [← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    calc
      k^200 ≤ 20000*r * (g+1) := (Nat.lt_mul_div_succ _ (by omega : 0 < 20000*r)).le
      _ ≤ 20000*r * (g*2) := Nat.mul_le_mul_left _ (by omega)
      _ = g * (40000*r) := by rw [mul_left_comm, show 20000*r*2 = 40000*r by omega]
  · rw [hy, show (8 : ℕ) = 2^3 by decide, ← pow_add, ← pow_add, ← pow_add]
    have h13 : k^13 ≤ k^30 := Nat.pow_le_pow_right hk0 (by decide)
    exact Nat.pow_le_pow_right (by decide) (by omega)

end E821
