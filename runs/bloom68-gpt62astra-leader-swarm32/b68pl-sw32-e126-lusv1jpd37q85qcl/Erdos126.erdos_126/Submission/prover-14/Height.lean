import Submission.Basic

namespace Erdos126

theorem nsum_comm (a b : ℕ) : nsum a b = nsum b a := by
  simp only [nsum, add_comm a b, Nat.gcd_comm a b]

theorem nsum_mul_gcd (a b : ℕ) : nsum a b * a.gcd b = a + b := by
  exact Nat.div_mul_cancel (dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))

theorem nsum_pos {a b : ℕ} (ha : 0 < a) : 0 < nsum a b := by
  by_contra! hn
  have h := nsum_mul_gcd a b
  rw [Nat.le_zero.mp hn, zero_mul] at h
  omega

theorem nsum_self_pos {a : ℕ} (ha : 0 < a) : nsum a a = 2 := by
  unfold nsum
  simp only [Nat.gcd_self]
  rw [← two_mul, Nat.mul_div_cancel _ ha]

private theorem gcd_product_le {a b c : ℕ} (ha : 0<a) (hb : 0<b) :
    a.gcd b * b.gcd c ≤ a.gcd c * b := by
  apply Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ ha) hb)
  rw [← Nat.gcd_mul_right a b c]
  apply Nat.dvd_gcd
  · exact Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
  · rw [mul_comm c b]
    exact Nat.mul_dvd_mul (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)

theorem nsum_triangle {a b c : ℕ} (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    nsum a c ≤ nsum a b * nsum b c := by
  apply Nat.le_of_mul_le_mul_right (c := a.gcd b * b.gcd c) _
    (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ ha) (Nat.gcd_pos_of_pos_left _ hb))
  calc
    nsum a c * (a.gcd b * b.gcd c) ≤ nsum a c * (a.gcd c * b) := by
      apply Nat.mul_le_mul_left
      exact gcd_product_le ha hb
    _ = (a+c)*b := by rw [← mul_assoc, nsum_mul_gcd]
    _ ≤ (a+b)*(b+c) := by nlinarith
    _ = _ := by simp only [mul_mul_mul_comm (nsum a b) (nsum b c), nsum_mul_gcd]

end Erdos126
