import Submission.Basic

/-! # Bounds for normalized differences and sums -/

namespace Erdos126

lemma gcd_dvd_dist (a b : ℕ) : a.gcd b ∣ Nat.dist a b := by
  simp only [Nat.dist]
  have ha := Nat.gcd_dvd_left a b
  have hb := Nat.gcd_dvd_right a b
  exact dvd_add (Nat.dvd_sub ha hb) (Nat.dvd_sub hb ha)

lemma nsum_pos_of_pos_left {a b : ℕ} (ha : 0 < a) : 0 < nsum a b := by
  exact Nat.div_pos ((Nat.gcd_le_left b ha).trans (Nat.le_add_right a b))
    (Nat.gcd_pos_of_pos_left _ ha)

lemma ndiff_pos_of_ne {a b : ℕ} (ha : 0 < a) (hab : a ≠ b) :
    0 < ndiff a b :=
  Nat.div_pos (Nat.le_of_dvd (Nat.dist_pos_of_ne hab) (gcd_dvd_dist a b))
    (Nat.gcd_pos_of_pos_left _ ha)

lemma ndiff_le_nsum (a b : ℕ) : ndiff a b ≤ nsum a b := by
  exact Nat.div_le_div_right (by simp only [Nat.dist]; omega)

lemma ndiff_lt_nsum {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : ndiff a b < nsum a b := by
  have hlt : Nat.dist a b < a+b := by simp only [Nat.dist]; omega
  have hsum : nsum a b * a.gcd b = a+b := Nat.div_mul_cancel
    (dvd_add (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b))
  have hdif : ndiff a b * a.gcd b = Nat.dist a b := Nat.div_mul_cancel (gcd_dvd_dist a b)
  exact Nat.lt_of_mul_lt_mul_right (hdif ▸ hsum ▸ hlt)

end Erdos126
