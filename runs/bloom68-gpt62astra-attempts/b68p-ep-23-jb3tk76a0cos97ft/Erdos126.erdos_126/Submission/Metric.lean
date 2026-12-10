import Submission.HeightDefs

/-! # Triangle inequality and separation for logarithmic height -/

namespace E126

private theorem gcd_dvd_max (a b : ℕ) : a.gcd b ∣ max a b := by
  rcases max_choice a b with h | h
  · rw [h]; exact Nat.gcd_dvd_left a b
  · rw [h]; exact Nat.gcd_dvd_right a b

/-- Both gcd factors can be removed from the common-denominator pair `(a*c, b*c)`. -/
private theorem gcd_prod_dvd (a b c : ℕ) : a.gcd c * b.gcd c ∣ a.gcd b * c := by
  rw [← Nat.gcd_mul_right a c b]
  apply Nat.dvd_gcd
  · exact Nat.mul_dvd_mul (Nat.gcd_dvd_left a c) (Nat.gcd_dvd_right b c)
  · rw [Nat.mul_comm b c]
    exact Nat.mul_dvd_mul (Nat.gcd_dvd_right a c) (Nat.gcd_dvd_left b c)

private theorem reduced_max_triangle {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    max a b / a.gcd b ≤ (max a c / a.gcd c) * (max b c / b.gcd c) := by
  have hg : a.gcd c * b.gcd c ≤ a.gcd b * c :=
    Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left b ha) hc) (gcd_prod_dvd a b c)
  rw [Nat.div_mul_div_comm (gcd_dvd_max a c) (gcd_dvd_max b c)]
  apply (Nat.le_div_iff_mul_le (Nat.mul_pos (Nat.gcd_pos_of_pos_left c ha)
    (Nat.gcd_pos_of_pos_left c hb))).2
  calc
    max a b / a.gcd b * (a.gcd c * b.gcd c) ≤ max a b / a.gcd b * (a.gcd b * c) :=
      Nat.mul_le_mul_left _ hg
    _ = max a b * c := by rw [← Nat.mul_assoc, Nat.div_mul_cancel (gcd_dvd_max a b)]
    _ ≤ max a c * max b c := by
      rw [max_mul]
      apply max_le
      · exact Nat.mul_le_mul (le_max_left a c) (le_max_right b c)
      · rw [Nat.mul_comm b c]
        exact Nat.mul_le_mul (le_max_right a c) (le_max_left b c)

theorem ht_triangle {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ht a b ≤ ht a c + ht b c := by
  have hpos {x y : ℕ} (hx : 0 < x) : 0 < ((max x y / x.gcd y : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.div_pos ((Nat.gcd_le_left y hx).trans (le_max_left x y))
      (Nat.gcd_pos_of_pos_left y hx))
  unfold ht
  rw [← Real.log_mul (hpos (y := c) ha).ne' (hpos (y := c) hb).ne']
  exact Real.log_le_log (hpos ha) (by exact_mod_cast reduced_max_triangle ha hb hc)

theorem log_two_le_ht {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    Real.log 2 ≤ ht a b := by
  have h : 2 ≤ max a b / a.gcd b := by
    apply (Nat.lt_div_iff_mul_lt' (gcd_dvd_max a b) 1).2
    rw [Nat.mul_one]
    have := Nat.gcd_le_left b ha
    have := Nat.gcd_le_right a hb
    omega
  unfold ht
  exact Real.log_le_log (by norm_num) (by exact_mod_cast h)

theorem ht_self {a : ℕ} (ha : 0 < a) : ht a a = 0 := by
  simp [ht, Nat.div_self ha]

end E126
