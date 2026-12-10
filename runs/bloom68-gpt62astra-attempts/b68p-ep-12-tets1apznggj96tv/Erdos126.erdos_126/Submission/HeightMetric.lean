import Submission.HeightBase

/-! Bounds for the height of a reduced ratio of positive integers. -/

namespace Erdos126Aux

private theorem height_mul_gcd (x y : ℕ) : height x y * x.gcd y = max x y :=
  Nat.div_mul_cancel (max_rec' (x.gcd y ∣ ·) (Nat.gcd_dvd_left x y) (Nat.gcd_dvd_right x y))

theorem height_pos {x y : ℕ} (hx : 0 < x) (hy : 0 < y) : 0 < height x y :=
  Nat.div_pos ((Nat.gcd_le_left y hx).trans (le_max_left x y)) (Nat.gcd_pos_of_pos_right x hy)

theorem two_le_height {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) : 2 ≤ height x y := by
  by_contra! hlt
  have h₁ : height x y = 1 := by
    have := height_pos hx hy
    omega
  have hm := height_mul_gcd x y
  rw [h₁, one_mul] at hm
  have hxg := Nat.gcd_le_left y hx
  have hyg := Nat.gcd_le_right x hy
  omega

theorem height_triangle {a b x : ℕ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) :
    height a b ≤ height a x * height b x := by
  -- The product of the two gcds divides both a*x and b*x, hence their gcd.
  have hdvd : a.gcd x * b.gcd x ∣ a.gcd b * x := by
    rw [← Nat.gcd_mul_right a x b]
    apply Nat.dvd_gcd
    · exact Nat.mul_dvd_mul (Nat.gcd_dvd_left a x) (Nat.gcd_dvd_right b x)
    · rw [mul_comm b x]
      exact Nat.mul_dvd_mul (Nat.gcd_dvd_right a x) (Nat.gcd_dvd_left b x)
  have hpos : 0 < a.gcd b * x := Nat.mul_pos (Nat.gcd_pos_of_pos_left b ha) hx
  apply Nat.le_of_mul_le_mul_right ?_ hpos
  calc
    height a b * (a.gcd b * x) = max a b * x := by rw [← mul_assoc, height_mul_gcd]
    _ ≤ max a x * max b x := by
      rw [← Nat.mul_max_mul_right]
      exact max_mul_mul_le_max_mul_max x x ha.le hb.le
    _ = (height a x * height b x) * (a.gcd x * b.gcd x) := by
      rw [mul_mul_mul_comm (height a x) (height b x), height_mul_gcd, height_mul_gcd]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_of_dvd hpos hdvd)

end Erdos126Aux
