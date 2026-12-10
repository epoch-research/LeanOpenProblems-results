import FormalConjecturesUtil

/-! # Reduced sum heights -/
namespace Erdos126

def q20 (a b : ℕ) : ℕ := (a+b)/a.gcd b

private theorem two_le_q20 {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : 2 ≤ q20 a b := by
  have hg : 0 < a.gcd b := Nat.gcd_pos_of_pos_left b ha
  have h1 := Nat.le_of_dvd ha (Nat.gcd_dvd_left a b)
  have h2 := Nat.le_of_dvd hb (Nat.gcd_dvd_right a b)
  apply (Nat.le_div_iff_mul_le hg).mpr; omega

private theorem q20_triangle {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) :
    q20 a c ≤ q20 a b * q20 b c := by
  have hgcd : a.gcd b * b.gcd c ∣ b * a.gcd c := by
    rw [← Nat.gcd_mul_left b a c]
    apply Nat.dvd_gcd
    · rw [mul_comm b a]
      exact Nat.mul_dvd_mul (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_left b c)
    · exact Nat.mul_dvd_mul (Nat.gcd_dvd_right a b) (Nat.gcd_dvd_right b c)
  have h1 := Nat.le_of_dvd (Nat.mul_pos hb (Nat.gcd_pos_of_pos_left c ha)) hgcd
  have hh : (a+c)*b ≤ (a+b)*(b+c) := by nlinarith
  let PP (x y : ℕ) := x.gcd y
  have he (x y : ℕ) : q20 x y * PP x y = x+y :=
    Nat.div_mul_cancel (Nat.dvd_add (Nat.gcd_dvd_left x y) (Nat.gcd_dvd_right x y))
  change PP a b * PP b c ≤ b * PP a c at h1
  apply Nat.le_of_mul_le_mul_right _ (by change 0 < PP a c; exact Nat.gcd_pos_of_pos_left c ha)
  apply Nat.le_of_mul_le_mul_right _ (by change 0 < PP a b * PP b c; apply Nat.mul_pos (Nat.gcd_pos_of_pos_left b ha) (Nat.gcd_pos_of_pos_left c hb))
  calc q20 a c * PP a c * (PP a b * PP b c) = (a+c) * (PP a b * PP b c) := by rw [he]
    _ ≤ (a+c) * (b * PP a c) := Nat.mul_le_mul_left _ h1
    _ ≤ (a+b) * (b+c) * PP a c := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hh
    _ = q20 a b * q20 b c * PP a c * (PP a b * PP b c) := by rw [← he a b, ← he b c]; ring

noncomputable def h20 (a b : ℕ) : ℝ := Real.log (q20 a b)

theorem h20_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : 0 < h20 a b :=
  Real.log_pos (by exact_mod_cast two_le_q20 ha hb)

theorem h20_triangle {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    h20 a c ≤ h20 a b + h20 c b := by
  have hp (x y : ℕ) (hx : 0 < x) (hy : 0 < y) : 0 < (q20 x y : ℝ) :=
    by exact_mod_cast (by have := two_le_q20 hx hy; omega : 0 < q20 x y)
  unfold h20
  rw [show q20 c b = q20 b c by simp [q20, Nat.add_comm c b, Nat.gcd_comm c b],
    ← Real.log_mul (hp _ _ ha hb).ne' (hp _ _ hb hc).ne']
  apply Real.log_le_log (hp _ _ ha hc)
  exact_mod_cast q20_triangle ha hb
end Erdos126
