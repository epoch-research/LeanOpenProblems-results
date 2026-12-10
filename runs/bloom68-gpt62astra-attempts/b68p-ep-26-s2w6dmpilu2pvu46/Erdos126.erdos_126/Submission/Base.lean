import FormalConjecturesUtil

/-! Relative sums, differences, and their local contributions. -/
namespace Erdos126

def redPlus (x y : ℕ) : ℕ := (x + y) / x.gcd y

def redMinus (x y : ℕ) : ℕ := Nat.dist x y / x.gcd y

noncomputable def cost (p x y : ℕ) : ℝ :=
  (((redPlus x y).factorization p : ℝ) - ((redMinus x y).factorization p : ℝ)) * Real.log p

noncomputable def weight (p x y : ℕ) : ℝ :=
  (((redPlus x y).factorization p - (2 : ℕ).factorization p : ℕ) : ℝ) * Real.log p

def sumPrimes (A : Finset ℕ) : Finset ℕ :=
  (∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)).primeFactors

def unitColor (p k x : ℕ) : ℕ × ZMod (p^k) :=
  (x.factorization p, ((x / p ^ x.factorization p : ℕ) : ZMod (p^k)))

def flipColor {n : ℕ} (c : ℕ × ZMod n) : ℕ × ZMod n := (c.1, -c.2)

@[simp] theorem flipColor_flipColor {n : ℕ} (c : ℕ × ZMod n) : flipColor (flipColor c) = c := by
  simp [flipColor]

theorem gcd_dvd_dist (x y : ℕ) : x.gcd y ∣ Nat.dist x y := by
  rcases le_total x y with h | h
  · rw [Nat.dist_eq_sub_of_le h]
    exact Nat.dvd_sub (Nat.gcd_dvd_right ..) (Nat.gcd_dvd_left ..)
  · rw [Nat.dist_eq_sub_of_le_right h]
    exact Nat.dvd_sub (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)

theorem gcd_dvd_add (x y : ℕ) : x.gcd y ∣ x+y := dvd_add (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)

theorem redPlus_mul_gcd (x y : ℕ) : redPlus x y * x.gcd y = x + y := Nat.div_mul_cancel (gcd_dvd_add ..)

theorem redMinus_mul_gcd (x y : ℕ) : redMinus x y * x.gcd y = Nat.dist x y := Nat.div_mul_cancel (gcd_dvd_dist ..)

theorem redPlus_pos {x y : ℕ} (hx : 0 < x) : 0 < redPlus x y := by
  have := redPlus_mul_gcd x y
  by_contra! h
  simp [Nat.eq_zero_of_le_zero h] at this
  omega

theorem redMinus_pos {x y : ℕ} (h : x ≠ y) : 0 < redMinus x y := by
  have hh := redMinus_mul_gcd x y
  have := Nat.dist_pos_of_ne h
  by_contra! h0
  simp [Nat.eq_zero_of_le_zero h0] at hh
  omega

theorem redMinus_le_redPlus (x y : ℕ) : redMinus x y ≤ redPlus x y := by
  apply Nat.div_le_div_right
  unfold Nat.dist
  omega

theorem redPlus_dvd_add (x y : ℕ) : redPlus x y ∣ x+y := ⟨_, (redPlus_mul_gcd ..).symm⟩

end Erdos126
