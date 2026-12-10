import Submission.ECore

/-! Multiplicative triangle inequality and small-ball count for projective heights. -/

namespace E126

theorem ht_comm (a b : ℕ) : ht a b = ht b a := by
  simp only [ht, Nat.gcd_comm b a, max_comm]

private theorem div_gcd_bound {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) :
    a / a.gcd c ≤ (a / a.gcd b) * (b / b.gcd c) := by
  have ha0 := Nat.gcd_pos_of_pos_left c ha
  have h1 := Nat.gcd_pos_of_pos_left b ha
  have h2 := Nat.gcd_pos_of_pos_left c hb
  have hd : a.gcd b * b.gcd c ∣ b * a.gcd c := by
    rw [← Nat.gcd_mul_left b a c]
    apply Nat.dvd_gcd
    · rw [mul_comm b a]
      exact mul_dvd_mul (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_left b c)
    · exact mul_dvd_mul (Nat.gcd_dvd_right a b) (Nat.gcd_dvd_right b c)
  have hh := Nat.le_of_dvd (Nat.mul_pos hb ha0) hd
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos h1 h2)
  calc
    (a / a.gcd c) * (a.gcd b * b.gcd c) ≤ (a / a.gcd c) * (b * a.gcd c) := Nat.mul_le_mul_left _ hh
    _ = ((a / a.gcd c) * a.gcd c) * b := by ac_rfl
    _ = a * b := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_left a c)]
    _ = ((a / a.gcd b) * a.gcd b) * ((b / b.gcd c) * b.gcd c) := by
      simp only [Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
    _ = (a / a.gcd b) * (b / b.gcd c) * (a.gcd b * b.gcd c) := by ac_rfl

theorem ht_tri {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ht a c ≤ ht a b * ht b c := by
  apply max_le
  · exact (div_gcd_bound (c := c) ha hb).trans
      (Nat.mul_le_mul (le_max_left _ _) (le_max_left _ _))
  · have h := div_gcd_bound (c := a) hc hb
    rw [Nat.gcd_comm c a, Nat.gcd_comm c b, Nat.gcd_comm b a, mul_comm] at h
    exact h.trans (Nat.mul_le_mul (le_max_right _ _) (le_max_right _ _))

theorem card_small_ht (A : Finset ℕ) (a : ℕ) (ha : 0 < a) (_hA : ∀ b∈A, 0<b)
    (hb : ∀ b∈A, ht a b ≤ 16) : A.card ≤ 289 := by
  let f (b : ℕ) := (a / a.gcd b, b / a.gcd b)
  have cardle : A.card ≤ ((Finset.range 17) ×ˢ (Finset.range 17)).card := by
    apply Finset.card_le_card_of_injOn f
    · intro b hBA
      obtain ⟨h₁, h₂⟩ := max_le_iff.mp (hb b hBA)
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp [f]; omega), Finset.mem_range.mpr (by dsimp [f]; omega)⟩
    · intro b _ c _ hbc
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj hbc
      have hg : a.gcd b = a.gcd c := by
        have heq : a / a.gcd b * a.gcd b = a / a.gcd c * a.gcd c := by
          simp only [Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
        rw [h₁] at heq
        exact Nat.mul_left_cancel (Nat.div_pos (Nat.gcd_le_left c ha) (Nat.gcd_pos_of_pos_left c ha)) heq
      calc
        b = (b / a.gcd b) * a.gcd b := (Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)).symm
        _ = (c / a.gcd c) * a.gcd c := by rw [h₂, hg]
        _ = c := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  simpa using cardle

end E126
