import Submission.Base

/-! Heights of reduced ratios and endpoints attaining the maximum height of a finite set. -/

namespace Erdos126

@[simp] theorem height_self {a : ℕ} (ha : 0 < a) : height a a = 1 := by
  simp [height, Nat.div_self ha]

theorem height_succ_le_redSum {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    height a b + 1 ≤ redSum a b := by
  have h₁ := Nat.div_gcd_pos_of_pos_left b ha
  have h₂ := Nat.div_gcd_pos_of_pos_right a hb
  unfold height redSum
  omega

theorem height_comm (a b : ℕ) : height a b = height b a := by
  rw [height, height, Nat.gcd_comm a b, max_comm]

private theorem height_mul_right (a c : ℕ) {d : ℕ} (hd : 0 < d) :
    height (a * d) (c * d) = height a c := by
  simp only [height, Nat.gcd_mul_right, Nat.mul_div_mul_right _ _ hd]

/-- Compose the reduced ratios for `a / b` and `b / c`. Reducing the
resulting product coordinates can only decrease their maximum. -/
theorem height_triangle {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    height a c ≤ height a b * height b c := by
  let g := a.gcd b
  let h := b.gcd c
  let u := (a / g) * (b / h)
  let v := (b / g) * (c / h)
  have hu : u * (g * h) = a * b := by
    dsimp only [u, g, h]
    rw [mul_mul_mul_comm, Nat.div_mul_cancel (Nat.gcd_dvd_left a b),
      Nat.div_mul_cancel (Nat.gcd_dvd_left b c)]
  have hv : v * (g * h) = c * b := by
    dsimp only [v, g, h]
    rw [mul_mul_mul_comm, Nat.div_mul_cancel (Nat.gcd_dvd_right a b),
      Nat.div_mul_cancel (Nat.gcd_dvd_right b c), mul_comm]
  have hgh : 0 < g * h := Nat.mul_pos (Nat.gcd_pos_of_pos_left _ ha)
    (Nat.gcd_pos_of_pos_right _ hc)
  calc
    height a c = height (a * b) (c * b) := (height_mul_right a c hb).symm
    _ = height u v := by rw [← hu, ← hv, height_mul_right u v hgh]
    _ ≤ max u v := max_le_max (Nat.div_le_self ..) (Nat.div_le_self ..)
    _ ≤ height a b * height b c := max_le
      (Nat.mul_le_mul (le_max_left ..) (le_max_left ..))
      (Nat.mul_le_mul (le_max_right ..) (le_max_right ..))

private theorem two_le_height_of_ne {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    2 ≤ height a b := by
  have h₁ := Nat.div_gcd_pos_of_pos_left b ha
  have h₂ := Nat.div_gcd_pos_of_pos_right a hb
  have hgap := redGap_pos hab
  unfold redGap Nat.dist at hgap
  unfold height
  omega

theorem far_endpoints (A : Finset ℕ) (hc : 2 ≤ A.card) (hpos : ∀ a ∈ A, 0 < a) :
    ∃ x ∈ A, ∃ z ∈ A, ∃ D : ℕ, 2 ≤ D ∧
      (∀ a ∈ A, ∀ b ∈ A, redSum a b ≤ 2 * D) ∧
      (∀ y ∈ A, ∃ e ∈ ({x, z} : Finset ℕ), D ≤ height e y ^ 2) := by
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hc
  obtain ⟨⟨x, z⟩, hxz, hmax⟩ := (A.product A).exists_max_image (fun r => height r.1 r.2)
    ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩⟩
  obtain ⟨hx, hz⟩ := Finset.mem_product.mp hxz
  have hle (a b : ℕ) (ha : a ∈ A) (hb : b ∈ A) : height a b ≤ height x z :=
    hmax (a, b) (Finset.mem_product.mpr ⟨ha, hb⟩)
  refine ⟨x, hx, z, hz, height x z, ?_, ?_, ?_⟩
  · exact (two_le_height_of_ne (hpos p hp) (hpos q hq) hpq).trans (hle p q hp hq)
  · intro a ha b hb
    have h := hle a b ha hb
    rw [two_mul]
    exact Nat.add_le_add ((le_max_left ..).trans h) ((le_max_right ..).trans h)
  · intro y hy
    have h := height_triangle (hpos x hx) (hpos y hy) (hpos z hz)
    rw [height_comm y z] at h
    rcases le_total (height x y) (height z y) with hle' | hle'
    · refine ⟨z, by simp, ?_⟩
      simpa only [pow_two] using h.trans (Nat.mul_le_mul_right _ hle')
    · refine ⟨x, by simp, ?_⟩
      simpa only [pow_two] using h.trans (Nat.mul_le_mul_left _ hle')

end Erdos126
