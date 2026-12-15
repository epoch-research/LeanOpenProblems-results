import FormalConjecturesUtil

/-!
# Reduced ratios and their heights

These lemmas compare the sum, distance, and maximum of the numerator and denominator
of a reduced ratio of natural numbers. The multiplicative triangle inequality for
height is used in the cubic bound for Erdős problem #126.
-/

namespace Erdos126

/-- The numerator plus the denominator of the reduced ratio `a / b`. -/
def normSum (a b : ℕ) : ℕ := (a + b) / a.gcd b

/-- The absolute difference of the numerator and denominator of the reduced ratio. -/
def normDiff (a b : ℕ) : ℕ := a.dist b / a.gcd b

/-- The multiplicative height of the reduced ratio `a / b`. -/
def height (a b : ℕ) : ℕ := max a b / a.gcd b

private theorem gcd_dvd_add (a b : ℕ) : a.gcd b ∣ a + b :=
  Nat.dvd_add (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)

private theorem normSum_eq_add_div_gcd (a b : ℕ) :
    normSum a b = a / a.gcd b + b / a.gcd b :=
  Nat.add_div_of_dvd_right (Nat.gcd_dvd_left a b)

private theorem max_div_eq (a b d : ℕ) : max a b / d = max (a / d) (b / d) :=
  Monotone.map_max (fun _ _ h => Nat.div_le_div_right h)

theorem normSum_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : 0 < normSum a b :=
  Nat.div_pos ((Nat.gcd_le_left b ha).trans (Nat.le_add_right a b))
    (Nat.gcd_pos_of_pos_right a hb)

theorem normDiff_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) :
    0 < normDiff a b := by
  have hleft := Nat.gcd_dvd_left a b
  have hright := Nat.gcd_dvd_right a b
  rcases lt_or_gt_of_ne hne with hab | hba
  · rw [normDiff, Nat.dist_eq_sub_of_le hab.le]
    exact Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt hab) (Nat.dvd_sub hright hleft))
      (Nat.gcd_pos_of_pos_right a hb)
  · rw [normDiff, Nat.dist_eq_sub_of_le_right hba.le]
    exact Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt hba) (Nat.dvd_sub hleft hright))
      (Nat.gcd_pos_of_pos_left b ha)

theorem normSum_dvd_add (a b : ℕ) : normSum a b ∣ a + b :=
  Nat.div_dvd_of_dvd (gcd_dvd_add a b)

theorem normDiff_lt_normSum {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    normDiff a b < normSum a b := by
  rw [normDiff, normSum, Nat.div_lt_iff_lt_mul (Nat.gcd_pos_of_pos_left b ha),
    Nat.div_mul_cancel (gcd_dvd_add a b), Nat.dist]
  omega

theorem height_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : 0 < height a b :=
  Nat.div_pos ((Nat.gcd_le_left b ha).trans (le_max_left a b)) (Nat.gcd_pos_of_pos_right a hb)

theorem height_self {a : ℕ} (ha : 0 < a) : height a a = 1 := by
  simp [height, Nat.div_self ha]

theorem height_one_lt {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) :
    1 < height a b := by
  rcases lt_or_gt_of_ne hne with hab | hba
  · rw [height, max_eq_right hab.le, Nat.lt_div_iff_mul_lt' (Nat.gcd_dvd_right a b), mul_one]
    exact (Nat.gcd_le_left b ha).trans_lt hab
  · rw [height, max_eq_left hba.le, Nat.lt_div_iff_mul_lt' (Nat.gcd_dvd_left a b), mul_one]
    exact (Nat.gcd_le_right a hb).trans_lt hba

theorem height_comm (a b : ℕ) : height a b = height b a := by
  simp only [height, max_comm a b, Nat.gcd_comm a b]

private theorem height_scale_left (a b : ℕ) {d : ℕ} (hd : 0 < d) :
    height (d * a) (d * b) = height a b := by
  simp only [height, Nat.mul_max_mul_left, Nat.gcd_mul_left, Nat.mul_div_mul_left _ _ hd]

/-- The height of `a / c` is at most the product of the heights of `a / b` and `b / c`. -/
theorem height_mul_le {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    height a c ≤ height a b * height b c := by
  -- The product of the two gcds can be cancelled from `(a * b) / (b * c)`.
  let d := a.gcd b * b.gcd c
  have hd : 0 < d := Nat.mul_pos (Nat.gcd_pos_of_pos_left b ha) (Nat.gcd_pos_of_pos_right b hc)
  have hdiv : d ∣ (a * b).gcd (b * c) :=
    Nat.dvd_gcd
      (Nat.mul_dvd_mul (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_left b c))
      (Nat.mul_dvd_mul (Nat.gcd_dvd_right a b) (Nat.gcd_dvd_right b c))
  calc
    height a c = height (a * b) (b * c) := by
      rw [Nat.mul_comm a b, height_scale_left _ _ hb]
    _ ≤ max (a * b) (b * c) / d :=
      Nat.div_le_div_left
        (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (Nat.mul_pos ha hb)) hdiv) hd
    _ = max ((a / a.gcd b) * (b / b.gcd c)) ((b / a.gcd b) * (c / b.gcd c)) := by
      dsimp only [d]
      rw [max_div_eq,
        Nat.mul_div_mul_comm (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_left b c),
        Nat.mul_div_mul_comm (Nat.gcd_dvd_right a b) (Nat.gcd_dvd_right b c)]
    _ ≤ height a b * height b c := by
      simp only [height, max_div_eq]
      exact max_mul_mul_le_max_mul_max'

theorem normSum_le_twice_height (a b : ℕ) : normSum a b ≤ 2 * height a b := by
  rw [normSum_eq_add_div_gcd, height, max_div_eq, two_mul]
  exact Nat.add_le_add (le_max_left _ _) (le_max_right _ _)

theorem four_mul_height_le_normSum_sq {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    4 * height a b ≤ normSum a b ^ 2 := by
  have hleft := Nat.div_pos (Nat.gcd_le_left b ha) (Nat.gcd_pos_of_pos_left b ha)
  have hright := Nat.div_pos (Nat.gcd_le_right a hb) (Nat.gcd_pos_of_pos_right a hb)
  have hsum : height a b + 1 ≤ normSum a b := by
    rw [height, max_div_eq, normSum_eq_add_div_gcd, ← max_add_min (a / a.gcd b) (b / a.gcd b)]
    exact Nat.add_le_add_left (le_min (Nat.succ_le_of_lt hleft) (Nat.succ_le_of_lt hright)) _
  calc
    4 * height a b ≤ (height a b + 1) ^ 2 := by
      simpa only [mul_one] using four_mul_le_sq_add (height a b) 1
    _ ≤ normSum a b ^ 2 := Nat.pow_le_pow_left hsum 2

end Erdos126
