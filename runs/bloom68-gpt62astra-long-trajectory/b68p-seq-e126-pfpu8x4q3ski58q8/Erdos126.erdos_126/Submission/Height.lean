import Submission.PairDefs

/-! # Heights of reduced quotients

We compare the heights before taking logarithms, by multiplying out the
exact natural-number quotients in `pairHeight` and `pairNum`.
-/

namespace Erdos126

private lemma pairHeight_mul_gcd (x y : ℕ) :
    pairHeight x y * Nat.gcd x y = max x y := by
  unfold pairHeight
  apply Nat.div_mul_cancel
  rcases le_total x y with h | h
  · rw [max_eq_right h]
    exact Nat.gcd_dvd_right x y
  · rw [max_eq_left h]
    exact Nat.gcd_dvd_left x y

private lemma pairHeight_pos {x y : ℕ} (hx : 0 < x) : 0 < pairHeight x y :=
  Nat.div_pos ((Nat.gcd_le_left y hx).trans (le_max_left x y)) (Nat.gcd_pos_of_pos_left y hx)

theorem logHeight_comm (x y : ℕ) : logHeight x y = logHeight y x := by
  simp only [logHeight, pairHeight, max_comm x y, Nat.gcd_comm x y]

theorem logHeight_self {x : ℕ} (hx : 0 < x) : logHeight x x = 0 := by
  simp [logHeight, pairHeight, Nat.div_self hx]

theorem logHeight_two_le {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) :
    Real.log 2 ≤ logHeight x y := by
  have h : 1 * Nat.gcd x y < pairHeight x y * Nat.gcd x y := by
    rw [one_mul, pairHeight_mul_gcd]
    have hx' := Nat.gcd_le_left y hx
    have hy' := Nat.gcd_le_right x hy
    omega
  have htwo : 2 ≤ pairHeight x y := Nat.lt_of_mul_lt_mul_right h
  exact Real.log_le_log (by norm_num) (by exact_mod_cast htwo)

/-- The product of the intermediate gcds divides both `x * z` and `z * y`,
so it is at most `gcd x y * z`. -/
private lemma pairHeight_tri {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    pairHeight x y ≤ pairHeight x z * pairHeight z y := by
  have hg : Nat.gcd x z * Nat.gcd z y ≤ Nat.gcd x y * z := by
    apply Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left y hx) hz)
    rw [← Nat.gcd_mul_right x z y]
    apply Nat.dvd_gcd
    · exact Nat.mul_dvd_mul (Nat.gcd_dvd_left x z) (Nat.gcd_dvd_left z y)
    · rw [Nat.mul_comm y z]
      exact Nat.mul_dvd_mul (Nat.gcd_dvd_right x z) (Nat.gcd_dvd_right z y)
  apply Nat.le_of_mul_le_mul_right _
    (Nat.mul_pos (Nat.gcd_pos_of_pos_left z hx) (Nat.gcd_pos_of_pos_right z hy))
  calc
    pairHeight x y * (Nat.gcd x z * Nat.gcd z y)
        ≤ pairHeight x y * (Nat.gcd x y * z) := Nat.mul_le_mul_left _ hg
    _ = max x y * z := by rw [← Nat.mul_assoc, pairHeight_mul_gcd]
    _ = max (x * z) (z * y) := by rw [Nat.mul_comm z y, max_mul_mul_right]
    _ ≤ max x z * max z y := max_mul_mul_le_max_mul_max'
    _ = (pairHeight x z * pairHeight z y) * (Nat.gcd x z * Nat.gcd z y) := by
      rw [← pairHeight_mul_gcd x z, ← pairHeight_mul_gcd z y]
      ac_rfl

theorem logHeight_tri {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    logHeight x y ≤ logHeight x z + logHeight z y := by
  have hpos (a b : ℕ) (ha : 0 < a) : 0 < (pairHeight a b : ℝ) := by
    exact_mod_cast pairHeight_pos (y := b) ha
  unfold logHeight
  rw [← Real.log_mul (hpos x z hx).ne' (hpos z y hz).ne']
  apply Real.log_le_log (hpos x y hx)
  exact_mod_cast pairHeight_tri hx hy hz

/-- Passing from the pair to its sum and distance can add at most a factor
of two to the common divisor. -/
private lemma sum_dist_gcd_bounds (x y : ℕ) :
    Nat.gcd x y ∣ Nat.gcd (x + y) (Nat.dist x y) ∧
      Nat.gcd (x + y) (Nat.dist x y) ∣ 2 * Nat.gcd x y := by
  wlog h : x ≤ y generalizing x y
  · simpa only [Nat.add_comm y x, Nat.dist_comm y x, Nat.gcd_comm y x] using
      this y x (by omega)
  rw [Nat.dist_eq_sub_of_le h]
  constructor
  · have hx := Nat.gcd_dvd_left x y
    have hy := Nat.gcd_dvd_right x y
    exact Nat.dvd_gcd (Nat.dvd_add hx hy) (Nat.dvd_sub hy hx)
  · have hs := Nat.gcd_dvd_left (x + y) (y - x)
    have hd := Nat.gcd_dvd_right (x + y) (y - x)
    rw [← Nat.gcd_mul_left 2 x y]
    apply Nat.dvd_gcd
    · simpa only [show x + y - (y - x) = 2 * x by omega] using Nat.dvd_sub hs hd
    · simpa only [show x + y + (y - x) = 2 * y by omega] using Nat.dvd_add hs hd

private lemma pairNum_bounds {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) :
    pairHeight x y + 1 ≤ 2 * pairNum x y ∧ pairNum x y ≤ 2 * pairHeight x y := by
  let g := Nat.gcd x y
  let d := Nat.gcd (x + y) (Nat.dist x y)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left y hx
  have hd : 0 < d := Nat.gcd_pos_of_pos_right _ (Nat.dist_pos_of_ne hxy)
  obtain ⟨h₁, h₂⟩ := sum_dist_gcd_bounds x y
  have hgd : g ≤ d := Nat.le_of_dvd hd h₁
  have hdg : d ≤ 2 * g := Nat.le_of_dvd (by omega) h₂
  have hH : pairHeight x y * g = max x y := pairHeight_mul_gcd x y
  have hP : pairNum x y * d = x + y := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  constructor
  · apply Nat.le_of_mul_le_mul_right _ hg
    calc
      (pairHeight x y + 1) * g = max x y + g := by rw [add_mul, one_mul, hH]
      _ ≤ x + y := by
        have hx' : g ≤ x := Nat.gcd_le_left y hx
        have hy' : g ≤ y := Nat.gcd_le_right x hy
        omega
      _ = pairNum x y * d := hP.symm
      _ ≤ pairNum x y * (2 * g) := Nat.mul_le_mul_left _ hdg
      _ = (2 * pairNum x y) * g := by ac_rfl
  · apply Nat.le_of_mul_le_mul_right _ hg
    calc
      pairNum x y * g ≤ pairNum x y * d := Nat.mul_le_mul_left _ hgd
      _ = x + y := hP
      _ ≤ 2 * max x y := by omega
      _ = (2 * pairHeight x y) * g := by rw [Nat.mul_assoc, hH]

theorem height_num_lower {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) :
    logHeight x y ≤ 2 * Real.log (pairNum x y : ℝ) := by
  have hlo : (pairHeight x y : ℝ) + 1 ≤ 2 * (pairNum x y : ℝ) := by
    exact_mod_cast (pairNum_bounds hx hy hxy).1
  have hsq : (pairHeight x y : ℝ) ≤ (pairNum x y : ℝ) ^ 2 := by
    nlinarith [sq_nonneg ((pairNum x y : ℝ) - 1)]
  calc
    logHeight x y ≤ Real.log ((pairNum x y : ℝ) ^ 2) :=
      Real.log_le_log (by exact_mod_cast pairHeight_pos (y := y) hx) hsq
    _ = _ := by simp [Real.log_pow]

theorem height_num_upper {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) :
    Real.log (pairNum x y : ℝ) ≤ Real.log 2 + logHeight x y := by
  obtain ⟨hlo, hhi⟩ := pairNum_bounds hx hy hxy
  have hP : 0 < pairNum x y := by omega
  have hH : 0 < (pairHeight x y : ℝ) := by exact_mod_cast pairHeight_pos (y := y) hx
  unfold logHeight
  rw [← Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hH.ne']
  exact Real.log_le_log (by exact_mod_cast hP) (by exact_mod_cast hhi)

end Erdos126
