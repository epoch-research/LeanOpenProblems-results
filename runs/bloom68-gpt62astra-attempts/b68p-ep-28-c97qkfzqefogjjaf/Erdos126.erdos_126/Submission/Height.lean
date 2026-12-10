import Submission.Defs

/-! ## Bounds for the height of a primitive pair -/

namespace Erdos126

private theorem gcd_dvd_max (a b : ℕ) : a.gcd b ∣ max a b := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]
    exact Nat.gcd_dvd_right a b
  · rw [max_eq_left h]
    exact Nat.gcd_dvd_left a b

theorem height_triangle {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    height a c ≤ height a b * height b c := by
  -- The two gcds removed on the right together divide the common factor of `b*a` and `b*c`.
  have hd : a.gcd b * b.gcd c ∣ b * a.gcd c := by
    rw [← Nat.gcd_mul_left b a c]
    apply Nat.dvd_gcd
    · rw [mul_comm b a]
      exact Nat.mul_dvd_mul (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_left b c)
    · exact Nat.mul_dvd_mul (Nat.gcd_dvd_right a b) (Nat.gcd_dvd_right b c)
  have hmax : b * max a c ≤ max a b * max b c := by
    rcases le_total a c with h | h
    · rw [max_eq_right h]
      exact Nat.mul_le_mul (le_max_right ..) (le_max_right ..)
    · rw [max_eq_left h, mul_comm b a]
      exact Nat.mul_le_mul (le_max_left ..) (le_max_left ..)
  unfold height
  rw [Nat.div_mul_div_comm (gcd_dvd_max a b) (gcd_dvd_max b c)]
  calc
    _ = b * max a c / (b * a.gcd c) := (Nat.mul_div_mul_left _ _ hb).symm
    _ ≤ b * max a c / (a.gcd b * b.gcd c) := Nat.div_le_div_left
      (Nat.le_of_dvd (Nat.mul_pos hb (Nat.gcd_pos_of_pos_left c ha)) hd)
      (Nat.mul_pos (Nat.gcd_pos_of_pos_left b ha) (Nat.gcd_pos_of_pos_right b hc))
    _ ≤ _ := Nat.div_le_div_right hmax

/-- Express all three pair quantities using the same reduced vertices. -/
private theorem reduced_pair {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ (x = y → a = b) ∧
      height a b = max x y ∧ primSum a b = x + y ∧ primDiff a b = Nat.dist x y := by
  obtain ⟨g, x, y, hg, hc, rfl, rfl⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left b ha)
  have hG : (x * g).gcd (y * g) = g := by rw [Nat.gcd_mul_right, hc.gcd_eq_one, one_mul]
  refine ⟨x, y, Nat.pos_of_mul_pos_right ha, Nat.pos_of_mul_pos_right hb,
    fun h => congrArg (· * g) h, ?_, ?_, ?_⟩
  · rw [height, hG, Nat.mul_max_mul_right, Nat.mul_div_cancel _ hg]
  · rw [primSum, hG, ← Nat.add_mul, Nat.mul_div_cancel _ hg]
  · rw [primDiff, hG, Nat.dist_mul_right, Nat.mul_div_cancel _ hg]

theorem one_lt_height {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    1 < height a b := by
  obtain ⟨x, y, hx, hy, hxy, hH, _, _⟩ := reduced_pair ha hb
  have hne := mt hxy hab
  rw [hH]
  omega

theorem sum_le_two_height {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    primSum a b ≤ 2 * height a b := by
  obtain ⟨x, y, _, _, _, hH, hP, _⟩ := reduced_pair ha hb
  rw [hP, hH]
  omega

private theorem sum_factorization_log_eq {n : ℕ} {S : Finset ℕ} (hs : n.primeFactors ⊆ S) :
    ∑ p ∈ S, (n.factorization p : ℝ) * Real.log p = Real.log n := by
  rw [Real.log_nat_eq_sum_factorization n]
  symm
  apply Finsupp.sum_of_support_subset _ hs
  simp

/-- A partial sum of the factorization formula can only underestimate the logarithm. -/
private theorem sum_factorization_log_le (n : ℕ) {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    ∑ p ∈ S, (n.factorization p : ℝ) * Real.log p ≤ Real.log n := calc
  _ ≤ ∑ p ∈ S ∪ n.primeFactors, (n.factorization p : ℝ) * Real.log p := by
    apply Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
    intro p hp _
    have hp' : p.Prime := (Finset.mem_union.mp hp).elim (hS p) Nat.prime_of_mem_primeFactors
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hp'.one_le))
  _ = _ := sum_factorization_log_eq Finset.subset_union_right

/-- Truncated subtraction of the valuations of `2` loses at most `log 2` in total. -/
private theorem log_primSum_sub_le_mass {a b : ℕ} {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (hs : (primSum a b).primeFactors ⊆ S) :
    Real.log (primSum a b) - Real.log 2 ≤ ∑ p ∈ S, mass p a b := calc
  _ ≤ (∑ p ∈ S, ((primSum a b).factorization p : ℝ) * Real.log p) -
      ∑ p ∈ S, ((2 : ℕ).factorization p : ℝ) * Real.log p := by
    rw [sum_factorization_log_eq hs]
    exact sub_le_sub_left (sum_factorization_log_le 2 hS) _
  _ ≤ _ := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro p hp
    rw [mass, ← sub_mul]
    apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by exact_mod_cast (hS p hp).one_le))
    rw [sub_le_iff_le_add]
    exact_mod_cast (le_tsub_add (b := (primSum a b).factorization p) (a := (2 : ℕ).factorization p))

private theorem log_le_three_mul_sub_log_two {n : ℕ} (hn : 3 ≤ n) :
    Real.log n ≤ 3 * (Real.log n - Real.log 2) := by
  have hp : (2 : ℝ) ^ 3 ≤ (n : ℝ) ^ 2 := calc
    _ ≤ (3 : ℝ) ^ 2 := by norm_num
    _ ≤ _ := by gcongr; exact_mod_cast hn
  have h := Real.log_le_log (by norm_num) hp
  simp only [Real.log_pow, Nat.cast_ofNat] at h
  linarith only [h]

theorem log_height_le_mass {a b : ℕ} {S : Finset ℕ} (ha : 0 < a) (hb : 0 < b)
    (hS : ∀ p ∈ S, p.Prime) (hs : a ≠ b → (primSum a b).primeFactors ⊆ S) :
    Real.log (height a b) ≤ 3 * ∑ p ∈ S, mass p a b := by
  rcases eq_or_ne a b with rfl | hab
  · simp [height, mass, primSum, ← two_mul, Nat.div_self ha, Nat.mul_div_cancel _ ha]
  · have hH := one_lt_height ha hb hab
    have hHP : height a b < primSum a b := by
      obtain ⟨x, y, hx, hy, _, hmax, hsum, _⟩ := reduced_pair ha hb
      omega
    calc
      Real.log (height a b) ≤ Real.log (primSum a b) :=
        Real.log_le_log (by exact_mod_cast (lt_trans Nat.zero_lt_one hH)) (by exact_mod_cast hHP.le)
      _ ≤ 3 * (Real.log (primSum a b) - Real.log 2) := log_le_three_mul_sub_log_two (by omega)
      _ ≤ _ := mul_le_mul_of_nonneg_left (log_primSum_sub_le_mass hS (hs hab)) (by norm_num)

theorem score_sum_nonneg {a b : ℕ} {S : Finset ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (hS : ∀ p ∈ S, p.Prime) (hs : (primSum a b).primeFactors ⊆ S) :
    0 ≤ ∑ p ∈ S, score p a b := by
  obtain ⟨x, y, _, _, hxy, _, hP, hQ⟩ := reduced_pair ha hb
  have hpos : 0 < primDiff a b := hQ ▸ Nat.dist_pos_of_ne (mt hxy hab)
  have hle : primDiff a b ≤ primSum a b := by rw [hQ, hP, Nat.dist]; omega
  have hlog : Real.log (primDiff a b) ≤ Real.log (primSum a b) :=
    Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hle)
  simp only [score, sub_mul, Finset.sum_sub_distrib, sum_factorization_log_eq hs]
  exact sub_nonneg.mpr ((sum_factorization_log_le (primDiff a b) hS).trans hlog)

end Erdos126
