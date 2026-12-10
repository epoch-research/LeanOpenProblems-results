import FormalConjecturesUtil

/-! Two-adic obstruction and growth under duplication for the positive cubic.
These are partial descent lemmas, not a resolution of the original conjecture. -/

namespace Erdos672.CubicDescent

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private lemma odd_cubic_not_square (n e : ℤ) (hn : n % 2 = 1) (he : e % 2 = 1) :
    ¬ IsSquare (n * e * (n ^ 2 + 9 * n * e + 27 * e ^ 2)) := by
  have hn8 : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by omega
  have he8 : e % 8 = 1 ∨ e % 8 = 3 ∨ e % 8 = 5 ∨ e % 8 = 7 := by omega
  have hm : (n * e * (n ^ 2 + 9 * n * e + 27 * e ^ 2)) % 8 = 5 := by
    rcases hn8 with hn8 | hn8 | hn8 | hn8 <;>
      rcases he8 with he8 | he8 | he8 | he8 <;>
      norm_num [Int.add_emod, Int.mul_emod, pow_two, hn8, he8]
  rintro ⟨w, hw⟩
  rw [hw, Int.mul_emod] at hm
  have := Int.emod_nonneg w (by norm_num : (8 : ℤ) ≠ 0)
  have := Int.emod_lt_of_pos w (by norm_num : (0 : ℤ) < 8)
  interval_cases hw8 : w % 8 <;> norm_num [hw8] at hm

/-- A nonzero point on the positive cubic cannot have a two-adic unit as its
first coordinate. The obstruction is an integral square congruent to 5 mod 8. -/
theorem padicValRat_two_ne_zero (u v : ℚ) (hu : u ≠ 0)
    (h : v ^ 2 = u * (u ^ 2 + 9 * u + 27)) : padicValRat 2 u ≠ 0 := by
  intro ht
  have hv : padicValNat 2 u.num.natAbs = padicValNat 2 u.den := by
    dsimp [padicValRat, padicValInt] at ht
    omega
  have hn0 : u.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hu)
  have hnd : ¬ 2 ∣ u.num.natAbs := by
    intro hn
    have hd : 2 ∣ u.den := (dvd_iff_padicValNat_ne_zero u.den_ne_zero).mpr (by
      rw [← hv]
      exact (dvd_iff_padicValNat_ne_zero hn0).mp hn)
    have := Nat.eq_one_of_dvd_coprimes u.reduced hn hd
    norm_num at this
  have hdd : ¬ 2 ∣ u.den := by
    intro hd
    have := (dvd_iff_padicValNat_ne_zero u.den_ne_zero).mp hd
    rw [← hv, padicValNat.eq_zero_of_not_dvd hnd] at this
    exact this rfl
  have hnodd : u.num % 2 = 1 := by
    have hn : ¬ (2 : ℤ) ∣ u.num := fun hn => hnd ((Int.natCast_dvd (m := 2)).mp hn)
    simp only [Int.dvd_iff_emod_eq_zero] at hn
    omega
  have heodd : (u.den : ℤ) % 2 = 1 := by
    have hd : ¬ (2 : ℤ) ∣ (u.den : ℤ) := by exact_mod_cast hdd
    simp only [Int.dvd_iff_emod_eq_zero] at hd
    omega
  let n : ℤ := u.num
  let e : ℤ := u.den
  have hn : (n : ℚ) = u * e := by
    dsimp [n, e]
    exact (div_eq_iff (by exact_mod_cast u.den_ne_zero)).mp u.num_div_den
  have hQ : (v * (e : ℚ) ^ 2) ^ 2 =
      ((n * e * (n ^ 2 + 9 * n * e + 27 * e ^ 2) : ℤ) : ℚ) := by
    push_cast
    rw [hn]
    linear_combination (e : ℚ) ^ 4 * h
  have hs : IsSquare ((n * e * (n ^ 2 + 9 * n * e + 27 * e ^ 2) : ℤ) : ℚ) :=
    ⟨v * (e : ℚ) ^ 2, by simpa [pow_two] using hQ.symm⟩
  exact odd_cubic_not_square n e hnodd heodd (Rat.isSquare_intCast_iff.mp hs)

/-- The quadratic factor has no rational zero (indeed it is everywhere positive). -/
theorem positive_quadratic (u : ℚ) : 0 < u ^ 2 + 9 * u + 27 := by
  nlinarith [sq_nonneg (2 * u + 9)]

/-- The first-coordinate duplication expression. -/
def duplication (u : ℚ) : ℚ := (u ^ 2 - 27) ^ 2 / (4 * u * (u ^ 2 + 9 * u + 27))

private lemma val_nine : padicValRat 2 9 = 0 := by
  norm_num [padicValRat, padicValInt, padicValNat.eq_zero_iff]

private lemma val_twenty_seven : padicValRat 2 27 = 0 := by
  norm_num [padicValRat, padicValInt, padicValNat.eq_zero_iff]

private lemma val_four : padicValRat 2 4 = 2 := by
  have h := padicValRat.pow (p := 2) (2 : ℚ) (k := 2)
  have h2 : padicValRat 2 (2 : ℚ) = 1 := padicValRat.self (by decide)
  norm_num [h2] at h
  exact h

private lemma add_ne_zero_of_val_ne {a b : ℚ}
    (h : padicValRat 2 a ≠ padicValRat 2 b) : a + b ≠ 0 := by
  intro hab
  apply h
  rw [eq_neg_of_add_eq_zero_left hab, padicValRat.neg]

/-- The potential zero numerator of duplication is excluded by the valuation. -/
theorem square_ne_twenty_seven (u : ℚ) (ht : padicValRat 2 u ≠ 0) : u ^ 2 ≠ 27 := by
  intro h
  have hv := congrArg (padicValRat 2) h
  rw [padicValRat.pow, val_twenty_seven] at hv
  norm_num at hv
  omega

private lemma duplication_factor_valuations (u : ℚ) (hu : u ≠ 0)
    (ht : padicValRat 2 u ≠ 0) :
    padicValRat 2 (u ^ 2 - 27) = min (2 * padicValRat 2 u) 0 ∧
    padicValRat 2 (u ^ 2 + 9 * u + 27) = min (2 * padicValRat 2 u) 0 := by
  have hpow : padicValRat 2 (u ^ 2) = 2 * padicValRat 2 u := by simp
  have h9 : padicValRat 2 (9 * u) = padicValRat 2 u := by
    rw [padicValRat.mul (by norm_num) hu, val_nine, zero_add]
  have hinner : 9 * u + 27 ≠ 0 := add_ne_zero_of_val_ne (by
    rw [h9, val_twenty_seven]; exact ht)
  have hvinner : padicValRat 2 (9 * u + 27) = min (padicValRat 2 u) 0 := by
    rw [padicValRat.add_eq_min hinner (mul_ne_zero (by norm_num) hu) (by norm_num)
      (by rw [h9, val_twenty_seven]; exact ht), h9, val_twenty_seven]
  constructor
  · have hs : u ^ 2 + -(27 : ℚ) ≠ 0 := by
      simpa [sub_eq_add_neg] using sub_ne_zero.mpr (square_ne_twenty_seven u ht)
    rw [sub_eq_add_neg, padicValRat.add_eq_min hs (pow_ne_zero 2 hu) (by norm_num)
      (by rw [hpow, padicValRat.neg, val_twenty_seven]; omega),
      hpow, padicValRat.neg, val_twenty_seven]
  · have hs : u ^ 2 + (9 * u + 27) ≠ 0 := by
      simpa [add_assoc] using (positive_quadratic u).ne'
    rw [add_assoc, padicValRat.add_eq_min hs (pow_ne_zero 2 hu) hinner
      (by rw [hpow, hvinner]; omega), hpow, hvinner]
    omega

/-- An exact valuation formula, requiring only a nonzero input valuation. -/
theorem duplication_valuation (u : ℚ) (hu : u ≠ 0) (ht : padicValRat 2 u ≠ 0) :
    padicValRat 2 (duplication u) = min (2 * padicValRat 2 u) 0 - padicValRat 2 u - 2 := by
  obtain ⟨hs, hq⟩ := duplication_factor_valuations u hu ht
  have hn : u ^ 2 - 27 ≠ 0 := sub_ne_zero.mpr (square_ne_twenty_seven u ht)
  have hd : u ^ 2 + 9 * u + 27 ≠ 0 := (positive_quadratic u).ne'
  rw [duplication, padicValRat.div (pow_ne_zero 2 hn)
    (mul_ne_zero (mul_ne_zero (by norm_num) hu) hd), padicValRat.pow,
    padicValRat.mul (mul_ne_zero (by norm_num) hu) hd,
    padicValRat.mul (by norm_num) hu, val_four, hs, hq]
  ring

/-- Positive input valuation changes sign and decreases by two. -/
theorem duplication_valuation_of_pos (u : ℚ) (hu : u ≠ 0) (ht : 0 < padicValRat 2 u) :
    padicValRat 2 (duplication u) = -padicValRat 2 u - 2 := by
  rw [duplication_valuation u hu (ne_of_gt ht), min_eq_right (by omega)]
  omega

/-- Negative input valuation decreases by two. -/
theorem duplication_valuation_of_neg (u : ℚ) (hu : u ≠ 0) (ht : padicValRat 2 u < 0) :
    padicValRat 2 (duplication u) = padicValRat 2 u - 2 := by
  rw [duplication_valuation u hu (ne_of_lt ht), min_eq_left (by omega)]
  omega

/-- Duplication increases the absolute two-adic valuation by exactly two. -/
theorem duplication_natAbs (u v : ℚ) (hu : u ≠ 0)
    (h : v ^ 2 = u * (u ^ 2 + 9 * u + 27)) :
    (padicValRat 2 (duplication u)).natAbs = (padicValRat 2 u).natAbs + 2 := by
  have ht := padicValRat_two_ne_zero u v hu h
  rcases lt_or_gt_of_ne ht with ht | ht
  · rw [duplication_valuation_of_neg u hu ht]
    omega
  · rw [duplication_valuation_of_pos u hu ht]
    omega

/-- The complementary coordinate preserves the absolute two-adic valuation. -/
theorem valuation_twenty_seven_div (u : ℚ) (hu : u ≠ 0) :
    padicValRat 2 (27 / u) = -padicValRat 2 u := by
  rw [padicValRat.div (by norm_num) hu, val_twenty_seven, zero_sub]

end Erdos672.CubicDescent

