import Submission.Reductions

/-!
# Harmonic extraction from a branch power profile

If the terms of a positive arithmetic progression, divided by their distances from a
fixed pivot, are rational powers, then the reciprocal distances `6, 3, 2` extract three
powers in arithmetic progression. This is a conditional reduction, not an assertion that
every perfect-power product has a branch profile.
-/

namespace Erdos672.Reduction

/-- A branch power profile of length at least twelve contains three positive powers
in nonconstant arithmetic progression. -/
theorem branch_extract_three {k r l n d : ℕ} (hk : 12 ≤ k) (hr : r < k)
    (hn : 0 < n) (hd : 0 < d)
    (hpow : ∀ i < k, i ≠ r → ∃ x : ℚ,
      (n : ℚ) + i * d = (Nat.dist i r : ℚ) * x ^ l) :
    ∃ a b c : ℚ, 0 < a ^ l ∧ a ^ l < b ^ l ∧ b ^ l < c ^ l ∧
      a ^ l + c ^ l = 2 * b ^ l := by
  have hp : (0 : ℚ) < n + r * d := by positivity
  by_cases hroom : r + 6 < k
  · obtain ⟨a, ha⟩ := hpow (r + 6) hroom (by omega)
    obtain ⟨b, hb⟩ := hpow (r + 3) (by omega) (by omega)
    obtain ⟨c, hc⟩ := hpow (r + 2) (by omega) (by omega)
    have h6 : Nat.dist (r + 6) r = 6 := by
      rw [Nat.dist_eq_sub_of_le_right (by omega)]
      omega
    have h3 : Nat.dist (r + 3) r = 3 := by
      rw [Nat.dist_eq_sub_of_le_right (by omega)]
      omega
    have h2 : Nat.dist (r + 2) r = 2 := by
      rw [Nat.dist_eq_sub_of_le_right (by omega)]
      omega
    norm_num only [h6, h3, h2, Nat.cast_add, Nat.cast_ofNat] at ha hb hc
    have hp6 : (0 : ℚ) < n + (r + 6) * d := by positivity
    refine ⟨a, b, c, ?_, ?_, ?_, ?_⟩ <;> nlinarith
  · have hr6 : 6 ≤ r := by omega
    obtain ⟨a, ha⟩ := hpow (r - 6) (by omega) (by omega)
    obtain ⟨b, hb⟩ := hpow (r - 3) (by omega) (by omega)
    obtain ⟨c, hc⟩ := hpow (r - 2) (by omega) (by omega)
    have h6 : Nat.dist (r - 6) r = 6 := by
      rw [Nat.dist_eq_sub_of_le (by omega)]
      omega
    have h3 : Nat.dist (r - 3) r = 3 := by
      rw [Nat.dist_eq_sub_of_le (by omega)]
      omega
    have h2 : Nat.dist (r - 2) r = 2 := by
      rw [Nat.dist_eq_sub_of_le (by omega)]
      omega
    have hp6 : (0 : ℚ) < n + (r - 6 : ℕ) * d := by positivity
    rw [h6, Nat.cast_sub hr6] at ha
    rw [h3, Nat.cast_sub (show 3 ≤ r by omega)] at hb
    rw [h2, Nat.cast_sub (show 2 ≤ r by omega)] at hc
    rw [Nat.cast_sub hr6] at hp6
    norm_num only [Nat.cast_ofNat] at ha hb hc hp6
    refine ⟨a, b, c, ?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- The reciprocal distances `12, 6, 4, 3` extract four positive powers in AP.
The pivot needs twelve indices on at least one side. -/
theorem branch_extract_four_of_room {k r l n d : ℕ} (hr : r < k)
    (hn : 0 < n) (hd : 0 < d) (hroom : r + 12 < k ∨ 12 ≤ r)
    (hpow : ∀ i < k, i ≠ r → ∃ x : ℚ,
      (n : ℚ) + i * d = (Nat.dist i r : ℚ) * x ^ l) :
    ∃ a b c e : ℚ, 0 < a ^ l ∧ a ^ l < b ^ l ∧ b ^ l < c ^ l ∧
      c ^ l < e ^ l ∧ a ^ l + c ^ l = 2 * b ^ l ∧
      b ^ l + e ^ l = 2 * c ^ l := by
  have hp : (0 : ℚ) < n + r * d := by positivity
  rcases hroom with hroom | hroom
  · obtain ⟨a, ha⟩ := hpow (r + 12) hroom (by omega)
    obtain ⟨b, hb⟩ := hpow (r + 6) (by omega) (by omega)
    obtain ⟨c, hc⟩ := hpow (r + 4) (by omega) (by omega)
    obtain ⟨e, he⟩ := hpow (r + 3) (by omega) (by omega)
    have h12 : Nat.dist (r + 12) r = 12 := by
      rw [Nat.dist_eq_sub_of_le_right (by omega)]
      omega
    have h6 : Nat.dist (r + 6) r = 6 := by
      rw [Nat.dist_eq_sub_of_le_right (by omega)]
      omega
    have h4 : Nat.dist (r + 4) r = 4 := by
      rw [Nat.dist_eq_sub_of_le_right (by omega)]
      omega
    have h3 : Nat.dist (r + 3) r = 3 := by
      rw [Nat.dist_eq_sub_of_le_right (by omega)]
      omega
    norm_num only [h12, h6, h4, h3, Nat.cast_add, Nat.cast_ofNat] at ha hb hc he
    have hp12 : (0 : ℚ) < n + (r + 12) * d := by positivity
    refine ⟨a, b, c, e, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith
  · obtain ⟨a, ha⟩ := hpow (r - 12) (by omega) (by omega)
    obtain ⟨b, hb⟩ := hpow (r - 6) (by omega) (by omega)
    obtain ⟨c, hc⟩ := hpow (r - 4) (by omega) (by omega)
    obtain ⟨e, he⟩ := hpow (r - 3) (by omega) (by omega)
    have h12 : Nat.dist (r - 12) r = 12 := by
      rw [Nat.dist_eq_sub_of_le (by omega)]
      omega
    have h6 : Nat.dist (r - 6) r = 6 := by
      rw [Nat.dist_eq_sub_of_le (by omega)]
      omega
    have h4 : Nat.dist (r - 4) r = 4 := by
      rw [Nat.dist_eq_sub_of_le (by omega)]
      omega
    have h3 : Nat.dist (r - 3) r = 3 := by
      rw [Nat.dist_eq_sub_of_le (by omega)]
      omega
    have hp12 : (0 : ℚ) < n + (r - 12 : ℕ) * d := by positivity
    rw [h12, Nat.cast_sub hroom] at ha
    rw [h6, Nat.cast_sub (show 6 ≤ r by omega)] at hb
    rw [h4, Nat.cast_sub (show 4 ≤ r by omega)] at hc
    rw [h3, Nat.cast_sub (show 3 ≤ r by omega)] at he
    rw [Nat.cast_sub hroom] at hp12
    norm_num only [Nat.cast_ofNat] at ha hb hc he hp12
    refine ⟨a, b, c, e, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- Every pivot has enough room for the four-term extraction once the length is 24. -/
theorem branch_extract_four {k r l n d : ℕ} (hk : 24 ≤ k) (hr : r < k)
    (hn : 0 < n) (hd : 0 < d)
    (hpow : ∀ i < k, i ≠ r → ∃ x : ℚ,
      (n : ℚ) + i * d = (Nat.dist i r : ℚ) * x ^ l) :
    ∃ a b c e : ℚ, 0 < a ^ l ∧ a ^ l < b ^ l ∧ b ^ l < c ^ l ∧
      c ^ l < e ^ l ∧ a ^ l + c ^ l = 2 * b ^ l ∧
      b ^ l + e ^ l = 2 * c ^ l :=
  branch_extract_four_of_room hr hn hd (by omega) hpow

end Erdos672.Reduction
