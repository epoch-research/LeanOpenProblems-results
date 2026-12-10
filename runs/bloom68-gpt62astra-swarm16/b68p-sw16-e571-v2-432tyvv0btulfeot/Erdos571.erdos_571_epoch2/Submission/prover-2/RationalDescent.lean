import FormalConjecturesUtil

/-! Every rational in `[0,1)` is obtained from zero by finitely many maps
`x ↦ 1 / (s + 1 - x)` with integral `s ≥ 1` (negative continued fractions). -/

namespace Erdos571

/-- Negative-continued-fraction induction for fractions given as naturals. -/
private lemma descendFractions (P : ℚ → Prop) (zero : P 0)
    (step : ∀ (s : ℕ), 1 ≤ s → ∀ x : ℚ, 0 ≤ x → x < 1 → P x →
      P (1 / ((s : ℚ) + 1 - x))) (a b : ℕ) (hab : a < b) : P (a / (b : ℚ)) := by
  classical
  by_cases h : a = 0
  · simpa [h] using zero
  have ha : 0 < a := by omega
  let m : ℕ := b ⌈/⌉ a
  have hceil (c : ℕ) : m ≤ c ↔ b ≤ a * c := ceilDiv_le_iff_le_mul ha
  have hba : b ≤ a*m := (hceil m).1 le_rfl
  have hm : 1 < m := lt_of_not_ge fun hm => by have := (hceil 1).1 hm; omega
  have hprev : a*(m-1) < b := lt_of_not_ge fun h' => by have := (hceil _).2 h'; omega
  let c := a*m-b
  have hprod : a*(m-1) = a*m-a := by rw [Nat.mul_sub, mul_one]
  have hca : c < a := by dsimp [c]; omega
  have ih := descendFractions P zero step c a hca
  have hq : (c : ℚ) / a < 1 := by
    rw [div_lt_one (by exact_mod_cast ha)]
    exact_mod_cast hca
  have H := step (m-1) (by omega) (c / (a : ℚ)) (by positivity) hq ih
  have hcm : (c : ℚ) = (a : ℚ) * m - b := by
    dsimp [c]; rw [Nat.cast_sub hba, Nat.cast_mul]
  have hms : ((m-1 : ℕ) : ℚ) + 1 = m := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hms, hcm] at H
  convert H using 1
  have a0 : (a:ℚ) ≠ 0 := by exact_mod_cast ha.ne'
  rw [sub_div, mul_div_cancel_left₀ _ a0, sub_sub_cancel, one_div_div]
termination_by a

/-- To prove a property of every nonnegative rational strictly less than `1`, it suffices to
establish `P 0` and closure under all the transforms `1/(s+1-x)` for `1 ≤ s`. -/
lemma negativeCF_induction (P : ℚ → Prop) (zero : P 0)
    (step : ∀ (s : ℕ), 1 ≤ s → ∀ x : ℚ, 0 ≤ x → x < 1 → P x →
      P (1 / ((s : ℚ) + 1 - x))) {x : ℚ} (hx : 0 ≤ x) (hx' : x < 1) : P x := by
  have he : (x.num.toNat : ℚ) / (x.den : ℚ) = x := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (Rat.num_nonneg.mpr hx), Rat.num_div_den]
  rw [← he]
  apply descendFractions P zero step
  have hden : (0 : ℚ) < x.den := by exact_mod_cast x.den_pos
  have := (div_lt_one hden).mp (he.trans_lt hx')
  exact_mod_cast this

end Erdos571

