import FormalConjecturesUtil

/-! # Arithmetic of the apex step on rational exponents -/

namespace Erdos571

/-- Starting at zero, the apex steps `x ↦ 1 / (j + 1 - x)` generate every
rational in `[0, 1)`. -/
theorem apex_rat_induction (P : ℚ → Prop) (hzero : P 0)
    (hstep : ∀ (x : ℚ) (j : ℕ), 0 ≤ x → x < 1 → 1 ≤ j → P x →
      P (1 / ((j : ℚ) + 1 - x))) : ∀ x : ℚ, 0 ≤ x → x < 1 → P x := by
  have frac : ∀ p q : ℕ, p < q → P ((p : ℚ) / q) := by
    intro p
    induction p using Nat.strong_induction_on with
    | h p ih =>
      intro q hpq
      rcases Nat.eq_zero_or_pos p with rfl | hp
      · simpa using hzero
      let j := (q - 1) / p
      have hj : 1 ≤ j := Nat.div_pos (by omega) hp
      have hlo : j * p ≤ q - 1 := Nat.div_mul_le_self _ _
      have hhi : q ≤ (j + 1) * p := by
        have : q - 1 < (j + 1) * p := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self j)
        omega
      let k := (j + 1) * p - q
      have hk : k < p := by dsimp [k]; rw [Nat.add_one_mul]; omega
      have hp' : 0 < (p : ℚ) := by exact_mod_cast hp
      have heq : (k : ℚ) + q = ((j : ℚ) + 1) * p := by
        exact_mod_cast Nat.sub_add_cancel hhi
      have hden : (j : ℚ) + 1 - (k : ℚ) / p = (q : ℚ) / p := by
        field_simp [hp'.ne']; linarith only [heq]
      simpa only [hden, one_div, inv_div] using hstep ((k : ℚ) / p) j
        (by positivity) ((div_lt_one hp').2 (by exact_mod_cast hk)) hj (ih k hk p hk)
  intro x hx hx₁
  have heq : (x.num.toNat : ℚ) / x.den = x := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (Rat.num_nonneg.mpr hx), x.num_div_den]
  rw [← heq] at hx₁ ⊢
  apply frac
  exact_mod_cast (div_lt_one (show 0 < (x.den : ℚ) by exact_mod_cast x.den_pos)).mp hx₁

/-- The natural counts after an apex step give exactly the transformed ratio. -/
theorem apex_ratio_step {a b j : ℕ} (hb : 0 < b) (ha : 0 < a) (_hab : a ≤ b)
    (hj : 0 < j) :
    (1 : ℚ) - ((a + (j - 1) * b : ℕ) : ℚ) / ((j * b + a : ℕ) : ℚ) =
      1 / ((j : ℚ) + 1 - (1 - (a : ℚ) / b)) := by
  push_cast [Nat.cast_sub hj]
  have hden : (j : ℚ) + 1 - (1 - (a : ℚ) / b) = ((j : ℚ) * b + a) / b := by
    field_simp; ring
  rw [hden, one_div, inv_div]
  field_simp
  ring

end Erdos571
