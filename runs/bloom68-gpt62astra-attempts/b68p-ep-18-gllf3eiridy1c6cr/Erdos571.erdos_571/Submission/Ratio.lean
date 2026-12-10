import Mathlib

/-! # Generation of rational excesses in `[0, 1)` -/

namespace E571

/-- The precursor `s / p` of `p / q` has a strictly smaller numerator.
The equation says that `(l + 2) - s / p = q / p` after clearing denominators. -/
private theorem excess_precursor (p q : ℕ) (hp : 0 < p) (hpq : p < q) :
    ∃ l s : ℕ, s < p ∧ (l + 2) * p = q + s := by
  let k := q / p
  let h := q % p
  have hq : k * p + h = q := Nat.div_add_mod' q p
  have hk : 1 ≤ k := Nat.div_pos hpq.le hp
  have hh : h < p := Nat.mod_lt q hp
  by_cases hz : h = 0
  · have hk₂ : 2 ≤ k := by
      by_contra! hsmall
      have hk₁ : k = 1 := by omega
      exact hpq.ne (by simpa [hk₁, hz] using hq)
    refine ⟨k - 2, 0, hp, ?_⟩
    rw [Nat.sub_add_cancel hk₂, Nat.add_zero]
    simpa [hz] using hq
  · refine ⟨k - 1, p - h, by omega, ?_⟩
    rw [show k - 1 + 2 = k + 1 by omega, Nat.add_mul, Nat.one_mul]
    omega

/-- Starting at zero and taking the allowed steps generates every rational excess in `[0, 1)`. -/
theorem all_excess (P : ℝ → Prop) (base : P 0)
    (step : ∀ (l : ℕ) (β : ℝ), 0 ≤ β → β < 1 → P β → P (1 / ((l : ℝ) + 2 - β)))
    (r : ℚ) (hr : 0 ≤ r) (hr' : r < 1) : P (r : ℝ) := by
  have gen (p q : ℕ) (hpq : p < q) : P ((p : ℝ) / q) := by
    induction p using Nat.strong_induction_on generalizing q with
    | h p ih =>
      by_cases hp : p = 0
      · simpa [hp] using base
      obtain ⟨l, s, hs, he⟩ := excess_precursor p q (Nat.pos_of_ne_zero hp) hpq
      have hpR : 0 < (p : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hp
      have hβ : (s : ℝ) / p < 1 := (div_lt_one hpR).2 (by exact_mod_cast hs)
      have heR : ((l : ℝ) + 2) * p = (q : ℝ) + s := by exact_mod_cast he
      have hden : (l : ℝ) + 2 - (s : ℝ) / p = (q : ℝ) / p := by
        apply (eq_div_iff_mul_eq hpR.ne').2
        rw [sub_mul, div_mul_cancel₀ _ hpR.ne', heR, add_sub_cancel_right]
      simpa only [hden, one_div_div] using
        step l ((s : ℝ) / p) (by positivity) hβ (ih s hs p hs)
  have hn := Rat.num_nonneg.mpr hr
  have hlt := Rat.num_lt_denom_iff.mpr hr'
  have hpq : r.num.toNat < r.den := by omega
  rw [Rat.cast_def, ← Int.toNat_of_nonneg hn, Int.cast_natCast]
  exact gen _ _ hpq

/-- The update `(a, b) ↦ (a + l*b, (l+1)*b + a)` induces the excess step. -/
theorem step_ratio (a b l : ℕ) (ha : 0 < a) (hab : a ≤ b) :
    1 - ((a : ℝ) + (l : ℝ) * b) / (((l : ℝ) + 1) * b + a) =
      1 / ((l : ℝ) + 2 - (1 - (a : ℝ) / b)) := by
  have hb : (b : ℝ) ≠ 0 := by exact_mod_cast (ha.trans_le hab).ne'
  have hd : ((l : ℝ) + 1) * b + a ≠ 0 := by positivity
  have hden : (l : ℝ) + 2 - (1 - (a : ℝ) / b) = (((l : ℝ) + 1) * b + a) / b := by
    rw [add_div, mul_div_cancel_right₀ _ hb]
    ring
  rw [hden, one_div_div, one_sub_div hd]
  ring

end E571
