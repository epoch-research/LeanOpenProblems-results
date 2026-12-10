import Mathlib

/-! # Induction on rational slopes in `[0, 1)` -/

namespace TuranLift

/-- Starting at zero, the steps `β ↦ 1 / (h + 2 - β)` reach every rational in `[0, 1)`. -/
theorem slope_induction (P : ℚ → Prop) (base : P 0)
    (step : ∀ β, 0 ≤ β → β < 1 → P β → ∀ h : ℕ, P (1 / ((h : ℚ) + 2 - β))) :
    ∀ β : ℚ, 0 ≤ β → β < 1 → P β := by
  -- Fractions need not be reduced: only their denominator matters for termination.
  have fractions (v : ℕ) : ∀ u : ℕ, u < v → P ((u : ℚ) / v) := by
    induction v using Nat.strong_induction_on with
    | h v ih =>
      intro u huv
      rcases Nat.eq_zero_or_pos u with rfl | hu
      · simpa using base
      -- Ceiling division gives `v ≤ m*u < v+u`, so `w/u` is a valid predecessor.
      let m := (v + u - 1) / u
      have hm : 2 ≤ m := (Nat.le_div_iff_mul_le hu).2 (by omega)
      have cover : v ≤ m * u := by
        have := (Nat.div_le_iff_le_mul hu).1 (show (v + u - 1) / u ≤ m from le_rfl)
        omega
      let w := m * u - v
      have hw : w < u := by
        have upper : m * u ≤ v + u - 1 := Nat.div_mul_le_self _ _
        dsimp only [w]
        omega
      have huq : 0 < (u : ℚ) := by exact_mod_cast hu
      have recover : ((m - 2 : ℕ) : ℚ) + 2 - (w : ℚ) / u = (v : ℚ) / u := by
        simp [w, Nat.cast_sub hm, Nat.cast_sub cover, sub_div, huq.ne']
      have hstep := step ((w : ℚ) / u) (by positivity)
        ((div_lt_one huq).2 (by exact_mod_cast hw)) (ih u huv w hw) (m - 2)
      simpa only [recover, one_div_div] using hstep
  intro β hβ₀ hβ₁
  have hn := Int.toNat_of_nonneg (Rat.num_nonneg.mpr hβ₀)
  have hnd := Rat.num_lt_denom_iff.mpr hβ₁
  have huv : β.num.toNat < β.den := by omega
  have hcast : (β.num.toNat : ℚ) = β.num := by rw [← Int.cast_natCast, hn]
  simpa only [hcast, Rat.num_div_den] using fractions β.den β.num.toNat huv

end TuranLift

export TuranLift (slope_induction)
