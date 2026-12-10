import Mathlib

/-! The inverse Euclidean recursion for the exponent increments in `[0,1)`. -/

namespace Erdos571Proof

/-- Closure under `x ↦ 1/(m+1-x)`, starting at zero, reaches every proper
nonnegative fraction. The fractions need not be in lowest terms. -/
theorem fraction_closure (P : ℝ → Prop) (hzero : P 0)
    (hstep : ∀ x : ℝ, 0 ≤ x → x < 1 → P x →
      ∀ m : ℕ, 1 ≤ m → P (1 / ((m : ℝ) + 1 - x))) :
    ∀ q p : ℕ, p < q → P ((p : ℝ) / q) := by
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro p hpq
    by_cases hp : p = 0
    · simpa [hp] using hzero
    have hp0 : 0 < p := Nat.pos_of_ne_zero hp
    have hq0 : 0 < q := lt_of_le_of_lt (Nat.zero_le _) hpq
    let m := (q - 1) / p
    have hm : 1 ≤ m := (Nat.le_div_iff_mul_le hp0).mpr (by omega)
    have hdiv := Nat.mod_add_div (q - 1) p
    rw [Nat.mul_comm p] at hdiv
    have hmod := Nat.mod_lt (q - 1) hp0
    have hlo : m * p < q := by dsimp [m]; omega
    have hhi : q ≤ (m + 1) * p := by
      dsimp [m]
      rw [Nat.add_mul, one_mul]
      omega
    let t := (m + 1) * p - q
    have hsum : (m + 1) * p = m * p + p := by ring
    have htp : t < p := by dsimp [t]; omega
    have ht : (t : ℝ) = ((m : ℝ) + 1) * p - q := by
      dsimp [t]
      rw [Nat.cast_sub hhi]
      push_cast
      ring
    have hpR : (0 : ℝ) < p := by exact_mod_cast hp0
    have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
    have hy0 : 0 ≤ (t : ℝ) / p := div_nonneg (Nat.cast_nonneg _) hpR.le
    have hy1 : (t : ℝ) / p < 1 := (div_lt_one hpR).mpr (by exact_mod_cast htp)
    have hrec := hstep ((t : ℝ) / p) hy0 hy1 (ih p hpq t htp) m hm
    have heq : 1 / ((m : ℝ) + 1 - (t : ℝ) / p) = (p : ℝ) / q := by
      rw [ht]
      field_simp [hpR.ne', hqR.ne']
      ring
    rwa [heq] at hrec

/-- Rational form of the Euclidean closure theorem. -/
theorem rational_closure (P : ℝ → Prop) (hzero : P 0)
    (hstep : ∀ x : ℝ, 0 ≤ x → x < 1 → P x →
      ∀ m : ℕ, 1 ≤ m → P (1 / ((m : ℝ) + 1 - x)))
    (β : ℚ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) : P (β : ℝ) := by
  have hn : 0 ≤ β.num := Rat.num_nonneg.mpr hβ0
  have hrepr : (β.num.toNat : ℚ) / β.den = β := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hn, Rat.num_div_den]
  have hden : (0 : ℚ) < β.den := by exact_mod_cast β.den_pos
  have hlt : β.num.toNat < β.den := by
    have := (div_lt_one hden).mp (hrepr ▸ hβ1)
    exact_mod_cast this
  have h := fraction_closure P hzero hstep β.den β.num.toNat hlt
  have heq : (β.num.toNat : ℝ) / β.den = (β : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_natCast] using
      congrArg (fun z : ℚ => (z : ℝ)) hrepr
  rwa [heq] at h

/-- The count update in the rooted construction gives precisely the required
fractional-linear update of the exponent increment. -/
theorem density_transform (a b : ℝ) (m : ℕ) (ha : 0 < a) (hb : 0 < b) :
    1 / ((m : ℝ) + 1 - (1 - a / b)) =
      1 - (a + ((m : ℝ) - 1) * b) / (a + (m : ℝ) * b) := by
  have hden : 0 < a + (m : ℝ) * b :=
    add_pos_of_pos_of_nonneg ha (mul_nonneg (Nat.cast_nonneg _) hb.le)
  have heq : (m : ℝ) + 1 - (1 - a / b) = (a + (m : ℝ) * b) / b := by
    field_simp
    ring
  rw [heq]
  field_simp
  ring

end Erdos571Proof
