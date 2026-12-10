import FormalConjecturesUtil
/-! The negative continued-fraction recursion on a rational excess in `[0,1)`. -/
namespace TurEx

/-- Starting at zero, the operations `x ↦ 1/(h+2-x)` reach every nonnegative
proper fraction. In the reverse step the next denominator is the old numerator. -/
theorem fraction_induction (P : ℝ → Prop) (base : P 0)
    (step : ∀ {x}, 0 ≤ x → x < 1 → P x → ∀ h : ℕ, P (1 / ((h:ℝ)+2-x))) :
    ∀ (q p : ℕ), p < q → P ((p:ℝ)/q) := by
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro p hpq
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · simpa using base
    have hpR : (0:ℝ) < p := by exact_mod_cast hp
    let m := ⌈(q:ℝ)/p⌉₊
    have hlo : q ≤ m*p := by
      exact_mod_cast (div_le_iff₀ hpR).mp (Nat.le_ceil ((q:ℝ)/p))
    have hhi : m*p < q+p := by
      have ht := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ q/p)) hpR
      rw [add_mul, div_mul_cancel₀ _ hpR.ne', one_mul] at ht
      exact_mod_cast ht
    have htwo : 2 ≤ m := by
      by_contra! H
      have hm := Nat.mul_le_mul_right p (by omega : m ≤ 1)
      rw [Nat.one_mul] at hm
      omega
    let r := m*p-q
    have hr : r < p := by dsimp [r]; omega
    have hsmall : (r:ℝ)/p < 1 := (div_lt_one hpR).mpr (by exact_mod_cast hr)
    have hrec := step (x := (r:ℝ)/p) (by positivity) hsmall (ih p hpq r hr) (m-2)
    have hmR : ((m-2:ℕ):ℝ)+2 = m := by exact_mod_cast Nat.sub_add_cancel htwo
    have hrR : (r:ℝ)/p = m-(q:ℝ)/p := by
      rw [show r = m*p-q from rfl, Nat.cast_sub hlo, Nat.cast_mul, sub_div,
          mul_div_cancel_right₀ _ hpR.ne']
    simpa only [hmR, hrR, sub_sub_cancel, one_div_div] using hrec

/-- Variant with a rational argument and the usual rational-to-real cast. -/
theorem rational_induction (P : ℝ → Prop) (base : P 0)
    (step : ∀ {x}, 0 ≤ x → x < 1 → P x → ∀ h : ℕ, P (1 / ((h:ℝ)+2-x)))
    (x : ℚ) (h0 : 0 ≤ x) (h1 : x < 1) : P (x : ℝ) := by
  have hpos : (0:ℝ) < x.den := by exact_mod_cast x.pos
  have hrepr : (x:ℝ) = (x.num.toNat:ℝ)/x.den := by
    rw [Rat.cast_def, ← Int.cast_natCast (R := ℝ) x.num.toNat,
      Int.toNat_of_nonneg (Rat.num_nonneg.mpr h0)]
  have hlt : x.num.toNat < x.den := by
    have h : (x:ℝ) < 1 := by exact_mod_cast h1
    rw [hrepr, div_lt_one hpos] at h
    exact_mod_cast h
  rw [hrepr]
  exact fraction_induction P base step _ _ hlt
end TurEx
