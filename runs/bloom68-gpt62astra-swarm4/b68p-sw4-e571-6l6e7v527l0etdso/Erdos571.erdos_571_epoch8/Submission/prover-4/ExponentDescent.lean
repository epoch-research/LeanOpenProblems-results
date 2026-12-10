import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Euclidean descent for rational exponents

Write `2 - α = a/b`, so that `β = α - 1 = (b - a)/b`. In a nondiagonal
pair, `p = b - a` is the preceding denominator: the difference between the
two counts after a step is exactly the old denominator. Take the preceding
numerator `c` to be the representative of `a` modulo `p` in `{1, …, p}`.
Then `a = c + m*p` and `b = c + (m+1)*p`. In particular `c = p` in the
exact-division case; the preceding `β` is then zero.
-/

namespace Erdos571

variable (P : ℕ → ℕ → Prop) {s : ℕ} (hs : 0 < s) (base : P s s)
    (step : ∀ u e m : ℕ, P u e → P (u + m * e) (u + (m + 1) * e))

include hs base step

/-- Starting from any positive diagonal pair, the closure realizes every ratio
`a/b` with `0 < a ≤ b`. The input counts need not be coprime. -/
theorem count_ratio_descent (a b : ℕ) (ha : 0 < a) (hab : a ≤ b) :
    ∃ u e : ℕ, 0 < u ∧ u ≤ e ∧ P u e ∧ u * b = a * e := by
  induction b using Nat.strong_induction_on generalizing a with
  | h b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact ⟨s, s, hs, le_rfl, base, Nat.mul_comm ..⟩
    let p := b - a
    have hp : 0 < p := Nat.sub_pos_of_lt hlt
    have hpb : p < b := Nat.sub_lt (ha.trans_le hab) ha
    let m := (a - 1) / p
    let c := (a - 1) % p + 1
    have hca : c + m * p = a := by
      have := Nat.mod_add_div' (a - 1) p
      dsimp only [c, m]
      omega
    have hcb : c + (m + 1) * p = b := by
      rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc, hca]
      exact Nat.add_sub_of_le hab
    obtain ⟨u, e, hu, _, hP, hratio⟩ := ih p hpb c (Nat.succ_pos _) (Nat.mod_lt _ hp)
    refine ⟨u + m * e, u + (m + 1) * e, hu.trans_le (Nat.le_add_right ..), ?_,
      step u e m hP, ?_⟩
    · rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc]
      exact Nat.le_add_right ..
    · rw [← hcb, ← hca]
      calc
        _ = (u + m * e) * (c + m * p) + m * e * p + u * p := by ring
        _ = (c + m * p) * (u + (m + 1) * e) := by rw [hratio]; ring

/-- A positive diagonal base and the count recursion suffice to realize every
rational exponent in `[1,2)` in the form `2 - u/e`. -/
theorem exponent_descent :
    ∀ α : ℚ, 1 ≤ α → α < 2 →
      ∃ u e : ℕ, 0 < u ∧ u ≤ e ∧ P u e ∧ (α : ℝ) = 2 - (u : ℝ) / (e : ℝ) := by
  intro α h₁ h₂
  let x : ℚ := 2 - α
  have hx : 0 < x := sub_pos.mpr h₂
  have hx₁ : x ≤ 1 := by dsimp only [x]; linarith
  have hn := Rat.num_pos.mpr hx
  have hd := Rat.num_le_denom_iff.mpr hx₁
  obtain ⟨u, e, hu, hue, hP, hratio⟩ :=
    count_ratio_descent P hs base step x.num.toNat x.den (by omega) (by omega)
  refine ⟨u, e, hu, hue, hP, ?_⟩
  have hfrac : (u : ℚ) / e = x := by
    rw [← Rat.num_div_den x, div_eq_div_iff ?_ ?_]
    · rw [← Int.toNat_of_nonneg hn.le, Int.cast_natCast]
      exact_mod_cast hratio
    · exact_mod_cast (hu.trans_le hue).ne'
    · exact_mod_cast x.den_ne_zero
  have : α = 2 - (u : ℚ) / e := by rw [hfrac]; dsimp only [x]; ring
  simpa using congrArg (fun y : ℚ => (y : ℝ)) this

end Erdos571
