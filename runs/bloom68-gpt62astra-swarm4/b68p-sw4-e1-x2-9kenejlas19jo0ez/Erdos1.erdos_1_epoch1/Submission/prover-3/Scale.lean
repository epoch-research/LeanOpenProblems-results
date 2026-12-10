import Mathlib

namespace E1D

/-- A power estimate with the denominator `t` cleared. In the induction step,
`2 * d * E ≤ t` bounds the quadratic error `(2 * d * E) * E` by `t * E`. -/
private theorem pow_add_error (d E t : ℕ) (h : 2 * d * E ≤ t) :
    (t + E)^d * t ≤ (t + 2 * d * E) * t^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hd := (Nat.mul_le_mul_right E (Nat.mul_le_mul_left 2 (Nat.le_succ d))).trans h
    have hstep : (t + 2 * d * E) * (t + E) ≤ (t + 2 * (d + 1) * E) * t := by
      nlinarith only [Nat.mul_le_mul_right E hd]
    calc
      _ = ((t + E)^d * t) * (t + E) := by rw [pow_succ]; ac_rfl
      _ ≤ ((t + 2 * d * E) * t^d) * (t + E) := Nat.mul_le_mul_right _ (ih hd)
      _ = ((t + 2 * d * E) * (t + E)) * t^d := by ac_rfl
      _ ≤ ((t + 2 * (d + 1) * E) * t) * t^d := Nat.mul_le_mul_right _ hstep
      _ = _ := by rw [pow_succ]; ac_rfl

theorem exists_dyadic_scale (d E S : ℕ) :
    ∃ r : ℕ, 0 < r ∧ E ≤ 2^(r-1) ∧ S ≤ 2^(r-1) + E ∧
      (2^(r-1)+E)^d ≤ 2 * (2^(r-1))^d := by
  let n := E + S + 2 * d * E
  let t := 2^n
  have ht : E + S + 2 * d * E ≤ t := Nat.lt_two_pow_self.le
  have hd : 2 * d * E ≤ t := by omega
  refine ⟨n + 1, Nat.succ_pos _, show E ≤ t by omega, show S ≤ t + E by omega, ?_⟩
  change (t + E)^d ≤ 2 * t^d
  refine Nat.le_of_mul_le_mul_right (c := t) ?_ (by dsimp [t]; positivity)
  calc
    (t + E)^d * t ≤ (t + 2 * d * E) * t^d := pow_add_error d E t hd
    _ ≤ (t + t) * t^d := Nat.mul_le_mul_right _ (Nat.add_le_add_left hd t)
    _ = 2 * t^d * t := by ring

theorem ratio_scale (d r P : ℕ) (hr : 0 < r) :
    (2^(r-1) * (3*(2 * (2^(r-1))^d)*P)) * 2^(d+1) = 6 * P * 2^((d+1)*r) := by
  cases r with
  | zero => omega
  | succ k =>
    simp only [Nat.succ_sub_one]
    rw [Nat.mul_comm (d + 1) (k + 1), Nat.succ_mul k (d + 1),
      pow_add (2 : ℕ) (k * (d + 1)), pow_mul, pow_succ (2^k)]
    ring

end E1D
