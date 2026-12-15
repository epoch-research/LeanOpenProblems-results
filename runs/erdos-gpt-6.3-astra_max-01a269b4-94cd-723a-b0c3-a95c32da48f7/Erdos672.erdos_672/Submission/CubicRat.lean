import Submission.ThreeCubes
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp

/-! Integral coordinates on a Mordell curve and a weighted height. -/

namespace Erdos672.Cubic

variable {x y t : ℚ} {A B X Y D : ℤ}

theorem reduced (x : ℚ) : IsCoprime x.num (x.den : ℤ) := by
  rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs_gcd_natAbs]
  exact x.reduced

theorem reduce_frac (h : x = (A:ℚ) / B) (hb : 0 < B) (hc : IsCoprime A B) :
    x.num = A ∧ (x.den:ℤ) = B := by
  rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs_gcd_natAbs] at hc
  rw [h]
  exact ⟨Rat.num_div_eq_of_coprime hb hc, Rat.den_div_eq_of_coprime hb hc⟩

theorem den_shift (x : ℚ) (b : ℤ) : (x+b).den = x.den := by
  have he : x+b = (↑(x.num + b * (x.den:ℤ)) : ℚ) / ↑(x.den:ℤ) := by
    push_cast
    rw [add_div, Rat.num_div_den]
    have : (x.den:ℚ) ≠ 0 := by positivity
    field_simp
  have hx : IsCoprime (x.num + b * (x.den:ℤ)) x.den := by simpa using reduced x
  exact_mod_cast (reduce_frac he (by positivity) hx).2

structure Rep (b : ℤ) (x y : ℚ) (X Y D : ℤ) : Prop where
  pos : 0 < D
  xn : x.num = X
  xd : (x.den:ℤ) = D^2
  yn : y.num = Y
  yd : (y.den:ℤ) = D^3
  eqn : Y^2 = X^3 + b*D^6

namespace Rep

variable {b : ℤ} (h : Rep b x y X Y D)

include h

theorem fx : x = (X:ℚ)/D^2 := by
  rw [← Rat.num_div_den x, h.xn]
  exact congrArg (fun t : ℚ => (X:ℚ) / t) (by exact_mod_cast h.xd)

theorem fy : y = (Y:ℚ)/D^3 := by
  rw [← Rat.num_div_den y, h.yn]
  exact congrArg (fun t : ℚ => (Y:ℚ) / t) (by exact_mod_cast h.yd)

theorem cx : IsCoprime X D := by
  apply (IsCoprime.pow_right_iff (by decide : 0 < 2)).mp
  rw [← h.xn, ← h.xd]
  exact reduced _

theorem cy : IsCoprime Y D := by
  apply (IsCoprime.pow_right_iff (by decide : 0 < 3)).mp
  rw [← h.yn, ← h.yd]
  exact reduced _

end Rep

theorem rep_exists (b : ℤ) (h : y^2 = x^3 + b) : ∃ X Y D, Rep b x y X Y D := by
  have he : y.den^2 = x.den^3 := by
    rw [← Rat.den_pow, h, den_shift, Rat.den_pow]
  have hdv : x.den ∣ y.den := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    (he.symm ▸ pow_dvd_pow x.den (by decide : 2 ≤ 3))
  obtain ⟨d, hd⟩ := hdv
  have hp : 0 < d := Nat.pos_of_mul_pos_left (hd ▸ y.den_pos)
  have hx : x.den = d^2 := by
    rw [hd, mul_pow, show x.den^3 = x.den^2 * x.den by ring] at he
    exact Nat.mul_left_cancel (Nat.pow_pos x.den_pos) he.symm
  have hy : y.den = d^3 := by rw [hd, hx]; ring
  refine ⟨x.num, y.num, d, by exact_mod_cast hp, rfl, by exact_mod_cast hx, rfl, by exact_mod_cast hy, ?_⟩
  suffices (y.num:ℚ)^2 = (x.num:ℚ)^3 + (b:ℚ)*d^6 by exact_mod_cast this
  rw [← Rat.num_div_den y, ← Rat.num_div_den x, hx, hy] at h
  push_cast at h
  have : (d:ℚ) ≠ 0 := by positivity
  field_simp at h
  linarith

/-- Three times the denominator is charged, so heights will be
strictly log-convex along the multiples of the generator. -/
def ht (x : ℚ) : ℤ := max |x.num| (3*x.den)

theorem ht_pos (x : ℚ) : 0 < ht x := lt_of_lt_of_le (by positivity : (0:ℤ) < 3*x.den) (le_max_right ..)

theorem ht_frac (he : x = (A:ℚ) / B) (hb : 0 < B) :
    ∃ c : ℤ, 0 < c ∧ c ∣ A ∧ c ∣ B ∧ max |A| (3*B) = c * ht x := by
  obtain ⟨c, ha, hb'⟩ := Rat.num_den_mk (q := x) (n := A) hb.ne' (by rw [Rat.divInt_eq_div]; exact he)
  have hp := pos_of_mul_pos_left (hb' ▸ hb) (by positivity : (0:ℤ) ≤ x.den)
  refine ⟨c, hp, ⟨_, ha⟩, ⟨_, hb'⟩, ?_⟩
  rw [ht, ha, hb', abs_mul, abs_of_pos hp, mul_max_of_nonneg _ _ hp.le]
  ring_nf

theorem ht_le (he : x = (A:ℚ) / B) (hb : 0 < B) : ht x ≤ max |A| (3*B) := by
  obtain ⟨c, hp, _, _, hm⟩ := ht_frac he hb
  rw [hm]
  nlinarith [ht_pos x, show 1 ≤ c by omega]

end Erdos672.Cubic
