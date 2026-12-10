import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! Rearranging the light-path window inequality. -/

namespace Erdos571

/-- Bounding the original average degree after the finite count in a light path window. -/
lemma pow_bound (s : ℕ) (_hs : 1 ≤ s) {d n C K x : ℝ}
    (hd : 0 < d) (hn : 0 ≤ n) (hC : 0 ≤ C) (hK : 0 ≤ K) (hx : x < 1)
    (h : d ^ (s + 2) ≤ C * n * (K*d) ^ (1 + x)) :
    d ≤ (C * K ^ (1+x)) ^ (1 / ((s : ℝ) + 1 - x)) * n ^ (1 / ((s : ℝ) + 1 - x)) := by
  let y : ℝ := (s : ℝ) + 1 - x
  have hy : 0 < y := by dsimp [y]; linarith [Nat.cast_nonneg (α := ℝ) s]
  have hd' : d ^ y ≤ (C * K ^ (1+x)) * n := by
    apply (le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos hd (1+x)))
    rw [← Real.rpow_add hd]
    have he : y + (1+x) = ((s+2 : ℕ) : ℝ) := by dsimp [y]; push_cast; ring
    rw [he, Real.rpow_natCast]
    rw [Real.mul_rpow hK hd.le] at h
    calc
      _ ≤ _ := h
      _ = _ := by ring
  have hyp : 0 ≤ 1 / y := by positivity
  calc
    d = (d^y)^(1/y) := by rw [← Real.rpow_mul hd.le, mul_one_div_cancel hy.ne', Real.rpow_one]
    _ ≤ ((C*K^(1+x))*n)^(1/y) := Real.rpow_le_rpow (Real.rpow_nonneg hd.le _) hd' hyp
    _ = _ := Real.mul_rpow (mul_nonneg hC (Real.rpow_nonneg hK _)) hn

end Erdos571
