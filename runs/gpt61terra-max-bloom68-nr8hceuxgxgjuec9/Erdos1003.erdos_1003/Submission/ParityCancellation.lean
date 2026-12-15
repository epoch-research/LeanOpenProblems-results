import Submission.SpectralHeight

/-!
# A parity obstruction to canceling an even shift

Multiplying two equal-totient positive integers of opposite parity by the
same positive even integer destroys the equality of their totients.  This
obstruction explains why dividing an even-shift collision by an even common
factor cannot yield an odd-shift collision with equal totients.  It does not
resolve the unit-shift conjecture.
-/

namespace Erdos1003.ParityCancellation

open Erdos1003.Spectral

/-- If a positive even scaling preserves a totient equality, the two positive
inputs must have the same parity. -/
theorem parity_eq_of_even_scale {d x y : ℕ} (hd : 0 < d)
    (hx : 0 < x) (hy : 0 < y) (hd2 : 2 ∣ d)
    (hphi : Nat.totient x = Nat.totient y)
    (hscale : Nat.totient (d*x) = Nat.totient (d*y)) :
    (2 ∣ x ↔ 2 ∣ y) := by
  have hdx2 : 2 ∣ d*x := dvd_mul_of_dvd_left hd2 x
  have hdy2 : 2 ∣ d*y := dvd_mul_of_dvd_left hd2 y
  have hxheight := height_totient hx
  have hyheight := height_totient hy
  have hdxheight := height_totient (mul_pos hd hx)
  have hdyheight := height_totient (mul_pos hd hy)
  rw [height_mul hd.ne' hx.ne'] at hdxheight
  rw [height_mul hd.ne' hy.ne'] at hdyheight
  simp only [hdx2, hdy2, if_true] at hdxheight hdyheight
  have heq := congrArg height hscale
  have heq' := congrArg height hphi
  by_cases hxe : 2 ∣ x <;> by_cases hye : 2 ∣ y <;>
    simp_all only [if_pos, if_neg, iff_self, iff_true, iff_false, not_true_eq_false,
      not_false_eq_true] <;> omega

/-- In particular, equal-totient inputs of opposite parity cease to have
matching totients after multiplication by any positive even scale. -/
theorem even_scale_breaks_totient_equality {d x y : ℕ}
    (hd : 0 < d) (hx : 0 < x) (hy : 0 < y) (hd2 : 2 ∣ d)
    (hxe : 2 ∣ x) (hyo : ¬ 2 ∣ y)
    (hphi : Nat.totient x = Nat.totient y) :
    Nat.totient (d*x) ≠ Nat.totient (d*y) := by
  intro hscale
  exact hyo ((parity_eq_of_even_scale hd hx hy hd2 hphi hscale).mp hxe)

/-- An even common factor cannot be canceled from an equal-totient pair
when the resulting positive arguments have an odd difference. -/
theorem no_odd_shift_after_even_cancellation {d x k : ℕ}
    (hd : 0 < d) (hx : 0 < x) (hd2 : 2 ∣ d) (hk : ¬ 2 ∣ k)
    (hscale : Nat.totient (d*x) = Nat.totient (d*(x+k))) :
    Nat.totient x ≠ Nat.totient (x+k) := by
  intro hphi
  have hparity := parity_eq_of_even_scale hd hx (by omega : 0 < x+k) hd2 hphi hscale
  omega

end Erdos1003.ParityCancellation
