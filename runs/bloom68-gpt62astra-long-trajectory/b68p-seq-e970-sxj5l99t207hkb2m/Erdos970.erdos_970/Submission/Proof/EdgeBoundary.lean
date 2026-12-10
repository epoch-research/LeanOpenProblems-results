import Submission.Proof.EdgeBoundaryEven
import Submission.Proof.EdgeBoundaryRoot
import Submission.Proof.EdgeBoundaryDrift
import Submission.Proof.EdgeBoundaryDirection

/-! # Boundary benchmarks, not unit-interval anchors

Entry point: `oversieved_exit_bounds`. The targets are positive integers through the
actual floored right endpoint, sifted by `Nat.primesBelow p`; `p` never excludes
itself. `even_root_eventually` instead uses the inclusive real root cutoff.
All the statements concern raw sums, independently of a recursion interface.

**Precision.** Put `L = log t`, `C = primeReciprocalConst`. For `h → ∞`, `h = o(L)`,
the odd mass is `(2+o(1))t/L`, the even exit mass is `o(t/L)`, and the even root
at fixed `s > 2` has positive primary mass. The latter coefficient goes to zero
at the square; one cannot take `s = 2` by a limit in that estimate. The forward
odd prime sum has first displacement `-3h/(2L)` in relative units. The error
`C/h` is from arithmetic, not an improvement on the displacement. The sum of
these two error budgets alone cannot give precision `O(log L/L)`.

**Changing the smoothing.** A selector depending on `log(t/n)` respects division,
but the shape and selector must then be carried down together: exact division
does not permit choosing the forward profile at a parent and its reflection at
a child at no cost. `profile_prime_max` and `kernel_nonneg_of_pair` give separate
obstructions to parity reassignment and signed extrapolation. Inward smoothing
can reduce or cancel the mean displacement, but inward pure-even mass vanishes
at the square and part of the odd window then lies *below* the strict sieve
cut near `p = t`. `inward_clipped_cap_lower` quantifies the cap budget on just
the direct clipped rows; it does not say that the actual rows attain that cap.
A secondary gain for a common tuple of unit intervals would require more input.
There is no assertion that every conceivable new smoothing/transfer is impossible.
-/

namespace Erdos970.Research.Brun.Edge.Boundary
open Finset Real Parity
noncomputable section

/-- Both signs, the original leading constant, and a uniform error at the
closed square. The sharper versions for even are `even_exit_upper` and
`even_exit_length_bound`; away from the strip use `even_exit_zero`. -/
theorem oversieved_exit_bounds {p : ℕ} {h t : ℝ} (hp : p.Prime) (hh : 0 < h)
    (hsq : sqrt t ≤ p) (hpt : (p : ℝ) ≤ t) (hw : 6*h ≤ log t) :
    (2*t/log t * (1-3*h/(2*log t)-primeReciprocalConst/h) ≤
      ∑ n ∈ targets (Nat.primesBelow p) h t, parityWeight (-1) h t n) ∧
    ((∑ n ∈ targets (Nat.primesBelow p) h t, parityWeight (-1) h t n) ≤
      2*t/log t * (1-3*h/(2*(log t+3*h))+primeReciprocalConst/h)) ∧
    ((∑ n ∈ targets (Nat.primesBelow p) h t, parityWeight 1 h t n) ≤
      16*(4+primeReciprocalConst)^2 * (h/log t + 1/h) * (t/log t)) := by
  have ht : 2 ≤ t := (show (2 : ℝ) ≤ p by exact_mod_cast hp.two_le).trans hpt
  have hodd := odd_prime_drift hh ht
  rw [← odd_exit_eq_prime_sum hh.le (one_lt_two.trans_le ht) hw hsq hpt] at hodd
  exact ⟨hodd.1,hodd.2,even_exit_primary hp hh ht hw hsq⟩

/-- In a broad forward window the actual benchmark is strictly short of the
nominal odd cap. This is a deficit of the *benchmark*, not a saving for
unit intervals. -/
theorem forward_odd_shortfall {p : ℕ} {h t : ℝ} (hp : p.Prime) (hh : 0 < h)
    (hsq : sqrt t ≤ p) (hpt : (p : ℝ) ≤ t) (hw : 6*h ≤ log t) (hb : 2*primeReciprocalConst*log t ≤ h^2) :
    (∑ n ∈ targets (Nat.primesBelow p) h t, parityWeight (-1) h t n) ≤
      2*t/log t - h*t/(log t)^2 := by
  have ht₁ := (Nat.one_lt_cast.mpr hp.one_lt : 1 < (p : ℝ)).trans_le hpt
  have ht₀ := zero_lt_one.trans ht₁
  have hL := log_pos ht₁
  have h₁ : h/log t ≤ 3*h/(2*(log t+3*h)) := by
    rw [div_le_div_iff₀ hL (by positivity)]; nlinarith only [mul_le_mul_of_nonneg_left hw hh.le]
  have h₂ : primeReciprocalConst/h ≤ h/(2*log t) := by
    rw [div_le_div_iff₀ hh (by positivity)]; linarith only [hb]
  refine (oversieved_exit_bounds hp hh hsq hpt hw).2.1.trans ?_
  rw [show 2*t/log t - h*t/(log t)^2 = 2*t/log t*(1-h/(2*log t)) by ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [h₁,h₂,show 2*(h/(2*log t)) = h/log t by ring]

/-- A floor on the *reported lower-bound budget*, not a lower bound on
prime fluctuations. Optimizing the width cannot turn this into a uniform
secondary-scale estimate. -/
theorem forward_budget_floor {L h : ℝ} (hL : 0 < L) (hh : 0 < h) :
    2*sqrt (3*primeReciprocalConst/(2*L)) ≤ 3*h/(2*L)+primeReciprocalConst/h := by
  have hC := primeReciprocalConst_pos
  apply two_mul_le_add_of_sq_le_mul (by positivity) (by positivity)
  rw [sq_sqrt (by positivity)]
  apply le_of_eq; field_simp

end
end Erdos970.Research.Brun.Edge.Boundary
