import Submission.PadBands
import Submission.Primes

/-!
# Agreement and scattering in a prime band

Mertens' estimate controls the probability of no contribution across the
whole band. For scattering we only need the primes whose logarithms fall
in a window of length two, where Chebyshev's estimate suffices.
-/

noncomputable section
namespace ET
open Finset Real
namespace BE
open Pad

lemma band_safe {s u : ℝ} (hs : 100 ≤ s) : Safe (band s u) := by
  have hl : 10*A ≤ exp (s^2) := by
    calc
      _ ≤ exp 10 * exp 1000 := mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp 10]) A_pos.le
      _ ≤ _ := by rw [← exp_add, exp_le_exp]; nlinarith
  intro q hq
  exact ⟨prime_of_mem hq, hl.trans_lt ((mem_primes (exp_pos _).le).mp hq).1.1⟩

lemma b_bounds {q : ℕ} (hq : 10*A < q) :
    7/4 * (1/(q:ℝ)) ≤ 2*b q ∧ 2*b q ≤ 1 := by
  have hA := A_pos
  have hq0 : 0 < (q:ℝ) := by linarith
  unfold b
  rw [mul_one_div, ← mul_div_assoc, div_le_div_iff₀ hq0 (by positivity), div_le_one (by positivity)]
  constructor
  · linarith only [hq, hq0, mul_le_mul_of_nonneg_right A_large hq0.le,
      mul_le_mul_of_nonneg_left hq.le hA.le]
  · linarith only [hq, hA, mul_nonneg hA.le hq0.le, sq_nonneg A]

lemma agree_le {Q : Finset ℕ} (hQ : Safe Q) : agree Q ≤ exp (-(7/4) * mass Q) := by
  rw [agree, mass, mul_sum, exp_sum]
  refine prod_le_prod (fun q hq ↦ sub_nonneg.mpr (b_bounds (hQ q hq).2).2) fun q hq ↦ ?_
  refine le_trans ?_ (add_one_le_exp _)
  linarith only [(b_bounds (hQ q hq).2).1]

lemma mass_band {t u M : ℝ}
    (hM : ∀ x y : ℝ, 2 ≤ x → x ≤ y →
      |mass (primes x y) - (log (log y) - log (log x))| ≤ M)
    (ht : 2 ≤ t) (hu : 100 ≤ u/t) : 2 * log t - M ≤ mass (band (u/t) u) := by
  have ht0 : 0 < t := by linarith
  have hs : 0 < u/t := by linarith
  have hsu : u/t ≤ u := by
    calc
      _ ≤ (u/t)*t := le_mul_of_one_le_right hs.le (by linarith)
      _ = u := div_mul_cancel₀ _ ht0.ne'
  have hx : 2 ≤ exp ((u/t)^2) := by nlinarith [add_one_le_exp ((u/t)^2)]
  have hxy : exp ((u/t)^2) ≤ exp (u^2) := exp_le_exp.mpr (pow_le_pow_left₀ hs.le hsu _)
  have hh := (abs_le.mp (hM _ _ hx hxy)).1
  rw [log_exp, log_exp, log_pow, log_pow, log_div (hs.trans_le hsu).ne' ht0.ne'] at hh
  push_cast at hh
  unfold band
  linarith only [hh]

/-- Choosing a long enough band absorbs the uniform error in Mertens' estimate. -/
lemma exists_scale : ∃ t : ℝ, 2 ≤ t ∧ ∀ u : ℝ, 100 ≤ u/t →
    agree (band (u/t) u) ≤ 1/t^3 := by
  obtain ⟨M, hM, h⟩ := mertens
  let t := exp (4*M + 1)
  have ht : 2 ≤ t := by unfold t; linarith [add_one_le_exp (4*M + 1)]
  have hlt : log t = 4*M + 1 := log_exp _
  refine ⟨t, ht, ?_⟩
  intro u hu
  have hm := mass_band h ht hu
  calc
    _ ≤ exp (-(7/4) * mass (band (u/t) u)) := agree_le (band_safe hu)
    _ ≤ exp (-(log (t^3))) := by
      rw [exp_le_exp, log_pow]
      push_cast
      linarith only [hm, hlt, hM]
    _ = _ := by rw [exp_neg, exp_log (by positivity), one_div]

/-- Every prime in the window is at most its upper endpoint `exp (x+1)`. -/
lemma theta_window (s u x : ℝ) :
    (∑ q ∈ band s u with |x - log (q:ℕ)| ≤ 1, log q) ≤ log 4 * exp (x+1) := by
  refine le_trans ?_ (Chebyshev.theta_le_log4_mul_x (exp_pos _).le)
  rw [Chebyshev.theta_eq_sum_primesLE]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun q hq _ ↦
    log_nonneg (Nat.one_le_cast.mpr (Nat.mem_primesLE.mp hq).2.one_le)
  intro q hq
  obtain ⟨hq, hw⟩ := mem_filter.mp hq
  have hp := prime_of_mem hq
  have hq0 : 0 < (q:ℝ) := Nat.cast_pos.mpr hp.pos
  refine Nat.mem_primesLE.mpr ⟨Nat.le_floor ((log_le_iff_le_exp hq0).mp ?_), hp⟩
  linarith only [(abs_le.mp hw).1]

/-- In the same window `exp (x+1) / q ≤ exp 2`, while `log q ≥ s²`
throughout the band. Together these convert the theta bound to the desired weight. -/
lemma close_window {s : ℝ} (hs : 0 < s) (u x : ℝ) :
    (∑ q ∈ band s u, (2/(q:ℝ)) * close (x - log q)) ≤ 2 * exp 2 * log 4 / s^2 := by
  simp only [close, mul_ite, mul_one, mul_zero, ← sum_filter]
  rw [le_div_iff₀ (by positivity)]
  apply (mul_le_mul_iff_left₀ (exp_pos (x+1))).mp
  calc
    _ ≤ ∑ q ∈ band s u with |x - log (q:ℕ)| ≤ 1, 2 * exp 2 * log q := by
      rw [sum_mul, sum_mul]
      refine sum_le_sum fun q hq ↦ ?_
      obtain ⟨hq, hw⟩ := mem_filter.mp hq
      have hq0 : 0 < (q:ℝ) := Nat.cast_pos.mpr (prime_of_mem hq).pos
      have hl := ((mem_primes (exp_pos _).le).mp hq).1.1
      have he : exp (x+1) ≤ exp 2 * q := by
        rw [← exp_log hq0, ← exp_add, exp_le_exp]
        linarith only [(abs_le.mp hw).2]
      calc
        _ ≤ 2/(q:ℝ) * s^2 * (exp 2 * q) := mul_le_mul_of_nonneg_left he (by positivity)
        _ = 2 * exp 2 * s^2 := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left ((lt_log_iff_exp_lt hq0).mpr hl).le (by positivity)
    _ ≤ 2 * exp 2 * (log 4 * exp (x+1)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (theta_window s u x) (by positivity)
    _ = _ := (mul_assoc ..).symm

lemma scatter_band {s : ℝ} (hs : 0 < s) (u x : ℝ) :
    scatter (band s u) close x ≤ 4 * exp 2 * log 4 / s^2 := by
  have he (q : ℕ) : close (x + log q) = close (-x - log q) := by
    rw [show -x - log q = -(x + log q) by ring, close, close, abs_neg]
  simp only [scatter, he, mul_add, sum_add_distrib]
  exact (add_le_add (close_window hs u (-x)) (close_window hs u x)).trans_eq (by ring)

end BE

namespace Pad

theorem band_estimates : ∃ t C : ℝ, 2 ≤ t ∧ 0 < C ∧ ∀ u : ℝ, 100 ≤ u/t →
    agree (band (u/t) u) ≤ 1/t^3 ∧ ∀ x : ℝ, scatter (band (u/t) u) close x ≤ C / u^2 := by
  obtain ⟨t, ht, ha⟩ := BE.exists_scale
  refine ⟨t, 4 * exp 2 * log 4 * t^2, ht, ?_, ?_⟩
  · have : 0 < log 4 := log_pos (by norm_num)
    positivity
  intro u hu
  refine ⟨ha u hu, fun x ↦ ?_⟩
  have hs : 0 < u/t := by linarith
  exact (BE.scatter_band hs u x).trans_eq (by rw [div_pow, div_div_eq_mul_div])

end Pad
end ET
