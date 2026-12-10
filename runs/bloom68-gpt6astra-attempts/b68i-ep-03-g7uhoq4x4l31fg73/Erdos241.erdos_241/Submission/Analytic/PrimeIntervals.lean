import FormalConjecturesUtil
import Submission.Analytic.PrimeAsymptotic

/-!
# Prime intervals from the asymptotic for Chebyshev's psi function

The analytic input in this file is an explicit hypothesis `psi x / x → 1`.
The square-root bound for `psi - theta` transfers that asymptotic to `theta`.
A positive increase in `theta` then supplies a prime in a multiplicative interval.
-/

open Filter
open scoped Topology

namespace Erdos241.Analytic

/-- The difference between the two Chebyshev functions is negligible compared with `x`. -/
theorem tendsto_psi_sub_theta_div :
    Tendsto (fun x : ℝ ↦ (Chebyshev.psi x - Chebyshev.theta x) / x)
      atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have hsqrt : Tendsto (fun x : ℝ ↦ Real.sqrt x / x) atTop (𝓝 0) := by
    simpa only [Real.sqrt_div_self, Function.comp_def] using
      tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
  have hupper : Tendsto (fun x : ℝ ↦ C * Real.sqrt x / x) atTop (𝓝 0) := by
    simpa only [mul_zero, mul_div_assoc] using hsqrt.const_mul C
  apply squeeze_zero' ?_ ?_ hupper
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact div_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi x)) hx.le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact div_le_div_of_nonneg_right (hC x) hx.le

/-- The prime number theorem for `psi` implies the corresponding asymptotic for `theta`. -/
theorem tendsto_theta_div_of_psi
    (hpsi : Tendsto (fun x : ℝ ↦ Chebyshev.psi x / x) atTop (𝓝 1)) :
    Tendsto (fun x : ℝ ↦ Chebyshev.theta x / x) atTop (𝓝 1) := by
  have h := hpsi.sub tendsto_psi_sub_theta_div
  simpa only [sub_div, sub_sub_cancel, sub_zero] using h

/-- An increase in the finite prime sum defining `theta` detects a prime in the interval. -/
theorem exists_prime_between_of_theta_lt {x y : ℝ}
    (hθ : Chebyshev.theta x < Chebyshev.theta y) :
    ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ y := by
  classical
  by_contra h
  have hsub : Nat.primesLE ⌊y⌋₊ ⊆ Nat.primesLE ⌊x⌋₊ := by
    intro p hp
    obtain ⟨hpy, hprime⟩ := Nat.mem_primesLE.mp hp
    refine Nat.mem_primesLE.mpr ⟨?_, hprime⟩
    apply (Nat.le_floor_iff' hprime.ne_zero).mpr
    by_contra hpx
    exact h ⟨p, hprime, lt_of_not_ge hpx,
      (Nat.le_floor_iff' hprime.ne_zero).mp hpy⟩
  have hle : Chebyshev.theta y ≤ Chebyshev.theta x := by
    rw [Chebyshev.theta_eq_sum_primesLE, Chebyshev.theta_eq_sum_primesLE]
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro p _ _
    exact Real.log_natCast_nonneg p
  exact (not_le_of_gt hθ) hle

/-- The normalized increase of `theta` on a multiplicative interval tends to its relative width. -/
theorem tendsto_theta_interval_div_of_psi
    (hpsi : Tendsto (fun x : ℝ ↦ Chebyshev.psi x / x) atTop (𝓝 1))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun x : ℝ ↦
      (Chebyshev.theta ((1 + ε) * x) - Chebyshev.theta x) / x)
      atTop (𝓝 ε) := by
  have hk : 0 < 1 + ε := by linarith
  have htheta := tendsto_theta_div_of_psi hpsi
  have hcomp := htheta.comp (tendsto_id.const_mul_atTop hk)
  have hscaled : Tendsto (fun x : ℝ ↦ Chebyshev.theta ((1 + ε) * x) / x)
      atTop (𝓝 (1 + ε)) := by
    simpa only [Function.comp_apply, id_eq, ← mul_div_assoc,
      mul_div_mul_left _ _ hk.ne', mul_one] using
      hcomp.const_mul (1 + ε)
  have h := hscaled.sub htheta
  simpa only [← sub_div, add_sub_cancel_left] using h

/-- A prime lies in `(x, (1 + ε) * x]` for every sufficiently large real `x`,
assuming the asymptotic for Chebyshev's psi function. -/
theorem eventually_prime_between_of_psi
    (hpsi : Tendsto (fun x : ℝ ↦ Chebyshev.psi x / x) atTop (𝓝 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop,
      ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ (1 + ε) * x := by
  have hpos := (tendsto_theta_interval_div_of_psi hpsi hε).eventually_const_lt hε
  filter_upwards [eventually_gt_atTop (0 : ℝ), hpos] with x hx hθ
  apply exists_prime_between_of_theta_lt
  exact sub_pos.mp ((div_pos_iff_of_pos_right hx).mp hθ)

/-- A natural-number threshold for the prime-interval conclusion, still with real inputs. -/
theorem exists_nat_prime_between_of_psi
    (hpsi : Tendsto (fun x : ℝ ↦ Chebyshev.psi x / x) atTop (𝓝 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ x : ℝ, (N : ℝ) ≤ x →
      ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ (1 + ε) * x := by
  obtain ⟨a, ha⟩ := (eventually_prime_between_of_psi hpsi hε).exists_forall_of_atTop
  obtain ⟨N, hN⟩ := exists_nat_ge a
  exact ⟨N, fun x hx ↦ ha x (hN.trans hx)⟩

/-- The same natural threshold with a non-strict lower endpoint. -/
theorem exists_nat_prime_between_le_of_psi
    (hpsi : Tendsto (fun x : ℝ ↦ Chebyshev.psi x / x) atTop (𝓝 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ x : ℝ, (N : ℝ) ≤ x →
      ∃ p : ℕ, p.Prime ∧ x ≤ (p : ℝ) ∧ (p : ℝ) ≤ (1 + ε) * x := by
  obtain ⟨N, hN⟩ := exists_nat_prime_between_of_psi hpsi hε
  refine ⟨N, fun x hx ↦ ?_⟩
  obtain ⟨p, hp, hxp, hpx⟩ := hN x hx
  exact ⟨p, hp, hxp.le, hpx⟩

/-- The Chebyshev theta asymptotic follows unconditionally from the proved
Laplace-boundary argument. -/
theorem tendsto_theta_div :
    Tendsto (fun x : ℝ ↦ Chebyshev.theta x / x) atTop (𝓝 1) :=
  tendsto_theta_div_of_psi tendsto_psi_div

/-- Every sufficiently large relative interval contains a prime. -/
theorem eventually_prime_between {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop,
      ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ (1 + ε) * x :=
  eventually_prime_between_of_psi tendsto_psi_div hε

end Erdos241.Analytic
