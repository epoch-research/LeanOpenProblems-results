import Submission.ChebyshevPNT
import Submission.AsymptoticReduction

set_option autoImplicit false

/-! # Unconditional relative prime approximation and the sharp cubic lower bound

The only imports are standalone research files and Mathlib. In particular,
`Submission.Spec` is neither imported nor used. The analytic prime-distribution
input is proved in the preceding research files, not supplied as a parameter.
The sharp upper bound for Erdős 241 remains unresolved.
-/

namespace Erdos241Research

open Filter
open scoped Topology Asymptotics

lemma exists_prime_of_theta_lt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hθ : Chebyshev.theta a < Chebyshev.theta b) :
    ∃ p : ℕ, p.Prime ∧ a < (p : ℝ) ∧ (p : ℝ) ≤ b := by
  by_contra! hn
  have hsub : Nat.primesLE ⌊b⌋₊ ⊆ Nat.primesLE ⌊a⌋₊ := by
    intro p hp
    rcases Nat.mem_primesLE.mp hp with ⟨hpb, hp⟩
    have hpb' : (p : ℝ) ≤ b := (Nat.le_floor_iff hb).mp hpb
    have hpa : (p : ℝ) ≤ a := le_of_not_gt fun hpa ↦ (hn p hp hpa).not_ge hpb'
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff ha).mpr hpa, hp⟩
  have hle : Chebyshev.theta b ≤ Chebyshev.theta a := by
    rw [Chebyshev.theta_eq_sum_primesLE, Chebyshev.theta_eq_sum_primesLE]
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro p hp _
    exact Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le)
  exact (not_lt_of_ge hle) hθ

/-- There is a prime in every fixed relative interval below all sufficiently
large real numbers. This theorem has no analytic or prime-density hypotheses. -/
theorem primeApproximation : PrimeApproximation := by
  intro δ hδ
  by_cases hδ1 : δ < 1
  · let a : ℝ := 1 - δ
    have ha : 0 < a := sub_pos.mpr hδ1
    have hscaled := PrimeBoundary.theta_div_tendsto.comp (tendsto_id.const_mul_atTop ha)
    have hd := PrimeBoundary.theta_div_tendsto.sub (hscaled.const_mul a)
    have hlimit : 0 < 1 - a * 1 := by dsimp [a]; linarith
    filter_upwards [hd.eventually (Ioi_mem_nhds hlimit), eventually_gt_atTop (0 : ℝ)] with x hD hx
    change 0 < Chebyshev.theta x / x - a * (Chebyshev.theta (a * x) / (a * x)) at hD
    have hpos : 0 < (Chebyshev.theta x - Chebyshev.theta (a * x)) / x := by
      rw [← mul_div_assoc, mul_div_mul_left _ _ ha.ne', ← sub_div] at hD
      exact hD
    have hθ : Chebyshev.theta (a * x) < Chebyshev.theta x :=
      sub_pos.mp ((div_pos_iff_of_pos_right hx).mp hpos)
    obtain ⟨p, hp, hpl, hpu⟩ := exists_prime_of_theta_lt (mul_pos ha hx).le hx.le hθ
    exact ⟨p, hp, hpl.le, hpu⟩
  · have hδ1' : 1 ≤ δ := le_of_not_gt hδ1
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    refine ⟨2, Nat.prime_two, ?_, by norm_cast⟩
    have hn : (1 - δ) * x ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    norm_num
    linarith

/-- The constant-one lower cubic asymptotics, now unconditional. -/
theorem sharpCubicLower : SharpCubicLower :=
  sharpCubicLower_of_primeApproximation primeApproximation

/-- The requested sharp lower-liminf statement. No sharp upper bound is used. -/
theorem one_le_liminf_root_ratio :
    1 ≤ liminf (fun N : ℕ ↦ (f N 3 : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 3)) atTop :=
  one_le_liminf_root_ratio_of_primeApproximation primeApproximation

/-- Exactly the sharp cubic upper bound is left in the original `r = 3`
asymptotic assertion. This equivalence is unconditional, not an upper-bound proof. -/
theorem three_asymptotic_iff_upper :
    ((fun N : ℕ ↦ (f N 3 : ℝ)) ~[atTop]
      (fun N : ℕ ↦ (N : ℝ) ^ ((1 : ℝ) / 3))) ↔ SharpCubicUpper :=
  three_asymptotic_iff_upper_of_primeApproximation primeApproximation


end Erdos241Research
