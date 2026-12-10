import FormalConjecturesUtil
import Submission.RealVariable

/-!
# The divisor summatory asymptotic at natural arguments

This is the identity-polynomial base case only. The proof uses the elementary
Dirichlet bounds `N * H_N - N ≤ ∑ n ≤ N, σ₀(n) ≤ N * H_N` and the
Euler--Mascheroni limit for the harmonic numbers.
-/

open Filter
open scoped Topology

namespace Erdos975

/-- The zero term vanishes, and counting divisors in the other order gives a sum
of natural-number quotients. -/
lemma sum_Iic_sigma_zero_eq_sum_div (N : ℕ) :
    (∑ n ∈ Finset.Iic N, (ArithmeticFunction.sigma 0 n : ℝ)) =
      ∑ d ∈ Finset.Ioc 0 N, ((N / d : ℕ) : ℝ) := by
  have hzero :
      (∑ n ∈ Finset.Iic N, (ArithmeticFunction.sigma 0 n : ℝ)) =
        ∑ n ∈ Finset.Ioc 0 N, (ArithmeticFunction.sigma 0 n : ℝ) := by
    simpa only [Finset.Iic_eq_Icc, Nat.bot_eq_zero, ArithmeticFunction.map_zero,
      Nat.cast_zero, zero_add] using
      (Finset.add_sum_Ioc_eq_sum_Icc
        (f := fun n : ℕ ↦ (ArithmeticFunction.sigma 0 n : ℝ)) (Nat.zero_le N)).symm
  rw [hzero]
  exact_mod_cast ArithmeticFunction.sum_Ioc_sigma0_eq_sum_div N

/-- The sum obtained by replacing each natural quotient with real division. -/
lemma sum_Ioc_div_eq_mul_harmonic (N : ℕ) :
    (∑ d ∈ Finset.Ioc 0 N, (N : ℝ) / d) = (N : ℝ) * (harmonic N : ℝ) := by
  have hI : Finset.Ioc 0 N = Finset.Icc 1 N := by
    ext d
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  rw [hI, harmonic_eq_sum_Icc]
  simp [div_eq_mul_inv, Finset.mul_sum, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]

/-- Dirichlet's elementary bounds, with error at most `N`. -/
lemma divisor_summatory_bounds (N : ℕ) :
    (N : ℝ) * (harmonic N : ℝ) - N ≤
        (∑ n ∈ Finset.Iic N, (ArithmeticFunction.sigma 0 n : ℝ)) ∧
      (∑ n ∈ Finset.Iic N, (ArithmeticFunction.sigma 0 n : ℝ)) ≤
        (N : ℝ) * (harmonic N : ℝ) := by
  simp only [sum_Iic_sigma_zero_eq_sum_div]
  constructor
  · calc
      (N : ℝ) * (harmonic N : ℝ) - N =
          ∑ d ∈ Finset.Ioc 0 N, ((N : ℝ) / d - 1) := by
        rw [Finset.sum_sub_distrib, sum_Ioc_div_eq_mul_harmonic]
        simp
      _ ≤ ∑ d ∈ Finset.Ioc 0 N, ((N / d : ℕ) : ℝ) := by
        apply Finset.sum_le_sum
        intro d _
        simpa only [Nat.floor_div_eq_div] using
          (Nat.sub_one_lt_floor ((N : ℝ) / d)).le
  · calc
      (∑ d ∈ Finset.Ioc 0 N, ((N / d : ℕ) : ℝ)) ≤
          ∑ d ∈ Finset.Ioc 0 N, (N : ℝ) / d :=
        Finset.sum_le_sum fun _ _ ↦ Nat.cast_div_le
      _ = (N : ℝ) * (harmonic N : ℝ) := sum_Ioc_div_eq_mul_harmonic N

/-- Harmonic numbers are asymptotic to the natural logarithm. -/
lemma tendsto_harmonic_div_log :
    Tendsto (fun N : ℕ ↦ (harmonic N : ℝ) / Real.log (N : ℝ)) atTop (𝓝 1) := by
  have hlog : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have herror := Real.tendsto_harmonic_sub_log.div_atTop hlog
  have hlim : Tendsto
      (fun N : ℕ ↦ ((harmonic N : ℝ) - Real.log (N : ℝ)) / Real.log (N : ℝ) + 1)
      atTop (𝓝 1) := by
    simpa only [zero_add] using herror.add_const 1
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
  have hN' : (1 : ℝ) < (N : ℝ) := by
    exact_mod_cast (show 1 < N by omega)
  have hne : Real.log (N : ℝ) ≠ 0 := (Real.log_pos hN').ne'
  rw [sub_div, div_self hne, sub_add_cancel]

/-- The divisor summatory asymptotic at natural arguments (the identity base case). -/
theorem divisor_summatory_nat_asymptotic :
    Tendsto
      (fun N : ℕ ↦ (∑ n ∈ Finset.Iic N, (ArithmeticFunction.sigma 0 n : ℝ)) /
        ((N : ℝ) * Real.log (N : ℝ)))
      atTop (𝓝 1) := by
  have hlog : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun N : ℕ ↦ (1 : ℝ) / Real.log (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  have hlower : Tendsto
      (fun N : ℕ ↦ ((harmonic N : ℝ) - 1) / Real.log (N : ℝ)) atTop (𝓝 1) := by
    simpa only [sub_div, sub_zero] using tendsto_harmonic_div_log.sub hinv
  have hbounds : ∀ᶠ N : ℕ in atTop,
      ((harmonic N : ℝ) - 1) / Real.log (N : ℝ) ≤
          (∑ n ∈ Finset.Iic N, (ArithmeticFunction.sigma 0 n : ℝ)) /
            ((N : ℝ) * Real.log (N : ℝ)) ∧
        (∑ n ∈ Finset.Iic N, (ArithmeticFunction.sigma 0 n : ℝ)) /
            ((N : ℝ) * Real.log (N : ℝ)) ≤
          (harmonic N : ℝ) / Real.log (N : ℝ) := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
    have hNr : (0 : ℝ) < (N : ℝ) := by
      exact_mod_cast (show 0 < N by omega)
    have hlogN : 0 < Real.log (N : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < N by omega))
    have hden : 0 ≤ (N : ℝ) * Real.log (N : ℝ) := (mul_pos hNr hlogN).le
    constructor
    · calc
        ((harmonic N : ℝ) - 1) / Real.log (N : ℝ) =
            ((N : ℝ) * ((harmonic N : ℝ) - 1)) /
              ((N : ℝ) * Real.log (N : ℝ)) :=
          (mul_div_mul_left _ _ hNr.ne').symm
        _ ≤ _ := by
          simpa only [mul_sub, mul_one] using
            (div_le_div_of_nonneg_right (divisor_summatory_bounds N).1 hden)
    · calc
        _ ≤ ((N : ℝ) * (harmonic N : ℝ)) / ((N : ℝ) * Real.log (N : ℝ)) :=
          div_le_div_of_nonneg_right (divisor_summatory_bounds N).2 hden
        _ = _ := mul_div_mul_left _ _ hNr.ne'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_harmonic_div_log
    (hbounds.mono fun _ h ↦ h.1) (hbounds.mono fun _ h ↦ h.2)

/-- The identity polynomial satisfies the exact real-variable limit occurring
in Erdős 975, with positive constant `1`. -/
theorem identity_polynomial_real_asymptotic :
    Tendsto
      (fun x : ℝ ↦
        (∑ n ∈ Finset.Iic ⌊x⌋₊,
          (ArithmeticFunction.sigma 0 ⌊(Polynomial.X : Polynomial ℤ).eval (n : ℤ)⌋₊ : ℝ)) /
            (x * Real.log x))
      atTop (𝓝 1) := by
  simpa only [Polynomial.eval_X, Nat.floor_natCast] using
    (tendsto_floor_normalized_iff
      (fun N ↦ ∑ n ∈ Finset.Iic N, (ArithmeticFunction.sigma 0 n : ℝ)) 1).mpr
      divisor_summatory_nat_asymptotic

end Erdos975
