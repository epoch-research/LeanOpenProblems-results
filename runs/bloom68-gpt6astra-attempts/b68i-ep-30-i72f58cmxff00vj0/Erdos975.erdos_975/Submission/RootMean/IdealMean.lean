import Submission.RootMean.MeanTransfer
import Submission.Vendor.LeanPool.Odlyzko.DedekindZeta.Convergence

/-!
The ideal-count mean is already proved in Mathlib v4.33.1. The two small vendored
LeanPool files only extract its coefficient-sum formulation and convergence of
the ideal Dirichlet series. They have been compiled unchanged with v4.33.1.
-/

open Filter Finset
open scoped Topology

namespace RootMean975

variable (K : Type*) [Field K] [NumberField K]

/-- Real ideal-norm coefficients, with the zero ideal excluded at coefficient zero. -/
noncomputable def idealCoeff : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else (NumberField.Odlyzko.idealNormCount K n : ℝ), by simp⟩

lemma idealCoeff_sum (N : ℕ) :
    (∑ n ∈ Ioc 0 N, idealCoeff K n) =
      ∑ n ∈ Icc 1 N, (NumberField.Odlyzko.idealNormCount K n : ℝ) := by
  rw [show Icc 1 N = Ioc 0 N from Finset.Icc_succ_left_eq_Ioc _ _]
  apply sum_congr rfl
  intro n hn
  simp [idealCoeff, (mem_Ioc.mp hn).1.ne']

/-- Unconditional, for every number field; no Galois or signature assumptions. -/
theorem idealCoeff_mean :
    Tendsto (fun N : ℕ => (∑ n ∈ Ioc 0 N, idealCoeff K n) / N) atTop
      (𝓝 (NumberField.dedekindZeta_residue K)) := by
  simpa only [idealCoeff_sum] using NumberField.Odlyzko.tendsto_sum_idealNormCount_div K

theorem idealCoeff_mean_real :
    Tendsto (fun x : ℝ => partialSum (idealCoeff K) x / x) atTop
      (𝓝 (NumberField.dedekindZeta_residue K)) :=
  mean_real_of_mean_nat (idealCoeff K) (idealCoeff_mean K)

theorem idealCoeff_linear_bound :
    ∃ C > (0 : ℝ), ∀ x : ℝ, 0 ≤ x → ‖partialSum (idealCoeff K) x‖ ≤ C * x :=
  partialSum_norm_le_of_mean (idealCoeff K) (idealCoeff_mean K)

/-- The ideal-count route to a general mean; the analytic factor is an explicit hypothesis. -/
theorem ideal_convolution_mean (h : ArithmeticFunction ℝ)
    (hh : Summable (fun d : ℕ => ‖h d / (d : ℝ)‖)) :
    Tendsto (fun x : ℝ => partialSum (h * idealCoeff K) x / x) atTop
      (𝓝 (NumberField.dedekindZeta_residue K * ∑' d : ℕ, h d / (d : ℝ))) :=
  mean_convolution h (idealCoeff K) (idealCoeff_mean K) hh

end RootMean975
