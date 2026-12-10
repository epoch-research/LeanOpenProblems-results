import Submission.RootDensity

/-!
# A positive lower envelope in every degree

The positive harmonic root mean gives a positive asymptotic for the intrinsic
small-divisor sum. As this is pointwise bounded by the full divisor sum,
every admissible polynomial has a normalized divisor mean bounded away from
zero eventually. No convergence of the full mean is assumed.
-/

open Filter
open scoped Topology

namespace Erdos975

/-- The intrinsic small-divisor summatory function is bounded by the full
summatory divisor function, even at zero values. -/
lemma sum_small_divisors_le_sum_sigma_zero (g : ℕ → ℕ) (s : Finset ℕ) :
    (∑ n ∈ s, (((g n).divisors.filter (fun d ↦ d ≤ n)).card : ℝ)) ≤
      ∑ n ∈ s, (ArithmeticFunction.sigma 0 (g n) : ℝ) := by
  apply Finset.sum_le_sum
  intro n _
  rw [ArithmeticFunction.sigma_zero_apply]
  exact_mod_cast Finset.card_filter_le (g n).divisors (fun d ↦ d ≤ n)

/-- In all positive degrees, the full real-variable normalized divisor sum
has a strictly positive eventual lower bound. This does not assert that it
has a limit. -/
theorem exists_pos_eventually_le_divisor_mean (f : Polynomial ℤ)
    (hf : Irreducible f) (hdeg : 0 < f.natDegree)
    (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ x : ℝ in atTop,
      a ≤ (∑ n ≤ ⌊x⌋₊, (ArithmeticFunction.sigma 0 ⌊f.eval (n : ℤ)⌋₊ : ℝ)) /
        (x * Real.log x) := by
  obtain ⟨A, hA, hH, hR⟩ := polynomial_root_mean_hypotheses f hf hdeg
  have hsmall := polynomial_small_sum_tendsto f hpos hH hR
  have hsmallReal := (tendsto_floor_normalized_iff
    (fun N ↦ ∑ n ≤ N, (((⌊f.eval (n : ℤ)⌋₊).divisors.filter
      (fun d ↦ d ≤ n)).card : ℝ)) A).mpr hsmall
  refine ⟨A / 2, by positivity, ?_⟩
  have hlo := hsmallReal.eventually (lt_mem_nhds (show A / 2 < A by linarith))
  filter_upwards [hlo, eventually_ge_atTop (2 : ℝ)] with x hx hx2
  have hden : 0 ≤ x * Real.log x :=
    mul_nonneg (by linarith) (Real.log_nonneg (by linarith))
  exact hx.le.trans (div_le_div_of_nonneg_right
    (sum_small_divisors_le_sum_sigma_zero (fun n ↦ ⌊f.eval (n : ℤ)⌋₊)
      (Finset.Iic ⌊x⌋₊)) hden)

/-- Any finite limiting value in the original normalization is strictly
positive. Failure of the conjecture cannot be a limit equal to zero or a
negative number. -/
theorem divisor_mean_limit_pos (f : Polynomial ℤ)
    (hf : Irreducible f) (hdeg : 0 < f.natDegree)
    (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) (c : ℝ)
    (hc : Tendsto
      (fun x : ℝ ↦
        (∑ n ≤ ⌊x⌋₊, (ArithmeticFunction.sigma 0 ⌊f.eval (n : ℤ)⌋₊ : ℝ)) /
          (x * Real.log x)) atTop (𝓝 c)) :
    0 < c := by
  obtain ⟨a, ha, hbound⟩ := exists_pos_eventually_le_divisor_mean f hf hdeg hpos
  exact ha.trans_le (ge_of_tendsto hc hbound)

end Erdos975
