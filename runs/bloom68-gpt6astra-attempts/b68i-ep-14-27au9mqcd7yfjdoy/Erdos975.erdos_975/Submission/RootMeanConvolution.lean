import Submission.PolynomialCongruences

/-!
# An elementary mean-value theorem for Dirichlet convolution

If `a` has an ordinary mean and `∑ |g(n)|/n` converges, then `g * a` has
ordinary mean equal to the mean of `a` times `∑ g(n)/n`. This is a statement
about ordinary partial sums, not an inference from an Abelian Dirichlet-series
limit. The proof is dominated convergence for the hyperbola sum.
-/

noncomputable section

open Filter Finset ArithmeticFunction
open scoped Topology

namespace Erdos975.PolynomialRootMean

/-- Summatory function with the irrelevant zero term omitted. -/
def summatory (a : ℕ → ℝ) (N : ℕ) : ℝ := ∑ n ∈ Ioc 0 N, a n

@[simp] theorem summatory_zero (a : ℕ → ℝ) : summatory a 0 = 0 := by
  simp [summatory]

theorem tendsto_nat_div_div (d : ℕ) :
    Tendsto (fun N : ℕ => ((N / d : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 ((d : ℝ)⁻¹)) := by
  have h := (tendsto_nat_floor_mul_div_atTop (R := ℝ)
    (a := (d : ℝ)⁻¹) (by positivity)).comp tendsto_natCast_atTop_atTop
  simpa only [Function.comp_def, mul_comm (d : ℝ)⁻¹, ← div_eq_mul_inv,
    Nat.floor_div_natCast, Nat.floor_natCast] using h

/-- A convergent ordinary mean gives a uniform bound, including small indices. -/
theorem summatory_abs_le_mul (a : ℕ → ℝ) {κ : ℝ}
    (ha : Tendsto (fun N : ℕ => summatory a N / (N : ℝ)) atTop (𝓝 κ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, |summatory a N| ≤ C * (N : ℝ) := by
  obtain ⟨C, hC⟩ := ha.abs.bddAbove_range
  refine ⟨max C 0, le_max_right _ _, fun N => ?_⟩
  by_cases hN : N = 0
  · simp [hN]
  have hNp : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have h := (hC (Set.mem_range_self N)).trans (le_max_left C 0)
  rw [abs_div, abs_of_pos hNp] at h
  exact (div_le_iff₀ hNp).mp h

/-- Dividing the summatory function at `N / d` by `N` rescales its mean by `1/d`. -/
theorem summatory_div_tendsto (a : ℕ → ℝ) {κ : ℝ}
    (ha : Tendsto (fun N : ℕ => summatory a N / (N : ℝ)) atTop (𝓝 κ))
    {d : ℕ} (hd : d ≠ 0) :
    Tendsto (fun N : ℕ => summatory a (N / d) / (N : ℝ)) atTop (𝓝 (κ / d)) := by
  have h := (ha.comp (Nat.tendsto_div_const_atTop hd)).mul (tendsto_nat_div_div d)
  simp only [div_eq_mul_inv] at h ⊢
  apply h.congr
  intro N
  simp only [Function.comp_apply]
  by_cases hq : N / d = 0
  · simp [hq]
  · have hq' : ((N / d : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hq
    field_simp

/-- Ordinary mean transfer under an absolutely summable Dirichlet correction. -/
theorem mean_dirichletConvolution (a g : ArithmeticFunction ℝ) {κ : ℝ}
    (ha : Tendsto (fun N : ℕ => summatory a N / (N : ℝ)) atTop (𝓝 κ))
    (hg : Summable (fun d : ℕ => |g d| / (d : ℝ))) :
    Tendsto (fun N : ℕ => summatory (g * a : ArithmeticFunction ℝ) N / (N : ℝ)) atTop
      (𝓝 (κ * ∑' d : ℕ, g d / (d : ℝ))) := by
  obtain ⟨C, hC, hbound⟩ := summatory_abs_le_mul a ha
  have hpoint (d : ℕ) :
      Tendsto (fun N : ℕ => g d * (summatory a (N / d) / (N : ℝ))) atTop
        (𝓝 (κ * (g d / (d : ℝ)))) := by
    by_cases hd : d = 0
    · simp [hd]
    · have h := (summatory_div_tendsto a ha hd).const_mul (g d)
      have heq : g d * (κ / (d : ℝ)) = κ * (g d / (d : ℝ)) := by ring
      rwa [heq] at h
  have hdom : ∀ N d : ℕ,
      ‖g d * (summatory a (N / d) / (N : ℝ))‖ ≤ C * (|g d| / (d : ℝ)) := by
    intro N d
    by_cases hN : N = 0
    · simp [hN, mul_nonneg hC (div_nonneg (abs_nonneg _) (Nat.cast_nonneg _))]
    by_cases hd : d = 0
    · simp [hd]
    have hNp : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
    have hdp : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
    have hq : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / d := by
      apply (le_div_iff₀ hdp).mpr
      exact_mod_cast Nat.div_mul_le_self N d
    calc
      ‖g d * (summatory a (N / d) / (N : ℝ))‖ =
          |g d| * (|summatory a (N / d)| / (N : ℝ)) := by
            rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hNp]
      _ ≤ |g d| * ((C * ((N / d : ℕ) : ℝ)) / (N : ℝ)) := by gcongr; exact hbound _
      _ ≤ |g d| * ((C * ((N : ℝ) / d)) / (N : ℝ)) := by gcongr
      _ = C * (|g d| / (d : ℝ)) := by field_simp
  have hlim := tendsto_tsum_of_dominated_convergence (hg.mul_left C) hpoint
    (Eventually.of_forall hdom)
  rw [tsum_mul_left] at hlim
  apply hlim.congr
  intro N
  rw [tsum_eq_sum (s := Ioc 0 N)]
  · simp only [summatory, ArithmeticFunction.sum_Ioc_mul_eq_sum_sum, Finset.sum_div,
      mul_div_assoc]
  · intro d hd
    have h : d = 0 ∨ N < d := by simpa only [mem_Ioc, not_and_or, not_lt, not_le,
      Nat.le_zero] using hd
    rcases h with rfl | h
    · simp
    · simp [Nat.div_eq_of_lt h]

end Erdos975.PolynomialRootMean
