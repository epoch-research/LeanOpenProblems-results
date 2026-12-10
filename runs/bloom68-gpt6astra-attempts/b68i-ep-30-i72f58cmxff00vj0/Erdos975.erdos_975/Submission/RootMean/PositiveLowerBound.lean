import Submission.RootMean.SmallDivisorMean

/-!
# Positivity separated from the convergence problem

The congruence-root mean gives an eventual strictly positive lower bound in
all degrees. In particular, any finite limit of the normalized divisor sum is
already positive. This file does not assert existence of such a limit.
-/

set_option autoImplicit false

open Polynomial Filter Real
open scoped ArithmeticFunction.sigma Topology

namespace RootMean975

lemma smallSum_le_S (f : ℤ[X]) (x : ℝ) :
    MiddleReduction975.smallSum f x ≤ Linear975.S f x := by
  apply Finset.sum_le_sum
  intro n _
  rw [ArithmeticFunction.sigma_zero_apply]
  exact_mod_cast Finset.card_filter_le (⌊f.eval (n : ℤ)⌋₊).divisors (fun d => d ≤ n)

/-- A positive eventual lower bound, valid in every nonconstant irreducible
case of the problem. -/
theorem exists_pos_eventual_normalized_lower_bound {f : ℤ[X]}
    (hf : Irreducible f) (hd : f.natDegree ≠ 0)
    (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    ∃ b > (0 : ℝ), ∀ᶠ x : ℝ in atTop,
      b ≤ Linear975.S f x / (x * log x) := by
  obtain ⟨κ, hκ, hsmall⟩ := exists_pos_smallSum_mean hf hd hpos
  refine ⟨κ / 2, half_pos hκ, ?_⟩
  have hh : κ / 2 < κ := by linarith
  filter_upwards [hsmall.eventually_const_lt hh, eventually_gt_atTop (1 : ℝ)] with x hx hx1
  exact hx.le.trans (div_le_div_of_nonneg_right (smallSum_le_S f x)
    (mul_nonneg (zero_lt_one.trans hx1).le (Real.log_pos hx1).le))

/-- Positivity of any finite limit needs no further hypothesis. -/
theorem normalized_limit_pos {f : ℤ[X]} (hf : Irreducible f)
    (hd : f.natDegree ≠ 0) (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n)
    {c : ℝ} (hc : Tendsto (fun x : ℝ => Linear975.S f x / (x * log x))
      atTop (𝓝 c)) : 0 < c := by
  obtain ⟨b, hb, hbound⟩ := exists_pos_eventual_normalized_lower_bound hf hd hpos
  exact hb.trans_le (le_of_tendsto_of_tendsto tendsto_const_nhds hc hbound)

/-- The only remaining general issue is existence of a finite limit, not its
sign. No convergence is assumed or proved by this equivalence. -/
theorem exists_positive_limit_iff_exists_limit {f : ℤ[X]} (hf : Irreducible f)
    (hd : f.natDegree ≠ 0) (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    (∃ c > (0 : ℝ), Tendsto (fun x : ℝ => Linear975.S f x / (x * log x))
      atTop (𝓝 c)) ↔
      (∃ c : ℝ, Tendsto (fun x : ℝ => Linear975.S f x / (x * log x))
        atTop (𝓝 c)) := by
  constructor
  · rintro ⟨c, _, hc⟩
    exact ⟨c, hc⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, normalized_limit_pos hf hd hpos hc, hc⟩

end RootMean975
