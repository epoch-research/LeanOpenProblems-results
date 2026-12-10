import Submission.FlatCycleMix

/-! # A one-edge contraction for the normalized original row correlation

This optional client of `FlatCycleMix` does not estimate any fixed four-row cycle.
Its only geometric input is that a shifted endpoint leaving `I` has zero word value.
-/

namespace Erdos773.FlatCycleMix
noncomputable section
open Finset
open scoped ComplexConjugate

/-- Contract a single lag-supported row. The exit hypothesis is essential: without it
the right hand side could count endpoints outside the matrix window. -/
theorem pairing_eq_shifted_sum (I : Finset ℤ) (k : ℤ → ℤ → ℂ) (h : ℤ) (c f : ℤ → ℂ)
    (hk : ∀ x ∈ I, ∀ y ∈ I, k x y = if y - x = h then c x else 0)
    (hexit : ∀ x ∈ I, x + h ∉ I → f (x + h) = 0) :
    (∑ x ∈ I, ∑ y ∈ I, conj (f x) * k x y * f y) =
      ∑ x ∈ I, f (x + h) * conj (f x) * c x := by
  refine sum_congr rfl fun x hx ↦ ?_
  calc
    _ = ∑ y ∈ I, if x + h = y then conj (f x) * c x * f y else 0 := by
      refine sum_congr rfl fun y hy ↦ ?_
      simp only [hk x hx y hy, show y - x = h ↔ x + h = y by omega, mul_ite, ite_mul,
        mul_zero, zero_mul]
    _ = _ := by
      rw [sum_ite_eq]
      split_ifs with hin
      · ring
      · simp [hexit x hx hin]

/-- Literal signed derivative, periodic row table and integer twist in the original
weighted mean, with the single global division by `N`. Supply the four-cycle budget
from `norm_cycle_kernel_le` or `norm_cycle_kernel_le_of_mass_bounds`. No cutoff on
`f` is needed except at exits, and no table bound or unit phase is spent here. -/
theorem norm_twisted_rows_div_pow_four_le {α : Type*} (I : Finset ℤ) (S : Finset α)
    (p : α → ℝ) (h : α → ℤ) (s : α → ℕ) (c : (i : α) → ZMod (s i) → ℂ)
    (ξ : α → ℂ) (k : α → ℤ → ℤ → ℂ) (f : ℤ → ℂ) {N J : ℝ} (hN : 0 ≤ N)
    (hk : ∀ i ∈ S, ∀ x ∈ I, ∀ y ∈ I, k i x y =
      if y - x = h i then c i x * (ξ i) ^ x else 0)
    (hexit : ∀ i ∈ S, ∀ x ∈ I, x + h i ∉ I → f (x + h i) = 0)
    (hcycle : ‖cycle I (fun _ ↦ kernel S p k)‖ ≤ J) :
    ‖(∑ i ∈ S, (p i : ℂ) * ∑ x ∈ I, f (x + h i) * conj (f x) * c i x * (ξ i) ^ x) / (N : ℂ)‖ ^ 4 ≤
      ((∑ x ∈ I, ‖f x‖ ^ 2) / N) ^ 4 * J := by
  have row (i : α) (hi : i ∈ S) := pairing_eq_shifted_sum I (k i) (h i)
    (fun x ↦ c i x * (ξ i) ^ x) f (hk i hi) (hexit i hi)
  have repr : (∑ i ∈ S, (p i : ℂ) * ∑ x ∈ I, ∑ y ∈ I, conj (f x) * k i x y * f y) =
      ∑ i ∈ S, (p i : ℂ) * ∑ x ∈ I, f (x + h i) * conj (f x) * c i x * (ξ i) ^ x := by
    refine sum_congr rfl fun i hi ↦ ?_; rw [row i hi]; simp only [mul_assoc]
  rw [← repr, sum_div]
  simpa only [mul_div_assoc] using norm_weighted_pairings_div_pow_four_le I S p k f hN hcycle

end
end Erdos773.FlatCycleMix
