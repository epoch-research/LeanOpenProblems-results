import Submission.GPY.CircleSpacing

/-!
# An additive large sieve with a logarithmic loss

For finitely many `1/D`-separated points on the unit circle, this proves

`∑ᵣ |∑ₙ aₙ e(n αᵣ)|² ≤ (N + 4D(1 + log D)) ∑ₙ |aₙ|²`.

The logarithm is a harmless loss compared with the sharp large sieve.  The
proof combines the finite Gram/Bessel inequality, the geometric-sum bound,
and a harmonic row sum.  This is a complex exponential-sum theorem; it does
not by itself give Bombieri–Vinogradov.
-/

open Finset
open scoped BigOperators

namespace GPY.AdditiveLargeSieve

open GPY.ExponentialKernel GPY.CircleSpacing GPY.LargeSieveMatrix

/-- The Gram entry of two length-`N` exponential vectors is the geometric
exponential sum at their frequency difference. -/
theorem exponential_gram (N : ℕ) (s t : ℝ) :
    (∑ n : Fin N, phase (s * n.val) * (starRingEnd ℂ) (phase (t * n.val))) =
      exponentialSum N (s - t) := by
  calc
    _ = ∑ n : Fin N, phase ((s - t) * n.val) := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [← phase_sub]
      congr 1
      ring
    _ = exponentialSum N (s - t) := by
      exact Fin.sum_univ_eq_sum_range (fun n => phase ((s - t) * n)) N

/-- Explicit Gram row bound for frequencies separated on the circle. -/
theorem exponential_row_le {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (α : ι → ℝ) (N D : ℕ) (hD : 0 < D)
    (hrange : ∀ i ∈ s, 0 ≤ α i ∧ α i < 1)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      1 ≤ (D : ℝ) * circleDistance (α i - α j))
    (i : ι) (hi : i ∈ s) :
    (∑ j ∈ s, ‖exponentialSum N (α i - α j)‖) ≤
      (N : ℝ) + 4 * (D : ℝ) * (1 + Real.log D) := by
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  have hoff : (∑ j ∈ s.erase i, ‖exponentialSum N (α i - α j)‖) ≤
      ∑ j ∈ s.erase i, 1 / circleDistance (α i - α j) := by
    apply Finset.sum_le_sum
    intro j hj
    have hj' := Finset.mem_erase.mp hj
    have hd : 0 < circleDistance (α i - α j) := by
      have h := hsep i hi j hj'.2 (Ne.symm hj'.1)
      by_contra hnot
      have hn : circleDistance (α i - α j) ≤ 0 := le_of_not_gt hnot
      nlinarith
    have hgeom := norm_exponentialSum_le_inv_distance N
      (abs_sub_le_one (hrange i hi) (hrange j hj'.2)) hd
    have hdiv : 1 / (2 * circleDistance (α i - α j)) ≤
        1 / circleDistance (α i - α j) := by
      apply (div_le_div_iff₀ (by positivity) hd).2
      linarith
    exact hgeom.trans hdiv
  have hrecip := circular_reciprocal_row_le s α D hD hrange hsep i hi
  have hdiag := norm_exponentialSum_le N (α i - α i)
  have hsplit := Finset.sum_erase_add s (fun j => ‖exponentialSum N (α i - α j)‖) hi
  linarith

/-- Additive large sieve with the explicit logarithmic row-sum loss.  The
frequencies need not be rational. -/
theorem additive_large_sieve {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (α : ι → ℝ) (N D : ℕ) (hD : 0 < D)
    (hrange : ∀ i ∈ s, 0 ≤ α i ∧ α i < 1)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      1 ≤ (D : ℝ) * circleDistance (α i - α j))
    (a : Fin N → ℂ) :
    (∑ i ∈ s, ‖∑ n : Fin N, phase (α i * n.val) * a n‖ ^ 2) ≤
      ((N : ℝ) + 4 * (D : ℝ) * (1 + Real.log D)) *
        (∑ n : Fin N, ‖a n‖ ^ 2) := by
  have hB : 0 ≤ (N : ℝ) + 4 * (D : ℝ) * (1 + Real.log D) := by
    have hl := Real.log_natCast_nonneg D
    positivity
  apply matrix_bessel s (fun (i : ι) (n : Fin N) => phase (α i * n.val)) a _ hB
  intro i hi
  simpa only [exponential_gram] using exponential_row_le s α N D hD hrange hsep i hi

#print axioms exponential_gram
#print axioms exponential_row_le
#print axioms additive_large_sieve

end GPY.AdditiveLargeSieve
