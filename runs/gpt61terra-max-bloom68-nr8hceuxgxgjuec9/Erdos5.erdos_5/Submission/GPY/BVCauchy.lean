import Mathlib

/-!
# A weighted Bombieri–Vinogradov error inequality

This is the abstract Cauchy–Schwarz step in GPY, equation (9.13).  It shows
how a total progression-error bound and a trivial individual bound combine
with a weighted harmonic second moment.  The large sieve, the
Bombieri–Vinogradov estimate, and the required divisor-function second-moment
estimate are not asserted here.
-/

open Finset
open scoped BigOperators

namespace GPY.BVCauchy

/-- If `q * E(q) ≤ C`, then any weighted sum of the errors satisfies the
square form of GPY's Cauchy–Schwarz estimate. -/
theorem weighted_error_sq_le (Q : Finset ℕ) (w E : ℕ → ℝ) (C : ℝ)
    (hq : ∀ q ∈ Q, 0 < q)
    (hE : ∀ q ∈ Q, 0 ≤ E q)
    (htrivial : ∀ q ∈ Q, (q : ℝ) * E q ≤ C) :
    (∑ q ∈ Q, w q * E q) ^ 2 ≤
      (∑ q ∈ Q, (w q) ^ 2 / (q : ℝ)) * (C * ∑ q ∈ Q, E q) := by
  let f : ℕ → ℝ := fun q => w q / Real.sqrt (q : ℝ)
  let g : ℕ → ℝ := fun q => Real.sqrt (q : ℝ) * E q
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Q f g
  have hfg : (∑ q ∈ Q, f q * g q) = ∑ q ∈ Q, w q * E q := by
    apply Finset.sum_congr rfl
    intro q hqQ
    have hqpos : (0 : ℝ) < q := by exact_mod_cast hq q hqQ
    have hs : Real.sqrt (q : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hqpos)
    dsimp [f, g]
    field_simp
  have hf : (∑ q ∈ Q, f q ^ 2) = ∑ q ∈ Q, (w q) ^ 2 / (q : ℝ) := by
    apply Finset.sum_congr rfl
    intro q hqQ
    have hqpos : (0 : ℝ) < q := by exact_mod_cast hq q hqQ
    have hs : Real.sqrt (q : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hqpos)
    dsimp [f]
    rw [div_pow, Real.sq_sqrt hqpos.le]
  have hg : (∑ q ∈ Q, g q ^ 2) ≤ C * ∑ q ∈ Q, E q := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro q hqQ
    have hqnonneg : (0 : ℝ) ≤ q := Nat.cast_nonneg _
    have hE' := hE q hqQ
    have hb := htrivial q hqQ
    dsimp [g]
    rw [mul_pow, Real.sq_sqrt hqnonneg]
    nlinarith
  have hfnonneg : 0 ≤ ∑ q ∈ Q, (w q) ^ 2 / (q : ℝ) := by
    apply Finset.sum_nonneg
    intro q hqQ
    exact div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  rw [hfg, hf] at hCS
  exact hCS.trans (mul_le_mul_of_nonneg_left hg hfnonneg)

/-- If the total (unweighted) errors are bounded by `B` and `C ≥ 0`, the
usual one-line form follows. -/
theorem weighted_error_of_total_bound (Q : Finset ℕ) (w E : ℕ → ℝ) (C B : ℝ)
    (hq : ∀ q ∈ Q, 0 < q)
    (hE : ∀ q ∈ Q, 0 ≤ E q)
    (htrivial : ∀ q ∈ Q, (q : ℝ) * E q ≤ C)
    (hC : 0 ≤ C) (hB : (∑ q ∈ Q, E q) ≤ B) :
    (∑ q ∈ Q, w q * E q) ^ 2 ≤
      (∑ q ∈ Q, (w q) ^ 2 / (q : ℝ)) * (C * B) := by
  have hbase := weighted_error_sq_le Q w E C hq hE htrivial
  have hfirst : 0 ≤ ∑ q ∈ Q, (w q) ^ 2 / (q : ℝ) := by
    exact Finset.sum_nonneg (fun q hqQ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
  exact hbase.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB hC) hfirst)

#print axioms weighted_error_sq_le
#print axioms weighted_error_of_total_bound

end GPY.BVCauchy
