import Submission.GPY.PrimeVariationSums
import Submission.GPY.UniformEulerProduct

/-!
# A quantitative, division-free Euler-product variation estimate

This file combines the finite product-difference inequality with elementary
prime sums and passes to infinite products.  It does not assume local factors
are nonzero.  The subsequent specializations will yield uniform near-origin
control for growing GPY tuples.
-/

open Complex Real Finset Filter
open scoped Topology BigOperators
set_option maxHeartbeats 5000000
namespace GPY.EulerProductVariation
open GPY.ProductVariation GPY.PrimeVariationSums

/-- Generic variation of two infinite Euler products, given bounds for all
finite subproducts and the local differences below and above a cutoff. -/
theorem norm_tprod_sub_tprod_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : ℕ), 2 ≤ T → ∀ (f g : ℕ → ℂ) (A B K : ℝ),
      0 ≤ A → 0 ≤ B → 0 ≤ K → Multipliable f → Multipliable g →
      (∀ P : Finset ℕ, ‖∏ p ∈ P, f p‖ ≤ K) →
      (∀ P : Finset ℕ, ‖∏ p ∈ P, g p‖ ≤ K) →
      (∀ p, ¬ p.Prime → f p = g p) →
      (∀ p, p.Prime → p ≤ T → ‖f p - g p‖ ≤ A * (Real.log (p : ℝ) / (p : ℝ))) →
      (∀ p, p.Prime → T < p → ‖f p - g p‖ ≤ B * (1 / (p : ℝ)) ^ 2) →
      ‖(∏' p : ℕ, f p) - ∏' p : ℕ, g p‖ ≤
        K ^ 2 * (A * (Real.log (T : ℝ) + C) + B / (T : ℝ)) := by
  obtain ⟨C, hC, hsum⟩ := sum_local_variation_le
  refine ⟨C, hC, ?_⟩
  intro T hT f g A B K hA hB hK hfm hgm hf hg hnon hsmall hlarge
  have hfin (P : Finset ℕ) : ‖(∏ p ∈ P, f p) - ∏ p ∈ P, g p‖ ≤
      K ^ 2 * (A * (Real.log (T : ℝ) + C) + B / (T : ℝ)) := by
    have hdiff := norm_prod_sub_prod_le P f g K K hK hK
      (fun Q hQ => hf Q) (fun Q hQ => hg Q)
    have hsumP := hsum T hT P (fun p => ‖f p - g p‖) A B hA hB
      (fun p hp => norm_nonneg _) (fun p hp hnp => by rw [hnon p hnp, sub_self, norm_zero])
      (fun p hp hprime hpT => hsmall p hprime hpT)
      (fun p hp hprime hTp => hlarge p hprime hTp)
    calc
      _ ≤ (K * K) * ∑ p ∈ P, ‖f p - g p‖ := hdiff
      _ ≤ (K * K) * (A * (Real.log (T : ℝ) + C) + B / (T : ℝ)) :=
        mul_le_mul_of_nonneg_left hsumP (mul_nonneg hK hK)
      _ = _ := by ring
  have hlim := (hfm.tendsto_prod_tprod_nat.sub hgm.tendsto_prod_tprod_nat).norm
  apply le_of_tendsto hlim
  filter_upwards [] with M
  exact hfin (Finset.range M)

#print axioms norm_tprod_sub_tprod_le
end GPY.EulerProductVariation
