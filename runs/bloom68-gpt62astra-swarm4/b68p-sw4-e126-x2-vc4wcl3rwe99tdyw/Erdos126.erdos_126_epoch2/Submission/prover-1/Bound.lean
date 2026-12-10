import Submission.Normalize
import Submission.Height
import Submission.Energy

/-! # Prime divisors of a restricted sumset: the cardinality bound -/

namespace Erdos126

theorem card_sumPrimes_bound (A : Finset ℕ) (hA : 3 ≤ A.card) :
    (A.card : ℝ) ≤ 1 + 256 * ((sumPrimes A).card + 1 : ℝ)^6 := by
  obtain ⟨B, hcard, hpos, hnorm, hsmooth⟩ := normalized_exists A hA
  have hB : 1 < B.card := by omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hB
  let M := B.max' ⟨x, hx⟩
  have hm : M ∈ B := B.max'_mem _
  have hmax : ∀ b ∈ B, b ≤ M := fun b hb => B.le_max' b hb
  have hM : 2 ≤ M := by
    have := hmax x hx
    have := hmax y hy
    have := hpos x hx
    have := hpos y hy
    omega
  have hp : ∀ p ∈ sumPrimes A, Nat.Prime p := fun _ h => prime_of_mem_sumPrimes h
  have h := norm_card_le B (sumPrimes A) M hm hM hB hpos hnorm hp hsmooth
    (fun a ha p hp' => sum_excess_le B (sumPrimes A) M a p hpos hmax hp hsmooth ha hp')
  have hc : (A.card : ℝ) ≤ B.card + 1 := by exact_mod_cast hcard
  linarith

end Erdos126
