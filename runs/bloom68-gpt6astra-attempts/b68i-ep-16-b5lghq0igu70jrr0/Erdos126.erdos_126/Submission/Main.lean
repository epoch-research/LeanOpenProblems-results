import Submission.Primitive
import Submission.ValuationDefect
import Submission.AbstractBound

/-!
# A cubic bound for the size of a finite sum set

The logarithmic height diameter supplies a large collection of primitive
sums.  Some prime carries substantial valuation on many of these sums.
The endpoints of this star then have positive valuation defect at that prime,
which is limited by the uniform defect estimates at all the other primes.
-/

namespace Erdos126Proof

/-- A positive set with at least two elements has size at most sixteen times
    the cube of the number of primes occurring in its distinct pair sums. -/
theorem positive_card_le_cubic (A : Finset ℕ)
    (hpos : ∀ a ∈ A, 0 < a) (hcard : 2 ≤ A.card) :
    A.card ≤ 16 * (sumPrimes A).card ^ 3 := by
  obtain ⟨R, hR, hbound, x, hx, y, hy, _hxy, heq⟩ :=
    exists_height_diameter A hpos hcard
  have hprimes : ∀ p ∈ sumPrimes A, p.Prime := by
    intro p hp
    exact Nat.prime_of_mem_primeFactors hp
  have h := abstract_cubic_bound A (sumPrimes A) hpos hcard hprimes excess
    (fun a ha b hb hab => excess_primeFactors_subset_sumPrimes A ha hb hab)
    (fun a ha b hb _ => log_height_half_le_log_excess (hpos a ha) (hpos b hb))
    R hR hbound ⟨x, hx, y, hy, heq⟩
    (fun B hBA p hp => defect_weight_lower B R p
      (fun b hb => hpos b (hBA hb)) (by linarith)
      (fun b hb c hc => hbound b (hBA hb) c (hBA hc)) (hprimes p hp))
    (fun a ha p hp t ht b hb c hc _ _ hbc hab hac =>
      deep_star_pair_defect (hpos a ha) (hpos b hb) (hpos c hc) (hprimes p hp)
        ht hbc hab hac)
    (fun b hb c hc hbc => pair_sum_primeFactors_subset A hb hc hbc)
  exact_mod_cast h

lemma sumPrimes_mono {A B : Finset ℕ} (hAB : A ⊆ B) :
    sumPrimes A ⊆ sumPrimes B := by
  apply Nat.primeFactors_mono _ (sumProduct_ne_zero B)
  exact Finset.prod_dvd_prod_of_subset A.offDiag B.offDiag
    (fun z : ℕ × ℕ => z.1 + z.2) (Finset.offDiag_mono hAB)

/-- The harmless additive constant also covers zero and the small sets. -/
theorem card_le_cubic (A : Finset ℕ) :
    A.card ≤ 16 * (sumPrimes A).card ^ 3 + 2 := by
  let B := A.erase 0
  have hBA : B ⊆ A := Finset.erase_subset 0 A
  have hpos : ∀ b ∈ B, 0 < b := by
    intro b hb
    have := (Finset.mem_erase.mp hb).1
    omega
  have hcard : A.card ≤ B.card + 1 := by
    dsimp only [B]
    by_cases h0 : 0 ∈ A
    · rw [Finset.card_erase_of_mem h0]
      have := Finset.one_le_card.mpr (show A.Nonempty from ⟨0, h0⟩)
      omega
    · rw [Finset.erase_eq_of_notMem h0]
      omega
  by_cases hB : 2 ≤ B.card
  · have hbound := positive_card_le_cubic B hpos hB
    have hprimes := Finset.card_le_card (sumPrimes_mono hBA)
    have hpow := Nat.pow_le_pow_left hprimes 3
    nlinarith
  · omega

end Erdos126Proof
