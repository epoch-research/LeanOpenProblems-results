import Submission.ArithmeticKernel

/-!
# A polynomial bound for the number of integers with supported pairwise sums

The signed ultrametric bound applies to the logarithmically weighted local
prime-exponent kernels. Removing the possible element zero then gives the
uniform bound used in the asymptotic theorem.
-/

namespace Erdos126

open Arithmetic

/-- A finite set of positive integers with all restricted sums supported on
`S` has cardinality at most `8 * (S.card + 1)^3`. -/
theorem card_le_cubic_of_prime_support (A S : Finset ℕ)
    (hprime : ∀ p ∈ S, p.Prime)
    (hpos : ∀ a ∈ A, 0 < a)
    (hsum : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a + b).primeFactors ⊆ S) :
    A.card ≤ 8 * (S.card + 1) ^ 3 := by
  apply ultrametric_card_le A S weightedDepth Elementary.primeBit
  · intro p hp a ha b hb
    exact weightedDepth_symm p a b
  · intro p hp a ha b hb hab
    exact weightedDepth_nonneg p a b
  · intro p hp a ha b hb c hc hab hac hbc
    exact weightedDepth_ultrametric (hprime p hp) (hpos a ha) (hpos b hb) (hpos c hc)
      hab hac hbc
  · intro a ha b hb hab
    exact weightedF_pos S hprime (hpos a ha) (hpos b hb) hab (hsum a ha b hb hab)
  · intro a ha b hb c hc hab hac hbc
    rw [weightedK_eq_logK S hprime (hpos a ha) (hpos b hb) hab (hsum a ha b hb hab),
      weightedK_eq_logK S hprime (hpos a ha) (hpos c hc) hac (hsum a ha c hc hac),
      weightedK_eq_logK S hprime (hpos b hb) (hpos c hc) hbc (hsum b hb c hc hbc)]
    exact logK_threepoint (hpos a ha) (hpos b hb) (hpos c hc) hab hac hbc

/-- A uniform cubic bound in the prime-support cardinality of the restricted
pairwise-sum product. The final `1` allows the natural number zero. -/
theorem polynomial_bound (A : Finset ℕ) :
    A.card ≤ 8 * ((∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)).primeFactors.card + 1) ^ 3 + 1 := by
  classical
  let P := ∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)
  have hP : P ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro x hx
    have hne := (Finset.mem_offDiag.mp hx).2.2
    change x.1 + x.2 ≠ 0
    omega
  have hcard : (A.erase 0).card ≤ 8 * (P.primeFactors.card + 1) ^ 3 := by
    apply card_le_cubic_of_prime_support
    · intro p hp
      exact Nat.prime_of_mem_primeFactors hp
    · intro a ha
      exact Nat.pos_of_ne_zero (Finset.mem_erase.mp ha).1
    · intro a ha b hb hab
      apply Nat.primeFactors_mono ?_ hP
      exact Finset.dvd_prod_of_mem (fun x : ℕ × ℕ => x.1 + x.2)
        (show (a, b) ∈ A.offDiag from Finset.mem_offDiag.mpr
          ⟨(Finset.mem_erase.mp ha).2, (Finset.mem_erase.mp hb).2, hab⟩)
  have hA : A.card ≤ (A.erase 0).card + 1 := by
    by_cases h0 : 0 ∈ A
    · exact (Finset.card_erase_add_one h0).symm.le
    · rw [Finset.erase_eq_of_notMem h0]
      omega
  exact hA.trans (Nat.add_le_add_right hcard 1)

end Erdos126
