import Submission.PolynomialBound
import Submission.Asymptotic

/-!
# Transfer to the extremal function on natural-number sets

Removing a possible zero reduces the original prime-support problem to the
positive-integer polynomial bound. Attainment of the minimum then supplies the
polynomial growth estimate used in the final limit.
-/

namespace Erdos126Bounds

/-- The polynomial bound for the original prime count, allowing the element zero. -/
theorem card_le_polynomial_count (A : Finset ℕ) :
    A.card ≤ 100 * (count A + 1) ^ 8 + 1 := by
  classical
  let B : Finset ℕ+ := A.subtype (fun n : ℕ => 0 < n)
  let S : Finset ℕ := (Erdos126PrimeBound.sumsProduct A).primeFactors
  have hS : ∀ p ∈ S, p.Prime := fun _ hp => Nat.prime_of_mem_primeFactors hp
  have hsupp : Erdos126Arithmetic.SumSupported B S := by
    intro a ha b hb hab p hp hpd
    exact Erdos126PrimeBound.prime_mem_support (Finset.mem_subtype.mp ha)
      (Finset.mem_subtype.mp hb) (fun h => hab (Subtype.ext h)) hp hpd
  have hbound := Erdos126Polynomial.card_le_polynomial B S hS hsupp
  have hcard : B.card = (A.erase 0).card := by
    calc
      B.card = (A.filter (fun n : ℕ => 0 < n)).card := Finset.card_subtype _ _
      _ = (A.erase 0).card := by
        congr 1
        ext a
        simp only [Finset.mem_filter, Finset.mem_erase, Nat.pos_iff_ne_zero, and_comm]
  have hA : A.card ≤ B.card + 1 := by
    rw [hcard]
    by_cases hzero : 0 ∈ A
    · exact (Finset.card_erase_add_one hzero).symm.le
    · rw [Finset.erase_eq_of_notMem hzero]
      omega
  change B.card ≤ 100 * (count A + 1) ^ 8 at hbound
  exact hA.trans (Nat.add_le_add_right hbound 1)

/-- The attained extremal prime count satisfies a uniform polynomial bound. -/
theorem optimal_polynomial_bound {f : ℕ → ℕ} (hf : IsOptimal f) (n : ℕ) :
    n ≤ 100 * (f n + 1) ^ 8 + 1 := by
  obtain ⟨A, hA, hcount⟩ := optimal_attained hf n
  simpa only [hA, hcount] using card_le_polynomial_count A

end Erdos126Bounds
